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
private def s2670500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 4228341815) (lf 6778560549)) (node (node (lf 10268778631) (lf 13087604776) (lf 10268778631) (lf 10268778631)) (lf 3288670217) (lf 13356277897) (lf 17248936113)) (node (node (lf 29139004497941) (lf 15301697636) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 53331750412305) (lf 9445872510601273245884)) (node (lf 12550643867) (lf 1107989974220161174) (lf 8389369947) (lf 3277107))) (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 35738289045536) (lf 56631493189671)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318609442) (lf 1794253) (lf 679987)) (node (lf 99516339626117) (lf 11879686313) (lf 1843409) (lf 3195139)) (node (lf 121506572230797) (lf 16845889723) (lf 123709890863261) (lf 3293511))) (node (node (node (lf 13221798021) (lf 10469859356) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 565315) (lf 893035)) (node (node (lf 2951695233922430500872) (lf 123158187999296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7315234853) (lf 14832771277) (lf 1728691)) (node (lf 100615582834835) (lf 12282405043) (lf 6174687300) (lf 3227925)) (node (lf 999887088542466190) (lf 68723570810925) (lf 12913153249393756520526) (lf 3318163))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 127005875314855) (lf 125907840311429) (lf 16980484269)) (node (node (lf 3025491222364862709779) (lf 1597547) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449485359) (lf 7449862223) (lf 16846119099)) (node (lf 1253401) (lf 1098981675319574692) (lf 1108003719927611542) (lf 3178789)) (node (lf 10625612834976674545680) (lf 139101174472877) (lf 1153045214564942032) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 85772107743256) (lf 548883) (lf 548883)) (lf 123708011454617) (lf 12953575611) (lf 1099008066820260036)) (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 114362498449544) (lf 17248690353)) (node (node (lf 3556974613) (lf 15772467302) (lf 3556974613) (lf 3556974613)) (lf 35737416605713) (lf 15101206735) (lf 7449862207)) (node (lf 14698111123) (lf 1531963) (lf 6510321693) (lf 3277117))) (node (node (node (lf 2483134469) (lf 10469269532) (lf 2483134469) (lf 2483134469)) (lf 55528894275589) (lf 106115691323553) (lf 131407143297191)) (node (node (lf 918828892453707908) (lf 12214362166) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 1925327) (lf 2007267)) (node (lf 1237015) (lf 106114751733905) (lf 1728595) (lf 3293443)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 1008927827197264028) (lf 3244363))) (node (node (node (lf 2617319431) (lf 11275624488) (lf 2617319431) (lf 2617319431)) (lf 1368103) (lf 1614019) (lf 1941739)) (node (node (lf 114910844559501) (lf 15772155968) (lf 114910844559501) (lf 114910844559501)) (lf 12685025453) (lf 13758931085) (lf 16443547829)) (node (lf 14429659287) (lf 12282388627) (lf 6174572564) (lf 3277079)) (node (lf 999903581216882830) (lf 95509714830349899919622172) (lf 15101321431) (lf 3342691))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 127005338427527) (lf 56630687883271) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 14027448519) (lf 68727664902204)) (node (lf 17593863946248) (lf 1098981675319459988) (lf 6376104027) (lf 3211559)) (node (lf 10805813393) (lf 139100905971869) (lf 1153045214564843680) (lf 83572547584016)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 417827) (lf 12819325111) (lf 9003074083391570215076)) (node (node (lf 10268844169) (lf 100067638165556) (lf 10268844169) (lf 10268844169)) (lf 92919873962120) (lf 745549) (lf 1153052362329948336)) (node (lf 3556941829) (lf 106114751783081) (lf 123709085573265) (lf 7382745150)) (node (lf 33537319477275) (lf 4228341811) (lf 6241755165) (lf 3309887))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 141300197630113) (lf 1108012517094375590)) (node (node (lf 13892722831) (lf 125356540198966) (lf 13892722831) (lf 13892722831)) (lf 1925307) (lf 1679437) (lf 2023651)) (node (lf 47830433718279) (lf 7084346957107568115856) (lf 6107619411) (lf 3178761)) (node (lf 10805797015) (lf 68723570860061) (lf 1826911) (lf 3178833))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 30239724199943) (lf 1613893) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 15033172035) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 8707854109071898083468) (lf 2056315)) (node (lf 12282159251) (lf 32988906012708) (lf 51682885648406) (lf 3277083)) (node (lf 53328528777241) (lf 139101174472891) (lf 1008928926708973774) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 1335403) (lf 22541666164741) (lf 22541666164741)) (lf 8486322021408760414342) (lf 15503909063) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 15772336214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 14966972615) (lf 141304224768189)) (node (lf 87971199107220) (lf 34088551858198) (lf 14832853147) (lf 3195179)) (node (lf 12953329817) (lf 9298023808194401632412) (lf 15504023779) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 35738356260913) (lf 6913024071)) (node (node (lf 9887797121271134789636) (lf 117659824472116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 876589) (lf 876635) (lf 1007699)) (node (lf 99516339626131) (lf 12953460911) (lf 14027432081) (lf 17248821441)) (node (lf 51131384569877) (lf 12685107379) (lf 139103322218715) (lf 3195205))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 9445602264933595480224) (lf 843817)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 6241755205) (lf 2056403)) (node (lf 10256632912558071889926) (lf 3557187603) (lf 14698569875) (lf 3326217)) (node (lf 10403111055) (lf 35738221912093) (lf 6510338135) (lf 3277149))) (node (node (node (lf 11208302727) (lf 1597475) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 11953940561512599404548) (lf 16980484325)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 15906218125) (lf 7449747535) (lf 1007707)) (node (lf 14429642887) (lf 32988905898004) (lf 122609976533143) (lf 3211553)) (node (lf 35736342700049) (lf 106115557138605) (lf 53332622934096) (lf 3244399))) (node (node (node (lf 84122371432583) (lf 98967321215016) (lf 84122371432583) (lf 84122371432583)) (lf 22542605918217) (lf 118211393151111) (lf 131407143362735)) (node (node (lf 1677893651) (lf 15033262176) (lf 1677893651) (lf 1677893651)) (lf 12819226767) (lf 14966972559) (lf 9445872513900345131196)) (node (lf 1270046982634954770) (lf 135802505322663) (lf 1810525) (lf 3326251)) (node (lf 15101075617) (lf 4362592315) (lf 6778806341) (lf 9664225296))))) (node (node (node (node (node (lf 155653) (lf 126453501706256) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 4228309039) (lf 59930162274341)) (node (node (lf 11342520455) (lf 117659019165736) (lf 11342520455) (lf 11342520455)) (lf 216195324652584968) (lf 14027366537) (lf 16040730801)) (node (node (lf 1946361877) (lf 15772450916) (lf 1946361877) (lf 1946361877)) (lf 35737416622121) (lf 53331750395921) (lf 8255299679)) (node (lf 14698127515) (lf 1107986125593821334) (lf 68725718605853) (lf 3309875))) (node (node (node (lf 2483101701) (lf 10201423896) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 35738154827808) (lf 61029808136231)) (node (node (lf 95118293049477) (lf 15772057652) (lf 95118293049477) (lf 95118293049477)) (lf 1433773) (lf 1925325) (lf 67076786634802)) (node (lf 702645114753925252) (lf 106114751766673) (lf 15101206673) (lf 3227907)) (node (lf 121508719763613) (lf 9224227824150620029082) (lf 139103322218653) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 15771861020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855906) (lf 581699) (lf 909419)) (node (node (lf 2951695242168969052172) (lf 125357211287616) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4094009357) (lf 15906513101) (lf 9224480056518695862450)) (node (lf 118207768879251) (lf 12550840499) (lf 6174687252) (lf 3162391)) (node (lf 999903581619568790) (lf 68723570810909) (lf 123710025195735) (lf 3195235))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 127004935774343) (lf 1026932878448541828) (lf 15906480301)) (node (node (lf 10134659219) (lf 1925315) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 6375989263) (lf 2072701)) (node (lf 18143619768341) (lf 1098981675319574676) (lf 1108007568553853078) (lf 3227941)) (node (lf 10625756950164750401552) (lf 139101174472861) (lf 1013431976714698912) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200834072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 106115691372719) (lf 1099008066820260004)) (node (node (lf 10268778629) (lf 11275165736) (lf 10268778629) (lf 10268778629)) (lf 792726454291169416) (lf 13289160840) (lf 140753462198480)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 35737416572945) (lf 1712335) (lf 8188182622)) (node (lf 14698373275) (lf 4228358203) (lf 68725987057741) (lf 3309885))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 141300197744817) (lf 1108016365720846534)) (node (node (lf 1216014783430647814) (lf 13087719478) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1532079) (lf 1794243) (lf 2007251)) (node (lf 30238247673875) (lf 12953460905) (lf 712787) (lf 3318163)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 1135030266232520860) (lf 3260747))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 1630403) (lf 1958123)) (node (node (lf 97317584773257) (lf 138551351017536) (lf 97317584773257) (lf 97317584773257)) (lf 11879686285) (lf 15906611405) (lf 16577781975)) (node (lf 100615582834823) (lf 12550824083) (lf 1761367) (lf 3293463)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 15101321423) (lf 3178857))) (node (node (node (lf 13745036271623) (lf 15435874339) (lf 13745036271623) (lf 13745036271623)) (lf 127005875298439) (lf 12027736546106338197510) (lf 1957999)) (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (lf 7449468943) (lf 14966989007) (lf 68727664771132)) (node (lf 17593863929864) (lf 1499191) (lf 6376087635) (lf 3227943)) (node (lf 12953329821) (lf 139100905906333) (lf 1153045214430625952) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 811043) (lf 12819292335) (lf 1099008066820014244)) (node (node (lf 11342585993) (lf 105565196386356) (lf 11342585993) (lf 11342585993)) (lf 96768366002312) (lf 876621) (lf 140753461969072)) (node (lf 83417800140907063963435012) (lf 97318524493969) (lf 14027448465) (lf 17249050849)) (node (lf 33537319477269) (lf 4228341787) (lf 8389369885) (lf 3326271))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 869299194305052832) (lf 1108016365720617126)) (node (node (lf 11745222791) (lf 126456051843126) (lf 11745222791) (lf 11745222791)) (lf 1053944579064430754) (lf 5436448837) (lf 2023635)) (node (lf 47832447000599) (lf 1466419) (lf 5839151123) (lf 3211529)) (node (lf 14966595739) (lf 35738221977645) (lf 53332690034775) (lf 3211601))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 6778626117) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 15033983072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 1695823) (lf 1024123)) (node (lf 14429642899) (lf 32988906012692) (lf 47834259308566) (lf 3293467)) (node (lf 35736342732817) (lf 103916399665309) (lf 1843297) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 1925283) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 14430036103) (lf 16040911055)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 16040714439) (lf 141304224522429)) (node (lf 84122707067016) (lf 30239925518358) (lf 14967070875) (lf 3244331)) (node (lf 15100813465) (lf 9298010295745849426076) (lf 8634112179769926238370) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 35738356260897) (lf 7449927751)) (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 483375) (lf 12175328519692063703106) (lf 1007667)) (node (lf 86321931657349) (lf 11879702673) (lf 15101206733) (lf 141304157438144)) (node (lf 103914654638235) (lf 12685107355) (lf 123709890977949) (lf 3227973))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 1153027620231053472) (lf 827433)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 7315497029) (lf 2056371)) (node (lf 10256777027746147745798) (lf 3959873587) (lf 981902380672499858) (lf 3326221)) (node (lf 12819062927) (lf 68723839311917) (lf 6510338127) (lf 3342685))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 15369609413) (lf 15906676941)) (node (node (lf 3422724115) (lf 15436636262) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 6375989319) (lf 1007675)) (node (lf 14429905047) (lf 103915996881045) (lf 1108007568553951430) (lf 3244321)) (node (lf 53328528744465) (lf 106115557138589) (lf 53332622934048) (lf 3260783))) (node (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (lf 2751782949) (lf 127008023044231) (lf 1076488969238724782)) (node (node (lf 29139004465171) (lf 15772418144) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 16040714383) (lf 9445872513900345000124)) (node (lf 1270064574820999186) (lf 135801968320663) (lf 6510321755) (lf 3178801)) (node (lf 88521223381137) (lf 35738356211759) (lf 6778806309) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 15771762704) (lf 155655) (lf 155655)) (lf 123708011454621) (lf 11732417495893935570990) (lf 486444291670442020)) (node (node (lf 84122371432581) (lf 123156577386536) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824421) (lf 13960265924) (lf 17248919729)) (node (node (lf 29138736029701) (lf 138553766936676) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622097) (lf 1513262256791076940) (lf 8255299647)) (node (lf 120407060603027) (lf 1107989974220062870) (lf 6510321741) (lf 3326259))) (node (node (node (lf 4630585349) (lf 15771828248) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 106115691421873) (lf 495452590436827174)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 1532077) (lf 1695939) (lf 2023669)) (node (lf 810731505810817156) (lf 12953460909) (lf 1712273) (lf 3252619)) (node (lf 6936696433977169445004) (lf 1548349) (lf 139103053652125) (lf 3162443))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 680003) (lf 876643)) (node (node (lf 2951695242168969035784) (lf 126456722931776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7315365933) (lf 14832738501) (lf 16980549861)) (node (lf 10268893319) (lf 12148170899) (lf 5503483924) (lf 3211543)) (node (lf 999903581619568782) (lf 68723570745373) (lf 15101321435) (lf 3228003))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 1630279) (lf 139104127590605)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 7449731087) (lf 68726792364093)) (node (lf 17593863946260) (lf 1098977826827436180) (lf 9076798001593970114710) (lf 3309861)) (node (lf 10625756967207516209168) (lf 103915996946589) (lf 1153045214564941984) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (lf 303139) (lf 12953575607) (lf 1062975421309026468)) (node (node (lf 11342520453) (lf 15771959336) (lf 11342520453) (lf 11342520453)) (lf 96768366002340) (lf 13960265864) (lf 140753462198448)) (node (node (lf 1946329093) (lf 16912449643) (lf 1946329093) (lf 1946329093)) (lf 11215908654132681343016) (lf 14027448465) (lf 8188182590)) (node (lf 981886983818403986) (lf 4094124083) (lf 68725987057693) (lf 3326269))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 106115557105825) (lf 1108016365720846502)) (node (node (lf 9731956871) (lf 117659958689846) (lf 9731956871) (lf 9731956871)) (lf 1925295) (lf 1925339) (lf 2007219)) (node (lf 47830433718291) (lf 11879653521) (lf 745555) (lf 3326211)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 1135028616763637916) (lf 3293515))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (lf 30239321546759) (lf 1728707) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 14832738445) (lf 16577781943)) (node (lf 118207768879239) (lf 1482805) (lf 52232641372183) (lf 3326231)) (node (lf 18143888220177) (lf 106115557187765) (lf 14967070935) (lf 3211625))) (node (node (node (lf 22541666164743) (lf 15436374118) (lf 22541666164743) (lf 22541666164743)) (lf 6715398561535624495238) (lf 14430101703) (lf 7449927759)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 16040730831) (lf 563017030879117372)) (node (lf 720660063086346376) (lf 34638307680279) (lf 4501428942933745877018) (lf 3309863)) (node (lf 15100813469) (lf 7084401006900703232156) (lf 1859683) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 1351843) (lf 864796144299327662) (lf 1892455)) (node (node (lf 11342651529) (lf 12080144436) (lf 11342651529) (lf 11342651529)) (lf 96768365985928) (lf 647235) (lf 140753327751344)) (node (lf 86321931657363) (lf 11879702697) (lf 15101206733) (lf 17249050817)) (node (lf 51129505521685) (lf 4501284810151336230938) (lf 68725718491165) (lf 3350935))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 1153027620231151792) (lf 9076870067985174806694)) (node (node (lf 13892706439) (lf 12214689846) (lf 13892706439) (lf 13892706439)) (lf 1417261) (lf 6241787981) (lf 2023603)) (node (lf 47832446984211) (lf 3691421747) (lf 14698602707) (lf 3227913)) (node (lf 10805764239) (lf 35738221977629) (lf 6510338139) (lf 3293521))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 5167947781) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 15301640259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 5436465223) (lf 8389615707)) (node (lf 118209782145171) (lf 29140413874196) (lf 51682885550102) (lf 3326235)) (node (lf 53328528777233) (lf 139100906021045) (lf 53332690051153) (lf 3342701))) (node (node (node (lf 9740061023700435124228) (lf 16912449571) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1384489) (lf 15503777927) (lf 16040911023)) (node (node (lf 15944596496403) (lf 125359358771296) (lf 15944596496403) (lf 15944596496403)) (lf 11745419407) (lf 13893165199) (lf 139104127525053)) (node (lf 87971199107208) (lf 34088551759894) (lf 14698569883) (lf 3260715)) (node (lf 12953329809) (lf 1564735) (lf 1876069) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 35738289143856) (lf 7449927719)) (node (node (lf 95117487743109) (lf 125356405981236) (lf 95117487743109) (lf 95117487743109)) (lf 876591) (lf 1695949) (lf 811091)) (node (lf 99516339658901) (lf 106114751766697) (lf 123709085556881) (lf 3162371)) (node (lf 86322065875085) (lf 16845873339) (lf 139103053766813) (lf 3293509))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 1153027620096835744) (lf 197918938923048)) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (lf 4094009381) (lf 7315628109) (lf 1859795)) (node (lf 10256777044238822162438) (lf 3691405331) (lf 5570600981) (lf 3326223)) (node (lf 12819030159) (lf 68723839311901) (lf 6376087639) (lf 3211615))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 13758931077) (lf 15906676909)) (node (node (lf 3422740499) (lf 876611) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 7449731143) (lf 16980599003)) (node (lf 118209782145159) (lf 134702322458773) (lf 999917328870719638) (lf 3293473)) (node (lf 53330676293657) (lf 139101174472885) (lf 53332622835744) (lf 3285391))) (node (node (node (lf 9731907719) (lf 105564391079976) (lf 9731907719) (lf 9731907719)) (lf 26940786647049) (lf 8486466157489704943750) (lf 17248936173)) (node (node (lf 3556941843) (lf 138553498501216) (lf 3556941843) (lf 3556941843)) (lf 16040452239) (lf 8781650092566125265038) (lf 9445872513899808129212)) (node (lf 1270064576834273307) (lf 855784546461073558) (lf 68725987057755) (lf 3211569)) (node (lf 106113677893785) (lf 4362592311) (lf 55531981545509) (lf 117657408552976))))) (node (node (node (node (node (lf 548871) (lf 138548129792016) (lf 548871) (lf 548871)) (lf 106113677861009) (lf 106115691405495) (lf 130307497681093)) (node (node (lf 9731907717) (lf 125355600674856) (lf 9731907717) (lf 9731907717)) (lf 97318121824393) (lf 114362498449544) (lf 15906513073)) (node (node (lf 1677893637) (lf 15435915366) (lf 1677893637) (lf 1677893637)) (lf 35737416605737) (lf 1513254010252525584) (lf 8255168575)) (node (lf 12550627475) (lf 9076653868811560468630) (lf 8389402717) (lf 3178813))) (node (node (node (lf 1409392645) (lf 138548666662936) (lf 1409392645) (lf 1409392645)) (lf 55528894341157) (lf 106115691421857) (lf 135805726941383)) (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925293) (lf 1794255) (lf 2056437)) (node (lf 810733704834072708) (lf 11879686289) (lf 15101206673) (lf 3260675)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 1135030266232520908) (lf 3195211))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (lf 8412526040113556504708) (lf 811075) (lf 1007723)) (node (node (lf 79724190736521) (lf 12885778496) (lf 79724190736521) (lf 79724190736521)) (lf 11879686309) (lf 15906480325) (lf 16980549813)) (node (lf 12282175639) (lf 12550856883) (lf 50583038361620) (lf 3227927)) (node (lf 999903581619536014) (lf 95507501207548606221221916) (lf 123710025162959) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875364007) (lf 56630687948871) (lf 139104127590573)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 4228243471) (lf 4058707078566841466894) (lf 68727664902236)) (node (lf 13745371906056) (lf 9002857884217955877012) (lf 1794139) (lf 3326245)) (node (lf 10805813401) (lf 139100905971885) (lf 9445746397716005126304) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (lf 319523) (lf 12953575599) (lf 1099004218327990436)) (node (node (lf 92919001391241) (lf 138549740404776) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 13960249480) (lf 130857723101360)) (node (node (lf 3557007381) (lf 16913358972) (lf 3557007381) (lf 3557007381)) (lf 11215841098488869093392) (lf 15101206735) (lf 8188051518)) (node (lf 1286173) (lf 8254890043) (lf 8389369933) (lf 3211583))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 141300197728433) (lf 1071983720075411622)) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (lf 1532067) (lf 1053962173398220994) (lf 2056439)) (node (lf 30238247673863) (lf 12953460881) (lf 679955) (lf 3350935)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 1135030266232406172) (lf 3342667))) (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 56628540153895) (lf 1859779) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 14362894422) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 15906480269) (lf 16577650871)) (node (lf 118209782161559) (lf 33538661720085) (lf 51682885648454) (lf 3244315)) (node (lf 35736342732825) (lf 106115557187741) (lf 14967038159) (lf 3228009))) (node (node (node (lf 13745036271621) (lf 1925155) (lf 13745036271621) (lf 13745036271621)) (lf 8486285992611741450374) (lf 15503843527) (lf 7449927727)) (node (node (lf 14161240211) (lf 14362173526) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 14027448463) (lf 68726725247036)) (node (lf 720660063086346376) (lf 34088551858214) (lf 14967087323) (lf 3162411)) (node (lf 10805780625) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 10201096216) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 1581121) (lf 7449927779)) (node (node (lf 6198790635083801870468) (lf 13087703092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 385069) (lf 745551) (lf 1007715)) (node (lf 99516071190675) (lf 106114751783057) (lf 1712333) (lf 141304224555201)) (node (lf 51131384602653) (lf 12819341499) (lf 105181121531399715726917660) (lf 3178821))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 1153027620231151776) (lf 843877)) (node (node (lf 13892968591) (lf 15772074038) (lf 13892968591) (lf 13892968591)) (lf 3288703013) (lf 7315529805) (lf 2056419)) (node (lf 47832446984199) (lf 3959857203) (lf 14430134419) (lf 3293449)) (node (lf 14966841505) (lf 68723839311925) (lf 53332690001999) (lf 3244381))) (node (node (node (lf 10134560903) (lf 548899) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 6778560517) (lf 13429720636300764741676)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 6376005711) (lf 8389615675)) (node (lf 12282159239) (lf 270245118056103956) (lf 118211661586583) (lf 3178785)) (node (lf 53330676293661) (lf 139100906021021) (lf 53332690051105) (lf 3211631))) (node (node (node (lf 9740061028098481635332) (lf 16912769148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 26940786663461) (lf 127008023109831) (lf 16040714415)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 16040845519) (lf 9445872513900345131228)) (node (lf 87971199090824) (lf 105015642742935) (lf 9224371956933029675162) (lf 3309867)) (node (lf 15100813457) (lf 35738356244535) (lf 7315693667) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 29140078370853) (lf 35738289143840) (lf 6912794663)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 876603) (lf 1679555) (lf 811059)) (node (lf 99516071190661) (lf 97318390276241) (lf 14027432081) (lf 3187075)) (node (lf 121506572230805) (lf 12819325083) (lf 139103322218701) (lf 3227975))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1597507) (lf 1925227)) (node (node (lf 1771031555610981269512) (lf 117660629778496) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 3020201997) (lf 14027432133) (lf 1859763)) (node (lf 10268893331) (lf 92484965266054652776169490) (lf 6241689621) (lf 3178773)) (node (lf 855771900466610318) (lf 33538661785629) (lf 6376054863) (lf 3293535))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 15369543813) (lf 16980484301)) (node (node (lf 5570224147) (lf 1925187) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 5302181903) (lf 16980598971)) (node (lf 7896026202252887867526) (lf 846776247694688404) (lf 1108007568553951382) (lf 3326241)) (node (lf 53330676293649) (lf 106115557073053) (lf 53332488618016) (lf 3309935))) (node (node (node (lf 92919001325703) (lf 11274838056) (lf 92919001325703) (lf 92919001325703)) (lf 2751766537) (lf 14027382981) (lf 16040960177)) (node (node (lf 15944596496389) (lf 126459138850916) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 1712209) (lf 9335178535360133824700)) (node (lf 10537361555) (lf 1107989974220161190) (lf 53332555816989) (lf 3309873)) (node (lf 123705863938201) (lf 4362592303) (lf 7315693637) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244623385b70a9d 0xdf61be86b50709 0xd7e1af86ad06d1 0xe16090823907ca) (w 0xd7a489c3410701 0x1c3a48ac1210466 0x14ac2a849178da6 0x246e34c85409233)) (q (w 0x1a64387491d8dce 0x248626480a6923f 0x1bf2491c6c908c5 0xd4a37ec7010d4e) (w 0x249619a87018212 0x184a493c3db06c5 0xdba306c60d0d52 0x8ac15084030496))) (q (q (w 0x1c7c39287610ee6 0x184e005871d0e46 0x18b2494c2fd0171 0x592495c6b50d7e) (w 0x1a6c1b8492d8266 0x172c2e284ae925f 0x24ce35085509263 0x150a49ac33506e1)) (q (w 0x51400e49378a56 0x1acc2b14939827e 0x171c236855d8aba 0x24ee08083528ac7) (w 0x24f645286591139 0x232a49fc6af0ded 0x5d24a0c8fd03f2 0x103c159494383e6)))) (q (q (q (w 0x7c40ba49458812 0x25263f387a6928f 0x153a4a5c5210bc1 0x7cc0b7494d8a56) (w 0x7cc4a388c0929f 0x1964304495182ea 0x1b2c130863092a7 0x2314453895588e2)) (q (w 0x203a4abc8bf10fa 0x204c410881b12aa 0x256e367838092b3 0x1c2a4aec4710ac1) (w 0x2586272895f8da6 0x1c2a4b1c5c90abd 0x259e2a789658d32 0xaca4b4c6d30e19))) (q (q (w 0x85411682351206 0x25b6239855c92d7 0x1b4c4b7c3fd0e1d 0x25ce31b88f492e3) (w 0x4e24bac5210919 0x79c0df49778e8a 0x25ee35a836292f3 0xaca4bec7450275)) (q (w 0xcd41aa497f863a 0x260e1fe84209303 0x7024c2c32b0879 0x14842f5498783ce) (w 0x262e32c86fc9313 0x1be2395c72b0e95 0x1eb23a5c6ad0d76 0xa8424d87770f82))))) (q (q (q (q (w 0x263e12f8382931b 0x259a4c8c34506c5 0x10d226fc4df09ca 0x11cc00e44e58656) (w 0x264e1fa838092cf 0x265636383dd0df5 0x1de6150872f0ef1 0xdf24cbc91f0a9d)) (q (w 0x1b1c37d499984be 0x1b7c159499b87d2 0x267e2dc85dc933b 0x12323a3c7e30e8d) (w 0x1d324d0c48b097e 0xb1c159474d8e5e 0x269635586fa9347 0x16944d3c65f0df9))) (q (q (w 0x26ae1a4801c9353 0x26b613086cd0c65 0xdf24d7c3e906c5 0x8b414a49b184b2) (w 0x161c41349b3863a 0x259e2258966936b 0x23024dbc32b0529 0xa424dcc1ff03fa)) (q (w 0x15124ddc215042e 0x170c4b649bd8a56 0x27062e4855c937f 0x1a2a4e1c6d90e1d) (w 0x271638985210cb2 0x271e35986c10705 0x17824e4c69b0e1d 0x196434649cb8b3e)))) (q (q (q (w 0x273e3508544939b 0xa4a3bbc7770541 0x168c4cd49d184c6 0x2756279867a93a7) (w 0x1c2a4ebc7190d25 0x26ac1c149d98b62 0x26ae13086cd08ea 0x13c42b784c5095d)) (q (w 0x15da4edc5e90bd6 0x1c424eec539030a 0xc8434a49df8cd6 0x247c2a849e18cc2) (w 0x2184467893893c7 0x1b3c1c149398292 0x85c10c885113cb 0xd0436389ae93cf))) (q (q (w 0x27ae195829293d3 0x27b60fe83e30879 0xd4a4f7c3fd083d 0x163437549f1866a) (w 0x27d6048816e93e7 0x1ba24fbc6d30dd5 0x27ee32889f98da6 0xdba4fec5b112dd)) (q (w 0x46c0bb49ff87fa 0x280e2b985d09403 0x153a502c6e10d85 0x1a841a94a078b72) (w 0x126c4a487d69413 0x1f8c3914a0b8ce2 0x283e0058773141b 0x28461ea83e70565)))))) (q (q (q (q (q (w 0x126c0058a0d0f51 0x284e19a8350941b 0x15da50ac7e30f51 0x182250bc1830b3a) (w 0xcd41b74a198cca 0xf5c1f582b29437 0x7041cf8414943b 0x1cbc3964a1f838e)) (q (w 0x104416782b28e5b 0xd04489836506c6 0x28861a386c28e5f 0x288e2a084510c11) (w 0x26420afc0e902bd 0xd1c15949918232 0x289e09089e8944b 0x1b9a06cc0d902f1))) (q (q (w 0xff450d4a298da6 0x28b636e86c29457 0x1624517c10f0a85 0x28ce20384369463) (w 0x251251ac3a50871 0x7ac21e843b07be 0x28e6081882e946f 0x28ee30586510dcd)) (q (w 0x2a51ec6990a85 0x10d2391c7250e46 0x150a392c2f305da 0x29061aa8a3f8d42) (w 0x1a3434984c30cd1 0x29160c081c29487 0x5a2523c5ff0dcd 0x14d45024a4980e6)))) (q (q (q (w 0x292e1db86ea940b 0x1a3a526c7790fc1 0x4a40b24a4f8ca2 0x294e25d86e694a3) (w 0x85c1338a250701 0x29560798548944b 0x1b0a52bc34106c1 0x28941a38a598742)) (q (w 0x296e13382170566 0x6aa52ec25d0565 0x4244c04a5f8302 0x283e50782a094c3) (w 0x183a531c23b14ad 0xd4a532c21d08a2 0xedc0848a678d36 0x21f443c8a4b9496))) (q (q (w 0x1dce3b982a094d3 0x29ae2a186990dcd 0xaca3d4c7a90935 0xf4c1594a6d879a) (w 0x23244198a6f87ca 0x29ce34c86ea94e3 0x60c2bb4a758a82 0x29e62c4854894ef)) (q (w 0xd5253dc2cf06c5 0x42451c4a7d8212 0x29fe34d896e9473 0x26c0d74a8193fe) (w 0x2a16333860a9507 0x20ca543c4510a89 0x2a544c1dd03a2 0x70a38ec71f0e3a))))) (q (q (q (q (w 0x1034219471f82fe 0x2a362c489369517 0x281a547c5890a85 0x16242ed4a918a56) (w 0x2a560e885da9527 0x2a5e106821114f9 0x150254cc5390d85 0x4bc0b44a9b88a2)) (q (w 0x2a7e0c184ae953b 0x20c2550c3470745 0xfe45264aa38b12 0x1c2c38782e90ce2) (w 0x2a9619a8372949b 0x176a553c6a10aa5 0x4140b54aa98b72 0x2ab62d8855e9557))) (q (q (w 0x1baa557c09f01a1 0x342558c3530d36 0x16e44414ab3864e 0x2ade0bf80f0956b) (w 0x57e0e2815f038d 0x2ae6453826110f9 0x2a32376c6d30dd9 0x7bc0ba4a8d821e)) (q (w 0xdca55ec0911577 0x79c0b84abf8252 0x2b0e07281c09583 0x252624d89490f79) (w 0x5da562c2f50171 0xc2c2114ac7812a 0x2b2e1e188329593 0x2a7a536c3d914d9)))) (q (q (q (w 0x24c40e381c309ea 0x17242f14a9f8896 0x2b3e29b86c2959b 0xf0c568c5930dd5) (w 0x1a4c261868c95a7 0x10dc18b8a6c8987 0x40c4184ad58876 0x2b662c9893695af)) (q (w 0xb1c1b04adb8206 0x2b7616686f90d76 0x34a56fc5930a85 0x170c2ad4ae1815e) (w 0x14dc2b04ae38a6a 0x29b2572c6cf02aa 0xaca573c3dd121e 0x1e62574c3cf07be))) (q (q (w 0x9141b047998fce 0x10f2575c2a50686 0x1941c14aed840a 0x19bc4c64aef80c6) (w 0x164c4fb4af18cda 0x2bd62f8862c95e7 0x271c1c082f304dd 0x102c5744af78d82)) (q (w 0x28ca57cc43b087a 0xc9418c82b315d2 0x14542f54a3395f2 0x24c257ec59f15f7) (w 0x2512498c8971146 0x2bfe21b843d064a 0x279a580c5c90bd1 0x171c2f44b03829e))))))) (q (q (q (q (q (q (w 0x22c5004b058a1e 0x2c1e23286349403 0x10ea584c11d06bd 0xf64536894505da) (w 0x10f419189449617 0x2bc17f4b0d886e 0x2c2c4a28317161f 0x2c2e58683d914da)) (q (w 0xd8a588c1290701 0x3cc37d8b138d76 0x2c562a085450af2 0x101c20583250565) (w 0xdfa58bc437087a 0x6041d14b1984ce 0xcc01a835e9637 0x2c7e335862a963b))) (q (q (w 0x1be2590c1810351 0xbbc4d14b238cb2 0x2c9602d86309347 0xd8c1b483431345) (w 0xdc3074369887a 0x2ca62178ae0964f 0x2cae35486bf06c1 0x2cb635486bf06c9)) (q (w 0x1a4a597c6cb0c69 0x1cb40054b318a42 0x2cce36586308e5b 0xc645364b358be2) (w 0x2ce61358382966f 0x10f421d840b14d9 0x2cf605781c69677 0xd9259fc0ad01a5)))) (q (q (q (w 0xdfa5a0c6c9047e 0xbcc1c14b4385ee 0xacc5a2c3411226 0x2c625a3c6af0dbe) (w 0x1b344894b498d9a 0x2d3623a848c9697 0x71a53dca7b06c9 0x2d3e209837d05ea)) (q (w 0x6ba5a8c52701a9 0x1b4437f4b538072 0x1cbe5a2872e96ab 0x3325abc0b109f9) (w 0x10ea5acc05900ba 0x48a5adc1f9128a 0x2c0a5aec013001a 0x116c3044b0386d6))) (q (q (w 0xf441594b5f8cb6 0x119458f4b6187c2 0xfca5b1c70b163f 0x18aa5b2c2a30556) (w 0x11d44ba4b678be2 0x242c1de883e96d3 0x126c50a879a96d7 0x2cdc58b4a1588b2)) (q (w 0xc9421e4b379676 0x1adc3084b3b87b2 0x1be25b7c6f716db 0xd8c1b486bb0c92) (w 0x9121b4c3dd086e 0x24a25b8c03905a2 0xec490492989f6 0x2b1602e8ac49243))))) (q (q (q (q (w 0x9c25b8c21516e1 0x192c33d4271842e 0x11f6225847c8cf7 0x14ea2f9c44f0be5) (w 0x1124231453b889a 0x248e224892288c7 0x9ca136c21704d9 0x85c1374273842e)) (q (w 0x19a6324866884df 0x902122c2150489 0x8541234241842a 0x90e10a8242848f) (w 0x268a4eac64b13a9 0x47449349a3842a 0x195e3208656924f 0xcfa12bc20f04ad))) (q (q (w 0x110422c433f8422 0x11ae221846a88b3 0x17ba338c6430ce1 0x83411545ef8c8a) (w 0x274604189d08457 0x2a12538c85514e1 0x1b145b74a858d8a 0x2b761f38adc96df)) (q (w 0x28924edc44913b5 0x7b454f4a258d9a 0x2bae1578aea953f 0x2bda586c1f51619) (w 0x112c4d54af78d66 0x137e2df84de9357 0x2c2a578c64315e1 0x1b3452d4b0b83ea)))) (q (q (q (w 0x2c563638b1494b7 0x2a309c20d0c25 0x1c8400547298e52 0x2e393800a8e43) (w 0xa82393c76f0541 0x1dd4150476f8ee2 0x1dc63c0833e8543 0xcfa3bac783067d)) (q (w 0x1e9424d433f8f0a 0x1e0e3d3849a8f03 0x126a3c2c7ab0935 0x1ebc24d47a58f5a) (w 0x1e9e3e285ee8937 0x17ba3d5c7c90bdd 0x1f1c2f747ad8f86 0x1d0e3f287428bdf))) (q (q (w 0x1e02393c7e50e4d 0x1f9c39047818fca 0x1dbe3f3876e8e43 0x1eb23c1c7e70f05) (w 0x1f8c39a47ad8fce 0x1d063f187408e6b 0x1daa3b1c7e30ec5 0x1f8c3cd476b8fc6)) (q (w 0x1e7e3f1879e8f37 0x1e9a3d7c7e30f9d 0x1f743ed47a78fc6 0x2e3ee800a8f87) (w 0x1e12150c7dd0541 0x1f0439b47858fba 0x1d4e3e087528e6f 0x1e723aec7c10eb9)))))) (q (q (q (q (q (w 0x1f043d0479d8f82 0x1ed63e087b48f43 0x1ca23dfc7c10f7d 0x1f043d247298f82) (w 0x1e4e3ca87928f4b 0x1d9a39ec7950e79 0x1e543aa47678f2a 0x1ce63ca87388eab)) (q (w 0x1cea3c6c7950f19 0x1e543af473b8f2a 0xcfe3ca833e8ebf 0x723cac8e30039) (w 0x113400e44a5894a 0x1126224801c889b 0x723e0c8590039 0x10fc00e47c591c2))) (q (q (w 0x112e225801c887f 0x72227c44f0039 0x12ac00e449f893e 0x1f1e440801c8957) (w 0x723e4c8d70039 0x239c00e47cf917a 0x1f76467801c8fb7 0x723f1c8ab0039)) (q (w 0x206400e47e591b6 0x2066469801c8fcf 0x7242cc8970039 0x20dc00e47fb8ff6) (w 0x6e00d84ae803b 0x12ba41bc85d095d 0x5c25740118022 0x12be4398836802f)))) (q (q (q (w 0x17ca3cac8730f29 0x82c3e045f38436 0x1f1643887c48f83 0x113a21fc85b087d) (w 0x84c3d5444f8436 0x17be10985ee8f57 0x1e9a3d6c2130f59 0x21243e347a78426)) (q (w 0x1f2643487c88f8f 0x1f6a3e7c8550f9d 0x21843ee47db90ee 0x1f8e42887e28fbb) (w 0x1f9a3f2c86d0fc9 0x219440c47e7901a 0x20de42688589033 0x723f7c7ef0ff5))) (q (q (w 0x1b1c56e401d9056 0x2166512837c8ff7 0x21760a581410f9d 0x2112440c08116d1) (w 0x283a44bc3b5076e 0x884455c339066e 0x123a45ec35906a6 0x1122467c52108be)) (q (w 0x18c2469c14b0282 0x236e13088d78d9a 0x1a5436f832107d9 0x1b1432c86fd0dee) (w 0x196c28d868a91c3 0x8d41a2836491c7 0x234c225848a91cf 0xd92507c1410296))))) (q (q (q (q (w 0x1b1c512c3410466 0xedc1de882e95bb 0x271c12f844c96d3 0x2dd628785e096e7) (w 0x10ea5bbc2610c59 0x2d641c14b798816 0x1c325bdc6cf02ba 0x1adc36886350cd6)) (q (w 0x2dfe01e836096fb 0xacc575caeb0686 0x10f421b87fb05de 0x2dc40d7436986d2) (w 0x28325c1c35f1703 0x1592506c52f0a5a 0x273c1a94b858b62 0x1bec166899c970f))) (q (q (w 0x1b1c1b4499d8dfa 0xb4c122436987ba 0x1aec1b08363007a 0xd8a5c4c6fd0df6) (w 0xaca575c34315d6 0x1c8a5c5c323062e 0xfd42194b8d8256 0x270e2da89c2971f)) (q (w 0x1b742e68535142d 0x14dc0a980f0942f 0x4640bf83451723 0x2d660ce8b589727) (w 0x20025cac1030a85 0x2c3a44b9783ea 0x8044184b99827a 0x58c1b84b9b8fea)))) (q (q (q (w 0x2e7e25d8548973b 0x41c07c812f0e59 0x5925d0c16b02d2 0x1cb25d1c12b01f2) (w 0x2e8c5d0807100da 0x2e8e19e83709743 0x10341c04ba58256 0x2e9e367834102b6)) (q (w 0x29425d4c0f30a89 0x15ec2a04bab8396 0x2ebe2da85da975b 0x1a841b84bb18af6) (w 0x2ed636f86fa9767 0x2ede1e582a10f11 0x2a22bfc57f175d 0x7a44194baf8992))) (q (q (w 0x3d43944bb98fee 0x5c00d87ce81eb 0x1a6c1b74bbb8022 0x2efe1268372977b) (w 0x2f0604d808701a9 0x33259fc07d167d 0x22c2066c0ad013e 0x2e325e1c8c3174e)) (q (w 0x5644b64b8d825e 0x2f1e2c385de978b 0x190432386e91219 0x2f2e3c383c69793) (w 0x1a8a5e6c6470dcd 0x173c2ae4bcf8676 0x2f4e36b86ea97a3 0xb8438643b18762)))))))) (q (q (q (q (q (q (q (w 0x11042a04bd585be 0xb843884bd7888a 0x2ef45ea4bd985be 0x1dea5dec2df05ba) (w 0x1e043d84bdb8e4e 0x11c42ad47b18a0e 0xd041b14bdd8d96 0x2c3e2098b0e97bf)) (q (w 0x85c32582f71421 0x5740aa87da97c3 0xb7c16e837497c7 0x2f363208bcc97cb) (w 0x2f4a5f3c2b90ddd 0x41c0b54be98756 0x114c5064beb80e2 0x2fb65eb85430a92))) (q (q (w 0x2fbe1ee83db1089 0x2fc636383dd17bd 0x295a599c4711665 0x1c8a5f9c6c707ba) (w 0x22ea5fac7a901f2 0x25125fbc8e50e2a 0x1aec37d4bf98cc2 0x1b1c1ee8bfb86ce)) (q (w 0x191c321870a97fb 0x300636d870e97ff 0x1b1c5fd4c0387f2 0x3016238862a97f7) (w 0x1c2a603c5250911 0x30262dd85dd09b2 0x1122605c3f9083d 0x1b454e4c0d8082)))) (q (q (q (w 0x3e406f8542953b 0x6c00b87c8981f 0xaec5f34c118022 0x304e1ff842097cf) (w 0x2b9a60ac6cf1225 0x6ba573c3dd10ee 0x1c545fe8b7103d6 0x306607981a8982f)) (q (w 0x303260dc3f50e1d 0x56c1c34c0d842a 0x2eee4648bba983b 0x1c3260fc5bb0e1d) (w 0x11dc27e4c218db6 0x173c05885130ce6 0x309600d844a9847 0x309e25984b71239))) (q (q (w 0x30a63d287d30cad 0x1f843384c2b858a 0x2f0459f87c8985b 0x194434a4c2f8a4a) (w 0x1b4c2c3871b0dce 0x2e0a618c5d30dc6 0x30c448283e903d2 0x5ac0798103107a)) (q (w 0xa0418588010a4a 0x18ec46182750602 0x177c25b898c9707 0x161c1dd8c090dce) (w 0x2c6a618cbb10da6 0x2edc15a82b30dbe 0x24044818869107a 0x30ce48283a510ce))))) (q (q (q (q (w 0x5940368c0f1731 0x30cc2c4810302d6 0x56c1c382671862 0x22c42118beb0682) (w 0xfd41fe83f907fe 0x24041a68b830842 0x23fc36588d510ce 0x2e0e31d88c30c72)) (q (w 0x20f45c981e9185d 0xc2c400816b0206 0x30d631d83010502 0x99c2948b951865) (w 0x30c42d883870aca 0x108c2ed834102b6 0xff41fc83ff1162 0x15e461a842107ea))) (q (q (w 0x24041a688c31706 0x11c436588d510ce 0x2e0e31d863911fe 0x1f2431882690565) (w 0x46435b86df0cc2 0x305c4cd86fd0242 0x24145f7883d0e2a 0x240c43485870b12)) (q (w 0x40c60b883c84d3 0x24142a483dd01e6 0x2e8424d8c270966 0x176c2ef84d71786) (w 0x240413a82691762 0x11c436588d510ce 0x2fe434a4269882e 0x1c541978bf98872)))) (q (q (q (w 0x24144008b9707ba 0x2e8424d8c270a06 0x177c26b84ff1786 0x9a42bc8bb10bb6) (w 0x240c4348b83082e 0x23fc46a88671202 0x30ba134c63b0c72 0x230c4008b93065e)) (q (w 0x7440ee81db107a 0x9a631d82690396 0x1dda5c1c3ab1815 0x18b25cbc303060e) (w 0x1f725d0c67504ce 0x23c400d8011002e 0x302e20684349787 0x9a460bc63b11d5))) (q (q (w 0x30be1d289f684d3 0x1502618cc031319 0x1b7c37f4c338a5a 0x13602680be986b) (w 0x29fc1b840bf8586 0xcbc0fa843894ff 0x14940fa8bf8986f 0x1c2a5fcc715065e)) (q (w 0xbdc1594c398cd6 0x1adc36f86310c56 0x30ee37e86fb0cc2 0x2baa61ec4710919) (w 0x1b7c37c4c3f873a 0x310e26b85da9883 0x3032622c6750c65 0x16d43d24c47802e)))))) (q (q (q (q (q (w 0x16d43d44c498b76 0x11bc3194c4b8b76 0x14b45d64c4d8ce6 0x313e1f48bfa975b) (w 0x31462e685cf1775 0x2c2c56a82fb14d9 0x176a56ac1f5161a 0x140c2ef4b0b8b0e)) (q (w 0x176a62ac58518a7 0xc641594c578b1a 0x8541b04c59864a 0x316421a4c5b8432) (w 0x159435e863098bb 0x31862c388b898bf 0x318e41583db18b5 0x309623684731849))) (q (q (w 0x1572632c45d091d 0x31a60948c6788e2 0x31ae4d084630915 0x112c10c8a2d095d) (w 0xff453f4c6d889e 0x18ac17b826c94ff 0x19342f94c6f8c62 0x123401b84848be7)) (q (w 0x31ce231848498e3 0xdac2ab89e715ed 0x2bde5bf83628aaf 0x15725bfc519090d) (w 0x113263ac47302ba 0x2bc0684c778a6e 0x104c58c4c798636 0x31765758c5c9633)))) (q (q (q (w 0xa3a63dc10315bd 0x1e743e94c7d843a 0xb463fc65708b2 0x2472640c543058a) (w 0x177a48ec65308a6 0x2f6c1874c439886 0x320e129836e97b7 0x9541b94c8587f6)) (q (w 0x1ddc3b98729171a 0x2b404d87ce990f 0x108a644c0d301aa 0x9641bf4c8b8612) (w 0x323e1198294991b 0x1522648c5d30e35 0x1ba2649c457020e 0x12842d54c95876e))) (q (q (w 0xc405445ab8b5e 0x2a4a018c0d101a6 0x2a406a45af83ae 0x326608e8362992f) (w 0x17a264dc5931059 0x2e264ec5cb0a12 0x327e0e181c105f2 0x5da650c0810f8d)) (q (w 0x1bda651c08b023e 0x196437b4ca58e26 0x2d8462c8b78994f 0x1f1a58bcb1707a2) (w 0x1b3459c4ca982fe 0x32ae0a489629673 0x2c92656c6510c19 0x196c34a4b2580b2))))) (q (q (q (q (w 0xe0c02c8172995f 0x32ce0a187c69963 0x2c5a65ac14f0abd 0x2140bb4b178e2a) (w 0x32e6040844c996f 0x7bc65dc14502e9 0x15c0bb407980f2 0x1e5c22c4cbd82e2)) (q (w 0x1b3413747978e3a 0xf8c4164cbf85ea 0x197411d860a9983 0x33162948b849987) (w 0x2d0a663c5f10c15 0x55c3e34b4385f6 0x4643e34cc982a2 0x3336030826e9997))) (q (q (w 0xf3e1e78b8b146d 0x2c32273c4df09cd 0x2e2c21943cf879e 0x2e9c55a4b0d83ea) (w 0x33462908694999f 0x2d021f2c3e514c5 0x4846654cd38242 0xeec5f384229997)) (q (w 0x335629085e897cf 0x15ae2b4856b0a85 0x335e107821106dd 0x110c66cc1330aa5) (w 0x81459b4cdb888a 0x164c46888350e32 0x150446f885b0b0e 0x33764728441088a)))) (q (q (q (w 0x110422281090a89 0x337c66e889499bf 0x1c541ee8b1499bb 0x2254220844519ba) (w 0x181446a4cdd99be 0x1bf410e86510cb2 0x111c220871517f6 0x10dc1cf89a297f7)) (q (w 0x172466a4ce1887a 0x161c4688719040a 0x20d41ed8bfb11ca 0x15142bc80f30206) (w 0x22a466d88cd17ae 0x2254220844519ba 0xff41b84bfb99be 0x338e36986a299bb))) (q (q (w 0x2f5a672c1831069 0x4040b24ce78b0e 0x7740b24ce983a2 0x33b60818a7899d7) (w 0x16ba677c58919c9 0x164c5eb4cf18b72 0x233267ac83519e7 0x337c40b4cf799b6)) (q (w 0x33be6778bd699f3 0xed467dc1d713dd 0x33fe1d289ee99fb 0x148c2f14d018dfe) (w 0x1c4c29385e69a07 0x341e389894a9a0b 0x33bc46885730ae2 0xcd46714cef91ca))))))) (q (q (q (q (q (q (w 0x342e29085e29a13 0x33966778cf319c9 0x7fc41a83bd15e5 0x33ce237862a99df) (w 0x281a686c23506bd 0x1dca687c4450886 0x24d41d3813b0e8e 0x2400388dd10ae)) (q (w 0x34462c48bd68e8f 0x1d1c46e8857176e 0x107c21082b9177a 0xe3c5e74d1382c2) (w 0x344a68ac447088a 0x344e20f8d1519ce 0x10fc08d808502dd 0x77c41a87f902fe))) (q (q (w 0x345e0a481cb03ae 0x234468b83fd1a25 0x1a8a689c8cd1176 0x111c2228d17866a) (w 0x23446878d129a33 0x14540084d139152 0x5242e485630bc6 0x171c28485e29a37)) (q (w 0x237c68d843e9a3b 0x30163658c049a37 0x14545664d1f8be2 0x237c68e8d1b0036) (w 0x110c2a94d1b83e6 0x3cc4de4d1d888a 0x1104045816f1a43 0x23340f98d1d0252)))) (q (q (q (w 0x348e6728d131a36 0x348c21f80e502e1 0x346c4668d1d0252 0x344e6728d1303e6) (w 0x10fa68dc2850c59 0xd4a691c01b0022 0xcd4692c10f076a 0x34a62bc8bd69a4f)) (q (w 0x43c1a94d139a26 0xe6c1ed818c9a57 0x34be31d887e9a5b 0x5da698c1f102e1) (w 0x34ce21f81f10116 0x1b2c23885f118dd 0x18e431d88d911aa 0xf8c37e4d3590fe))) (q (q (w 0x34e604a81729a6f 0x344441a4d3b90fe 0x34f610481fd11a2 0x34ce0b880e91a65) (w 0x257269fc5531199 0x34d4466495d8d96 0x344c69e8d329a83 0x344e22084451752)) (q (w 0x2d6a670cce106bd 0x33841ec8a6d0622 0x3502670c8df10b6 0xf741af4d3399b6) (w 0x10fc1198d2e9a7b 0x350407683629a83 0x35061ee86c711aa 0x34f46a08d0d1a65))))) (q (q (q (q (w 0x22a4689881707ba 0x205c11a8d329a7b 0x3382699c8a91a26 0x339c468871903f2) (w 0x34cc46a863b10fe 0xd7a670cd3d11ca 0x18dc46a4d339a5a 0x34f44ae88d89a7b)) (q (w 0x34cc07780e919ee 0x34b46868d349a67 0x22a46728ce11a66 0xd92696cd13102e) (w 0x34cc3648d2d01da 0x205c4548ce519c2 0x344c40b8cf71a26 0x11042228ba91152))) (q (q (w 0x22546898cf881db 0x31c463940ed81da 0x3344290865f18e7 0x111436886a299c3) (w 0xef44f74ce5888e 0x1bba67bc835039e 0x7b46854cad995a 0x339c2bc88d10b92)) (q (w 0x205c66d88cd17ae 0x33dc45488e51a26 0x344c40b80ed1176 0x20d267bc8e51152) (w 0x22542a28103135e 0x205c220844519be 0x11145d486c10d56 0x4a44b149af8882)))) (q (q (q (w 0xd8c35a833306e2 0x40c41a83e907fa 0x2334363854501e6 0x111466f8cdb112a) (w 0x205c45d89af0882 0x33dc0768d131152 0x345415c8bb692c7 0x26be210841f177a)) (q (w 0x33e666f8ced07fa 0x1b8c22088dd10ae 0x234440b88bb03ba 0x344c0768cf712c6) (w 0x13c42b040ed9152 0x7742ed49638abe 0x15e42cf88d119ef 0x34b60f789f49a27))) (q (q (w 0xa523bec77d061d 0xc2c2104d338602 0x350623889a09a6b 0x157a6a1c2050bcd) (w 0x15726a2c55b00c6 0x5c0ac8d4788f2 0x352e32c860a9a93 0x1a4a6a6c0610ac1)) (q (w 0x16e44b84d4f865a 0x354e5fd88ba9aa3 0x237442b8ce719f1 0x22a46a981dd0882) (w 0x11e42b24cf9902e 0x16243a38bb688f3 0x2f5c5de8d150572 0x237442b8421083e)))))) (q (q (q (q (q (w 0x1d1e37183fd02c2 0x1f0c172861d0ce1 0x4ec34d874906de 0x175c53f870f0e22) (w 0xff438d874717ae 0x240038495082e 0x5ba003c1610ba6 0x7c422084451752)) (q (w 0x22ec004c14d0102 0x1d1e4a28432892b 0x12523e1cce711c9 0xd4a003c8cd000e) (w 0x1c67c44958786 0x1e45480ed1a1e 0x236267cc4731341 0x66c0b84d159a7a))) (q (q (w 0x1114220854501e6 0x34f631b88d88337 0x1b142b088d508f6 0x27f46a24d558d4a) (w 0x355437d86af0da2 0x351435c89a49a8b 0x15e4076814d0336 0x20d445488bb17ae)) (q (w 0x339c4728bd70b12 0x2600380ed0012 0x240cdcd0f1199 0x269627f85d88013) (w 0x22526a2c5cf1789 0x11141f18cdf162a 0x2c5667388e50882 0x110458a8ced1069)))) (q (q (q (w 0x355666f8894962b 0x355258acb15102d 0x15926abc7c30d8e 0x56435c86af08e6) (w 0x2c5445d86d113fa 0x35662bc85da93fb 0x16c46ac899b1aa9 0x5c68986fa9aab)) (q (w 0x35540c685cf0736 0x4c46f85b10ae6 0x132c6a4457383ba 0x237c37d86f90ae2) (w 0x27f42b981dd19fe 0x2c5445d8d570f86 0x22a40038009102e 0x3472003c19b01da))) (q (q (w 0x1b1465340098252 0x237442b89ae8ae7 0x168c4a549af87fa 0x5342e4896c93fb) (w 0x2c560e7841e92db 0x17245e24ca7877a 0x344e66d88cd19ff 0x25b446684411a41)) (q (w 0x2040bb8d13102e 0x2344689881703e6 0x1e45480ed000e 0x1252076cd1d1199) (w 0x20465d4495866a 0x32ee28a85e292db 0x344e28a845b090d 0x1a2a68ec32b0d29))))) (q (q (q (q (w 0x1cc0b54d4985e2 0x1fe46abc1031aab 0x72c0f681f7106a 0x23940f68cf49ab7) (w 0x21fc11a860b0cb2 0x1b240f988171ab6 0x22ec4b888e499eb 0x17ac2d887190e26)) (q (w 0x35762908d5b8bc6 0x3c267ac8a919ea 0x1af435f8143022e 0x204239848c9abf) (w 0x17aa6afcd5f087e 0x356a6b0c52103e6 0x358438c88bb19de 0x22a43038ca511ca))) (q (q (w 0x148467a86b70d92 0x11f427885e28c0f 0x16c0458d5f03e6 0x14843038485091e) (w 0x13c667a85f1000e 0x151408181ed1069 0x3574303c441088a 0x13c645484f1102e)) (q (w 0x45c1a2853701e1 0x26fc00b4cef8286 0x7cc40b49bf8ac6 0x356c222844319b2) (w 0x30f469e4cf58a42 0x33d62908cf5119a 0x356c04a8607102d 0x13c446a8cf50a42)))) (q (q (q (w 0x13c446a8d2f1152 0x1b7c62c44f19a52 0x33d600b8d228c0f 0x33d2620c6591881) (w 0x5346a34cf591be 0x233a69ec5c71a47 0x344c4df4d478116 0x26fe040814d08e6)) (q (w 0x178a689c5f10c1d 0x4a40764d5b8b96 0x1b1459140ed8292 0x20d40ff8d5c9647) (w 0x2f5c2a28579021e 0x11042228cdf102e 0x13c645484f1112a 0x35762e185c719e9))) (q (q (w 0x121a6afc3fd0839 0x11c43194d618116 0x7b42f14d638d96 0x33726b3c5a11acb) (w 0x35ae0998d69866a 0xd42569c6d315a5 0x14dc4ae4d6d876e 0x147c05080d49adf)) (q (w 0x23941f4898a9ae3 0x26ba6b9c5790b0e 0x339c22081dd19da 0x337c27888d11152) (w 0x142c3494d539aa6 0x13b43464d758cee 0xcd449d4d778d2a 0x35ee328868a9af3))))))))) (q (q (q (q (q (q (q (q (w 0x215e46e885717b5 0x122a5edc5f10c11 0x18326bec4a50102 0x19dc3464d7f843a) (w 0x34be04a8d2e9b03 0x13c46c1cd0f11a1 0x361e0eb841e9b0b 0x362603f8089087d)) (q (w 0x23942788ce711a1 0x3636136862c9b17 0x25461e86870529 0x181443f88d9043a) (w 0x111c220863b0c6e 0x36144668d53102e 0x2afc4ae46878ca2 0x15140f38c18957f))) (q (q (w 0x11042228cfd106a 0x205c27888d1000e 0x30664548d291aa6 0x77c42bc2b710ad) (w 0x107c20e83510c76 0x20d436d8a1d05b6 0x237c42d8d2b1a32 0xcd46c584f111a2)) (q (w 0x30641d288a907fa 0xf8c51888349833 0x306445d8bf70dfa 0x34a427888d1088a) (w 0x1a1e3438d8b0dc6 0x30662788d1111a1 0x21fc6c4814902e5 0x22540038cef0c76)))) (q (q (q (w 0x205c6c288cd0d0e 0x11cc6354d119aa6 0x3624688811f087e 0x2254677863b10fe) (w 0x205c00388d50d0e 0x1a1e6c288cd1aa6 0x6a45fb81cb135d 0x20d407983e91ae6)) (q (w 0xd345eb8c190a8a 0x23440038441088a 0x1a1c3718d2909e2 0x215a003c8a91b16) (w 0x77c20e82dd04ee 0xd4468083fd1456 0x1bdc36d83a517ee 0xcd468c8ce50dfe))) (q (q (w 0x13c44688007112a 0x1b143718d291152 0x1e6c586870cb2 0x309467a8ae51af9) (w 0x13c600388df10b6 0x1a1e29a85cd0abd 0x1c0a786cf09e2 0x215e28b848e89e3)) (q (w 0x18e446c44f189e2 0x21fc21f853712ba 0x53c27880950102 0x14d42af44f1800e) (w 0x145467a8d5d1153 0x20d24d7c0070d9e 0x5cc079811b14f2 0x122c27489af11a2))))) (q (q (q (q (w 0x1104278808b091e 0x19ea274c007029e 0xd241c144f185e2 0x2f5e290848e935f) (w 0x2fde46884e90335 0x13a446680091285 0x2ea40b8400997ee 0x11145fb844103e6)) (q (w 0x504045843e89d3 0x1c00484e900ae 0x13a613082908013 0x52c5fbc08102e9) (w 0x32c60a58cb09833 0x262a672c6c512a5 0x2544a14cef8e26 0x2542474cf5828e))) (q (q (w 0xe0a688c5211a03 0x12045724d2984c2 0x1b3c6588173181a 0xfc0b94cb1829e) (w 0xccc1a94037806e 0x35760a7895c9aa7 0xdf41a382fb0565 0x216c13082310706)) (q (w 0x1bfa6b9c00711be 0x1b046584d7d8af2 0x281c07988cd12ba 0x110422284430a8a) (w 0x5ca658c009000e 0x11c424088cd1a42 0x32c26c2c0090882 0x2442d800711a6)))) (q (q (q (w 0x1fe418588ba9963 0x1a404882090506 0x26f4079817302e2 0x9ac21f8ae5119a) (w 0x11046c286310492 0x216c00388d30d9a 0x87465888d10012 0x66420f47f98be2)) (q (w 0x8242a088351176 0x3cc0b881cb03fe 0xe0446683f5137a 0x9ac21f834915ca) (w 0x11042228d850c62 0x1c46985f10d9a 0x66a658c00910b6 0x2a143628a5b0a6e))) (q (q (w 0x1f0c00385f111be 0x3614318826b087e 0x2442d88d30be2 0x1b3465888d10ff2) (w 0x3624148419b800e 0x18b41c18d730692 0x234c0cd887f04c2 0x1c366800910b6)) (q (w 0x26004845f0be2 0x66e1a086c906c9 0x34fa3e1c6391a75 0x3cc3e18129029e) (w 0x110422284430a8a 0xd923e1c8d9000e 0x1fe63648235022e 0x5d2004c0090f85)))))) (q (q (q (q (q (w 0x34bc0b947c3812a 0x2ea4076800911aa 0x902004c441088a 0x61407840ed85a2) (w 0x61c1d141858a72 0x216e11a819a8a73 0x121463884c708c5 0x2ea6499837294b7)) (q (w 0xfc4352839706fd 0xd941648a6f14da 0x31da1f8c34106be 0x1b2c2ae855f08f6) (w 0x8d41a1836098ef 0x34be2338a909963 0x1a324bfc31112fd 0x1bf450e8675062a))) (q (q (w 0x97418a82929a77 0x35ce366837e9a7f 0x118a6c2c52b0aa5 0x15a424d4d89807e) (w 0x1b345104d8b897a 0x1004201898c9443 0x364602082409b1f 0x236a6c9c3e91065)) (q (w 0x14345ab4d958be2 0xf8c38a86fc96af 0xacc50e8c349b2f 0x3f4088872c986b) (w 0x366e2c38a749b33 0x4400b801b0fcd 0x38c5614d9d904a 0xe7e1cf818c9587)))) (q (q (q (w 0x367e2848515002d 0x24ce099893306e1 0xb5c6d0c3970565 0x362a6d1c6fb0dee) (w 0xd4c374802b0e5a 0xdf26d2c3510dd6 0x22ac1a94da7828e 0x1b4c1e189f29157)) (q (w 0x36a61e086ea93e7 0x1d8c09b8bbf0455 0x36ae3bb87730e52 0xf041a882c10ddd) (w 0xdcc02a85529b5b 0x13542354daf826e 0xff42dc89e29b63 0x22447387c093c7))) (q (q (w 0x7cc0b84db380fe 0x211c42d88669b6b 0x2d026dbc6390c6e 0x5043e08db9823e) (w 0x32326ddc3410296 0x53c2b04dbd8816 0x263e0ae898e9b7f 0xe0c08f825f0f81)) (q (w 0xd046dd885b0ff2 0x370608f8adc9b77 0x370e0a581410f81 0x8d46e2c63710cd) (w 0x1fc6e4c2911b8f 0x45c08f87c104be 0x21ac6db86cd10d6 0x18dc4354dcb8d9a))))) (q (q (q (q (w 0x8cc04484e91b9b 0x372c6dd88671b86 0xe0c1308dcc9b9f 0x36ec43383411b9e) (w 0x1aac0784dbb9b96 0x45c08f87c081e3 0xacc2f98a589b97 0x82c1ae822d046a)) (q (w 0x1b246e2435d90de 0x73c034816a94b3 0x29b41648853052a 0x10441598a5906c2) (w 0x39c08c882906ba 0x36ec405886f0416 0x21ac4898b4501e6 0xd761a0838304c2))) (q (q (w 0xacc1648a5915ed 0x8cc01982950822 0x984435835d0f82 0xe0c5a2891304be) (w 0xd761a0886f0416 0x296611980330521 0x29646e6c1570f81 0x5921bbc0e306ee)) (q (w 0xcac4294dcf839e 0xcc41482951b9e 0x1843e082330242 0x4a4071837706fe) (w 0x36ec405834106ba 0x15c6e4435d81e6 0x38c1bd8a590f82 0xdde1ae86cd10d6)))) (q (q (q (w 0xd743668dc710d5 0x296620589b086f7 0x82c1bd836114da 0xd74352834110de) (w 0x1a414a437b86ee 0x73c211816b0602 0x21bc1058a6f1052 0x214c6dd880b01e6)) (q (w 0x1a941b083a506f6 0xa321bdc34106ba 0xdec12c837d05de 0x1b344358dc706ee) (w 0x14ac671435d86ba 0x844363887506ef 0x2bcc414437b8426 0x82c5088a6f10ea))) (q (q (w 0x3732671c3a510de 0x964209837d02a2 0xd8c1b2823319c6 0xdee1ae834106f6) (w 0xbbc3e082330519 0x9645a2837f02aa 0x338e1a086cf131e 0x8cc56e83f10519)) (q (w 0x82c1c181550f82 0x1b3c4c7835d10de 0x21aa1f8cce30682 0x217c1f882611b6e) (w 0x1a3a1aec35d06f6 0x99c57a437b8a42 0x2bd631d886687e3 0xd74671c639108d))))))) (q (q (q (q (q (q (w 0x219c33a83f09b6f 0x36dc43586cd0c76 0x2cd21f8c35d108e 0x18ec4338b3588e2) (w 0x36ee3cf87d89b6f 0x116c29b8a2d0035 0x19643058609181a 0x14a42d8855a945b)) (q (w 0x21d436986a30e16 0x18ac3358673145a 0x8446db847104d6 0x17c4366821310de) (w 0x18e4435863b10ce 0x84c1088376945b 0x1b24516885f06ef 0xd74423863b10ce))) (q (q (w 0x35f42a04db78682 0xacc36f852b1b8f 0x182c304823b08a2 0x36dc43a8a110cb2) (w 0x21bc1058a2d10be 0x17c436483f10682 0x18e4435863b10ce 0x15421aec35d108e)) (q (w 0x83c4ff43f192ca 0x1b2c63748678422 0x36de11d8a84945b 0x31726e4c1f1086d) (w 0xf7421a8b230656 0x3176363886f0416 0x82c62e86070869 0x335a303c3dd10de)))) (q (q (q (w 0x219c429860707ea 0xa32303c35d109e 0x219c4274c5d845a 0x1c54303486786ba) (w 0x181c43388528c0f 0x1b4c2dc870a8c0f 0x374632b86e89b9b 0x36ca49bc587126d)) (q (w 0x9746224db39b96 0xd7466b884e988b 0x14a409485649b97 0x176c2d886a306e6) (w 0x7ac43188290b1a 0xfd421981cb03f2 0x84410786d31b96 0x214c30388750426))) (q (q (w 0xd7442786cb10ce 0xcac6228a6d08e2 0x11c4365886f0416 0x1c2a6e5c86710a6) (w 0x1b4c3518529170a 0x18ac637866b00c2 0x21d410982110c62 0x11c41ae86cb0c0e)) (q (w 0x17c457a42139b96 0x84e6e588470426 0x3cc08e8ad91051 0x7c40b8860710ea) (w 0xdcc09481331016 0xd744278211041e 0x84c42f886710a6 0xd760f887468427))))) (q (q (q (q (w 0x181e36483cd1961 0x36ca3a3c1cd02d5 0x1f0257ac6c900fe 0x1b244738b2d164e) (w 0x25fc146829500b2 0x214c437820b0c0e 0x1fb2473c23510ce 0x46441480930e8e)) (q (w 0x239c07980330f82 0x1a402c8af51016 0x181c4bf8295051a 0x214c437820b046a) (w 0x84c4358ce310ce 0x82e109886b1b8a 0x84e13184750c61 0x213a3e0c22f0529))) (q (q (w 0x2a5c42547ed86e6 0x15e454d48678416 0x20a41da835090d7 0x84410481ff10a6) (w 0x2624105884b041a 0x43c414486f8e26 0x212c2bc85a30a86 0xddc43a886f0416)) (q (w 0xdde433880b0a56 0x254437c14702d9 0x239e04a816c90eb 0x21d442783730252) (w 0x214a43ac211041e 0xa0c18084190866 0xfd4094816d00d2 0x8441078cd706e6)))) (q (q (q (w 0x5c2429c3a5041a 0x213c437808b1b86 0x21d4423835110a6 0x82c425820d0422) (w 0x1b1432c86fe908f 0x6bc01d84c908c6 0x132622885410af2 0x211e43388471015)) (q (w 0x212c106821106a9 0x211c079820d8416 0x218c518882903ce 0x14ac433880b06ee) (w 0x17621bbc20b1096 0xc4c57048478b72 0x214e27585ea909f 0x281a431c5b919ed))) (q (q (w 0x21be60484d50d32 0x1fb243ac4ff0bb9 0x25523f6c129029e 0x50c6b749558be2) (w 0x84410787ec952f 0x19ea107c37710be 0x846346869509da 0x8341bbc0f302e1)) (q (w 0x43c0f388288fdb 0x82c425820d0fda 0x219c405420b841e 0x146c34a420b8416) (w 0xf8c4d4420d8cbe 0x260048816841f 0x1e9a2f7c4470bdd 0x111c3d547a7888e)))))) (q (q (q (q (q (w 0x1eb622387ac8f57 0x223f6c4c51b11 0x1c54107480b99be 0x205e3668b18841f) (w 0xf92414ccdb0011 0x1b1462043e58d92 0x217e367898e9097 0x32c2433c6411b15)) (q (w 0x163c48e498f8d92 0x2bd65fd8008923b 0x2df258cc6c71711 0x7a46444b278d5e) (w 0x2e263898ce096fb 0x18be31786b10c65 0x309a319c3450ff1 0xfc63547f98b1e))) (q (q (w 0x18ec47f4bfb8916 0x18dc4014c278c72 0x88c4c04c419002 0x32c61168bf29913) (w 0x335e2bd85850935 0x3d610580ff01e9 0x229a07fc01b188d 0x1eac3514c4782b6)) (q (w 0x8a6114835499b7 0x1a523cbc20b0f2d 0x266a66fc661064e 0x1f4a4cdc6dd0b3a) (w 0x131c37e47b58f6a 0x14cc096855299c3 0x33de29085e699c7 0x35be1c5838d06dd)))) (q (q (q (w 0x15426c4c13302cd 0x240c6084d8b8b72 0x19841f386fc9823 0x370e09685509b67) (w 0x371603f825f0521 0x49e009800d024d 0x71c0e481e70319 0x4d419e83729b97)) (q (w 0x163c52985409ba7 0x1c7439f81129bab 0x47c65b473f8416 0x50c08b8170996f) (w 0x51409f88189baf 0x376e04a82929bb3 0x1cfa429c8530bc9 0x37760998135026e))) (q (q (w 0x1baa6efc5a30dfd 0x7646454de18776 0xbe416a8da09917 0x70c4c381a70352) (w 0xdbc028813a930f 0x16c2ae4da186e2 0x11c4571405b80ae 0x16f43854ae38d96)) (q (w 0x24bc3864de38db2 0x379e3d1846a9bcb 0x178c6f4c5790a85 0x16f42df898c9bd7) (w 0xcdc3804ded8416 0x147428880109bdf 0x177425a85da8a23 0x29361058a4c896b))))) (q (q (q (q (w 0x22f2578c20b15e1 0x82c38e48bd8416 0x2e105800a8e3b 0x2832390c20b0e41) (w 0x82c3964a0d8416 0x1c8e10587228e5b 0x1dda394c20b0e51 0x82c3bc47778416)) (q (w 0x1dce10587728ef3 0x1dba393c20b0e4d 0x82c150476f8416 0x2fb61058bec8543) (w 0x30c25ccc20b1731 0x82c4c64c318416 0x2e5e1058b96931b 0x2fd25dbc20b176d))) (q (q (w 0x82c5c64bf58416 0x321e1058c86971b 0x22aa6c7c20b1b1d 0x82c6d248ab8416) (w 0x36661058d989b4b 0x27da105c20b1b55 0x97c1494dab876e 0x1db412b4df180fe)) (q (w 0x18dc459476d8e52 0x1ca43bb4df39162 0x1ec4184898c9beb 0x37e62f88b769bef) (w 0x37ee47582231105 0xaca6fec67b0d1d 0x1aec36f838304b2 0xb1c3474dff8d5e)))) (q (q (q (w 0x1c743984e0185a6 0x1ca43b2473180ea 0x16fc3884e038456 0x16cc2bd85da9c0b) (w 0x38262dc87109c0f 0x6c00880171031 0x145c3454e0b91f6 0x1cb424d4e0d8cbe)) (q (w 0x16942ce8d9c9c1f 0x108c1fb8b969c23 0x75c62b4e13883e 0x2c741a287e698af) (w 0x2ba45764e1586c2 0x94c2018a1a95db 0x1b3c0aa855e9c2f 0x196434a4e198a6e))) (q (q (w 0x6cc0d74e1b8a42 0x131467041b3835a 0x1bf436e85a899c3 0x88c1aa45a98df2) (w 0xa4c01a828c9c3b 0x297610b8a5c9c3f 0x53c1c04e218c5e 0x380a711c6c10d66)) (q (w 0x38961a883530056 0xb3616b82cd0871 0x26344b482e51435 0xebc2c785811b1e) (w 0x1c844bb4e278782 0xa8c15583ec92ef 0x1cfe06b873e87db 0x2ac2714c2e10ce1)))))))) (q (q (q (q (q (q (q (w 0x34a2715c593021e 0x4cc1b84d298d9a 0x18d2717c3351c5b 0xcac4464e3184c2) (w 0x69271ac63b1c67 0x1e5404880e9014e 0x280465e817702e2 0x42408788251086)) (q (w 0x3a625182a701e6 0x192432585210d15 0x1be271cc42b1c6f 0x38ee324864f0d8a) (w 0x150a6fcc6cd1bf1 0x14ac4878e3d8b0e 0x301448188f11c76 0x10ac326864b1c6a))) (q (q (w 0x38e470580e9084a 0x10a425684a90946 0x1b345bb40e9884a 0x2dde232862e8853) (w 0xdd4350824919b2 0x38e6325813306e2 0x346e326864b1a35 0x192c31680650c55)) (q (w 0x38fe35a8e3b8c9a 0xd8c36180e70f29 0x3906326864f15ee 0x1b24721ce351821) (w 0x12a42518e3b1c82 0x3a44518425095a 0x46456f88429c83 0x1e7c2354e4581e6)))) (q (q (q (w 0x2044a34e478f52 0x1e5471c8825028a 0x23c4487852b1c8a 0x1be457b8363116e) (w 0x390435286cd0d96 0x10ac1fa86490c9e 0x1be607488a3084a 0x192c6024e399c7e)) (q (w 0x346c6c64e3f8c9a 0x38b4412811f06be 0x38e43ca8e3f11e2 0xccc1a28341116e) (w 0x3a445186f90d6a 0xfd432682ad0c96 0x1ad457b40e9884a 0x53c1c146f98d4a))) (q (q (w 0x128c31b8c109a37 0x38ca716c4ad0952 0x3a44848e338c72 0x5d4071817681d3) (w 0x38fe1278a1a9c73 0x22da720c10902cd 0x33341c04e4586fe 0x33341bf4e4986fe)) (q (w 0x57a666c3411226 0xab413683290172 0x2a42725c0e90952 0x23c4366862b08ca) (w 0x2424325864d180a 0x9245bb4e4d9c66 0x22dc0998ba90aaa 0x38dc70585b91c9a))))) (q (q (q (q (w 0x36743268c0511e2 0x242425184a9095a 0x155271bc64b1c66 0x1cb46f34e4d8266) (w 0x393e0998d849bcf 0x18bc3668465116e 0x193460288f10c5a 0x367471989090c96)) (q (w 0x394625184a9095a 0x128c25484ad1c85 0x114469083629ca7 0x394c30586090482) (w 0x1ad4366826d001a 0x192415682a70d4a 0x30144788e37085e 0x38cc484864b0c9a))) (q (q (w 0x874305442f9ca2 0x228c19986ad14fa 0x361409489130702 0x119460288f10c92) (w 0x390c326864b0c56 0x39442178e3b04da 0x38cc48480e9055a 0x128c25484ad1b3a)) (q (w 0xdcc3508cd8885f 0x119445b81331a43 0x18b4315824904c2 0x192c3268c0511e2) (w 0x2ea42d88e4a9c87 0x4cc218824904c6 0x10bc72186cd116e 0x128c25484ad1b3a)))) (q (q (q (w 0x193460288f11c6e 0x392e71989090c96 0x155405c85b102bd 0x392c317846508ea) (w 0x4cc1948431055a 0x10bc72186cd116e 0x30144788e3701d2 0x38cc484864b0c9a)) (q (w 0x128c25484ad1b3a 0x182c6c8860882bf 0x193432482a7085f 0x9b45888d848863) (w 0x18b43158e3b08ca 0x240c21886a50d5a 0xcac60288f11c6a 0x24241a680e9055a))) (q (q (w 0x10c6325864d1c66 0x5b2251c5330d45 0x4d42a84b118236 0x1b340a389129c6b) (w 0x45c08f87949c6f 0x372a563c475158e 0x390e009806300be 0x45c725c13f02e1)) (q (w 0x18402e8dca9ca3 0x39442254dcb8026 0x7c44398e519946 0x10c44514e5382be) (w 0x16c47214e539ca6 0x3a425682b1129a 0x11ec478846502be 0x3a671989091ca6)))))) (q (q (q (q (q (w 0x2b9e1d28af315cd 0x390e2bc86ff121d 0xd8c079854315b2 0x23c4421852b15ce) (w 0x1a9435a86cb124e 0x18ac32482ad0c9e 0x193432584311146 0x3a4719890902be)) (q (w 0x10840b1854281d3 0x178c489857907ea 0x39442d88129104a 0x21cc295854f0aa6) (w 0x3a446484650602 0x178c2d8894c82bf 0x228c1db86eb0af2 0x11c447881f702be))) (q (q (w 0x19343168e3b04da 0x2324389890f0da6 0x192c32485270d16 0xab415380e90662) (w 0xb46ee415f88ca 0x14ac6c28deb0a82 0xef41db85e30af2 0x108420e85b10396)) (q (w 0x22dc47883fd12e2 0x11940af86cd0d96 0x1c4c487830111be 0x1924293868b1192) (w 0xa9c07483310c96 0x72c50f415f855a 0x18402e84210b62 0x22dc13683fd12e2)))) (q (q (q (w 0x1934315862f0d9a 0x2324389890f0602 0x192c32485270d16 0xab415380e90662) (w 0x18c02f8a1e8863 0x57e0af843095cf 0x10c60e481e90319 0x4c030805d038e)) (q (w 0x1b2c20a826d0ba2 0x192c315862f0d9a 0x193425684a90562 0xab4153833102be) (w 0x10c45734ddd81d2 0x12b4009806300be 0x17e15682b1082a 0xc04218c1cb1305))) (q (q (w 0x112a6f5c0e91192 0x260a719c03f01ca 0x16e42aa4e3b83ba 0x70c7198d2c9ca3) (w 0x2442478e510252 0x14946f58e3b104a 0x21cc2a585d100be 0x23ec18084ad0952)) (q (w 0x2324153833102be 0x105445b8ddd08ca 0x174607482ad0562 0x23c4365847b1b19) (w 0x1934156864b0ba2 0x11c46ee45d19bba 0x2440a38aba9a5b 0x1ab46ac86fe9577))))) (q (q (q (q (w 0x774324864f0702 0x36360948d849ab3 0xe942114deb88ca 0x23240ee83011ab2) (w 0x37ac21083f501d2 0xc0455d882503ba 0xa9c19885b91192 0x1a2c38d82ad01d2)) (q (w 0x1b3469688f10a4a 0x23ec324864b0ba2 0xab4153833102be 0x112a0afcddd01d2) (w 0x7ec0b7811b022a 0x174626b8e0e8663 0x23c255dc3011abd 0x193432585b9180a))) (q (q (w 0x25ac3054d2d91f6 0x192415882ad1206 0x192c214496b8c9a 0x4a419844298c9a) (w 0x119402f88f11ca2 0x21cc316862f0d96 0x209404781d71086 0x10840ef880503ba)) (q (w 0x192c21488b707fa 0x232447d83010c9a 0xdba02fc15f01d2 0x37761248d599392) (w 0x22dc69683fd00be 0x3a4464815f0852 0x112c090818c80bf 0x1a940e1862b01ca)))) (q (q (q (w 0x72c094835f06c2 0x10841ba83a50666 0x10541fe8d5f13fe 0x192c1248263050a) (w 0x12b415882ad10e6 0xdac0af83010c9a 0x33620c6c0e91192 0x2092256c1331766)) (q (w 0x10840e584ad158e 0x1b2c23288f107fa 0x192c0c6862d0c5e 0x23240af83010c9a) (w 0x1a946ef418d81d2 0x92448788430c5a 0x286c1d283b7076a 0x1924325864f083a))) (q (q (w 0x3a446483010c9a 0xff402f818d1146 0x157a02fc0e91192 0x10a445b418d938e) (w 0x265a02fc15f00be 0x1b34718487387fa 0x18ba4cbc64d0c96 0x9245404ac78c96)) (q (w 0x23244cb88b7158e 0x17c2d8815f01d2 0x23c443988b6932f 0x265c23284710852) (w 0x23240af805f0b62 0x51c4a1405f81d2 0x21ce196880482bf 0x3a446488fb03be))))))) (q (q (q (q (q (q (w 0x243c1db88a29287 0x210c4128ddf1932 0x20144cbc1d303b2 0x10841d28943065a) (w 0x192432783fd1abe 0x1a9407488c90602 0x193c4cb4ac78d6a 0xe9435a86a50c92)) (q (w 0x3a446483010842 0x176c48b8e42932f 0x265c47d89430b72 0x1a94324864f074a) (w 0x21cc20e86cf11e2 0x22dc07488c90602 0x7644394943958e 0x3a44648da7104a))) (q (q (w 0x2324180842307ea 0x15e4431487381d2 0x243c6ef86ff11f6 0x193c1da83b71086) (w 0x25aa4cbc3a50c92 0x21cc4cb88a30c6e 0x250c1fa8da7104a 0x2b1c45b86cf11e2)) (q (w 0x17c48480e91192 0x21ac37f48738d4a 0x243c362852b0c12 0x192432783a5076e) (w 0xcd4722486b8c9a 0x250e10e83510666 0x12340b7806308f9 0x6bc49080c9011e)))) (q (q (q (w 0x3cc2bc8843104a 0x26f453a8e2b0212 0x1b14228890f07de 0x72c4a1860b0c1a) (w 0x21ac20e842307ea 0x12a415882a70a96 0x21cc180864d0c92 0x3a4464805f069a)) (q (w 0x6bc19689208193 0x38ac2bc80f31086 0x243c1f78a75170e 0x182c30686c508a2) (w 0x108c1fa81cb1286 0x192415882a7083a 0x3a446483010c9a 0x50c3ca42a7869a))) (q (q (w 0x4244128173029a 0x11442bc854901e6 0x182437f8289046e 0xedc48786c50c16) (w 0x32447882a7074a 0x21cc32686490c9e 0x242471680e91192 0xd041bf40c980be)) (q (w 0x240c364896a854f 0xfbe45186370563 0x32602f89090192 0x193e1d383b30ef1) (w 0x1a2a435c1470705 0x1cb43d148738a4a 0x250e1dd898c9243 0x24224b5c72112f9))))) (q (q (q (q (w 0x324446805f0c72 0xfd409483868193 0x265e0ee842092fb 0x1dca563c1150f29) (w 0x16043734bb38ec6 0x5242ae4c998daa 0x1a9435a83609a5b 0x164143826e9bbf)) (q (w 0x35360328d4c850f 0x193432482850c15 0x1de43f04e2b8192 0x38ce142860c9c63) (w 0xedc0aa89930839 0x243c139847d0f2a 0x1a9435686c500ca 0x38ac4518975119e))) (q (q (w 0x18dc44689030562 0xa1c18084a90c72 0x17c48482ad0192 0xa1e47d80e91192) (w 0x366a254c5871b55 0x1b14228890f076e 0xac47158e331146 0x19242fa8639111a)) (q (w 0xa1c02f89090192 0x242471680e91192 0xff4388405f80be 0x3a610e83588193) (w 0x321a143c3f51b4d 0x1dca6d5c10501ee 0x192c3464e2b971a 0x3932716c05f0c92)))) (q (q (q (w 0x76c5e34e338b72 0x1a3c27f8525100a 0x23ec324864b00be 0x232438a890f0e32) (w 0x390e06f86a29c77 0x1c2a722c33b06dd 0x38b2726c5bb0cda 0x3242716c8251c76)) (q (w 0x1f42648c6e3082e 0x4241ac4e3b8e4e 0x394e2df849a9ca3 0x192c648837b11f5) (w 0x1a34716805f0c92 0x324602f86490c96 0x13fc602899f11e1 0x192c31c868f1212))) (q (q (w 0x223402f864d0c92 0x1c4c47d8e2d03ba 0x1a344128c91121e 0x267e02f86490c96) (w 0x24240b5810907dd 0xfbe325864d180a 0x366472aca150a89 0x228c2c28cd7141a)) (q (w 0x1ac48486370562 0xfbc602880500de 0x237c326863f0a4a 0x1924325805f0d1e) (w 0x15a42dd85b911e2 0x1a3c27f85df0bba 0x192c38988fb03ba 0x1a34487805f0c92)))))) (q (q (q (q (q (w 0x192c7168c91133e 0xfbe412805f0c92 0x2e6231fc3f91841 0x9343914825981e) (w 0x4c4396424d8ee6 0x301448448df825a 0x303e22889bc933f 0x4cc02580491a41)) (q (w 0x5f61c9817c9923 0x107a1c9c76f0ed1 0xe4c12b4d2187ea 0xffc1fc87768727) (w 0x395e206843a9c5b 0x34da72cc52b1ba9 0xdd269bc7170b46 0x192c1bd4e5b8492))) (q (q (w 0xdee47d805f0c92 0x14942ee81df1009 0x2c42402c37b09fe 0x162c62948fb8112) (w 0x397609b872298a7 0x107450d827706a1 0x3684005874884ef 0x1d261fe8e3e8017)) (q (w 0x2b1a72fc4ff090d 0x2ada563c3ef0236 0x77c69a4ab78692 0x34943508a309a6b) (w 0x23c42dc88049cc3 0x18e4484868f180a 0x1934324864b111a 0x34e2402c37b00be)))) (q (q (q (w 0x39843ca8843022a 0x228c04a8295046e 0x242431b89030562 0xfbc02f84291be2) (w 0x1a3a158c80506f6 0x75c2c485df09fe 0xdec02f86490c96 0x240e08e8d388853)) (q (w 0x1fc63e490987de 0x17c0798ac71302 0x4443914ac787de 0xfbc0f388e698fb) (w 0xff450d8249158e 0x10a442189091146 0xac640282b1116e 0x1c544878587108d))) (q (q (w 0x192c347868d09fe 0x23c41bd805f0c92 0x267a214c2b11192 0x1926326864b0c72) (w 0x19244468095128d 0xac4464842907de 0xac40948d8a8563 0x9ca1bdc37b0a56)) (q (w 0x22343ca8e1f180a 0x19240a7814d0286 0x192c158837b11e2 0xfbc02f864d055a) (w 0x1b4098816680bf 0x10840c9841c855b 0xdee4908db08563 0x10721f7c0471b09))))) (q (q (q (q (w 0x10a63ba8391071a 0x192638985a3189d 0x153c325c4dd12bd 0x1ee42cb464d8b7e) (w 0x2b423e47958f0a 0x1ee624480d309ea 0x11aa325c4db0c95 0x1e8c3dd8597092e)) (q (w 0x5ac09888df039e 0x1194245806902ce 0x210e6d8854e900b 0x22362c086d50dd5) (w 0x364a451c6550dd1 0xe443ba48b787ba 0x166c2d08bba8723 0x23c646f8cd69193))) (q (q (w 0x382484c06d02cd 0x2e9419e81cd02fa 0x1d5439c872d00ea 0x12e422b8c910936) (w 0x15144968d890ad6 0x14ac66c84db0a86 0x33da070c1331232 0x5f610287170b46)) (q (w 0x1ce637f86d10e15 0x1d563e886d71ba1 0x1e0a487c6d70dd1 0xff438649218b7e) (w 0x2b1e0128796933f 0x59c26d80251429 0x940b54c4f8aa6 0x24642b58c4e9b17)))) (q (q (q (w 0x14ac2a185450972 0x364e3118374989f 0x379c1fe8db19bca 0x1b941ac4dd189b6) (w 0x398e64a88c69be3 0x1e22732c6410c8e 0x1dd2733c3c90542 0x16f47294e698e52)) (q (w 0x89c1ac4e5391be 0xeec4514e6b8766 0x7cc38989889147 0x39be29084849cdb) (w 0x18ba738c11d13d1 0x1e842f749df93be 0x243e1d5890e8f43 0x28543a680030271))) (q (q (w 0x15ec25c800919ae 0x39ce26e8e468273 0x2d1a73ac4dd0e71 0x9ac3184b4780be) (w 0x1b4460d83809cef 0x85c1594c1b8d5e 0xe041c184070816 0x19143514e7980be)) (q (w 0x28a44864e7b8c8e 0xecc1ac4e7d8c82 0x1b6424d4e7f843e 0x1c4438784dd0db3) (w 0x3a0e2008c009d03 0x88c19a821f0c25 0x19e05680668c27 0x3a1636d838b0e1d)))))))))) (q (q (q (q (q (w 0x26222f7c7a50bdd 0xf8c4534e8783fe 0x16043d44e899062 0x168c41e4e8b8b1e) (w 0x19643064e8d91ea 0x151425c87969d1f 0xb9c0554e918a86 0xe940748b6e85cf)) (q (w 0x3a1a074c6591316 0x1c544604b6f8b46 0xe40764e878e26 0x86410b837e81db) (w 0x93c3838cda9d27 0x206266dc37306e2 0x1c4c44d4e958296 0x11643ce87649d2f))) (q (q (w 0x32fe02e8cbe9d33 0x22ba74dc6b70c11 0x4d45d14e9d8e26 0x3a7e0168de69747) (w 0x107a750c24f08d5 0x2f6a0cac199032a 0x227444f893d0d8a 0xace02f82b28333)) (q (w 0x25124edc05f13b5 0x17c42c494580be 0x1cbe02f872e90b3 0x290a51bc05f146d) (w 0x17c50e4a4380be 0x29be02f8a6e943b 0x2ba2536c05f14d9 0x17c54f4ae980be)))) (q (q (q (w 0x2be602f8af8953f 0x2cda57fc05f15fd 0x17c4d14b3780be 0x2d6e02f8b5a9347) (w 0x28425b0c05f16c1 0x17c0084a1180be 0xda602f83688023 0x2e2a4cec05f1339)) (q (w 0x17c00b4b8b80be 0x6e02f801a802f 0x30ea5fcc05f17f1 0x17c56a4c3b80be) (w 0x316602f8c5895ab 0x28ca58bc05f162d 0x17c6124a3380be 0x26fe02f89be984b))) (q (q (w 0xf3a586c05f1619 0x17c6d143cf80be 0x25fe02f897e9b47 0x367a69dc05f1a75) (w 0x17c61a4d9f80be 0x144602f8510986b 0xd724c3c05f130d 0x17c07f435d80be)) (q (w 0x2bb602f8aec81ff 0x2972710c05f1c41 0x17c6ff4a5d80be 0x37fe25985de80bf) (w 0x25da74ac1411d29 0x2f3a751c00901ae 0x7e440e4bcf8dae 0xf6c5ef4ea583e2))))) (q (q (q (w 0x2cda753c8af1076 0x4441b4ea98e32 0xe0465f81c69d57 0xd040a3840d06fa) (w 0x3ab60ab837c997f 0x2f2a757c3fb0eed 0x316c1b44bcb8e4e 0x4400d87e286d3)) (q (w 0xc6c33a8b0e9d63 0x6c3ed4b0f84ce 0x6c00b87e49d67 0x7ac3f54eb58022) (w 0x395a5dccbb903ea 0x19ac3494eb78656 0xf6c10289849d73 0x40c538835e9d77))) (q (w 0xcd46d74a7181e6 0x2d6a75ecd991b5f 0x3afe38c832b1676 0x3b060f581f91075) (w 0x3aaa761c25914d9 0x182a755c01b002e 0x762c2310cba 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,548888),(5,1744450652739608897723787269685252),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,515044718053547161499015979150),(27,108312164221061),(38,14508290530588405591506951),(45,122060220211335),(47,76473819180403598646591638),(51,7305658333200229924999),(60,10268844167),(95,151043193563002863555249766407),(100,60479448293431),(102,53199119357155448965890183),(108,1270046982634954773),(112,262473816915476624305398423572),(116,77380587539282838314983444),(118,98967322140813),(120,9039706321523815121043),(122,14942159953224739758086),(127,981897982156251301),(147,98966516703367),(156,17614299425298978507690505293988552710),(175,123707340300424),(190,1139534415682609309),(194,8080475631340185878675),(198,9076798001592157913238),(202,418870503634346005),(204,76471790025018298937933876),(205,1031424932129833108),(217,8228238752157111845004),(261,1182075622925584638699248678375628351238979588),(262,1153060607928934576),(263,139101979811997),(264,1153051262415405230),(265,1108012517094137991),(276,454892702778163205),(277,10773348923201055662084),(288,810742502202318980),(289,1026919682631073957),(290,1026915284316102788),(291,1026919682631049348),(294,17613609726801645310645872814238875652),(299,10847144907794660253702),(308,8412530502476195242009),(310,819750800968704134),(311,1035923583082487942),(312,1035927981128999046),(313,1035927981531652230),(315,19647332235249081842548777),(323,100616455266367),(336,1806001728584532012),(339,1107989974220185766),(342,391835709247488007),(344,292768063861006357),(345,102266259734690),(358,9445800424966601416864),(371,1216014784571498502),(408,492749102924242514252317917318),(415,15089697890763104739346),(430,7121289985950399873177),(431,103366241058964),(436,5192923329947593612037680822288544),(443,87971199107093),(445,30830597092504843537399812),(446,104465886920854),(450,99517413433477),(456,14905252968024146075666),(457,262474118076930293647676858374),(463,981889732597473426),(472,68725651234845),(487,1153027618351849617),(498,1031424932129906845),(502,864795044384989340),(503,47833453502471),(504,60479448473622),(532,122103906101030099490308114),(535,73753182891143742128226472),(536,88515048562736),(543,80273342496835),(548,887298196832829572),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(556,1459221259950268420),(561,125358017388676),(565,1468229558850871302),(572,74357129229057803783684231),(574,1035945575865442438),(586,562980193548083220),(589,15053020595190753755202),(591,923326993851793540),(593,549493036447842323),(594,932334193106534532),(596,68725986828341),(597,986377388634980484),(598,391851654649405465),(599,119860593524899),(602,53332622811168),(609,140753461944496),(612,626473225010992263165352509522),(623,5839118351),(626,1153027620231151785),(627,4058707082415199346758),(628,1040432130579267720),(632,131407076245681),(648,1013429776952729733),(668,9224227824150620029075),(669,119861130453138),(683,69521167678161807717236870),(686,122060220711062),(689,123709488226454),(693,6376087572),(697,1153060609606852828),(703,53332421115933),(724,633901773675279406684966453404),(725,138553499295900),(727,53332622712861),(744,2150170653798360943369593620054020),(759,262474119626695511910847709250),(761,15436906723),(771,1031430430090764457),(774,129757741613220),(777,17613609726801645568886776846857846788),(791,130857387475110),(793,1031423831812808851),(799,7382507579),(804,9335065910730000933012),(805,8389255239),(806,68725315878991),(807,15089914069593136472110),(811,1639370194458083372),(820,1135037413527748780),(824,1648378493358686254),(829,131407076245678),(835,135254628819094),(876,15053097165180512075842),(886,68726725247036),(892,135802303979653),(894,1153060608667254972),(896,32988906012697),(910,1751936540138848260),(911,8191210140627708854419),(912,1769950938648330244),(913,1787965337157812228),(914,1153027620096827559),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,74357940741665912989597844),(920,19948751844240868136501252),(922,3252489),(923,3318025),(924,76473561164703736517214302),(925,3350797),(926,3350799),(927,163423802254450953630540414980),(928,3252501),(929,3186967),(931,130618134431408136),(932,463906499438485545),(933,1153060608666992819),(934,3350807),(937,3318043),(938,117270416639039205540323372),(942,3318049),(943,3350817),(945,3252517),(947,3350821),(949,3252519),(950,252559716987521837668862312452),(951,1769972931565568044),(952,14757656497436332810258),(953,1783483730447679532),(954,14905230450026009223186),(955,1819512527466643500),(956,1842030525603495980),(958,14462468055461750177808),(960,14352044320389790793794),(961,14499618272979467206722),(962,14794766178158820032578),(966,3350845),(969,3350847),(970,2515281263158786803703400460992540),(971,30225949706249592599789572),(972,3219781),(973,3252549),(974,3318085),(975,3252551),(976,179776997064803),(978,14942340130748496445506),(979,218259904036963),(980,14610298737421724516418),(981,224307217989731),(982,216060880781411),(983,3252585),(984,32039854998555396720312336),(986,2990417),(988,569517103277352646072343863432),(991,3318111),(992,792728653515522181),(993,92919471218838),(994,80273342496875),(995,756685010740740136),(996,1026900988382969956),(999,864771401797632064),(1005,1134987379439861884),(1006,963850593599782998),(1009,819735405523927094),(1010,1035908187637710950),(1011,684627416702812184),(1014,125359158239381),(1015,657604719426961424),(1020,8389271629),(1021,1153060604975915181),(1026,17904777842357027972801744177490369910742444048388),(1029,548917),(1035,127005875388591),(1036,1008886589873487968),(1042,227806961568845110963672760324),(1044,5839020087),(1051,810728206269186100),(1057,98531217857769513719308294),(1059,53332488675408),(1061,1153060608197230779),(1063,7674633757517434462344),(1065,1153045214430617760),(1067,13758922888),(1068,1040435979809554582),(1069,1031424932129874068),(1070,7084373967159050666048),(1071,968374537145360519),(1073,436899747228819481),(1075,15053034108739421585474),(1077,1107986125593821337),(1079,436896998047211552),(1081,140753462198417),(1082,114905475432480),(1088,127008693756039),(1094,8389353532),(1099,1134992872366907445),(1105,563017030409134125),(1108,1108007568822427798),(1109,2150098844208105591415719610859524),(1115,1139514621720789020),(1118,2150098844208105591415721020260358),(1124,8302030241949530955840),(1127,125909181988997),(1129,7268841412844082880644),(1131,1040455772025577638),(1133,1040455772025577641),(1135,15089828501747556081668),(1136,5192923325413826708133835431026844),(1137,1153052361860325581),(1139,761196308224721044),(1144,2150175606465433819537749336842244),(1149,6235720159176139391109),(1153,815244451823952022),(1156,184661330094096391),(1159,68726725025851),(1160,463924093772251215),(1161,1107989974220185750),(1162,846776247090651269),(1163,8389378110),(1164,6308945942),(1165,8255144004),(1166,8389435469),(1167,6308913214),(1168,118780872914772391302365250),(1169,1103494072113733764),(1170,32989040255001),(1171,9002880402216092672153),(1172,131401304367238),(1173,130857387319462),(1174,391843406298685460),(1175,67624126308374),(1176,1013432525396541492),(1177,423386197889835033),(1178,34088551882774),(1179,68725987008532),(1180,84122774044758),(1181,270245118056046617),(1182,1067452076055625780),(1183,9445872512251077689564),(1184,1134995625105686592),(1185,20771337592410081520240230993746149422),(1186,106115691282594),(1187,106113140965512),(1188,12950091770787864870978),(1189,140752589668572),(1190,6308945990),(1191,1013394038865428616),(1192,689133215487361088),(1193,1139544861513105604),(1194,1040457422433869993),(1195,68311392817365298125914152),(1196,68309917077839400690581528),(1197,968378385771675798),(1198,127008023134358),(1199,8389509214),(1200,68725785616399),(1201,1108003719927685270),(1202,7382745171),(1203,968383332164452484),(1204,8389509182),(1205,25994340200031293565616132),(1206,10738671751),(1207,67076518060087),(1208,68725785501751),(1209,125359358795872),(1210,15101116552),(1211,19949268380100378662846468),(1212,7010469897823791005838),(1213,1112523260997050516),(1214,9076622340864583655447),(1215,869296994543542434),(1216,30240126828564),(1217,35737819283488),(1218,1153027620096778400),(1219,4503239674595355761083128193663124),(1220,140752589652128),(1221,1153060608197492924),(1222,262470492037476332793191841836),(1223,1031427681311695017),(1224,1098981675319402643),(1225,1107986125593690175),(1226,9445872513898734166197),(1227,436884902143983641),(1228,855784545856962695),(1229,1153060607526084765),(1230,633901773675207329297907171490),(1231,67077591801911),(1232,13758939272),(1233,105015844151461),(1234,114905475432540),(1235,1153060607593390268),(1236,1153060606586618013),(1237,69822808711137822655037572),(1238,1071983718196240553),(1239,1107986124788383891),(1240,855784546259771542),(1241,869294245496037512),(1242,1134990675491397656),(1243,106114214822024),(1244,725165861937872960),(1245,11342733448),(1246,5839028244),(1247,1031448024155627655),(1248,123709488152726),(1249,6510305342),(1250,139104194699489),(1251,116010759012502),(1252,6308741171),(1253,9445872500154973159629),(1254,1153060608801546416),(1255,4563820564),(1256,127005405552775),(1257,9445872513899069612189),(1258,131407076188334),(1259,1071980420332527792),(1260,14966276206),(1261,9445746390018014355616),(1262,9224371956933029240979),(1263,1040440376714575934),(1264,1153060606787821737),(1265,436896996973273110),(1266,968374537145335958),(1267,118208439959606),(1268,1139511323186667668),(1269,106114214838408),(1270,9445872482559699689625),(1271,35738154885152),(1272,32989040254996),(1273,68725986730013),(1274,720660063086346385),(1275,8389361724),(1276,8389492796),(1277,15905824828),(1278,1153060607929073821),(1279,35737819299878),(1280,87971467567237),(1281,1008928926440472731),(1282,74357940935341591244529842),(1283,53332153090118),(1284,45633759518740),(1285,274854729019115366590001463342),(1286,32039596730626465721270276),(1287,6752237998240103989380),(1288,1139514621721690274),(1289,32989040255012),(1290,262473514794756239832709087236),(1291,139102919516317),(1292,9335151505515361181892),(1293,34088551882790),(1294,1139514621251829917),(1295,67102467358087024095707278),(1296,75566866777478066511241399),(1297,9003074083391569363026),(1298,9002835366219214913669),(1299,1139511323186667653),(1300,8389492828),(1301,35737819324454),(1302,69823804979448935307608198),(1303,50583038238749),(1304,53331817308189),(1305,9445602261083559821469),(1306,9445602264932790042685),(1307,1153027619291414685),(1308,98966515687445),(1309,73752924623181822760534108),(1310,8255143956),(1311,6174433300),(1312,50581091942420),(1313,9445868003702573760684),(1314,8191210155471317213334),(1315,563017030409355333),(1316,184665178586136593),(1317,563000535318700057),(1318,36876148667408660526800940),(1319,130855843790957),(1320,83015275585556),(1321,563017029805252677),(1322,9999974468),(1323,1098981675453816996),(1324,869295345141883030),(1325,130307430416582),(1326,1040433780048076967),(1327,8117414171977224265868),(1328,30240126828569),(1329,9003042535651304448173),(1330,1099004218326949925),(1331,67623992074260),(1332,58035080926042198873800729),(1333,68726725246996),(1334,869298644079460514),(1335,851279847053607069),(1336,58035117846573382654697493),(1337,68725651431484),(1338,68725651308604),(1339,9224371956933029675165),(1340,53330877587476),(1341,1098977826827509908),(1342,29140413874201),(1343,51681409032214),(1344,51681409032230),(1345,66497856775238581375606917),(1346,1139536614974136484),(1347,13221117972),(1348,864776896871931929),(1349,869298094457880736),(1350,53332152852509),(1351,53331817111572),(1352,6510272582),(1353,53332622442525),(1354,436900847075696665),(1355,127008022667411),(1356,75566940623001157109170323),(1357,13221199954),(1358,247720521641435143),(1359,8301953676907440742550),(1360,9224227824150620070042),(1361,819740900598718518),(1362,30240126844950),(1363,47833453846550),(1364,53332488675360),(1365,238708374114467845),(1366,1108003719927218271),(1367,62870636653085369849487502),(1368,563000534983155732),(1369,7674624745369370738828),(1370,963862685744357416),(1371,7748456756011550802067),(1372,8523260544995784310824),(1373,97311141625911),(1374,10268885137),(1375,8523364151426109816870),(1376,86321931665556),(1377,999887088206897294),(1378,113260906021007),(1379,30225949706249592599814150),(1380,292766963879641105),(1381,7084252354570109820981),(1382,1013430876867526816),(1383,75566940623001156840734867),(1384,68727664508957),(1385,8389042205),(1386,1153027619626958993),(1387,819740897712480277),(1388,68725315444756),(1389,68725315444761),(1390,9334876759545986842757),(1391,68724979900436),(1392,7674638264415596716168),(1393,127008694296791),(1394,118210789040275),(1395,67102725657544451289251975),(1396,869298643609600157),(1397,9003038032051945513128),(1398,77379554359460933263442077),(1399,1107994922022486151),(1400,33551491928950896100589612),(1401,8389099549),(1402,1581123),(1403,1098981675319574661),(1404,77378373722804218773110941),(1405,1153045214430601376),(1406,1153060607928934560),(1407,1153027620096721056),(1408,1153045214095081632),(1409,118209782243481),(1410,1153045214095073440),(1411,9076870067985174544455),(1412,846776246755106969),(1413,68725987065888),(1414,7121298999747663904913),(1415,127005875363985),(1416,5903665252851260653701),(1417,1130537659506532500),(1418,292768064666312729),(1419,1139516820879065248),(1420,77380587534779238151790760),(1421,9224227824150620029085),(1422,103366240837765),(1423,1108012517093662791),(1424,8117414171977224265876),(1425,1153060609606852796),(1426,1108012517093875847),(1427,1130530513351917630),(1428,636364051456599911014700556424),(1429,124807187701924),(1430,124806717800596),(1431,8781690634858913120422),(1432,140753462108336),(1433,127008761372838),(1434,127008962699430),(1435,9445602261084834906272),(1436,1040432131183132807),(1437,1153027619627049120),(1438,8191210148874247389329),(1439,936845490254913671),(1440,1031423832416747653),(1441,1108016912255041711),(1442,1107986125795221654),(1443,76473819180408546650243222),(1444,1040435979809603759),(1445,1040435979809628310),(1446,127007552766087),(1447,999899734335553686),(1448,8301827554674377588872),(1449,66497856797758229383905413),(1450,9335151509363249086587),(1451,1071978770998018193),(1452,435805372385088021483240956039),(1453,9445746381770133438626),(1454,85772108734599),(1455,134155788370125),(1456,1139516821281816738),(1457,9076838540032023969863),(1458,1135011022027219100),(1459,1108016365720871110),(1460,810733703222796349),(1461,9298194926832661831741),(1462,9261364533069014925476),(1463,1153060607928541337),(1464,125355601207437),(1465,63777589254200074196631684),(1466,1153045214564942031),(1467,130857387212871),(1468,9445602261084499468448),(1469,532369531816794499237045960839),(1470,515041091276020755919761637440),(1471,923346788416626824),(1472,564567155770944677131247132820),(1473,68723839295520),(1474,9076766473646993752159),(1475,37387422310420),(1476,1139536065151418544),(1477,869296994543485073),(1478,14647012062339038109700),(1479,869298093987987519),(1480,968371786755506323),(1481,118209647976595),(1482,50583038042137),(1483,14905446628855839596585),(1484,25994340335139282386731012),(1485,7121262956098378498064),(1486,2287643990609495269397),(1487,59929558360084),(1488,1108012517094252719),(1489,47832917008403),(1490,34088551653395),(1491,118210453495989),(1492,423386197419933718),(1493,88520819679252),(1494,6510305348),(1495,887303695062114436),(1496,6510305312),(1497,1319612968828518444),(1498,9445872510600199241915),(1499,307041168527758110209454997532),(1500,88514981232656),(1501,981897982156210240),(1502,3691388975),(1503,247725470047715335),(1504,7674638256169058181253),(1505,981902380337037398),(1506,14899929223),(1507,68725986951200),(1508,16912310332),(1509,262462633392378466706752110620),(1510,8389484636),(1511,563003834994483255),(1512,118211393142934),(1513,68725651243067),(1514,8187682863),(1515,15101100168),(1516,6308634671),(1517,1099008066954502340),(1518,127008492937426),(1519,1098981675453816980),(1520,1139542110049312935),(1521,9298127387684947132540),(1522,30239858483222),(1523,563000535318634528),(1524,68725651284027),(1525,22542136057861),(1526,32040260876464610472935428),(1527,869298644079050780),(1528,1139516820879220884),(1529,1139516820879220900),(1530,2150158270771006118223683948429316),(1531,87971199107207),(1532,1139516821214609553),(1533,125357614342280),(1534,77380587498735597255950484),(1535,876638),(1536,6308741179),(1537,6308765755),(1538,130857387704535),(1539,108864805675144),(1540,67076719501344),(1541,1153027620096893104),(1542,108312969494662),(1543,13221158932),(1544,1026940575633997924),(1545,35737349513248),(1546,968378385771700374),(1547,125358687567913),(1548,100616052613255),(1549,1130504123730542686),(1550,9076766462650871070886),(1551,67076719501374),(1552,7382483003),(1553,127008023109777),(1554,8043748802220791185540),(1555,15436906537),(1556,269902968788186869195566759980),(1557,269902968788186869195566759997),(1558,1837529677708247086),(1559,12684599388),(1560,2150168177918171692144604718940204),(1561,6174761028),(1562,626471413061253001856599474333),(1563,1153027620231151761),(1564,16040018014),(1565,5192923330552646988809733282431138),(1566,127008023117960),(1567,9261364528668149719208),(1568,126459139194896),(1569,53332488609824),(1570,1108012515215138985),(1571,968379483134885942),(1572,14942340134597927993410),(1573,14610298741271156064322),(1574,135255434059942),(1575,32040223960451868182888468),(1576,1004420928095387712),(1577,563003284902903825),(1578,53331481591825),(1579,563003286044024861),(1580,106115355779234),(1581,134153036538019),(1582,815248301188522150),(1583,74357461301979076122427542),(1584,1135007168165814326),(1585,1098984424098521116),(1586,114362967720069),(1587,127008492937366),(1588,127008492937239),(1589,125357614235780),(1590,42041825443638678169279933591151755396),(1591,74357461319984127709347974),(1592,13960265861),(1593,125358285881542),(1594,122060220588167),(1595,8523395679379461947524),(1596,936844940499099788),(1597,68724979900441),(1598,14647012061239258005510),(1599,4021840609817492029444),(1600,32946918347689637716729917),(1601,463904850171019311),(1602,463906499438460975),(1603,144296838723706290810476723457673614475268),(1604,454893802491289620),(1605,292766964148019217),(1606,9076653868811560542377),(1607,815248300919816325),(1608,391843405828792327),(1609,55531511422981),(1610,563017030878896181),(1611,4219246330294658346999938901147780),(1612,8389492827),(1613,756690507694579752),(1614,140752589545632),(1615,67102983767830900373586054),(1616,6198795139782940852264),(1617,99516540985477),(1618,9335178535360133865692),(1619,562985691710201881),(1620,6198813159129051332648),(1621,1108009217821393049),(1622,8449491581454282096700),(1623,1153047412648550576),(1624,9334921796642577686697),(1625,64985961599428849659052072),(1626,9076798001593969991833),(1627,815239503753126021),(1628,7785255666367503343748),(1629,1013431976714674336),(1630,87971199090823),(1631,67102504256082619969831065),(1632,9334921799940239065116),(1633,1099004218327867565),(1634,9076766467046702309459),(1635,1099008066954502308),(1636,824251100920053800),(1637,6678478045741919027240),(1638,74357424264358147300638888),(1639,58337423119980733416595496),(1640,140753327890608),(1641,1031423832416821381),(1642,140752589668512),(1643,15053020599040051101762),(1644,391858252256043033),(1645,1010189298707611369461237751830),(1646,35737819299862),(1647,1153060606787821713),(1648,1153060606586691772),(1649,47833453633555),(1650,139103590695108),(1651,8389402691),(1652,436878302859436054),(1653,436884899660742676),(1654,53330877587481),(1655,1139536614907412668),(1656,53332152950813),(1657,1108016365720846543),(1658,123707340431513),(1659,1153045214564941984),(1660,118211258417287),(1661,436884902009823261),(1662,436884901674262557),(1663,15101255815),(1664,114362364010649),(1665,1013431976714305681),(1666,9335065933273747423377),(1667,139103322226908),(1668,563003834994450485),(1669,123709958095008),(1670,1031427680908943508),(1671,6510272579),(1672,123708212846745),(1673,1099005318040944804),(1674,15436906563),(1675,549493036112338997),(1676,67074706038837),(1677,9076766458802244731033),(1678,1153051260939149481),(1679,130857387729111),(1680,105007723020320),(1681,999917328669024391),(1682,35737685082141),(1683,35737819324445),(1684,1040432131183288470),(1685,32988906012701),(1686,122060220711065),(1687,56631359103055),(1688,106113140965524),(1689,92919739514929),(1690,436884902143926289),(1691,1139540463197888669),(1692,92919001432212),(1693,633901773380108981306104496285),(1694,1013428127551135879),(1695,127005338443912),(1696,127008023093384),(1697,77379554490089513994952861),(1698,14430101639),(1699,125909182128261),(1700,1153051260939018415),(1701,1139544861513105572),(1702,1108003719927357575),(1703,1153052360450580625),(1704,563003285574262839),(1705,98410317651988),(1706,184665178586120209),(1707,184665178854596625),(1708,51681207705638),(1709,1013430876397756576),(1710,1040449725516931225),(1711,35738154885168),(1712,936857587298803845),(1713,130857387614374),(1714,1013431976714698909),(1715,1013431975909367965),(1716,35737819324438),(1717,391848905400557593),(1718,562985691106394148),(1719,33539064520742),(1720,7563957791726800871560),(1721,1040435979809603750),(1722,140751381332143),(1723,140753327743152),(1724,270246217769000985),(1725,140753461969005),(1726,9335178535360133562461),(1727,129757741613093),(1728,1153051260871901359),(1729,15033098307),(1730,5839044630),(1731,436884902144081949),(1732,391843405828882440),(1733,310765968152494085),(1734,10134151238),(1735,262470492037476332793527459884),(1736,887308094182588581),(1737,4095641094161963606038),(1738,1040457421293019305),(1739,1139540462862344349),(1740,1842008535035191302),(1741,68725986852924),(1742,981897982155882520),(1743,123709689569415),(1744,84023517582450822507331602),(1745,633901773896676362166604251298),(1746,170161456337575601869779096912309474443270),(1747,104465886920857),(1748,563017029805056045),(1749,144296838723706290810587421937615168020501),(1750,563000534513369133),(1751,391858251249393671),(1752,463909798443147286),(1753,1153060607593193645),(1754,123705327009940),(1755,1139536614974202029),(1756,1031423832416788613),(1757,3006791),(1758,9076667379610442653865),(1759,9076766473646994022553),(1760,9334876759545986883717),(1761,423386199231766547),(1762,824251651548455047),(1763,76473782561670214143590468),(1764,1153027620231151769),(1765,67103426624814251550908551),(1766,68726859505751),(1767,292749920375586836),(1768,1927004719782161562355063513464836),(1769,47832447107091),(1770,68727664689229),(1771,968373436425642131),(1772,1008890439305035872),(1773,96768366002329),(1774,91815529660471),(1775,135802303979684),(1776,563017029805154349),(1777,7382720599),(1778,60477300727830),(1779,30830486412040401280090116),(1780,14831730708),(1781,13355901015),(1782,262472003526792244406432153644),(1783,32989308690457),(1784,4612176961917619044372),(1785,126459139506230),(1786,262463237744553761983627837444),(1787,17614096561584327188230061121174118446),(1788,1071983720276615337),(1789,8412679160296561352741),(1790,8707899145068238733486),(1791,436899746557763616),(1792,130855843766437),(1793,247607956756593339174915981316),(1794,60478978646078),(1795,53332421566496),(1796,60479649800254),(1797,1008926177124515936),(1798,140754468847821),(1799,262470492037476332790507159556),(1800,9335047910074916995096),(1801,122105418783588137889505312),(1802,604171565363247490315808981016),(1803,56628540252207),(1804,122060220588179),(1805,1153060608197533872),(1806,454892702778335252),(1807,96768366002309),(1808,8781690619463803961513),(1809,968389931113570457),(1810,2028404386586195586886435954900998),(1811,309517049787010571166800076853),(1812,1648378493358686257),(1813,2150098843603716468584700197396484),(1814,1819512527936544812),(1815,391847256133115929),(1816,1652879341253935148),(1817,436896997308817433),(1818,423386199232012307),(1819,1040435979809628313),(1820,87971199082632),(1821,1643872141999194156),(1822,68725986967572),(1823,463904850171043881),(1824,29138736037896),(1825,549493033964593171),(1826,34088820334630),(1827,262474119257666047147430658054),(1828,74357424264358147099312296),(1829,87971199090835),(1830,67077122302031),(1831,47833453879321),(1832,32988905898009),(1833,262472003526792244404217372676),(1834,2150183033198790699673190064619524),(1835,1153027619761291424),(1836,68727664730189),(1837,91813382119446),(1838,119989097627488584571437060),(1839,108864805601361),(1840,53330676457501),(1841,7084112741335347060789),(1842,105561505751093),(1843,307041168638452088749129302044),(1844,163425616602537183589726994436),(1845,454899300049461268),(1846,139103322210457),(1847,15101116612),(1848,1139511323186667673),(1849,274854729019115365490154291206),(1850,626471413061253009547945697351),(1851,9076838540037124972679),(1852,9076667379610442629270),(1853,7181320242),(1854,16912310364),(1855,292763115857453076),(1856,123314344733815953424924734),(1857,6308716599),(1858,6308732987),(1859,141304223498304),(1860,9334903781686459678748),(1861,14610384314611744227394),(1862,9335079443514820132892),(1863,139103590449316),(1864,30226171053642389464858628),(1865,135252682399907),(1866,8264965587876461969504),(1867,1157564204535513140),(1868,1319609671501783044),(1869,1130537662728151236),(1870,1157564204669730870),(1871,252563344687448504474666156038),(1872,98530332310453589293457414),(1873,1992356458997481521156),(1874,106113677393944),(1875,604182446138422438739300499484),(1876,8301904128514842706080),(1877,981897982156111924),(1878,104465886920839),(1879,122105418783589787358388268),(1880,8043708269823003770934),(1881,76170370343991457789018236),(1882,1035947774888738918),(1883,1153027619761234080),(1884,140751448440943),(1885,9445746381770468958365),(1886,123615875158396115595206677),(1887,8301904127414525771936),(1888,106113677393948),(1889,58337644489923968843964578),(1890,1099004218327802025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2670500,get4 s2670500 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2670500 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b1e118865d0c19 0x29b44bf840f0875 0x28e2764c6071a1a 0x1f1a765c89b02fa) (w 0x10ea766c0110036 0x8c414a4ecf92fe 0x101c4bf4ed186ba 0x2de2769c43d086e)) (q (w 0x3b4c1e88b6112fe 0x25ee352897a96f3 0x10a75ec52b1d79 0xedc3774ed58136) (w 0x3b6634d83509daf 0x3aca76dc7790f55 0x1072759c011002e 0x38961a88e25056e))) (q (q (w 0x3b761d383b30eed 0x226a76fc3bd1059 0x1baa770c81d0212 0x2544ba4ed99db2) (w 0x3b960ec87ea9dc7 0x3b9e10c821506c9 0x28e4404810f1021 0x2274084881e9dd3)) (q (w 0x6400787e29dd7 0xacc05187e29ddb 0x6bc0d4818102fe 0x7cc41d4eed9dda) (w 0x79c4164eef83ce 0x3bce19682929de3 0x3bd636482351a25 0x266277bc06b02d1)))) (q (q (q (w 0xc8415949998296 0x3bee1478ef9862a 0x3860708133189d 0x6a404f81810565) (w 0x30277eca1d035e 0x295a15fc2bf056e 0xaca77fc6c9046a 0x397a780c4130822)) (q (w 0x397e0b585dd00d2 0x1222751c1111d45 0x13fc2288465012a 0x3c162ce8bba9e07) (w 0x3540d783131439 0x204a189c5190142 0x5fc4c34ad795ae 0x46409087e6930f))) (q (q (w 0x1b542b64f079012 0x3c262288d108adb 0x23d2785c02f1d21 0xd42786c8f71b2a) (w 0x34a2787c3b3044e 0x3040f14f118692 0x3b3600b8ecc9e27 0x5c7584f1595fa)) (q (w 0xbc1d98e029d63 0x3c5e20382b29c07 0xaca78cc3411a51 0x3c6e16d8a1d1642) (w 0x3c7669486bf11b5 0x126a78fc2e304ad 0x2ec425a88df09aa 0x16e40b181070bba))))) (q (q (q (q (w 0x236c3f24f218886 0x3c960fc88ae9e47 0x3c9e10a8bf310ed 0x2042756c25f1d59) (w 0x2c4c4ca4ecb9d96 0x2de2589c6c707ba 0x3aea794c71703f2 0x25fc14a4ebb8e32)) (q (w 0x261a795c2350c0e 0xc744a24987827e 0x3c5a6e4cdc9087a 0x1a946464f178816) (w 0xe141b28a6f1e02 0x24561a08233122a 0x32360a881571031 0x3cb607c81070e59))) (q (q (w 0x2112791c44f1e45 0x24560078add122a 0x2b7648589e9107d 0x3cbe48289e91079) (w 0x369a4c3c019130d 0x104c4d84f319e02 0x43c777816c9e67 0x38b44b44f3581e6)) (q (w 0x1c34714841c9e6f 0x1c4c28785e69e73 0x3cf638c8a329e77 0x3cfe7808a450565) (w 0x3d0638c87131195 0x70a7a1cbd50839 0x1b1474d4f459e02 0x3ada7a3c5730cb2)))) (q (q (q (w 0x3d262e989411e82 0x91e70f82470519 0x268a7a5c9ab1e39 0x4543ed44118822) (w 0x3c7678e88c49e9b 0x3d3e1a982bd0455 0x3020bec17d1dd1 0xd427a8c2c30572)) (q (w 0x1dcc0f08f51057e 0x137c20184010bba 0x161466b8e8109aa 0x25341b58007066a) (w 0x3bbc47342bf8eb6 0x6cc2678d9c89bf 0x34dc1f185cb0b8a 0x3ba4413817d0b46))) (q (q (w 0x3cc26f881d102a 0x2ba20bec34d021e 0x6ce7698af90622 0x207226fc1471b69) (w 0x153a3adc83b0206 0x2be629589191e42 0x29b269bc2c51795 0x12e43ca4db59b7a)) (q (w 0x36f663188548f2b 0x12226dac3411b69 0x8c45424e8188fa 0x3bce0498ef29e43) (w 0x3d4e17a82f30389 0xd8a7aac6750c59 0xd1408c817f01e2 0x3d5e12d829281e3)))))) (q (q (q (q (q (w 0x1a4279dc5cb1e75 0x284437a83150cee 0x3d6e2dc89189eb3 0x1ec0664f5d8266) (w 0x3d7e3898572819b 0xaca584c3e91611 0xbbc0e34f618cce 0x3d9654282b29ec7)) (q (w 0x3d927b3c47517f5 0xbb4508898f1656 0x2544c7c291052a 0x4fc3f14f65846a) (w 0x22403f87da9ed3 0x474537835e9ed7 0x1c34335862c9edb 0x8d44dd898e9edf))) (q (q (w 0x3dc602a8de6931f 0x12227b9c1031379 0x8b41594f7588c6 0x3dde1b1835f0686) (w 0x1a043174f7994de 0x3dee13189d108ea 0x3362066c31f0199 0x4644184f7d88ca)) (q (w 0x168400d4f7f8fc6 0xf8c4494f818b36 0x38e441b4f83905e 0xb943864f859402) (w 0x1cc602487309f0f 0x28427c4c1331231 0x8140d94f8b968a 0x3d662878f588367)))) (q (q (q (w 0x3b8c104852113b5 0x1fc2274f8d9a22 0x18cc4c78d4b0112 0x116c3064f8f846a) (w 0x164c41d4f918cb6 0x16642cf8eaa9f27 0x3d0e1ff8f429f2b 0x18327cbc66b0c5d)) (q (w 0x3e6e11b8f9988be 0x183a7cec02f170d 0x3da27cfc6a50d62 0x136c7b84f69828a) (w 0x14ac2a9891906e6 0x2bbe577844a9ee3 0x9ca7d0c1e711f5 0x16044c64fa385da))) (q (q (w 0x17f42a24fa58b1e 0x38ee71d86568bfb 0x34427d3c3210d1d 0x3ea62908ee313b6) (w 0xe1a421c8430bb1 0x7c472b4fab8826 0x3ebe28b86949f5b 0x33427d8c5a11b39)) (q (w 0x85c1464fb394b6 0x119c7074fb5842a 0x9546fa4e0f88d2 0x3e5e2328f969f6f) (w 0xd54748802f0a89 0x3eee2c28a149f73 0x3ee42a285430006 0x3efe05880d29f7b))))) (q (q (q (q (w 0xd4c1aa83b30455 0x3eee0008fba9f83 0x150a5d9cbb30455 0x29f23cac5450f2a) (w 0x380e08483531c06 0x15142a1845711e1 0x119472f48f18a56 0x3cd60a38f349cbf)) (q (w 0x3aba189c5a50625 0x25147674eaf87ee 0x7c46e483e107a2 0x3d7c35b8d4a9b93) (w 0x3be46c04ecf8d8a 0xaca7e1c3d7143a 0xe1c35f83471eaa 0x3fa7e2c6cd1e02))) (q (q (w 0x3d1c36e850f0a36 0x23867af8ecf11c2 0x3c2e5c38f0b06b1 0x199422d8e9b0ded) (w 0x8c1ac4fc78d8a 0x1bec35585769f93 0x28d61fa8a349f97 0xe2c7e6c2bd1ccd)) (q (w 0x198478b84349f9f 0x24c3dc4fd18656 0x168c50e8c3a9fa7 0x3c162d28f049fab) (w 0x10da7ebc2151a95 0x8843094fd9928a 0x29260ed8a488c27 0x10e27edc1db1aa9)))) (q (q (q (w 0x1c947244fdd928a 0x7e47ec4fdf86fe 0x11bc339862e9fb3 0x3dd602c8f749fc3) (w 0x3427f1cb1b0565 0x18042a24fe585a2 0x213e049884e9fcf 0x1a2a7f4c6730d25)) (q (w 0x2c6c62c4feb8ce6 0x116c2d44fed8872 0x2c427f7c6c50c12 0xbb43174b118116) (w 0x17c432c8fee9fe3 0x117c11f860e9fdf 0x3fd603086309fe7 0x1a3436e867301fd))) (q (q (w 0x36441f083251646 0x1964305860908b6 0x18ec40f86c50be2 0x19ac3464d91901e) (w 0xfd44a287110cc2 0x20241f181eb0872 0x203429585b91462 0x3fe61f089449fef)) (q (w 0x3fee406843d0876 0x3fec752832b1fed 0xd344108d910656 0x210c6cc87a29b23) (w 0x18aa752c52b0a86 0x1bec33f86a50d52 0xfd436881cb0872 0x1354702870b0bba))))))) (q (q (q (q (q (q (w 0x15ec37e8e4709ba 0x14c75285790b0a 0x16e4503891908ca 0x168c442467f8a56) (w 0x3a36746863b105a 0x316422d8d7701fd 0x35de30586090dba 0x2d8441e86751399)) (q (w 0xf8c416882b0c76 0x3fde31d88f4939b 0x148432c8ffb910a 0x23d27fec6930d1a) (w 0x3f644424fff9fb2 0x31644258fff0c76 0x3fbc7fd4fd9864a 0x27b621e89ed0412))) (q (q (w 0x21a46a5c6c51a95 0x85410d88490c76 0x19fc7ec89ec9fdf 0x3f667f78d910012) (w 0x19d44e68a311ff9 0x3f641e88b6118b2 0x35ca7ecc52b1fde 0x26ec6e44fff868e)) (q (w 0x3f666c88fd9012a 0x40064dd897f0525 0x401652e9003812a 0x2c8c42586b71aed) (w 0x23da6bbc6590d8a 0x316441f8cd11462 0x19646bb83d107c6 0x401e4368889184e)))) (q (q (q (w 0x14ac7ec886d1b92 0x16947664d919b22 0x2544dd4fd98b3a 0x402631d881e9377) (w 0x402e7f7880f1aee 0x21e2806c63b1139 0x3a7a807c89d0c76 0x2aa44f64e9f89ba)) (q (w 0x2c640e58c590af2 0x403c363836915d6 0x3fbc8058d771fde 0x19d434643699b22) (w 0x2d8432c89ed98b2 0xf441ee884d201e 0x20421b4cd9106d2 0x3c1c5894b199b92))) (q (q (w 0x2c4e55485790b12 0x367436f85991329 0x278433986750566 0x2074290820d1662) (w 0x26140e589d11626 0x364458c8dc90656 0xda41958fb506d2 0x2c664dd880c9627)) (q (w 0xf7452e90031021 0xda458983e107a2 0x35dc61343699b22 0x37244444b1390da) (w 0x21b444f83dd1626 0xda66c883691042 0x35c086805306f5 0x150c50389190bb2))))) (q (q (q (q (w 0xdee2c485b90a56 0x364608a814111cd 0x24021b4c71506d1 0x400e438863b1aee) (w 0x21c48018dc91115 0x402e38a83691046 0x27b2808c6751661 0x18ec48086590e2a)) (q (w 0xf445b090051116 0x208c438900b07c2 0x2a1a1b4c369120e 0x35dc40f49ed81e6) (w 0x35dc4434a87901a 0x130434a500b9092 0x1b1432c898b0b52 0x402c58c8dc8a027))) (q (q (w 0x18e431b8715150e 0x2a3440e4a8786d2 0x20244bf865919a2 0x3726406880f103e) (w 0x405680082f70d19 0x25fc04a8b610cb2 0xf44416882b107a 0x386c442501787c6)) (q (w 0x196447a5019910e 0x400417b8b310d1a 0x31645469019012a 0x212280dc3d116c2) (w 0x405c80d901d9376 0x2a1c1f183d11b92 0x37261b486370c72 0x2545b0897f2029)))) (q (q (q (w 0x20444268879127a 0xf741e886e31b92 0xda431b8639150e 0x1adc51143698e2a) (w 0x19644c58b230af2 0x99c7f1493d8d8a 0x3c5a511c6cd070e 0xce47484a879962)) (q (w 0x35dc4584cb19016 0x39cc3854dc990a2 0x1a6c50384550af6 0x26f47dc8e910a86) (w 0x23d222ac52b1016 0x1d1c41e4e919aee 0x1cc36f83471446 0x10e44008c59064a))) (q (q (w 0x35dc0fc840d17f2 0x1d1e31c863b1626 0x3a42511c4431299 0x9d47f747478e8e) (w 0x400c22a87469627 0x4cc098812d1b92 0x18ec08489190252 0x403a3a3cb130c72)) (q (w 0x400e58982751aee 0x20f45fe82051701 0x2ff631d82751d1a 0x3cc5f88f891b91) (w 0x2fc63a390030c76 0x372460dc6bb1835 0x15e40948133132a 0x18ec29585431232)))))) (q (q (q (q (q (w 0x1d1e5f887472006 0x18ec7488d7717f9 0x42480185b91626 0x33da4cac0f30206) (w 0x14ac5f8c1f91bd2 0x16e474889950b62 0x1d1e31d8b130e8e 0xf4441f8c591399)) (q (w 0x19d47fe499587c6 0x1b1468949cd98b2 0x14ac4e6900697fb 0xdec58982751a27) (w 0x227a7fec6391446 0xdec7fe9003939a 0x288c589863904ea 0x2d841e88d129ffb))) (q (q (w 0x26547fe85b92006 0x1d1c1e883dd16c2 0x1d1e13a86391626 0x265608488a115f1) (w 0x19fc8038fd11165 0x3f446e4467f8a56 0x2bd433f86372016 0x2ffc2bc81330dfa)) (q (w 0x19fe29585431232 0x7ac72b80e11121 0x2c4e450837b105e 0xcac6bb889d0c6e) (w 0x2bd44ca867f10f2 0x26562958de88cff 0x1bf479d865f1d99 0xd1c1d1818b132a)))) (q (q (q (w 0x103421c8c590dbe 0x22147c4887b03f2 0x2512689c1090e8e 0x372621c852113c2) (w 0x395e1958f25115e 0x3e247fec32b1816 0x3e244484d139a26 0x226c1958cd11fa2)) (q (w 0x1d1c33f8d1310f2 0x15e43668c3a8cff 0x281c2a1887b08ca 0x18dc4448af901c2) (w 0x2bd4295888b2016 0x15e46d9894495eb 0x10d44c281cb0bb6 0x2bd63638af50656))) (q (q (w 0x3a341028b810c91 0x22140798103105a 0x21ec0fc8b369703 0x19fc57a88851f12) (w 0x2cc447b4c3b8e8e 0xacc39282fb1eaa 0xd8c11686bf0686 0x1b1c079897b06be)) (q (w 0x3c92689c32b086a 0x10d454389190266 0x2bd461d832b130a 0x3ed233fc7470cfe) (w 0x19fc4248af58656 0x362c3cb467f8e8e 0x16442a14c3b937a 0x2bfa2c8c52b1876))))) (q (q (q (q (w 0x3b2a6c5c88503f2 0x26f2765c1610212 0x3e527dac9810c02 0x7e45988cf70ce6) (w 0xcac7da889f1136 0x16e476587471b16 0x362e31b867f0b62 0x16c42958bf11109)) (q (w 0x362c7fe8fd18b72 0x16c42dc8ecb0e8e 0x7e46e44d8b8cfe 0x37268058e910656) (w 0x2fc64428b8117e1 0x344c4c281cb1259 0x16e42d8852b17e2 0x3f42496c6370bea))) (q (q (w 0x10d24c2c5b91702 0x26141958e57150e 0x37242fa8d8b125a 0x24b633f85b90e8e) (w 0x19144c2cd171141 0x14ac41480e10c8e 0x4c40968590950f 0x16464de844102ca)) (q (w 0x2144366840d1d25 0x18dc7da8b8190da 0x1b14607860e97e3 0x21347658bf110d2) (w 0x86c10a85b90b62 0x2fc43638c5a97e3 0x19fe1b4867f125a 0x20b44448a311399)))) (q (q (q (w 0x226a496c63710f2 0xd624e6c89f2022 0x2c4c689c9bd0c02 0x40444594b138c6e) (w 0x9641234d8b915e 0x3e245898d8a848f 0x288c2fa82470c6e 0x362c7da89cc9627)) (q (w 0x91c58985b90c6e 0x14ac2fa892d12fe 0x316480c492d9472 0x14ac43c882d1462) (w 0x2c4e12388b0939b 0x26f42288de91e8d 0x37a651c8dc98a56 0x2c4a72bce1b115d))) (q (q (w 0x32326f4cf891bd2 0x9644d88e1f1c36 0x2a1c5898e571e2e 0x25fc51c8de90b72) (w 0xe945b0892d139a 0xf741f183d107c2 0x18dc7c48b80925b 0x21a43628fd6939b)) (q (w 0x24b410d8bf1139a 0xda433f83dd0e8e 0x3e242dc8ee086d3 0x22ba33fc161150e) (w 0x1c2c30d84551e1a 0x4b42328fb90d36 0x24642a78bff0262 0xda222ac80b0a56)))))))) (q (q (q (q (q (q (q (w 0x15e407443698e2a 0x1a3433a8b6081d3 0x24b64258c588e8f 0x1a3436e86731775) (w 0xb3c1638ce11646 0x17c4305842f0c12 0x230c46286c50cb2 0x273613a863b0c72)) (q (w 0x1ccc15fc077057d 0x3af439087231d4a 0x2dbc46085b91b5e 0x43c08880fd1066) (w 0x273446388bb0a56 0x2c4e1b48893102a 0x23045c0c1f31f51 0x37a65898fb497e3))) (q (q (w 0x14ac49e88c30c6e 0x210a72bc3691126 0x1e8c2dc8733057e 0x3af40be87210e46) (w 0x14ac6d7811101fa 0xa4c1908f3082fb 0x18dc4628261057f 0x3c12399c09510aa)) (q (w 0x386c34a90130a16 0x212c32c898b1df2 0x21f442a87331186 0x273472b88a7102a) (w 0x4247da4e5786d2 0xccc4be89c89d23 0x26f43008a7d1232 0x2462765c1090b72)))) (q (q (q (w 0xda442a8fc50252 0x3a444538637118a 0x167c5dd4ee186d2 0x1b747e54f0d8b32) (w 0x33dc32f81b11776 0x3f147f08f0d0dfa 0x14844f08ee10b62 0x2ae43668ecb1182)) (q (w 0x18dc4628e91114e 0x273443e889310aa 0x230a748ce5706d2 0x395c0848e911b92) (w 0x224a72bc3691126 0x37a61b486371bd2 0x3be41cc83971ae5 0x37a44538ab90526))) (q (q (w 0x21f442a8815012a 0x18dc4628e57139a 0x4a47e24de986d2 0x15dc5dd4e9190aa) (w 0xacc37b839b0cbe 0x311435b86a90d7a 0x246423285b111b6 0x3c344f08e910aa6)) (q (w 0x3f8476588c10a42 0x24944538ab90d9a 0x14ac31b88c51bd2 0x273443e889310aa) (w 0x1bde1b48e57074a 0x34bc66b8a9b1e8d 0x2c4c75e8fc31e0a 0x2fc45188dc91066))))) (q (q (q (q (w 0x215446388bb0a56 0x395c4e6887d1126 0x1bdc4618659102a 0x26ac78e4b1386d2) (w 0xa4a4d5c855118a 0x287418a8bf184b2 0x14844ea868a9a5f 0x28c44604de99dc6)) (q (w 0x34bc41983ed1bd2 0x229c42e89ab0c2a 0x14ac32c8f9b1626 0x230c72b889310aa) (w 0x21f440a80950dee 0x37221f6c369139a 0x1bdc46183ed0212 0x28621f6c3691126))) (q (q (w 0x1fb424446f788b6 0x27443178683133a 0x45c3e7847504c6 0x25469f8f77023e) (w 0x21f43638855102a 0x9741428a708d07 0x142c3398fe10d26 0x20cc4cd89a91776)) (q (w 0x142c7f442858206 0x145c32f86948fdb 0x1b7c77c87ed1776 0x1bea4d4c8550dba) (w 0x1b1c3418285132a 0x18dc46289a90bea 0xda41f6863b10fa 0x2cc41bd88c0850b)))) (q (q (q (w 0x284445b8675062a 0xfb442a88bb050a 0x18dc462863b10fa 0x142c345428586d2) (w 0x1b741598bbb0cea 0x196442a8b231096 0x1a3423f8ff08d07 0x1a0c50886750d16)) (q (w 0x17c46db860908b6 0x1b1c42a8639118a 0x120c77d46838cb2 0xc54346869517c2) (w 0x1adc5918a1107aa 0x21f411a8e8f0c16 0xa1446186590d06 0xfb4363836910aa))) (q (q (w 0x297433c862c850b 0x1b7436f8bbb0566 0x20521f6c8550d5e 0x120e43e88551eca) (w 0x3f40be81291ee1 0xcd47da837b0222 0x229a0bec6370c76 0x22ec40a817d0e66)) (q (w 0x18ec43e8893118e 0x2ae43668eca82fb 0x231431d8f89114e 0x3a1c0be85b90c6e) (w 0xda444982850dc6 0x14c739873882fb 0x281c48c85790b0a 0x11441f58541175a)))))) (q (q (q (q (q (w 0x17c44198609085e 0x9d431c88c506f6 0x1b1446388bb0a56 0xda40be88c30cb2) (w 0x19e61428e870b72 0x3882341c52b0a81 0x19d418a868f08fe 0x1bfc4198a1d07ae)) (q (w 0xfb434185790b12 0x3c84304845108b6 0x3a1c36288550be2 0x21f414288c30cb2) (w 0x3c0c2ec43d786d2 0x186c39c85790a82 0x3a1c2dc852b140e 0x230c32c86c5050a))) (q (q (w 0x19e41eb88c510fa 0x11521f6c36902fa 0x2a6a22ac1090cfe 0x87475e8e8f19ae) (w 0xcd41a889f11222 0x230c46388bb0a56 0xfb41d283d7118a 0x19e443e8455102a)) (q (w 0x5f43898e870b72 0xf5e1b482851126 0x229c6978a8d1065 0x205404a83ed07ae) (w 0x1c4c449885508aa 0xa1474385b902fa 0x5f61b4867910fa 0x2d8a1ebcd8d070d)))) (q (q (q (w 0x132450386af0da2 0x20cc45b80f303ce 0x3e241bd89bd102a 0x3a1c2dc88bb0a56) (w 0x19643048451050a 0x230c31c88c50be2 0x5f436383690c76 0x45c13587ce87db)) (q (w 0xd0442e83630706 0x2be44de44558d9a 0x3e2c22a44c98b72 0x1b34264881510ba) (w 0x3fcc22883ed114e 0x3a1c32c85f10c12 0x18ec31c88c3118a 0xa141b48855118e))) (q (q (w 0x1f3a1f6c17d0d8e 0x3ddc08f81171ef6 0x215440a80951a7e 0x20c7b3445590fa) (w 0x3c6457b80e30f9e 0x3e24453834117be 0x18dc462887d08aa 0xdec45b44559186)) (q (w 0x22ec461863708aa 0x16e41f6817d0d8e 0x11561b482851d0e 0xfa445b8a891525) (w 0x120c7c488a714ae 0x5f43638455046a 0x16e41b483ed10fa 0xaca0bec2851d0e))))) (q (q (q (q (w 0x2e8437e82858cc2 0xda637d86b70dbe 0x421f6c31b15c1 0x19cc67944558b8a) (w 0x19e633b868a8993 0x7cc4c48c9d1f29 0x1cce0e7883a8cff 0x22ee21782c70c15)) (q (w 0x1bfa488c147070d 0x1a3a4cac6dd0b3a 0x9247cb49a985da 0x1c2c1fc8af09357) (w 0x92431749cd8e1e 0x1b7c5d082b29433 0x3c040e34a718d6e 0x2b8628680ce951b))) (q (q (w 0x2162589c12d1e15 0x14042ee4b639e02 0x33ce3948edc97c3 0x1512697c6df1ec1) (w 0x37267de85431f76 0x26326f4c61306a1 0x34bc37e4e57866e 0x368a697ca1d0df6)) (q (w 0x99c7d54da38af2 0x3a462d18d2e9ce7 0x169428c80a109a1 0x2a0a765c66508b6) (w 0xf4307411b8236 0xf6045845f02de 0x176a541c5c50bc5 0x1b347394ee18836)))) (q (q (q (w 0x3bc2ba853a9ce7 0x3be1a38a210746 0x36e21d1c03b175d 0x51c7b4453b8682) (w 0x836389820c8aeb 0x3f5a510c71316dd 0x1b247f94b6f8436 0x36e63898e1a975f)) (q (w 0x28325d0c6cd1741 0x11043cb4445888a 0x28363658c5e8f2f 0x25da0c6c6cf0319) (w 0x2439f49778012 0x66637181988e7f 0x2b1a62fc4431bcd 0x81479e4ac78886))) (q (q (w 0x386e0848ea29bcf 0x3dda751cee71ef1 0x1b146974efb98b6 0x3a463628e909a5f) (w 0x2852781cee70e5d 0x110c72344418882 0x391e20b8f48942b 0x2e22707c4431c1d)) (q (w 0x24c1894b899b72 0x3c363898f588627 0x3f52526cbff1499 0x110c6e84f1d8e26) (w 0x1b1c1f489909ba3 0x2dbe3628b6e9e63 0x332563c04b158d 0x1b147c740cd83d2))))))) (q (q (q (q (q (q (w 0x32fe0f88cbe9e7b 0x261a75fc1f91d7d 0x1c4c33f4987822a 0x23dc678883e8cff) (w 0x17142cc85e09e8f 0x3d660f98c9c9e93 0x152255ecabd1005 0x1b7c1424f61832e)) (q (w 0x2874142c6fb0dfa 0x7cc64e8f149ecb 0x1abc35d83869e2b 0x3da635b86fe9ecf) (w 0x3a6c37f4f718af2 0x3cfa74dc57908a2 0x19c259ecf01167a 0x14240084dbb9b76))) (q (q (w 0x60c0e14f778a2a 0x3dee11083549ef3 0x3f843f682ed04d9 0x118a7c7c8811f17) (w 0x774404403b8076 0x3e2c0084fa983ae 0x14c4bb4fab801a 0x3eee03484889f73)) (q (w 0x40c4154fbd82d2 0xf545754fc3901a 0x2c45704fcb8d8e 0x203c081882c95c3) (w 0x3f560f685e69fa3 0x20fa7ebc10f1061 0x3fc644f8fe9821e 0x3fce44e810f1079)))) (q (q (q (w 0x317a7b1cf63143d 0x4cc66c837500aa 0x1565d1852b020e 0x1ee2427c525109d) (w 0x24c1898bc108c6 0x1892189c52503d2 0x1ee64bb805108d2 0x25de4108103107d)) (q (w 0xf545088ef917e1 0x3bea5f8c6c717be 0x1db45154efb9422 0x400e0948f189ffb) (w 0x1f1c803c63b0f91 0x404e31b8888a017 0x150a80acc27110e 0x3a6e29589bd1d36))) (q (q (w 0x405e442863911ed 0x203c80cc6391041 0x281c0ee8e5ea037 0x18ec41e4e5f8b72) (w 0x33c4810c82d203f 0x18e441f50239ff6 0x203a813c82d204b 0x3fec72f9029a012)) (q (w 0x16e45ff8af8a057 0x119417783d6a05b 0x99c33a862f0d26 0x18ec7e843d78d9a) (w 0x150c081881f0b46 0x40be2e985791d1a 0x1c4470d841b14cd 0x135426e85dd0e16))))) (q (q (q (q (w 0x16e42a88a0700a6 0x15ec50a4a678a56 0x15440298ea50b0a 0x281c5338ea58a56) (w 0x39b2818c52b0b72 0x28847f985430af2 0x14ac48090311ff6 0x405430a81610012)) (q (w 0x344a7f9c17d201e 0x1c42689c10f076a 0x16e45038d591356 0x2bf47a48c10a067) (w 0x1c4c2908f8f03e6 0x22c41fe90331ff6 0x3e3e0be90150a56 0x281c39c84dd1499))) (q (q (w 0x1b440be852b0b72 0x1bdc70550358dfe 0x40de2f886c50992 0x371e32c86c51b8d) (w 0x1c2c34d8e1b1b91 0x2464029861b1bc6 0x14ac2dc8a0714ce 0x371c74f8e9a9b93)) (q (w 0x4d41f487110da2 0x22cc41f83fd12de 0x14c67886590d8a 0x5f42dc8551140e) (w 0x2ffc8184e9f8a56 0x29941ac50398b72 0x299608783b5137a 0x40ee2cc85c50bc9)))) (q (q (q (w 0x22c26adc5091ab5 0x40fe43d903d8c76 0x40aa820c3fd2065 0xe0c079826b0892) (w 0x3cc41a089e9144e 0x40fc8078e710d9a 0x110c09490412062 0x16e45038bff0aa2)) (q (w 0x3fbc2958ffb2046 0x408e0be90150c2a 0x2d8c0ec8cdf1001 0x4b409484b91876) (w 0xab462789bd0a86 0x18ec7758901103e 0x1c4c80a8fef0a56 0x403c40590230a42))) (q (q (w 0x7b479f4cdf82fa 0xf5c09485b10cc2 0x36142a786fd105a 0x20141d283b50666) (w 0x1804229835906aa 0x26f42a1845108ae 0x337c40788870212 0x3fbc29586e3205e)) (q (w 0x1c4c2e990150c2a 0x403c40590230a42 0x344c4164cdf82fa 0x337c5108ff30c76) (w 0xdac811817d201e 0x19843fd869499bf 0x3f2c1a083d70566 0x1c4c80a8fef19be)))))) (q (q (q (q (q (w 0x40a266fd0230a42 0xcd46928e8d1cda 0xff481185d31c5e 0x344e0be8cdf207e) (w 0xdd423286751431 0x36cc09984ad0566 0x3fbc295902f2052 0xff48118713202a)) (q (w 0x3f2c0be8cdf207e 0x3c5250ccd13201e 0x28647c78f490c76 0x408c389852119be) (w 0x28445388dc69433 0x1b1430484511b6e 0x17c45d086cd0cb2 0x344e259879699bf))) (q (q (w 0x40d435786dd206d 0x185415a82cf1b8e 0x11442a08579198e 0x196436285f10c12) (w 0x39d2746c52b1432 0x14c4188a1507d2 0x2eb42c28bff0aa2 0x16e4503904106f6)) (q (w 0x14ac2a085790c2a 0x40da1bdc00702fa 0x20ec1f4899512f6 0xdec45783fd032a) (w 0x11444de80f30a82 0x3a342178cdf0c12 0x286432c86c50be2 0x656295817d1fde)))) (q (q (q (w 0x137430d8ea5113d 0x1afc1c0437b8886 0xb3c6e34bad8d62 0x1824305842f08a2) (w 0x19643628c1b175a 0x22cc31c887a99bf 0x1c441fa8cdf07fa 0x2ffc5038a1906f6)) (q (w 0x405c2dc85510252 0xdee295817d032a 0x1cbc079835b1d35 0x3fbc74786090d62) (w 0x4a450c86590d8a 0x65480b85b90aa2 0x20b21adc37b0a56 0x3cc1f48add0c72))) (q (q (w 0xd6c22889bd1b8e 0x33c450c86e31836 0x405c2dc85510252 0xdec295817d032a) (w 0x186c064887a86b7 0xdec1ad8e9f0c72 0x405c2dc8a070886 0x28640be852b032a)) (q (w 0x331c167842e8193 0xe6c0e241958be2 0xacc27b83f50396 0x19ec27d841d0846) (w 0x1a2c18082c905e2 0x3fbc0ca85211b72 0xe9438986590d8a 0x14846a48db886b7))))) (q (q (q (q (w 0x1c4c49e835b1422 0x14ac50c86590192 0x40e2064cfef02fa 0xd6e405852b2082) (w 0x313c02ac5bf00a9 0x36121bdcf890266 0x37ac46d44fb88ca 0x15da397c2611f8a)) (q (w 0x18dc44f418b8316 0xcb41894a19913a 0xb7421081df1882 0x1ca47578a1b0eda) (w 0x3fc407e81111e1e 0x3ed46d7833501e6 0x21b448388b311ee 0x9d4295854b0c6e))) (q (q (w 0x5f450c880b0192 0xc4e4b988f685bb 0x3fc40848a211041 0x25ce31b88b31f6a) (w 0x20146c28e530a9d 0x150c22884b908ae 0x202c2958109137a 0x207404a82be95bb)) (q (w 0xd6c43288f915ba 0x1c4215fc2610c2a 0x1afc335838707ea 0x119409486310c5e) (w 0x16e43668a070aa2 0x984295889b19bf 0xafc66f88f49a93 0xafe29582611a92)))) (q (q (q (w 0x114c2a088670c09 0x1c341a7849b0d2e 0x357c6f187111c0a 0x36643b68bbd05ca) (w 0x3ed46d78ba30222 0x23e445783fd1456 0x1c30a852b06b6 0x2244820889a86b7)) (q (w 0x23d482088b090cf 0xafc295886706b6 0x5f406482750dc6 0x3f144028d8c857f) (w 0x21c4249845108ae 0x42456e89bd0a86 0xd6e40586150a56 0x3c742458ee9181d))) (q (q (w 0x113c1eb8465011a 0x55c35486bf1b0a 0x3f14397812902a2 0x33d44f0835b101a) (w 0x1c4c2e986e30a42 0x5f406482610d9a 0x441cd857686b7 0xf5c32f82b31262)) (q (w 0x1af441b8369194a 0x5440ab86a90d7e 0x3e547e2872f14e2 0x21342908fe113c2) (w 0x324366826106b6 0x2b721adc2bf0e26 0x3c6a1b4cd6b116a 0x3ba43b685a303da))))))))) (q (q (q (q (q (q (q (q (w 0x36bc5d180f30222 0x204c1fe8a2b1f6a 0x1c06482750a56 0xda45c0880d02fa) (w 0x5f4371852113c2 0x185438985d30192 0x2a1a1b4c35b057e 0xff4408893300aa)) (q (w 0xd6c1b488910cfe 0x18540be80c904ea 0x4a4627435b857e 0x2784775881f1f8a) (w 0xafc389852119ea 0xd6c434890111aa 0x207a1b4c0c904c2 0x22c41fe8e2f1702))) (q (q (w 0x3241ad889d06d2 0xafe15f871302fa 0x241c47b836b2061 0x2864405863705ba) (w 0x28aa16ec17d057e 0x23d46e48a070c3e 0x202c29588ff1202 0x5f415f8a1905ba)) (q (w 0x2b7467a882085bb 0x1b8c31b8973120e 0xafc50c817d0192 0x27221adc2dd0ba6) (w 0x72c20d8cf70b62 0x4b461d8e031e16 0x313c25c85790262 0x3bac40f89bd0a86)))) (q (q (q (w 0x14ac1ad89011702 0x286440580c904ea 0xb74389817d057e 0x281c7dc8550857f) (w 0x3ff216ec5b92082 0x22bc61a8daf05b6 0x15042bc82dd1076 0x1cbc07e81110212)) (q (w 0x14ac4de8a651016 0x3c8430a827502fa 0x1b1432c860908a2 0xb7606485f116de) (w 0x14ac16e872f10cd 0x17c47908b6f02fa 0x34ea16ec2bf0192 0x1c4c5b786590b46))) (q (q (w 0x3fc2908fea86b7 0xd6c47085990b3e 0x331c30482dd0e26 0x3240be84170be2) (w 0x3fe15f86590d8a 0x5941d280471625 0x4240ee8e9b02d6 0x202c36285f50a56)) (q (w 0x3ba42c842dd82fa 0x15121adc82f1022 0x14c70d85430272 0x281c5338bff0aa2) (w 0x17d429585b905ba 0xe94785413982fa 0x313c74d8131025a 0x1b142fa852b0212))))) (q (q (q (q (w 0x87474742dd9016 0x15141d2845106b2 0x1964362852b1d36 0xe6e30d854e86d3) (w 0xb7440e80951e69 0x3241b5813911f2 0x187c172876c85bb 0x14c1fe8a2b0e22)) (q (w 0x16e4503813914fe 0x202c06482750a56 0x33cc712413982fa 0x28ac19a8daf04a6) (w 0x23dc47c88af07fa 0x3f408882dd0272 0x9d4295880b06d2 0xafc32c85f50192))) (q (q (w 0x30ea09cc17d01fe 0x774816812d096a 0x16e42a88a0700a6 0x364441b42538a56) (w 0x94c408899903ce 0x186c417871107ea 0x22542958a0719e2 0x5f42fa889b0b72)) (q (w 0x4e407f889f1f36 0x94e06482bf0cb2 0xff46ac861f140d 0x226c2dc82531122) (w 0x5f42958139113e 0xc546dc40ff81fe 0x2dbc40485a31a5e 0x283c69c41398e26)))) (q (q (q (w 0x196409c8f9b012a 0x389209cc0f316de 0x94e1fe83351b5e 0x94c4188a211025) (w 0x42449e83a50272 0x202c1b4810f01fa 0x32413a817d0a56 0x3fc38982bf0bea)) (q (w 0x13cc771835a8273 0x23844178f9503a6 0xcb418a87f31d22 0x4e42908db90d16) (w 0x19645b780ff0e26 0x5f420b82bf0bea 0x47475140ff8192 0x1b1c77d41399a7e))) (q (q (w 0x207c31b882084a7 0x202478389e8857f 0xd6e2958cde85bb 0xf5e064836984c2) (w 0x3a52249c1d902c9 0x1ffc249881d1b82 0x9840be83d71de6 0x3fc0648f190252)) (q (w 0x94c27d8c4487af 0x4a41eb80f31dce 0x1b1c0648f190d9a 0x397c40943d781fe) (w 0x14ac4de904108a2 0x20c404a81388927 0x124c678852b2082 0x267434484888273)))))) (q (q (q (q (q (w 0x45c40c89d108ea 0x34fc5088253023e 0x3842bc881d012a 0x22bc4de84510a86) (w 0x14ac09c886511f2 0x3fc36380c904ea 0x4e61eb800702fa 0x14ac820902d1025)) (q (w 0x94c04a8d3e8927 0x3242498ee709e7 0x3cc0be80ff0d8e 0x15602a8f888927) (w 0xff402a84f31039 0x3cc2498865115e 0x32430a83d70272 0x23c209cc17d01fe))) (q (q (w 0x2ffc2ee8ac709aa 0x4b42c2816b140e 0x7744de81650bb6 0xf5e2dc8a230a56) (w 0x3d1c249c6371079 0x33c41eb82bf1ce2 0x3cba26ac31302fa 0xafc4bb81030c6e)) (q (w 0x2fc404a84f381e6 0x135407989e91dce 0x3fc36380c90dc6 0x240c41f44d58272) (w 0x4a45038cf10c3e 0x3d747ad8d59057e 0x16e426a8df307fa 0x5f429581390626)))) (q (q (q (w 0x2d1209cc0ff0192 0x284401f812301c6 0x48e77f885b07d2 0x1d6c7ae8cf11011) (w 0x371c1f489bd15ae 0x1ac435b84510246 0x8d45b78d4b1d1e 0x5f429581391e7a)) (q (w 0x368a091c0ff0192 0x236c59385430436 0x14ac6c28465188a 0x1b3409187130d8e) (w 0x35cc1fa8f190252 0x32407f82610682 0x311477382528273 0x361409c846501e6))) (q (q (w 0x1b1c78c86cd0252 0xaca09cc0c901fe 0x94e3638a11176a 0x149c17c89d30061) (w 0x4a4620837d00be 0x5ac0b381cb03b2 0xc54106829300d2 0x1c4c6d9825304b2)) (q (w 0x21a431b886c80bf 0x150c2bc805e89ab 0x27a4279405f89aa 0x4e415f805f01e6) (w 0x3fc091852b0dc6 0x32467a817d0192 0xc54808405f8246 0x3df46c5413984a6))))) (q (q (q (q (w 0xaac18a86751c42 0x38442844f38c2a 0x9d4279825310e2 0x17c00385d30192) (w 0x14ac2a185791b66 0x1646091871301fe 0x36cc2c8880d0271 0x32429585430af2)) (q (w 0x1646091871301fe 0x168c56b83fd00a9 0x19247e1467f82fa 0x94a324c0f3042a) (w 0x14ac33f8db309e6 0x32430a87130ba6 0x48c2c8864900be 0xc0415844f381fe))) (q (q (w 0x168c6ce88090fda 0x4e438985990b3e 0x204c1fe852113c2 0x3242c8864909e6) (w 0x5f4091871301fe 0x190c6f2413980be 0x32413a83fd01c2 0x37cc099817d000e)) (q (w 0xac609c82bf00be 0x361402a84691ba1 0x3e408383fd1232 0xafc6f981330562) (w 0x17e02f817d0272 0x32402f87131701 0x44227405f8246 0x2c8c78680170036)))) (q (q (q (w 0x352c2cc859f0d6e 0x17c11a8b6f1d9e 0x32407f81230e26 0x1adc35486fa80bf) (w 0x1f0c0ff81268193 0x293207fc47d1a72 0x4b40b241239812 0x55c03e80668273)) (q (w 0x21620bec26b08ea 0xc6421c42b19e2e 0xe0a279c3e31eca 0x17722c8c219042e) (w 0xccc1c3464990de 0x1cbe38a887c8cff 0x2016366859116c5 0x60c0dc8511019d))) (q (q (w 0x71a0d3c1a70373 0x34a288c5cb0162 0x219e05881c709d6 0x107a177c2ef0565) (w 0x354c0e78dcf12fa 0x112c46d486f876a 0x8bc2744871889e 0x55c0a888711e02)) (q (w 0x26c0f681b8845f 0xea41dc87768373 0xeb41df877689d3 0x23c6182899691c3) (w 0x35ca481c33706a5 0x19ac1fa86350d7e 0x15541f8891f08ca 0x153a31ac6cd0aa2))))))) (q (q (q (q (q (q (w 0x1c4448f866b160e 0x19ac5bb84ac9263 0x4cc72d81331bca 0x1dba49ec3fd1267) (w 0x1db43b485331cf6 0x324415e838b04ae 0x36244f882e30046 0xcd44c08e2f06e6)) (q (w 0x1db6099836b000e 0x2ea44b9c9ab07e1 0xadc211499d9c66 0x26724d5c3b306b2) (w 0x31624cec5b90266 0x1c541e749d187a2 0x16e448f9040879f 0x24c7df49d387fa))) (q (q (w 0x16e448f9032941f 0x1adc3688f6e9443 0x7b44194a238d5e 0x299e1018d0494cb) (w 0x278a53fc15110e1 0x87c1054a878266 0xfe45cb420b8446 0x82a56ec423083e)) (q (w 0x82e1b58007066a 0x1542583c9dd0035 0x2c9e2de8b138a62 0x3bf25bbc5331c69) (w 0x92c50d4b8183d2 0x5047884bb58806 0x30ee31d88c297e3 0x5a627c0ad019d)))) (q (q (q (w 0x1de2276c4bf09da 0x2e8c5bb8cdb05c6 0x184c29981351ba6 0x27c415e83351912) (w 0x4dc5df4c919302 0x324619a8c91177f 0x30b266dc2a5014d 0x42c3944c2d8ef2)) (q (w 0x331a07dc8e101f6 0x18dc480410b8d8a 0x337e58c884891c3 0x71a0cac6590329) (w 0x219c501c1bf1406 0xed44184867815e 0x1adc5914cf7914e 0x34be36e85729a0b))) (q (q (w 0x1232142cb610509 0x36041594d3b8a16 0x1adc36f8f211df2 0x36cc1294d3f8cb2) (w 0xa8c18d803084a7 0x35262748e128063 0xfec181c3030841 0x36ec23543fb9a92)) (q (w 0x281c31182e509ba 0x247c38889c906de 0x16e44f183fd026e 0xc0e1ff830293c7) (w 0x2efc5bb84011bd1 0x30043094d49866a 0x2ddc6a48351177e 0x227a600cbff066a))))) (q (q (q (q (w 0xc6c1594d498c72 0x20240ea87e89aa7 0x22de45b8f829b03 0x21326c5c26b1ae5) (w 0x2cfc3e34c5b98b6 0x2c326c6c1e91782 0x1c45554d91854a 0xc605780309b47)) (q (w 0x108a324c5b90c91 0x1a3a6d9c3b9060e 0xba43384dbb8cd6 0x14c50a4dc18e16) (w 0x21626e3c54f0aa2 0x317a6c8c40d1b22 0x15347de4dc99c1e 0xc6c433454d88ca))) (q (q (w 0x219e38a8d1c8637 0x1df268ec1351cb9 0x1df66fb876f0a06 0x374608280f70e59) (w 0x230a286c50d1f7d 0x380e4628de98c6e 0x3816298839b1bc5 0x21ba709c0110899)) (q (w 0x2374393486f8202 0x4c411587610e3a 0xd6416f83370672 0x107c1a981651356) (w 0x23761da81010846 0x2374710cfc902d5 0x3ffa46ec3b50202 0x13a2712d001080e)))) (q (q (q (w 0x7e44c440f581ea 0x12b66d884ac89d3 0x36c628585170021 0x38d609884690aa9) (w 0x340a6e1c5331b85 0x73c46e4d038406 0x2a862038aa091bb 0x84e35e86b30425)) (q (w 0x94a729c1cb0bc5 0xa9a157c2af0556 0xa3a153c2610d9a 0xacc592892b05e2) (w 0xd141a1844914ba 0x1c9c3bd428f8d6a 0xe945aa492b861e 0x2c3e5878b8094bb))) (q (q (w 0x2d560eb81df0fd5 0x29c272dc3fd10f5 0x6c3e24e5d8d5e 0x228272fc0170022) (w 0x16c43884e639cc6 0x19cc5b34e7587ea 0x350e38c8d4296cf 0x1572746c6ab0ab5)) (q (w 0x11c44834e9582b6 0x31c42244e9b8c72 0x3a960ad83809d3f 0x190c323870d07ea) (w 0x3a6c2b24eeb8d9e 0x16c43678eeb0d82 0x3a6e4458bff02b6 0x159448384650c49)))))) (q (q (q (q (q (w 0xdf4360824904c2 0x1b3c3228e9b1dd6 0x190c323870d07ea 0x22d45ff815b0b62) (w 0x28242a14e9b91de 0x3bae2bc83a51413 0x3802779c10902c9 0xa8c24e85170cf6)) (q (w 0x3bf632e82409df7 0x3252125c24b0499 0x1c6475b424d8ca2 0x92c5c683729d6f) (w 0x3c2e19a80f7020a 0x18b4315806504d9 0x1abc35a8b1a9e1f 0x2d6c1e68c589e23))) (q (q (w 0x252a59dcb3b15fe 0x1bf25adc5c30b32 0x226278ac66107c2 0x18dc4764f1b80be) (w 0x23b2790c8eb1e3b 0x17c4304f2f8c72 0x166438b84e89e6b 0x3c5c49684349e7b)) (q (w 0x2fcc1ee87170476 0x220a7a3c6e31e4e 0x11b42ad4f49982e 0x2dd62e38b749eb7) (w 0x109e21389b116c1 0xdac794815b13cd 0x17c4308f289ecb 0x3d1c60b4f299eca)))) (q (q (q (w 0x305e02f8f291106 0x23ac36281951aed 0x218431c863b11da 0x3ca438b805f1106) (w 0x171c7ad4c17982e 0x3d6e21686fc9e8f 0x31d470c8c710899 0x1b3c284846d1e8e)) (q (w 0x30947374f478b8e 0x5c00d80110892 0x197c7ad820c9ecb 0x1c5c7b2859f15fa) (w 0x3cf47f78f471eb7 0x36fa60bcc171e52 0x17c5e14dbf8d9e 0x3cf635e855a9e53))) (q (q (w 0x3a3249fc6a5127d 0x12bc7ad4e8d8d4a 0x3dbe2248e6e9eb7 0x158a7bec1f91609) (w 0x3d6a5d5cb051756 0x11227adc71716b6 0x35e27c1c15d02aa 0x3e5c2a74d798786)) (q (w 0x840b24f8f92be 0xeac6f64fb582d2 0xc9c06a4fb98776 0x3c047524fbd8a4a) (w 0x11c5f64fbf8d9e 0x2fb6649816502d6 0x256a7e1c0910fe5 0xf4429c495b881a))))) (q (q (q (q (w 0x11bc5b345398dbe 0x15f424d4b678d96 0x30242dc8863096a 0x3f260ee87790da6) (w 0x150c02380250889 0x3f2e0b2816b0a92 0x250a7f5c3050f61 0x10824a1ca7517d2)) (q (w 0x1246fa4be597ca 0xdd47da81690676 0x2f965d28be506e2 0x3ed635a86c10ab5) (w 0x3fc6225844d0ab5 0x31627f9c05f1159 0x392421d8ffd868e 0x40462d8895e9fff))) (q (q (w 0x5ac09480f31e05 0x7e475b502382d2 0x1a6c126860c9d6f 0xedc1ac8353043a) (w 0x127425f8dfc849b 0x37140448870897f 0x2fc65f882610522 0x40ae10b821b0c61)) (q (w 0x40be43086cb08e2 0x2a5c2428d4d1d3d 0x12ba74fc4710d96 0x85c59750318b36) (w 0x40bc4364b2f8436 0x42e32c810aa067 0x1702818c5a12061 0xff46f249499292)))) (q (q (q (w 0x1f8c36689109bcb 0x86400c83f507fa 0x25a410b8015001e 0x5400780190f9e) (w 0x17c817491190da 0x21b4335891110ee 0x2cbe2388b2e9223 0x4a44a7c0f3129d)) (q (w 0x2a446c289bd10ca 0x21a47cf84510902 0x18b44dd87c70c76 0x218410d8217042a) (w 0x3c00c8015165e 0x85c317846510da 0x4072488c91110da 0x244640689110c72))) (q (q (w 0x85436286590c21 0x168465d421b8436 0x3f4088800a8c23 0x3f463e400b866a) (w 0x31f62978542965f 0x13d40e04cbb81fa 0x337a27ac55d193e 0x1b1c62d4c9f8c72)) (q (w 0x38b266fc84d07ba 0x100461050359892 0x40e62c38a6aa06f 0x179281fc1f91601) (w 0x194451445e58982 0x356c30884aea083 0x7646aa504383da 0x4116084876c9aab)))))))) (q (q (q (q (q (q (q (w 0x2702823c15b1679 0x16c443a49c18292 0x4a45c24487890e 0x2e161d28efe90eb) (w 0x412607c81070e51 0x1222825cdb51dfd 0x47c3ee504d806a 0x52c3ee504f822e)) (q (w 0x2243ee50518282 0x1f4627505380fe 0xd5e51f8356a0ab 0xd8a564c1df1591) (w 0x1bc636386bb0de2 0x39e673c83470565 0x108a7facff518dd 0x235a82bc2c50576))) (q (q (w 0xebc12548d78be2 0x1a5e34b86048497 0x119c2a750598dd2 0xb4616883a2a0b7) (w 0x31621d1c1e7130d 0xf6c49384330686 0x150c22880e8930f 0x170c45440e98a8a)) (q (w 0x417e2388e6ea0bb 0x418615c82b706b1 0x2112831c6391215 0x23cc7c0852b145e) (w 0x22042648c770fb6 0x242c2f88d470d9a 0x15e431d8639120a 0x16c40f981470bc6)))) (q (q (q (w 0x28be290888f10ee 0x14c7378e1b181d 0x14ac2a7891908ca 0x351c3ed8a9711e6) (w 0x18e4482890b1102 0x223c517836b0c76 0x41963698dd4945f 0x419e2c387f90bbd)) (q (w 0x1582834c6631f5d 0x11b4008506b8286 0x13047554c25984a 0x20da275c56f09d6) (w 0xaca836c14d0286 0x144c755506f85f6 0x31e2261c6930986 0x3aac838c0a10a3e))) (q (q (w 0x130e26181e90cee 0x31dc0ac81531fe1 0x1c442eb842098ef 0x3e5457d8eaa9fe3) (w 0x107a57dcb5b160a 0x80c2f550738572 0x1a4c16b906ea0eb 0x19ea837c3970d2a)) (q (w 0x10d283bc68b0632 0x100c5e54ffd9ffa 0x41dc34a50798802 0xf7c33a8a42a0ef) (w 0x60c0e243df95d2 0x2ba426180af038b 0x213419781f5186e 0x290e0ed87f28987))))) (q (q (q (q (w 0x130e0e8882f0986 0x2ba228fc51f1d55 0x28dc0f58aff0632 0x41ee2dc8916986f) (w 0x153a83ec66b12bd 0x32ba58fc95f163e 0x2d844964caf8a2e 0x14042ec492d8632)) (q (w 0x1f443e987811892 0x196c5ed507f8cae 0x420e180868ea103 0x42160ad86cf0ac9) (w 0x421e0ed8d2d1021 0x177a65ac6cf1969 0x13fc29287f303aa 0x3aac2ce882f0af2))) (q (q (w 0x142c7ca889b0982 0x56c0f581c2a113 0x15e427f85dea117 0x14943f9508d9136) (w 0x226c846881103b6 0xb4029873ea11b 0x13d239fc54f1232 0x5240f38bc50a4a)) (q (w 0x15e427f88471132 0x42342b8889b09d6 0x42242d584c10b4e 0xff483c44c18a42) (w 0x15042ff8a2889d7 0x169e2d88d2c8ae3 0x11b47558f951f8d 0x417c2428b5b1432)))) (q (q (q (w 0x34b678d85210e26 0x177c2c48a17105d 0x60c4174f959e36 0x177c2d885890aee) (w 0x17348434fc78bba 0x41b6836895ca0f3 0x421e38a8b611aed 0x33b44178a1d1329)) (q (w 0x104228906d1022 0x347c66381990cea 0x21342fa86c50cb2 0x2b8c44d86150a6a) (w 0x16ec5f6506d9e36 0x226c844c5891526 0x228421183011712 0x73c51c83a5113a))) (q (q (w 0x1b2c6228a1d105e 0x3c6c50c8471201e 0x169c2ec508d909a 0x123444d84ff0b12) (w 0x42344088ee3012a 0x31144268a1d105e 0x3c6c238900f0d96 0x41e47e3508d9432)) (q (w 0x36c43f985350dba 0x226c27f84c10a4a 0x3b8c04a848d18d6 0x286478d8471201e) (w 0x14d436e8fc6a0f3 0x130428b850b1d56 0x265a7e3cf1b09fe 0x22446f283fd1c52)))))) (q (q (q (q (q (w 0x3c6c2b290850252 0x1bfc33e86faa11f 0x1af460286b90df7 0x1f7c84790918d56) (w 0x16142d885bb1892 0x22542ef85dd0af2 0x1b2c44e86371142 0x20440ee8f1b08e2)) (q (w 0x1222849ca1920f2 0x3aac37d808d098a 0x84c2648c05106e 0x1aac35e85370a6a) (w 0x11c4365900f0d72 0xdd2109cf1b1432 0x1f6439183fd0092 0x423c07c81691122))) (q (q (w 0x15945f6812902b6 0x176c64985b10b76 0x77478d88a1112a 0x423e54088908fb3) (w 0x425631888db0492 0x423e1248261211d 0x423c35b86fb0c5d 0x15e42ea90950d52)) (q (w 0x3f1c84982130fb2 0x227431b900f03ba 0x204484684710d96 0x1f6650c8f1b20f2) (w 0x14846968ce118e5 0x42343ec889b1d2e 0x1f6678d8a1908e2 0x159477484c314a1)))) (q (q (q (w 0x3aac2e68a17128a 0x219c10989e10cbe 0x1b2c622884d16c2 0x41e440887150fda) (w 0x224c1958b891136 0x3c6c238900f0fb2 0x290c7e342139432 0x41e440882130a4a)) (q (w 0x224c1958b891136 0x3c6c238900f0fb2 0x34bc75542139432 0x32bc34a8d750982) (w 0x213438a892d210e 0x3e52261c2130cb2 0x149475587f303be 0x224c27f85170a16))) (q (q (w 0x84c6dc889b0986 0x18e46ed88788fb3 0x41b433d82f7113e 0x19643ec868f094e) (w 0x11cc63648678426 0x56c0e490850312 0x1b3c29a84a70b9a 0x2a3c34c899e93c3)) (q (w 0x27844178ee91122 0x21e47cd8867142e 0x19ec31c82fd05f6 0x1b14253906d113e) (w 0x130c4498db91136 0x19643ec868f0cd6 0x2dca17ecf1b0426 0x21340ad90850a6e))))) (q (q (q (q (w 0x84c78d86591f36 0x2786094855c90cf 0x2134612866b1bca 0x1a3c17e8eab09ee) (w 0x3c6c44886590fb2 0x219c26188930426 0x2d9c44f863910f2 0xbf46128eab09ee)) (q (w 0x19643ec868f109a 0x1c4217ecf1b0426 0x37941fe8129155a 0xbdc17d8c1d1122) (w 0x1afc35e85f10cf6 0xbf424e86f70d62 0x1b143ec868f0cd6 0x224c78d82130cb2))) (q (q (w 0x173c75542fb8986 0x18e40cc42fd8b9a 0x17d47cd845f10f2 0x227a0ccc2130cb2) (w 0x21e445d86390be2 0x219e0ef84208fb3 0x3c6c44d8e9716b5 0x22441fe88669177)) (q (w 0x16c0a988369487 0x3aac24684f70ac6 0x167c290884d184a 0x22ec2908f5f0d16) (w 0x1b7c0cc889b1d2e 0x1b1432c87d91df2 0xbec78d884d0426 0x290c1a38fbe8333)))) (q (q (q (w 0xcb477c87f30332 0xbec18087d90642 0x1b1432c84c31126 0x66678d884d0426) (w 0x1102109c7151259 0x56460642fb805a 0x130e304860b02a6 0x3aaa27bc08b1971)) (q (w 0x14946a747d98162 0x1ab44a28fe29177 0x365c14286610d4e 0x1c3a496ca1d0e2a) (w 0x7a48234a439b82 0xcac7ab8ae894a3 0x11142a04aad80fe 0x5541c14b73820e))) (q (q (w 0x352636c6cf0692 0x2e42103c207065e 0x2da44494b91830e 0x101265cc1f503d2) (w 0xba4742898d0776 0x1e44369870f12be 0x2e343d447918f4a 0x170c2e38eaa9a5b)) (q (w 0x353e57484329a5f 0xc5c5c58ae914bd 0x297e1fe8d34862f 0xbba4a3c149128d) (w 0x34e2177c3970592 0x26025c5c063024e 0x2aae55581050046 0x290c74282e91c61))))))) (q (q (q (q (w 0x1b4c2de8de3122e 0x356c2e28eb29a6b 0x150c25c87969b2f 0x11d473b4dc18a8a) (w 0x17c46614ddb8d9a 0xe5c5ef4e318d92 0xe5c0758b4a872f 0x2d2a073c6c901ce)) (q (w 0xe741d08bdf01c6 0x17c436680e70d86 0x295a073c6c90682 0xacc11d860b05ae) (w 0x6436485f104ce 0x38c1c140eb81ce 0xe5e36680eb0682 0x8ec30582d706cd))) (q (q (w 0x2d0c159439d8d92 0x3ac3168397073a 0x17c4366801901ce 0x2a4440c40e78682) (w 0x3c00a80eb8fba 0x18c40308b38872f 0x1b345d78aef01d6 0x39c1cb83410be2)) (q (w 0xe5e2f88dda81d7 0x362a1d0c2150215 0x3c9c71887db1e2e 0x17c41a08baf01ce) (w 0x1f746e688189697 0x2ebc577863104d6 0x39c1a085f10d9a 0x3a5c232902a9d2f)))) (q (q (q (w 0x21da075c6cd01d6 0x29c407743a18742 0x1b3440b8a110566 0x36dc78086c90682) (w 0x55c5b140ef8be2 0x3bc5d78e310fb6 0x39c2f880eb0742 0x9ac5d7844a81d7)) (q (w 0x1b34316862b042e 0x1122077c0e70be2 0xe74307803f1bb6 0x1b241a085f10476) (w 0x39bc0754a7181ce 0x39c1cb844b0892 0x17c45d780ef0cd6 0x25a44be8d8481d7))) (w 0x218481583a108ca 0x3bc33580eb042e 0x75c3410d9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1491011),(4,548888),(5,212945636320753040922190716934),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,7674764365205163180177),(27,108312164221061),(29,125358017388685),(30,73752924623179625616556165),(38,14508290530588405591506951),(42,3763527638292881416213),(45,122060220211335),(47,2072663),(51,7305658333200229924999),(60,10268844167),(95,151043193563002863555249766407),(100,1153060608063275196),(102,779215654804922503),(108,1270046982634954773),(112,32039744250524313252470804),(115,1040457420286369939),(116,9445872502344599904276),(117,1040457422366761141),(118,98967322140813),(120,846776246285287571),(122,2150098845719558013830939430526982),(125,262463237855265752723526688774),(127,4665511346542694922887894819610774),(133,139103724937380),(141,66497856775238581711151237),(145,36876001070938071840948256),(147,98966516703367),(156,391830761445163027),(175,123707340300424),(190,127005875118215),(194,8080475631340185878675),(197,9224371956933029675195),(198,999917327058518166),(202,76473561142190686250369192),(204,16980017204),(205,1031424932129833108),(211,37388999907751830774237726857619374213),(217,77379554359464781218594973),(220,68007870329103000978653317),(226,8191340761509778399374),(259,7674714813513627435144),(261,17614035657403322253988199937570127876),(262,139103322087600),(263,139101979811997),(264,1153051262415405230),(265,1139536612759576738),(269,139103590449315),(276,454892702778163205),(277,10773348923201055662084),(279,69822513563232643302219912),(288,810742502202318980),(289,1026919682631073957),(290,1026915284316102788),(291,68915524037109542349537449),(293,170158797070203461017491916287379673071620),(294,8449491560009778503700),(297,9445872497403442348194),(299,10847144907794660253702),(308,8412530502476195242009),(310,819750800968704134),(311,1035923583082487942),(312,1035927981128999046),(313,1035927981531652230),(315,19647332235249081842548777),(322,77380587606836832525205666),(323,100616455266367),(327,38386042690662957084099721668462919812),(336,1806001728584532012),(339,1040435979809628329),(342,391835709247488007),(343,1153060607593242805),(344,8523265057398753345686),(345,102266259734690),(351,126459139260440),(358,9445800424966601416864),(360,108312969576589),(366,76471310414191377426645016),(371,1216014784571498502),(375,105016045478050),(381,32040223973969267557703701),(382,1004420928095289396),(385,35737282355232),(393,126459139850336),(395,544751954487240800017577025676),(397,554661822141750711731071623304),(408,492749102924242514252317917318),(415,15089697890763104739346),(427,414364154623983636),(429,1040432130377392215),(430,7121289985950399873177),(431,103366241058964),(436,1040432130578718807),(443,87971199107093),(445,262474119626641455520105816089),(446,104465886920854),(450,99517413433477),(456,14905252968024146075666),(457,262474118076930293647676858374),(461,499956189795901522),(462,8449626698792509481108),(463,981889732597473426),(465,999920074092650643),(472,68725651234845),(487,1139516819469738129),(491,436896996973027348),(495,5192920850138506127530135626465437),(498,1031424932129906845),(502,936844940499099784),(503,47833453502471),(504,60479448473622),(509,122105418783585388170838045),(520,105015642824869),(531,626455997522892336470261244054),(532,122103906101030099490308114),(535,73753182891143742128226472),(536,88515048562736),(543,80273342496835),(544,32040223973969267557703684),(546,3911083585281550499844),(548,887298196832829572),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(554,1013432525530955909),(556,1459221259950268420),(561,125358017388676),(565,1468229558850871302),(572,74357129229057803783684231),(574,1035945575865442438),(577,76473007564201692827549720),(579,8228139677361946501152),(585,125354795393052),(586,562980193548083220),(589,15053020595190753755202),(591,923326993851793540),(593,549493036447842323),(594,932334193106534532),(596,68725986828341),(597,986377388634980484),(598,3800421126440300519446),(599,119860593524899),(602,53332622811168),(607,8707899143418367312046),(608,121510062096436),(609,9003074083391570370711),(612,135255434215631),(618,15436906659),(623,123707340300436),(626,1153027620231151785),(627,4058707082415199346758),(628,140752589652161),(629,32038858784290777862602780),(630,1076480171736342663),(632,131407076245681),(633,5192923329947298464133599705956509),(634,67103315809224227145515142),(635,950348592085876873),(637,13355376662),(646,932341890627543176),(648,8301967182756507205777),(655,8043721781721263382580),(668,9334921800491271078035),(669,1031424932129742981),(678,62871374171527409349951513),(683,69521167678161807717236870),(686,122060220711062),(689,123709488226454),(693,6376087572),(694,4612109407376003186714),(696,68726255485010),(697,1153060609606852828),(698,84122774044726),(703,53332421115933),(712,135252212474006),(723,118210788794463),(724,633901773675279406684966453404),(725,138553499295900),(727,53332622712861),(744,2150170653798360943369593620054020),(754,9445746397715266904224),(759,262474119626695511910847709250),(761,15436906723),(766,454917993693224980),(771,1031430430090764457),(774,129757741613220),(776,1013431975707672733),(777,2150098843603716500108249126813702),(791,130857387475110),(793,1031423831812808851),(794,8523220012051395698710),(799,7382507579),(804,53332153065504),(805,8389255239),(806,68725315878991),(807,15089914069593136472110),(811,1639370194458083372),(820,1135037413527748780),(824,1648378493358686254),(828,1153051260939264175),(829,131407076245678),(831,9076653868810755031091),(833,6174728260),(835,135254628819094),(843,554002134573023268),(876,15053097165180512075842),(886,68726725247036),(888,1157564209300938900),(891,1139544861513105613),(892,135802303979653),(893,9335178535360335151292),(894,1153060608667254972),(896,32988906012697),(910,1751936540138848260),(911,8191210140627708854419),(912,1769950938648330244),(913,1787965337157812228),(914,1153027620096827559),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,1157564203729944616),(920,19948751938817560292696068),(921,8264843959344669401113),(922,3252489),(923,3318025),(924,76473561164703736517214302),(925,3350797),(926,3350799),(927,232759024547804914917421809685),(928,3252501),(929,3186967),(931,633901773380108966464039813282),(932,463906499438485545),(933,1153060608666992819),(934,3350807),(937,3318043),(938,117270416639039205540323372),(941,1008892088639291413),(942,3318049),(943,3350817),(945,3252517),(947,3350821),(949,3252519),(950,30830818381368988665061396),(951,1769972931565568044),(952,14757656497436332810258),(953,1783483730447679532),(954,14905230450026009223186),(955,1819512527466643500),(956,1842030525603495980),(958,1182071540035946371522012016151145408788529192),(960,14352044320389790793794),(961,14499618272979467206722),(962,14794766178158820032578),(966,3350845),(968,2535563672157864829811295156412470),(969,3350847),(970,2515281263158676087210160513318932),(971,3689691126247949647876),(972,3219781),(973,3252549),(974,3318085),(975,3252551),(976,179776997064803),(978,14942340130748496445506),(979,218259904036963),(980,14610298737421724516418),(981,224307217989731),(982,216060880781411),(983,3252585),(984,32039854998555396720312336),(986,2990417),(988,2231320101671669092205642664525828),(991,3318111),(992,792728653515522181),(993,92919471218838),(994,80273342496875),(995,756685010740740136),(996,1026900988382969956),(999,864771401797632064),(1004,8043699249427126542388),(1005,1134987379439861884),(1006,963850593599782998),(1009,819735405523927094),(1010,1035908187637710950),(1011,684627416702812184),(1014,140752992198832),(1015,657604719426961424),(1020,8389271629),(1021,1153060604975915181),(1026,127005875339414),(1029,548917),(1035,127005875388591),(1036,1008886589873487968),(1042,227806961568845110963672760324),(1044,5839020087),(1051,810728206269186100),(1057,807167736801559851526183862278),(1059,53332488675408),(1061,1153060608197230779),(1063,96218610139281),(1065,1153045214430617760),(1067,13758922888),(1068,1040435979809554582),(1069,1031424932129874068),(1070,7084373967159050666048),(1071,968374537145360519),(1073,436899747228819481),(1075,436884902143983633),(1077,1107986125593821337),(1079,74355690162263947768733721),(1080,69822218352273219801628804),(1081,140753462198417),(1082,9076766473646993301527),(1088,127008693756039),(1094,8389353532),(1099,1134992872366907445),(1105,563017030409134125),(1108,1108007568822427798),(1109,2150098844208105591415719610859524),(1115,1139514613868953628),(1117,140753461649553),(1118,2150098844208105591415721020260358),(1124,8302030241949530955840),(1127,125909181988997),(1129,7268841412844082880644),(1131,1040457421293019302),(1133,1040455772025577641),(1134,30226355516597670351446041),(1135,15089828501747556081668),(1136,15301697639),(1137,1153052361860325581),(1139,761196308224721044),(1144,3578961118363446878225),(1149,6235720159176139391109),(1153,32989308690452),(1156,184661330094096391),(1159,68726725025851),(1160,12886237208),(1161,1107989974220185750),(1162,55315034729913677413056540),(1163,8389378110),(1164,6308945942),(1165,8255144004),(1166,8389435469),(1167,6308913214),(1168,118780872914772391302365250),(1169,1103494072113733764),(1170,32989040255001),(1171,9002880402216092672153),(1172,131401304367238),(1173,32038674262801896899411984),(1174,9335043399329604976797),(1175,67624126308374),(1176,74357461319966529617059902),(1177,1040379346839592985),(1178,34088551882774),(1179,68725987008532),(1180,84122774044758),(1181,270245118056046617),(1182,1040379347040919577),(1183,1153060609405583580),(1184,1134995625105686592),(1185,20771337597365468528672609921581719598),(1186,106115691282594),(1187,118210453250184),(1188,262472306053458114634320543810),(1189,140752589668572),(1190,6308945990),(1191,1013394038865330197),(1192,689133215487361088),(1193,1139544861513105604),(1194,1040457422433869993),(1195,68311392817365298125914152),(1196,68309917077839400690581528),(1197,968380035039117462),(1198,127008023134358),(1199,8389509214),(1200,68725785616399),(1201,1108003719927685270),(1202,7382745171),(1203,968383332164452484),(1204,8389509182),(1205,25994340200031293565616132),(1206,10738671751),(1207,67076518060087),(1208,68725785501751),(1209,8522819148252306530326),(1210,15101116552),(1211,1035913686403563541),(1212,7010469897823791005838),(1213,135802303979668),(1215,869296994543542434),(1216,30240126828564),(1217,35737819283488),(1218,6641377364520427208759),(1219,604173076852639968621816422553),(1220,140752589652128),(1221,1153060608197492924),(1222,262470492037476332793191841836),(1223,1139536611954204808),(1224,1098981675319402643),(1225,1107986125593690175),(1226,9335151509363181977757),(1227,436884902143983641),(1228,855784545856987271),(1229,1153060607526084765),(1230,1040384846075453465),(1231,67077591801911),(1232,13758939272),(1233,105015844151461),(1234,114905475432540),(1235,1153060607593390268),(1236,1071986467646333095),(1237,292763115857379348),(1238,1071983718196240553),(1239,1107986124788383891),(1240,855784546259771542),(1241,869294245496037512),(1242,1134990675491397656),(1243,106114214822024),(1244,725165861937872960),(1245,11342733465),(1246,5839028244),(1247,1031448024155627655),(1248,123709488152729),(1249,6510305342),(1250,139104194699489),(1251,116010759012502),(1252,6308741171),(1253,9445872500154973159629),(1254,302088502893881115386365616172),(1255,4563820564),(1256,1139516821281841314),(1257,1040384846075535415),(1258,131407076188334),(1259,1071980420332527792),(1260,14966276206),(1261,9445746390018014355616),(1262,9224371956933029240979),(1263,1040440376714575934),(1264,122060220710935),(1265,53332152950839),(1266,968374537145335958),(1267,118208439959606),(1268,1139511323186667668),(1269,106114214838408),(1270,13221666898),(1271,35738154885152),(1272,32989040254996),(1273,68725986730013),(1274,720660063086346385),(1275,8389361724),(1276,8389492796),(1277,15905824828),(1278,1153060607929073821),(1279,35737819299878),(1280,87971467567237),(1281,67707742032728769053245582),(1282,74357940935341591244529842),(1283,53332153090118),(1284,50581561843732),(1285,274854729019115366590001463342),(1286,8523395679381877997718),(1287,7674777876554405118097),(1288,1139514621721690274),(1289,32989040255012),(1290,32040297760945562395926534),(1291,139102919516317),(1292,126459139489844),(1293,34088551882790),(1294,1139514621251829917),(1295,67102467358087024095707278),(1296,1040384846075510839),(1297,138004212793406),(1298,9002835366219214913669),(1299,1139511323186667653),(1300,8389492828),(1301,35737819324454),(1302,69823804979448935307608198),(1303,76170628494805908358922293),(1304,53331817308189),(1305,9445602261083559821469),(1306,9445602257235134111805),(1307,1153027619291414685),(1308,98966515687445),(1309,73752924623181822760534108),(1310,8255143956),(1311,6174433300),(1312,50581091942420),(1313,1648384540672770126),(1314,8191210155471317213334),(1315,563017030409355333),(1316,436871705521209361),(1317,563000535318700057),(1318,4501464972829403914284),(1319,130855843790957),(1320,67103315912816914985099409),(1321,563017029805252677),(1322,9999974468),(1323,1098981675453816996),(1324,869295345141883030),(1325,130307430416582),(1326,9335151509363248554045),(1327,436884901674164241),(1328,30240126828569),(1329,9003042535651304448173),(1330,1013415480079679516),(1331,9335065933273747398801),(1332,58035080926042198873800729),(1333,68726725246996),(1334,869298644079460514),(1335,851279847053607069),(1336,8523427186985942753442),(1337,68725651431484),(1338,68725651308604),(1339,9224371956933029675165),(1340,53330877587476),(1341,1098977826827509908),(1342,29140413874201),(1343,69822218352273220137173124),(1344,51681409032230),(1345,1013430877135962272),(1346,1139536614974136484),(1347,436896996973273113),(1348,864776896871931929),(1349,869298094457880736),(1350,67102135271651103980306574),(1351,53331817111572),(1352,6510272582),(1353,53332622442525),(1354,436900847075696665),(1355,127008022667411),(1356,75566940623001157109170323),(1357,13221199954),(1358,247720521641435143),(1359,8301953676907440742550),(1360,9224241334949502181530),(1361,819740900598718518),(1362,30240126844950),(1363,47833453846550),(1364,53332488675360),(1365,247727118711201797),(1366,58337644426863127894892679),(1367,62870636653085369849487502),(1368,563000534983155732),(1369,7674624745369370738828),(1370,963862685744357416),(1371,7748456756011550802067),(1372,8523260544995784310824),(1373,97311141625911),(1374,1035912037001904144),(1375,8523364151426109816870),(1376,86321931665556),(1377,999887088206897294),(1378,113260906021007),(1379,3689691127350883926025),(1380,436884902009708561),(1381,7084252354570109820981),(1382,1013430876867526816),(1383,75566940623001156840734867),(1384,68727664508957),(1385,8389042205),(1386,1153027619626958993),(1387,819740904289386517),(1388,68725315444756),(1389,68725315444761),(1390,14905446628855973748768),(1391,68724979900436),(1392,932333093527847048),(1393,127008694296791),(1394,118210789040275),(1395,67102725657544451289251975),(1396,869298643609600157),(1397,9003038032051945513128),(1398,77379554359460933263442077),(1399,74356280534697629862477956),(1400,33551491928950896100589612),(1401,8389099549),(1402,12953395363),(1403,1098981675319574661),(1404,3911146644473165062165),(1405,77380587521265689953566772),(1406,1153060607928934560),(1407,1153027620096721056),(1408,1153045214095081632),(1409,118209782243481),(1410,1153045214095073440),(1411,75566055071188231870718099),(1412,1139510222534189209),(1413,68725987065888),(1414,7121298999747663904913),(1415,626467483461876804168786804881),(1416,720662262310944901),(1417,51683154124822),(1418,292768064666312729),(1419,1139516820879065248),(1420,11342733336),(1421,9224227824150620029085),(1422,103366240837765),(1423,74357461319943989628690514),(1424,8117414171977224265876),(1425,1153060609606852796),(1426,1108012517093875847),(1427,6107619350),(1428,636364051456599911014700556424),(1429,124807187701924),(1430,124806717800596),(1431,1787965339506745350),(1432,140753462108336),(1433,127008761372838),(1434,127008962699430),(1435,9445602261084834906272),(1436,1040432131183132807),(1437,9445746381770468901024),(1438,549700692145365843807141281937),(1439,936845490254913671),(1440,1031423832416747653),(1441,1108016912255041711),(1442,1107986125795221654),(1443,76473819180408546650243222),(1444,1040435979809603759),(1445,76170850062914121641664636),(1446,127007552766087),(1447,999899734335553686),(1448,8301827554674377588872),(1449,66497856797758229383905413),(1450,702640713217089569),(1451,1071978770998018193),(1452,435805372385088021483240956039),(1453,1153060607929049303),(1454,85772108734599),(1455,134155788370125),(1456,1139516821281816738),(1458,1135011022027219100),(1459,127008962699471),(1460,810733703222796349),(1461,9298194926832661831741),(1462,9261364533069014925476),(1463,16980418723),(1464,125355601207437),(1465,262471096500386141205076025350),(1466,1153045214430683343),(1467,51682885427219),(1468,77380587377132908953485472),(1469,532369531816794499237045960839),(1470,515041091276020755919761637440),(1471,923346788416626824),(1472,76472675441733133644497041),(1473,68723839295520),(1474,1031424932129873981),(1475,37387422310420),(1476,139103322030256),(1477,7342614882188531015815),(1478,14647012062339038109700),(1479,869298093987987519),(1480,968376736168444051),(1481,118209647976595),(1482,50583038042137),(1483,14905446628855839596585),(1484,25994340335139282386731012),(1485,7121262956098378498064),(1486,2287643990609495269397),(1487,59929558360084),(1488,127008761110703),(1489,47832917008403),(1490,34088551653395),(1491,118210453495989),(1492,423386197419933718),(1493,9445746393866840514580),(1494,124807321936022),(1495,125909249466501),(1496,6510305312),(1497,262473513614020486333089488900),(1498,30240126918697),(1499,307041168527758110209454997532),(1500,88514981232656),(1501,981897982156210240),(1502,3691388975),(1503,391843407506776071),(1504,7674638256169058181253),(1505,981902380337037398),(1506,14899929223),(1507,68725986951200),(1508,16912310332),(1509,262462633392378466706752110620),(1510,8389484636),(1511,563003834994483255),(1512,118211393142934),(1513,68725651243067),(1514,8187682863),(1515,15101100168),(1516,6308634671),(1517,1099008066954502340),(1518,127008492937426),(1519,1098981675453816980),(1520,436900846203306001),(1521,9298127387684947132540),(1522,2150098845719594947859730302967830),(1523,563000535318634528),(1524,68725651284027),(1525,22542136057861),(1526,32040260876464611278397460),(1527,869298644079050780),(1528,8523220013705361375385),(1529,1139516820879220900),(1530,2150158270771006118223683948429316),(1531,87971199107207),(1532,1139516821214609553),(1533,125357614342280),(1534,1139537714687279268),(1535,876638),(1536,28412966791683175514284073),(1537,6308765755),(1538,130857387704535),(1539,108864805675144),(1540,67076719501344),(1541,1153027620096893104),(1542,108312969494662),(1543,13221158932),(1544,1026940575633997924),(1545,35737349513248),(1546,968378385771700374),(1547,139103321989303),(1548,100616052613255),(1549,138000991436894),(1550,9076766462650871070886),(1551,67076719501374),(1552,7382483003),(1553,127008023109777),(1554,981902929958592674),(1555,15436906537),(1556,269902968788186869195566759980),(1557,269902968788186869195566759997),(1558,33551602663459632861003820),(1559,12684599388),(1560,2150168177918171692144604718940204),(1561,6174761028),(1562,626471413061253001856599474333),(1563,140750441693341),(1564,16040018014),(1565,125357210992681),(1566,127008023117960),(1567,9261364528668149719208),(1568,126459139194896),(1569,53332488609824),(1570,1108012515215138985),(1571,968379483134885942),(1572,14942340134597927993410),(1573,14610298741271156064322),(1574,135255434059942),(1575,7674566190327542120583),(1576,1004420928095387712),(1577,563003284902903825),(1578,53331481591825),(1579,563003286044024861),(1580,106115355779234),(1581,134153036390452),(1582,815248301188522150),(1583,3763487110841554223108),(1584,1135007168165814326),(1585,1098984424098521116),(1586,114362967720069),(1587,127008492937366),(1588,127008492937239),(1589,125357614235780),(1590,118209782268051),(1591,74357461319984127709347974),(1592,13960265861),(1593,125358285881542),(1594,122060220588167),(1595,9076838537839242395780),(1596,936844940499099788),(1597,68724979900441),(1598,6174179347),(1599,4021840609817492029444),(1600,32946918347689637716729917),(1601,463904850171019311),(1602,463906499438460975),(1603,144296838723706290810476723457673614475268),(1604,454893802491289620),(1605,292766964148019217),(1606,1008906931979452512),(1607,815248300919816325),(1608,262469584900308693211339366420),(1609,55531511422981),(1610,563017030878896181),(1611,4219246330294658346999938901147780),(1612,8389492827),(1613,756690507694579752),(1614,140752589545632),(1615,10939588632),(1616,6198795139782940852264),(1617,99516540985477),(1618,9335178535360133865692),(1619,562985691710201881),(1620,6198813159129051332648),(1621,1108009217821393049),(1622,8449491581454282096700),(1623,140752857964720),(1624,30226170995112636873490436),(1625,64985961599428849659052072),(1626,999917328870596761),(1627,815239503753126021),(1628,6641553025798427353140),(1629,6174449683),(1630,87971199090823),(1631,8191223664072585445529),(1632,9334921799940239065116),(1633,1099004218327867565),(1634,9076766467046702309459),(1635,1099008066954502308),(1636,824251100920053800),(1637,6678478045741919027240),(1638,74357424264358147300638888),(1639,58337423119980733416595496),(1640,140753327890608),(1641,1031423832416821381),(1642,140752589668512),(1643,15053020599040051101762),(1644,391858252256043033),(1645,918837137985609860),(1646,35737819299862),(1647,139101174259764),(1648,1153060606586691772),(1649,47833453633555),(1650,139103590695108),(1651,8389402691),(1652,436878302859436054),(1653,436884899660742676),(1654,53330877587481),(1655,1139536614907412668),(1656,53332152950813),(1657,2150098845719558045365482201071620),(1658,123707340431513),(1659,7084369465202650300469),(1660,118211258417287),(1661,436884902009823261),(1662,436884901674262557),(1663,15101255815),(1664,114362364010649),(1665,1013431976714281105),(1666,1153060608197550268),(1667,139103322226908),(1668,563003834994450485),(1669,123709958095008),(1670,1031427680908943508),(1671,6510272579),(1672,123708212846745),(1673,3689713644246086500356),(1674,15436906563),(1675,549493036112338997),(1676,67074706038837),(1677,9076766458802244731033),(1678,14647106643980540108804),(1679,130857387729111),(1680,105007723020320),(1681,999917328669024391),(1682,35737685082141),(1683,35737819324445),(1684,1040432131183288470),(1685,32988906012701),(1686,2150158270771006118240176891420676),(1687,8302039254097393516596),(1688,106113140965524),(1689,92919739514929),(1690,309517050119110522834740813868),(1691,269902967459890680502558244892),(1692,92919001432212),(1693,13893157000),(1694,1013428127551135879),(1695,77380587638366978658607266),(1696,127008023093384),(1697,8302034753246813757597),(1698,14430101639),(1699,125909182128261),(1700,126455917215785),(1701,139103590695076),(1702,1108003719927357575),(1703,58337681351883070110957725),(1704,563003285574262839),(1705,837766849014022289),(1706,292756517445337105),(1707,184665178854596625),(1708,51681207705638),(1709,123709823770784),(1710,1040449725516931225),(1711,35738154885168),(1712,936857587298803845),(1713,130857387614374),(1714,1013431976714698909),(1715,1013431975909367965),(1716,35737819324438),(1717,391848905400557593),(1718,562985691106394148),(1719,33539064520742),(1720,7563957791726800871560),(1721,1040435979809603750),(1722,140751381332143),(1723,9445872502352050094242),(1724,562980193548083225),(1725,140753461969005),(1726,9335178535360133562461),(1727,129757741613093),(1728,5756068777312087449624),(1729,15033098307),(1730,5839044630),(1731,436884902144081949),(1732,391843405828882440),(1733,1040435979809603719),(1734,62870636630565721706995752),(1735,262470492037476332793527459884),(1736,69822587372734632858665105),(1737,4095641094161963606038),(1738,1040457421293019305),(1739,76170628674978484178911356),(1740,1842008535035191302),(1741,68725986852924),(1742,981897982155882520),(1743,123709689569415),(1744,84023517582450822507331602),(1745,238713322386694149),(1746,170161456337575601869779096912309474443270),(1747,104465886920857),(1748,563017029805056045),(1749,144296838723706290810587421937615168020501),(1750,563000534513369133),(1751,391858251249393671),(1752,14631444613),(1753,292758717542432797),(1754,74356059200793093166407842),(1756,139103590686896),(1757,129756332163183),(1758,1098977825819983900),(1759,968389381894627481),(1760,3689718120907678990340),(1761,51682885181459),(1762,824251651548455047),(1763,262474119405294048980687765580),(1764,2150158273491163044394179269541892),(1765,67103426624814251550908551),(1766,68726859505751),(1767,292749920375586836),(1768,15089733919008555704326),(1769,47832447107091),(1770,68727664689229),(1771,968373436425642131),(1772,1008890439305035872),(1773,127008761110663),(1774,91815529660471),(1775,135802303979684),(1776,563017029805154349),(1777,7382720599),(1778,60477502054422),(1779,1013416031312691357),(1780,125357211312192),(1781,13355901015),(1782,262472003526792244406432153644),(1783,32989308690457),(1784,4612176961917619044372),(1785,126459139506230),(1786,262463237744553761983627837444),(1787,17614096561584327188230061121174118446),(1788,1071983720276615337),(1789,8412679160296561352741),(1790,8707899145068238733486),(1791,436899746557763616),(1792,130855843766437),(1793,126459139588160),(1794,56631157809239),(1795,53332421566496),(1796,60479649800254),(1797,1008926177124515936),(1798,140754468847821),(1799,262474421489161483201370275844),(1800,9335047910074916995096),(1801,65894242622850079749456006),(1802,604171565363247490315808981016),(1803,56628540252207),(1804,122060220588179),(1805,243223518479818758),(1806,454892702778335252),(1807,96768366002309),(1808,2213847997219260760069),(1809,968389931113570457),(1810,8523265057398552051848),(1811,309517049787010571166800076853),(1812,1648378493358686257),(1813,2150098843603716468584700197396484),(1814,1819512527936544812),(1815,391847256133115929),(1816,127008962420909),(1817,436896997308817433),(1818,463922444504342535),(1819,1040435979809628313),(1820,87971199082632),(1821,32947139744644019507281964),(1822,68725986967572),(1823,463904850171043881),(1824,29138736037896),(1825,549493033964593171),(1826,34088820334630),(1827,9298172429180926763132),(1828,74357424264358147099312296),(1829,87971199090835),(1830,67077122302031),(1831,47833453879321),(1832,32988905898009),(1833,1013431976714698785),(1834,2150183033198790699673190064619524),(1835,2150158270771006118239079124811820),(1836,68727664730189),(1837,819747495520755752),(1838,9335183031809378451618),(1839,119860593524843),(1840,53330676457501),(1841,7084360440965059412075),(1842,105561505751093),(1843,307041168638452088749129302044),(1844,163425616602537183589726994436),(1845,454899300049461268),(1846,139103322210457),(1847,15101116612),(1848,1139511323186667673),(1849,1040432131183337622),(1850,14966841454),(1851,9076838540037124972679),(1852,74356059173766546995822742),(1853,7181320242),(1854,16912310364),(1855,292763115857453076),(1856,69521130771166710578872454),(1857,6308716599),(1858,6308732987),(1859,141304223498304),(1860,9334903781686459678748),(1861,14610384314611744227394),(1862,134705074331846),(1863,139103590449316),(1864,77380587539285585618550941),(1865,135252682399907),(1866,122060220711095),(1868,1319609671501783044),(1869,7181353014),(1870,1157564204669730870),(1871,69823399128566812112076953),(1872,98530332310453589293457414),(1873,9002826355171669549204),(1874,1108003718585311410),(1875,604182446138422438739300499484),(1876,8301904128514842706080),(1877,981897982156111924),(1878,104465886945415),(1879,14905446628856175190060),(1880,981897982156128310),(1881,1135026966690889852),(1882,1035947774888738918),(1883,123708011634857),(1884,140751448440943),(1885,1013416031178530973),(1886,15089828501749569593365),(1887,1013416031178530978),(1888,106113677393948),(1889,58337644489923968843964578),(1890,1099004218327802025),(1891,125907236135081),(1892,633894518238546095172650008724),(1893,1139536613564719249),(1894,981897982156013608),(1895,1139536614907412644),(1896,567034875600269069930292519048),(1897,77378373745326065670439072),(1898,59243416400319521383055493),(1899,563009333223759925),(1900,563000534983155748),(1901,32040297805993102333558828),(1902,14905446628856040955950),(1903,6198808639032118452264),(1904,3579091739246523310141),(1905,123708347064473),(1906,5756032705080064180249),(1907,134152566628500),(1908,98966516727829),(1909,121508718878740),(1910,4462595633270683776317297701994550),(1911,88520954478620),(1912,756693258352263196),(1913,29139205824534),(1914,1040457421158785193),(1915,144128933447737351),(1916,102266461036706),(1917,126457595928741),(1918,8744788114220317450372),(1919,1031427681043259561),(1920,105015642783906),(1921,9076897063191639670932),(1922,9335047910077265846336),(1923,6678405983748827086872),(1924,123706400776261),(1925,65965089389670053909351535265074847765),(1926,626465670110148971608518500514),(1927,74357719596934550942761128),(1928,1112493574183149725),(1929,47854155157663836598005195489648148488),(1930,1153060607593291949),(1931,869299743725289634),(1932,1040432131384615062),(1933,139102583685172),(1934,126458199318614),(1935,10847144917140509089798),(1936,126459139768406),(1937,59848580340443732211957862),(1938,869294794445946934),(1940,1139530566855147724),(1941,8449478080004202184840),(1942,1842008533156143110),(1943,126458199195689),(1944,139100368904339),(1945,100617059377302),(1946,16980295843),(1947,14905532221990992617516),(1948,110621213959702601924067388),(1949,1139534415548506272),(1950,1108010317802823878),(1951,549700692219197857197966205078),(1952,141302344679488),(1953,67074571862063),(1954,67102135271651103980339350),(1955,1013428127551381666),(1956,125358688239702),(1957,8523220013705227059332),(1958,76168119602493448403320956),(1959,722987208043732520057752944644),(1960,2951753796110950449160),(1961,999895335752171674),(1962,1108012517094187174),(1964,140752589545625),(1965,9335065929424517562561),(1966,53332152868889),(1968,306278311980670996),(1969,67102467358088673363148942),(1970,8302016736099391078562),(1971,1130507972356915350),(1972,9335151509363719110844),(1973,9297920205609078169724),(1974,6678505071188846551193),(1975,8301926634965758427268),(1976,9335151509363718848605),(1977,47833319448601),(1978,68916446482411712974741636),(1979,123709689569413),(1980,8191340761509778399382),(1981,238718270792957957),(1982,1153045214095073473),(1983,55012803184930330922893340),(1984,1013431426018943123),(1985,7932987261437885997188),(1986,54407565547911163182891060),(1987,67074370428967),(1988,51682885427225),(1989,9445773411064881676422),(1990,1153045212618367129),(1991,8523143428317742030930),(1992,15369609380),(1993,1008892086827352157),(1995,127004733988935),(1996,129757741351045),(1998,270245117183557637),(1999,135805055565988),(2000,761194658957279365),(2001,1035927981732978822),(2002,309517049787010571166598676524),(2003,1071986467646316713),(2004,702645111263600673),(2005,77379775832995202162032773),(2006,1153027619761291417),(2007,140753327726768),(2008,68010231796101449700802584),(2009,9445759910163349291184),(2010,122060220711091),(2011,17614360195764928077432756408097587204),(2012,2535563672459985595237813312790574),(2013,114362498449417),(2014,779210706197250184),(2016,722987208486467894123423760388),(2017,810732054760554512),(2018,8523220015354763034774),(2020,20771337609743961784390298834861129753),(2021,32039928772019790211653652),(2022,307041168638452088749129244700),(2023,307041168638461097597651427356),(2024,756690509506084885),(2025,569517103277352646072947966097),(2026,9445746397716005126301),(2027,819740897712709653),(2028,9335047910075655233576),(2029,436871705521192977),(2030,77378373745322217581068448),(2031,5192905994554511962466671706652840),(2032,15503843494),(2034,62870636653088118829883534),(2035,55530840432660),(2036,1035913683047718933),(2037,2150158271677774314969489882882095),(2038,5192915886892151724596410553991325),(2039,16979919011),(2040,4058720596511609569328),(2041,139102583701558),(2042,74357461319984127709347991),(2043,125359358738473),(2044,1139516821416157346),(2045,125359359328352),(2046,77378373754336014643912866),(2047,42540285907390561996504451674289750176),(2048,869296994006646920),(2049,1040432131384614935),(2050,8523265059048020844697),(2051,1026900988382969897),(2052,125354526449688),(2053,1026913083816198276),(2054,125356405588009),(2055,125356406538292),(2056,14966300782),(2057,126455112310824),(2058,15436906664),(2059,126458870956128),(2060,126454038077464),(2061,126455112728600),(2062,10939998248),(2063,125354794885148),(2064,125355601133596),(2065,74357940741665904264421384),(2066,126454306512924),(2067,126455112761372),(2068,125355601100824),(2069,135255433986211),(2070,53332152623125),(2071,15503482966),(2072,1013431426018992285),(2073,10939580502),(2074,262472608284849956900842233900),(2075,7382458423),(2076,68726725287956),(2077,1153060607929049248),(2078,125356539822121),(2079,1153045214095081665),(2080,15905824860),(2081,8302034753247484600477),(2082,3763527634444456624153),(2084,1823994134646661126),(2085,74357387384380798763606178),(2086,936857587298902149),(2087,7896021699202881994838),(2088,7896030706402270937174),(2089,7895967656007152246870),(2090,936836693155217543),(2091,59927746158624),(2092,4612172462717045014564),(2093,463922444504809551),(2094,1108009218089869462),(2095,127008694264004),(2096,29140346839060),(2097,138553901154345),(2098,8389279821),(2099,68725986926624),(2100,140751247114413),(2101,9076766473646993776787),(2103,9445669819477828960418),(2104,923334141617086609),(2105,292768063928246304),(2106,9445746396615687774353),(2107,9445795941709147390145),(2109,68725987008574),(2110,16040042590),(2111,18112881625604793548187294657159725073),(2112,1099005318041018564),(2113,130857723101233),(2114,999917328870719671),(2116,32040260898957320446484500),(2117,67103315957862808272740506),(2120,9335092953771664892092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2670500 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39da077c6c91985 0x421cbc6cd08f6 0xe8622484610ce6 0x3d9440c85871451) (w 0x127c25286590fb6 0x183c304823f0ca2 0x29c41598a050742 0x18c4315902b04ce)) (q (w 0x39c36483410d9a 0x11c42f880eb072e 0x48402140e781d6 0x8ec1f383668087) (w 0x29b453140eb8d92 0x2ce21d0c6c91e2e 0x17c40d446182ba 0x298e02f888292fb))) (q (q (w 0x20ba538c0ed09a1 0x2d8e452881115b6 0x330e29685810ad9 0x186c41082611f1d) (w 0x36de295854f12be 0x1c3a73bc2bb0839 0x1f443c0896909c2 0x1b4c73b8e978cae)) (q (w 0x1604411880b076e 0x1bac1db89f90b1e 0x282a73bc3b70da6 0x1c3417084e10ad2) (w 0x1b8c5e4841d0e1e 0x27dc3698c95097a 0xd1c4d14f27876e 0x34a41be82931347)))) (q (q (q (w 0x20625f8cbf1012a 0x122a7abc44b1ede 0x2fc27afc44b0892 0x12dc4c64bf184c2) (w 0x108c20f86ef05be 0x34da377cbe717d2 0x11bc7ba4d378716 0x3e2c6bb8fab1fc2)) (q (w 0x3dd60f884329edf 0xdca256c1330959 0x152278fc3711e3e 0xaec3744b7396e6) (w 0x257a7c5c3bb083a 0x10727cac91705d2 0x9b27cdc3fd077a 0x13f4366805d05ea))) (q (q (w 0x414202ec62b0c5e 0xd2c5c844fd829e 0x46e0fd811a9723 0x14420fdc6c50ded) (w 0x168c533451183ee 0x299e38c8f8c8def 0x14e24adc15b12b5 0x14dc83544098812)) (q (w 0x30fe3538c3e8a73 0xe8260ec6cf1839 0x305c72343a18816 0x35de38a8d769c8f) (w 0x65269fcb6f1a7d 0x1c5414241958d8a 0x31de3658c76850b 0x422a7c6c2ef20dd))))) (q (q (q (q (w 0x190469b4fab881a 0x30b63218c2c9a6f 0x91a59ec1e91679 0x51c6c842478546) (w 0x2cee38c8b3a9b23 0x12fa7b2c4af1ec9 0x85c74f44bf898e 0xc5e1008316898f)) (q (w 0x3faa279c71509e5 0x864147429d853a 0xa3e14e8df68433 0x1e42005c0090015) (w 0x2f34377429d97fe 0x22b46af88be8ddf 0x242c31b89048f23 0x8d46e2844a9bef))) (q (q (w 0x3716771853b0c66 0x101c78b897f18b9 0x317657a8261054e 0x12e40b38ac71b09) (w 0x2b1e4de852b0a86 0x191c32289851169 0x209c07088b8930b 0x110274fc00700be)) (q (w 0x2b1c48c800309b6 0x4244524ac79b0a 0x303c1264fbf904e 0x35fa7e3c109181f) (w 0x14fc76b8ed90ca2 0xd9229fc3b708a2 0x2ebc077821901e6 0x1b2411a8ef50be2)))) (q (q (q (w 0x86677a8451137a 0x3cc09481f311cd 0x119422889bd1b0a 0x204276bcee31a22) (w 0x3b5c41388131a12 0x2482684c52b00be 0x1b4c6848db71cb2 0x2402f88271046)) (q (w 0x34242de8db69deb 0x17c76b88271dea 0x9d431e87cd0f5a 0x342610c86150bea) (w 0x3e2472c85bd1241 0x229445088910da6 0x3e3a490c00700be 0x22d45208e8b0b7e))) (q (q (w 0x24840848a611172 0x36de295805f000e 0x2bb277ac32b0519 0x229c41887190656) (w 0x17c45c8fc715a6 0x864490825d042e 0x9d431e87cd1a12 0x4243b686150bea)) (q (w 0x18f43e682191242 0x342430a85f504ea 0x3964017845895db 0x411445c86d3137a) (w 0x24840848aed1b6e 0x1f343cc87af00be 0x18542fa82750c7a 0x1a8a3cccd090432)))))) (q (q (q (q (q (w 0x36141fa81290cfe 0x19fe29586d312d2 0x11440948ec71f89 0x119413089bd1b0a) (w 0x3efc02f88771b2a 0x37e4232866b0cfe 0x1e646ca82610d9a 0x1eb410c8d0902c2)) (q (w 0x17c13a863d0f9a 0x1e5210cc6150bea 0x28bc4138fbf10de 0x243447288a51196) (w 0x111c2f747998ba6 0x1b4c33f8e590c8a 0x14ac2a785bf1bc6 0xc9432e8cd0888f))) (q (q (w 0x21dc3cc8fc50e32 0x153c6f185bf088e 0x14ac02f8d850252 0x39c10c86150bea) (w 0x18b433588d708ca 0x3352223c6cd0be2 0x17c2e985b11282 0x196c5388f908cff)) (q (w 0xc9409482b08f33 0x1c6433f86951232 0x19fe10b8521082e 0xd642e28a77112d) (w 0x87435386ab1d66 0x15e430686090f32 0x3efc4de854308a2 0x14ac33f88cb145e)))) (q (q (q (w 0x17c436684c90a42 0x39c4528219088e 0x4a4563444780be 0x26f42a184b9100a) (w 0x14ac51788271f7e 0x17d402f88a5121a 0x3acc2b380e70432 0x1b34264805f0cb6)) (q (w 0x111e2f884470cba 0x19fe38c820919a9 0x15042a18bcd05f5 0x1c6476085e685f7) (w 0x7b477447ad8ba6 0x22845f584408f5f 0x26f460788791022 0x72c7778a650f5e))) (q (q (w 0x398a3d7c5f50ba6 0x1ebc2f147cd8c82 0x15e42c987ad0f5f 0x16c42de85bf05f6) (w 0x111c3698e59163e 0x148429580e70d9a 0x111e10c85f10bea 0x14846e385b10f5d)) (q (w 0x1b4c72c82190c2a 0x16042bc8447130a 0x1ebe29585410b26 0x326444bc65117b5) (w 0x185458f8dc70d4a 0x2486295864d0be2 0x1a947cf8efd17b5 0x1de415c8282945f))))) (q (q (q (q (w 0x18b41c682db0492 0x194433e89f91e1e 0xdb471688a694e3 0xad4700866b12d2) (w 0x28bc538860d0482 0x18f43518a151b0a 0x401780251296 0x15e43e587a7003e)) (q (w 0x126c3d487a50882 0x16c42de82fb0f02 0x14843d784511242 0x8642f886150bea) (w 0x26143698e59000e 0x18f6295864d088e 0xbec2bc85930f59 0x1ebe29585b10b7a))) (q (q (w 0x371c49085811535 0x2614326863d0f5e 0x148429586d31cb2 0x18f622386150bea) (w 0x15e43e5cd970bc5 0x3efc0878eef0a82 0x148429585d3137a 0x114422d805f114a)) (q (w 0x3e043cc87ca9243 0x39bc42287db08de 0x43c6a388811dde 0x229429085d31f7e) (w 0x298413d8372930b 0x1f2a517c3350266 0x1e64517882703e6 0x24844c285430af2)))) (q (q (q (w 0x18f444788b9114a 0x864290852b00be 0x7cc725463d888e 0x17c44087db022e) (w 0x176237805c8f97 0x11be29086730b96 0x3d4a440c45b2101 0x25c136818903ee)) (q (w 0x18bc24480590fb6 0x4cc29084fb0b8a 0x11bc36488811d66 0x17c45d787cb104e) (w 0x86422388b90c7a 0x189c54c418980be 0x211227dc4750896 0x17c2bc859b172a))) (q (q (w 0x72c0b446278a56 0x122403486270bce 0xacc1a186e109f6 0x2f6c0c486750cfa) (w 0x171409988770a42 0x11bc36488811d66 0x3bc5d787cb104e 0x111c45c863d0be2)) (q (w 0x21120c4c05f0432 0x209c2f381ed1ee6 0x1484313805f0b8a 0x13ee228805f104e) (w 0x13ec7a083fd06f5 0x209c2378eb30312 0x17c48688b90f96 0x1c10c86150bea))))))) (q (q (q (q (q (q (w 0x22042f88baf088e 0x27720c4c63d0d92 0x1142558c6f0d5e 0x21544198465142a) (w 0x24f466c85b1118e 0x159c30a852b1f12 0x6ac05d80a688df 0x3ce421083a503c6)) (q (w 0x267c3af87d71c52 0x1e0c0f6818307fa 0x208c40488150936 0x1c30a85d308de) (w 0x14ac32686d31cb2 0x11044de40a78ace 0x3ce2237c00301b6 0x1dc427dc391071a))) (q (q (w 0x1e9c3eb86a308de 0x1ea43c287830f4a 0x29c45a88a70c4f 0x164c2bc80070c2a) (w 0x3964326856705f6 0x371a053c52b0da6 0x3bbc2f1467d97fe 0x16c43d780a70ee3)) (q (w 0xbec2bc85930cfa 0x185429085d30ace 0x14ac32686d31cb2 0x1dc62e98770814f) (w 0xdea02ec67300b9 0x2eec6ce83fd1cbe 0x1ebc3b8805d1d62 0x19f42bc85930b62)))) (q (q (q (w 0x1c30a852105f6 0x14ac32686d31cb2 0x32641628d3480bb 0x29c02e8499111a) (w 0x2ebc44081890c9a 0x18f41a686c901de 0x18542fa852b088e 0x30ca02ec2190be2)) (q (w 0x16044468c991902 0x3c3a053c52b0922 0x626347862d05da 0x26220c2c3490309) (w 0x866104867f0ade 0x17147ea42ed8e32 0x253c4de44478b36 0x344423e845100c6))) (q (q (w 0x18e2a580951dc6 0x124672c864d05f5 0x209c40486d30b26 0x1dc224cc52b00be) (w 0xbec2bc85930b8a 0x14ac3698e590c9a 0x223a31ec5670a42 0x1264031863d20c6)) (q (w 0x129c02e85f500be 0x7fc541463d8ace 0x24862cd85210f97 0x3e2c30b8bcf15e1) (w 0x1eb440a83fd133e 0x20843698e590b8a 0x63c2cd8921104e 0x1484295805f0c7a))))) (q (q (q (q (w 0x185e003856700ba 0x15e42c985b10ee1 0x119417d854f0c7b 0x396443d8ee30c9a) (w 0x22e445986d30c72 0x14ac02f86171026 0x159c02e85f50a42 0x10541c48af08c2f)) (q (w 0xfd417c89691f16 0x1b4c00381c30382 0x1a8c237839085f3 0x361430d861912d2) (w 0x229c7e382f90252 0x17140f681830f5a 0x1e9445985f50a42 0x22d42b3852b0c9a))) (q (q (w 0x166c3698e59000e 0x17c45c8adb1062 0x3b2217cc05d0c2e 0x3efc4658f411282) (w 0x12b407083fd01e6 0x24344858639111e 0x17402f85d310ee 0x11a4796439182c2)) (q (w 0x231c462849b01c2 0x12b4321837a8c33 0x18621bdc3fd133e 0x1ebc1bd88c50c72) (w 0x3e246c28e590b7e 0xbe409983910da6 0x1742fa85210c2e 0x375217cc0070ace)))) (q (q (q (w 0x18641b983918d36 0x14ac46286390c3e 0x3e240998d8509b6 0x231431c887c8c2f) (w 0x3b8c46980fe8c33 0x351c4478d011b8a 0x21dc48588270c72 0x2e2c23e40ff8a42)) (q (w 0x152c24c8dc51dc6 0xbe42b384a70bea 0x4a40c2449980ba 0x383c0228d850956) (w 0x126c08880fd1b32 0x3cc42d864d1022 0x208c36989bd1cb2 0x327c00485670a56))) (q (q (w 0x248446987c29243 0x12640f6845108be 0x152c25380ff193e 0x234e02f805d05f2) (w 0x327c2e28f331e7d 0x20c0a884aa9243 0x36142328489011a 0x234c76389210252)) (q (w 0xbe4290849903da 0x1f2c4164499993e 0x193417d85790b26 0x126440786d31cb2) (w 0x159c2fa85210c72 0x129c17c80ff0a56 0x12662a5805f00ba 0x1dc62bc85930ee1)))))) (q (q (q (q (q (w 0x193433e863d05f5 0x126441086d31cb2 0x14ac02f854b01fe 0x129c02e85f50a42) (w 0xcfa07fc2f90ace 0x1a8c7e3846f09f6 0x1ebc3d387d7118a 0x126c3d487830f4a)) (q (w 0x1b4c72c864d0cfa 0x1484295890711b2 0xdac2b3805d0bea 0x1d5219fc0ff05f2) (w 0x190c3c08af11f72 0x359441a44998cde 0x22845c28bc889f7 0x126479b463d9116))) (q (q (w 0x27b430644998f4a 0x37f23aac23510b6 0x1d543f9832d109e 0x332411f8f988f97) (w 0x20b443c87f1167a 0x415c0e587cb1092 0xeec64589f90ca2 0x3f1c31e8499056a)) (q (w 0x396431c85f500be 0x14ac3268adb0da6 0xe944fd463d8b62 0x3d123aaceff0eaa) (w 0x11445638ec70252 0x1d5444981090a8a 0x21f441988550306 0x13ec31e88c714ca)))) (q (q (q (w 0x17429085b10f5e 0xcfc31c82f9094e 0xbec2bc80ff15b6 0x159c3698e590c9a) (w 0x257a2b3c52b0bea 0x14ac2b3839b8736 0x391c465433f867e 0x943cb456780be)) (q (w 0x5ac09681310972 0x73c6e785430a8a 0x3e9a3cbc52b0206 0x104c780867b0cba) (w 0x23422f84888f97 0x55c0a8847d0fb6 0x7b40c187cb0386 0x159c2e28797108a))) (q (q (w 0x21dc4858639111e 0x148402f854b067e 0xbe4253805d0bea 0x16f470240ff81fe) (w 0x3cc42d8fbe85f3 0x1e542df905a867f 0x159c3cb82f9067e 0x14ac2e98cf5104e)) (q (w 0x223c472890d0bea 0x17c02e890b0c72 0x11446888e9e867f 0x223c486852b0a8a) (w 0xcfc02e890b0c72 0xff4256479580be 0x209c7df8ebb1196 0x12b602f8639111e))))) (q (q (q (q (w 0x3b8c0ff8deb11cd 0x18e444780f3095a 0x174485879500be 0x12b602f833f1172) (w 0x243441381031d3d 0x12742d6479580be 0x1e5403181f31ab6 0x223c07f84ad108a)) (q (w 0xcfc02e890b0c72 0x185c453406380be 0xe44707433f800e 0x187c08380f906e6) (w 0x14ac0538d8501c2 0x16c46a140e18266 0x222444580e08723 0x283a070c00710f6))) (q (q (w 0xeec64544ad865a 0x185c24c89cc8c2f 0x3e4475884ad0fea 0x3f1c44881ed046a) (w 0x22d400380ff0a42 0x193417d85931062 0x17d405386d31cb2 0x2cc23cbc0630a56)) (q (w 0x1c6419587af20fa 0x1e5c45947cb8a42 0x3843e5833f06f6 0x17d4053800700ba) (w 0x18c32686d31cb2 0x3e2c24c40e18a56 0x1f2c40a897107fa 0x204c4118821101e)))) (q (q (q (w 0x29c72c864d01c2 0x1742fa852b0da6 0x1862070c00700c6 0x1b4c1bd8e590f5e) (w 0x18c02e85f50a42 0x4cc6c28f8909b6 0x2084459800704ea 0x38602e80e10c72)) (q (w 0xcfe32e832119a1 0x12b41dd8c8b0fe5 0x20bc0f6863d0932 0x1742908fc7112a) (w 0x396432682fb0b26 0x1d542fa80a70da6 0x14ac031839b01c2 0x5fc24f8bba895b))) (q (q (w 0x70c79f80b70166 0x4a400f8f01038e 0x114456384411d8e 0x20cc0f68109137a) (w 0x3fc25688551126 0x396432682fb0b26 0x1d543e685f5014e 0xe6c2d886d301c2)) (q (w 0x1ee205bc52b00c6 0x11a46b68d850d3e 0x366408880fd0582 0x39dc6078c950e12) (w 0x2dc40a88110932 0xe6c2d884fb0936 0x164c2bc836b0a42 0x29c72c864d05f6)))))))) (q (q (q (q (q (q (q (w 0x3843aa87cd0bea 0x2de03186d30a56 0x20844628fc7113d 0x1742958755016e) (w 0x189a05bc06301c2 0x241c41088d91f8e 0x1b4c72c85f5014e 0x10a234c52b0c9a)) (q (w 0x117c043823f0136 0x322c3f88b3d1992 0x126443c82b50776 0x21fc41685b11f8e) (w 0xe6c424880f1116 0x2dc30c84690c72 0x164c070836b00ba 0x1b4c72c864d05f6))) (q (q (w 0x18c29585f5014e 0x1ebc1cd867c8087 0x29c72c864d0086 0x17d4290852b0da6) (w 0x14ac1cd404380c6 0x1dc2070c063016f 0x16c402180630a42 0x134c83282fa88d3)) (q (w 0x39bc5eb808108fa 0x384234854108a2 0x17d4295854b014e 0x10e021806300ba) (w 0x1242070ce5905f5 0x29c29584690da6 0x371a234c0630bea 0x150475a858f09a6)))) (q (q (q (w 0x1194737845108b6 0x14ac05384690a9e 0x241c03180ff0bea 0x3b02021c05d0086) (w 0x25a41fa82cd15b6 0x37dc2e9849d0cd2 0x1a5453382bf00be 0xcac598866b0a42)) (q (w 0x17638c8043202a 0x6cc2d88f891be5 0x148456d883f1a86 0x1c6402f8df709aa) (w 0x10c80a8a67057e 0x405419586950996 0x18e29087190086 0x18c33482a30cf5))) (q (q (w 0x148434a805f00ba 0x10c80a832b1662 0x3afc50c405d8e32 0x17c6fb84d515a6) (w 0xdc2031c043202a 0x4cc19a8925146a 0x6cc75d8df3113a 0x18dc031883d040a)) (q (w 0x299c19582bf00ba 0x10c80a84d50e32 0x59c2288fba80bb 0x18e6c28465137a) (w 0x12240ec80931881 0x3fe23290150a9a 0x11a60348e5302d1 0x213c06a84bf0075))))) (q (q (q (q (w 0x72c0ec8c41065a 0x126a01dd0150a42 0x12c7968c5f11c2 0x163c234803b02d2) (w 0x11442a085790b02 0x18c08380f901fe 0x246422184db0b62 0x380c290852b1b0a)) (q (w 0x17c0218df700ba 0x39a473d849a8077 0x4c4096813311be 0x1904323829f192a) (w 0x3f4a07fc8df0936 0x7b40ec8c41065a 0x115c012883d02d6 0x152c08389bd08a2))) (q (q (w 0x17470190150a42 0x17fc619429f8086 0x29e2c08c99014e 0xa7c832864d01fd) (w 0x29c68a852b0076 0x10c6fb805d1c06 0x3b5c15f403b80be 0xee02190150076)) (q (w 0x2b6c2a08f09057d 0x40546fb803b0b26 0xee021852b00be 0x3c9c64a86551c59) (w 0x4369811300bb 0x285440a8741000a 0x136c6a18e8b0f4a 0x14846c289190b62)))) (q (q (q (w 0x208c004803b0c2a 0x10c40f891d014e 0x3b5c404805f104e 0x1b4c02e40058af2) (w 0x10841758f1280bb 0xff44cf8e290ce2 0x3c6401080271026 0x205402e88110226)) (q (w 0x1ecc3eb8d430a0a 0x1e943a0875f0b62 0x3a2c24d8dc70f06 0x14ac2e986d30c9a) (w 0x2401d86150a42 0x207c48e80a71046 0x202402f88270086 0x35c09485791dae))) (q (q (w 0x12c1f74005800a 0xbac0f180c100ee 0x38b45ea89690842 0x20541dd8fb90132) (w 0x115c2ff8d4313f2 0x1474589bd0e6a 0x1b4c13a85210af2 0x126c3af873b0f4a)) (q (w 0x141430a8dc70b62 0x2441187830f66 0x10c40f891d014e 0x17c413803b0c9a) (w 0x3b5c40485d30a56 0x209c40f85710b26 0x10c295805f1dae 0x862b882fa800b)))))) (q (q (q (q (q (w 0x16c40f985e30af2 0x1b4c3268e590cfa 0x1854290852b014e 0x18ec44740278076) (w 0x40a40138077920a 0x16021805f000a 0x198c10283df1fb9 0x159c3ca40278d2a)) (q (w 0x9d4002816115b6 0x24cc4b488b88133 0xb5c76982cd07ea 0x1eb4808884481af) (w 0x35c33484cb004e 0x148434a804300be 0x105c04c8ec10076 0x1c641958b310cd6))) (q (q (w 0xe42013c5d3000a 0x21dc4158f8f2062 0x1fb404c8027042e 0x1484295805f0656) (w 0x9e38c84170076 0x1ebc3d685790ae1 0x193472c867d0b62 0x1dc0538adb0da6)) (q (w 0x1484295805f004e 0x1401d86150086 0x32541d58774804f 0x10a204cc6d313f2) (w 0x195c15d82c11ca2 0x1a8c23780990dca 0x1e043d287a70fa2 0x230c480837b1d16)))) (q (q (q (w 0x19343698e590042 0x18a04cc52b014e 0x35e21480db01ba 0x18ac04d817f0895) (w 0x332c2f681af0352 0x1fc406b817d0d46 0x38a41d2842103b2 0x38b44b48f390cd6)) (q (w 0x21ec43c86cd1146 0x7b449e87d700ba 0x20b443e87830f4a 0x26431d88491116) (w 0x16c4010857909f6 0x1b4c3268e590cfa 0x17c03b80a715b6 0x185402185210a56))) (q (q (w 0x36e01380050076 0x119446d8eed1061 0xb6c2108d850396 0x3ee471480ff008a) (w 0x3cc0838f2d074a 0x38b44de905912d2 0x17e42fd85f70fae 0x126c3c187a50bda)) (q (w 0x2b6c30a8e7b0d46 0x15c42bc891d0c9a 0x1b4c451893d0a56 0x35c714896881bb) (w 0x1e943eb805d1c5a 0x14ac32680a70f06 0x17636988a3123a 0x1f344b483f5054d))))) (q (q (q (q (w 0x37402e8643116a 0x193433e86d3127a 0x14ac053891d0c2a 0x3cb422b89bc80bb) (w 0x3a8a06bc13111be 0x1b3446d8c450d52 0x19547a889f881bb 0x37445380551b1e)) (q (w 0x13c0b4889303ca 0x285402580f30212 0x35c6c2806308ca 0x1e0c3af87b30a0a) (w 0x17446388330936 0x19f42bc85b109f6 0x2b6c3268571123a 0x148429585d3014e))) (q (q (w 0x9c002803b0c2a 0x3747df404b81b6 0x400c031404f81e6 0x63c081886f16c6) (w 0x984366816100be 0x38b42b489c880ab 0x229415a859714fa 0x3c647e287290f76)) (q (w 0x4a4096813101ae 0x150c22b860108a6 0x21dc29589bd00c6 0x15413088e5121a) (w 0x17602f893d1172 0x245478c847514fd 0x1740798fbf009e 0x24f445c8055108a)))) (q (q (q (w 0x174c02588771196 0x58401d852100be 0x12e06d8027000a 0x12c48288d50131) (w 0x1854021805f004e 0x1a8a01dc0050076 0x290a021ce7b0bde 0x1b643f0849b0b7a)) (q (w 0x3af471383528097 0x13e295864d066a 0xf044fc82c11425 0x1762c386ea80ab) (w 0x2d9c571845b1ec9 0x36fc3f14063a0be 0x1baa04cc44b089a 0x23aa06bc6d50ad2))) (q (q (w 0x4bc79640db80be 0x134207fc16b02d2 0xdfa089c0a50cc6 0xec45f412d9e2e) (w 0xb361e1893a853f 0xdc2175c45f0c1d 0xd7a17dc38d0716 0x2db4591437b823e)) (q (w 0xe3636287150cb2 0x2514574809f0355 0x11fc0c44391881e 0x17c4365862b046a) (w 0xf7e3648bdb198e 0x1c6038810702cd 0xfbe2e485e51601 0x23b2214c6cf1165))))))) (q (q (q (q (q (q (w 0x142475a444380be 0x168c0f68a170bc6 0x170c75a44698886 0x11a622184690b8e) (w 0x1842237c5c90885 0x11a6234846f03da 0x11be26c84d712bd 0x26c423ecec50565)) (q (w 0xd1c23e447f975a 0xd1c23f447d8d7e 0x79c7bc447f8702 0x12142628c728933) (w 0x12fe4ed8bd6895b 0x15da268c6111849 0xa3227dc1830b36 0x141611a860712fe))) (q (q (w 0x37da2a6c1db100d 0x2343e0454f98ba 0x15a604f8fbc8acf 0x2a4432480251b91) (w 0x59409c813102d6 0x176c2c28e07137a 0x243457c41318b72 0x4e601d88fd0b72)) (q (w 0xec47e890d0262 0x11fe356847e8263 0x2a4423285250909 0x76c40389bd08a2) (w 0x4e401d88fd0262 0xec1b488fc8263 0x192420d88bc8273 0x1614704867d07fe)))) (q (q (q (w 0x150c73f866b0af6 0x11940298e1b0c56 0x39c4528a911232 0x4e444780770be2) (w 0x239448686150d9a 0xec47e85b90a56 0x3d34473413986d6 0xfd40f38fa11332)) (q (w 0x186c09488451c12 0x16e4548891919e2 0x18e4447803b11fa 0x4e44858131104e) (w 0x242c30f894c8273 0x22e41fe89d31ab2 0xec47e85b90272 0x43c51b88448273))) (q (q (w 0x3cac10e88a51302 0x223c1958095052a 0x21dc4858df70c72 0x10ea2bbc131104e) (w 0xf3445245e58656 0x10ec1d28c591802 0x223c43b88e5086e 0x28841fa81f10bca)) (q (w 0x23f42dc8131104e 0x15de45c85770076 0x28ca2f2c32b1f59 0x2294518884503fa) (w 0x1dc31c890b1696 0x232c2bb85e5111e 0x209c29588770272 0x4e601d88fd0262))))) (q (q (q (q (w 0x19ac3408b8f1c11 0x11940fe8ae90c56 0x22945188a91108a 0x21dc3668b4b1742) (w 0x23f409888270a56 0x17c401d81390e36 0x1dc44786391216 0x60c7c88eb28aef)) (q (w 0x15e40d781a901da 0x317c3d184d31086 0x3cc0888d99074a 0x24344528c911802) (w 0x100403b852b11ca 0x7c431c890b1442 0x4c441381390e36 0x2464548805316ee))) (q (q (w 0x16e444785771172 0x261a076c03b11fa 0x1dc43b80ed0d92 0x18e44858a2107ea) (w 0x15dc45c888f03e2 0xec09c871b11fa 0x344a076c131104e 0x2a3c2a08847021a)) (q (w 0x14c07688450b12 0x22e4548891916ee 0x14ac447863b0aee 0x3b601d88fd0b72) (w 0x4a469880f3151d 0x1c6c2dc852b1232 0x211409888270272 0x37da086c03b11fa)))) (q (q (q (w 0xa4c1318aad1da2 0x239c08a8f6b0fb6 0x7f448c812911f6 0x1c6c076832b021a) (w 0x23f443b85b90272 0x3b609888270076 0x1c92086c2370529 0x116c5bf413196ca)) (q (w 0x15948428ff48273 0x15de29a86cb0b9a 0x2d9c23881391d66 0x2b943ed41398be2) (w 0x4e403e808718de 0x3b447984710d96 0x223c31c890b0be2 0x145c244413980ee))) (q (q (w 0x1642bb8eb308b6 0x2d9c59a847118de 0x3b447985f10d96 0x223c31c890b00ee) (w 0x116c28b84848bcb 0x209c7df8fda8bdb 0x17b475985351aba 0x18c47e85e501ce)) (q (w 0x3b4479847116ce 0x18e44858139100e 0x1f6a03bc88f00ee 0x269209cc14d0286) (w 0x25d447e848d0b12 0x16c408e8845012a 0x45c3ed84730aba 0x3b4479811f0272)))))) (q (q (q (q (q (w 0x4e40a48d388273 0x2fda09cc0ed11e6 0xd044f245e5829a 0x4e609c80768bdf) (w 0x126c6c7874d1b41 0x17de350852d0a5e 0x19a22fcc2611c49 0x3e5216cc2d9099e)) (q (w 0x17947c244cf8b72 0x2a9c1b845fb9f86 0x181e5a18e488bff 0x1b9a30cc3271aa5) (w 0x234247461f9f4a 0x234632462788be 0x19260ee8b0a8c7b 0x157423980910661))) (q (q (w 0x20dc28b8c648663 0x14dc27b8473184a 0x21342af855d1152 0x19c670c88368cbb) (w 0x30a2341c5870d05 0x195c64c46d99bc2 0x2c2a372c7d50936 0x415c4fc47258b72)) (q (w 0x3f242be829d0e77 0x133c60485db096a 0x16e436981dd1706 0x16e43698a428e83) (w 0x228460487a50fbe 0x15f43698615112a 0x176c02f88a50b16 0x34dc375474d8b72)))) (q (q (q (w 0x161c3aac6d31452 0x16e40e884cf122e 0x22541b587410e9a 0x1d3602f88a51142) (w 0x2aca274c71909d1 0xec44d4771813e 0x11c44d6474d8e9a 0x1e060cc88a48eeb)) (q (w 0x4044506479592d2 0x56c0cc8471114a 0x1dd613087750cd6 0x226223ec6ad08f9) (w 0x22723bac74d0eea 0x8f46634797966a 0x14dc32d8837085e 0x15dc8428eab0d56))) (q (q (w 0x16c42f8839716ce 0x18a40cc88a512be 0x2264335889d0f2e 0x227468f87750e9a) (w 0x21e431d874d1132 0x18c44d46298eea 0x1dd601d88988e9b 0x9d4807889b0e9a)) (q (w 0x16e42958b1e8e9b 0x376c41b8a971132 0x79c80785f11622 0x1b4c02e8b69028e) (w 0x9d431488110d9a 0x20da3cbc7810e9a 0x17b417e47a3822a 0x20440a784710cba))))) (q (q (q (q (w 0xbf6366900d0c52 0x51c0f8840d1405 0x2e644985d30172 0x51c40282d51b21) (w 0x2e42928091040e 0x21342648ba105fa 0x1e5c449874d0d9a 0x17c46ed86291022)) (q (w 0x51c40840b9a01a 0x2e443c8bf10c52 0x2e642686291022 0x351c77d8d110481) (w 0x1f0a103cf9108b6 0x6dc32e42fd83de 0x226436787c30702 0x1fcc0ef847d0e4a))) (q (q (w 0x33d4799889b05fa 0x28640cc8879114a 0x227c42681470c72 0x1d0444d41b78172) (w 0xbf644a88a10076 0x419c5f38c291451 0x7742c38bb11c9a 0x189c338447d8da6)) (q (w 0x226c2e4852119fe 0x228417e889908fa 0x6dc408836b112a 0x18e443c86371432) (w 0x2e40cc88a5113e 0xbf635686fe836f 0xef423ec6ef0bbd 0x12dc37345ed8b1a)))) (q (q (q (w 0x3f2a313c58b0bb2 0x135c62988a11472 0x16340e585db0bbe 0x7ac4178199114a) (w 0x7d43f981f11022 0x2cfa314c1b71126 0x229232ec32f0a4a 0xa72338c1990b0e)) (q (w 0x1b4c31386eb05f2 0x227c1b5889508de 0x17640cc88a50172 0x15b217cc6710b72) (w 0xa7469b81910a5a 0x245c51486eb0cde 0x1fe423786d312be 0xdac44a85db0bb2))) (q (q (w 0x6dc2c380b9113e 0x32d214ec199114a 0x2f0441b456d9c46 0x5fc1978525015a) (w 0x7440ed882f0fe6 0x1ec431b907e8ce3 0x1b4c51486eb058a 0x1fe42c385b50b76)) (q (w 0x15b44088671178e 0xa742d881c3038e 0x228417c889902b6 0x103405c889f112a) (w 0x229431481b71126 0x11fc4ad429d8332 0xbe620686cf02b6 0x224a086c08d0219))))))))) (q (q (q (q (q (q (q (q (w 0x18e443c81b71d6e 0xa7444d80b9113e 0x10ac5228c588173 0x19ac2d88aff0d1e) (w 0x63c27589690e1e 0x228442684c10b56 0xe9437382c50ca2 0x5242c386d30dd6)) (q (w 0x2e444888a51022 0xe8c41b41b79136 0x13ac38785b1178a 0x2244450818f1622) (w 0x352214ec1490172 0x1c3c23fc5a708e2 0x11bc283456d8da6 0x189c54985d903aa))) (q (q (w 0x100c3b787b308fe 0xa7441783b10ada 0x1bac37382c51142 0x2e444885870da6) (w 0x64e0c98548853b 0x226c40881b70539 0x13ac5ce41b7914a 0x12ec0e886a10a92)) (q (w 0x224445090671baa 0xb1436985870172 0x19ac624895e853b 0x227c32b8d1f0fa6) (w 0xa7431c863b201e 0x1b9c16288951142 0x161c43c86d30dd6 0x20440f881b6853b)))) (q (q (q (w 0x21e40cc88a5053a 0x29c6e341b79136 0x18e4369864d1baa 0x3c6c076852b0b72) (w 0x226c45081b71132 0x354407641b790f2 0x2e444888991e36 0x204465c85fa88ff)) (q (w 0x297c14e8b690fe6 0x21e4448858713ee 0x1e04449847f0172 0x36820dbc89b036e) (w 0x1e8214ec6a10a5e 0xdb423586a30ae2 0x15443268917026e 0x14ac2dc8a910736))) (q (q (w 0x161c36980b91122 0xdb60cc88a51136 0x1d544c681911985 0x245c2ec84d90806) (w 0x189c4b88e8312be 0xb1444a88a10bb6 0x1b4c02e85871452 0x64a235c0b91122)) (q (w 0x1d546c790670976 0x225445083fd0806 0x1742c38a29058a 0x16d405c88910da6) (w 0x1f0a0c9c46b0b76 0x72c0ed88110292 0x13fc29285df0fe6 0x226c449832b0d1e))))) (q (q (q (q (w 0x219c3f9446b836e 0x1c6c34688bb0602 0x28a4328846b082e 0x22640c989690cd6) (w 0x664452858706da 0x147a0c9c89b036e 0x2843ec41b78a26 0xcb404780d501a6)) (q (w 0x17b2050c1b703ce 0x92459a41b783ae 0x11ae0f9819286db 0x20bc3698b6915a1) (w 0x3c6c3898afa88ff 0x2240b7451f8326 0x13d40bf819f106e 0x3aac69181490142))) (q (q (w 0x64c2d08d2f0b36 0x28628f88a508fe 0x11cc0b78b110f45 0x3b8c04a85e30ab2) (w 0x11fc0c980a10a42 0x64c3ba851f114a 0x227a050c89308d6 0x226431c900f00c6)) (q (w 0x28443c81930076 0x67e48d870c8143 0x1b2c2388f3d1809 0x19ac31c889f08d7) (w 0x66445289690b92 0x22441fe803b1132 0x21e405c88930326 0x13d602c827288ff)))) (q (q (q (w 0x19b4514890f1f49 0x25a43288f8b0cde 0x7643f9451f8da6 0x2244180832d1306) (w 0x11fc05088110172 0x147c347447f9126 0x11fc0cc8521114a 0x227c0c988951142)) (q (w 0x224c05c889107fa 0x11fc335879488ff 0x2e4449889107fa 0x163c2c08a0a88ff) (w 0xdd228fc29b17d2 0x147c61682e518d2 0x3e2c2e4891709c2 0x1b4c499889912d2))) (q (q (w 0x22841fe8199114a 0x224c0c98891112a 0x185405088110172 0x13a40c940a188fe) (w 0xec0c940b98142 0x19ac6bd8a288333 0x66481f889888ff 0x13040c980a10e32)) (q (w 0x45c3ee40a18172 0x2b404e80b993ea 0x251406980d5037a 0x2764308ad50856) (w 0x10ca0c9cb2914d9 0x13fc0488193065e 0x2e20ccc86115aa 0x2e665b80791272)))))) (q (q (q (q (q (w 0x1ff4048809d0331 0x7440ea84ff1036 0x176c2ec88bf0396 0x23a441c85890b5e) (w 0x2e60f880b8813b 0x1b1c1098aeb18b1 0x10f20ccc32b07ba 0xf7438a819903e2)) (q (w 0x401478e41bd90c2 0x2544d9835d079a 0xa521e6c32b10c2 0x23ac319823520a6) (w 0x2f0a1e6c32b079a 0x1252215cafd2076 0x29b4050443d821e 0x16642cf8bc28983))) (q (q (w 0x15b61ee80a08a3f 0xd7a2b8c4b914a5 0x103c4a28a6d0476 0x17ee0958c868b4f) (w 0x3c0a314c7131395 0x108a338c6ab0d66 0x19346e346ef83ba 0x3b447947418b72)) (q (w 0x1dd63118e328e9b 0x3fb23c0ca470a91 0x30b2353c6ad0d4e 0x171427d479595e2) (w 0x1e5e2018c8289f7 0x3f323d0c3af17a5 0xdcc1b882fb05c6 0x1e9e25d8c7e8f47)))) (q (q (q (w 0x36b476c86ed0c06 0x2ac434c81110a82 0x1bb619a858700ba 0x1524017860318fd) (w 0x25723d6c98114d6 0xb8c7db47af8292 0xb8e19a893506e6 0x17423d9cc0d2099)) (q (w 0x14b401284b3025e 0x5942ef816b0a5e 0x40c5478ced1526 0x2fb22e8c1d10b12) (w 0x50c69c47b99886 0x25479547bb822e 0x3bfc76185048f83 0x1f0e2e790848a0b))) (q (q (w 0x13e60e184f9037d 0x31c2251c3390945 0x56c2b147cb88e2 0x18f42b386688f9b) (w 0x305c1958cd1021a 0x39e2086c5210e32 0x1b3c60a837d0262 0xe6472441319e2e)) (q (w 0x3f7a1cccb6507e6 0x156463843f39ffa 0x3c6f381310a42 0x19a22accc170e32) (w 0x10b4668463d8996 0x19ec34947d38e32 0x2dd23ebc5211e8e 0x19ec24e84a70b5a))))) (q (q (q (q (w 0x102c21282d70d22 0x148438c8c171e2e 0xc642168ffe884b 0x1c643e9843a8fb3) (w 0x18f42ac894a8fa7 0x156660b871905ae 0x1c6421287d90fa5 0x66a212cde70d9e)) (q (w 0xe6411f88cf0066 0xfcc21282d70ab2 0x3c6f386cf182e 0x1c6408685210f96) (w 0x102c62c87d6821b 0x3c38c810d080e 0x2902086c5210f96 0x41a216bc34d1472))) (q (q (w 0x15e416b4399864a 0x1c641cc82430f32 0x117410e834d0a42 0x3e4401d8f488487) (w 0x2b4c41c42438486 0x2342fc8e8085af 0xfce22e849d001a 0xfcc0078de70485)) (q (w 0x206a121c10d0a42 0x22c5eb4005800a 0x355c3fe43f388ba 0x3aa2203c8831072) (w 0x1412180a103f2 0x43608683f3001e 0x7e42f48c9d08a9 0x17a42b785ea8487)))) (q (q (q (w 0x10960848a4087e7 0x1c6412144559bf6 0x35fa086c10d0a42 0x2904328824388a2) (w 0x15e422a8a290a92 0x4245e185cb1a86 0x3adc59b80a10076 0x111c60b874d03f2)) (q (w 0x218222ac5210e32 0xec16b445d8076 0x305c3a6845505af 0x1c640fc8b370142) (w 0x16b44c4445588ba 0x11540028de70432 0x117438c8c1703f2 0x115601d88388433))) (q (q (w 0x12122acc03b1785 0x15c1be456f8896 0x98477a405780b2 0x19a415182d30cf6) (w 0x305c1958b3119a2 0x2d9433d42a38e32 0x255419f8f17086a 0x3d1c151433fa096)) (q (w 0x2cc47a3833f15ea 0x305c1958af50366 0x15ba0d9c6cf0e32 0xa8e0ae81551f06) (w 0x5c00d84490909 0x3d1c151905d184a 0x18e4819433f8d9e 0x14840d9833f1092))))))) (q (q (q (q (q (q (w 0x6ce08682190a96 0x3e44434863b1091 0x4c210ccaf5042a 0x1c6460b8de70732) (w 0x9047c890148263 0x4c22b7c7190732 0x55424f41318432 0x4c610c813102ba)) (q (w 0x127a10cc03b11d9 0x16b622e815702a2 0x3d2c52c867b1661 0x172e24e87190656) (w 0x2b144af832f1d71 0x61c0e181bf0b62 0x99c13582b3093e 0x148438c83991f8a))) (q (q (w 0x103460b874d093a 0x15bc2d6845d03f2 0x11742e581f9166e 0x6cc09885ad0e32) (w 0x192c616410d821a 0x201419284328263 0xd620c3c40d028e 0x6ce1e089f90582)) (q (w 0x3c82160d02d126d 0x31742828ba70b72 0x1ed432b456f95ea 0x177c7ed84b70a0e) (w 0xf145ef80f31452 0x1bac2fa86c9074a 0x16ec2b78ccf04d2 0x2840e88a950b72)))) (q (q (q (w 0x7ac54545078da6 0x124c41f456f87b6 0x2bd462e85050ade 0x3332249c0a10656) (w 0x15bc18c8c591e22 0x318c813840d07b6 0x16b605080e70d92 0x30fc58d45cba02a)) (q (w 0x10341a0856f18b2 0x205c7498a6d2042 0x10342d685cb0d9a 0x2841a085070926) (w 0x14142a744938b0e 0x284249887700ee 0x124e09c882680ef 0x141e8148c5d057d))) (q (q (w 0x203407385052035 0x141e05085070142 0xdea2a7ca9704dd 0x64c7ba456f8472) (w 0x7c419785250122 0x1fc431c88028327 0xcac12285ad03aa 0x10cc6ef86f9064a)) (q (w 0x2842068913185e 0x2cdc0c98e370bb6 0xdf410b858703e2 0x64e0508507081a) (w 0x16c42dc83cd197d 0x2842838ba70326 0x1dc2498507028e 0x39c80b40778142))))) (q (q (q (q (w 0x1f0418941939ff6 0x64e432819318ba 0x20ea122c54f0131 0xc4a283c3db15b6) (w 0x1b247fd854f98ba 0xd042838af68b5b 0x2b6c75345078b5a 0xdac283881901c6)) (q (w 0x4b4030881d0b5a 0x405a283c34110ca 0xd046da8a6d1692 0xcac64745cb90ca) (w 0x2bdc58e86c91ff6 0x23a40aa88190b96 0x3c5c09680610a0e 0x2062283c8650682))) (q (q (w 0x159c041835f01c6 0xf6419289b3045a 0x38c2d683628acf 0xe847fd45ad8682) (w 0xd0440c806106fe 0x1b247fd406190ca 0x159c2d6806115ee 0x1861a0850707b2)) (q (w 0x141680b85050625 0x18436680a110ca 0x1b3428240618142 0xe842a7450590ca) (w 0xe847fd88651226 0x18443285051226 0x43403b88fd0326 0x66460540618142)))) (q (q (q (w 0x18466f871507ba 0x30942b240618142 0x64e57a8fee80ef 0x40520ccc05f11d1) (w 0x35dc38a840d09ca 0x21640d88aa08743 0x2c5c21a832518b2 0x25942a143258e2a)) (q (w 0x3b3431d8c1087bb 0x1b7472e84c90732 0xe8436683250d6e 0x35dc38a840d09ca) (w 0xbfc0da8386864b 0x2e8433a82670d7e 0x405418c8b170d9a 0x6d61928b61081a))) (q (q (w 0x1a3435886bf0c0d 0x1b1432c8195085e 0x1c54030834d036a 0x2d8418c83e1081a) (w 0x12ac7944195864a 0x20c65782f902a2 0x40046ba82471c3e 0x6545bc842704b2)) (q (w 0xc945b083d10632 0x64c38a8061069a 0x1dbc3c784048327 0x6d61d38dee832b) (w 0x91e1818edd15b9 0x3252133c109126d 0xb3c14642f98d36 0xeec3bc42cf8592)))))) (q (q (q (q (q (w 0xbe617c83528633 0x20e2192c5c913f9 0x9a4050438780be 0x16842cd801084d3) (w 0xe8629084be8733 0xf461f98fb10bd5 0x18ba1f0cc571061 0x386a213c67308ee)) (q (w 0xa8c4ae447780a6 0x17c49b80ec8547 0x13962d19074897f 0x2c4a282c0d70bd9) (w 0x14400545078b66 0x35a451583550017 0xdba2a7c33507fa 0x2e19a83710016))) (q (q (w 0x28320e4c5b10391 0x35a451581290492 0x16b623889c08acf 0xedc13bc33504ed) (w 0x1c1e0824a8b67 0x172e1a8824b86d6 0x92a2f4c14917a1 0x16ca125c0fd0222)) (q (w 0x2c945a645b387fa 0x17e62f881fa8bdb 0x181e1cc8f810895 0x384a31ecf7718e1) (w 0x145628a85091b3e 0x19a623a8b250915 0x31ba37ccedf111d 0x1be443e478f889e)))) (q (q (q (w 0x22fc1de88388f33 0x33c16580a88f6b 0x17c45f40a981a6 0x2a745f58df4819f) (w 0x1c5c18303174a 0x4222165c3fd06d6 0x7e41f747c183a2 0xcd42e5837287df)) (q (w 0x1f4e2e488ea8b97 0x1f5e29b81530abd 0x1f3a3ecc1cf1dc9 0x2bc23f9c15302b2) (w 0x17340c54811896a 0xf6c050418b8a6a 0x162466086fc87b7 0x2bdc05046fd8af2))) (q (q (w 0x9e0138882902f 0x20be38c8521207d 0x7d404b4027804e 0x16e638848d00b6) (w 0x33b42c48dff1f95 0x16a04bc82d1fa2 0x25a02dc46d0a16 0x1fc204bc80f1116)) (q (w 0x419c281888f079e 0xf3e01388851092 0x18403580ff10f5 0x126c3d881091e5a) (w 0x21fc2ef83cf1f96 0x9c4428bb11116 0x35dc7b79014879f 0x161c447819307c6))))) (q (q (q (q (w 0x12744248097079e 0x203c28584d3094e 0xaca24ec027110a 0x2abc253cac31722) (w 0xcbc0588d8d1aea 0x7440ed882d0fe2 0x142c01388851092 0x127602d880f093a)) (q (w 0x36345578677094d 0x1fc419780b116ae 0x21240e881db105a 0x11b42858027110a) (w 0x129c1e78096894f 0x127438a888f0b0e 0x221440784d300b6 0x2be425f405b804e))) (q (q (w 0x203c02d8883156a 0x16e01388851116 0x1b4c72c80a70041 0x14ac44780218b0e) (w 0x22141e7c88300be 0x32ca24ec4d3004e 0x11b4691855d18e2 0x173c285805b093a)) (q (w 0x134c0138885079e 0xf3e23685e880b7 0xa8a24ecbc50f8d 0x285c76642a38f96) (w 0x1bf4416865f094f 0x17a620b872f0b12 0x3cc0b18171101d 0x17a42ed85430396)))) (q (q (q (w 0x64c43d892f0252 0x245c387891f111e 0x1bf6013888500b6 0x10ee21d89d1086d) (w 0x10ea253c20f094d 0x1cbc2f485db0396 0x3622f4c4171092 0x14b46618e3d0322)) (q (w 0xb143bb898d0ea6 0x17431385db1d0a 0x17a444785871452 0x21fc37e83f50e0a) (w 0x9c442805b1116 0x1f1a06cc66f0cda 0x7c4651896d1bae 0x286c40781918142))) (q (q (w 0x2214445887f0ba2 0x27cc44745e9804e 0x17a443d80610326 0x3b322f4c027110a) (w 0xebc0c1898d0962 0x222c43f80611f56 0x286c6b78bca8dfb 0x17416286fd10f6)) (q (w 0x129c44785871452 0x1c0c30e85e9105a 0x3642d885b50e12 0x105c445866d0cde) (w 0x366013888500b6 0xf1c48b8c490f15 0x4a44ae46fd89d6 0x1bf419a8abe8e07)))))))) (q (q (q (q (q (q (w 0x105c445887f1ade 0x1b2c238862b0d7a 0x1740c78d630492 0x28a432a891d0da6) (w 0x223c01388850b0e 0x347c443805b094e 0x195633580d91112 0x109437ec6030a91)) (q (w 0x1846ae880f0212 0x161c514865510f6 0x221402d84a7111e 0x1af468f8887004e) (w 0x1b2c238866b0c56 0x203a32ac0d91112 0x17640e884ff098e 0x16242f487090bb6))) (q (q (w 0x1af41248655105a 0x11c4365862b1ac6 0x221433580d91112 0x13dc4a340d9804e) (w 0x131e0a48a9712ba 0xe346c78453110d 0x87415e83a510f6 0x64c726870d08a2)) (q (w 0x14b42a48a4106a6 0x43c44786a10d32 0x22240c889f31462 0x2124445887f098e) (w 0x9c442858901b2 0xe362dd80968323 0x203c7e881d107ba 0x221441685890322)))) (q (q (q (w 0xf1a0c8c0d9004e 0x1e143018789084a 0xf1e16285711852 0x222c03084eb10f5) (w 0xf1c084854887bb 0x2f1465481c2878f 0xf1c40781491622 0xb141c583f507ba)) (q (w 0x25a42d885bb0b6a 0x1b4c514895f00ba 0x7ac253888f0b0e 0x21fc06c8191031e) (w 0x221402d84171116 0x192c010405b804e 0x298c548852b111e 0x9c442805b1106))) (q (q (w 0x1a742fe8a7c8043 0x38b2013c1090d3e 0x146c314405b8e76 0x6465398c7a81b3) (w 0x6342ae80650aad 0x366a0c6c14f196a 0x47405043c78a7e 0xf761db8ab0823b)) (q (w 0x1a1c7668c2517a1 0x173c76644a79092 0xd161a280a0898f 0xb7c4d58e5706a5) (w 0x176a29fc41f0846 0x1c5478a45578afa 0x247c3118a068bd3 0x4044d545fd9c12))))) (q (q (q (q (w 0x6ec1c84623839e 0xc8e4a28323155e 0x28211cc2390141 0x249c050422d845a) (w 0xd861b080a08723 0x2821b2c3650141 0x244c0504385870a 0xd8e1b180a08c53)) (q (w 0x2821ecc3d90141 0xd7c050436786ce 0x4961a6812486bf 0x28232ac9230141) (w 0x46405041218242 0x45e08b80a08233 0x28208fc11f0141 0x1b24050469f8d8e))) (q (q (w 0x8ce11980a08d8f 0x2821a0c3410141 0xf4c05043438686 0xf561ea80a087a7) (w 0x28211ac2350141 0x8fc050423b8476 0x9061a68240847f 0x2821f4c3e90141)) (q (w 0x27a405043e787ce 0x1c1652b80a08d93 0x282397c34d14d1 0x289c050473b9e06) (w 0x1e1653780a08ea7 0x2823c4cb1d0141 0x29ec05047fb8ff6 0x210e50880a0906f)))) (q (q (q (w 0x282426cb450141 0x2cac050484f9682 0x216e59680a090b3 0x282433cb930141) (w 0x2fcc0504869982a 0x22465d380a090f3 0x282449cbef0141 0xf9405048959996)) (q (w 0x226668680a087cb 0x28244dccd30141 0x18cc050419b8336 0x22764cd80a08c67) (w 0x49a44fcdd70141 0x38540504127869a 0x22966ef80a09143 0x28229dc53b0141))) (q (q (w 0x39c405048a9968e 0x234e79580a09177 0x28246dc34d1dd1 0x3c6405048df9e0e) (w 0x3c607880a091cf 0x28247dceff0141 0x25ec05049139b7a 0x247e77380a0922b)) (q (w 0x282490cf6d0141 0x3dfc05049239612 0x24be4c880a0924f 0x28249bc98f0141) (w 0xd34217493b9e1a 0x120e24180a0885f 0x2824a0cf310141 0xb74050494f975e)))))) (q (q (q (w 0xa9e15380a085bb 0x282157c2af0141 0x408c050425384a6 0x259659d80a092ab) (w 0x2824bdce370141 0x37405046f18de2 0xe761ce80a081bb 0x282077c0ef0141)) (q (w 0x39c05040eb81d6 0x81e1a6820681cf 0x2821a6c3df0141 0x4e405043df8bde) (w 0xdee1bd80a08273 0x2822f7ca250141 0x124c050409d813a 0x6f60de80a08927))) (q (q (w 0x2824bfd04f0141 0x2e405043cd879a 0x19c633880a08173 0x2822d3c5a70141) (w 0x1eec050456f8ade 0x28671880a08f77 0x8a622b89cf0451 0x115e2a286a114f9)) (q (w 0x34aa012c0250046 0x1c5c64e4985866a 0x4bc48449878a3e 0x1ff40e684069213) (w 0xbae2f882ea839b 0x1c5c4c388530855 0x42b83f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123709420666904),(3,1491011),(4,548888),(5,3173119234095066578965),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,12953387048),(18,238704525488234501),(19,55531981414425),(24,7674764365205163180177),(27,108312164221061),(29,1843287),(30,73752924623179625616556165),(33,2474706541639984282934696663859250),(37,123314344769850798227685442),(38,14508290530588405591506951),(39,1012672734978432648254149025845),(42,68723168157741),(43,104465886683271),(45,122106119944513272890753056),(46,68727664812092),(47,2072663),(48,12953509940),(49,127008962781399),(51,7305658333200229924999),(56,22541666271237),(59,609133602755144512689226924182),(60,10268844167),(75,50780640492565897626845216),(76,64985740238497216365363254),(78,8265105201110352314420),(80,127008962355252),(83,8389353559),(84,515044717463179285298995593348),(91,68726389719127),(92,7896075742398141612084),(95,151043193563002863555249766407),(100,1153060608063275196),(102,779215654804922503),(103,139102583783488),(107,68725852823612),(108,139103322226893),(109,139103523487844),(110,69822771817649674900373556),(112,309521885748606510306100396110),(115,127008962437172),(116,9445872502344599904276),(117,9335083923479846879284),(118,16912449623),(119,125909249400884),(120,846763051675967540),(122,2150098845719558013830939430526982),(125,262463237855265752723526688774),(127,15089733920108537126920),(133,139103724937380),(134,15101075639),(137,8117504253867792375965),(139,84122639949876),(140,86321663205428),(141,8117414155484079988869),(142,86321931657268),(143,84122639835188),(144,86321663090740),(145,36876001070938071840948256),(146,684629066775560245),(147,85771907293237),(150,74356059173768746019111074),(152,37783027499547723777294380),(156,138548733771828),(175,123707340300424),(190,127005875118215),(194,8080498149338322731155),(195,8523265060148270596249),(196,609138439122577824249869156520),(197,1126020867820282043),(198,8486502191233452277913),(200,563000534982959129),(201,16980123831),(202,32038895686787773938122796),(204,139103255052384),(205,1031424930988851252),(207,60479314100286),(211,37388999907751830774237726857619374213),(217,68723033874452),(218,35738087759897),(219,37782510936674313209126941),(220,68007870329103000978653317),(222,9335016377730430844980),(226,8191340761509778399374),(228,855768601663225951),(230,64683730158032139734720537),(253,139103590695117),(259,8486533721929878282293),(261,17614035657403322253988199937570127876),(262,139103322087600),(263,139101979811997),(264,1153051262415405230),(265,1139536612759576738),(268,126458938441830),(269,139103590449315),(276,55528894136325),(277,10773348923201055662084),(278,95119098552372),(279,69822513563232643302219912),(281,92919806599220),(282,125905424130100),(284,95118829854772),(285,125905692565556),(287,125905155432500),(288,774711505958502453),(289,129757740572709),(290,4361148918699826819486629516836918),(291,14905446628855503986720),(293,309517048606315360509791363093),(294,8449491560009778503700),(297,9445872497402972487732),(299,10847144907794660253702),(307,563003285574164505),(308,8412152194057900466201),(310,819750800968704134),(311,1035923583082487942),(312,1035927981128999046),(313,1035927981531652230),(315,2398355985748178935849),(322,9335151500565344010402),(323,100616455266367),(327,2150158271677774314969489882955825),(334,10256777060184358314008),(335,123709420994624),(336,1806001728584532012),(337,8523364151436378562722),(339,1040435979809529908),(342,391835709247488007),(343,1153060607593242676),(344,8523265057398753345686),(345,102266259734690),(351,126459139260440),(352,68725987008537),(357,309517048753889308151665393689),(358,562979093835128857),(359,103915460042918),(360,108312969576589),(363,1013427574372540469),(364,138554371768461),(366,76471310283577087125323800),(369,17614360195764928077464281604348329988),(371,1216014784571498502),(373,1099005318040682629),(374,123709756547225),(375,105016045478050),(380,4612172442925298786324),(381,33539064520726),(382,9335178530961013309619),(385,35737282355232),(393,126459139850336),(395,66498041319243261519470732),(396,123617277219031559224901678),(397,554661822141750711731071623304),(401,544756488549490770724594622609),(402,1153060607929016477),(408,67103315818233075869073553),(415,68010010390135471145762948),(416,12282388532),(417,12550823988),(418,12013690932),(422,71939794170730649237241908),(427,414364154623983636),(429,1040432130377392215),(430,7121289985950399873177),(431,103365100077108),(432,1098981675118133300),(433,1098981675118002228),(434,1098976176620339252),(435,9002857882567748780084),(436,1040432130578718807),(438,127008962699303),(443,87971199107093),(445,846766900167876660),(446,104465886920854),(450,95118292983860),(451,139102583488540),(454,50780640492565898767695904),(456,9002880400565415911476),(457,262474118076930293647676858374),(459,1040455773166428295),(460,1013431426018943109),(461,563006584579088466),(462,8449626697142906290228),(463,981889732597473426),(464,1153045213020946568),(465,999920074092650643),(472,68725651234845),(483,69215615295840849649639445),(486,7896075751194771505204),(487,14430101657),(488,633893309866241387797308178456),(489,103916399468596),(490,139100906020916),(491,436896996973027348),(492,106115557072948),(493,106115556941876),(494,563000535318700052),(495,968374536339898420),(496,55011880739619910873260086),(498,1031424931592904756),(499,139100905906228),(500,139100905775156),(502,936844940499099784),(503,1153045214095057089),(504,60479448473622),(505,1153045214363517088),(509,122105418783585388170838045),(515,64683730158032139734745113),(516,1139516821147631763),(520,105015642824869),(530,50581091942425),(531,127008023109798),(532,1112515566226948150),(533,1139534415145738326),(535,73753182891143741591322677),(536,88515048562736),(541,9445872482560639254688),(542,68723168157725),(543,80273342496835),(544,32040223973969267557703684),(545,139103657705574),(546,3911083585281550499844),(547,1153045214363517085),(548,887298196832829572),(549,896305396087570564),(550,950348591616016516),(551,124804368744580),(554,123709420699676),(555,306273914135453716),(556,1459221259950268420),(558,15101247651),(560,1040449723704950919),(561,125358017388676),(564,1139537164662710374),(565,130857387671767),(567,8389271631),(571,319785263914213397),(572,74357129229057803783684231),(574,2535541388632694783153534759567392),(575,1153035862205653084),(577,76473007564137370592018456),(579,8228139677361946501152),(584,37783433318921693152600146),(585,138546787024920),(586,562980193548083220),(588,8191340761509577040022),(589,15053020595190753755202),(590,8191322735015701282856),(591,923326993851793540),(593,549493036447866899),(594,932334193106534532),(595,9076766470346445602856),(596,68725986828341),(597,986377388634980484),(598,125359158329542),(599,119860593524899),(602,53332622811168),(607,6510272532),(608,869298643609600052),(609,9003074083391570370711),(611,8228229759804418359336),(612,135255434215631),(615,68725987008559),(616,557140121105158535093331165341),(618,15436906659),(623,123707340300436),(626,9445872500154033217681),(627,4058707082415199346758),(628,15101296833),(629,32038858784290777862602780),(630,1076480171736342663),(632,131407076245681),(633,626471412470835603103376736413),(634,1035927981531652233),(635,950348592085876873),(636,932349587209011350),(637,1126023616599310493),(638,824242854582845526),(642,2535541389538946371962991991324701),(643,53332421566486),(646,932341890627543176),(648,1013423728363749521),(650,8302016733900568805522),(655,9335065932723589333078),(668,1108003719121936531),(669,1031424930250530868),(671,17614096554156082120668584334258864148),(678,9297807599672186118169),(679,3173132744893948788760),(683,563003286044237856),(684,1013429777288773836),(686,122060220711062),(689,123709488226454),(691,69823657405496337778532405),(692,779210707002597512),(693,6376087572),(694,139101174472756),(695,846771847970201652),(696,68727664648261),(697,1153060609606852828),(698,84122774044726),(699,8523413695980551848104),(703,53332421115933),(712,135252212474006),(723,8449478085501290446900),(724,633901773675279406684966453404),(725,138553499295900),(726,127008694263961),(727,53332622712861),(729,562985691240636457),(741,2535563660369472862852026797801476),(744,3911146629077854822425),(754,118208238657671),(756,139102986444973),(758,1108012517094457479),(759,9002835359620735737908),(761,15436906723),(763,2150148368761922941734604606111768),(764,139103724937421),(765,144296838723706290810476723457673614516228),(766,3800466180030908055591),(767,391851654649405462),(771,68010231742054406217244806),(774,129757741613220),(776,1013431975707672733),(777,2150098843603716500108249126813702),(779,562985690569318417),(780,102266460979345),(783,2535603290470952626436154650378284),(785,292763115857354777),(787,563017030140936269),(788,1107989974219931700),(791,130857387475110),(793,1031417233669251124),(794,8523220012051395698710),(798,123709689479301),(799,7382507579),(804,563003286044024857),(805,8389255239),(806,68725315878991),(807,15089914069593136472110),(810,1103494072113332276),(811,1639370194458083372),(814,106113610686599),(820,1108012517094359175),(824,950360136756658228),(828,1153051260939264175),(829,131407076245678),(830,30831076793430702073430092),(831,123709957873817),(833,68725987008580),(835,135254628819094),(843,554002134573023268),(847,16980549684),(851,633899353941865096531355631773),(867,16443547700),(868,1139511321575981108),(876,170161456398450072011649760244226828288065),(882,1010196854899893407954611224620),(886,563003283762241589),(887,436884902009765913),(888,1157564209300668468),(891,1139534415682314385),(892,9297915703653281800232),(893,9335178535360335151292),(894,490947890894905364),(896,32988906012697),(897,127008023134231),(898,1098981675453677620),(910,1751936540138848260),(911,8191210140627708854419),(912,1769950938648330244),(913,1787965337157812228),(914,68725987008544),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,58034638010511501308526617),(920,19948751938817560292696068),(921,8264843959344669401113),(922,3252489),(923,3318025),(924,76473561164703736517214302),(925,9076897063189559279668),(926,3350799),(927,232759024547804914917421809685),(928,309517050119137546082376630348),(929,3186967),(931,633901773380108966464039813282),(932,463906499438485545),(933,1153060608666992819),(934,16913186940),(937,1139511321575858228),(938,37782326352131738525089820),(941,1008892088639291413),(942,3318049),(943,3350817),(945,3252517),(947,3350821),(949,3252519),(950,30830818381368988665061396),(951,1769972931565568044),(952,7674624745370176069774),(953,1783483730447679532),(954,33551491960482140067782681),(955,1819512527466643500),(956,1842030525603495980),(958,1182071540035946371522012016151145408788529192),(960,563017030409355284),(961,14499618272979467206722),(962,851275997957562420),(964,103363288014900),(966,3350845),(967,609136322100220240775147995268),(968,7896071254737473208368),(969,3350847),(970,274849892430330135542183084076),(971,56628540227631),(972,9298023796647515365416),(973,3252549),(974,3318085),(975,3252551),(976,68725651234869),(977,2515281253486199497524266913726486),(978,14942340130748496445506),(979,490947339595644932),(980,14610298737421724516418),(981,224307217989731),(982,37782326406170536074117140),(983,127008023134361),(984,32039854998555396720312336),(985,7674737338108901113989),(986,7896071240446439505981),(988,32040260898990305996644372),(989,968366838886064180),(991,3318111),(992,3911164660517049671700),(993,968389382498730167),(994,80273342496875),(995,756685010740740136),(996,1026900988382969956),(997,127008023117957),(998,123709488226487),(999,864771401797632064),(1001,1026944425064693846),(1003,135254830145683),(1004,702640711069343769),(1005,1134987379439861884),(1006,963850593599782998),(1009,819735405523927094),(1010,1035908187637710950),(1011,684627416702812184),(1014,140752992198832),(1015,657604719426961424),(1017,968379483135443008),(1020,8389271629),(1021,1153060604707446836),(1026,127005875339414),(1029,548917),(1032,2251602510973347724295643234402336),(1035,1098981675117879348),(1036,1008886589873487968),(1042,227806961568845110963672760324),(1044,5839020087),(1047,15101255873),(1051,1098976177224319028),(1057,1139514621251829812),(1059,53332488675408),(1061,1153060608197230779),(1062,1107986125392363572),(1063,1031422181135917108),(1067,13758922888),(1068,124807187562548),(1069,124805576818740),(1070,7084373967159050666048),(1071,968374537145360519),(1073,436899747228819481),(1075,118208037281844),(1076,968378385771446324),(1077,1107986125593821337),(1079,74355690162263947768733721),(1080,69822218352273219801628804),(1081,140753462198417),(1082,9076766473646993301527),(1084,1139516820879081524),(1088,134155922612429),(1094,8389353532),(1096,118210453495860),(1097,869298640253255708),(1098,6198813155830515793960),(1099,1099005318040944749),(1100,1031427680103465012),(1101,1031422181739896884),(1102,1153060607525888052),(1103,968361891083739188),(1104,604171564736004140367616573464),(1105,563017030409134125),(1106,135802303840308),(1108,76473819180403598176731188),(1109,2150098844208105591415719610859524),(1115,1139514613868953628),(1117,1139511321576022068),(1118,2150098844208105591415721020260358),(1124,8302030241949530955840),(1127,125909181988997),(1129,8449478073406662443060),(1131,1040457421293019302),(1133,85772107948053),(1134,30226355516597670351446041),(1135,5608481308422950846488),(1136,15301697639),(1137,1153052361860325581),(1139,1040432130579152948),(1144,3578961118363446878225),(1149,1031427681043161140),(1153,32989308690452),(1156,247720521171632135),(1159,68726725025851),(1160,12886237208),(1161,1098967923571458076),(1162,135802303709236),(1163,8389378110),(1164,6308945942),(1165,8255144004),(1166,8389435469),(1167,134151358545972),(1168,6420205617060791918644),(1169,1139500876215558196),(1170,32989040255001),(1171,55011622525754514354896924),(1172,131401304367238),(1173,32038674262801896899411984),(1174,9335043399329604976797),(1175,1098981673708707892),(1176,74357461319966529617059902),(1177,1040379346839592985),(1178,34088551882774),(1179,1139536611148628020),(1180,84122774044758),(1181,626465670110148971607713136692),(1182,1040379347040919577),(1183,1153060609405583580),(1184,139098758209588),(1185,20771337597365468528672609921581719598),(1186,106115691282594),(1187,118210453250184),(1188,262472306053458114634320543810),(1189,140752589668572),(1190,6308945990),(1191,125909249073204),(1192,689133215487361088),(1193,1139544861513105604),(1194,74357940741594985764429832),(1195,68311392817365298125914152),(1196,68309917077839400690581528),(1197,118210453495986),(1198,127008023134358),(1199,8389509214),(1200,68725785616399),(1201,1108003719927685270),(1202,1013416029903388724),(1203,968383332164452484),(1204,8389509182),(1205,25994340200031293565616132),(1206,10738671751),(1207,67076518060087),(1208,68725785501751),(1209,8522819148252306530326),(1210,15101116552),(1211,1035913686403563541),(1212,7010469897823791005838),(1213,1040435979809398836),(1214,139102583455768),(1215,7895895596213285339188),(1216,30240126828564),(1217,35737819283488),(1218,32989040255005),(1221,1153060608197492924),(1222,262470492037476332793191841836),(1225,1107986125593690175),(1226,9335151509363181977757),(1227,436884902143983641),(1228,855784545856987271),(1230,1040384846075453465),(1231,67077591801911),(1232,13758939272),(1233,860288146155643045),(1235,1153060607593390268),(1236,1071986467646333095),(1237,292763115857379348),(1239,1107986124788383891),(1240,855784546259771542),(1242,1134990675491397656),(1243,106114214822024),(1244,725165861937872960),(1245,11342733465),(1246,5839028244),(1247,1031448024155627655),(1248,123709488152729),(1249,6510305342),(1250,139104194699489),(1251,116010759012502),(1252,6308741171),(1258,131407076188334),(1259,1071980420332527792),(1260,14966276206),(1261,9445746390018014355616),(1263,1040440376714575934),(1264,122060220710935),(1265,53332152950839),(1267,118208439959606),(1269,106114214838408),(1271,35738154885152),(1272,32989040254996),(1273,68725986730013),(1274,720660063086346385),(1275,8389361724),(1276,8389492796),(1279,35737819299878),(1280,87971467567237),(1282,74357940935341591244529842),(1284,50581561843732),(1285,274854729019115366590001463342),(1289,32989040255012),(1291,139102919516317),(1293,34088551882790),(1294,1139514621251829917),(1295,67102467358087024095707278),(1296,1040384846075510839),(1297,138004212793406),(1300,8389492828),(1301,35737819324454),(1302,69823804979448935307608198),(1304,53331817308189),(1307,1153027619291414685),(1309,73752924623181822760534108),(1310,8255143956),(1311,6174433300),(1313,1648384540672770126),(1316,436871705521209361),(1317,563000535318700057),(1318,4501464972829403914284),(1319,130855843790957),(1320,67103315912816914985099409),(1322,9999974468),(1325,130307430416582),(1326,9335151509363248554045),(1327,436884901674164241),(1328,30240126828569),(1329,139102583586856),(1333,68726725246996),(1338,68725651308604),(1340,53330877587476),(1342,29140413874201),(1344,51681409032230),(1346,1139536614974136484),(1347,436896996973273113),(1348,864776896871931929),(1350,67102135271651103980306574),(1352,6510272582),(1353,53332622442525),(1355,127008022667411),(1358,247720521641435143),(1359,8301953676907440742550),(1361,819740900598718518),(1362,30240126844950),(1364,53332488675360),(1365,247727118711201797),(1370,963862685744357416),(1371,7748456756011550802067),(1372,8523260544995784310824),(1373,97311141625911),(1374,1035912037001904144),(1376,86321931665556),(1378,113260906021007),(1380,436884902009708561),(1381,7084252354570109820981),(1382,1013430876867526816),(1383,75566940623001156840734867),(1384,68727664508957),(1385,8389042205),(1387,819740904289386517),(1388,68725315444756),(1389,68725315444761),(1391,68724979900436),(1392,932333093527847048),(1393,127008694296791),(1394,118210789040275),(1395,67102725657544451289251975),(1396,869298643609600157),(1399,74356280534697629862477956),(1400,33551491928950896100589612),(1401,8389099549),(1404,3911146644473165062165),(1406,1153060607928934560),(1407,1153027620096721056),(1409,118209782243481),(1410,1153045214095073440),(1411,75566055071188231870718099),(1413,68725987065888),(1414,7121298999747663904913),(1415,626467483461876804168786804881),(1416,720662262310944901),(1418,292768064666312729),(1420,11342733336),(1424,8117414171977224265876),(1425,1153060609606852796),(1427,6107619350),(1431,1787965339506745350),(1432,140753462108336),(1433,127008761372838),(1434,127008962699430),(1436,1040432131183132807),(1438,67102135271651103778979985),(1447,999899734335553686),(1448,8301827554674377588872),(1449,66497856797758229383905413),(1450,702640713217089569),(1452,435805372385088021483240956039),(1453,1153060607929049303),(1454,85772108734599),(1455,134155788370125),(1459,127008962699471),(1461,9298194926832661831741),(1463,16980418723),(1464,125355601207437),(1465,32039928772019792627572742),(1466,1153045214430683343),(1467,51682885427219),(1469,532369531816794499237045960839),(1470,515041091276020755919761637440),(1472,76472675441733133644497041),(1473,68723839295520),(1475,37387422310420),(1476,139103322030256),(1478,14647012062339038109700),(1479,869298093987987519),(1480,118210050556051),(1483,14905446628855839596585),(1484,25994340335139282386731012),(1485,7121262956098378498064),(1486,2287643990609495269397),(1487,59929558360084),(1488,127008761110703),(1489,47832917008403),(1490,34088551653395),(1492,423386197419933718),(1493,9445746393866840514580),(1494,124807321936022),(1496,6510305312),(1497,262473513614020486333089488900),(1498,30240126918697),(1499,307041168527758110209454997532),(1500,88514981232656),(1501,981897982156210240),(1502,3691388975),(1503,391843407506776071),(1504,7674638256169058181253),(1505,981902380337037398),(1506,14899929223),(1507,68725986951200),(1509,262462633392378466706752110620),(1514,8187682863),(1515,15101100168),(1516,6308634671),(1517,1099008066954502340),(1518,127008492937426),(1520,436900846203306001),(1521,9298127387684947132540),(1522,2150098845719594947859730302967830),(1523,563000535318634528),(1524,68725651284027),(1525,22542136057861),(1530,2150158270771006118223683948429316),(1532,1139516821214609553),(1533,125357614342280),(1534,1139537714687279268),(1535,876638),(1537,6308765755),(1538,130857387704535),(1539,108864805675144),(1540,67076719501344),(1542,108312969494662),(1545,35737349513248),(1547,139103321989303),(1548,100616052613255),(1549,138000991436894),(1550,968378385771675814),(1551,67076719501374),(1552,7382483003),(1553,127008023109777),(1554,981902929958592674),(1555,15436906537),(1556,269902968788186869195566759980),(1557,269902968788186869195566759997),(1558,4095636594410358423596),(1559,12684599388),(1560,2150168177918171692144604718940204),(1562,626471413061253001856599474333),(1563,140750441693341),(1564,16040018014),(1565,125357210992681),(1566,127008023117960),(1570,1108012515215138985),(1571,968379483134885942),(1572,14942340134597927993410),(1573,14610298741271156064322),(1574,135255434059942),(1575,7674566190327542120583),(1576,1004420928095387712),(1577,563003284902903825),(1578,53331481591825),(1579,563003286044024861),(1581,134153036390452),(1584,1135007168165814326),(1587,127008492937366),(1589,125357614235780),(1590,118209782268051),(1591,74357461319984127709347974),(1592,13960265861),(1593,125358285881542),(1594,122060220588167),(1595,1040453574143000708),(1596,936844940499099788),(1597,68724979900441),(1598,6174179347),(1602,463906499438460975),(1603,144296838723706290810476723457673614475268),(1604,454893802491289620),(1605,292766964148019217),(1606,1008906931979452512),(1609,55531511422981),(1610,563017030878896181),(1611,4219246330294658346999938901147780),(1612,8389492827),(1613,756690507694579752),(1614,140752589545632),(1615,10939588632),(1616,6198795139782940852264),(1618,9335178535360133865692),(1619,562985691710201881),(1620,6198813159129051332648),(1621,1108009217821393049),(1622,8449491581454282096700),(1624,30226170995112636873490436),(1626,999917328870596761),(1629,6174449683),(1630,87971199090823),(1633,68725785714714),(1634,9076766467046702309459),(1640,140753327890608),(1642,140752589668512),(1643,15053020599040051101762),(1644,391858252256043033),(1645,918837137985609860),(1646,35737819299862),(1648,1153060606586691772),(1649,47833453633555),(1650,139103590695108),(1651,8389402691),(1652,436878302859436054),(1653,436884899660742676),(1655,1139536614907412668),(1657,2150098845719558045365482201071620),(1659,7084369465202650300469),(1660,118211258417287),(1661,436884902009823261),(1662,436884901674262557),(1663,15101255815),(1665,1013431976714281105),(1666,1153060608197550268),(1667,139103322226908),(1669,123709958095008),(1671,6510272579),(1675,549493036112338997),(1676,67074706038837),(1677,9076766458802244731033),(1678,14647106643980540108804),(1679,130857387729111),(1680,105007723020320),(1681,999917328669024391),(1682,35737685082141),(1683,35737819324445),(1684,1040432131183288470),(1686,2150158270771006118240176891420676),(1689,92919739514929),(1693,13893157000),(1694,1013428127551135879),(1695,9445872514449094074537),(1696,127008023093384),(1698,14430101639),(1699,125909182128261),(1701,139103590695076),(1702,1108003719927357575),(1703,58337681351883070110957725),(1704,563003285574262839),(1706,292756517445337105),(1708,51681207705638),(1710,1040449725516931225),(1711,35738154885168),(1712,936857587298803845),(1713,130857387614374),(1715,1013431975909367965),(1716,35737819324438),(1717,391848905400557593),(1719,33539064520742),(1720,7563957791726800871560),(1721,1040435979809603750),(1723,1139536612759666850),(1724,562980193548083225),(1726,9335178535360133562461),(1728,5756068777312087449624),(1729,15033098307),(1730,5839044630),(1731,436884902144081949),(1732,391843405828882440),(1733,1040435979809603719),(1734,62870636630565721706995752),(1735,262470492037476332793527459884),(1737,4095641094161963606038),(1742,981897982155882520),(1744,84023517582450822507331602),(1745,238713322386694149),(1746,170161456337575601869779096912309474443270),(1747,104465886920857),(1748,563017029805056045),(1749,144296838723706290810587421937615168020501),(1750,563000534513369133),(1751,391858251249393671),(1752,14631444613),(1753,292758717542432797),(1756,139103590686896),(1757,129756332163183),(1760,3689718120907678990340),(1761,51682885181459),(1763,262474119405294048980687765580),(1765,67103426624814251550908551),(1766,68726859505751),(1767,292749920375586836),(1768,15089733919008555704326),(1769,47832447107091),(1770,68727664689229),(1772,1008890439305035872),(1773,127008761110663),(1774,91815529660471),(1776,563017029805154349),(1778,60477502054422),(1780,125357211312192),(1782,262472003526792244406432153644),(1783,32989308690457),(1784,4612176961917619044372),(1785,126459139506230),(1786,262463237744553761983627837444),(1787,138553902006396),(1793,126459139588160),(1797,1008926177124515936),(1798,140754468847821),(1799,262474421489161483201370275844),(1800,9335047910074916995096),(1803,56628540252207),(1804,122060220588179),(1806,454892702778335252),(1808,2213847997219260760069),(1811,309517049787010571166800076853),(1812,1648378493358686257),(1813,2150098843603716468584700197396484),(1814,1819512527936544812),(1815,391847256133115929),(1817,436896997308817433),(1818,463922444504342535),(1820,87971199082632),(1821,32947139744644019507281964),(1822,68725986967572),(1823,463904850171043881),(1824,29138736037896),(1825,549493033964593171),(1826,34088820334630),(1829,87971199090835),(1830,67077122302031),(1831,47833453879321),(1834,2150183033198790699673190064619524),(1836,68727664730189),(1837,819747495520755752),(1840,53330676457501),(1842,105561505751093),(1843,307041168638452088749129302044),(1845,454899300049461268),(1846,139103322210457),(1847,15101116612),(1849,1040432131183337622),(1850,14966841454),(1853,7181320242),(1854,16912310364),(1857,6308716599),(1859,141304223498304),(1860,9334903781686459678748),(1862,134705074331846),(1863,139103590449316),(1864,77380587539285585618550941),(1866,122060220711095),(1867,20771662158013924806100574976921288748),(1868,1319609671501783044),(1869,7181353014),(1870,1157564204669730870),(1872,98530332310453589293457414),(1874,1108003718585311410),(1878,104465886945415),(1879,14905446628856175190060),(1880,981897982156128310),(1882,1035947774888738918),(1888,106113677393948),(1893,1139536613564719249),(1894,981897982156013608),(1895,1139536614907412644),(1898,59243416400319521383055493),(1900,563000534983155748),(1901,32040297805993102333558828),(1902,14905446628856040955950),(1904,3579091739246523310141),(1909,121508718878740),(1911,88520954478620),(1912,756693258352263196),(1913,29139205824534),(1915,144128933447737351),(1916,102266461036706),(1917,126457595928741),(1920,105015642783906),(1922,9335047910077265846336),(1925,65965089389670053909351535265074847765),(1931,869299743725289634),(1935,88859811125191751070040070),(1937,59848580340443732211957862),(1938,869294794445946934),(1939,4612145421877625995317),(1940,1139530566855147724),(1942,1842008533156143110),(1943,126458199195689),(1945,100617059377302),(1946,16980295843),(1949,1139534415548506272),(1951,549700692219197857197966205078),(1952,141302344679488),(1953,67074571862063),(1955,1013428127551381666),(1956,125358688239702),(1959,722987208043732520057752944644),(1962,1108012517094187174),(1963,729663412976517216),(1964,140752589545625),(1965,9335065929424517562561),(1966,53332152868889),(1967,729663413110751364),(1968,306278311980670996),(1969,67102467358088673363148942),(1970,1013429777355882700),(1971,1130507972356915350),(1972,9335151509363719110844),(1976,9335151509363718848605),(1978,869299194305052825),(1981,238718270792957957),(1982,1153045214095073473),(1987,67074370428967),(1989,563017027993190445),(1990,1153035866635477154),(1992,15369609380),(1993,1008892086827352157),(1994,8389378095),(1995,127004733988935),(1997,562985691240595485),(1998,270245117183557637),(1999,135805055565988),(2001,1035927981732978822),(2002,309517049787010571166598676524),(2004,702645111263600673),(2005,8191322748762079862938),(2007,140753327726768),(2009,9445759910163349291184),(2010,122060220711091),(2016,722987208486467894123423760388),(2021,32039928772019790211653652),(2022,307041168638452088749129244700),(2023,307041168638461097597651427356),(2024,756690509506084885),(2027,819740897712709653),(2028,9335047910075655233576),(2029,436871705521192977),(2032,15503843494),(2034,62870636653088118829883534),(2035,55530840432660),(2036,1035913683047718933),(2040,4058720596511609569328),(2041,139102583701558),(2043,125359358738473),(2044,1139516821416157346),(2045,125359359328352),(2051,1026900988382969897),(2052,125354526449688),(2053,1026913083816198276),(2057,126455112310824),(2058,15436906664),(2059,126458870956128),(2060,126454038077464),(2061,126455112728600),(2062,10939998248),(2063,125354794885148),(2064,125355601133596),(2066,126454306512924),(2068,125355601100824),(2071,15503482966),(2072,1013431426018992285),(2074,262472608284849956900842233900),(2075,7382458423),(2076,68726725287956),(2078,125356539822121),(2080,15905824860),(2081,8302034753247484600477),(2084,1823994134646661126),(2089,7895967656007152246870),(2090,936836693155217543),(2094,1108009218089869462),(2095,127008694264004),(2096,29140346839060),(2097,138553901154345),(2099,68725986926624),(2100,140751247114413),(2104,923334141617086609),(2105,292768063928246304),(2107,9445795941709147390145),(2109,68725987008574),(2113,130857723101233),(2114,999917328870719671),(2120,9335092953771664892092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2670500 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3448b84e11291 0x15e427448538da6 0x7e44308afe89d3 0x1c6427486eb074a) (w 0x13a6215874d0da6 0x26024c3cb8d02cd 0xd624c4c1110442 0x25224c7c1111f3a)) (q (w 0x5443ee49918ad6 0x2ed4715499b82ae 0x184a4d2c33506e6 0x4147bd46138802) (w 0x286c20089a4935b 0xd9a10fc221043e 0xc621e9c34307a6 0x2643f343198756))) (q (q (w 0x18dc3e449a59222 0x3e7c82e80109367 0x233c22f80351f22 0x16642cf8c249397) (w 0x2ea44b98554939b 0x21c4167878892e7 0x5440ab8f01045e 0x8be13088e7054e)) (q (w 0x3b2153c56d1aed 0x39c13440ed80be 0x17242388e94859f 0x1a9435a836490e3) (w 0x15242b887ac8d6b 0x1eb24e7c6d30b0e 0x2eea3d6ca6b173e 0x274642a8c251a76)))) (q (q (q (w 0x5be040814d02dd 0x150c2a484bb0bed 0x35a417d8bb68bef 0x26324e9c3fd083e) (w 0x13a447449dd9812 0x36c424749e58b0e 0x10ec7fc8afe93d3 0xccc1b2443b8e2a)) (q (w 0x27ee29d84fc93db 0x161c1ee83b7078d 0x27f60738f2e878f 0x5da501c34506c5) (w 0x1ed44794177823a 0x18cc8298937023a 0x3cba44cc3a51132 0xfd41fe88ad12f6))) (q (q (w 0x10840e5896c926f 0x5b249bc97f126e 0x22b43ee80810862 0x8fc1a083451272) (w 0x1b1c49b835f06c6 0x8fc49c4431874a 0x25fc1af816d126f 0x7bc04880d3015a)) (q (w 0xc0418587fd0a4a 0x220a218c3a50862 0x10c620b84311132 0x10741fa89990f21) (w 0x10c44bf8d33082e 0x10763199053046a 0x8d431990531a65 0x10c420b87908c67))))) (q (q (q (q (w 0x18cc11a841d0336 0x18ce0068938883b 0xd94199812919b9 0x1b1c456863312fe) (w 0x27ba319c9fb126e 0x72c4fa48998862 0x1e44bf46338c66 0x1e42319c8990c66)) (q (w 0x105c31987fd0616 0xdac20e88830862 0x10c44fe88ac8863 0x22fa20ec41d1106) (w 0x5b205cc41d0172 0x1f7404084319272 0xf6c1a2835f047e 0x22fc363811d0722))) (q (q (w 0x30ac3754391883a 0x6f447986d31452 0x16ec2da85df0a06 0x20e404e858903aa) (w 0x6f647488cd11de 0x1ff427485f50722 0xe4620e88bf0172 0x1ff427485f50379)) (q (w 0x22fc1c881fd0172 0x18e461640b9883a 0x7e60fc8964837b 0x141216cc2d901a9) (w 0x1e6441685db0b6e 0x209a1c8c883110a 0x19ac841441d8a9a 0x153631c88b28a0b)))) (q (q (q (w 0x16de37986791085 0x223a1f8c5b907e1 0x20b40eb887f0722 0x16341c8c88510fa) (w 0x18ce2e9818f111e 0xad430b8b3d0fe1 0xec44246179092 0x1bce0768dcd0cf3)) (q (w 0x1bcc384861b1299 0x1e462dc86788de7 0x1bce07686f3122e 0x101202dc05b083d) (w 0x14c43c985510266 0x21f2025ca0b0096 0x2e0c4ee44058042 0x108c2c5857d0576))) (q (q (w 0x27dc64a81dd1e86 0x155a15dc6d3076e 0x173426345318b6a 0x6dc26b8c56898f) (w 0x163437586d50bbe 0x155e1d38902836f 0x32ac2f18e190a29 0x53c82e81f30b92)) (q (w 0x220c48b8e5b0d9e 0x1c3a28ac8490076 0x221402e85871dc2 0x204228ac6d30a2a) (w 0xecc20d87391762 0x13fc6dd441b874a 0xadc5d9458b8602 0x162c385869b06a2)))))) (q (q (q (q (q (w 0x300c44585dd0846 0x2cf483884c68b17 0x223c42483eb143a 0x9ba263c0ed1106) (w 0x32a44bc458d9a9a 0x3d9c2c680af04ca 0x131c37f811b0d72 0x263c2c581df0fe2)) (q (w 0x396c36788bb0836 0x52444783f507fe 0x16bc778882d1806 0x21fc30a80ed1106) (w 0x1fc4263887a815f 0x107c1a981df0016 0x1b4437f83a507d2 0x3bc4057870f1392))) (q (q (w 0x203c0a485af105a 0x2be0768883111e 0x329449f86b91955 0x196405788850e26) (w 0x3b444788830d8a 0x2be2fa880f0a2a 0x158208dc6f31105 0x12c46ea8a9f0a52)) (q (w 0x1de44fb86e50f32 0x105c43f888b1f4a 0x326a132c88f0da6 0x17241328de10c2e) (w 0xffc1fa888f0da6 0x396c0ad86cf07f2 0x994324888484cb 0x223c48b895f0cda)))) (q (q (q (w 0x996057811b0bea 0x2bc415a89a91869 0x196436288490cd6 0x20b425a8bb11806) (w 0x7742ee84ff0b5e 0xfd443f815b06fa 0x994057811b1cb6 0xe9438083e88837)) (q (w 0x145638587390d36 0x106c2c5d073132d 0x12d4416851515e2 0x21fc0ee85af1762) (w 0x99460186590d8a 0x17244a540af815e 0x2bc442841b8e26 0x2be202811b04ca))) (q (q (w 0x14fa08dc149094d 0x9961d283e90212 0x284a2c6c7130bcd 0x1cfc71e45e7856e) (w 0x18cc32483c70d06 0x3b4295803b110a 0x185e43e888314c6 0x1b2c0098ae518dd)) (q (w 0x19266d88c708c67 0x1f1c33484ed0bd9 0x1b2c2f886330c92 0x8430b84711a3e) (w 0x11c42bb80af1112 0x22242f880210c2e 0x37c421240af815e 0x87422b44ed8212))))) (q (q (q (q (w 0x424304860b08a2 0x2e084800a88af 0x43c69286a101d1 0x20b40a4833081d3) (w 0x77c0eb880f0fe2 0x1fc2198c84903ba 0x212415a830914a2 0x20b43cc8ad08aef)) (q (w 0x223c56686d303da 0x28a22f6cd070a42 0x1b4c2c390670db2 0x1084282870c8c2f) (w 0x1b745af80768a0b 0x18ce36286b70d72 0x1fc404b81e9098d 0xa3c25885030236))) (q (q (w 0x18cc37f83a50846 0x396c1fc86cf02b6 0x223c32c86c51092 0x16d42dd83310c2e) (w 0x2bc2d885ed110a 0x21fc2fa802110fa 0x297428240979116 0x1b1427f8097083e)) (q (w 0xcc430b888f0cb2 0x17b444285b50b76 0x8443e80af0b62 0x25e445887f0bea) (w 0x1abc35b84c30c65 0x32d2261c6590d8a 0x203c2178e5b0d7a 0x9941f583e9083e)))) (q (q (q (w 0x20b426186ff074a 0x25c2ef85850b12 0x185c44786c50cb2 0x22142da85bb0662) (w 0x222c010887d0bda 0x16c42fa887f1092 0x30343054097815e 0x220c3c880ae8663)) (q (w 0xed44f84097812e 0x14dc0aa8564815f 0x9445e541558d9e 0x94609782fb06ea) (w 0xbee50d80511269 0xa72217c69b1b59 0x1e0c3a285d11b1e 0xe34549429d8a5a))) (q (q (w 0x130e0ee8161105a 0x150c25981070881 0x12cc7e544c78a82 0x56c2af45058a92) (w 0x140c3f845ed8d9e 0xc040288d8d16e6 0x396c4c189ff06e2 0x14f443385ed10f6)) (q (w 0x1a8429485050212 0x13fc2d885bb098e 0x177c5d885db1106 0x15e42fa888b10c6) (w 0x14626181dd012e 0xedc363811d0e75 0x129c2d2888f13ee 0x51c04b85790d9e))))))) (q (q (q (q (q (q (w 0x28a43fc8e3a894f 0x211c60189f70776 0x220c55a80ed099e 0x15e42fa888b094e) (w 0x129e028880f012e 0x474433816f0f8d 0x5be0a481e71622 0x5bc2548fd9111d)) (q (w 0x278c4418097079e 0x14440784a710f6 0x129e5de877c82df 0x33ec21083b90752) (w 0x21fc445887b1cb6 0x75c54985bb0afe 0x16c42ae8471031a 0x298c0a48a930bbe))) (q (q (w 0x5bc41685ab03ae 0x25c2bc8051101e 0x29541b340518ba6 0x146028840482df) (w 0x386076852b01c1 0x6420c6c0510cf1 0x646371882d0df2 0x25c2d0859b1d99)) (q (w 0x3b32261c051110a 0x4a42cf85990ac6 0x21f40c88dcf111e 0x15e44168fd10042) (w 0x634441880f012e 0x12720c8c051110a 0x226c0c6888302a6 0x30942b185c71f6a)))) (q (q (q (w 0x6442d0859b0986 0x63444180971092 0x1cba24ec051110a 0x15e42d1888f0042) (w 0x203c0288885012e 0x27da0c8c191093a 0x223c04b849d8af2 0x117c6b044c78f32)) (q (w 0x14242b181430f8e 0x16644e68ecd0a13 0x26fc04b88490b3e 0x220c02888850322) (w 0x84263453d831a 0x309428444c78a7a 0x131c2d0859b0986 0x6344418191137e))) (q (q (w 0x212404b8051110a 0x257427b89a080a3 0x11c454b81490236 0x14480a88490d96) (w 0x14e46508c6a812f 0xa3c4cb411b80a2 0x2fa4624818d9c5a 0x2ec42ef891d17ce)) (q (w 0x6460ee85db0b76 0x1c8c02287b30f8d 0x13fc43f888b1896 0x150434e86048987) (w 0x8742618453096e 0x16941f48c2506be 0x219c0c8888f0b3a 0x177c079810901f2))))) (q (q (q (q (w 0x15e464987b90bb6 0x221c43f88491116 0x8443e81dd00a2 0x404a263c097101e) (w 0x1fc428184c308e2 0xd7c5b881af03d2 0x42407c83e910ce 0x176c2ef888f01e6)) (q (w 0x222c0c88c930f72 0x774028888710fe 0x203c263802110fa 0x2fc1e54191812e) (w 0x1ac3c686ef02d2 0x14045fa8cd7051e 0x2dc40d781e90fe2 0x222c079810706be))) (q (q (w 0x7740c7805110fe 0xfa42c2880f10fa 0x222205fc587111e 0x18dc15984c39ce6) (w 0xf2c72d82b50682 0x335c37789970f1a 0x6043f88501017a 0x2dc40d781ad03d2)) (q (w 0x21fc424888b06be 0x300c0c78051110e 0xfa443e880f0baa 0x404a284c587111e) (w 0x21ec1fa83411b16 0x1ea41478b8d132e 0x144443887f1116 0x197c28a45398b0a)))) (q (q (q (w 0x14f626984d91d9a 0x14f43d8806f0a71 0x5ac0948509112a 0x222c34f80bf02ca) (w 0x16140ee8bb110fe 0x17546018587111e 0x63205fc87d101e 0x1cdc716418d8f4a)) (q (w 0x1364280871100ea 0x39ac1148047031a 0x2fc0848ef302d6 0x21fc44585d51806) (w 0x7745d88051110e 0x2fe2c2880f10fa 0x1d471688f10c9d 0x39ac114853f008e))) (q (q (w 0x2ec40848ef302d6 0x18dc714407583ba 0x265c20f83cb0c7e 0x144443888b1c5a) (w 0x1f7c3c581dd031e 0xf2e0ee858a831b 0x1fc437782c30185 0xf2c72d8b3d0aee)) (q (w 0x63415a82970156 0x5940b58129008e 0x1d439e85b11092 0x312466b8c4b0e6a) (w 0x285c05f85dd0b76 0x7742638587111e 0x8443e81910b0a 0x1444438097101e)))))) (q (q (q (q (q (w 0x130a055c88b10fe 0x3fc43d86370682 0x6043f882b300d6 0x6b411c81e90362) (w 0x1145b887c7035e 0x3cc0838bf506be 0x1cd403a88670156 0x31246258cd704ca)) (q (w 0x285c05f85dd0b76 0x6442c38585111e 0x21fc424888b1762 0x21f40ee8051110e) (w 0x131c04b880f0042 0x22142d1841a80eb 0xe941b140ab80ea 0x3ed452589f7112a))) (q (q (w 0x15e42cd84d11d1a 0x172467f81ed159a 0x21f404b880f1092 0x1d444285210042) (w 0x8a203ac0ab111e 0xec44140978222 0x24743a040ab80ea 0x2ac4428637014e)) (q (w 0x1d444180ed0a56 0x1d602888871116 0x152c20b803b0721 0x20b4076859300be) (w 0x3492055c40500ea 0x405205fc5470d42 0x73c0b58069187a 0x20b4028880f1fa2)))) (q (q (q (w 0x1484055888300ea 0x46a010c02110fa 0x405436584710f96 0x146055888300a2) (w 0x142010c5210042 0x16bc2ef838d09fe 0x1d441681d70b12 0x862028021110a)) (q (w 0x13a2028c59f134d 0x10b4670407580be 0x1c5c82f865f19a2 0x46e38b8f7c8157) (w 0x1c5c08d83ef1eb5 0x3e1c50d407580ea 0x1ca4123411b8806 0x22a4567418d9b46))) (q (q (w 0x205c2f9822d0fce 0x1a7c42188fb0e0a 0xd0442f8d29101a 0x40a20c8c6cf109a) (w 0x6b640680e7045e 0x11bc33685bf09cd 0x23ec1d2805c8363 0xec80d82bf103a)) (q (w 0x25f441386d3035a 0x148415141ad8a96 0x203431d89590d7a 0xec40d861506d6) (w 0x239c8144229903a 0x17440d83b702b6 0x17d436982290b72 0x103440a83f50e1e))))) (q (q (q (q (w 0x8a62fa82bf0da6 0x2430a8f2701cd 0x1f9c0ad89ca845f 0x20347a38e1918ea) (w 0x996487861e8473 0x206c38785b10471 0x8e640f86d30076 0x8ec2b88a5506bd)) (q (w 0xeec780866f1c76 0x25a41d283b70756 0x20742c3805d1452 0x207c11788210472) (w 0xfd4411880d0452 0x8a6369840d102a 0x3c9a117c8fb0041 0x4bc38e423987fa))) (q (q (w 0x162442242978256 0x28a445c42a38b0e 0x22bc01d88ac871b 0xfbe02f87fc8723) (w 0x2f0a05fc10f017d 0x1c2c3358f3b11c6 0x1c4c2b986d10dba 0x3a433b8842880b)) (q (w 0x143c21183010d22 0x21842d1851f1072 0x1c4c32c842b117e 0x16c4202441b874a) (w 0x3cec5e1851b0b1a 0x106c202c5730dba 0x1c4c202441b8e26 0x210c0878a08880b)))) (q (q (q (w 0x143c0e987fd0062 0x168c2cf851f1072 0x218420d84050af2 0x10161d2842b117e) (w 0x40c2038a091275 0x21840f981f71036 0x147c2bc81cb074a 0x68e20281a31072)) (q (w 0x34fc77c820d1785 0x7dc0f6881b080e 0x15cc36e86df03e6 0x218420281cb0346) (w 0x2e440d41a38e26 0x73641c81cd03ef 0x3a40e686191b71 0x212c21588bf10c2))) (q (q (w 0x147c69f85a31072 0x68c3898b2319de 0x68e3898f5881d3 0x68e0d1851f1cd9) (w 0x16c18c8bd51825 0x314c29887a50936 0x3d2202dc6d303be 0x8205cc0b9079a)) (q (w 0x1afc1b141cd852a 0x8d401042958d52 0xc6664f886c846b 0x227c2278b330fc9) (w 0x11c43c743cd83e2 0xd92202c6cb152e 0x1b1c203c117068a 0x20420290150fca)))))))) (q (q (q (q (q (q (q (w 0x106e01086390116 0x20420282710799 0x106c01a80210c72 0xf3605c836b04e3) (w 0xf7c434840b0489 0x2041388b03029e 0x91605c83cd0116 0x3d7a138c3d90add)) (q (w 0x251c05c43cda05e 0x8fc1bd4245848a 0x8cc4b38c6a86f7 0x2544dd89b711a6) (w 0x2e612280b90f76 0x2132122c1171405 0x1a0c0764405829e 0x8465e90068817))) (q (q (w 0xcac1ae441b83e2 0x10b61af8215045a 0xd7421b86850c11 0x1b1c11d85a70892) (w 0xa540f8841b197a 0x392c1af8215085a 0x62480a441b83e2 0x10dc34486810d0a)) (q (w 0xd740b6814703e2 0x9c41bd8789128a 0xa5448a81f10836 0x6261af8215085a) (w 0x2e42a5845d03f1 0x4e42c38c2e84e3 0x20ea1bdc1890ada 0xe94138837b15e6)))) (q (q (q (w 0x6242b6813907b6 0x9c631c80208313 0x3cc25f8adf1075 0x14ac0768189023a) (w 0x8205cc0b90076 0xa44010407f80fe 0xa464f580208313 0xdee2a58a970799)) (q (w 0x358a1c5c38b1841 0x18ec01043cd8cea 0x173c2e68e0a8837 0xfe41838778885b) (w 0xc0c327841f0846 0x130e2708c2c88bb 0x1a6c4e484c7933e 0x188c16f88aa89b3))) (q (q (w 0x5942118047083e 0xb7e08083b502d6 0x139e40c81d70039 0x14267d487331039) (w 0x306228dc03b0ff9 0xec4bf451f8396 0xdac08f8117134a 0x105c28f84df02c2)) (q (w 0xe0c352883689bf 0xd0402b80591e02 0x1ffc0e9883a8a3f 0x1ad4426892116aa) (w 0x47c0b68085006a 0x105c0b089110396 0x2062042c14709be 0x5b4338851f156e))))) (q (q (q (q (w 0x14e60b08911023a 0x20ec0e989f50ffd 0x72c0a380850a72 0x4e229ec4df082e) (w 0x4e60cc88e915b2 0x14f408b807909cd 0x14e441d81d30ffe 0x51c26f84170396)) (q (w 0x12fc41c4079810a 0x139c08e80f30bca 0x137c0e5811d022e 0x2d5226fc1d7010a) (w 0x137c0e5816d0122 0x1fba273c14700f2 0x139c4fa851f156e 0x77c26f816d0ce2))) (q (q (w 0x58448881cb00f2 0x1e60428147082e 0xd401c81a70a35 0xec40d87dd03b2) (w 0x1e40e5815702a2 0xe64d88270806b 0x3c0401c849d0069 0x247c3a683a50f0a)) (q (w 0x1b2448a86b5106e 0x1b3410c86a50682 0xec4cd40358d9e 0x21601d87dc8073) (w 0x313a0d3c1ad1035 0x6fc00b819d0a3a 0x13ec1bc80590a22 0x67605686b30d5e)))) (q (q (q (w 0x3c0404f852320a9 0x76428d819d06fa 0xe404281a7002a 0x1b3c01a81210232) (w 0x69201ac0790396 0xe604d87890372 0x18a401c8c790f09 0x4841c2809b1e02)) (q (w 0x164627403990c2 0x1e1404f80f10fba 0x18a41c1884d1e02 0xec43080391336) (w 0x72c28d85230682 0x1e40d381d9006a 0xe14577855c8073 0x219c2c886291e02))) (q (q (w 0xd401c815b0b92 0x7743ff40358682 0x77c40e40398fd2 0xc9c5bd419d83b2) (w 0x40520d6c3410fce 0x77440c846110be 0xe141f2809f035a 0x219c2c886291e02)) (q (w 0x72c1a086cf02b6 0x1e401a819d0072 0x33459c9016835b 0x1e141c280f11032) (w 0xd04314884d1e02 0x119406e40cd90ca 0x213c6c283131ff6 0x3340948c8d0242)))))) (q (q (q (q (q (w 0x17bc80a40cd8682 0xd046468121109e 0x23ea06ec6cd0d4a 0xc4c80b8f330f0a) (w 0x23a406686cd01ba 0x6b40d381dd10ca 0x1e401a819d0072 0x7042e48454806b)) (q (w 0x2b40ab8013073e 0x22941638fe48027 0x128405480590706 0x55c00683410026) (w 0x3605680151e02 0x3416482d501a1 0x73c3ec80ad0a46 0x5478085090396))) (q (q (w 0x20da006c079006a 0x8a42498b5d0d3e 0x547808341001a 0x4092006c079006a) (w 0x1b3c01081a7039e 0x2ce400686291d5a 0x1e401a834102ae 0x4e0ad8454801b)) (q (w 0x4c31486cf08a9 0x2a6073901e8027 0x73c03c80130a11 0x8ec8104013806a) (w 0x1a7c4218705045a 0x2a413740cd9056 0x293c13240a98042 0xc7c41f85230cde)))) (q (q (q (w 0x19ac27080a911ce 0x21143698969122e 0x210441a83df019a 0x3c0415a841307ea) (w 0x4c22a815b1056 0xd428481cf0fb2 0x40a2006c00d00f2 0x210c0c887050476)) (q (w 0x3c0411484930d3e 0x1b3c0ad884d0c52 0x105c0068911034e 0x4640d4400d80f2) (w 0x15ac2e0401382fe 0x1463898050806b 0x1e62d2859d1d61 0x3ad2054c0951ebd))) (q (q (w 0x113c1b58a2d0c72 0x8424f84ab094a 0xcc467240cd8896 0x113c80586c50cb2) (w 0x170c2e384ae81a3 0x3c681784d481bb 0x3a320c8c4490a96 0x1944305868b13aa)) (q (w 0x69e2f085791452 0x292c32886550c15 0x7b400e41ad9452 0x6b42bc85930bc6) (w 0x3740d3871910aa 0x6445b7845b0fb6 0x113c81785210632 0x152c22482a9181a))))) (q (q (q (q (w 0x3c42244085810a 0x112458c841a8323 0x14c461841a78f92 0xda442841ad9812) (w 0x135431d8021133a 0x11243e48191034e 0x40ba0c8c0851032 0x69e31c886d0816)) (q (w 0x182c2a481090d8d 0x8458c8a290ca2 0x11242288587034e 0x352c3ed80851032) (w 0x2162278c0d0322 0x3c20c8c6f70039 0x1f6c2a580850436 0x15220d3c7db1e6a))) (q (q (w 0x1f8c4c081b98c02 0x18ec31b80211e46 0x1f2422587e70212 0x69c227808519ca) (w 0x2620e0c5790fb6 0x12ac79480a9019a 0x1f6c0d384a5093e 0x92451587ce8153)) (q (w 0x1b2c6228631050a 0x3ca4068844b089e 0x129424f87db0956 0x18dc3f240cd834e) (w 0x33943e480cd0437 0x3363ed844f010a 0x4a4034848700ed 0x1f3c0ee816502d6)))) (q (q (q (w 0x214226844b0326 0x1f8c36787e70212 0x3ca405481c1019a 0x129424f87db0956) (w 0x3d9440c4077834e 0x12943ed8f2900ee 0x1de0d384ab093e 0x113c0428ce51365)) (q (w 0x3c8c20d40cd8fb6 0x33943e4844b019a 0x1f6c0d3844f010a 0x24b44ff87ce819b) (w 0x206412485d1003a 0x3ad47b28c451666 0x112c21f844f0f8a 0xcd403b86a50fce))) (q (q (w 0x3ca406687e301a2 0x127c25280a90fb6 0x1f2431b81a70956 0x1f6c227808519ca) (w 0x15e40dc842480ef 0x21467287c900ee 0x2a43f38109089e 0x640d340778fb6)) (q (w 0x3461a58408819b 0x266a0c5c6e10315 0x2b6c07641a782b6 0x7062e4842c8373) (w 0x35da01cc19d0071 0x7d432e419d96de 0x5460a88ab684cb 0x3b2133c26701d9))))))) (q (q (q (q (q (q (w 0x40c430342718e4a 0xaa658580ec850b 0x4b2164ce5901d9 0x7c40c3412d8682) (w 0xb5622f89e8830f 0x3b218fc6411c75 0x190c50540a7814e 0xcc63208c28864f)) (q (w 0x2be217cc3b705f1 0x1b4c7a1434b8b72 0xde60f586a686d3 0x6c21cfc6f50b6d) (w 0x88410541b188ce 0x88616080ec8417 0x25aa012c1070049 0xc7401041078012))) (q (q (w 0xc7619080208583 0x82116c22d0041 0xca401043118622 0xca619580208643) (w 0x82195c32d0041 0xa240104315862a 0x23e04780208513 0x82049c0930041)) (q (w 0x2240104095812a 0x1ee03d80208113 0x82041c0830041 0x96401042338466) (w 0x96e12d802084b3 0x8212ec25d0041 0x984010426384c6 0x8c6118802084c3)))) (q (q (q (w 0x8211bc2370041 0x97c010408d811a 0xa36146802084bf 0x82145c28b0041) (w 0x9d413640218526 0x9be13a826e84db 0x1f02120c2750481 0x190474b42758206)) (q (w 0x1594365821a8527 0x2edc0948c030b62 0x107c1e58bbd17ca 0x112c0ee83fd1306) (w 0x12942558f29089a 0x1f6c3e480cd093e 0x1f1421f85d100ee 0x28da10dc0a90fce))) (q (q (w 0x86c3e787150652 0x10fc3e285d1003a 0x1f6c02f8269019a 0x86e03b80a90fce) (w 0x2782196c2b917c9 0x86c40c85c90896 0x127c25284ab1e52 0x107a1e5c7db019a)) (q (w 0x1fba196c421065a 0xcb40ec81cf0322 0x1f3c1fe85c90796 0x1f1410d881900ea) (w 0x12942558f29087e 0x1f9c3ed80cd093e 0x112c84241918152 0x127c25284ab1e52))))) (q (q (q (q (w 0x1f8c3ed80cd089a 0x69c60d421b8322 0x1b0c02f821b0b62 0x12942558f290d9e) (w 0x1f8c34f8341093e 0x334226844f0322 0x113c4a987db00ee 0x1f6c03b869f010a)) (q (w 0x1b1c11a860e80ef 0xe941ae87e68323 0x8741188ed9084a 0x183210dc32900ee) (w 0xf1c3e7821b2082 0xd764a283788437 0x113c042821b0321 0x86e7ab80770b0e))) (q (q (w 0x1b4c13689d92109 0x1b2c315866b05ee 0x86c31c87e5166a 0x11342258077089e) (w 0x182416982408437 0x98431842d38c1e 0xf2e04a848a86f3 0x301a1f2cbc700ed)) (q (w 0x13fc1f244098126 0x10243f781db090a 0x39bc70583cb0fce 0x12ac24f844b010a) (w 0x15d40b643e5894a 0x7f478b8d4e8813 0x10b61e387ce8837 0x2e40b0891107c9)))) (q (q (q (w 0x410430444498c76 0x86c2ac88190b0e 0x129422487c90d8e 0x2e4488849f0956) (w 0x584227808500ee 0x112421680768893 0x1dcc68e87dc885b 0x44407e821b0b96)) (q (w 0x273c10a821d176a 0x19440c3860d0fc6 0x28a41d283c1075e 0x18e43f2842d13ee) (w 0x112404287c5087e 0x10b603b85870f92 0x86c10b8b350631 0x10b440c803b0fba))) (q (q (w 0x85e31d81610f92 0x85e10b901d07c9 0x86a18cc6cd06f1 0x1f243f2854b205e) (w 0x252a1bcc6390c76 0x15e412687cf0e32 0x29ac2c3881901ba 0x85c3f381090ca2)) (q (w 0x854306865b00ee 0xf9206ec0850436 0xde4078c54b01e2 0xdf206ec0dd042b) (w 0x2ba2126c40d04c2 0x279c1be843304b2 0xde61b5815b081a 0x20621f2c1b30329)))))) (q (q (q (q (q (w 0x85c3f3803b04ce 0x1f3a133c0dd0fba 0x11261fe842d905e 0xeec8248bbd0eed) (w 0x108420f816b0756 0x4bc03b87c5087e 0x85c3f3844906ea 0x644078442d885a)) (q (w 0x417c3f2824f01e3 0x99c2278085085a 0xa142e490428323 0x1b3c82e85630896) (w 0x5ac081801d1cde 0x1f9c04281690252 0x760c887e3042e 0x2f5a0c8cbd51255))) (q (q (w 0x7600e8069010a 0x1f9431c8093091d 0x1fbc293808520be 0x7410b87e703b2) (w 0xcec17284d8803b 0x1f3a216c37106ea 0x3c200ec82f003a 0x216133844f010a)) (q (w 0x177c26b80d708f9 0xb3c31c87e481af 0x2064133854b010a 0x21610b87e7003a) (w 0xe940ee80d70bb5 0x1b1c10d8c5b1226 0x2143f185d1042a 0x10fc00e88190b0e)))) (q (q (q (w 0x99c10b87e70f8a 0x88440c407780ee 0x1f7410b87e70076 0x1374025408580ee) (w 0x373471986271d06 0x16e46a8907b099e 0x228c216404b8da6 0x35e36983fd133e)) (q (w 0x26c195820316a1 0x59c011835481e3 0xd1c1c14215820a 0x8418a831d0566) (w 0x18e4367815d0106 0x21dc46b890b0e9a 0x1afc0ab8b38842f 0x1b3413084750c62))) (q (q (w 0x55e4828df70c76 0x86e12f826b20c5 0x55c10b84730e99 0x8c414541578436) (w 0x31b403b4217863a 0x1da10dc08900ef 0xcfa03bc74d011a 0xcac2928d7101e2)) (q (w 0x774403884511fa 0x1b3c43b81d910de 0x1a8465840f18396 0x151425c8458859f) (w 0x1e742978c7d085b 0x3f043b087650e3a 0x5940128047059e 0x232c47280f102d6))))) (q (q (q (q (w 0x262078c1090522 0xdac6368189046e 0x3c411a81888133 0x18e403b8099104e) (w 0x21dc3a68b351216 0x2540c440778bea 0x3c62908c3c8133 0x19ac60e8e752109)) (q (w 0x18c435e8d630d7e 0x37dc3a686cd08e2 0x1b3c68d407780ee 0xed471082de887f) (w 0x55c03b42df8202 0xb7a0abc26100ef 0x31f439442df839e 0x9241454449a092))) (q (q (w 0xc7418a82b28897 0x1d84001822a889b 0xecc39587270276 0xd4c1aa8edd074e) (w 0xdbc005837104aa 0x2542464003866a 0x33643108aa48277 0x2121b7c69d0266)) (q (w 0xdc671c81750296 0xe0c1fa86bf1261 0x98431a812906fa 0x1fc042444f8d9a) (w 0x3dc19c835488c3 0x4fe09f808488cb 0x2542137cc7504dd 0x3bec1204467812a)))) (q (q (q (w 0x1216130829088fb 0x121e47a863b0626 0x53c6ae8261138d 0x841a3844c8917) (w 0x116c42b443f887e 0x382c6128d3a893b 0x8cc1af449f90ca 0x98410d44a1823e)) (q (w 0x47409c883a8437 0x3e8c0c4413981e6 0x376411b84a5839a 0x820a2c147028a) (w 0x12ae1be83831346 0xa32257c31d0399 0x4740b644d5863a 0x13c2c9883b1dde))) (q (q (w 0xb240d8849b01c2 0x1b4c47c88d1014e 0x23f431c80950c6e 0x2540a2854b0332) (w 0x13e30a83130c72 0x206479f825f042d 0x3bbc58883a3169e 0x15e42c981471076)) (q (w 0xe6c0d885b101c2 0x23f43698865014e 0x25431b854b0332 0x22bc30a83130a56) (w 0x66a027c639009e 0x8dc0c440e1846a 0x52c0a08819090e 0x51602788f704c2))))))))) (q (q (q (q (q (q (q (q (w 0x98446882871e4d 0xd04435414b91ee 0x13c47b82610d9a 0xac416080208337) (w 0x23dc1308865028a 0x13c0cd814b1182 0x5162a5819911fa 0x2240428141135d)) (q (w 0x1b34130814500fe 0x23020a0c04f11ee 0xd040a2cf27081a 0x23441be838307ea) (w 0x1b342a5819911fa 0x39c7fb414b91ee 0x66e02788f70282 0xbaa0a0c63b0281))) (q (q (w 0x1ab41a48819047a 0x9ac402814111ea 0x13c47b81470296 0xe041fa81448283) (w 0x1b3446881470282 0x66447e804f11ee 0x36920a0c19b0a96 0x3a0c20083af1746)) (q (w 0x2c820a2c3350da6 0xef42bc883b1dde 0xda437382b3074a 0x1de41ce829305b6) (w 0x10c24d83330676 0x25bc7c581390b7a 0x234405c88c107fa 0x17c42fa88f910ca)))) (q (q (q (w 0x1b4c164804f11ee 0x504457852b0c9a 0x4e62a5819911fa 0x36bc68b81451db5) (w 0x193409c80550236 0x23e446885f50a56 0x504457804f0da6 0x4e62a5819911fa)) (q (w 0x18ec78f812908cd 0x194c6f68a42828b 0x187c3bc87e10da6 0x15409c88f511f2) (w 0x13c46886d30236 0x22bc2a5819911fa 0x4dc0a2414b8282 0x52c2df864b0aaa))) (q (q (w 0x23d447c87730ed6 0x46c19a80550272 0x22bc46882390da6 0x152c0cc88fd0282) (w 0xbec6d24145809e 0x10041d785bf1746 0x234419a81451d06 0x50445786d311f2)) (q (w 0x5162a5819911fa 0xa6c4878653064d 0x30b20a5c6d3133e 0x1b4c7c5899f06d2) (w 0x3e2c616419b87fa 0x382a0d8c5bf0da6 0x28c0528085016a 0x6a40c181810566))))) (q (q (q (q (w 0x28e4328013035e 0x2146e58ae70c5d 0x5fc0c181810376 0x133466d40a5943e) (w 0x2940e181a5082a 0x1cb40f1801f0176 0x28a4329849b0ebe 0x4dc50f80a30af2)) (q (w 0x2ef406b84210252 0x3bbc08e81b105b6 0x66c1d283bd1076 0x16f42df866b0296) (w 0x25bc4cf8ba30b62 0x51405c88c107fa 0x504457813911ea 0x2344369804f11ee))) (q (q (w 0x66447e816111f2 0x984010404f8a96 0xbc01689808147 0x27c41d7820a805b) (w 0xebc48140a59302 0x154c26d8550816b 0x2e5c7578e44826f 0x12ac0c44139860e)) (q (w 0xdfc177828c8283 0xffc3378968828b 0x6062dc8e348297 0x4b20cdc5f119c9) (w 0x4b61ec84c104b2 0x33600780150199 0x164159822d0399 0x1d1c0ce405984b6)))) (q (q (q (w 0x3d520d2c2130cb2 0x16647b241a984ba 0xc5433d41af8b3e 0x352a0d8cfaf0d16) (w 0x8d41cf81bb9a0a 0x11aa066c6e3019a 0x18320f1c5c70ce6 0x26fc0424217846a)) (q (w 0x164146423d9a8e 0x5c008808480b3 0x17ac26580118036 0x182a00bcb0507e6) (w 0x6e36286670462 0xd2403f808904cd 0x99e116870484b7 0x57612f815d07bd))) (q (q (w 0x99e34f83e704cd 0x17ea135c04f11d1 0x22404242879356 0xf4c18a8059039a) (w 0x1b1c203811d1242 0x2c40084293846a 0x3c00a801c8563 0x36b43d6401d8032)) (q (w 0x3a647e042eb866a 0x150c2a28585005e 0xe762908acc8677 0xe8e05a831f05f1) (w 0x7fc04a8a0106e1 0xf4e22f8ed486e3 0x13421ecc22d095d 0x340c101848d0b36)))))) (q (q (q (q (q (w 0x7600e85230126 0x182c22886bf02dd 0x19440b7c6c70c1a 0x5de0ff817687cf) (w 0x243445c85d11089 0x7321f9c00711fa 0x1144656441580d2 0xc540e6446794ea)) (q (w 0x5de04a817688d7 0x1960c480650949 0x121e19080930399 0x25d21f3c3a507cd) (w 0xe8604a82090742 0x502255c26b1039 0xe5c130814f0436 0x117c1bd421b8be2))) (q (q (w 0x98c23880950796 0x3f9c19d437b966a 0xe5e08490388677 0xf2e1b18817124d) (w 0x3fc75780bd0841 0x1c280849b0f4a 0x2f628181dd06d6 0x12be18a825d0041)) (q (w 0x98c03d815900cd 0x90c2a4406788f6 0x386406e407b86aa 0x260206ec08700fa) (w 0x1b5c02e424384f2 0x1e843b9447b875e 0x132e4058cbb0e46 0x56c40981dd1de5)))) (q (q (q (w 0x2d4c1b344cd8252 0xd0c50244d18242 0x8fc04383d289af 0xcf429786a287a7) (w 0x38742c28458867b 0x11642a244d98a8a 0x23dc07388f489b7 0x204a26ec6390c76)) (q (w 0x18a226fc8a70172 0x1bf481c44e7829e 0x163c18f44fb8b0e 0x902288c6eb0dd2) (w 0xb1437342c7858e 0x2e440f451b8dd6 0x41240958cea8a3b 0x147e1b580070e52))) (q (q (w 0x1dca28ec51d1185 0xeec2114527930e 0xa1c6754307860e 0xa1e0ee8335190a) (w 0x6da1ddc15908f1 0xe9c14341b7877a 0xa1e0ee8aab13e2 0x21223cc2350515)) (q (w 0x54042453182a6 0x6da007c019001e 0x2e34552401583ae 0x6de1db8aca8033) (w 0x6465c1805b0321 0x7a46b882b101a5 0x3c0f8843a81a7 0x10ee28980108563))))) (q (q (q (q (w 0x14e61958d7101a6 0x191c321899f1d35 0x152401687208a7b 0xbec6d0800b0e8a) (w 0x14fe65d83350012 0x732190c32106f1 0x17c422b45478462 0x399a2a8c6c50cb2)) (q (w 0x173c54645538716 0x56c28980b10ee2 0x33ca289c00f03d2 0x2ed41fe827705f6) (w 0xd4c7e783548aab 0x79c0a481748adf 0x14e60f485388ae3 0x358a17ec6bb05f9))) (q (q (w 0x3da40fd45758cd6 0xb8461641fb8cca 0xc6435f8c1c85c3 0xd1c1c0457784c2) (w 0xd1e0078f010566 0x422bfc5cd0021 0x162e32c8881132a 0xd1a234c46911ed)) (q (w 0x2eb41be801b04b2 0x2d6c5ba80108037 0x232a06cc71301b2 0x13ca2c8c8c10b0e) (w 0x3c2f481eb128a 0x72c190841c89e7 0x7ac20784388643 0x2e0404d81248b33)))) (q (q (q (w 0x10cc15580d1062e 0x3c0f583e3161a 0xf8c1ae84f281a3 0xde2092c00f0bd2) (w 0x54c2b242ab83d6 0xc441a343178a6e 0x1b3c155815b0582 0xebc1e087728557)) (q (w 0xde6012882486bb 0x42279ca3f1c39 0x26b43d3459d8d0e 0x150c2a486e70d42) (w 0x150e0848a3d0212 0x158e2b1905d0021 0x2512159c00f0565 0x3c51b459f801e))) (q (q (w 0x16960078a1c8b43 0x2ba2260c00f0981 0x3c42145a7801e 0x16fe0078bf88b6f) (w 0x2c322f0c00f1849 0x3c61a45e5801e 0x17b60078f008bd3 0x3cfa2f7c00f1241)) (q (w 0x3c7484605801e 0x94e00782528c0f 0x31da304c00f161d 0x3c7c6460d801e) (w 0x13de00784f68c2f 0xbba109c00f0425 0x3c30c42ef801e 0x187e0078c368c33))))))) (q (q (q (q (q (q (w 0xc8a19fc00f067d 0x3c0fc4323801e 0xa9e00782a683f3 0xe7a310c00f1399) (w 0x3c4b3439f801e 0xa4e00782928c57 0x10fa20dc00f0835 0x3c226443f801e)) (q (w 0x1660078058889b 0x4b20d2c00f0349 0x3c0a2412d801e 0x8342f08b88801f) (w 0x12b20a2c71316b6 0x2544a346318c42 0xccc4c989c88c67 0xdc11b860e8c6b))) (q (q (w 0x386404286ab0d7a 0x1b3c2e38d2312c6 0xc743474037829e 0x9641a3867b0cc6) (w 0xf3c0a48095087e 0x22c23e42378d9e 0x10da18ec49d1f22 0x11b409d43478b3e)) (q (w 0x2e842d344378a16 0xd1a0c3c5f1030e 0xb062d081eb0582 0xd1e0ad85ed0035) (w 0x10fe46d80af1011 0x11f614684f50399 0x13d645985b31215 0x16f448b8f950329)))) (q (q (q (w 0x17c4130862c8a17 0x128e2518c868b7b 0x183e0f585a70865 0x257a316c1db1ded) (w 0x88c1d1463f864e 0x107c6458e2c8747 0xb0418885a68c93 0x82c1a842c18b42)) (q (w 0x4d619a81351d06 0x9841c1825b0281 0x104c18d420b8d9a 0xc4638c83a084b7) (w 0xdf205fc593017d 0x2540af431b84be 0xd4407d835482bf 0xb3619982cc81f7))) (q (q (w 0x38cc10a85071c1d 0x16e46e183350266 0x234041808486a3 0xfc43ba8ba886ab) (w 0x11404243a18b72 0x104e1b488bc87e3 0x35ba223c4470021 0xf243b4829b04ae)) (q (w 0xa5c09587870e42 0xaf41b580070f46 0x1dcc1c9801884af 0xe4a00cc36b000e) (w 0x260c5de829785f6 0x35ac1fe8a2b0a7a 0x2e343a7429b83ba 0xe542da893502f6))))) (q (q (q (q (w 0x1c36d8e830802 0x404509802b06d6 0xae19a835301ee 0x93207bc6cd0b79) (w 0x110c485417b82b6 0xbee3658428849b 0x24344cf8075118d 0xe5632386431d36)) (q (w 0x15521e4c42b117d 0x22ca214cd690256 0x2d4293442b8556 0x37bc5d983588a0f) (w 0xf261e488f28a4f 0x23d22aac075104d 0x22e22d0c8fd0aa2 0x9841ad415782ae))) (q (q (w 0x20fc21588c486b7 0x1c6430f442b91da 0x25a426189168b7b 0x130e0d980b5032a) (w 0x20ec13082cd1ae5 0xb6c267860f11ee 0x373447c461f881a 0xebc015464f8c86)) (q (w 0x194e19a8daa8057 0xaac4ad82cd1075 0x1efc3368034859b 0x6543bb8969122e) (w 0x197679d80108cab 0x17ee19a8c850bf5 0x357a331cff31171 0x238a2f3c3b30bce)))) (q (q (q (w 0x347c45846658cd6 0x2002333c8b3115a 0x19a63fe88031a3e 0x4011813d02cd) (w 0xd641a9822b0672 0x305c48240018202 0x11a441f416791ea 0xeb41a944699216)) (q (w 0xf244744337866e 0xf263358552875b 0x156c246853706a9 0x11c436585210b92) (w 0xff414b8a2a8a6f 0x23ac07888f4852f 0x19a207bc66701ee 0x95a07bc0f70126))) (q (q (w 0x4bc2bc88ff1926 0xe943d18125033a 0x17444928a61107e 0x22fc0c988ac8ab7) (w 0x19a604985388ccf 0x19c6462882f11ed 0x242c46281931165 0x23040bd88ae8ce7)) (q (w 0x26346248be08cef 0x169233dcedd0cf3 0x1c4c0288e0d0cea 0x1c5419a855a8d03) (w 0x231403a88f70ce6 0xcea2adc90b1016 0x2e6419c846501be 0xa6c19dc047004a)))))) (q (q (q (q (q (w 0x4240da8ef302d6 0xb7c234829b83ba 0x422adc80b0ab6 0x15e409246838fda) (w 0x230c41e85490e2a 0x4bc12b8097005a 0x4244928a610f46 0x1a162a883350ba2)) (q (w 0x5ac023858906f1 0xde608081d119d2 0x20c43f680790249 0x1a1e0c983290e2a) (w 0x1aa478285a50df5 0x18bc21383cd0d6e 0x1a1c4198ab912ae 0x11c4405868506f2))) (q (q (w 0x1a642eb8c38884f 0x24142a285491a3e 0x95c04b802d1556 0x249453087a3025e) (w 0x22e419a85d10212 0x202c21388cb02f6 0xcec0b5417b8ab6 0xcee0ee81091de6)) (q (w 0x5ee405829b02f5 0x109e2d080751185 0x65c0b2812f0031 0x32460283c9066e) (w 0x152434c85790236 0x109c04b86010a8a 0x4244928a61074a 0x19da064ce870aa2)))) (q (q (q (w 0x32606481978a6e 0x1a429487031c81 0x4242288c3d0a8a 0x32447e8e6f0a42) (w 0x16c44ef40c988e2 0xff451585670492 0x1f3434080108793 0x23d4458883d15c6)) (q (w 0x119406f8fe6884f 0x5940b580471732 0x19a22a2c0970212 0x20ec01c8567942e) (w 0x2bf431e84628b43 0x16845718e6f0e26 0x154421385450396 0xf240ab84711016))) (q (q (w 0x5ec23880c905be 0x1cc2064c80b0ab6 0x3904552821503b6 0x159419e81291de6) (w 0x16c447c8e7b0a52 0xe54365833508e2 0x19144838e9b17fe 0x32640580c90c8e)) (q (w 0x95c04b855111d5 0x174453087a3025e 0x202c3338335124a 0x32447988ed11de) (w 0x1ff20bdc80b0536 0x624210809303b2 0xa5c124821d177a 0x23bc1fe8a2b14c2))))) (q (q (q (q (w 0x1a0422341b5836a 0x1b343898521189a 0x20e40da88ad04c2 0x23b4477880b05be) (w 0x23cc0bd83ad11d2 0x27c2064c0ed0192 0x10aa0bdc981057a 0x231403a88f706f2)) (q (w 0x6d62a5890b1016 0xecc31186ef08d1 0x4240bd9061036a 0x95e084817a836b) (w 0x59c461429b8192 0x2e1c2288bfd1162 0xd6410e822706f2 0x1a1c4534167877e))) (q (q (w 0x1afc2f68c1c844f 0xad411382610632 0x202c0da816708e2 0x1eda0b3c1090a96) (w 0x11642b585970f36 0x2e1c335870b0972 0x3dc34d82251412 0x39ac1a9835903ba)) (q (w 0x202c16f81b51356 0xecc64582990a96 0xa6c06481670212 0x3dc12b815681ef) (w 0x2ff207bc0c9036a 0xd6422888eb043a 0xecc0848b871cd6 0x32414d805f0cce)))) (q (q (q (w 0x3dc3a680f7049a 0x260413d821e8193 0xdac00389070212 0xcd44d6842881ef) (w 0x5aa0abc36b000e 0x59e4c081d104fe 0x37020dac21d0215 0x4a40958e83198a)) (q (w 0x6d448087a31cce 0x2604484835302ce 0x2ed423886cb1912 0x59e0848335135a) (w 0x6d4461807511e9 0x59c0848a611912 0xf2203ac0c901ee 0x32407b807508e2))) (q (q (w 0x3de339807584ae 0x112419c80df09b1 0x1cac3ce8047027a 0x91c6d1816502d6) (w 0x3dc16f846903ba 0x3a6c06488d90212 0xde207bc54b00ea 0x10ea09ec80b0a96)) (q (w 0xc8c06841678a32 0x8742288bfc81a3 0x13cc21285491162 0x59c06842258212) (w 0x2e6c1128579142e 0x20c40848fdb0fea 0x37457040d1914e 0x30ea06ec01118a2)))))))) (q (q (q (q (q (q (w 0x201404f80dd0bf2 0x20cc0ad8a171772 0x64c0848fdb0fee 0x17aa04fc13d01a2) (w 0x2eac2908f5b0156 0x22bc11287170af2 0x2302055c109114e 0x27c055819310e2)) (q (w 0x1c1c25a84da813f 0x9f43d589970d46 0xce423280df1c3a 0x5940b58047031a) (w 0x91c3ce845d1b46 0x2d9c2c540ab83ba 0x42405540d18d8a 0x202c2a58e9b01bb))) (q (q (w 0x1d407b80c9013e 0x1fd474e84e4827b 0x20c408485211aaa 0x32c2f54167915e) (w 0x1c4c4ba81af1712 0x20ec3f5852303c6 0x424484240cb88e2 0x13cc31a85790b62)) (q (w 0xfac2a884271c3a 0x32c238815b100a 0xb7c0b382fb1aaa 0x424405854b1d36) (w 0x32407b809f027a 0x64c461407580ea 0xdb4482409f9162 0x4245308c89043e)))) (q (q (q (w 0x3e42065c90d11ca 0x13cc2128905043a 0x31c2d381ab0af2 0x6fc739801101a6) (w 0x5540bf83490b9a 0x10340be8c23010a 0x2f045f1810908e2 0x22e4100832f0a4a)) (q (w 0x3f6c42288070196 0x42406588e506f2 0x23f2063c8cb0a96 0x32c45c80c7021a) (w 0x1d446580c91216 0x1f2c0be8084818f 0x23f4403852315ca 0x42406380ab1aaa))) (q (q (w 0x242c23880cb1172 0x32403a88e5121a 0x1794542859e80eb 0x23ac3fe83890be2) (w 0x3f6c1d28fcd043a 0x249453085d11912 0x2ed445f83ad0212 0x23bc46680c902ae)) (q (w 0x2ae03a824d00be 0x2ac03a805f0ccd 0x233447780dc8157 0x1a042e28010818f) (w 0x148c101858d1e76 0x168c0848d550ffa 0xb7c41c80c711d2 0x23bc46680c90156))))) (q (q (q (q (w 0x2ae03a824d00be 0x1d605580750e99 0x4cc55282431b11 0x4ac5558df48157) (w 0x74419b817b025e 0xdac003810119d2 0x844330859e818f 0xf8c0f585990872)) (q (w 0x286a064c7150652 0x32e2b785530c3a 0x31c084892502f6 0x31e03a83350f2e) (w 0x24941d2819d11c1 0x31e03a80c7118e 0x64c744819d1be5 0x285c06940dd8c2a))) (q (q (w 0x76c2b387f681ef 0x115c1d28f708203 0x1b1432c835300f6 0x11c31b8e03059e) (w 0x404779816b004a 0x4241bc80dd1066 0x31c03a880b0c2a 0x17440648838818f)) (q (w 0x22fc47788cd0c2a 0x3b403a80c70cce 0x17ea063c0750c72 0x35a42f3841f074e) (w 0xdac003853d07fa 0x17843e140c99556 0x352c7c886bd0022 0x374118834681bb)))) (q (q (q (w 0x4f6405833a8203 0x3260ee8a870191 0x31c06480ed0279 0xe9c32940c780ea) (w 0x32141b580070766 0xfdc32940c9866a 0x108c20f8a13056e 0x1c0ee82870192)) (q (w 0x32619a8c8506d6 0x1d209ec0ed11dd 0x2aaa063c0c70c72 0x18dc115802d1ec2) (w 0x42419b87730ec6 0x23d2016ca61124a 0x1ef40dd8721012e 0x15ac2e08e87028a))) (q (q (w 0x19b41c48e83089a 0x154c7e6812f0256 0xe9410e802d0f46 0x2494530817b0f2e) (w 0xb6084854b066a 0x4241678f4f14f9 0x2c8c7758572812f 0x1b1432c84570d6e)) (q (w 0x42431b809f1d0e 0x112406f842c813f 0x1d843b2871d0f3a 0x27a04bc109012e) (w 0xe5447c402d805a 0xeb2016c54b005a 0xb204fc1990076 0xb631c809f1016)))))) (q (q (q (q (q (w 0x25a04fc3150c0d 0x5940b58025008e 0x6bc2f540978212 0x168438985211756) (w 0x14f416f80970396 0x31c016854b0212 0x36e206fc0750c6e 0x237422a8713013e)) (q (w 0x37c0cc80db01d2 0x1d4063802d0c6e 0xb603a880b0c72 0xde204fcbc10109) (w 0x1e5c06540c78ba2 0x42419a892502f6 0x243403a8221018e 0x25a065c02d11ca))) (q (q (w 0x32c45c83210c6e 0x31c422874d1196 0x239448680750442 0x32419d40c7805a) (w 0xb448688e5018e 0x1d431c80750442 0x232c417874c818f 0x172400e40c991fa)) (q (w 0x18dc04b81d9100e 0x239406482df108a 0x763a688fd121a 0x72064cd670ac5) (w 0xb403a80c70c72 0xcbc132809e803b 0x124552402d83ea 0x2d400c8507171a)))) (q (q (q (w 0xe5a00cc9f106ba 0xbc3d340498c82 0xe5c276854909f6 0x42400e81b30b0e) (w 0x1d605a83e4805f 0x592063c3550515 0x1c55580cb971a 0x149401640df86d6)) (q (w 0xd742be89f6805b 0x4146e887230936 0x245c313835100ea 0x133c2dc82bb1b86) (w 0x6046878e4d0c9e 0x36a203ac5d30da6 0x46c00c4105885e 0x4ae0d986d30033))) (q (q (w 0x620abc63d0c19 0x660d986d31556 0x9c5cc83391c85 0x11c00c8097004a) (w 0x1b4c405816502d6 0x2b140634019803a 0x960e181c702fe 0x1f543a187670001)) (q (w 0x23b2000c6570fa2 0x13a445f40278ce2 0x19da0b3c8e9018f 0xba44af85b11a16) (w 0x12f42bc858310a6 0x35e44fc89f70986 0x59c013880b0786 0x304271896082f7))))) (q (q (q (w 0xc341758e2708de 0xa43ae877b03ca 0x4ac3bb87270046 0x202c4f889810236) (w 0x5ec05a81b30da6 0x9c0b381970396 0x424017801d0032 0x165431b80008033)) (q (w 0xf0c24a89f713f2 0xd5422540018366 0x940948153154a 0xe74460883b0652) (w 0x7941fa85b10176 0x37c429895f0396 0x163c269866d0eba 0x1dcc10e85790b02))) (q (q (w 0x26041758fa50eee 0x2d40d983350f2e 0x8e0b3880b0002 0x9646082cd115d) (w 0x20cc45387cd1191 0x148466a85e30e32 0x18dc04b81cb004a 0x1954337895f0b62)) (w 0x2d440580010046 0x6408481670366 0xc02f003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,45943092242444290946826265),(1,144296839413377544999590810598962333286424),(2,123709420666904),(3,1491011),(4,548888),(5,387343656505745429),(6,100609676443681),(7,74355911599816155940028456),(8,14631420108),(9,8117414157133615882292),(10,563003284164976669),(11,9445800442560465469600),(13,76473634920138340954193960),(14,83571205644313),(16,96768164429864),(21,4612122900030527283225),(22,106113409368209),(23,83569393704985),(24,7674764365205163180177),(26,12913153249393488019476),(27,69219305176158421170462760),(28,1008889889078911009),(29,1843287),(30,73752924623179625616556165),(33,2474706541639984282934696663859250),(36,563008783803392025),(37,309517050119137544431699681305),(38,14508290530588405591506951),(39,123155570753623),(40,139103322087612),(42,68723168157741),(43,104465886683271),(44,6862981519123384008744),(45,37782843009592837372649489),(46,68727664812092),(47,2072663),(48,12953509940),(49,127008962781399),(50,8486398590298805567528),(51,1040449721154461736),(56,22541666271237),(58,4612149942521159917593),(59,138550747381884),(60,9335047910076594757686),(61,8707894577686668263444),(63,84121834545192),(65,9195020328),(66,9798992004),(68,84121834528808),(70,9195003944),(71,84122371432488),(73,9731907624),(74,10268778536),(76,91270472212520),(78,8265105201110352314420),(79,62870636594536924688031878),(80,127008962355252),(81,1040432131048800296),(82,2535563670040953260794049395326994),(83,745559),(84,689131016330182780),(85,3209981195944777162772),(87,292764215905853460),(90,68723436593172),(91,68726389719127),(92,12953264180),(94,2150175605558518035345051746508817),(95,562987341179166749),(99,123709420126272),(100,74357239941050192278823062),(101,119988322814685248619708420),(102,633901773121809521683376537640),(103,139102583783488),(104,9335092958719467028637),(105,8043717261627418091656),(107,4612145441119079424022),(108,1139534415682830551),(109,139103523487844),(110,9335083945472898293924),(112,1031424929914322984),(115,127008962437172),(116,1139536614907363414),(117,9335083923479846879284),(118,1015895),(119,125909249400884),(120,127008694263944),(122,2150098845719558013830939430526982),(123,76472491127422480460947592),(125,262463237560104336745761579014),(127,15089733920108537126920),(128,76473634920153736264736808),(130,68725651185709),(131,3172948079714691497988),(133,139103724937380),(134,15101075639),(137,8117504253867792375965),(139,84122639949876),(140,86321663205428),(141,67073900716079),(142,86321931657268),(143,84122639835188),(144,86321663090740),(145,36876001070938071840948256),(146,1153060607593291933),(147,85771907293237),(150,9076667382909312073768),(152,37783027499547723777294380),(154,2150168177010813150064239018582039),(155,47834259382294),(156,122105418783585388707782694),(157,114362498097192),(158,14362312811),(159,84122774061188),(160,9076622334266440745000),(162,139103322169520),(165,68726389481519),(168,945856537599049875),(170,999917328065290387),(171,8523409194030393385158),(174,968374534258720808),(175,123707340300328),(183,8707894630470675824692),(187,1013396238089224232),(194,8080498149338322731155),(195,8523427192483634978969),(196,91270472073256),(197,120960977658043),(200,170161456337580553629936260949207782064160),(201,16980123831),(202,32038895686787773938122796),(204,139103255052384),(205,139103724937412),(206,139103590424764),(207,60479314100286),(209,1139534415145410646),(210,1153060608331784385),(211,100615448461398),(212,1108012517094187048),(214,170161456337580558466008478801594526564384),(215,1139534415615680718),(216,77379960354481335420166184),(217,68723033874452),(218,139103724937253),(219,864776898751209525),(220,5838708761),(221,1153060608197230756),(222,4095528497023379931177),(224,122609976574048),(226,8191340761509778399374),(228,855768601663225951),(230,96768030212136),(251,1031441968183803928),(252,15101075508),(253,9335151505514958528700),(259,8486533721929878282293),(261,8523220004908327936040),(262,139103322087600),(263,139101979811997),(265,139103590424753),(266,238718269719232517),(267,1062975419294580776),(268,126458938441830),(269,74357461333504272507281448),(271,262463237633904821090837110809),(272,6510272537),(276,860288144343277592),(278,95118829191208),(279,1031427681042202664),(281,90718635196456),(282,125905154768936),(283,69521167664654307369885736),(284,4612145421877625937973),(285,125905692565556),(286,1031448024155627666),(287,125905155432500),(288,774709854475821097),(290,1098981673440272436),(293,309517048606315360509791363093),(294,126458199507046),(296,17613569171887772042394912835011551239),(297,1153060607593136180),(300,100617059360808),(301,554661821883496294699137900680),(302,127005338427432),(303,100616522227752),(304,127005875298344),(305,127004801294376),(307,1139511322648936488),(308,8412152194057900466201),(309,123159664861280),(310,819750800901324841),(311,69521425950584441463431209),(312,6510272544),(313,1035927981531652230),(314,477437092348272665),(315,2398355985748178935849),(322,8302030241950000717958),(324,97317853143080),(325,792724804889280552),(326,96768164659240),(327,2150158271677774314969489882955825),(328,106114013265960),(329,1031410636598706216),(330,124807187431476),(331,2150187977402275921291882105503784),(334,17614238550832464373883362628059103261),(335,123709420994624),(336,1806001728584532012),(337,138548934877277),(339,139103590424628),(340,53332622893088),(341,968380035038945320),(342,391835709247488007),(343,1153060607593242676),(344,16980123801),(345,12483674284),(351,126459139260440),(352,140750441652264),(355,797227852612673577),(356,8187994189),(357,309517048753889308151665393689),(360,108312969576589),(361,73752924623199415415775273),(362,125908712226949),(363,1013427574372540469),(364,623993417067295968429570400392),(366,76471310283577087125323800),(368,4095636594410358448172),(369,17614360195764928077464281604348329988),(371,1216014784571498502),(373,563000534647611412),(374,123709756547225),(375,12819341489),(380,563009331411722260),(381,135804115271734),(382,1139540462862303411),(385,35737282355232),(387,562985690569449504),(392,123708011388968),(393,126459139850336),(394,11879702568),(395,1108007568553853075),(396,1040455772025577512),(397,855784544581771304),(398,8486533710931271524393),(399,4021840609816753848364),(402,1153060607929016477),(403,33551455035463848864268334),(404,12953460776),(405,11879456808),(406,262463238002880242657853120534),(408,32946918338680239438708780),(415,8302003221452083880068),(416,12282388532),(417,12550823988),(418,12013690932),(421,477434892653895701),(422,71939794170730649237241908),(426,9799016488),(427,414364154623983636),(429,1040432125746798632),(431,103365100077108),(432,1098981675118133300),(433,1098981675118002228),(434,1098976176620339252),(435,9002857882567748780084),(436,68723839303727),(439,3800475183379724541977),(440,1013410532009648168),(443,87971199107093),(445,1040457422433624104),(446,104465886920854),(450,95118292983860),(451,139102583488540),(453,7382474811),(454,1135007168904003638),(456,117659958771766),(457,262474118076930293647676858374),(460,1013431426018943109),(461,563006584579088466),(462,123709823836320),(463,9335047911177784369204),(464,3800466176180469571606),(465,2535489386989430311594503245701140),(472,68725651234845),(477,9076798001593970188423),(483,1031393040654671925),(485,604171565400204018956835913756),(486,127008022847654),(487,14430101657),(488,633893309866241387797308178456),(489,8449315932274064138292),(490,139100906020916),(491,436896996973027348),(492,95116883034152),(493,106115556941876),(494,563000535318700052),(495,968374536339898420),(496,55011880739619910873260086),(499,8449347436027421630516),(500,139100905775156),(502,936844940499099784),(503,139102583390224),(504,9798975495),(505,9298167919532173131801),(509,122105418783585388170838045),(514,9076766458802043297844),(515,1098968479300739124),(516,5903647235703032545334),(517,6510272580),(520,105015642824869),(521,20771337532985030035273861553694343174),(522,96768029425673),(525,58337423097466038848299161),(526,9297843639466133823521),(536,5903647235703032545366),(539,118211392774184),(542,68723168157725),(543,5756068733878559744024),(544,32040223973969267557703684),(545,139103657705574),(546,3911083585281550499844),(548,14942277067156016381956),(550,12483698728),(551,1040432125545472040),(554,123709420699676),(560,689131016531509288),(563,1031414483010682940),(564,1035896090862026780),(565,96218274398248),(571,319785263914213397),(572,8449401510561984184360),(573,68725986779189),(574,8486322025807276703784),(575,1153035862205653084),(577,76473007564137370592018456),(578,1040437629076701224),(579,106113879121960),(581,1040449723704746024),(584,37783433318921693152600146),(585,138546787024920),(588,8191340761509577040022),(589,15053020595190753755202),(590,15369609352),(591,8265123247951837200480),(592,846760851511083048),(593,91300921871206619983361405282044152583069686500106244),(594,8486322019207656554536),(595,1182071540035946371522012016151148707524739112),(596,68725986828341),(597,123159664394264),(598,125359158329542),(599,127005338173480),(607,6510272532),(608,106115557081140),(609,309517050118988907501182107668),(611,302088200699207099989463777324),(612,135255434215631),(613,309517049750004482032439181316),(614,64985371294581600253558837),(615,68725987008559),(616,604181237028121879175312220212),(618,95118897217576),(619,74357940935341591244529716),(621,11953940564811603673092),(622,1008906928287809577),(623,819690320177823768),(627,9076766462650870865972),(628,123709421002838),(629,32038858784290777862602780),(632,131407076245681),(634,76170812957706756037189673),(635,116008745582729),(636,932349587209011350),(638,824242854582845526),(642,32039928785531688605392916),(643,170158797070188605132299327490936994332676),(644,1008892088639037473),(645,309517049713264126168895242284),(646,932341890627543176),(648,37783433318904098818736172),(649,968387731620339857),(650,626471413061252992506589331481),(653,68727664771117),(654,1026875694917255192),(655,122407318197095717618630660),(659,17614299333679325161672000255096422404),(664,118207634522244),(667,127008694263848),(668,981871040161447976),(669,1031424930250530868),(670,7181353025),(671,3394588253219063242776),(673,37782621626132209349238809),(675,1031421083302035496),(678,126456051449897),(679,3173132744893948788760),(682,1013416029232005144),(683,35738087759892),(684,1013429777288773836),(686,122060220711062),(689,1108009217821343894),(692,779210707002597512),(694,139101174472756),(696,118208037331080),(698,127008022773871),(699,8523364144838100836392),(703,122609976590540),(712,1135030264285339712),(718,1108003719659225238),(719,12953575596),(722,139100905914525),(724,633901773675279406684966453404),(725,138553499295900),(726,127008694263961),(727,53332622712861),(729,562985691240636457),(731,139100905914420),(734,15101075613),(735,139101174464657),(741,2535563660369472862852026797801476),(744,3911146629077854822425),(752,119861197504711),(755,35737819324461),(756,76473561164703735578198173),(758,12819292332),(759,783716505653289012),(761,15436906723),(763,18112881605794427857000338027270307860),(766,3800466180030908055591),(767,391851654649405462),(770,67102135280663800793243798),(772,76473081477279882985767057),(775,869299193499730077),(776,1013431975707672733),(777,2150098845114873774626535595196422),(779,140751448563901),(780,12483698833),(783,304925072098675924503396984633811309756441),(784,1139534415615680711),(787,563017030140936269),(788,1107989974219931700),(789,118210855846020),(790,436862909226819591),(791,130857387475110),(792,9335079445721964536016),(793,118210453250088),(799,309515840898138494478649409582),(804,122105418783588136345870353),(805,8389255239),(806,68725315878991),(807,123153691795543),(814,9335065932174101938336),(817,117659959001142),(818,1153047413789401199),(820,119857304707112),(824,1035946118641090624),(828,551275048650481044679292043185132522438673),(829,9683530055973641664619564531065200861235476955153),(830,30831076793430702073430092),(831,123709957873817),(833,1153048512831258800),(843,554002134573023268),(847,16980549684),(867,16443547700),(886,563003283762241589),(887,436884902009765913),(888,1157564209300668468),(893,9335178535360335151292),(898,1098981675453677620),(911,8191210140627708854419),(913,1787965337157812228),(914,68725987008544),(915,1751958533056086060),(916,1823994134176776196),(926,3350799),(928,309517050119137546082376630348),(932,463906499438485545),(933,1153060608666992819),(934,16913186940),(937,1139511321575858228),(938,37782326352131738525089820),(941,1008892088639291413),(950,30830818381368988665061396),(951,1769972931565568044),(953,1783483730447679532),(955,1819512527466643500),(960,563017030409355284),(964,103363288014900),(970,274849892430330135542183084076),(971,56628540227631),(974,3318085),(975,3252551),(979,490947339595644932),(980,14610298737421724516418),(983,127008023134361),(984,32039854998555396720312336),(986,7896071240446439505981),(988,32040260898990305996644372),(991,3318111),(998,123709488226487),(1001,1026944425064693846),(1003,135254830145683),(1017,968379483135443008),(1021,1153060604707446836),(1029,548917),(1035,1098981675117879348),(1044,5839020087),(1047,15101255873),(1061,1153060608197230779),(1065,309517049897745089800708833342),(1068,124807187562548),(1069,124805576818740),(1070,7084373967159050666048),(1073,436899747228819481),(1075,118208037281844),(1080,127008694263991),(1081,140753462198417),(1082,9076766473646993301527),(1084,1139516820879081524),(1088,134155922612429),(1094,8389353532),(1096,118210453495860),(1097,869298640253255708),(1099,1099005318040944749),(1101,1031422181739896884),(1102,1153060607525888052),(1104,604171564736004140367616573464),(1105,563017030409134125),(1115,1139514613868953628),(1124,8302030241949530955840),(1127,125909181988997),(1133,85772107948053),(1135,5608481308422950846488),(1159,68726725025851),(1162,135802303709236),(1163,8389378110),(1164,6308945942),(1165,8255144004),(1166,8389435469),(1169,1139500876215558196),(1170,32989040255001),(1172,131401304367238),(1175,1098981673708707892),(1177,1040379346839592985),(1180,84122774044758),(1182,1040379347040919577),(1184,139098758209588),(1185,20771337597365468528672609921581719598),(1187,118210453250184),(1188,262472306053458114634320543810),(1189,140752589668572),(1190,6308945990),(1191,125909249073204),(1194,74357940741594985764429832),(1195,68311392817365298125914152),(1198,127008023134358),(1199,8389509214),(1204,8389509182),(1208,68725785501751),(1209,1040383196808011798),(1211,1035913686403563541),(1215,7895895596213285339188),(1217,35737819283488),(1218,32989040255005),(1220,30240126869509),(1221,1153060608197492924),(1222,262470492037476332793191841836),(1223,4026966021),(1224,262472306053440095837630251028),(1226,9335151509363181977757),(1227,436884902143983641),(1231,67077591801911),(1232,13758939272),(1238,238718270792998917),(1242,1134990675491397656),(1244,725165861937872960),(1246,5839028244),(1247,1031448024155627655),(1248,123709488152729),(1249,6510305342),(1250,139104194699489),(1256,8043748802220321210432),(1257,2515281253788209550963344176021526),(1259,1071980420332527792),(1261,9445746390018014355616),(1265,53332152950839),(1266,963876431518736470),(1270,1098968478964416563),(1271,35738154885152),(1272,32989040254996),(1273,68725986730013),(1274,720660063086346385),(1275,8389361724),(1276,8389492796),(1279,35737819299878),(1280,87971467567237),(1284,50581561843732),(1289,32989040255012),(1291,139102919516317),(1293,34088551882790),(1296,1040384846075510839),(1297,138004212793406),(1300,8389492828),(1301,35737819324454),(1304,53331817308189),(1309,73752924623181822760534108),(1316,436871705521209361),(1318,4501464972829403914284),(1325,130307430416582),(1327,436884901674164241),(1328,30240126828569),(1340,53330877587476),(1344,51681409032230),(1347,436896996973273113),(1348,864776896871931929),(1352,6510272582),(1353,53332622442525),(1355,127008022667411),(1358,247720521641435143),(1361,819740900598718518),(1362,30240126844950),(1364,53332488675360),(1372,8523260544995784310824),(1373,97311141625911),(1374,1035912037001904144),(1376,86321931665556),(1378,113260906021007),(1380,436884902009708561),(1385,8389042205),(1387,819740904289386517),(1388,68725315444756),(1391,68724979900436),(1392,932333093527847048),(1393,127008694296791),(1401,8389099549),(1410,1153045214095073440),(1411,75566055071188231870718099),(1413,68725987065888),(1416,720662262310944901),(1418,292768064666312729),(1427,6107619350),(1431,1787965339506745350),(1432,140753462108336),(1434,127008962699430),(1452,435805372385088021483240956039),(1453,1153060607929049303),(1455,134155788370125),(1459,127008962699471),(1461,9298194926832661831741),(1466,1153045214430683343),(1467,51682885427219),(1470,515041091276020755919761637440),(1473,68723839295520),(1475,37387422310420),(1478,14647012062339038109700),(1479,869298093987987519),(1480,118210050556051),(1483,14905446628855839596585),(1486,2287643990609495269397),(1490,34088551653395),(1493,9445746393866840514580),(1496,6510305312),(1498,30240126918697),(1499,307041168527758110209454997532),(1500,88514981232656),(1502,3691388975),(1503,391843407506776071),(1505,981902380337037398),(1506,14899929223),(1507,68725986951200),(1515,15101100168),(1516,6308634671),(1517,1099008066954502340),(1518,127008492937426),(1520,436900846203306001),(1522,2150098845719594947859730302967830),(1524,68725651284027),(1525,22542136057861),(1530,2150158270771006118223683948429316),(1533,125357614342280),(1537,6308765755),(1540,67076719501344),(1550,968378385771675814),(1551,67076719501374),(1555,15436906537),(1558,4095636594410358423596),(1565,125357210992681),(1571,968379483134885942),(1572,14942340134597927993410),(1573,14610298741271156064322),(1578,53331481591825),(1584,1135007168165814326),(1587,127008492937366),(1589,125357614235780),(1592,13960265861),(1593,125358285881542),(1597,68724979900441),(1606,1008906931979452512),(1609,55531511422981),(1611,4219246330294658346999938901147780),(1612,8389492827),(1614,140752589545632),(1619,562985691710201881),(1629,6174449683),(1630,87971199090823),(1633,68725785714714),(1640,140753327890608),(1642,140752589668512),(1643,15053020599040051101762),(1649,47833453633555),(1651,8389402691),(1659,7084369465202650300469),(1660,118211258417287),(1661,436884902009823261),(1662,436884901674262557),(1663,15101255815),(1676,67074706038837),(1679,130857387729111),(1680,105007723020320),(1683,35737819324445),(1686,2150158270771006118240176891420676),(1694,1013428127551135879),(1696,127008023093384),(1698,14430101639),(1699,125909182128261),(1701,139103590695076),(1704,563003285574262839),(1708,51681207705638),(1713,130857387614374),(1715,1013431975909367965),(1719,33539064520742),(1721,1040435979809603750),(1726,9335178535360133562461),(1728,5756068777312087449624),(1729,15033098307),(1730,5839044630),(1731,436884902144081949),(1732,391843405828882440),(1733,1040435979809603719),(1737,4095641094161963606038),(1742,981897982155882520),(1747,104465886920857),(1751,391858251249393671),(1752,14631444613),(1753,292758717542432797),(1756,139103590686896),(1763,262474119405294048980687765580),(1766,68726859505751),(1769,47832447107091),(1770,68727664689229),(1773,127008761110663),(1774,91815529660471),(1776,563017029805154349),(1778,60477502054422),(1780,125357211312192),(1782,262472003526792244406432153644),(1785,126459139506230),(1787,138553902006396),(1793,126459139588160),(1800,9335047910074916995096),(1803,56628540252207),(1812,1648378493358686257),(1814,1819512527936544812),(1815,391847256133115929),(1823,463904850171043881),(1831,47833453879321),(1834,2150183033198790699673190064619524),(1840,53330676457501),(1842,105561505751093),(1843,307041168638452088749129302044),(1854,16912310364),(1857,6308716599),(1859,141304223498304),(1863,139103590449316),(1869,7181353014),(1870,1157564204669730870),(1872,98530332310453589293457414),(1874,1108003718585311410),(1880,981897982156128310),(1882,1035947774888738918),(1888,106113677393948),(1893,1139536613564719249),(1895,1139536614907412644),(1911,88520954478620),(1925,65965089389670053909351535265074847765),(1938,869294794445946934),(1939,4612145421877625995317),(1940,1139530566855147724),(1942,1842008533156143110),(1943,126458199195689),(1952,141302344679488),(1966,53332152868889),(1969,67102467358088673363148942),(1978,869299194305052825),(1989,563017027993190445),(1992,15369609380),(1993,1008892086827352157),(1994,8389378095),(1995,127004733988935),(1997,562985691240595485),(2004,702645111263600673),(2005,8191322748762079862938),(2009,9445759910163349291184),(2027,819740897712709653),(2029,436871705521192977),(2032,15503843494),(2036,1035913683047718933),(2040,4058720596511609569328),(2041,139102583701558),(2043,125359358738473),(2052,125354526449688),(2060,126454038077464),(2074,262472608284849956900842233900),(2075,7382458423),(2078,125356539822121),(2084,1823994134646661126),(2094,1108009218089869462),(2097,138553901154345),(2099,68725986926624),(2100,140751247114413),(2107,9445795941709147390145),(2120,9335092953771664892092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2670500 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230445783290c3d 0x1c647928cd48033 0x16c400c829f021a 0x1db42a584c31f2a) (w 0x4017801d0212 0x100410a84a28033 0x4cc1b78e1700aa 0x1b4c19a88291c5e)) (q (w 0x37b416d860e8047 0x14ac164883b0736 0x22bc194840d0372 0x2d436988d11182) (w 0x42401d80230366 0xbc00e80010032 0x231c41788ee8003 0x447c803b0033))) (q (q (w 0xca44eb4001805e 0x231429b88be8047 0x1a541028016804b 0x43419487191062) (w 0x11c47d940178a42 0x1a843268a4c804f 0x4240d983531bda 0x39944688f2707f2)) (q (w 0x12f41b486d3082e 0xec1db89f713f2 0xa600e802f0002 0x155c0d98637063d) (w 0x27dc4fc84bd0296 0x40148109076e 0xda42934029803a 0xbe45c383590c06)))) (q (q (q (w 0x24944c781b31d36 0xa400e8001076e 0xda41d140018212 0xf742c781b306b2) (w 0x1e9a014c3b70212 0x27e44c78b870446 0xbe08481b306b2 0x6dc62385c90191)) (q (w 0x25e290810d0d9e 0x25c45385bd1061 0x31c569802f003a 0xbe00e80010052) (w 0x25e2838279043d 0x262408d8a610032 0x42440581b3005e 0x7400080290da6))) (q (q (w 0xbe04b8a608033 0x4240d98989176a 0x1b4c68c802e812f 0xcd44d68055176a) (w 0x145c22d8112805f 0x181426981830022 0x257c2d889491f56 0x214c0ca82db05d2)) (q (w 0x150c2bc85810b1e 0x6cc014815b1d36 0x2b4c7608109016a 0x20ec31d88f50c76) (w 0x22bc0148ad31182 0x150a014c80b11d2 0x30608485870366 0x71c0aa802d1251))))) (q (q (q (q (w 0x376c335895f0b62 0x56c23885f11a3e 0x302064c40d03d6 0x7400080290c76) (w 0x23e404b40298032 0x3c2c01740979016 0x25c01580490ee6 0xa44058bb500aa)) (q (w 0x6600e80190002 0x230a014c3b70825 0x6cc014402b821a 0xec00c4029855a) (w 0x323438f8084805f 0xccc2d8801f1b16 0x10c6e3844111ee 0x20ec76086390c9a))) (q (q (w 0x6e429589bd0592 0x1b4c45788c1081a 0xa40d980b50a16 0x130a00fc0ab0c9e) (w 0x18ec00f84cf00ea 0x42432780ab0052 0x7400c802f1b06 0x3e442b140018002)) (q (w 0x87440f815b0d9e 0x2fc1ac86011026 0x205440488db087a 0x14c200cc001105e) (w 0x166c2f0855d18e2 0x640f68d67073a 0x6629085c919fe 0x1c641028b0507a1)))) (q (q (q (w 0xedc1e188151012 0x6600085210032 0x6440e86d300b9 0x14043ca401d8002) (w 0x17644af8cc303c2 0x1ddc0048c490bb6 0x4200fc7270eae 0x2d9c59a8ac5038a)) (q (w 0x95402986248053 0x2ec014882105c6 0x1a740f085b10e12 0x37548338627103e) (w 0x5e400f84b1123a 0xa841fa87570ea2 0x46c29f84cb0e4e 0x204c175811101fa))) (q (q (w 0x208c00481eb0556 0x20541d783c10da6 0x26d41e18809076e 0x6440e801d0dc6) (w 0x204a00cc0011036 0x3644f881af0f9a 0x1c4c19285c911b6 0x144008401d8002)) (q (w 0x2d6c2d185a516ea 0xed400e401f8e26 0x205418a801f1012 0x44138555028a) (w 0x236c2c48a08803b 0xa640e801f9012 0x11c42bb402f8002 0x12400d82be8093)))))) (q (q (q (q (q (w 0x107c26686cf07ea 0x19a401c89ef1026 0x2074413802f142e 0x440d8019003a) (w 0x6400e80288037 0x1c5416080011036 0x64413801b102a 0xa74518401b8002)) (q (w 0x16242ef85010a06 0x242df87e91b02 0xefc00e881d1046 0x20540c98813074a) (w 0x209c00d8809076a 0xa6000881b0032 0x1adc3548e110df5 0x98418c8fe11ac6))) (q (q (w 0x415f402f88e2 0x204c367802f0202 0x19ea017c001142e 0x14fc2108585060a) (w 0xe45d8802f07fa 0x208c00483b3074e 0x19a43f4801b074a 0x20744138029142e)) (q (w 0x440d8019003a 0x15e41fa853e803b 0x7ac09288130872 0x205419481930e2a) (w 0xa400d83a5003a 0x660008019104e 0x55a00dc001003d 0x762e48ae308e2)))) (q (q (q (w 0x1b1470881fb0021 0x642a58004803f 0x2a42014c001103a 0x1547418c2d0c96) (w 0x133c6e6835b1026 0x209c30a80290b72 0xbe000801900be 0x16e4024c0b701d9)) (q (w 0xa4000802f1042 0x18c80c40198032 0x400c863b103e 0xbe3e684f08053) (w 0xa600080291039 0x14e00090090031 0x440e80290009 0x144c70886088053))) (q (q (w 0x2b241ac87e901e6 0x1d601480190002 0x1af484884c91c21 0x2ae31c8018812f) (w 0x2a944c48045020d 0x19d4124881304da 0x208468f8b350192 0x202440a8cbb0156)) (q (w 0x14c4f983c70b0e 0x440d80190052 0x3441d280748157 0x202450b80dd043a) (w 0x406400080291cc2 0x640298193102a 0x405588271036 0x20841d280d080eb))))) (q (q (q (q (w 0x10fc1fe874904ee 0x6a05ac0010032 0x20540ce83a507c6 0x209c03a8813016a) (w 0xa440d80530156 0x375433e40018002 0x16e436986390c9a 0x407680a70a56)) (q (w 0x2f5a000c0290032 0x50413584fd0082 0x98404a848b0132 0x2fa00cc0010d9a) (w 0x2f5c4ab883f08a2 0x17cc1b88311012a 0xdac000801911ee 0x82c6a384fc8037))) (q (q (w 0x4366821b04d6 0x417410380108053 0x23b40a780370d9e 0x400d802911ee) (w 0x158c32f81b08037 0x1b3c3e687130a42 0x93448588f7029e 0x6600d80010032)) (q (w 0x22b400dc239018d 0x40b0800904d6 0x20ec4dc8a008053 0x31ac4578ad30472) (w 0x24014847101e2 0x64000809502c2 0x9ac0d188f28053 0x14d40e08bdc806f)))) (q (q (q (w 0x11c407889a1093e 0x404a8029006e 0x58400482388053 0x349c23440418002) (w 0x22cc18888c50082 0x64000802911ee 0x22b400d80368053 0x584004837b04d6)) (q (w 0x6e01480190002 0x2ba029c285160d 0x1abc029883f1fd2 0x50c00885630b86) (w 0x10dc24e848d118a 0x148418889bf047a 0x23b44598001012a 0x64014801b11ee))) (q (q (w 0x6e04a80f08033 0x14410683a51575 0xfd41308da68053 0x2411c8f27115a) (w 0x1d6476800102c2 0xe44055c1470415 0x2be00c80010a96 0x152c020805f0e99)) (q (w 0xc4414f40418032 0x13c2a580af0082 0x2020c0190002 0x10410c40af83e6) (w 0x400c854b009e 0x29c16487408033 0x1b4c11c88bf0a56 0x399400081610012))))))) (q (q (q (q (q (q (w 0xc041728ff08083 0x8742ab828b052e 0x9242a7800b0a7e 0xff42f389ff1442) (w 0x1043a6813d019e 0x640008161012a 0x1eba005c3350c2a 0x26846398db10a6a)) (q (w 0x11c41bd809518d6 0x2e0058001009f 0x373474181311299 0x46c02a80190b72) (w 0xfd47ba40b58da6 0x9245098a1b074a 0xca40e68021043a 0x30600080950002))) (q (q (w 0x12a4453400b8016 0x642dc800b089e 0x1d445f40c98c2a 0x198a03ac6150192) (w 0x2c00080750156 0x404a848480eb 0x12fc23b89188157 0x64064ca910b72)) (q (w 0x22b200cc00b0c2a 0x2c03a80190156 0x5241e7859c8033 0x2ae23889a100eb) (w 0x2c00c82fb012a 0x2312005c0010c2a 0x58400488b30472 0x16e402480198002)))) (q (q (q (w 0xec13540498016 0x3562024c0010092 0xff42dc80d98bfa 0x2f5c4ed813a81bb) (w 0x66405787130a42 0x93433180cf01ba 0x25400580490e9a 0x2d445940498002)) (q (w 0x2be2dc80b70016 0x4057831104d5 0xac43a640af8092 0x1260008049015e) (w 0x322057c3c306ad 0x9aa05ac04906d6 0x402480b502be 0x62420880208093))) (q (q (w 0x1604429402186fa 0x2437580b58b1e 0x40b084a90da6 0x12447783fd076e) (w 0x14fc1948b8e816f 0x27940fe805d074a 0x2dc06388bf04d6 0x40b0843d1072)) (q (w 0x20e205bc0490da6 0x22b40008ad306e2 0xedc02e88e9016e 0x2ba063c0490da6) (w 0x87420d8839021e 0xa440e6854704b2 0x25431b88eb0652 0x22b406388bf13ca))))) (q (q (q (q (w 0x1244768001016e 0x18dc00140af8016 0x23bc00081610f2e 0x1241fe833511da) (w 0x45405440b78016 0x840b68b1104be 0x39841c3814703ce 0x1d340248037012a)) (q (w 0x405780b70cc6 0x1d3406080ce8043 0x198a024c021015e 0x8406780490326) (w 0x18aa010c0af0e9a 0x5c4588813b022a 0x442281ff0a42 0x14f400140498042))) (q (q (w 0x40b086370f2e 0x842a583fd066a 0x45431589a08007 0xf3c58881711d6a) (w 0x5240f38a17012a 0x33f4001890b107e 0xe010800b0002 0x37dc02481430479)) (q (w 0x4010800b11fa 0x127450b849e8093 0xe72054c3131076 0x2a44e080af8c42) (w 0x8400580950092 0xc69380011dde 0x3f5c67b8a088007 0x12747588a171546)))) (q (q (q (w 0x2c21b80951be6 0x2d6a024c0010042 0x3ac402488af1d3a 0x37cc04a849d086e) (w 0x2c00080031172 0x43c03d40038042 0xcd450b88330b12 0x25424e80110cb2)) (q (w 0x8400584371c06 0x3a1c5ad40498002 0x127400880491182 0x232c7018095086e) (w 0x2c0008003114e 0x18744b440038042 0x2c515801907fa 0x14c41840198006))) (q (q (w 0x11442af80bf0d5e 0x2f5c2e181430276 0x22bc11e89bf0a42 0x10dc75883c70a6a) (w 0x646f98095093a 0xc00580210002 0xbac0a483768033 0x20cc000858703ce)) (q (w 0x178a024c8a7087a 0x26e429085c31192 0x274441980491182 0x25421b849d087a) (w 0xc00c88a71c06 0xe010800b0002 0xc01086330001 0x1d428b82368007)))))) (q (q (q (q (q (w 0x84000800b0d9e 0xecc33d40038006 0x6604080008017 0x5d40b981e7024d) (w 0x86000814d0032 0x126001863909e9 0x23dc4598cfd107d 0x22c54b808480f7)) (q (w 0x7cc0f3807b0103 0x40a4817302e2 0x22e00180210c72 0x15c403d86cb0155) (w 0x2a600186390002 0x204042811500f5 0x18e400080a90066 0x122010c0210006))) (q (q (w 0x7cc4e085ad015e 0x86000808b0042 0x309a00cc01919f1 0xce0018001063a) (w 0x6401980811a81 0x8400086cf00ea 0x25743558b5e8033 0x17c4365814900ea)) (q (w 0x6446188c50043 0xc000863b0c72 0xb4c24089468033 0x1ac42e6803d0aba) (w 0xc7403a80110d4a 0x640f881490006 0xc6138001079e 0x1d427b89a08033)))) (q (q (q (w 0x1b2c54b847112ba 0x6600081490032 0x1d242a781b50885 0x64001800102c2) (w 0xf8c4c288388067 0x38fc1fa8439074a 0x1c5410981a5049a 0x401980cf03e2)) (q (w 0xce00c874d0006 0xf600c80370001 0x16c42ac866512bd 0x4176867f193a) (w 0x2a024c7190032 0x2ec418183a718aa 0x58400481df1592 0x64000826b0006))) (q (q (w 0x13e40d08ae08017 0x15a479485ed0bd2 0x24412d85a5132a 0x196436280191d96) (w 0xfbc00081e7028e 0x2e00c88ef0016 0x4d407d82b51ccd 0xff4309845f0482)) (q (w 0x42c5bb8e8312e6 0x16e45108bbf0336 0x5840048bb50066 0x18e4126813d0002) (w 0xcd400c874d0006 0x42c1638db88067 0x198c019826b1a8e 0x64000874d049a))))) (q (q (q (q (w 0x1a3a019c0030c72 0xc04008892909de 0xa0c24c81c70176 0x4a402385b103c2) (w 0x1d64258862720ce 0x194418f85cb008a 0x1dbc1fa824b069e 0xbac5148cbb0996)) (q (w 0x10441c81f10a7e 0x11ec3698055176a 0xf1c37689890b0e 0x58447788ad15a6) (w 0xc31c863b0002 0x2cbc3b940418032 0x2efc5bb8e83014a 0x1545da85b9066a))) (q (q (w 0x584004864f0192 0x10400185d30002 0x82402440418066 0x9ac1c885b3053e) (w 0x6400080330082 0x161c26540338006 0x1546d7826b099e 0x14ac01d89890e9a)) (q (w 0x240406d88eb1162 0xc31d80010066 0x398441c40338032 0xcc0c980cf0016) (w 0x3b401e80190ba6 0x20e2005c0190e9a 0xf1c56988bf030e 0xcc31c800111da)))) (q (q (q (w 0xf600c80030016 0x41408887a71451 0xf42c384bf0816 0xf600580030c76) (w 0x61435588811785 0x1b34264811502a2 0x376c6a3808509fa 0x9ac10c80330be2)) (q (w 0xc31c8001007a 0x9ac00582d70032 0xec00c8001007a 0x64000803d04d6) (w 0xec064826a8017 0xcc1b5800b11d6 0x400180190c76 0xacc001c4d70003))) (q (q (w 0x411a8ece8017 0x41ea884a8033 0xf600081f68067 0x182a020cd511029) (w 0x11e1d2865110b2 0x265a024c00103f1 0x7747c58c1f0322 0x1b4c1b5800707fa)) (q (w 0x1c1d0804a80ab 0x27b2025c13306d6 0x9246c4837301e6 0xca40e6828d00d2) (w 0x409982350d8e 0x2e0c263897080f7 0x3a82040c6d30606 0x14cc6e98ce3026e)))))))) (q (q (q (q (q (q (q (w 0xdac003879f0e46 0x12dc198408b8266 0x174c327804a814b 0x62417780568097) (w 0x5ba02bc25f051a 0x2a600086c71afa 0xe941f48fa9083d 0x19646a586b70152)) (q (w 0xf9c51440ab8002 0x237a05bc467015f 0x164042811714f2 0xf54079803f062a) (w 0x216442d84510b6e 0x8d432c8d4b042e 0x62c226403f8002 0x2547c881cd0022))) (q (q (w 0x2ee0008235086e 0x22604280890949 0x2ee14985ab0175 0x119a05fc0010ba6) (w 0x2fc4da8a29008e 0xfc24982350d8e 0x2da01fc001007a 0x47456040478002)) (q (w 0x8fc31c8939107e 0x124c2c38015008e 0x158205bc0010042 0x117c042862b029a) (w 0x352c74786b10d7a 0x2fe00086c7080e 0x18e452f89391579 0x8405b80bf047e)))) (q (q (q (w 0x1c010854d0002 0x11fc4b440b7807e 0x174c249871b0b0e 0x37747f040bf8002) (w 0x18e47b1824d0b62 0x2b84058809b1272 0x3b2c4ca8bc301a6 0x196437188ad0d8e)) (q (w 0x24429283ed0b6e 0x325a04dc00103de 0x8ec11f83010962 0xfec0b784211892) (w 0xe1c04e858903ae 0x2fc32c85b70136 0xff4048852507da 0x22b452f87fd03de))) (q (q (w 0x174c20b803f11de 0x26e00080b7000e 0x1f428685cf1ec5 0x21400f8159015a) (w 0x250450b81e907d2 0x12cc0cf401f8002 0x177c2dd8c49037a 0x2a4c1fd8db30752)) (q (w 0x202420f83030b12 0x2b641183fd1f52 0x2fc055823f003d 0x204c1fe84170a4a) (w 0x297c3f480ad0002 0x1c04d88131036 0x405d401f807e 0x41538482807f))))) (q (q (q (q (w 0x38c0e485da8137 0x360417982f501ca 0xd141ed84c106ca 0xa3404183551142) (w 0x20541948487039a 0x1b1c04d803f136a 0xfe00082350ba6 0x164404dc0af00b9)) (q (w 0x2b600086d30ba6 0x231201fc03f0079 0x2e401080af8c72 0x19d400540b18002) (w 0x2d9c68f88811b3a 0x436385f10d96 0x19440b7823b2032 0x26d402e8a29074a))) (q (q (w 0x424986d30162 0x2c41538814816f 0xfe01f8001016e 0x440d80b9117d) (w 0x7e00f803f0163 0x216403f846b0b6d 0x101c0858d4b0112 0xfe00082350d8e)) (q (w 0x2de2dc8d5107c1 0x14ac36980a70921 0x278c3318ff318c2 0x29e00f854b0bea) (w 0x152c06782350159 0x2b600080b901da 0x231405dc451112d 0x2b431c85411452)))) (q (q (q (w 0x1644076852b0d8e 0x152c05c80cf0ba6 0x360455440ad8002 0x73404188a107b6) (w 0x1b1c11a8329090e 0x3060008587102a 0x150451480bb1041 0x14ac36380c10c72)) (q (w 0x2b400080ed0b0e 0x335a00fc0a7003e 0x13fc03485df01fe 0x19ac124869308f2) (w 0xe3c81b8d6f1812 0x174402a871b176e 0x2ac1808bbd0572 0xff44c1853d083e))) (q (q (w 0x77420b81610ba6 0x2a202ac001046a 0x19646a583e90d6e 0x3184053c001046a) (w 0x2b5c28240ab9546 0x177c45c85bb014e 0x22d405580470bb6 0x5840ee800700aa)) (q (w 0x1560008235003e 0x3d7445a834b07ad 0x19d400580108157 0x38a2005cd1f1102) (w 0xe3c81b824f1812 0x260c20f8b970272 0x1f7c0ee83fd0a7a 0x77454e8beb0a3e)))))) (q (q (q (q (q (w 0x2b600f80ab00aa 0x3cc02284451ca9 0x1b4437883cb1812 0x19644c586ff05fa) (w 0x31842c4858507d2 0x1b1c2fa85791546 0x45d888b5000e 0x419c3d389428177)) (q (w 0x1c45c838d060e 0x2ec45f58303116a 0x3060ee85db0b76 0xbf404283bb00f1) (w 0x24541b1823f0d82 0x30432c83e906be 0x14140798ad710ce 0x176c2ef85b10b76))) (q (q (w 0x22d44568beb0176 0x1b1c2fa8055015a 0x7c055816103ba 0x1bc18740558002) (w 0x335c391877f01fe 0x3a0c6048c4b1892 0x161c2c28bb7071e 0xc3a03cc0010572)) (q (w 0x141405e90490efe 0x1e42ed85df0b76 0x17445de82b9025e 0x2ec4196841f174a) (w 0x7741fe853d1306 0x177c2da80a480f3 0xb2052cc090bb6 0x3bc2cf40ab90ce)))) (q (q (q (w 0x224c0f5843310b2 0x8d446583f30652 0x29c41940ad8002 0x161c2c480ad054e) (w 0x400f80550ba6 0x4369809a8177 0x39f42e880ac8137 0x20ca056c5d3000e)) (q (w 0xa9c05388c70ba2 0x8d405d809b015a 0x400f800700aa 0x2fd46258be08137) (w 0x2a745248fdb171a 0x2ee0168806815b 0x16142bd8beb015a 0x1072056c587121a))) (q (q (w 0x219c056802d805a 0x174c2c882a30e9a 0x2b6000858702c2 0x2fac6048d2d02c9) (w 0xbfc5ac81be817b 0x1454387866b07ea 0x2ee430c80bd0bae 0x17a47ed80b30fee)) (q (w 0x8ec07987f3010a 0xd841b1881710ce 0x1c5446388bf1066 0xbf44c586d10dbe) (w 0x2b432c88b70dfe 0x15e42c4857b0b0a 0x1c02a82210d8e 0x2b6000809b003e))))) (q (q (q (q (w 0x76c33588730fed 0x13ac32880a512d2 0x1b4c02e851b1452 0x174c2fa88cb0e36) (w 0x2ce0008e7d0ba2 0x3cb424d85030175 0x177c54e85bb0a0a 0x219c0168bb10bb6)) (q (w 0x5842e983f30e9a 0x26c05680b31cfa 0x4003801f00aa 0x15243508b9c805b) (w 0x307c19884bb1baa 0x28a427580a51386 0xb4369805d0a36 0x1c2fa8e7d0ba2))) (q (q (w 0xb600080ad003e 0x22dc41980d1015d 0x88446388bf0ba2 0x26c00f800700aa) (w 0xb41538001005a 0x1e24042402d8002 0x26e00083db125e 0x22b43fa80ab1061)) (q (w 0x29411081db03a2 0x1b4c4fb8a29058a 0x1c2fa88b918c2 0xb402a88a7003e) (w 0xb445382a70002 0x28ea00fc00100aa 0x20c04d402d90b2 0x8d43638329039a)))) (q (q (q (w 0x1b1c01640558002 0x4153402d8002 0x2ae5c880848137 0x2145e28d450afd) (w 0x43638b5f129e 0xb61d2802c815b 0x212059c00107a5 0x33203ec07d010e)) (q (w 0x1c4c00c81af0a1e 0x400f803f103a 0x21e0008360807f 0xe1205dc00106c9) (w 0x431440bd8002 0x31e00083628183 0xd7a064c00106cd 0x408b40cd8002))) (q (q (w 0x34e000811e81a3 0x1a7a06ec0010689 0x436340df8002 0x396000834081c7) (w 0xf52077c0010685 0x411d40f18002 0x3f6000823e81f7 0xfa2080c0010ad9)) (q (w 0x438241058002 0x4260008752820f 0x1fea085c0010981 0x42db410f8002) (w 0x44e00088668223 0x2eda08ac00110f1 0x413441178002 0x47e000889a8237))))))) (q (q (q (q (q (q (w 0x2282092c0011139 0x429d41278002 0x4c600088de8257 0x248a09ac0010bdd) (w 0x44a041378002 0x4f600082dc8273 0x94a0a0c001055d 0x44aa414b8002)) (q (w 0x54600084ea829b 0x39a075c00101d5 0x41a640e78002 0x55600083de82a7) (w 0x2720abc0010ea9 0x4249409d8002 0x57e000897e82b3 0x282030c00100c1))) (q (q (w 0x408c40a18002 0x59e00088908233 0xf6a08ec0010239 0x4090416f8002) (w 0x5c6000839e8243 0x8d20bac00104a1 0x405c41798002 0x5ee00082448173)) (q (w 0x8ca0bec0010529 0x4009417f8002 0x36000800c8027 0x10120c0c0010459) (w 0x420341838002 0x61e0008292830b 0x3820c4c001045d 0x425040e18002)))) (q (q (q (w 0x5de00081768317 0xf620c6c00104cd 0x402c41918002 0x576000815c80b3) (w 0x1472096c0010259 0x426f41938002 0x65e00084dc832b 0x11e20cdc00109a1)) (q (w 0x4273419d8002 0x6144df80888003 0xf20cfc17901c6 0xfe0768159007e) (w 0x37406880eb0565 0x271411e803305e2 0xfa075c7131b72 0x164c233403f8c72))) (q (q (w 0x11520d0c1791076 0x6840cf803d15b2 0x21c05d83a501e6 0x1fc0e6844d01de) (w 0x38c0c381850112 0x1fe0bc8615003e 0x46431580830919 0x2260c781210262)) (q (w 0x2b635f80dd0159 0xd54042859b05a9 0x72c0898cff073a 0x2b406483a5083e) (w 0x38c0bc85210112 0x672044c01f103a 0x33fc049803104e6 0xc040e581d30fd2))))) (q (q (q (q (w 0x20241de8f9b13de 0xff42908f910112 0x7c40e81790c2a 0x2cc2018c03f00fe) (w 0xca4146847d05ee 0x185401888150e32 0xfc03f881d02f2 0x1fc40e8005003e)) (q (w 0x1631c803f003e 0xc600182db0565 0x23dc40e80210955 0x562010c005003e) (w 0x19d4159403f81d6 0x208203fc0a102a6 0x3a4019807f007e 0x56407686590e26))) (q (q (w 0x5e40c2823c807f 0x27d4401408981c6 0x3e6c4f7830b0396 0x50c089883f16d6) (w 0x1b8c031823d01a2 0x14010803f0112 0xfc03188c4807f 0xf401080b9000a)) (q (w 0x263201fc0210076 0x243c008858f0062 0x196c2708a291932 0x54c7c589710ca2) (w 0x38c1fe89690cd6 0x1b4c05085f1000e 0x206a018c6cb16ce 0xfc410803b00c6)))) (q (q (q (w 0x2a2002c021000a 0x20ec35b8b15074a 0x19640bc80a71a96 0x8600f863907fa) (w 0x7c010809b1181 0x163c2c089488043 0x267c0bc84e1008e 0x23e4003863912e2)) (q (w 0x152c01088fd0da6 0x1baa01fc01f000a 0x15441d8593005a 0xfc460863902f2) (w 0x1401088fd0da6 0x267c4604021803e 0x393c03d86d30c36 0x664474874d0c72))) (q (q (w 0x8600f80050042 0xc37f84c50021 0x2f6c03f80f10dbe 0x23a432c8b670d96) (w 0x7c07180ed11fa 0x38c00540038be2 0x1b2c5b380a10be2 0x2e00f802111ee)) (q (w 0x4c0cd83f10115 0x5bc2bc833300e2 0x55c02187a900f6 0x230441d81eb0806) (w 0x193449982c9164e 0x4cc49e81b90a56 0xc369800b11d2 0x38c2fa802111ee)))))) (q (q (q (q (q (w 0x7c47c8005000e 0x2e46780848007 0x44c009ccff06aa 0x2c541d280868043) (w 0x5e405680e3108a 0x5c40d740218042 0x8438980190376 0x861fe81790a42)) (q (w 0x6ec0d7850f02e1 0x660bc87130032 0x8600180210009 0x25a432180b5008d) (w 0xb61fe801f000e 0x8601081790a96 0x36e408782f10565 0x242c3898033138a))) (q (q (w 0x484042403380c6 0xce31c8032807f 0x44c67f807d0015 0x73c0ec883f1006) (w 0x3e2c01886390102 0x1b4c1fe89690c86 0x1400180210066 0x166c2f08c708017)) (q (w 0x33fc1ce8611010a 0x7b408985c90a42 0xc602f80e88043 0x3f8423a80530109) (w 0x2642019c62f1446 0xdd435081631baa 0xcc124804393fe 0x115431c82191102)))) (q (q (q (w 0x3f40bc82cb039e 0xec00f80e3005a 0x3e2c00386430cd6 0x25c427085b10da6) (w 0xff4018874d12d2 0x1600580050006 0x8c23e82f70519 0x1ac451d400b8652)) (q (w 0x4c41987d70b26 0x232c0bc80e30042 0x232c36985c90032 0x5e403185210016) (w 0x190c429400b8032 0x14005401392d2 0x3b042f5400b8006 0x41da016c5790b26))) (q (q (w 0x28a408186511756 0x148438c802d02ae 0x18c31c8670805b 0x2c0028003003e) (w 0x2c024829e8017 0x18fa001c003000a 0x162c785811292 0x11c2c980211061)) (q (w 0x22bc00c88b902f2 0x2e31c8003003e 0x22bc00580631165 0xc1c88003003e) (w 0x1b3c0074003803e 0x44412c80ed007a 0x6240bc80e502b2 0x964007400b8006))))) (q (q (q (q (w 0x34841c0400f8222 0xe9407281650252 0x3407080f30312 0xc36780198006) (w 0x1ac400c401f8016 0x2c00f874d1a96 0x1747c9400b82f2 0x21200cc6d313ee)) (q (w 0x5e4071812b030a 0x8a4752401f8006 0x7c36780e50063 0xce005800302ba) (w 0x15c00f8adf0261 0x5e4019803d0a56 0xc07080f30312 0x234467400b8016))) (q (q (w 0x5aa019cf91067e 0x5e42118301082a 0x3840798189074a 0x2e0058003001a) (w 0x39408f81190109 0xa3201ec00301c2 0x11e194810b04b2 0x394096800f1195)) (q (w 0x2c001818902f2 0x1d3408a88be801f 0xc076800f0d9e 0xe02007c00b02f2) (w 0x177c62384ff0c2e 0x1b8c072836b0e36 0x2a2400788330b26 0x4b440a803d1182)))) (q (q (q (w 0x57400f81890d9e 0xca007c00b0006 0xc0bc800f0a42 0x20545448270801f) (w 0xf402388bf1182 0x6240bc8057003e 0x7e007800b0006 0x6240bc8047053d)) (q (w 0x7c007800b0006 0x41a007c6390017 0x60c2f6811101f6 0x56400788210002) (w 0xc07386cf01c6 0x161429784da8003 0x1e7482484490e52 0x265c140814c803f))) (q (q (w 0xc00686cf01c6 0x44c04240338016 0x3cc4bb80450166 0x2e5c401816b003e) (w 0x3a6c2fa830b0502 0x2fac0b0836b0a96 0x39c46c800d0016 0x1b40b5403d8006)) (q (w 0x38b408b801f0206 0xdac2a58e9b0bea 0xc006800b17d6 0x3b2c75a401f87f2) (w 0x285c03988030a26 0xee415e883f0506 0x92401e8423003e 0xcc1fa83f9183a))))))))) (q (q (q (q (q (q (q (w 0x2c006830301ca 0x39c48588f711b2 0x6000800f0006 0x1494089807d01ed) (w 0xc0739062801f 0xbc6dc401f8016 0x7c00180e7138a 0x29451440018002)) (q (w 0x7e67386d30b0e 0xbe00581970005 0x339c8338c491615 0x2e0c1818777005e) (w 0x152c74d800d060e 0xbe005800306d6 0x144431c802116d5 0xbc36986e30bea))) (q (q (w 0x2e0c07383070606 0x4001800b001a 0x40738f2e8003 0x65a000c00b0006) (w 0x342fa8307003e 0x4076800b0006 0x2ba000c0010076 0x4005800301ce)) (q (w 0x403080028003 0x11c404889a08003 0x5b2001c6cb00ea 0x79c0bf800b88c2) (w 0x52409b8113023a 0xc3c037816a803f 0x4bc5c6877b01ea 0xea45f287730e4e)))) (q (q (q (w 0x107c5de853d0572 0xb82010c3fd1306 0xbe3698969183e 0x62c0bd862b18d5) (w 0xe94019c001012a 0xf6000883d19f6 0xcc41f84af0221 0x7c01e8637012a)) (q (w 0xa240b6403381be 0x3cc066868d0396 0x17dc1d2866b0bbe 0x25a427f8c1f0ca2) (w 0x161c6f086e713ee 0x56438d80bf0da6 0x1161fe80070a7a 0xa3c38684531235))) (q (q (w 0xee41d485bb05c2 0x16bc31b84210bbe 0xf42c481d719f6 0x11406f801f0066) (w 0x14f41fe81491386 0xe4210401f800e 0x37845f4802f0a4a 0x5644da80bf0da6)) (q (w 0x274c43a8e828067 0x107c5de82b9022e 0x25c29c80390842 0x44c1aa8105142e) (w 0x11c436583fd1012 0x16ec253403d8dc6 0x177c21083b90752 0x16240eb8cfb0b5e))))) (q (q (q (q (w 0xafc31b8033007a 0xff44e1801f103e 0x7e00080070a7a 0x297c40f80031001) (w 0x400f863b184e 0x37cc31d804e8007 0x400188b11026 0x34c3158bfa8007)) (q (w 0x404a817301a2 0x2074019c149003f 0xf40008ff6807b 0x19e432440038006) (w 0xffc0ee84190612 0x3154193403d87f2 0x45c36d838b183e 0x22e400787f5060a))) (q (q (w 0xc044188bb1000e 0xeac017400f8572 0x265c20f82b9001e 0x4458827503ba) (w 0x30c03582e6801f 0x114434b402f818a 0x13fc2ea84890e16 0xc9c24d873d005e)) (q (w 0x1162dd8be0805f 0x3cb4035804d0c59 0x11424d802f0f72 0x45c16282bd0586) (w 0x1fd462a803d0dde 0x2ec445c8a170cd2 0x20c4089835503ba 0xffc00388b104ea)))) (q (q (q (w 0xbe000800f07f2 0x2c2c451891d2069 0x11c4007802f0da6 0x77429e8df30c6e) (w 0x1c08d80791162 0x9242ba400f8002 0xd2017cd6f206e 0x1efc824896909c2)) (q (w 0xe4c3bb81171502 0x2ef415c812f005e 0x844c1841f065a 0x27a017c53d07fa) (w 0x44c195852500ce 0xbc0e585090072 0x1c18986370c76 0x3c45788f502c2))) (q (q (w 0x45a001c0010006 0x3cc53c400f8572 0xbe04781ef02da 0x230c31d80331029) (w 0x1fda01ac0010006 0x32a01cc8330cd2 0x3fc035806f17ea 0x76c0228cd70f52)) (q (w 0x16142bd8a170072 0x23042e888330b22 0xcac5be403d918e 0x17640ed84ff0fee) (w 0x11641988c10bb6 0x54462581750e45 0x1b4c4fb891d0a36 0x1c8a023cc930ba2)))))) (q (q (q (q (q (w 0x31546258b8d0c5a 0x11c4658a170072 0x230c64987b901f2 0x44c1aa803d008a) (w 0x231c46085d11066 0x5445d2404d8002 0x1b4c4fb851b008e 0x285c01c40478ba2)) (q (w 0x1340ed80471196 0x230c1aa803d008a 0x23042e888330226 0xd408d8001118e) (w 0x1c00188a71182 0xc40ac40038002 0x57436780e5027a 0x245c5ec800e8063))) (q (q (w 0x108420f8c030b5e 0x3940ad838107ea 0x212007c00d0d9e 0x2540b980d101a6) (w 0x17b201ac15d029e 0x56c0ac8381031a 0x1b3c0728031002a 0x552004c0350012)) (q (w 0x1b3c0c18c6704de 0x56c00785b12012 0x17b2004c0090002 0x44c1c08085017a) (w 0x57436780e502b6 0x177c2dd8504801f 0x33415180f30bb6 0x107c0c0818d074a)))) (q (q (q (w 0x3c1c083f50bda 0x394004811b02b6 0x341b58e9b0d9e 0x2072004c0010006) (w 0x212018c197006a 0xc4a01cc1390212 0x594094815504c2 0x584006800f0eb6)) (q (w 0x2401881970002 0xd440a40098006 0xc600088c30c76 0x311c0aa8ab91c05) (w 0x2446080310236 0xe000800306d6 0x4e40c589390015 0x10c2004c11d020a))) (q (q (w 0x1741d280950316 0x79c004874d0da6 0xbc3fe4009823a 0x62c2298c551272) (w 0x177c1d283a9051e 0x75c6c385bb0842 0x2441c809d0b12 0x270c47788cd11d6)) (q (w 0x18ec00088e907fa 0xc45f88eb1036 0x46c03c400b8002 0x22fc47488cd0016) (w 0x31a005c0010006 0x96412f811102be 0x37c0c685ed06fa 0x2441c801502b2))))) (q (q (q (q (w 0x233440d814701ca 0x447488eb0c76 0x17b40d3831a8013 0x560c681090072) (w 0x2f1c604805b0f61 0x543a686d3123a 0x2408d82751072 0x2c456800d1762)) (q (w 0x233447588ef11d2 0xe0008003117e 0x5bc0f5859f0865 0xca438a84348013) (w 0x60423e400b8202 0x21200ac40f0b3e 0x164042402f82fe 0x241528181017a))) (q (q (w 0x64a018c3290226 0xe620b811b0c76 0xf604182630521 0x5fc0d480ab0565) (w 0x1b2c066817d0302 0x13612e83cc808b 0x64c36980f30f01 0x42c0228001082e)) (q (w 0x26d415f803d009a 0x11600080b902b2 0x5619480150015 0x167c0c081270321) (w 0x37c05c800b007a 0x2e402282bf0202 0x245a022c0010006 0x174023851b02a2)))) (q (q (q (w 0xdac00386d30b0e 0x83c0928682808f 0x20f2027c3290e2a 0xfcc73e85d1008e) (w 0x1c20b80310546 0x52029c00106d6 0x41a42d4401586d6 0x1c54005859f0cc2)) (q (w 0x13c08080df0652 0x1140018053002a 0x19843a58086802b 0x1c54005859f0302) (w 0xafa005c10101be 0x1b3c206837f04c2 0x2e420b819501ca 0x46401f40458002))) (q (q (w 0x2140bf81cc807f 0xf42d8831706aa 0x37cc2ed86cb08e2 0x1140e881670652) (w 0x318401888310002 0xc00a800b02ce 0xc60188002802b 0x10cc3b981cb0195)) (q (w 0xca400983f50806 0xe941e28c930a5a 0x642c98c7b0762 0x2474018883b0eb6) (w 0x23e446888f511fa 0xc00a80b9103a 0x2e001800b0002 0x540058061115d))))))) (q (q (q (q (q (q (w 0x401c400b8006 0x4001800b1fee 0xb0438a874c8017 0x23342e88839008e) (w 0x23a408d88ef11d6 0xc20b800b0162 0x18445640158002 0xe0058003002a)) (q (w 0x152c06783fd01b1 0x2e0ac80030b72 0x354400ac0011bd1 0x52005c0030016) (w 0x2e001800b150e 0x4fa00cc0ed0005 0x4d465e816d02fe 0xc604a811d03ce))) (q (q (w 0xcac29282d90d29 0x2aa40e581d50fee 0x25425780311066 0xc6a888c50b22) (w 0x1b8c38d80010dc6 0x2c00180190082 0x1c92005c0031eba 0x431b88b1001a)) (q (w 0x79c0bf84088063 0x22cc04a84af026a 0x5fc04c4039823a 0x11600682708083) (w 0xe60228039016d 0x1b34072822906fd 0xe4410881304c2 0x10442e40318062)))) (q (q (q (w 0x231413086cd0706 0x205445380e5002a 0x2c00180190062 0x18dc4518122802b) (w 0x16e445388b103ba 0x1ec2018c0010da6 0x218c2ee805b0afa 0x189c6c1864f1812)) (q (w 0x1b4c00185b903ba 0x17b40c084d48073 0xe470182611ae6 0x54005803101ca) (w 0x2e00080190006 0x152c3a6863b01b5 0x5600080030016 0x189c26783070359))) (q (q (w 0x360c32785b90da6 0x3481e40318006 0x40018d510062 0xc40008c3a8063) (w 0x332005c00b002a 0x5bc01f80090302 0x354168848e8013 0x36040498525090e)) (q (w 0xf455481cb0012 0x26d431d82bf0652 0x1b8c05c84170326 0x74415440158002) (w 0xca401e80091062 0x184458863b1be6 0x5402585b90002 0x2e00580030032))))) (q (q (q (q (w 0x5600080db1209 0x37942ff8d9301ad 0x12ac47a813307fa 0xc00588c10a96) (w 0x2441d40198002 0x18ec194803d0372 0x12ac47a80190626 0x2c00180ed0a96)) (q (w 0x3e5c4b440098002 0xe0c1fa81291b0a 0xc4c13086cd1ae6 0x39400180ed032e) (w 0x40058009115e 0x1484318894a8007 0x502004c0010e26 0x2422685c7035e))) (q (q (w 0x1f4c004400b828a 0x241400088eb0006 0x152c00a40198002 0x50c01740158032) (w 0x25400f847300ca 0x18e400cc5210276 0x23ac40f836b0c2a 0x23fa00fc0010006)) (q (w 0x207c00f802f8b5a 0x7e00088eb0006 0x214639846d0731 0x7b40898d67073a) (w 0xc60008cff0a42 0x20f4010c1cf0041 0x235431c87d30062 0x4475801f0006)))) (q (q (q (w 0xf641788c28073 0x400188eb0072 0xb9402184208073 0xff400185d3177a) (w 0x1b4c4cf897109c2 0x145f48c2c807f 0x235401c85d3007e 0x13841fe8f8b1202)) (q (w 0x7c001899f12e2 0xf400080150da6 0x1600088eb0006 0xbc00fc6390069) (w 0x144588003103e 0x31ea017c00111d6 0x56c2af883d0a52 0x22c436787d3001e))) (q (q (w 0xbc00088eb0006 0x20f2017c005002a 0x14443e983bd0062 0x2e0c01783070606) (w 0x1445886d3001a 0x400a800311d6 0xc00288b10056 0xec00140058002)) (q (w 0x206a002c005002b 0x34f4042402b806e 0x1440c5817b0022 0x463898b5b01be) (w 0x4408883150289 0x134256814a8023 0xafc389852108e2 0x40ac80030022)))))) (q (q (q (q (w 0x174c01580050c76 0x6c00c40118006 0x2bca00cc00306d6 0xc0bb84550f6a) (w 0x18ec0088033082e 0x7415f4011800a 0x4008881b0006 0x1431d80188023)) (q (w 0x231200cc0110162 0x6445385ad003e 0x4405880030172 0x6e29080228033) (w 0x4440a80490005 0xc442240118032 0x1c01085c90012 0x18ec008800306d6))) (q (q (w 0xeac6164009800a 0x3e2c0098497111a 0x25a4321891d007e 0x1400880030ba6) (w 0x1b4c1b5800707fa 0x1400480078c6e 0x1dc1308df68013 0x2a009c0011172)) (q (w 0x18ec009800b8e26 0x4e00480050006 0x66000801d1be5 0x30441f83f5194d) (w 0x64438815b001e 0x18ec00980110006 0x24002863705f6 0x37dc19480268013)))) (q (q (q (w 0x3d04290800b004a 0x11c4016400b8002 0x33444b48a5b0806 0x6c38c83290cd6) (w 0xc2e98521004a 0x18dc31d800b0002 0x2400880050006 0x164c36987808003)) (q (w 0x9400b800b0206 0x2400086370c76 0x600280110006 0x168c09281ed0cb9) (w 0x2334010802908aa 0x23cc00180110e26 0x26002863b0002 0x22fc00480070009))) (q (q (w 0x400184e90002 0x1a418080a2800f 0x4a400681690842 0x9841bf83f50706) (w 0x18ec47680e50d9a 0x22b400280110c6e 0x43400088bf000e 0xc0008007115a)) (w 0x2a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h42 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h106 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2670500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,Z817,(R u63 Z1566 63),(R u52 Z2557 52)⟩,⟨⟨(R u100 Z176 100),Z4021,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u52 Z1008 52),(R u100 Z1848 100),(R u120 Z2894 120)⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,Z1182,Z2020,Z3210⟩,⟨(R u79 Z647 79),(R Z1390 u92 92),(R u42 Z2335 42),Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3933,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2610⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨Z502,(R u120 Z1221 120),(R u120 (R u100 Z2054 100) 120),Z3319⟩,⟨Z706,(R u85 Z1488 85),Z2370,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,Z930,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z376 u136 136),Z4070,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨Z541,(R u121 Z1265 121),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3415⟩,⟨(R u79 Z772 79),Z1518,(R Z2404 u15 15),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,Z971,Z1757,(R u120 Z2794 120)⟩,⟨⟨(R Z429 u137 137),Z4093,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u121 Z3150 121)⟩,⟨Z565,(R Z1336 u92 92),(R Z2220 u108 108),Z3488⟩,⟨(R Z798 u15 15),Z1541,(R Z2482 u108 108),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3918,(R u1 Z16 1),(R u1 Z16 1)⟩,Z822,(R u79 Z1582 79),(R Z2588 u116 116)⟩,⟨⟨Z181,Z4027,Z181,Z181⟩,Z1027,(R (R u100 Z1867 100) u116 116),(R u120 Z2905 120)⟩,⟨⟨(R u42 Z475 42),Z4149,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1196,(R u100 Z2042 100),(R u63 Z3231 63)⟩,⟨(R u79 Z657 79),Z1447,(R u42 Z2342 42),Z3602⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3941,(R u1 Z41 1),(R u1 Z41 1)⟩,Z903,Z1640,Z2639⟩,⟨⟨(R Z298 u69 69),Z4051,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R u121 Z2932 121)⟩,⟨Z512,Z1225,Z2064,Z3325⟩,⟨Z720,Z1503,(R Z2377 u106 106),Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,Z936,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z395,Z4074,Z395,Z395⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u121 Z2981 121)⟩,⟨(R u79 Z545 79),(R u121 Z1277 121),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3427⟩,⟨(R u79 Z776 79),Z1524,(R u79 Z2415 79),Z3774⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z981,Z1785,Z2804⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1340 u92 92),(R u37 Z2278 37),Z3500⟩,⟨(R u79 Z805 79),Z1545,(R Z2486 u108 108),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z847 1) 21),(R u79 Z1591 79),Z2592⟩,⟨⟨(R u100 Z185 100),Z4034,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1875 37),(R u120 Z2909 120)⟩,⟨(R u42 Z479 42),Z1213,Z2046,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z674,(R u21 Z1458 21),(R u42 Z2347 42),Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,Z1652,(R Z2644 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4057,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1073 85),Z1905,(R u121 Z2936 121)⟩,⟨Z521,Z1229,(R u57 Z2076 57),Z3351⟩,⟨(R u79 Z751 79),Z1510,Z2382,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z953,Z1712,Z2753⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,(R u85 Z1108 85),Z1957,Z3105⟩,⟨(R u79 Z550 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3446⟩,⟨Z790,Z1530,(R Z2429 u127 127),Z3810⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,Z986,(R u100 Z1799 100),(R Z2829 u56 56)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z3188⟩,⟨(R (R Z614 u92 92) u108 108),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3519⟩,⟨(R u79 Z809 79),Z1550,(R u121 Z2516 121),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z873 65) 85),Z1608,(R u52 Z2597 52)⟩,⟨⟨(R Z272 u5 5),Z4040,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1048 21),(R u37 Z1885 37),(R u57 Z2924 57)⟩,⟨Z491,(R u120 Z1217 120),(R u100 Z2050 100),(R u120 Z3310 120)⟩,⟨Z690,(R u85 Z1478 85),Z2358,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,Z1656,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨(R Z533 u15 15),(R u57 Z1245 57),(R u121 Z2109 121),Z3359⟩,⟨(R u79 Z761 79),Z1514,(R u63 Z2388 63),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R Z1735 u36 36),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u79 Z556 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2214,Z3470⟩,⟨Z794,Z1537,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,Z992,Z1809,Z2851⟩,⟨⟨(R u42 Z463 42),Z4135,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1169 85),(R u101 Z1999 101),Z3206⟩,⟨(R (R Z639 u5 5) u15 15),Z1385,Z2329,Z3525⟩,⟨(R u79 Z813 79),(R u63 Z1557 63),(R u52 Z2544 52),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3911,(R u1 Z5 1),(R u1 Z5 1)⟩,Z818,(R u63 Z1571 63),Z2560⟩,⟨⟨(R u100 Z177 100),Z4024,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1857 100),(R u120 Z2895 120)⟩,⟨⟨(R u42 Z472 42),Z4143,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1187,Z2026,(R u63 Z3225 63)⟩,⟨(R u79 Z648 79),(R Z1391 u92 92),Z2339,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3934,(R u1 Z38 1),(R u1 Z38 1)⟩,Z898,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2613⟩,⟨⟨Z290,Z4045,Z290,Z290⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z507 u106 106),Z1222,(R u100 Z2055 100),Z3321⟩,⟨Z713,Z1496,Z2371,Z3651⟩⟩,⟨⟨⟨Z87,Z3956,Z87,Z87⟩,Z931,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z377 u136 136),Z4071,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1084 21),(R u101 Z1934 101),(R u121 Z2945 121)⟩,⟨Z542,(R u121 Z1268 121),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3422⟩,⟨(R u79 Z773 79),Z1519,Z2409,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,Z972,(R Z1763 u106 106),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R u37 Z1973 37),Z3158⟩,⟨Z566,(R Z1337 u92 92),(R Z2221 u108 108),Z3491⟩,⟨(R Z799 u15 15),Z1542,(R Z2483 u108 108),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,Z1584,(R Z2589 u116 116)⟩,⟨⟨(R u100 Z182 100),Z4028,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1036 u92 92),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,Z1199,(R u120 (R u100 Z2043 100) 120),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z660 79),(R u21 Z1449 21),Z2343,Z3603⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1641,(R Z2641 u116 116)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4052,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u121 Z2933 121)⟩,⟨Z515,(R u120 Z1226 120),(R u57 (R u42 Z2067 42) 57),Z3326⟩,⟨Z721,Z1504,(R Z2378 u106 106),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z396,Z4077,Z396,Z396⟩,(R u85 Z1105 85),(R u101 Z1939 101),(R u121 Z3039 121)⟩,⟨Z546,(R u121 Z1280 121),Z2170,Z3428⟩,⟨Z777,Z1525,(R u79 Z2417 79),Z3793⟩⟩,⟨⟨⟨Z146,Z4003,Z146,Z146⟩,Z982,(R Z1788 u36 36),Z2806⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1145 21),(R u101 Z1986 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1341,(R u37 Z2287 37),Z3501⟩,⟨(R u79 Z806 79),Z1546,(R Z2487 u108 108),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z849 1) 21),(R u79 Z1596 79),(R Z2593 u116 116)⟩,⟨⟨(R u100 Z186 100),Z4035,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1876 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨Z480,Z1214,(R u120 Z2047 120),(R u120 Z3304 120)⟩,⟨Z683,(R u21 Z1461 21),(R u42 Z2348 42),Z3612⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,(R Z1653 u92 92),(R Z2645 u116 116)⟩,⟨⟨(R u79 Z343 79),Z4058,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨Z522,Z1235,(R u57 Z2080 57),Z3352⟩,⟨(R u79 Z754 79),Z1511,Z2383,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,(R u42 Z1729 42),Z2770⟩,⟨⟨Z404,Z4086,Z404,Z404⟩,(R u85 Z1109 85),Z1958,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u79 Z551 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3447⟩,⟨Z791,Z1532,Z2435,Z3816⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,Z988,(R u100 Z1800 100),(R u120 Z2838 120)⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z3200⟩,⟨(R (R Z615 u92 92) u108 108),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3521⟩,⟨(R u79 Z810 79),Z1551,Z2537,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z875 65) 85),Z1609,(R u52 Z2600 52)⟩,⟨⟨Z284,Z4041,Z284,Z284⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨Z496,(R u120 Z1218 120),(R u120 Z2051 120),(R (R Z3313 u124 124) u127 127)⟩,⟨Z700,(R u85 Z1481 85),Z2359,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R Z1657 u92 92),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨(R Z534 u15 15),(R u57 Z1248 57),(R Z2112 u106 106),Z3380⟩,⟨(R u79 Z764 79),Z1515,(R u63 Z2390 63),Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,Z968,(R u100 Z1750 100),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z414 1),Z4090,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1129,(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z557 79),Z1331,(R Z2217 u108 108),Z3471⟩,⟨Z795,Z1538,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3822⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,(R u52 Z993 52),Z1811,(R Z2858 u127 127)⟩,⟨⟨Z465,Z4136,Z465,Z465⟩,(R u85 Z1170 85),(R u101 Z2000 101),Z3207⟩,⟨(R (R Z640 u5 5) u15 15),Z1387,(R u42 Z2330 42),Z3545⟩,⟨Z814,Z1558,(R u52 Z2545 52),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z819,(R Z1574 u15 15),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z178,Z4025,Z178,Z178⟩,Z1016,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2900 120)⟩,⟨⟨Z473,Z4146,Z473,Z473⟩,Z1190,(R (R Z2032 u36 36) u56 56),(R u63 Z3226 63)⟩,⟨Z651,(R Z1392 u92 92),(R u42 Z2340 42),Z3561⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,Z900,Z1634,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u121 Z2930 121)⟩,⟨(R Z509 u106 106),(R u120 Z1223 120),(R u120 (R u100 Z2056 100) 120),Z3322⟩,⟨Z718,Z1500,Z2375,Z3661⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z932,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z379 u136 136),Z4072,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u121 Z2977 121)⟩,⟨(R u79 Z543 79),(R u121 Z1271 121),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3424⟩,⟨(R u79 Z774 79),Z1520,(R u79 Z2412 79),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z979,Z1765,Z2796⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R u37 Z1974 37),Z3178⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1338 u92 92),Z2222,Z3495⟩,⟨(R Z801 u15 15),Z1543,(R Z2484 u108 108),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3921,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R u79 Z1585 79),(R Z2590 u116 116)⟩,⟨⟨(R u100 Z183 100),Z4029,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1037 u92 92) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u42 Z477 42),Z4158,(R u42 Z477 42),(R u42 Z477 42)⟩,(R Z1204 u56 56),(R u100 Z2044 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z669 u69 69),(R u21 Z1452 21),Z2345,Z3604⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,Z1646,(R Z2642 u116 116)⟩,⟨⟨(R u79 Z331 79),Z4055,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u121 Z2934 121)⟩,⟨Z516,(R u120 Z1227 120),(R u57 (R u42 Z2070 42) 57),Z3327⟩,⟨Z722,Z1506,(R Z2380 u106 106),Z3668⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,Z944,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,(R u85 Z1106 85),(R u101 Z1940 101),(R u121 Z3040 121)⟩,⟨Z547,Z1288,Z2188,Z3430⟩,⟨Z788,Z1527,(R u79 Z2421 79),Z3794⟩⟩,⟨⟨⟨Z149,Z4004,Z149,Z149⟩,Z983,(R u100 Z1796 100),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z612 u92 92),Z1353,(R Z2299 u173 173),Z3505⟩,⟨(R u79 Z807 79),Z1547,Z2488,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1601 u127 127),Z2594⟩,⟨⟨(R u100 Z187 100),Z4036,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1878 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨Z486,(R u120 Z1215 120),(R u100 Z2048 100),(R u120 Z3305 120)⟩,⟨Z684,(R Z1470 u157 157),Z2349,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R Z1654 u92 92),Z2646⟩,⟨⟨(R u79 Z344 79),Z4059,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1076,(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨Z528,(R u57 Z1239 57),(R u121 Z2102 121),Z3353⟩,⟨(R u79 Z755 79),Z1512,(R u63 Z2385 63),Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,(R u42 Z1730 42),Z2771⟩,⟨⟨Z405,Z4087,Z405,Z405⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R u57 Z3111 57)⟩,⟨Z554,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3449⟩,⟨Z792,Z1533,Z2437,Z3817⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4013,(R Z164 u36 36),(R Z164 u36 36)⟩,Z989,(R u100 Z1801 100),(R u120 Z2839 120)⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,(R u85 Z1167 85),(R u101 Z1997 101),Z3204⟩,⟨(R (R Z616 u92 92) u108 108),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3522⟩,⟨(R u79 Z811 79),Z1553,Z2541,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u52 Z2601 52)⟩,⟨⟨Z285,Z4042,Z285,Z285⟩,(R u21 Z1052 21),(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨Z497,Z1219,Z2052,Z3317⟩,⟨Z702,(R u85 Z1482 85),Z2365,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R Z1658 u92 92),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨⟨Z372,Z4066,Z372,Z372⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨(R Z538 u15 15),(R u57 Z1251 57),(R u42 Z2126 42),Z3390⟩,⟨(R u79 Z767 79),Z1516,(R u63 Z2394 63),Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,(R u100 Z1751 100),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨Z558,Z1334,(R Z2218 u108 108),Z3473⟩,⟨Z796,Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4019,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1001,Z1817,(R u120 Z2887 120)⟩,⟨⟨(R u42 Z469 42),Z4139,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1171 85),Z2009,Z3208⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1388 u92 92),Z2332,Z3546⟩,⟨Z815,(R u63 Z1560 63),Z2551,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,Z820,Z1580,Z2573⟩,⟨⟨(R u100 Z180 100),Z4026,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1021,(R (R u100 Z1866 100) u108 108),(R u120 Z2901 120)⟩,⟨⟨(R u42 Z474 42),Z4148,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1193,(R (R Z2034 u36 36) u56 56),(R u63 Z3227 63)⟩,⟨(R u79 Z656 79),Z1393,(R u42 Z2341 42),Z3598⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3938,(R u1 Z40 1),(R u1 Z40 1)⟩,Z901,Z1635,Z2637⟩,⟨⟨(R Z296 u69 69),Z4050,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u121 Z2931 121)⟩,⟨(R Z510 u106 106),(R u120 Z1224 120),(R u120 Z2057 120),Z3323⟩,⟨Z719,Z1501,(R Z2376 u106 106),Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,Z934,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z380,Z4073,Z380,Z380⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u121 Z2979 121)⟩,⟨(R u79 Z544 79),(R u121 Z1274 121),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3425⟩,⟨(R u79 Z775 79),Z1521,Z2413,Z3773⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,Z980,Z1782,Z2797⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1143 21),(R Z1983 u167 167),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1339,Z2276,Z3496⟩,⟨(R u79 Z804 79),Z1544,Z2485,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z842 1) 21),(R u79 Z1587 79),(R Z2591 u116 116)⟩,⟨⟨Z184,Z4032,Z184,Z184⟩,(R Z1038 u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u42 Z478 42),Z4159,(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1205 u56 56),(R u120 Z2045 120),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z671,(R u21 Z1456 21),(R u42 Z2346 42),Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1647,(R Z2643 u116 116)⟩,⟨⟨(R u79 Z334 79),Z4056,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨Z520,(R u120 Z1228 120),(R u57 (R u42 Z2074 42) 57),Z3328⟩,⟨Z723,Z1507,(R Z2381 u106 106),Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,Z945,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z4084,Z401,Z401⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u121 Z3041 121)⟩,⟨Z548,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3445⟩,⟨Z789,Z1529,(R u79 Z2426 79),Z3795⟩⟩,⟨⟨⟨Z152,Z4006,Z152,Z152⟩,Z985,(R u100 Z1797 100),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u108 108),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3517⟩,⟨(R u79 Z808 79),Z1548,Z2511,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z868 65) 85),Z1606,(R u52 Z2595 52)⟩,⟨⟨Z188,Z4037,Z188,Z188⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨Z488,Z1216,(R u120 (R u100 Z2049 100) 120),Z3306⟩,⟨Z687,(R u85 Z1475 85),Z2353,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,Z925,(R Z1655 u92 92),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u79 Z346 79),Z4060,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨Z532,(R u57 Z1242 57),(R u121 Z2106 121),Z3357⟩,⟨(R u79 Z760 79),Z1513,Z2387,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3989,(R u65 Z116 65),(R u65 Z116 65)⟩,Z959,(R u42 Z1732 42),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u57 Z3112 57)⟩,⟨(R u79 Z555 79),(R (R Z1313 u58 58) u154 154),Z2211,Z3469⟩,⟨Z793,Z1536,Z2439,Z3820⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4014,(R Z165 u36 36),(R Z165 u36 36)⟩,Z990,Z1808,(R u120 Z2842 120)⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,(R u85 Z1168 85),(R u101 Z1998 101),Z3205⟩,⟨(R (R Z617 u92 92) u108 108),Z1384,Z2325,Z3524⟩,⟨(R u79 Z812 79),Z1554,(R u52 Z2542 52),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3932,Z35,Z35⟩,Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u52 Z2604 52)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u21 Z1057 21),(R u101 Z1890 101),(R u57 Z2927 57)⟩,⟨Z499,Z1220,(R u120 Z2053 120),Z3318⟩,⟨Z704,(R u85 Z1487 85),Z2369,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,Z929,Z1659,Z2700⟩,⟨⟨(R Z374 u136 136),Z4069,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1082 21),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨(R u79 Z539 79),Z1256,(R u42 Z2135 42),Z3412⟩,⟨(R u79 Z771 79),Z1517,(R u63 Z2399 63),Z3755⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u100 Z1754 100),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z421 1),Z4092,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R u121 Z3138 121)⟩,⟨Z562,(R Z1335 u92 92),(R Z2219 u108 108),Z3475⟩,⟨Z797,Z1540,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨Z175,Z4020,Z175,Z175⟩,(R u52 Z1005 52),(R u100 Z1845 100),(R u120 Z2889 120)⟩,⟨⟨Z470,Z4141,Z470,Z470⟩,Z1180,Z2011,Z3209⟩,⟨(R u79 Z645 79),(R Z1389 u92 92),Z2333,Z3550⟩,⟨Z816,(R u63 Z1562 63),(R u52 Z2553 52),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
