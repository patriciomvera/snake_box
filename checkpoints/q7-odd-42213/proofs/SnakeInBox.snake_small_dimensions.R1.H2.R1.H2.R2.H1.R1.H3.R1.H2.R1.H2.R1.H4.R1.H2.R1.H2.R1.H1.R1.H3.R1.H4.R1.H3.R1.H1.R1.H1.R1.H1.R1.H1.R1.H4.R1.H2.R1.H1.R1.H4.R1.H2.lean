import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2745328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925204) (lf 57349) (lf 57349)) (lf 468400752277372936) (lf 1925327) (lf 69827243663423)) (node (lf 11342585993) (lf 11879702671) (lf 14832853147) (lf 3227943)) (node (lf 47832446984211) (lf 30239925518358) (lf 1892455) (lf 3277179)) (node (lf 10805813393) (lf 11732696719070832541742) (lf 140203773452495) (lf 17046986878))) (node (node (node (lf 1089541) (lf 983136) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 15906480325) (lf 9408965512754617893054)) (node (lf 1216014783430647814) (lf 3288703017) (lf 68725718556749) (lf 3326269)) (node (lf 1270046982634954770) (lf 101717040857256) (lf 1908841) (lf 9664659472)) (node (lf 55528894308389) (lf 4161142816) (lf 1007667) (lf 12080144436))) (node (node (node (lf 1105927) (lf 16912449643) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14966972615) (lf 3227913)) (node (lf 7674638247921714299016) (lf 3959840787) (lf 17114587355) (lf 3195211)) (node (lf 3394471143134332141580) (lf 4094124085) (lf 1925227) (lf 15771861020)) (node (lf 125906229436549) (lf 15369543813) (lf 16577781943) (lf 12214599734))) (node (node (lf 1188959098322862084) (lf 12684992653) (lf 51132995510293) (lf 3162395)) (node (lf 46731190509587) (lf 32988905898004) (lf 59930162520133) (lf 3342687)) (node (lf 14966546575) (lf 139100906021045) (lf 68726792429613) (lf 1335382)) (node (lf 100617059377319) (lf 1908945) (lf 68727731888189) (lf 15435874371)))) (node (node (node (node (lf 548883) (lf 786518) (lf 548883) (lf 548883)) (lf 101716705222823) (lf 1679437) (lf 69827176546366)) (node (lf 24740957921293) (lf 16040452263) (lf 1810525) (lf 3162411)) (node (lf 1237139) (lf 105015777091751) (lf 56631493189671) (lf 9663963152)) (node (lf 303139) (lf 12819292335) (lf 1076488969238724782) (lf 13087604776))) (node (node (node (lf 2483200005) (lf 15301697636) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 8707854109071898083468) (lf 3187075)) (node (lf 11745222791) (lf 401449) (lf 139103053766813) (lf 3178821)) (node (lf 12550643867) (lf 4228341811) (lf 8121032807) (lf 10940022812)) (node (lf 55528894275589) (lf 581699) (lf 2023651) (lf 12080382004))) (node (node (node (lf 2617434119) (lf 16912449656) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 8781650092566125265038) (lf 3244301)) (node (lf 1543675923) (lf 12148170899) (lf 53332690051105) (lf 3342667)) (node (lf 121506572230797) (lf 68723570860061) (lf 1007723) (lf 11274616867)) (node (lf 1368103) (lf 56630687883271) (lf 8389615675) (lf 15772074038))) (node (node (lf 9731907719) (lf 1433647) (lf 50583239688212) (lf 3178785)) (node (lf 46732801187861) (lf 846777897163571364) (lf 57731139018789) (lf 3309923)) (node (lf 999887088542466190) (lf 139100905971869) (lf 139104127393965) (lf 15302156388)) (node (lf 127005875314855) (lf 876621) (lf 563017030879117372) (lf 1925315)))) (node (node (node (node (lf 1335429) (lf 1925206) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 6241755205) (lf 141304358887615)) (node (lf 95117487743109) (lf 8781505959783715618958) (lf 68725718605909) (lf 3309867)) (node (lf 12282159239) (lf 9076653869361651925142) (lf 468430992672604198) (lf 100065222246416)) (node (lf 1351843) (lf 1144019321196298414) (lf 7315726385) (lf 125355600674856))) (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 7449747535) (lf 3252619)) (node (lf 1187857) (lf 97318457409704) (lf 53332690034775) (lf 3342661)) (node (lf 1286173) (lf 12685107355) (lf 7047258153) (lf 10469531676)) (node (lf 99517413531813) (lf 1728707) (lf 2056403) (lf 15772057652))) (node (node (lf 11208302727) (lf 3984766962290204639244) (lf 6510223437) (lf 3277077)) (node (lf 10134659219) (lf 6863008549520194945170) (lf 53332622934048) (lf 3277149)) (node (lf 8117414157133615939724) (lf 4094009373) (lf 2056427) (lf 12214255651)) (node (lf 30239321546759) (lf 15503777927) (lf 114248139091603012690067514) (lf 688195))) (node (node (lf 9731907717) (lf 4228243495) (lf 5839044630) (lf 3178789)) (node (lf 10537312403) (lf 846777897163456660) (lf 468429893160960036) (lf 3285391)) (node (lf 999903581216882830) (lf 1564735) (lf 8523735143) (lf 1925155)) (node (lf 127005875298439) (lf 876635) (lf 141304224653501) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 15301640288) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 6241755149) (lf 9445881521099734106302)) (node (lf 112710479093893) (lf 3288719401) (lf 53332555767837) (lf 3309875)) (node (lf 12416376969) (lf 101717107974313) (lf 8781695141208057757862) (lf 9664380944)) (node (lf 1351717) (lf 4094042145) (lf 60480387940400) (lf 11275272232))) (node (node (node (lf 11074183301) (lf 138553901154406) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 7449862223) (lf 3326211)) (node (lf 2951695242168969052172) (lf 3959857203) (lf 69825498701903) (lf 3260743)) (node (lf 51129505521685) (lf 12550824091) (lf 128108608659625) (lf 10469769244)) (node (lf 125906229469349) (lf 55531042021381) (lf 1728691) (lf 12214362166))) (node (node (lf 13355901063) (lf 15906250925) (lf 14027448465) (lf 3227927)) (node (lf 14161240211) (lf 33538661720085) (lf 6913040483) (lf 3244383)) (node (lf 10403111055) (lf 68723570810909) (lf 7315693613) (lf 1335363)) (node (lf 56628540137479) (lf 15637995657) (lf 17114816731) (lf 786499))) (node (node (lf 1122437) (lf 7449600047) (lf 8255152219) (lf 3309861)) (node (lf 12147990677) (lf 30239992635415) (lf 1062977070778040484) (lf 3162491)) (node (lf 6509830173) (lf 8523341879) (lf 8523735087) (lf 1335416)) (node (lf 26940786663461) (lf 1794253) (lf 1153060609606779068) (lf 786516))))) (node (node (node (node (node (lf 155653) (lf 983124) (lf 155653) (lf 155653)) (lf 468400752277356552) (lf 1794243) (lf 69827243532351)) (node (lf 1384585) (lf 16040468655) (lf 14967070875) (lf 3260711)) (node (lf 47832446984199) (lf 34088551759894) (lf 61029942616135) (lf 3309947)) (node (lf 1319057) (lf 12819325111) (lf 140203773452463) (lf 98967321215016))) (node (node (node (lf 1409359877) (lf 16912449632) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 13758931085) (lf 2105598)) (node (lf 9731956871) (lf 3288702993) (lf 51132995575837) (lf 3277119)) (node (lf 1270064576834273307) (lf 4228358203) (lf 7047274597) (lf 138548129792016)) (node (lf 55528088969221) (lf 4026925088) (lf 811059) (lf 13087703092))) (node (node (node (lf 1543577607) (lf 16913358972) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 16040714439) (lf 3293449)) (node (lf 7674638256168252850312) (lf 92484965266054652776169490) (lf 17114587343) (lf 3244363)) (node (lf 3394471143134332092428) (lf 4094124061) (lf 893035) (lf 10469965852)) (node (lf 6641602578041397330052) (lf 1026932878448541828) (lf 2056315) (lf 125356540198966))) (node (node (lf 1188972292462395396) (lf 15906349229) (lf 6174711876) (lf 3244315)) (node (lf 46732801122323) (lf 99517816152213) (lf 59930162520101) (lf 3162467)) (node (lf 14966841499) (lf 139100906021021) (lf 110016824868412175078228012) (lf 786467)) (node (lf 96218610196615) (lf 1044949476048404616) (lf 68727664902236) (lf 876611)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640278) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 5436448837) (lf 69827176415294)) (node (lf 9887652997286160605188) (lf 12819226767) (lf 53332555817045) (lf 3195179)) (node (lf 12282159251) (lf 101717107859607) (lf 61029808136231) (lf 10939924496)) (node (lf 319523) (lf 140200551833775) (lf 1144045712696787118) (lf 11274977320))) (node (node (node (lf 4630683653) (lf 15772450916) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 1695823) (lf 3195139)) (node (lf 13892706439) (lf 401425) (lf 139103053652125) (lf 3227973)) (node (lf 14698127515) (lf 4228341787) (lf 7047274537) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 811075) (lf 2023635) (lf 125356405981236))) (node (node (node (lf 4764917767) (lf 17046683768) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 1712209) (lf 3244303)) (node (lf 3422724115) (lf 12550856883) (lf 53332689952801) (lf 3178833)) (node (lf 6936696433977169445004) (lf 4094074925) (lf 1941739) (lf 11275624488)) (node (lf 30239724216359) (lf 12027664488512300269574) (lf 8523833435) (lf 12214796342))) (node (node (lf 11342520455) (lf 3288719399) (lf 52232641372183) (lf 3211553)) (node (lf 46732801122309) (lf 846777897163571348) (lf 59930162274341) (lf 3342691)) (node (lf 999903581619568790) (lf 139100905906333) (lf 1067481769849749676) (lf 15435874339)) (node (lf 127004935774343) (lf 745551) (lf 68726725247036) (lf 983107)))) (node (node (node (node (lf 1597573) (lf 983126) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 7315497029) (lf 141304358756543)) (node (lf 95118293082253) (lf 1450033) (lf 51133398294557) (lf 3326251)) (node (lf 12282159251) (lf 9076626847213796245654) (lf 495453140528185382) (lf 9664225296)) (node (lf 1368227) (lf 4228358193) (lf 7315529777) (lf 126455112319016))) (node (node (node (lf 11074084997) (lf 15435915366) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 6375989319) (lf 3260675)) (node (lf 26940249612297) (lf 97318457409680) (lf 69825498701915) (lf 3162439)) (node (lf 33537051025429) (lf 16845873339) (lf 66527500738601) (lf 13087506460)) (node (lf 95119098552453) (lf 1859779) (lf 2056371) (lf 12080578612))) (node (node (lf 11208351879) (lf 11879686309) (lf 53331750395921) (lf 3293461)) (node (lf 14161191059) (lf 1482805) (lf 53332622835744) (lf 3342685)) (node (lf 8117414157133615890572) (lf 8389107757) (lf 1941613) (lf 12215148598)) (node (lf 56628540153895) (lf 1630405) (lf 17114833147) (lf 1597524))) (node (node (lf 92918464454789) (lf 3154436111) (lf 51682885550102) (lf 3195173)) (node (lf 12147925139) (lf 1499191) (lf 486444291670442020) (lf 3309935)) (node (lf 1318945) (lf 4228341815) (lf 7449927759) (lf 1335403)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 141304224522429) (lf 17046683715)))) (node (node (node (node (lf 1335443) (lf 15435874400) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 3984911095072614285324) (lf 9445881521099733975230)) (node (lf 112711552966797) (lf 401455) (lf 68725987057741) (lf 3195197)) (node (lf 1515671) (lf 12416639157) (lf 9076843046387410583718) (lf 9664462864)) (node (lf 29140078370853) (lf 34088887386144) (lf 60480119504944) (lf 138549740404776))) (node (node (node (lf 13221666949) (lf 139653412798566) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 6375989263) (lf 3350935)) (node (lf 114910844559501) (lf 3557187603) (lf 69825364451415) (lf 3293511)) (node (lf 51131384602653) (lf 16845856923) (lf 15638257833) (lf 125354795368476)) (node (lf 125905424130181) (lf 11953868503918561476612) (lf 1126035161941164210) (lf 13087719478))) (node (node (lf 13356032135) (lf 12684992677) (lf 14027432081) (lf 3277079)) (node (lf 7748434236364146507923) (lf 32988906012708) (lf 106993846205060452603936802) (lf 3277151)) (node (lf 12819062935) (lf 68723570745373) (lf 8389501005) (lf 688163)) (node (lf 88858040197222780681601030) (lf 1712325) (lf 17114816699) (lf 1597536))) (node (node (lf 11342520453) (lf 4058562945784431820814) (lf 8255168603) (lf 3326245)) (node (lf 12147925125) (lf 34638307581975) (lf 1044961022799544484) (lf 3187075)) (node (lf 6509830161) (lf 8523341871) (lf 69826438291535) (lf 16912449571)) (node (lf 216195324652584968) (lf 1925325) (lf 1139548160517701820) (lf 15301640276))))) (node (node (node (node (node (lf 548869) (lf 16912449620) (lf 548869) (lf 548869)) (lf 97318121824421) (lf 1925339) (lf 69826438225983)) (node (lf 1155085) (lf 12819226791) (lf 14698569883) (lf 3309863)) (node (lf 1252030384766599174) (lf 279253416822489110) (lf 57731273252903) (lf 3342715)) (node (lf 10805813393) (lf 140200551866551) (lf 131407143362735) (lf 100066832859176))) (node (node (node (lf 2483101701) (lf 17046683744) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 15906611405) (lf 2105596)) (node (lf 11745239183) (lf 401453) (lf 68725718556701) (lf 3326271)) (node (lf 1270064576834265106) (lf 4094124083) (lf 66527500755045) (lf 139647641436176)) (node (lf 29140078338053) (lf 1597507) (lf 8188084274) (lf 12080283700))) (node (node (node (lf 2617319431) (lf 17046683755) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 16040845519) (lf 3326217)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 139652943790286) (lf 3260747)) (node (lf 86322065875085) (lf 8389107771) (lf 909419) (lf 138548935098396)) (node (lf 8412490009117514285188) (lf 1630279) (lf 8523849851) (lf 126456051843126))) (node (node (lf 9731907719) (lf 15906218125) (lf 6174711828) (lf 3293467)) (node (lf 29139004465157) (lf 103916265447589) (lf 55531981545509) (lf 3195235)) (node (lf 14966841495) (lf 103915996946589) (lf 139104127590605) (lf 1335392)) (node (lf 127005338443943) (lf 647245) (lf 68727664902204) (lf 1925187)))) (node (node (node (node (lf 1106053) (lf 15435874390) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 6241787981) (lf 69826371108926)) (node (lf 9887797112474236461060) (lf 16040583343) (lf 68725987057755) (lf 3244331)) (node (lf 1237127) (lf 7010591510958326464662) (lf 495453140528414790) (lf 92368640737296)) (node (lf 417827) (lf 17114325175) (lf 7449976881) (lf 11274993704))) (node (node (node (lf 4630814725) (lf 15301804132) (lf 4630814725) (lf 4630814725)) (lf 483363) (lf 5436465223) (lf 3219847)) (node (lf 13892968591) (lf 97318524493969) (lf 138553297944780) (lf 3260741)) (node (lf 14698373275) (lf 8254906427) (lf 66527500754985) (lf 98966515908636)) (node (lf 88255274414891845003001860) (lf 1614019) (lf 2023603) (lf 126455917625396))) (node (node (node (lf 4765048839) (lf 139654889193596) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 6510223439) (lf 3178773)) (node (lf 3422740499) (lf 12282388627) (lf 53332555735073) (lf 3178845)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 1958123) (lf 12080021539)) (node (lf 25841275035655) (lf 12027736546106338197510) (lf 8523833403) (lf 138550679928886))) (node (node (lf 1122439) (lf 4228259887) (lf 6308945990) (lf 3244321)) (node (lf 10182836931262867980292) (lf 828761849185206420) (lf 486445941139456068) (lf 3309933)) (node (lf 999903581619568782) (lf 1135011022429913260) (lf 1135037413930401964) (lf 15436374118)) (node (lf 127005875364007) (lf 876623) (lf 141304224768221) (lf 1597560)))) (node (node (node (node (lf 1204359) (lf 16912449622) (lf 1204359) (lf 1204359)) (lf 101716705222793) (lf 5167947789) (lf 140204578824383)) (node (lf 112710479126669) (lf 3288719401) (lf 53332555767885) (lf 3227955)) (node (lf 12282159239) (lf 9076653869361651826838) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 1466531) (lf 4228358177) (lf 60480388137040) (lf 11275165736))) (node (node (node (lf 11074117765) (lf 15772467302) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 7449731143) (lf 3293443)) (node (lf 1771031555610981269512) (lf 1466419) (lf 53332690001999) (lf 3211591)) (node (lf 51131384569883) (lf 12819325083) (lf 8121032745) (lf 10469670940)) (node (lf 125905692598437) (lf 1613893) (lf 1859795) (lf 138550545711156))) (node (node (lf 13355835527) (lf 12685025453) (lf 6510223377) (lf 3326229)) (node (lf 14161207443) (lf 33538661834773) (lf 53332488618016) (lf 3162463)) (node (lf 14966595735) (lf 8389107741) (lf 8389501029) (lf 548899)) (node (lf 56627600613383) (lf 13356277897) (lf 16980599003) (lf 704579))) (node (node (lf 9731907717) (lf 7449468967) (lf 1794139) (lf 3227941)) (node (lf 99516339626131) (lf 34638307680295) (lf 486445941139210276) (lf 3342703)) (node (lf 2214830097) (lf 8523341883) (lf 7449927727) (lf 1925283)) (node (lf 8486322024707295297670) (lf 1695949) (lf 1153060609606910172) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 876640) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 14832771277) (lf 9445881521099197104318)) (node (lf 918828891648401540) (lf 3288703017) (lf 53332555702301) (lf 3277117)) (node (lf 1515669) (lf 12416639145) (lf 9076870068535266164902) (lf 125353990062096)) (node (lf 55528357437477) (lf 4161241136) (lf 59380607877168) (lf 139649252048936))) (node (node (node (lf 13221798021) (lf 983147) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 14966989007) (lf 3178761)) (node (lf 6493974569610265067656) (lf 3959873587) (lf 69825364418639) (lf 3342663)) (node (lf 33537050976269) (lf 9224227824150620029082) (lf 15638241449) (lf 126454307012636)) (node (lf 99517413499013) (lf 11953940561512599404548) (lf 17114783975) (lf 12214501430))) (node (node (lf 7305658333200028598407) (lf 11611185293) (lf 14698569875) (lf 3293463)) (node (lf 1220629) (lf 32988906012692) (lf 15504023779) (lf 3293535)) (node (lf 14966546583) (lf 95509714816837451367415836) (lf 8389500973) (lf 1335380)) (node (lf 88859811084653856798556166) (lf 1908933) (lf 2072701) (lf 15301640259))) (node (node (lf 11342585993) (lf 11879702695) (lf 549490837760466970) (lf 3162407)) (node (lf 99516339626117) (lf 34088551858214) (lf 1062975421309026468) (lf 3195259)) (node (lf 1297089471455658000) (lf 69823216705591) (lf 69826438291503) (lf 16912769148)) (node (lf 468400752277372964) (lf 1695939) (lf 1153060608667254972) (lf 15435874388))))) (node (node (node (node (node (lf 155655) (lf 17046683732) (lf 155655) (lf 155655)) (lf 128104447402149) (lf 1053962173398220994) (lf 69827176546398)) (node (lf 15944059559941) (lf 11745419407) (lf 9224371956933029675162) (lf 3326247)) (node (lf 1252047976952643590) (lf 101717107957927) (lf 61029808365639) (lf 85771570872336)) (node (lf 1335331) (lf 17114325179) (lf 140203773255855) (lf 11274838056))) (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 15906480269) (lf 3162371)) (node (lf 13892722831) (lf 3288670225) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 10537361555) (lf 8254890043) (lf 57731273498665) (lf 10469269532)) (node (lf 55528894341157) (lf 565315) (lf 2056439) (lf 12080300084))) (node (node (node (lf 4764803079) (lf 17047576702) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 16040714383) (lf 3178765)) (node (lf 1204243) (lf 12550840499) (lf 53332690051153) (lf 3293515)) (node (lf 103914386186381) (lf 68723570860085) (lf 876643) (lf 139648446742556)) (node (lf 8412526040113556504708) (lf 56630687948871) (lf 8389615707) (lf 12214689846))) (node (node (lf 92918464454791) (lf 8707709976289488437388) (lf 5704810516) (lf 3326235)) (node (lf 46731190509573) (lf 101716973625493) (lf 59930430971973) (lf 3228003)) (node (lf 855771900466610318) (lf 139100905971885) (lf 139104127590573) (lf 15301640227)) (node (lf 100616656707719) (lf 745549) (lf 68727664771132) (lf 1597547)))) (node (node (node (node (lf 1204357) (lf 876630) (lf 1204357) (lf 1204357)) (lf 101716705222821) (lf 7315529805) (lf 141304358887647)) (node (lf 86321394720901) (lf 16040452239) (lf 53332555816989) (lf 3260715)) (node (lf 1499287) (lf 9076653869361651925158) (lf 495453140528414758) (lf 98965710602256)) (node (lf 811043) (lf 17114325167) (lf 7449747505) (lf 11275075624))) (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 876603) (lf 6376005711) (lf 3227907)) (node (lf 927837190414786694) (lf 97318390276241) (lf 1826911) (lf 3293509)) (node (lf 981886983818403986) (lf 12819341499) (lf 8121032805) (lf 100066027552796)) (node (lf 88255274414894044026257412) (lf 1630403) (lf 2056419) (lf 12080472116))) (node (node (lf 10134560903) (lf 7315365933) (lf 53331750412305) (lf 3227925)) (node (lf 225194276496244755) (lf 12550824083) (lf 53332622934096) (lf 3244381)) (node (lf 8117414157133615939732) (lf 8389107765) (lf 1925347) (lf 12080930868)) (node (lf 56628003282983) (lf 15503843527) (lf 8255135803) (lf 139650191573046))) (node (node (lf 11342520455) (lf 7449485359) (lf 6308945942) (lf 3326241)) (node (lf 10182981046450943836164) (lf 846776247694688404) (lf 486445941139456036) (lf 3342701)) (node (lf 999903581619536014) (lf 1135011022429847708) (lf 1957999) (lf 876579)) (node (lf 127005338427527) (lf 745539) (lf 141304224653533) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 17046683734) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 7315628109) (lf 9445881521099734106334)) (node (lf 95118293049477) (lf 26941189333009) (lf 68725987057749) (lf 3277107)) (node (lf 1237141) (lf 9076653868811560468630) (lf 9076870068535266394278) (lf 9664364560)) (node (lf 1859747) (lf 4228259873) (lf 60480388137008) (lf 15771959336))) (node (node (node (lf 13221601413) (lf 15436021862) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 5302181903) (lf 3318163)) (node (lf 2951695233922430500872) (lf 3691421747) (lf 69825498701911) (lf 3227975)) (node (lf 33537319477269) (lf 16845889723) (lf 15638257893) (lf 10469687324)) (node (lf 99517145063557) (lf 55531042086981) (lf 1859763) (lf 139650057355316))) (node (node (lf 11208417415) (lf 11879686285) (lf 12396644407632502292496) (lf 3211543)) (node (lf 12013756563) (lf 29140480991253) (lf 1859683) (lf 3211615)) (node (lf 14966595727) (lf 68723570810925) (lf 7315693645) (lf 1597475)) (node (lf 56628540203047) (lf 1908935) (lf 16980598971) (lf 1597526))) (node (node (lf 11342520453) (lf 4228243471) (lf 6376104027) (lf 3260709)) (node (lf 10537312389) (lf 34638307680279) (lf 1062977070778040516) (lf 3252619)) (node (lf 53328528777233) (lf 4228309039) (lf 8523735119) (lf 983075)) (node (lf 1384489) (lf 1679555) (lf 1153060609606910140) (lf 704596)))) (node (node (node (node (lf 873787397950718084) (lf 1925216) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 14832738501) (lf 9445881518900173848766)) (node (lf 1171471) (lf 26941055115281) (lf 68725987057693) (lf 3309885)) (node (lf 828750302433935496) (lf 12416622761) (lf 9076870067985174806694) (lf 15771762704)) (node (lf 29139809902597) (lf 4161241120) (lf 1007715) (lf 100067638165556))) (node (node (node (lf 7231862348606289805445) (lf 1925240) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 16040730831) (lf 3211529)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 12913288357932669026382) (lf 3162443)) (node (lf 51131384569877) (lf 1548349) (lf 128108541542568) (lf 10469859356)) (node (lf 125906229502117) (lf 15369609413) (lf 17114783927) (lf 12214517814))) (node (node (lf 1122313) (lf 15906218149) (lf 119860928987282) (lf 3326231)) (node (lf 29139004465171) (lf 29140413874196) (lf 1876069) (lf 3318163)) (node (lf 12819062927) (lf 103916399665309) (lf 68726792429645) (lf 704547)) (node (lf 88859811120685952352403462) (lf 1613961) (lf 68727732019293) (lf 15302418532))) (node (node (lf 1187977) (lf 12819243183) (lf 14967087323) (lf 3211559)) (node (lf 1237015) (lf 34088551858198) (lf 1062977070777794724) (lf 3219847)) (node (lf 1319069) (lf 69823216672815) (lf 110621361574202983892762670) (lf 17046683683)) (node (lf 468396903785332744) (lf 1794255) (lf 2089087) (lf 876628))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b22e8c5490ba1 0x1f12427c3c7096a 0x16b418a48518a52 0xd94178430d861a) (w 0xc4218ac0fd037a 0x6dc1784853858a 0x1714305485581fa 0x3dc07c81c290af)) (q (w 0x96c12e814a90b3 0x216e29d83e284bb 0xbf204ec4230139 0xa3c057485d8396) (w 0x16b42db851690bf 0x218e2b8860890c3 0x182c432c5a105fd 0x21a615b82fe90cf))) (q (q (w 0x21ae09380f50295 0x21b6084810d003d 0x21be142830903e9 0x1432341c6f10d05) (w 0xc7c3cc487189b2 0x21d61c7823e90e7 0xc3243bc5290b35 0xe341884879871a)) (q (w 0x21cc3d9487b8b7e 0x21fe2e985f690fb 0x6c40dc882b047d 0xde430548818322) (w 0x221632b81049107 0xbaa443c17f02cd 0x9cc17e48898b5a 0x5fc0b4427384ee)))) (q (q (q (w 0x223615b82de9117 0x1224447c5530bf5 0x18de31b865c9123 0x1b1a32ec1c905f9) (w 0x8c41f986910dbe 0x225616482ea9127 0x1a4a44bc1b105e1 0xc42349c2310c76)) (q (w 0x79c18648998b7e 0x227616683109137 0x17e244fc5a309e1 0x1bdc32c48a186d2) (w 0x1cd407c87a48cb3 0x1e0c18e879e9147 0xc7c18d8784914b 0xc7439748a5914a))) (q (q (w 0x18ec32f48a78e56 0x8fa454c1050cbf 0x1fb400f48ab84a6 0xc743e347ed8ef2) (w 0xc743e548ad8f2a 0x22c625b84d2915f 0x8fa459c36905d5 0x64c1104385870a)) (q (w 0x154c2fe48b58322 0x22e62e5860a916f 0x8c245dc5bf0625 0x7ac11146918d22) (w 0x94c15948bd8a76 0xc3411182210716 0x1f5c43648bf83d2 0x1d7443648c18ec2))))) (q (q (q (q (w 0xb14459486d8fa6 0x230e0d082e09167 0xbf2462c2a90745 0x120c26248c786f2) (w 0x5bc0b384410907 0x232e2dc833c9193 0x18ba466c5d30c2d 0x233e005868d0dee)) (q (w 0x13dc27d825f0ad9 0xd841b3823e91a3 0x235601681fe91a7 0x2c315862d1109) (w 0x235e15b82da8c5b 0xbb246cc6f70d85 0x12dc23648db858a 0x237e2b284f691bb))) (q (q (w 0xbf2470c33f05d5 0xadc17e48e38b46 0xd8c1b5823e91cb 0x5a419a839091cf) (w 0x18ec31c433582de 0x18ee16480da8c73 0xbac1c1825b047d 0x23a6162885305da)) (q (w 0x13da475c2cb0b75 0x2252476c463076a 0x3d4459489581ea 0x23c60d081fc91df) (w 0xb2c11f48f38a62 0x23de07e88b291eb 0x239247cc5c50bc5 0x3a423248fb86f2)))) (q (q (q (w 0xd3c16e48fd8932 0x24061c6861891ff 0x1792481c5db047d 0x241e1a789058aba) (w 0x134a484c58d0bc9 0x15542f1490b88aa 0x18c4317800a921b 0x18c6094816a8c5f)) (q (w 0xc42487c4130bc5 0x24460c981ed11ea 0x8fa489c2c505d1 0x4a411f491583ca) (w 0x233e4678230922f 0x24660cc83b509f5 0x16ea48dc5a105b9 0x1a34118491d859e))) (q (q (w 0x247e2cf84ec8d1b 0x8fa361c6c307e5 0x18821afc36506be 0x4ac2434921895e) (w 0x8fa243c5d90982 0xaa44794923855e 0x249e12d82ea924b 0x54a06bc0d705a1)) (q (w 0x4a419e42d1811e 0x24ae2b384f89253 0x231c496c5a10c15 0x24c624a8462925f) (w 0x189e31486270015 0x1342314c49908c9 0xe3431049338932 0x240a49bc4af126b)))))) (q (q (q (q (q (w 0x130431049038aa2 0x24ee22e85ba9273 0x186249ec3b508c5 0xadc180493f8ba6) (w 0x250e1a785e49283 0x3124a2c127029d 0x179a4a3c093055e 0x19824a4c2dd0b42)) (q (w 0x12dc3ce46618df6 0x49c06d494b8f1a 0x25361c3862081b7 0x2fa4a7c10f023d) (w 0x242c388495180e2 0x2556095814e92a7 0xd644abc0e905b9 0xcec19c85ba92b3))) (q (q (w 0x254604789508677 0x2532198c33106d9 0xa1c057436d8bb6 0x256e15383a2929b) (w 0x220a4aec0d508bd 0x258625b895f8b8a 0x13ba4b1c5530b2d 0x16ea4b2c2df0b46)) (q (w 0x10142a787e912ba 0x1294232495d8aa2 0x16cc12982e892cf 0x5b24b4c2590bee) (w 0x294061496b815a 0x25be2b8860692db 0x8fa4b8c09302a5 0x37417549738b06)))) (q (q (q (w 0x25de25285e692eb 0x25e602c805b0625 0x162a4bdc19905e1 0x15f4449497d8886) (w 0x137428b497f8af6 0x260e2cf850c9303 0x147a4c2c5550bc9 0xbc24c3c56f078a)) (q (w 0x17142f3498981f2 0xc401982f09317 0x26362b785148063 0x210a4c7c129029d) (w 0x15c43fe49918bee 0x22ae13f88aa9327 0x37407c89670e85 0x265e2db82e8932b))) (q (q (w 0xbb24ccc5bd0a35 0x18e4005499b8b6e 0x2676052816e8c73 0xdba1c2c38b0709) (w 0x704176499f8472 0xdc42b786189343 0x2696144830e9347 0xb1442982850625)) (q (w 0x269e26c850e850b 0xbb24d4c5c110a5 0xdc41864927924e 0x26b630689ab8392) (w 0x25ea4d7c5710b2d 0x15bc310497b867e 0x26ce1c288529363 0x14424dac03502a5))))) (q (q (q (q (w 0xa1447449b789b2 0x26ce2df89b291d3 0x2f24dcc0a70891 0x26324ddc05100a6) (w 0x3a44b3498d878a 0xbfc1b8861a937b 0x1aaa4dfc5a10b86 0x23661de83f311b2)) (q (w 0x2706162810f10f5 0x240c11f83870c35 0x18742d3861e9387 0x1876223885e8b4f) (w 0x253201bc0370139 0x15342c4409d80a6 0xec61d8845e8b13 0x7d21e1c3ad0785))) (q (q (w 0x64c0f941f58326 0x117e2a6858a83e7 0x15b22b5c54b0ad5 0x6440e2456d8a96) (w 0x70e0c881c2838b 0x21ba0e3c191038d 0xce406b458b8326 0xce618d89c081af)) (q (w 0x25f230fc1911155 0x150c2b1485f8a9a 0x76e0c581da8ac7 0x7720efc18b03bd) (w 0x63416141dd8316 0x21660c888588587 0xf2a1dec3a70779 0xea41e643cb8752)))) (q (q (q (w 0xeee1d383ba879b 0x136a2bfc5450afd 0x6240d544db8a8e 0x6be0c481ae8357) (w 0x22f20d6c1890359 0x6144a8486f80de 0x22f61b389689157 0x25fa488c5c11221)) (q (w 0x18d4005494d8a8a 0x18ae315800a8c6b 0x8c2005c6330015 0x1a2c11846338d12) (w 0x8c634782308d13 0xb0a345c6950585 0x1a64161468f8d2e 0x1a5635f83f28587))) (q (q (w 0xfca34bc6c107e5 0x1b1c1f946998d8a 0xfce36483f28d7f 0x136a360c6e709b5) (w 0x1b9426d46c58dd6 0x1b2637484da8d8f 0x174226dc6e309b5 0x1c142e846e38e02)) (q (w 0x1b9e37e85d08dcb 0x1742374c7030ba1 0x1bec33e45d18df2 0x1ace37d86b28cfb) (w 0x18ca36ac6fb0da9 0x1bec34a46338df6 0x136e37d84da8d2b 0x19ca2e8c6fb0ba1))))))) (q (q (q (q (q (q (w 0x1bfc34d46738dfe 0x18ae37f862a8d37 0x1a5a344c6ff0d11 0x1bfc36346978dfe) (w 0x1b9e37f86e68d8f 0x193a320c6f70c81 0x1bdc33a464f8dee 0x1a0637b86808ceb)) (q (w 0x1ada355c6f70d55 0x1bdc34546b78dee 0x1b0637b86c08d17 0x1ab233bc6f10ced) (w 0x1bc435c46ad8de2 0x2e378800a8d73 0x1a62118c6f10461 0x1b7c32146998de2))) (q (q (w 0x194e36f86528c87 0x1aba332c6df0cc9 0x1b7c35d46af8dbe 0x1b7636f86dc8d77) (w 0x1afa31ac6df0c69 0x1a9c35246bf8dbe 0x19ee353867a8d4b 0x1a1a333c6a70ccd)) (q (w 0x1a9c32246878d4e 0x195635386548c8b 0x19ba350c6a70d41 0x1fa400f466f8d4e) (w 0xff61fe801e8d4f 0x7a1d6c3ad003d 0x1f9c00f46df8eae 0xe961d2801e8dd7)))) (q (q (q (w 0x7a1d7c3af003d 0xfdc00f43b38766 0x100e201801e87ef 0x7a378c789003d) (w 0x1f4c00f46f78fbe 0x1bee3f8801e8df3 0x7a37ec7f5003d 0x1eec00f46ff8fae)) (q (w 0x1c0e3ed801e8e03 0x7a382c7a3003d 0x1ccc00f47158e2a 0x7600e8406803f) (w 0x101a009c013080d 0x1dd435340198032 0x35e0ca80d6880f 0x1baa353c1870dbd))) (q (q (w 0x1d641d246df8ee6 0xece0cb83b2874b 0x1b22362c18f0d89 0x63c26d46c9831e) (w 0x1b1e0c786c689b7 0x1bc2360c18f0d81 0x1da437b46eb8e96 0x1bde3ae86f88de3)) (q (w 0x1bf237cc77d0df5 0x1d8437f46fb8f02 0x1bfe3a987008dfb 0x1c12380c7650e05) (w 0x1c2c38a47038e9e 0x7e394801e8e0b 0x2592385c9110619 0x154c27e47158342))))) (q (q (q (q (w 0x68427a47338bd6 0x68444f82da8eaf 0xaec15c88ce8f13 0x1e8e17082dd033e) (w 0xbb449380330389 0x6400e87ec838b 0x1fb23ddc83f0026 0x146a3e9c1110216)) (q (w 0x1f6e0f487d78b82 0x1f7e2b889ad134d 0x21bc1108253038d 0xb723f3c1eb0a76) (w 0xb2417647e9856e 0xe1444c47f18372 0x227e1a683a28feb 0x150c12384131125))) (q (q (w 0xe82488c4ef09e2 0x6dc17649518556 0x1eaa4b4c2c512cb 0x14bc418497d8a5e) (w 0x26b629787c292ff 0x1cb24e0c52f105d 0x50a4e2c34f06aa 0x42c3754087810e)) (q (w 0x7a428b49c78222 0x272e0d082da9393 0x220a4e6c9850b42 0x1aa41dd49cf8b9a) (w 0x13bc2cf85e293a3 0x73c0ea88ce93a7 0x275e2e9861a93ab 0xfca45cc4b31171)))) (q (q (q (w 0x269a4ecc44d08a2 0x22442ce49db83a6 0xb1c494489189aa 0x150c2a2859693bb) (w 0x62c0c481fc93bf 0x1afc376856293c3 0x279615f82fe93c7 0x279e29a85311059)) (q (w 0x13424f4c48b08c5 0x27b624589eb8966 0x27be27281df03f9 0x15aa4f8c489116d) (w 0x13842d249f3884a 0xd74118869c93eb 0x27ae24789ea8d3b 0x14324fbc3510745))) (q (q (w 0xbf24fcc4d90ae2 0x125444949fb8b42 0x182c26785770b9a 0xc024fec8b90c1a) (w 0x6437d49ff83a2 0x312500c8470026 0x1192501c08f00ea 0x281e2fd8a058912)) (q (w 0x1d400984590189 0x114426a4075811e 0x15242f288409413 0x17144c24a0b8a86) (w 0x155424b89d2941b 0x28462a485e2941f 0x179a2c9c59309a9 0x28561a48a138b92)))))) (q (q (q (q (q (w 0x285e136826f0c11 0x182250cc3a708c5 0x285a50dc5490a8a 0x27ee136826b13f6) (w 0x1b2a50ec02b09e9 0x18e43584a1f8d2a 0x28861d3802b0776 0x13ba511c38d13ad)) (q (w 0x168c2884a258a8e 0x9b41358302944f 0x28462a18a109453 0x17aa515c4d90b49) (w 0xedc2314a2d848a 0x284e1a28a12945f 0x157c205891f0bc5 0x28ce02585109463))) (q (q (w 0x9be137826b134d 0x143251ac4d909dd 0x28ca51bc4330872 0x68c50e4a338092) (w 0x104420b84f4943b 0x15242a286069473 0xdd42e6860a9477 0x28fe20b84ec947b)) (q (w 0x181a520c4d91465 0x290e25c84d30862 0xe7a512c5431449 0x138c2d24a4586ea) (w 0x247c2f244e38bbe 0x291e01e83ac923f 0x7fa524c1ed062d 0x643784a4b8052)))) (q (q (q (w 0xfca378c013003a 0x91c5164a4d8826 0x293e312861a945b 0x118a523c191148d) (w 0x13ac2f54a518816 0x150c2a384ec94a7 0x295e2e6860894ab 0x291252cc41f007d)) (q (w 0xa743484a45868a 0x6437e4a5b852a 0x2976408801d0026 0x1eea351c6a30701) (w 0x17ea52fc4ab0952 0x10243dd4a618bae 0x276c21a851094c7 0x29960e984d90a4e))) (q (q (w 0x291a533c3690e81 0xd542f34a698032 0x12cc35f4a6b893e 0x745004a6d8972) (w 0x15fc2cb4a01908e 0x29c62aa859c94df 0x1352539c49709a1 0x127c268445388a6)) (q (w 0x154430b884694eb 0x6540c882e894ef 0x29de2a68a7694f3 0x178a53dc5b305d9) (w 0xd4c1d14a7d8b8e 0x219e1bc886694ff 0x664540c1d303f9 0x2a1625581529507))))) (q (q (q (q (w 0x2f2543c5c50c0d 0x52405f4a898146 0x10fe21f845e8293 0xe82545c0a70f75) (w 0x28643e84a8d84de 0x2a460cc821e951f 0xf2a51bca3709a5 0x75c17e43cb809a)) (q (w 0x7641804a9386ee 0x10c4216850c952b 0x17aa51bca37152f 0x15bc2874a998aa6) (w 0x170c2cf86211537 0x5e44994a9d8bce 0x2a8607f830c953f 0x1652551c0f905d5))) (q (q (w 0xa2c0574aa58ae2 0x1862553c16b02d2 0xec42dd4aa98b12 0xd3c2aa891e9557) (w 0x2abe2978790955b 0x1352558c4550b39 0x15c43064ab388aa 0x2ade4cd84fa956b)) (q (w 0x2ae631386a90779 0x17ea55dc61d0c41 0x17344494abd8ace 0x183430584350af2) (w 0x16cc55d4abf88da 0x3dc038811e9577 0x269614689a49583 0x5560aa815d0299)))) (q (q (q (w 0x57624684b109a1 0x28b61a98a2d0745 0x1192561c5c50c11 0x63417e4ac588ee) (w 0xd3c4e64ac78316 0x2b2e09587309593 0x291a566c4971431 0x2b3e17882eb0592)) (q (w 0x2b2a484c9090c11 0x12dc54f4acb8932 0x169c147816e95a3 0x1f445658a8e95a7) (w 0x2b5611886e29597 0x1452565cacb0fb1 0x2b5e2de8581079e 0x3b4152834b0745))) (q (q (w 0x1744371864d0462 0x126426482f70b4a 0x119c547846d08e2 0xde41b987d1159a) (w 0x1f8c3aa83a906ee 0xeac1d38009000a 0x2b40b7400587de 0x26411f8013071e)) (q (w 0xcfc1d28153012e 0xe7c094817f024e 0x1fcc25780ff0e62 0x11c424484990992) (w 0x37454788dd08da 0x1d641d487d108ce 0x1600283a70fca 0xbc2004c53309e1)))))))) (q (q (q (q (q (q (q (w 0x23721d2c31f0372 0x2b2c00243ef8752 0x163ec87d50f72 0x1f422e8c3a908e1) (w 0x81428b47b988ce 0x1f442448a189597 0xe9c0d0800895b3 0x126454740098756)) (q (w 0x2b764db87e095b7 0x47a56fc38f02dd 0xe82570c18300fa 0xde43044ae3854e) (w 0xadc1bc82fe95cb 0x2ba6086816e95cf 0xb72575c0dd05b9 0x28c3894aed869a))) (q (q (w 0xe8c1b882ab02de 0x21d40b74aef873e 0x1f943ac80a30126 0xdc404f816e90eb) (w 0x1c4c15583a10172 0xcfc0a9808510ea 0x1cc40bf812915de 0x131c264849901ba)) (q (w 0x1f4454784670912 0x174423680ff095e 0xfbc3f983a70752 0xadc2d24005800a) (w 0x1600287d4810b 0xf4426e81eb1331 0x1600287d8813f 0x15b205cc1b905d9)))) (q (q (q (w 0x137427d43ef84ca 0x21d61bc839c8e27 0x2412547c46d0fa9 0x98c2b6490586a6) (w 0x2bc6154859a95df 0xd3c2f54af38ade 0x2bde1a782da95eb 0x13fa57cc0ff05fd)) (q (w 0x5e444f4afb8332 0x2bfe0bc839e95fb 0x1fbc3ec8acd0fa1 0x2c0e24b84629603) (w 0x1ee2582c3d10a29 0xe3c473814f01ba 0x1f943ac817f02d6 0x2c0456c8005074e))) (q (q (w 0x174407f88dd0fe6 0x1f641d4846d095e 0x1f6456d87d0800b 0x13ea002c0050e62) (w 0x143ea47b9932e 0x12dc19c87f2800b 0x7a41104ad9800a 0x2c06154839c95b7)) (q (w 0xe8a583c38d062d 0x43c0024b0982f6 0x2c3612f84f69617 0x5ac5868583122d) (w 0x174c0bf84fb0c42 0x2b3447e87ef0e62 0x2b643d0838d0fa2 0x142e087e50eb2))))) (q (q (q (q (w 0x1f64585853709ba 0xea43ea846d095e 0xea446e87d8922f 0x245e48b87f30faa) (w 0x174c49ac5bf1269 0x1fbc3f984af0ade 0x2b3446e846d0a1a 0x14a400283ab0752)) (q (w 0x1f843ec87d50fa2 0x72428847e1922e 0x1f863f087ea922f 0x2b72585c38d061d) (w 0x21e43c381c903d2 0x2b6407f87a10012 0x237423684710fe6 0x141d487eb0a5e))) (q (q (w 0x1e1a56cc7e10fba 0xc743d087eb0012 0x1f740028ad90636 0x263ec87d50fc2) (w 0xb723eec1e90625 0x12242fd47e1856a 0xf7e1ef811e95b3 0x1f52004c17f0012)) (q (w 0x37400480ff08e2 0x286424c873108ce 0x263e883a70752 0x1cc60dc80f305d9) (w 0xe72004c0090fb1 0x1a040ef4add865a 0x16742638a8e961b 0x118c15483a90aa6)))) (q (q (q (w 0x1f4418e8787074e 0x2c3e00280090fb2 0xcfc1d184c9151d 0x174c1d48b0f0bf6) (w 0x122456687ef0552 0xe9c3e887d908c6 0x14004831d0f0e 0x1fcc46e87d4951f)) (q (w 0x14d41d487d9151e 0x2418e87eb0f0e 0xcb41cf4009800a 0x2b362df8b06951f) (w 0x236a583c31905d5 0x882587c3190372 0x1bda588c53b00f6 0x200400c8013003a))) (q (q (w 0x27761c389dc9627 0x2c5607880f70ded 0xc041b980c9119d 0x117a467c2fd1526) (w 0xb1c1744b178506 0xf1c46e4b198372 0x2c762e0830e9637 0xfca58fc5bd0a29)) (q (w 0x23aa590c41708ee 0xdfc44948eb8b82 0xf40e14b2386fa 0x2c9626e87da807b) (w 0x26e2593c55509d9 0x239c53049b988b2 0x3ac31c4a61847e 0xd3c2b14b2981c6)))))) (q (q (q (q (q (w 0xcbc11f4b2b8342 0x17e42fa8263165b 0xa431c8b20965f 0xb6c2f382dd0bca) (w 0xd4017821a9663 0x2cce1ab85e6805f 0x18b259ac07f023d 0xb8415b82bb005a)) (q (w 0x2c92316c46105ba 0x27fc0d54b258a72 0x1a3431a86750206 0x11ec3724b378d22) (w 0xb742378b291673 0x17aa59dc5090b4a 0x1a442508b3d849a 0x38c594863507e6))) (q (q (w 0x2cec16e82db01d6 0x14242d2847b0866 0x2b5259dc46f08e2 0x11ec59d834b069e) (w 0x11bc23885090b4a 0xa3c223858895ab 0xd5c59e82da9677 0xc040268470967b)) (q (w 0x10b41e64b3f8206 0x6240c68af69683 0x2d1635f86e89687 0x2d1e3b8818711d1) (w 0xaa4384807d0e91 0x2c3c3b34b498556 0x2d2e29685250e92 0x143a4f0c2a913c1)))) (q (q (q (w 0xc3a5a6c76b0ae2 0xbb44938207070a 0x16fc1628771030e 0x14844f042078632) (w 0x62c29d8b4c969f 0xe825a6c521031e 0x4441894b5186e2 0x3cc07d86a703ce)) (q (w 0xc6416285bf040e 0x81c5a6877e840f 0x81c5a78748840f 0xc6407d8968840f) (w 0x44408586a692d3 0x8841c1861e969b 0x79c035830d0446 0x1dc407980fb0d4e))) (q (q (w 0x1d8a5a7c319040e 0xf8c0b9844b1162 0xed41e28083023e 0x6240c584f10a22) (w 0x1dfc18c8207031e 0x1dac5a5875f0b7e 0x2d3c58787670b82 0x3ec4b242078eee)) (q (w 0xc641628207169a 0x81c0878b46840f 0x3ec35348b18632 0x79c45886a781e6) (w 0xb14103810f0626 0x12bc23742078632 0x7b44c048b18c42 0x260629a89e092cb))))) (q (q (q (q (w 0x2d1e3a489e18eee 0x2b642314207840e 0x2d2e2dc82ec95b3 0x2d360c6818b0601) (w 0x7ac46986a7159d 0x137411084fb03ca 0x2d3e18f8b46959f 0x231a5a9c1bf1255)) (q (w 0x2b3a5aac18d0316 0x1dac3b380830372 0x14d4294852f0e92 0x1ddc3b881870a42) (w 0x2d543a84acf969e 0x164c1d14b57840e 0xda4244872702f2 0x154c43f85f5067e))) (q (q (w 0x1d8c0c7818909de 0x2d5c3bf85d3159e 0x78c3538ae08b27 0x2d24155821b0e12) (w 0x1c9c0bc83a30526 0x61c19f88d306d2 0x3fc5a787630ee2 0x6e40c6818b0602)) (q (w 0x27843a485930ece 0x1d6a353c2070ea2 0x17e406e848908ca 0x27843a486a7074a) (w 0x1d9c5ab877f0ba6 0x18a439345938b26 0x1d8c06e80f90eb6 0x154c19f85fa8d4f)))) (q (q (q (w 0x13542ce83a30912 0xaac22a817b159f 0x3fc3538ae09693 0x1c244c08749169a) (w 0x1ddc10387511692 0x1d2418f87630ba6 0x1dfa353c7771302 0x1a9e3538b4d96ae)) (q (w 0x8fc2c181e510c1 0x1dc40c38b1905d2 0x24ac2f8831f0372 0x1d9c26e81b909f2) (w 0x14a429787490ed6 0x14845a687770a6a 0x16920c3c5930d4e 0x181a2c9c18f031a))) (q (q (w 0x1192353c5c5096e 0x3743ad8771892e 0x127c24b88a2969b 0x12bc18f84d115c2) (w 0x115430d87490e12 0x1dfc16986251302 0x63418080ff16aa 0x61c3bd8ac706e2)) (q (w 0x81c3a887770316 0x293a5a7c5930b86 0x170c5a784d3095e 0xdc45aa877f0b26) (w 0x81c3a88187158e 0xc7c4c087488b27 0x1c2407c807f023e 0x5cc0bc817b0e4e))))))) (q (q (q (q (q (q (w 0x63418080ff0b26 0x81c3a887770316 0x260618f8ae08b27 0x1d6c393846b1265) (w 0x47c292817f0a22 0x6e40bd80830ece 0x63c4c082ed0e12 0x62c0c6830101fe)) (q (w 0x164c2de876b0b5a 0x1d2418f8b550efe 0x81c3a8877713c2 0x1d8c0c3877b169a) (w 0x1ac08f41878ebe 0x2d0c3a642078222 0x122449e4593830e 0x109c132856a8e13))) (q (q (w 0x1dae041894e8ecf 0x3fc3bdc083023d 0x62c3b587510602 0xe4c0fd476b831a) (w 0xc0407f811f00be 0x6240c6818b158e 0x17c29a81fe83f7 0x1d444a781890316)) (q (w 0x1dac3a482db03f6 0x61c3a68189031a 0x1ad41e641fb8eee 0x12542268b448e93) (w 0x8b426884d308f2 0x28223b5c76f0eaa 0x1b8c34c8777892a 0x8b43b584b50962)))) (q (q (q (w 0x23ec1ca876f0eaa 0x2d1c18e8751158e 0x6240c581fb05b6 0x63c0c685a50b26) (w 0x62e0c3874d0ec6 0x1d340c4818d05bd 0x5fc0c580dd030e 0x1d343b188fd0e4e)) (q (w 0xab44b64187830e 0x61e0c3875a8313 0x25920c5c42d11b9 0xb2c494418d8b82) (w 0x61e0c3875e831f 0x1b020fdc3ab0d91 0xeac362422d8756 0x136e1d584da8b27))) (q (q (w 0xfba1d5c3ab0d8d 0x14944db43ef884e 0x1b162928a408d83 0x1cc2363c5431641) (w 0xc7410346c9863e 0x1c9e29189f8840f 0x28ba398c5251469 0x343f3474d8942)) (q (w 0x1d562a189e28ea3 0x2caa3adc52f164d 0x39c043475f8492 0x1d8e1528a7e810f) (w 0x146628c85a90a39 0x276a28ec2c90d91 0x1bc3a846c98a4e 0x1dae2068a508ea3))))) (q (q (q (q (w 0x29423b7c40d1461 0x684446477f8942 0x107c21181508fcf 0x122c24a83f282a3) (w 0x253e00e8a688847 0x17f43b3c76702a5 0x25b60d482de92cb 0x17d24dbc1871571)) (q (w 0x74c18049db940a 0x175425488a093c3 0x278e2df8a229143 0x884112827d1245) (w 0xbf2491c1b91632 0x143a4fcc323064a 0x20ac37848e391c6 0x174c2df85ba8de3))) (q (q (w 0x1f3419c884c9413 0xc7c5514a238f6a 0x1ac0f382209463 0x1a5c36b84be949f) (w 0x5c40bf812e94a3 0x1244231417182de 0x18e44db8a6987e6 0xafc1804a7f830e)) (q (w 0x243c2314aa38202 0x9d42bf490f8942 0x189c32680ec9573 0xc7c3bd4ac7830e) (w 0x2c9e12181ae9643 0x1882595c5830a31 0x4243804b438b06 0x15344b94b47821a)))) (q (q (q (w 0x2d362de851f12e7 0x2d3e0808103158d 0x2d5613582750b35 0x16542cd82470ea9) (w 0x2c1e1628b0696af 0x25aa5acc3530bcd 0x984596496b871e 0x222c0a6814f0516)) (q (w 0x124083426182d6 0x224a145c2ff05fa 0x13c427784130ab2 0x12ec3034b2d830e) (w 0x21943044b5b8b96 0x2d7e35e83cc96bb 0x61c25d84bd1125 0x134c20684d096c3))) (q (q (w 0x25360c3894c96c7 0x1e8a4fec18713f9 0x61c4ea47a3830e 0x24460c3891093ab) (w 0x2a313c1870c4d 0x61c315400b830e 0x18e60c386388c57 0x18d2317c1870c5d)) (q (w 0x61c3484635830e 0x1a4e0c386928d23 0x18ca346c1870d19 0x61c3444633830e) (w 0x8c60c382308d13 0x296a449c1871125 0x61c34e4a5b830e 0x28860c38a208d3b)))))) (q (q (q (q (q (w 0x2b5255fc187157d 0x61c4674ad5830e 0x2c8e0c38b22919f 0x2cc2316c1870c59) (w 0x61c5944b31830e 0x61e0c38b369653 0x88a59bc0f10fd9 0x1fb25b2c06b03ce)) (q (w 0x7725b3c0f101ee 0x1f325b4c6350d0a 0x18d43484b6b863a 0x2dbe151889296db) (w 0x13740f485390a2d 0x2dce313863c96e3 0x2dd60d586350cf1 0x2d125bbc4bd0c19))) (q (q (w 0x2d162d2846508f2 0x2de6258848b09a1 0x1b8c5bdc4b70c19 0x643804b7d8b4a) (w 0x2dfe40f801d0026 0x296a5c0c63907e5 0x2e0e1cf83a306e6 0x224a53ac17914e9)) (q (w 0x17ac2e485c70abe 0x14ec28b4b858bce 0x2e262db85ad170f 0x2e2e132826302a5) (w 0x146448ac1931229 0xa1618d8284971b 0xb6c16e802916e9 0x2b0c13a88e496eb)))) (q (q (q (w 0x12842488b231126 0x1652591c357068e 0x2e3e2bb8607085e 0x1a8a442c62b1109) (w 0xc6448946a38462 0x2e4e0648ac69723 0x2e5625a84b10d85 0xc343fa81e111e9)) (q (w 0x3ec18d89a091eb 0x2e5e1c286209343 0x1f724abc34d12ad 0x7a428f47dd8b82) (w 0x2e6e2e08b709733 0x6640d084ff1055 0x14540e483d303fa 0x153c2a5854d0a2e))) (q (q (w 0x27262e089c8973b 0x153c2a682111595 0x153c2a68b049597 0x1b0c35b83cc973f) (w 0x3e44b387409743 0x4442034ba381ba 0x74c4724ba58216 0x2ea60818b80974f)) (q (w 0x1f225d5c5c510c5 0x287c22b4bad861e 0x2d6c25b84bd081e 0x15c44d7846f0b36) (w 0x224a50fc7e50a82 0x74c1004baf8aba 0x2ece08684069763 0x2d7a5dac5bd0c31))))) (q (q (q (q (w 0xf427b4b5f8c72 0x152c11b803d89f2 0x38c4004bb78a9e 0x2eee07b811e9773) (w 0x22762038ba51139 0x101a5d2c10108dd 0x5c25dec0f301f6 0x15600a805900aa)) (q (w 0x5402b805302e1 0x3e4079812e802b 0x8dc29d82b0825f 0x154449b4bbf8476) (w 0x8dc15849378a9a 0xda44214bc18476 0x2f1644284709787 0x18825e3c4b71021))) (q (q (w 0x211c2de8b5196a2 0x15341498551178e 0x3fc07c89809793 0x1f2447283030f62) (w 0x145c1b8838d0392 0x15342a885bd0c42 0x2f1c4234bcb8a9e 0x5e438f87411796)) (q (w 0x2efc5e08bc902f6 0x220427c4bc7903e 0x152c11e823b1056 0x15344e448818a9e) (w 0x11b440849c98a9e 0x2efc5e38519078a 0x7244974bc98a9a 0x2f1c42383791792)))) (q (q (q (w 0x2efc5e089c90f92 0x2f2607c8740978f 0xcfc0bc87b105e2 0x8241ce83a111ca) (w 0x2b2c28b83710392 0x1f245e385bd0c42 0x154440f8bbf1392 0x2f04149854f0a9a)) (q (w 0x211c2de86209597 0x15342a8837106f2 0x19fc1248688977f 0x167c2e581dd165a) (w 0x220c02485770af2 0x219c43a8a3d0c1a 0x1f942a08379125e 0x12bc0fb85010526))) (q (q (w 0x14e441585211596 0xde44974bc79782 0x15342e08b98979b 0x2f1c4234b998a9e) (w 0x153411b8519169a 0x1f242a7823d0eea 0x211a5e3cbc11732 0x7241068b1f179a)) (q (w 0x15345cc87c9178e 0x2b2c2578bc10a9e 0xf14257846c9783 0x2f045658811178f) (w 0x188c5d589909597 0x2b2c41a854b0aa2 0x2a4c44949918bfe 0x172c207824f152e))))))))) (q (q (q (q (q (q (q (q (w 0x166c52b85a10b3e 0x14a42b88863135e 0x20d414987e50a82 0xa4c43a83791596) (w 0x14342358a1e952f 0x15c4431860d0b3e 0x2b2c41a82930a52 0xe7419f89909783)) (q (w 0x43c18649918526 0x287a5e7c31d179b 0x2b2c41a85290526 0x26441b88bce943f) (w 0x210a54bca970f92 0x3741aa8801140e 0xc7c51882eb0e82 0x281e19f854b0aa2))) (q (q (w 0x207c0cc84b11659 0x11c41e380830442 0x13643f2854108de 0x149418f837706e6) (w 0x1f244408acb106a 0x2a5c42388110b7e 0x1d0424c881e97a3 0x47c06e80f908ca)) (q (w 0x20045e880ff0106 0x281c1d18173063e 0xe725e8c5ad0526 0x16b41498bd1140e) (w 0x12fc2648b8497a3 0x16941e3847b0dc6 0x13643f2847108de 0x150434486d70462)))) (q (q (q (w 0x40c17d88ce970b 0xdcc0d381a9170a 0xe741d182db05ba 0x2a4c14987e50a82) (w 0x2e165658835056e 0x118c01580e30c5d 0x17ec2448b3f08ca 0xd0434688431002)) (q (w 0x2e1419f834b069e 0x1f942a585410aa2 0x2b2c41a82b71526 0x210c56c880097a7) (w 0xed416d833f069e 0x20ac27c84f70332 0x2f443d882b717a6 0x211c2df88110f92))) (q (q (w 0x153c2a58551152e 0x13dc38485fa952f 0xcfc1a788431002 0x1c262a7854b0aa2) (w 0xb6c15a82b71759 0xdc427c8199041e 0x153c2a58709073a 0x1f2256cca970526)) (q (w 0xdc41bc8bad979e 0x18bc075896c97a3 0xadc549868d17ab 0x22c43e486c50202) (w 0x15042a68551179e 0x2f5e56588350fca 0x2cfc346810117a9 0x1f2415b8a9305fe))))) (q (q (q (q (w 0x20044238bd7071a 0x5ec1a583411782 0x1f942a083a1073a 0x207c56588350526) (w 0xd045eb880097ab 0xdc45e888470696 0x2b64415881117aa 0x2e145d64bd7952e)) (q (w 0x2f541b88bd117ae 0x2a5c56c882b1022 0x2eb60db840695b3 0x8840868bd18212) (w 0x1c7c07c807d1302 0xe8c0bc817b0e82 0x1ec440f8293063e 0x11ac1814bd795b2))) (q (q (w 0xb144ae831297b3 0xc7c110495d8632 0x207a5edc7b10332 0x211c31084af09a6) (w 0x15441b88379072a 0xb8c1104bdd8a9a 0x5cc07f831f023e 0xad414983a105fe)) (q (w 0x2f5c4ae87c9140e 0xb8e54b8ad90f62 0xf8a5efc3c508d9 0x211c2258621178e) (w 0xb8c1b8837917ba 0x15445ed84f1076a 0x25743e484d90a9a 0x20d4440852517ae)))) (q (q (q (w 0x2a5c56c87b11596 0x1bc20342e39022 0xb2417182150062 0x1ec45eb833f140e) (w 0x93c277403195b2 0xd2c34942158492 0xc441f42e38682 0x257608783128063)) (q (w 0xba417680f906dd 0x231a503c23d046e 0x224a513c1d3144e 0x2b661a28a9786a6) (w 0x1ec45db81a11055 0x2f1e3cb830d0636 0x11c25b9cb7300c1 0xac25ebc3c90206))) (q (q (w 0xc611d82370062 0x8dc5edc1f70561 0x3e43d84bdd8476 0x5944088ae117aa) (w 0x85c2a685510c2e 0x1d0411d82370566 0x14f441583a102f2 0xdc45ee87970062)) (q (w 0x2f4c3d841658526 0x16b42fb8a071022 0xe743e4833f02ca 0xa4c2a58551071a) (w 0x20ac10b82110bfe 0x2f743cb80310a7a 0x5e45e4416586e2 0xbb419f83a31793)))))) (q (q (q (q (q (w 0x1f245e987b105d2 0x18642d685bf1022 0x154429e882b02ca 0x8442ff82930a9a) (w 0xc45ee8797042e 0xa4c1d04165907e 0x3c40848ae097a7 0x59c309888a97ab)) (q (w 0x43405f811f028a 0x17cc3124be18146 0x2b840ac814d0296 0x101c455808f01ee) (w 0x1d041f08bd517c2 0x2b822f9c17302f2 0x23c07b814b02b2 0xe8c203833f1156))) (q (q (w 0xa4c5ea83e117c2 0xac410c82170be6 0xc40b282b3030a 0x13425f1c2370476) (w 0xba424485ad1242 0x1ec41d1833f0bf6 0x2f8c3a08625113e 0x85c2f98bd306e2)) (q (w 0xacc15882190422 0x15342a8823702ca 0xc4149854b0476 0x84633a868c82cb) (w 0x8662e384910bc5 0x207a2f9c33f0bed 0x38c442416582ca 0x287c1b88aa09243)))) (q (q (q (w 0xac405882171782 0xc411d82370566 0x20440b28847107e 0x5944c888468063) (w 0x211c01887c906f2 0x2f64497403182ca 0x5960e98379144e 0x82e028820b03e5)) (q (w 0x152c106820509f1 0x1bd24c8c0310a9e 0x26443cb4a1f8d26 0xa4c2ce499197ba) (w 0x20d44c8882b0a4a 0x224a513c44b1596 0x1f942a08aa18aea 0x16fc560889c9783))) (q (q (w 0x2e143e481e7021e 0x1d044088571108e 0x5ec0bc83710e3e 0xa4c1d1839d02e6) (w 0x724292881f134e 0x26444158acb106a 0x133a560c0310412 0xf8c317844b172a)) (q (w 0xed41dc83b701c6 0xf24244846308ca 0xd3c42188110bf6 0x15042a88ac1067e) (w 0x8ec10587e50a96 0x207c36083c51002 0x2b2c41a89911056 0x1e5c10680310392))))) (q (q (q (q (w 0xc40e4829311e2 0x20d44c8882b0a4a 0x15c2034ac19596 0x2f5407c803f1642) (w 0x5e438f87410176 0xf8c104817302f6 0x207c36083c5040a 0x72441a89911056)) (q (w 0x2b2c018820b041a 0x2f0205dc3b50476 0x135410a83230916 0x112c05d83a30742) (w 0x13c420983b507c6 0x8ec10582930e62 0x269c21a84d91002 0x207c29286c1078a))) (q (q (w 0x2b2c41a89911056 0x83456087b10392 0x289c1f14b858062 0x8ec10583b509d6) (w 0x264441586c1078a 0x8340e48acb106a 0x2e1440084670062 0x2b043d882f101ba)) (q (w 0xc60188209040a 0x2ec3a08b031785 0xc419f83a302f2 0x1ec440f88010526) (w 0x8ec11b82b11582 0x17142f24031907e 0x816246894c8177 0xb6a105c3711799)))) (q (q (q (w 0x15ec303420d8572 0x1b1431a457b8972 0x67414e82029323 0x68c1dc84f0944f) (w 0x7541e486c09583 0x2e161ba8a569597 0x11b25e0c4eb03f9 0xd343a04bc3885a)) (q (w 0x1a340e8862e97b3 0x2f8e154859c97bb 0x2f962e384770bc5 0x2f9e2e483470bc9) (w 0x27225f4c49b1125 0xf145cc4beb8a76 0x272441a4b99906a 0x17f24e4c5210a52))) (q (q (w 0x214a5f6c489067e 0x17144b74bef8632 0x2fce152839c97e3 0x27642694bf586a6) (w 0x2fe61da846697ef 0x16fc2a685511201 0x16fc49b4901908e 0x224a49bc4b7108e)) (q (w 0x152c27e4bfb8536 0x299c2fd4bfd8a9e 0x114426a8489093a 0x48a5ffc54b0aa2) (w 0x1a2433f432b8656 0x300e206859c9803 0x156c2f1840d0b29 0x301e2aa8594980b))))))) (q (q (q (q (q (q (w 0x1a42600cc0103b9 0x218a604c37b06ea 0x26040f948639306 0x170400a809d177a) (w 0x8ec429830d02de 0xc6c2028401047a 0x1b142384015821e 0x47c03580ae83e7)) (q (w 0xc7c200823b1302 0x101419a816b025e 0x4be11d823d0722 0x25121c8cba31001) (w 0x170418b485381e2 0xb840cd87a2928b 0x2e8e21a83f29307 0xf561ec83d509fd))) (q (q (w 0x257c43a85f31085 0x521ecc54b0aa2 0xe8438f83710306 0x210a2f9c81f1216) (w 0x1d04459837110ae 0x5cc0bc8bc9002a 0xf643e4831b0be6 0x207c42382a90c46)) (q (w 0x12dc2028401098a 0xf663cb881f108e 0x545a481830e3d 0x2fc455a884306e2) (w 0x1f7441a881f0aa2 0x100426282c5021e 0x207c42384b7080a 0x1c7a00ac3d9063e)))) (q (q (q (w 0x10d45b183a116de 0x9d446e81730306 0x24bc30688b9025e 0x1f24433837901fe) (w 0x1f942a08a3d002a 0x12dc2028401098a 0x561ec881f108e 0x17d2097c0f91641)) (q (w 0x280c22584cf0912 0x1c7c09380a3080e 0x15440bc817b0e82 0xf6640f80310a96) (w 0x152c2688bed0745 0xf640b545f3903e 0x11444fe43d982de 0x15e41a58801157e))) (q (q (w 0x150430688b9073a 0x27f640f84b70fca 0x2fa21ecc3d90be5 0x262c24689070aee) (w 0x210c2e2834f0d4e 0x27f41b8837b07b2 0x1f942a082a90c46 0x1ec42028401098a)) (q (w 0x211c25b8a3d002a 0x43c1ecc797103e 0x1c7c153889e898b 0x5cc0bf81830e82) (w 0x219c07f83d88be7 0x1e5c2f984c50f92 0x1ec440f8847096e 0x167c28743d9802a))))) (q (q (q (q (w 0x227e2b8896f098b 0x2f3c5f581c9106a 0x23724b7c81f096e 0x25bc1b88ab51732) (w 0xb6a4b7c81f096e 0x1a24315834b034a 0x9d428581dd0cfe 0x404081860d11ba)) (q (w 0xadc43388fb06f2 0x12dc51e87e50a82 0x25bc3e441a5903e 0x211c1ec81f7034a) (w 0x61a00ac0150f62 0xa40d0819b1772 0x1f942a087e905b6 0x74c55143d9856e))) (q (q (w 0x7241eb8b4c92df 0x8dc29b882b124a 0x1ec42a7823d0eea 0x1ec42df8b9d0672) (w 0x20023bac2a90672 0x37442c8bfd17f2 0x70c5fe4859846e 0x1c7c1f083dd1406)) (q (w 0x154411b853f1692 0x275229fc81f0062 0xd2c1a080eb01c6 0xad40fe82db05be) (w 0x1f942a08acd178e 0x1e5c19c87b1021e 0x280e57e881e93fb 0x37407b8bd905b9)))) (q (q (q (w 0x2afe5a4871f15c2 0x27f441581c91249 0x1dd429f8835176e 0x280c3a085f3071a) (w 0x543d887970552 0x189400a83391002 0x14fe00a85ff1202 0x22723bac3390029)) (q (w 0x21ec0f382b5157e 0x15441c6810f179e 0x1ec429f831d0b7e 0x189400a881f0eea) (w 0x14fe00a85ff1202 0x20d23bac0771775 0x16b42de82ef1506 0xac5a788b1113b))) (q (q (w 0x2004244846508c6 0x2f243a083690bf6 0x152c2a6855102f2 0x14fc3e480150fca) (w 0x2a02458c7b1103e 0x2efc44988350492 0x113426884af0962 0xcfc2fd88910912)) (q (w 0xddc45883a317fe 0x15042a8837106e6 0x14fc3e487e50a96 0x22c615487b1103e) (w 0xc0c15f81d1158d 0x118c0158b4f05fe 0x17ec244880108ca 0xe741d0833f02f2)))))) (q (q (q (q (q (w 0x152c2a882a91162 0x207c29f87c90fca 0xcfc0bd8b829163 0x94177863516e6) (w 0x2ec455181fd0332 0x20d42d681d317ae 0x15342a88bb50c32 0x1f2400a87e50a82)) (q (w 0x53a480c81f0a7e 0x10141fd8163095a 0x1f2444e801482c7 0x58c53b43fb8a7e) (w 0xd540b9874107f6 0xdc41ce83a1067e 0x17fc31282a91202 0x58e4218391002a))) (q (q (w 0xda45ea88551765 0x5e45e487411302 0x299a1fdc31f103e 0x122444985fb091e) (w 0x154426984d1089a 0x2ffc3f2854b0a82 0x12c4449489d903e 0xa941b9889d096a)) (q (w 0x15041d1839f04da 0x14fc3e48bff0fca 0x2f44178489d903e 0x30c0518bbd1302) (w 0x17ec24484d50896 0x1f41fd889d067e 0x1e5c38f831f0306 0x152c2a888b11692)))) (q (q (q (w 0xfee40f87b10062 0x23c11283e10189 0x26040868407036e 0x1d0438f8bd500fa) (w 0xc40b9817902f6 0x281a2a5c31f103e 0x16b4084810d175a 0xdc438f86191302)) (q (w 0x15441d1839f0556 0x210c1c880150a9a 0x283c4004551863e 0xe94178882b0332) (w 0xc7c2a58551067e 0x58c31283910f2e 0x207c3d883fb1086 0xe4624d845282c7))) (q (q (w 0x37442c87e71055 0xddc1ec43fb8f2e 0x14fc3e4839d06e6 0x2be459a43d982c6) (w 0x5ec38f82b7072a 0xc841fd83d9103e 0x14fc3e485f305a6 0x1e5c1548a030e82)) (q (w 0x113421143d982c6 0x1f942a084d109a6 0x12c41f943fb903e 0x1a4c3bb83fb096a) (w 0xd2c1a083771002 0xaa41ec83a30742 0x14fc3e487e50a82 0xf6640f879702c6))))) (q (q (q (q (w 0x11bc1fdc1030c5d 0xdcc346454b9546 0xe740fc88e48aa3 0x1f2417d846e8be7) (w 0x26dc4f448438a7e 0x1674077845113b2 0x9340d3864d1406 0x1a343138639054a)) (q (w 0x2a8c237854b0206 0x15041b983771086 0xb7416d80290fca 0x14fc3e482b7103e) (w 0xedc20d454b82c6 0x1b0c21189d90aae 0x13642d2884f0b9e 0x1a440ee808b01de))) (q (q (w 0x18bc33f86470c9a 0x18ac31386390c6a 0x5e4081810116ea 0xbfc15282ab0536) (w 0x152c1ce839f11ca 0xf640fb87e50a82 0x207c16e82db0052 0x58c29f87c9056e)) (q (w 0x18d407584648117 0x213c34986910846 0x207c3f285411526 0x14ec58f441b856e) (w 0xf14080841b106a 0x2004236846f167e 0x1534045834b0682 0x1f2415b80150a9e)))) (q (q (q (w 0x22e1ec81630a7e 0x19d43718a2b0355 0x152e2a0868d0462 0x9341d184cb0b39) (w 0x17742a54647854a 0x2efc2d388350c4a 0x15341b8837306ee 0xf640fb80150bfe)) (q (w 0xb7401484b1095e 0x22c15b82db0c8e 0x207c29f87c902c6 0x193451780ee8a97) (w 0x18bc3138b75172a 0x5e426481030202 0x191c2a5839f05fe 0xf640fb87e50a82))) (q (q (w 0xb7416d80290116 0x14fc3e482b7103e 0x1ddc449454b82c6 0x1f942a08377072a) (w 0x16f45c34647903e 0x724080841b106a 0x153432388e505fe 0x12c425a82b70a9e)) (q (w 0x20041a0834b103e 0xadc00a854b167e 0xf640b1853f0f92 0x9e428740158116) (w 0x2c32d408b84e2 0xb3406d41638516 0xf660bd8ae281b7 0x204220dc4971315)))))))) (q (q (q (q (q (q (q (w 0x14d43cb4015802a 0x20d229fc83f002a 0x272400a454b8a52 0x20aa323c53f107e) (w 0x223416e84e90e12 0x3e423387b1056e 0x1e5e00a852101ba 0x11b41e28b1f0a95)) (q (w 0x148441f854f0a9a 0x1c2416d482b802a 0x162c10f8199038e 0x49c553816b1796) (w 0xc42008237080e 0x211c15b80150a42 0x14fc0fb87b1034a 0x1f243cb817f023e))) (q (q (w 0x2f2c2a541c78c8e 0x14fc41f80150a42 0x9ac1a08b6c846f 0xe841cf81010546) (w 0x5c41b8886905fa 0x8dc38f80af02f6 0x8ec0e3800f0042 0x15042028401047a)) (q (w 0x211c15b8b3f0fca 0x1f2440f87b1034a 0x14fc04181f70c8e 0x694423882b095e) (w 0x7dc32387c90f62 0x5fc3cb8b210a7e 0x14fc32387c91022 0x14842de8b9e801f)))) (q (q (q (w 0x211c007854b002a 0x1e5c59087b1034a 0x14fc0fb801502fe 0x20fc32387c91022) (w 0x1ec42978880801f 0x20fc00a852111fa 0x18ba057c53f103e 0x3c3a041a581d6)) (q (w 0x15c5e8400f815e 0xc418f8223044a 0x14fc00780150a42 0xddc56a88348063) (w 0x2c7c59f830106e6 0x1f2442382b710d2 0xf142378937096e 0x153c2a0854d08e2))) (q (q (w 0x3fc00a85210fca 0xc2007c81f001e 0x14fc00787b10106 0x166a007c8011022) (w 0x6743484015886a 0x11c02682008063 0x10bc2cd4057879a 0x28c38640af8872)) (q (w 0xe8c1a88c08838f 0x8ee0258b92846f 0x8f6004846f08da 0x165c3b5855916c1) (w 0xdd41bd86050b36 0x32423842a393be 0x195435b80ed00ae 0x100600483f30d86))))) (q (q (q (q (w 0x2d6c2d2857913dd 0x1a5c34380cd0b96 0x15c35a86bd0c56 0x52202c04b074e) (w 0x11b44ef84051786 0x101e5d08470880b 0x1af402b8b410029 0x11bc236804b0c72)) (q (w 0xe8409b839c8a7f 0x15062198470826f 0x2423781010a7d 0x152e4db84628a7f) (w 0xfcc1de847708c5 0x10c238454d8d62 0x7541e4854f8402 0x1abc6048b7683ab))) (q (q (w 0x162e1d383bd11b2 0xb0c19483250739 0xedc51f84628c8f 0x1cbc56687468e13) (w 0x8bc34785a48e3f 0xef453447418a92 0x6744a647978d62 0x2a1a3d8c9a703fa)) (q (w 0x1f2625e846d086a 0x129a0f9c3c903e5 0x129a3f2c6990da2 0x2d04236480187d6) (w 0x12442e385e69023 0x10b424586c2903f 0x134c2368b6309a2 0x2a8c2a28b809057)))) (q (q (q (w 0xb0a41ac1d30d92 0x9ac0ef43298652 0x7fa41fc1ff0406 0x1b342534843809a) (w 0x6bc11482c2908f 0x17ec2e1860690b3 0xb415482029103 0x89c0ef489d804e)) (q (w 0x20fc59381af0402 0x24061d389b69163 0x24de2e6850b0c11 0x59418181d116bd) (w 0x11c421985d106f2 0x2ec459381fe8ba3 0x18d45af867903a6 0x7fc59382009393))) (q (q (w 0x27f620889b693df 0x250a501c027136d 0xe82503c5430a92 0x28f452d8237846e) (w 0x28ec21a8892947f 0xb0a533c3a9150e 0x243c1f94a698c6a 0x29de25d84bd0b8a)) (q (w 0xb82498c3b71261 0x2e8a540c34b034e 0x3024305860d08f2 0x299a553c6351507) (w 0x299e543885704f2 0xf3435d8a5b0809 0x221406685a509b2 0x12c0048a3d1106)))))) (q (q (q (q (q (w 0x11bc23c83eb08da 0x302255fc3b90822 0x4ec030839d144e 0x191452d8a3f02ea) (w 0x28f400483f30d7e 0x211e0048695108e 0x77c566c19d03f9 0x28f43428a8314b6)) (q (w 0x101615484049507 0x1012571c31b1351 0x10d41e38b7706f2 0x28ac1e64405908e) (w 0x18e435b80cd108f 0x171421a83f30d86 0x1014515c04b150e 0x11942088009157e))) (q (q (w 0xee4237846d0096 0xaa4323440588ce 0x13642d280cd0c6a 0x2afe1ae839c8c8f) (w 0x77c115822704e2 0x20fc03082a703fa 0x1a6c343864509ca 0x33435a86bd0b4a)) (q (w 0x243238b5f079a 0x1a6e23686478096 0x296c0fe819d157d 0x74c2d282f7057a) (w 0x18d45af869f09b2 0x12c004869b0202 0x11e4249849108da 0x1a6e1dc846f07d6)))) (q (q (q (w 0x16f42c1838f127d 0x1f0419c88248d3f 0xd0c1968b00927f 0x129c26c85a5168a) (w 0x1adc36680cd079a 0xfcc36186950c72 0x12c23284110012 0x2bc2366c4670772)) (q (w 0x1b3455fc435085a 0x101423284670d36 0x269a366c46d08de 0xe741c081cf04f2) (w 0x16942e485e114b6 0x1afc3528639019a 0x12c26c83c707e6 0x10b421a8c0695f3))) (q (q (w 0x5bc59d8620969b 0xf1c41a8af896df 0x2d345d04af98096 0x101434d86cd15f2) (w 0x12c23284110012 0x119c1dc846f08da 0x1d0441a8b5e880b 0x151c2d280cd0016)) (q (w 0x10142a483ed07e2 0x119c20880090772 0x11bc236804b08ca 0xf3428385a4880b) (w 0x1a6e1f5847916b6 0x28fc458817500c1 0x1a6c46c84a7078e 0x1acc33d86450d9e))))) (q (q (q (q (w 0x1ac435786ab0cfa 0x26dc1de80cd0d52 0x11b402584110012 0x1a6e08089b68cfb) (w 0x12c20880090cfa 0x19f644e846f08da 0x1a1c0fe850b03bd 0x10d42f283f3049a)) (q (w 0x1714113829d06a6 0x12445338a8712be 0x10440048a3d0cfa 0x77e237846d0096) (w 0x89e07c831b1165 0x40433ec93f0f51 0x12c2088009136e 0x1d0618d88ba8d9b))) (q (q (w 0x412458c6590209 0x1aec0fd48b38c6e 0xfac23c83cd0b4a 0x11bc44e86cc9177) (w 0x26da0efc1df08da 0x1b3650181d311aa 0x101423281df08cd 0x101626e899883bf)) (q (w 0x77c46ac2a913bd 0x24fe31c8aa683bf 0x10d4269839716ed 0x28f414a8893085a) (w 0xf1c0e7889292bf 0x28fe586868c9333 0x2e8421a8b7706f6 0x289c4af82011332)))) (q (q (q (w 0x6740ff4a27947a 0xdfc1be82fb0d22 0x18d4211843516ee 0x12c51381010c72) (w 0x289e245846f08da 0x1824afc29d12bd 0x266432282151612 0x13641e387b10846)) (q (w 0x2a0a3d8c48b0012 0xdec03086450c86 0x10d42698b7702f6 0x257c3d88ba1085a) (w 0x11bc236804b147a 0x19160048a270916 0xbec3d8cacd0d19 0x2ddc059837f06fa))) (q (q (w 0x108c216843509a6 0x4045b986390c5e 0x12c0048a270c8a 0xee4208846f08da) (w 0x1d1c11387ce8167 0x1ba41938adc8c8b 0x2435f864712bf 0xc9c2d24647957e)) (q (w 0x108c427853e944f 0xaa432381010c72 0x104400483b90166 0x122c237846d0096) (w 0x412059c499092e 0x108c46c865f0006 0x14fe24584110012 0x2e8429f80030d99))))))) (q (q (q (q (q (q (w 0x240598abf11b2 0x11bc236804b0822 0x280c0ff40b38916 0xbbc17c8199144a) (w 0xda415a80cd0f8e 0x1cfc2d2822701f2 0x15242a387af1082 0x77c24b84990166)) (q (w 0x119c23684110096 0x2ce004846f08ca 0x77e44f89ab1569 0x2e02323c1f10a35) (w 0x227e07384930946 0x80a4d5c0231495 0xaa4501c0230052 0x227c541c23d1497))) (q (q (w 0x241bc860d086a 0x11bc236804b0192 0x22cc52d4aa79476 0x12c0648a031167) (w 0x28f45538abf910a 0x2cc06480091476 0x2b36237846d0096 0x22123a0c2c50e81)) (q (w 0x245418add81ce 0x11bc236804b0192 0x15242a385a495f3 0x2d361c7899c961b) (w 0x1a340ce83c70b25 0x2c340fe85a5113e 0xddc17b82fb0dd2 0x4fc09c839b06e6)))) (q (q (q (w 0x18bc31c84a50926 0x12c06480e70c6a 0x2be454182a9170f 0x11bc0598009159a) (w 0x10d42ca4acd88da 0xb4c5664b99885a 0x11b40258884973b 0x296c09b4b9f8012)) (q (w 0x2e7c51d8a3d06f2 0xac5c980c90c6a 0x12c0048b9d08c6 0xb4c059846f08da) (w 0xa5e14b868c973b 0x2e8e0cd834b05c1 0xb8410183931259 0x24b6013802d05be))) (q (q (w 0x24490c0eb1241 0x1044496893e975b 0x21d2496c4671746 0x18d43468a5b0696) (w 0x2455f493f8c5e 0x2afe51e80c90096 0x10d45d9c02b16bd 0x594553860d08c6)) (q (w 0x1ebc0648abf06f2 0x12c5ce80090166 0xfca553c46f08da 0x183430584350b96) (w 0x172c21a87e4957f 0xef25cec60b0c1a 0x2e746048bb58d5e 0x6844db4bb792ae))))) (q (q (q (q (w 0x11b40258101111a 0x1194233841108de 0x23ec0e5893e9773 0x11b40258009147a) (w 0x38c0758a3b08de 0x67c5dc493f954e 0x244424bb9911a 0x11ba5dfc04b177b)) (q (w 0x15e43064b9f973e 0xb7c15d8b9e978f 0x2f2623381a10772 0x119c2088bb708d9) (w 0x299a5dbca3b08ca 0xb745db8491068e 0x6840cd8b9f0576 0x10442368009033e))) (q (q (w 0x24b2533c46508ce 0x299c496c2df0576 0x11b402580091476 0x2482533c46508de) (w 0x2ede0048b9f8096 0x299e237846d14ce 0x2a9c533893f1771 0x28c02e493f8012)) (q (w 0x3240048adc94cf 0x2f2e42788d895bb 0x2f462e683230c15 0x12542458a3b1741) (w 0x2f5421a858a97ab 0x240cf819b1796 0x119c237846d0096 0x11945e484950916)))) (q (q (q (w 0x24232892d1476 0x11bc236804b1476 0x11b402580091242 0x10d45af458b88de) (w 0x3ac1bc8ba70c1a 0x2a9c2c581011772 0x11bc236804b0012 0x67c442458b927e)) (q (w 0x80a490c04b0012 0xae45df80271166 0x22ce025892105be 0x2486237846d08ce) (w 0x1abc376875f0b2d 0x169445d83bd0a0e 0xa540d0841108f2 0x1b4435683bc8ddb))) (q (q (w 0xef23afc411094e 0x1d7c376868d0d56 0x10444ab8341069e 0x7ea355c19b0342) (w 0xf1c26d46ed8d7e 0x16941de88d90d52 0x22ee208875f0bc2 0xaec16f86ab05b9)) (q (w 0x119423389210006 0x2354237846d0096 0x124436146ab8166 0xa7c14b49218942) (w 0x9ac5b981fe852f 0x24317868d052e 0x8361a3820c852f 0xa7e2e483490bd1)))))) (q (q (q (q (w 0x7f21a4c3e51001 0x200600489d5052e 0x11bc2368bb70d55 0x24fe1a1839e925b) (w 0x1aaa4eac0c91779 0x1a32355c92d15f2 0x119a496c1fd0396 0x233a4fec46513fa)) (q (w 0xd242a54aa783a6 0xc9c372454b87ca 0x67c4464af988f2 0x1f9c4fe4bb981d6) (w 0x296c4964bbd9772 0xadc16d834b0682 0x18e4369854a977f 0x28613b80a08a97))) (q (q (w 0xadc586819b154d 0x24074854b16be 0x9144fc829684ef 0x74c13b81fd05b6) (w 0x2c34004854b16be 0x2efa13bc0e9056e 0x2c3413b89f98342 0x243178635056e)) (q (w 0xcb41bb868c84ef 0x7ec15385a5073a 0x66c5c18aa702fa 0x2c340048bbf069e) (w 0x18d45e4c66d056e 0x27e407480090c5e 0x18bc31a8bbd04ee 0x2415b8b0d1772)))) (q (q (q (w 0x118a13bc1030202 0x5d40a049f9970e 0xf9c4e4812516e6 0x2e1c23189b707ca) (w 0x40c080862f0cc6 0x4cc1cd41258012 0x5d42d082f708fa 0xcb42d24133954e)) (q (w 0xbec1ce414185fa 0x105412481248737 0x26dc0fe8b0d0d1a 0xbec17b837706e6) (w 0x18bc5c3813708c6 0x11b400481030202 0x2cc154846f047a 0x1aac237846d04ee))) (q (w 0x67409941258b16 0x20d40fe854516e6 0x2d7c0e986c91762 0x240808103047a) (w 0x11b413b80b308c2 0x4941db86ab08de 0x267 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,1805979735667294212),(7,235),(9,1053962173398220933),(10,468418347013824560),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,6789194545579405975685),(24,122105418945716624359235621),(27,108313439240333),(30,71335183677961894102401192),(42,8191336262859966857351),(43,98531291680769657035685929),(58,579421832369791269522193391749),(66,67076786413621),(67,27808430067862573416587269),(69,468430992672546863),(78,113260906021007),(79,9408884439714383601799),(80,1216014784571498502),(87,57180980633648),(89,31435539689726116253474836),(92,8449437547608159887508),(93,69827377856572),(107,100067639189659),(109,7748456756011550802067),(146,257521754859047711260052627460),(151,815244452025311382),(153,17281911289284881566636111823284543492),(155,34088081924117),(160,441385202766725158),(164,547232367410423296172934414472),(168,7564052382712339865754),(170,8228238735114278961292),(174,563003285842878496),(177,212945636320753039272520499204),(178,4685941425714160394281),(184,67103426624814250410000526),(195,1182075622925584638699248678375628351238979588),(196,7674633757517434462344),(197,572010484829134927),(198,8781695141208258961583),(199,9224227824150620070045),(210,119989023840511190087385094),(213,10773348923201055662084),(214,10773348927599102173188),(215,10773348927599370608644),(225,810742502202318980),(226,68915560935102388437680265),(227,756683361539653648),(234,3837386685925183266823),(237,10846928735012546469894),(238,10847144907794660253702),(239,55617339886213689806479454),(249,544992186539368455),(250,1035927981531652230),(253,222108194734179),(258,21104030009139818081447655068085469228),(259,824251651279978631),(261,101167352037439),(262,68723436593188),(264,1319612968828518444),(266,468429893160902701),(268,68726725238869),(275,139100503318685),(278,218259904036963),(280,1806001728584532012),(283,14905541226987331518493),(285,21460868502579972841578500),(286,3468379727614158479364),(302,6383316631413488566420),(304,4746633559128831132592460893700244),(311,468430992873758767),(313,30239925592079),(315,2109608309564589359999823609405463),(322,1107986125795221654),(325,10256777048639016419346),(331,17614380458364770611592071022116913156),(335,563009333223710749),(337,2576123541720815721441772662415408),(353,14905230450026009223186),(360,66497856775238581375606917),(369,1842030525804879918),(390,855785096552431766),(394,828761848849604741),(404,14905252968024146075666),(405,1270064577169817627),(408,1135011022027194523),(410,76774980719648480066453646),(412,17114259637),(413,1108009767241474203),(420,12839492374438441771036),(431,8633927506343123763357),(438,1148553160883421371),(450,9408893424920318804130),(456,563003284902903825),(461,270246217433538583),(466,1031427680908943508),(469,216060880781411),(470,887298196832829572),(471,896305396087570564),(472,14631461010),(473,124804368744580),(477,1459212463857246212),(478,1459221259950268420),(481,125358017388676),(485,1468220762757849127),(486,1468229558850871302),(490,1062975419496824969),(492,53330475032593),(495,887310292400390292),(503,16913375373),(505,15053020595190753755202),(507,923326993851793540),(509,119989097627488584571437060),(510,932334193106534532),(512,9683608124917716708961022406055656844847667650564),(513,986377388634980484),(514,9408884439714383839398),(515,2150187984959132308635026756648966),(525,572025878663045180),(529,123314344747336099095494722),(543,139654017458350),(553,436899746557460497),(559,139654017433774),(577,139652943691931),(579,1148538865957093533),(610,554003234286264358),(621,213861857525859),(625,4612176966318350024741),(652,1071984270166769830),(654,125906229469331),(671,17614299425298978765985462970919084038),(672,52232641437718),(677,20605062413336741328394044425954705412),(678,8275485591804860788177345702281220),(679,31435281358727548951117831),(680,14610298722576773791788),(689,13429788191944442740780),(693,130307430383788),(694,138554371571884),(701,572024229798355023),(703,13503584176538181550126),(708,131407076245678),(709,4685941420766358315049),(713,224307217989731),(723,1153061708313116862),(744,2576123539907131699975269262704644),(761,2287666511357753499685),(782,131401304367238),(783,1053947328648847525),(787,1751936540138848260),(788,53332018438164),(789,1769950938648330244),(790,230282539526695494737429979142),(791,1787965337157812228),(792,8191210155471317213334),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,7748447747163028619411),(800,3252489),(801,3318025),(802,9372085499664435429404),(803,74357498236005667501957255),(807,3252501),(809,3318037),(810,3350805),(812,3252503),(814,91813382119474),(815,3350807),(816,3186971),(818,3318043),(819,3350811),(823,3350817),(825,3219749),(826,3252517),(827,3285285),(829,3350821),(830,69275675443252),(832,3252519),(833,3285287),(835,3350823),(836,1769972931565568044),(837,14646976032994075500562),(838,1783483730447679532),(839,14757656497436332810258),(840,1819512527466643500),(841,1842030525603495980),(842,14352044320389790793794),(843,14499618272979467206722),(844,14794766178158820032578),(845,2028456384904139219190497333526532),(846,307041168527758110209454997532),(847,1153061709319823535),(848,3350845),(849,38085074311363111413989420),(850,3350847),(851,572025879535558743),(853,31435613508228710209601577),(854,3285317),(855,3318085),(857,3187015),(859,3252551),(860,3285319),(861,3318087),(863,14942340130748496445506),(864,544992186539229222),(865,14610298737421724516418),(866,544992186538844167),(867,15053034108739421585474),(870,17282053281004062463399841271317151750),(874,3187039),(878,3318111),(879,80273342496875),(881,14757962780698666025018),(882,15053110685878018850874),(883,14499708363666732302394),(884,14905536733288342437946),(885,756685010740740136),(886,262474119626695511910847709250),(888,1026940575633997924),(891,80273342496852),(892,1134987379439861884),(893,1143994578694602878),(894,80273342496854),(895,819735405523927094),(896,80273342496864),(897,810728206269186100),(898,657604719426961424),(900,468429893161099341),(901,70730683699002957085638806),(905,1044962122512498852),(906,3984965149811403989012),(911,53803323994527483543601180),(915,69825901404230),(920,544994935452770340),(921,69219341984054532276715580),(928,1148518522441482390),(932,1765467134257324038),(934,68726255427661),(936,8523422683936004055175),(938,307042076661112988414421516332),(939,3984965149812410720297),(941,563016480653590596),(943,307039356430458420304583819268),(945,8388976672),(947,71637267518359673010102420),(949,5704917069),(951,563007134804615245),(952,68725986992148),(954,6789163015433608151173),(955,53332018831392),(957,828755250907365524),(959,68725181653069),(964,3837377668281373466665),(971,8275532635339926829490472726577156),(977,2150098844208105591415721020260358),(984,8032096677770187802019807749283878),(988,70126147029243144514740388),(989,119860593524856),(996,69827377684559),(1001,100615448461432),(1003,8560329705973257527462),(1005,8560329705973257527465),(1006,8523224525002509721750),(1007,455617248347862546894679744606),(1008,98410317651988),(1010,2515281263158786803703400460992540),(1011,454893802491289620),(1012,32989040254996),(1014,80273342496888),(1016,8449437547607555735699),(1018,631420148985217471730276384918),(1024,17614380569782094230370428678681182212),(1032,12027736554903505084422),(1039,68725584339004),(1045,980480551227332701892322541600),(1050,140213118500505720982149428001397092171780),(1055,727940178934492589958258294790),(1057,3837242545447534395399),(1059,98531955759052710952189958),(1063,56631359103055),(1064,1035927977974374454),(1065,990895282853224595),(1066,6936804533563372576901),(1067,69827377741886),(1068,8194816467083355486296141260275716),(1069,8523332619641111781512),(1070,279253416822562857),(1071,139654017376430),(1072,1071984270166614182),(1073,4685968447862754295870),(1074,67624126308374),(1075,69825297047574),(1076,34088551882774),(1077,6936791011218812985484),(1078,10134519892),(1079,1040432680804884615),(1080,495453140528439366),(1081,101716973256744),(1082,69823015346224),(1083,544996034964226096),(1084,1148519072331514006),(1085,1148519072331612310),(1086,101712879058984),(1087,1153061709319864508),(1088,76473265944723366846775390),(1089,69827176415287),(1090,2435213424755130548228),(1091,855770251199168654),(1092,1112492474403037332),(1093,999885439275024526),(1094,30240126828564),(1095,1139548159443697773),(1096,626473224678572532830096982048),(1097,262470492037476332793191841836),(1098,846777897163399315),(1099,6936804533563641110676),(1100,9408695262688423854230),(1101,7010591510957722353799),(1102,57179235491845),(1103,2150165700526935801809428260470790),(1104,1153060607526084765),(1105,81919253839900),(1106,101708449873960),(1107,833251696594714652),(1108,1842001935952134150),(1109,936835043887792261),(1110,101712006660136),(1111,101716167950390),(1112,1787958740423688198),(1113,17614380490557256631098958734201880594),(1114,1044936279962443912),(1115,1153060607593250925),(1116,69825498669118),(1117,9683563515261041362980145776082603870209303609348),(1118,9445872477612233072813),(1119,5172588922931659683369712834707592),(1120,10134519894),(1121,454896551270359060),(1122,4026867744),(1123,69822679760934),(1124,9371842310234642235534),(1125,9224322400842373619866),(1126,9445881522749001547998),(1127,17614360195764021198591594200123359236),(1128,76170960756909156876255428),(1129,9335106447525834768546),(1130,7181500457),(1131,32989040255012),(1132,262473514794756239832709087236),(1133,828762948898160788),(1134,69825498636358),(1135,9335097462319832735940),(1136,828761849185075261),(1137,4058752127206357917734),(1138,34088551882790),(1139,9335106447525364908189),(1140,609137228278080628430688403604),(1141,9224412492627606724791),(1142,8707908163813707055189),(1143,9334881264245931221139),(1144,3837377660034230853670),(1145,454892702644117542),(1146,5172593862300327173842513933123734),(1147,9334881264245931221125),(1148,69827377856604),(1149,69822679785510),(1150,53332018634781),(1151,68723033915412),(1152,3689691126247949647876),(1153,1148555905367113890),(1154,8389607469),(1155,68727664451629),(1156,4686036011750017957937),(1157,53332622442513),(1158,68727664844892),(1159,68727664713805),(1160,17282012711237326575327518455906025508),(1161,846777897297813668),(1162,8634116660276118233255),(1163,752158319288533062),(1164,1044961022798503973),(1165,67623992074260),(1166,9224480046622017282195),(1167,4612172464368527114300),(1168,119688268305299409180672066),(1169,38884624962770200765417829327782944904),(1170,55528894308390),(1171,828761849185280148),(1172,9224227824150620029085),(1173,9335097462319832473764),(1174,8032096677768601368518669711515684),(1175,572008833883758630),(1176,55531847458893),(1177,436900846605959197),(1178,1148555359906676919),(1179,4685936904520669290535),(1180,9408965512754617868478),(1181,9224480046622621188243),(1182,13221199957),(1183,34088820146205),(1184,30240126844950),(1185,68727664902197),(1186,8523251546600273920150),(1187,62870525954606529082695816),(1188,563000534983155732),(1189,1144006670839177256),(1190,314470321470415540720478142508),(1191,8634058124478226407589),(1192,4161011729),(1193,6715263414509240762400),(1194,8117553784115428565140),(1195,46732801359901),(1196,562996686222671901),(1197,32988100558865),(1198,1107986675685277862),(1199,14905536733288342437936),(1200,572025878663061559),(1201,130299510718512),(1202,633901773084911518938060529812),(1203,68725181227028),(1204,100617462030469),(1205,9408839390520346411162),(1206,454892702778163205),(1207,463918594066292755),(1208,66497856833787026402869393),(1209,9408915964908889538722),(1210,846777897163571221),(1211,563017029335351325),(1212,9076694401758298259591),(1213,828761847171096613),(1214,1026919679208005684),(1215,1144039658134380649),(1216,815244451354149009),(1217,262463237818372264576912883718),(1218,68727664844860),(1219,9076838540034976899143),(1220,846777897163456669),(1221,69827377725500),(1222,9076843046387409870919),(1223,8117414171977224265876),(1224,1002768005627685544232784904196),(1225,126452360929364),(1226,815233454559920213),(1227,1022420481855627428),(1228,144296839210555928168030771995941166981159),(1229,1022418282630906004),(1230,8191210148874247389329),(1231,1135011021691650204),(1232,1031424932129947781),(1233,9445881521099733065791),(1234,9076874545743393079471),(1235,495453140528439334),(1236,8523251547150365401238),(1237,468396903785209861),(1238,1026920778719633462),(1239,572016533284118576),(1240,9408965512753543889007),(1241,631420148985217473379543826582),(1242,66497856797758229383905413),(1243,30225949706249592599789572),(1244,1071978770998018193),(1245,6494006103054195196039),(1246,68725181423645),(1247,77380661402821421431185430),(1248,1135032458745421929),(1249,633902378211967181993612247202),(1250,98966516506685),(1251,824251100920053800),(1253,454896551270432809),(1254,563005482785480745),(1255,69825297080375),(1256,1747442840008957956),(1257,4612172464368527310884),(1258,243207025671061508),(1259,9445881522749001416894),(1260,15053020599039849799746),(1261,9445872513899807023124),(1262,9408965480865357799581),(1263,7181500464),(1264,463901001544704022),(1265,1153061709319749815),(1266,34088551628819),(1267,15301681193),(1268,53332421550148),(1269,572010485097168925),(1270,572010485097603104),(1271,722988418703555085364703068164),(1272,1153060605445120093),(1273,130307430523052),(1274,549499084701474866),(1275,26391299227677),(1276,11510485151163572249418639585311666333314200035349),(1277,69822679752751),(1278,30226281734106831722168324),(1279,247725470047715335),(1280,1144034165945630846),(1281,468400752277233669),(1282,14831755284),(1283,8389484597),(1284,9408979012556504359090),(1285,16912310332),(1286,69827377799228),(1287,4612154448320481894436),(1288,8389484636),(1289,8389361723),(1290,68725651234845),(1291,69827176046639),(1292,6174711875),(1293,8523702334),(1294,3984965149810598518789),(1295,1652879341253935148),(1296,3099395315889445421062),(1297,1134976383651856436),(1298,58830852235300),(1299,53880163885106),(1300,30239858483222),(1301,172884213733456389037998651504255488417796),(1302,68725651120160),(1303,55531511914573),(1304,846776247694729373),(1305,468430992672219143),(1306,486445941273698340),(1307,3837386691975785865248),(1308,468429892825489444),(1309,8523702366),(1310,8523595835),(1311,262474118076966323544475885574),(1312,468430992873545735),(1313,572024229395554336),(1314,69827377455136),(1315,108312969494662),(1316,74357461157846294518423702),(1317,57177356279813),(1318,123314455468331288261861442),(1319,8560118013149324804231),(1320,311992929976338370547801489474),(1321,4612140932571918204965),(1322,58830852235332),(1323,69826370846779),(1324,66800715437450194964250757),(1325,1819512527466668073),(1326,119860593524822),(1327,1139532215585316984),(1328,626468995135826796303411855517),(1329,119860592836685),(1330,463926292258414633),(1331,7305658333200229924999),(1332,163425616602537183589726994436),(1333,68727664812061),(1334,122408425186410819356295234),(1335,906210193905181372407999758382),(1336,563007134804607024),(1337,563003286044188704),(1338,68725987065885),(1339,1010197460063806521014512951362),(1340,103366442524835),(1341,1130504673687797908),(1342,68726725247067),(1343,20771337617170997999964174930765987844),(1344,55528894341140),(1345,31435539689707973573312533),(1346,76472122102460217629507724),(1347,69827377872990),(1348,6493974569610130817159),(1349,981896878684758136),(1350,3837386693622704234528),(1351,67623992123424),(1352,8560081976655522889765),(1353,56628540227631),(1354,463901001544548359),(1355,2535563670948496279326199804018734),(1356,130300517253180),(1357,1076417492459208742),(1358,42374132388109497791028127430919815206),(1359,53332622876701),(1360,2251609940426824538008949281472556),(1361,47832447107091),(1362,572016533284118608),(1363,17614360195764021198591595849390800900),(1364,633902378359595182179011248302),(1365,9224480046622554079378),(1366,563007134804508725),(1367,1026913082138239016),(1368,486445940870610961),(1369,53332488224785),(1370,69825901346878),(1371,70126147029240945290018964),(1372,13503584176538181550119),(1373,631423777164660390964994629766),(1374,9335178527112722612397),(1375,1010197459362776192571587182654),(1376,3837377684775725506565),(1377,69827377872958),(1378,52232909922324),(1379,19949194611137382822494212),(1380,68726255165481),(1381,4464575992130506661895),(1382,31435539716748815744008233),(1383,76473781931089843005554720),(1384,572010484829167645),(1385,77380661294717441678770326),(1386,11510507473687174853929569284694967027631380414470),(1387,1148545463832297679),(1388,309517049676330112222436499502),(1389,70126220762173494038659208),(1390,3136189702854964060166),(1391,9408839372927153651854),(1392,828755250236260497),(1393,1040435979809628310),(1394,69827176546359),(1395,69822679785494),(1396,999903581619470471),(1397,81917643235378),(1398,29140413816852),(1399,138554371571901),(1400,60480119504937),(1401,131398619496489),(1402,68726725247029),(1403,68723033915428),(1404,15053110685878018875453),(1405,1062977070777794597),(1406,53329871110173),(1407,53330475188253),(1408,4161241129),(1409,68725986992196),(1410,9076870068535266394247),(1411,846777347407683732),(1412,53330340872209),(1413,9408947464267556602022),(1414,876594),(1415,1031424932129874068),(1416,8523224517305122979973),(1417,119860593524820),(1418,86321663098964),(1419,139654017433777),(1420,8449455565305607004329),(1421,572013784035156047),(1422,8523251547150365376678),(1423,9408911461862038323398),(1424,815244452025254036),(1425,21104029996757394931255398484823957557),(1426,1040457421293019305),(1427,10773348927599706152964),(1428,15089819494550180372486),(1429,9408884439712303276198),(1430,17614380564842425028692158333682303012),(1431,633901773896631326170330546338),(1432,170161456337575601869779096912309474443270),(1433,563017029805056045),(1434,828750302433935505),(1435,707147064107106424),(1436,15053110685878018891834),(1437,16040902799),(1438,563000534513369133),(1439,47832447205383),(1440,1468229559052197894),(1441,77078245480481981489201327),(1442,171522918112265731708899511823562497736724),(1443,10134519904),(1444,1139548151658323985),(1445,950360688592978068),(1446,9408839372927153651857),(1447,215421516141055859897210675204),(1448,77078245480485829778735136),(1449,9335097462319832539309),(1450,57179973738535),(1451,2515291169097210980392989583048770),(1452,68727664771117),(1453,69826371084375),(1454,572017629976780822),(1455,30830486412040401280090116),(1456,2576128491667288936085707345477676),(1457,53332622811168),(1458,8560118013149794607239),(1459,86321663099000),(1460,252559716987521837668862312452),(1461,1135008822265348150),(1462,262463237744553761983627837444),(1463,631424986976103888759909777558),(1464,9076870067985376010409),(1465,2435051291319650533380),(1466,2028404386586195586886435954900998),(1467,572017631654699070),(1468,436899197473169440),(1469,572017632325853246),(1470,66463915080413077356760863464797716530),(1471,119860593524832),(1472,262470492037476332790507159556),(1473,14905446626106859135008),(1474,8523726907),(1476,1071983716921057446),(1477,8744747577974843482260),(1478,589330189420618157237992784041),(1479,572024230133956687),(1480,846777347407683748),(1481,19949194611138482535448580),(1482,119687567288493311217205314),(1483,5172633493308538258687149508755618),(1484,59380607868999),(1485,1071983720276615337),(1486,172884047579944536523232365190066219761692),(1487,25692293401736602496196629),(1488,262474119257666047147430658054),(1489,29140078370836),(1490,51682885427219),(1491,463904850171043881),(1492,17614096576439607659654618920056406020),(1493,69827377815614),(1494,3136189716049103593478),(1495,2535571103424878000936832075251758),(1496,3837386668332997222408),(1497,252563344687448504474666156038),(1498,1824012829767278596),(1499,3136266277794537988117),(1500,382836208453361669),(1501,6789122481387224498309),(1502,210469755983918849543865778182),(1503,1000375239309907258634586628132),(1504,32947065962167475334619174),(1505,51682885640271),(1506,26296719418055767315496964),(1507,69825297104943),(1508,36907332060313073200918163213734578473007650488324),(1510,104465954168998),(1511,104465886945446),(1512,69825297096763),(1513,11878776864),(1515,56630687752199),(1517,97318457409577),(1518,17613609726801645310645872814238875652),(1519,13355434071),(1520,5213210680429446585336746107535495),(1521,59380607877161),(1522,68726725271643),(1523,68726724976693),(1527,9076653868811761819798),(1528,69827377815646),(1529,4161241133),(1530,8389115949),(1531,123314344747336649186754592),(1532,13221142548),(1533,262470492037476332793191866412),(1536,262474118076930293647676858374),(1537,486445940602413104),(1538,563017031013433421),(1539,563010433540989008),(1540,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745328,get4 s2745328 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745328 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec1bb83730f61 0x18bc09983ed026e 0x9dc059823d024a 0x11bc080810308da) (w 0x8f44fc80090d56 0x11b42c582770166 0xaa400486ab08de 0x4ce2d085e2824b)) (q (w 0x2cc09280e71505 0x1aac237846d04ee 0xe5426d8b7c824b 0x134c35486ad0682) (w 0x10b421a83bd05ba 0x14fc00182bb109e 0x11bc236804b1166 0x9de23084950916))) (q (q (w 0xbde02581011779 0x2417b88d504ed 0x9de230846d08de 0x2efc10082d90735) (w 0x20ac0bd888516e6 0x32407586350c5e 0x11bc236804b0012 0x2c3415b888485ef)) (q (w 0x11b4025800905ee 0xaa4075846f0192 0x133a13bc27708ce 0x32407589b70816) (w 0x2413b846508c6 0x494237846d0096 0x10b4205879684ef 0x284426780eb1652)))) (q (q (q (w 0x9dc24b846508c6 0x24237846d0096 0xbde5668277824a 0x134401581790479) (w 0xac11d423d88c6 0x24237846308da 0x2cc17b823c8477 0x2d5213bc12504ee)) (q (w 0xa5c35e88f11682 0x18e431a88010d22 0xee412782bb0572 0x119c38a82df05c2) (w 0xbde0d08a250012 0x18d43178bbf1109 0x24237846d0096 0x12c17b80eb01c6))) (q (q (w 0x684512846d08de 0xbde566827784ee 0x2cc17b823d0249 0xae452d40b384ee) (w 0x5bc2238620824b 0xbde4f187c084ef 0x54a1cdc0471085 0x10c0ff458b8136)) (q (w 0xe6e1cd84710092 0xd344ab81250739 0x1a6460486d1094e 0xa9c0be41258d7e) (w 0xb64604839d073e 0x49425f46638336 0x1a5c2ce86d7098e 0x2b145d184110eaa))))) (q (q (q (q (w 0x2bc46a846508ce 0x104c2ce41258552 0x2364356c40b0d57 0x1f9420b8c028d93) (w 0xbde17b88248da3 0x160c2cb88e7111d 0x18840b7856f1676 0xe342df810f02fe)) (q (w 0x1f043b287390ba6 0x1e5e00780e9104a 0x18840b7844716fd 0x16fc087817f0956) (w 0x20943e08739071a 0x11d417b87970bda 0xbde07482a9095e 0x12fc36b86ad0d2d))) (q (q (w 0xaa4057800905ee 0x2bc23b86d085ef 0x118c17b88228bdb 0x3a415480090bda) (w 0x276435583f285ef 0x167420987548d57 0x66c16c83a30996 0x23543558b290736)) (q (w 0x12c409282a9015e 0xe8c16c839a8d5b 0x118c21184c91652 0xaa405788d50d5a) (w 0xd2c1ce46ad824a 0x167430284130eaa 0x1b4615480af15e2 0x19bc59486630735)))) (q (q (q (w 0x1b4420583f30d7e 0x17b417b84630976 0x2bc09280e90d5a 0x2cc00482a911aa) (w 0x1b1c15d8638824b 0x119c38a82df0772 0x2f1217bc1a108ca 0xee415d866f8866)) (q (w 0x2423382df05ee 0xae440042f78342 0x11ec2d285590da3 0x2d7c1f984d90e62) (w 0xedc44284710866 0x2ca407180eb144a 0x6841cd800905ee 0x11dc5ca84a68f2f))) (q (q (w 0x1b4c3cb84631472 0x3ac0718b290c5e 0x28941cd82f701d2 0x2cc00481250342) (w 0x1e5e08080ce824b 0x2cfc5dc813513fa 0x4d623282b705ba 0x1d7c3d8c4b511b1)) (q (w 0x119c5628411026a 0xadc5868bb908ca 0x1b842a584be826b 0x164c2d2866308f6) (w 0x2c345df819b154e 0x18bc31a8b2901d2 0x4d407186270cd2 0x2ee400482b7167e)))))) (q (q (q (q (q (w 0x2435681250166 0x18bc5df41358166 0x68444680e30c6a 0x2ee45868b3f026a) (w 0x4960048125056e 0x2bc209ac0af07e5 0x2364331c42f0872 0xb84505819f0cd3)) (q (w 0x2b1425085dd069e 0x1ab6004846508ce 0x11842f48413136d 0xb5c1cd82d50b42) (w 0x1d7e00480e301d6 0xe6c317866f1241 0x19be00480e301d6 0xb543af84631416))) (q (q (w 0xb5635685dd05ae 0x207c2f584130269 0x2c341a78a1314b6 0xb5e23d85a4826b) (w 0x2459486350269 0x118416a80e301d6 0x104c334475f8d5a 0xb64334c81f0bd6)) (q (w 0x2c34230875f0736 0x49435680eb05aa 0x11c23afc0090166 0x196c400c433020a) (w 0x24594800b07e6 0x12fa005c0e301d6 0x1b5c154839d1812 0x11dc24b86bf0d2e)))) (q (q (q (w 0x2c3400486630942 0x118c337819b05b2 0x1ab416a8b0d0ebe 0x1b4216ac1250166) (w 0x136439885a50ac2 0xfac23d847116be 0x3ac071800b110a 0x1d34512839b05ee)) (q (w 0x2cc00482d50342 0x1a6c23842d5824a 0xb7424b84a11176 0x26f42328467158a) (w 0xadc59f8b0d1772 0x26f424b8bc885ef 0xbdc071862f0c6a 0x2ee400482b7167e))) (q (q (w 0xfac09a846287d7 0xbdc0718b290c6a 0x2ee409280b30012 0x4d616a82b7167e) (w 0x72c478826d11c9 0xd1c1ab86350d22 0x68444682db01c6 0x2ee45868b3f026a)) (q (w 0x2409282d5056e 0x12fc49b8470824b 0x1a5c36b8657020a 0x2435f8685107e) (w 0x13241cf413583fe 0xb0c1948325026a 0xef4001802d004e 0x2435f86950d52))))) (q (q (q (q (w 0x11942338411158a 0x9c341883e826b 0x414442865b005a 0x10e4238850d019a) (w 0x168c00481350866 0x19e442c413588ce 0x1c000839b176a 0x11942338411026a)) (q (w 0xb560888700826b 0x235409281350165 0x198c2088a50826b 0x5d411b42f78012) (w 0x302452b4237854e 0x11c414e8a5b0a16 0x41441f820303fe 0x1a14001802d004e))) (q (q (w 0x1afc34b865711b2 0x2c3400482f7097a 0x10440598ac5026a 0x19e2153c46508ce) (w 0x27bc17bc3bd0d5e 0x10cc23880430092 0x446c83eb8002 0x2b1420882a70cb7)) (q (w 0x24586846508ce 0x4d609a81250166 0x16fc5ab838d1361 0xa9e3db879f0ba6) (w 0x19142e982a9159d 0x132424a82a70cdf 0x242328499098e 0x288c25884b5095e)))) (q (q (q (w 0x4940598135096e 0xa9e25185ec826b 0x1a0e09f81390745 0x1b2234dc1110df1) (w 0x17b2356ca030012 0xaa435684630d06 0x1a0e00488d88bdb 0x6641cd46c98056)) (q (w 0xc6c0658a6911b6 0x374004822f161a 0x1b46070889e845f 0x12ec00488d50bd9) (w 0x494059867d097a 0x1ab423145ed826a 0x15bc57882a9098e 0x174c2df838d0c42))) (q (q (w 0x12bc3db87af0f3e 0x1d7e25884b7096a 0x8bc356c2a90d59 0x210e01584b1096a) (w 0x12d442187c70d59 0x132433746ad8962 0x1ab42318499098e 0x12dc511875f096e)) (q (w 0x49405981350bda 0x4ee09d83a0826b 0x29422f6c6030b49 0x2792337c66311aa) (w 0x227431c46ad8202 0x286c25e865b07e6 0x19be33783790d5a 0x17b615f85ed0d59))))))) (q (q (q (q (q (q (w 0x18e4016802703fd 0x2b1433741ff9546 0x2423284670822 0x1d7e3318a508cdf) (w 0xaa45018137158d 0x11c4f748438012 0x11c2447c1d110b3 0x18ac08181d110b2)) (q (w 0x159c0e148598ce6 0xc0c0e888428387 0x22ce0e983cc913f 0x1aa444781ff0d66) (w 0xfc42a683bd0cf6 0x223e015800907ce 0x11c40648103136d 0x2cc00483e7111e))) (q (q (w 0x11c2447c02b024a 0x1c0808aa31166 0x1b5c36d88590d72 0x2cc004888f097e) (w 0x26da447c02b024a 0x10cc1f584710192 0x24015888f07ca 0x2cc09281350cde)) (q (w 0xaa41538a50911f 0x24231847711aa 0xa9e059888f0cc6 0x17461bc86ad0ba1) (w 0x1744421c1031085 0x223e1bc86ad0056 0xe7a459c379113d 0x22ca45dc13f0272)))) (q (q (q (w 0x19bc1bc86ad1086 0x2cc0928135054e 0x8fe007823e854f 0x23a2337c00f0e15) (w 0x3c473470b801e 0xd7e007835e9087 0x187a468c00f11a1 0x3c1c2461f801e)) (q (w 0x234e00788d2870b 0x26ca473c00f1385 0x3c3fa48e9801e 0x4e00780128feb) (w 0x7200cc00f0031 0x3c03a401d801e 0x24de0078b2e80eb 0x248a4d8c00f14c1))) (q (q (w 0x3c1304923801e 0x253e007894e84c3 0x2e324d9c00f172d 0x3c48a49c3801e) (w 0x3e00788f4922b 0xa9a47ac2bd0b49 0xaf40a049c98bba 0x2a8c4d580ec8283)) (q (w 0xfcc20584d493cb 0x24563863902f2 0xe5c02b49f98056 0x11c4181840b09aa) (w 0x27e408181d10cb6 0x2409288590d6a 0x12c425a85dd026a 0xac23089c90166))))) (q (q (q (q (w 0xeac37385a49437 0x1ab423883730e92 0x286c00381010196 0x12dc25a85dd026a) (w 0xeae05989c90962 0x1692373c2bd144d 0x296c37483a105ea 0x2e0c4f282f58dce)) (q (w 0x108c35f865503f6 0x118c24c84c9092a 0x12d400481250756 0x272425b88d50962) (w 0xeae05985dd026a 0x7ec5c182f503fd 0x125421186bf0cb6 0xeac23284670992))) (q (q (w 0x4d4004812511aa 0x12c425b84b50bba 0x26da17ac9c90166 0x5e423184d50816) (w 0x244d58ac70932 0x119c24a86cc8757 0x2a8c5eb83ab08ca 0x4d44e482f503a6)) (q (w 0xbd600481250bba 0x6ba1d5ca111081 0x6ba366c6510cee 0x42c16a46e7849a) (w 0x1694192868e8e93 0x1b9c338867709b6 0x1b2423d8be5103e 0xac23081351422)))) (q (q (q (w 0x4941f5839b000e 0x136c2d243258166 0x29fc1de80cb0d52 0x2405986c908f6) (w 0x136e192802b026a 0x8be3d7822f0f8d 0xc9426d89d50a81 0x494015822f0166)) (q (w 0x12402189ee864b 0x2c9c02b84db88e2 0xf3423845418736 0x1ae42a089d50d1f) (w 0x12fc36b86db0ce6 0xf941f3841311f2 0x4d409280b3064a 0x136a192c02b08c2))) (q (q (w 0x194434a86770866 0x4076822f0c9a 0x2e8226dc009000e 0x275423885418866) (w 0x18dc40046b98012 0x20fc33f86850d2e 0x1ae400180230052 0x1be235cc4db0012)) (q (w 0xa845b048018212 0x169456382bd1406 0x8b40e881cb0bda 0x1284490865513ca) (w 0x49453b85c5094a 0x23d2150c0b30012 0x19dc59345ed8b92 0x2b1c328839b03aa)))))) (q (q (q (q (q (w 0x756004812501da 0x10cc1f589d508e1 0xce43a343eb87ca 0x73c02b48f58e5e) (w 0x18f434486b31357 0x275403084710c7e 0x27261cd81fd0406 0x18423889ab0401)) (q (w 0x194c07680070192 0x19e435986330c86 0xe644e481af0ce2 0x17ac0bc817b06a6) (w 0x1b24205841309aa 0x2cc25884b5024a 0x125c50982f50756 0x19a2359cb030056))) (q (q (w 0xeac059800906aa 0x2c0c01582f5092e 0x25be4b781d48cd3 0x1ab418181d113f1) (w 0x1ec625887b09357 0x104c26a83950bd5 0x2d3c4d587b10816 0xeac01586b30cd2)) (q (w 0x12d425884971606 0xbd400481250166 0x104c32d89b68cd3 0x8bc231881f0bd6) (w 0x38407384a506aa 0x1ace00481250166 0x1a240d781cf03f9 0x19cc52d85eb06a6)))) (q (q (q (w 0x294436b86dd0826 0x4940598325097e 0xac50986690012 0x1b3407641af88c6) (w 0x7f2339c0070736 0x19ec34986e7052a 0x11c42d2854d0a12 0x2f9406480cb16b2)) (q (w 0x6bc0ea83e708f6 0x2409280b3064a 0xac50986b30cd2 0x118c01583eb08c6) (w 0x29420d7c1250166 0x2e4c192c4710866 0x11dc3348009024a 0x136c52584a10166))) (q (q (w 0x2cc0d784770942 0x23820d7c6b3024a 0x1f1c50582b50636 0x4940d787af161a) (w 0x7f20d7c0dd05ea 0x296c373813705f6 0x189c31a84710ce2 0x168425f8b3f0866)) (q (w 0x207c2f385eb0dae 0x129450a835510b2 0x49405980e101ce 0xbee0d786690012) (w 0x1b6c11682d7097d 0x2a8c0e582310d1a 0x10cc3398ac70196 0xb5e0048b4f08e2))))) (q (q (q (q (w 0x207c2f5841314a1 0x284c33482d706a6 0x2d3c238843312de 0xbec09284630056) (w 0xb5e05981af0012 0x240928b4f0649 0x11dc17d81af0cd2 0x292c16b84a10166)) (q (w 0x241460441af91aa 0x11c42d285071586 0x136c0ea8b930196 0x243c35c84bd0d7e) (w 0x49425d86b30b8a 0x292c0598009035e 0x2b0c1c98a0283ab 0x7542a2822f1416))) (q (q (w 0x7560d782f5024a 0x182423185450541 0x7541bc888f02ca 0x2cc0d784bd0b8a) (w 0x5f41d141af824a 0x8be004875e83ab 0x12843b880b3158a 0x119a150c1af08ca)) (q (w 0x236216bc1af113a 0x2416b82a1097a 0x12840598ac508ce 0x1a42150c1af08ca) (w 0x207415042d786ee 0x27e20d7c1af0ee2 0x118c20580e10cb6 0x5e424c84d508ca)))) (q (q (q (w 0x12d44208009024a 0x6bc15380b30962 0x210436442a185ea 0x12c425a846508c6) (w 0x6bc17a82a70166 0x102c2098be285f7 0x2d5a17dc46305f6 0x1afc37981d31572)) (q (w 0x196c0ff43eb9082 0x19541f589e508ce 0xbec26384950846 0x12d425b84b10542) (w 0x6bc09a8841054e 0x2409280b305ea 0x6be4bd85ea826b 0x9bc0fe41ff93a6))) (q (q (w 0x2e84449826f9332 0xe6c5c984710866 0x17ac2e484eb0ac2 0x494059881f0bce) (w 0x118c1dc874d0012 0x32c56342a1826a 0x13ac270839b0b4a 0xa9e004847b17ca)) (q (w 0x7f413a82711585 0x20fa17ac5c5142e 0x8c0148ac109b2 0x1a42011c0ed0002) (w 0x15842d282c104de 0x9be26c84ef0bbe 0x18217dc5df13e9 0x269c100827907b2)))))))) (q (q (q (q (q (q (q (w 0x10043498007039e 0x193c52d835301da 0x284c1dc82a10c82 0x1dc45ca83f30d7e) (w 0x12d425884971606 0x1d3400481250166 0x32419241cf826a 0x7342a743eb8012)) (q (w 0x1a543198a5b0866 0x3b4563864d0ca6 0x27d447c41cd8012 0x73406583eb0b8a) (w 0xa841dc8353054e 0x2cc23284631426 0x73c09a874d024a 0x11dc0048a508543))) (q (q (w 0x10bc21c8c06854f 0x73c3a680b3054e 0x13b20e7c1350542 0xa9e26c826f09c6) (w 0x8e32786810045 0x1c35f826f1741 0xbec56c85e484df 0xbd41378471019a)) (q (w 0x2534203426f8b8a 0x169430482c1019a 0x9bc0ce84e51812 0x1d3425e86bf0b8a) (w 0x240598477026a 0xa9c5d0426f800e 0x119c06480cb08e2 0x12f435f800704de)))) (q (q (q (w 0xa8423b81350e9a 0x9be0598009039e 0x16942f283450d15 0x18bc1cd84e509d6) (w 0x9bc01184670772 0x73c25e85c50d86 0x49405982a108ee 0x8e09a874d0012)) (q (w 0x4dc0fe82710d19 0x15841cd82970c5e 0x17ac07080e709d6 0xd5450a896708c6) (w 0x4d40048023094a 0xcfc4c4873e8047 0x282c18d8199094a 0x1ebc3e38a251422))) (q (q (w 0x177409a81250046 0x11c40e985408047 0x2400381011546 0x11dc09a80230e9a) (w 0xa5c49641cf8166 0x13842b085ed04df 0x9ba14bc0090c5e 0x17a2137c0090c5e)) (q (w 0x13bc137859f06b6 0x294c1cd8297053e 0xa8407080e706aa 0x4d4011846508c6) (w 0x13ac1cd8296853f 0xd141a9826e852f 0xe6c277859f0bca 0x72c1bb827a8543))))) (q (q (q (q (w 0x1a3452d843b0872 0xa9e31786351242 0xa9c08185d10649 0xa840ce84e50bda) (w 0x1d3400483b9052e 0x11dc24b81350046 0x8e14f81cf0166 0x73214bc5550269)) (q (w 0x247c50e834506a6 0x73c0118467052e 0x2cc14f8477094a 0x235409a874d024a) (w 0x40441a868e8047 0x9b434841cd800e 0xaf4181819d00ae 0x7441cd8acb08e2))) (q (q (w 0x7343178103167e 0x12c45ca86bf0d6e 0x2b0441a41cd896a 0x13645328acb0e12) (w 0x15aa0e7c1350012 0x54c2fd84271716 0xa7e2e98369052f 0x1692150c64511ea)) (q (w 0xaa45d084d912be 0x27544fc84710196 0x2a3a153c0090d7e 0x24fa160c6e90686) (w 0xb042d2868b0652 0xe6c07684e502f2 0x1afc32782a7000e 0x118c1dc83b7172a)))) (q (q (q (w 0x4d4004812508ca 0x12c425b84b50046 0x5fc15042a78166 0x1882150c8f501f2) (w 0x16fc2e9838d15e6 0x131c150879f0f6e 0x288c15384890932 0x4d426f84af024a)) (q (w 0xa8605984b70046 0x118c1dc83b70399 0xa8409a80090166 0x2cc1dc81cc854f) (w 0x125415081350012 0x93c1ae41cd854e 0x279455c8af08583 0x195437981cd08ce))) (q (q (w 0x131c24a84230d7e 0xa840e782a70932 0x2cc25a84b70962 0x1bfa0e6c009024a) (w 0x234a0e7c013003a 0x249c17589b3134a 0xb1418d85bf0ba6 0xa863e08765104a)) (q (w 0xa9e0e681250cf9 0x8dc08f81830e35 0xc6c0878739038a 0x7dc3e082c5044e) (w 0xedc25e86bf09be 0x208c00484bb08c6 0x4d423280dd054e 0x1ea40598023039a)))))) (q (q (q (q (q (w 0xe720e2c1cd024a 0x4ee15482a30276 0x1f943b5841717c5 0x2409d80b2846f) (w 0x8c0048237026a 0x12f40e28477039a 0x1be209dc2a70166 0x8c41141c5803a)) (q (w 0x8c436d4237839a 0xbfc25f837706e6 0x67423385a3169e 0x28e41db87090346) (w 0x4d400481250fca 0x11dc09d81cd0046 0x8bc05941a38166 0x73409a8463076e))) (q (q (w 0x8c62e98296845f 0x74c5658aa3158d 0x1ab444f42978012 0x16f42c0862106e2) (w 0x12ac5bf82971036 0x1ce45a7817f053e 0x1ea406e84df0012 0x18d401842978ba6)) (q (w 0xc60e98acb03fa 0x13ac2ac839b04dd 0x16f4310856f0b2e 0xddc1b980311036) (w 0x24154813706e2 0x8bc23a829701c2 0x12bc09288250ba6 0x8dc09d81cd0166)))) (q (q (q (w 0x4d423183b908ca 0x3e40bf829e8063 0x8de251875e845f 0x2cc01886630345) (w 0x11dc0e68009046e 0x1742018c0b30062 0x241dc83b71752 0x2cc25e84bb026a)) (q (w 0x4ec01883790d5a 0x2d3c0148a388347 0x119c45988bb0fca 0xde435681a308c6) (w 0x4ec01884bb097a 0x2409280b3039a 0x8e46a8023026a 0x39c07083c90c5d))) (q (q (w 0x1d3423286c308e2 0x2ce2aa81fe8063 0x2ca4092c2b7167d 0xe9c3bb88d8826b) (w 0x6540c882ec8277 0x73659e8b748347 0x2ca45ba82430d55 0x8c15b812505b6)) (q (w 0xcfc39941ff81c6 0x8de0dc82f11336 0x43c007c38d001d 0x21ec2d9861a84df) (w 0xa5e2df810f071a 0x21ec5708abb02dd 0x16fc103810f071a 0xf941f384be840f))))) (q (q (q (q (w 0x4340db86fa8547 0xbac59082f10592 0xbd61c7823e854f 0xe8431781031451) (w 0x1a4217dc3770d5a 0xbec192ca13145a 0xd763cd87850653 0x169437485610bd5)) (q (w 0x77428486910d92 0x2a8c1bb8373072a 0x3b400382bf0d5a 0x2e5435f864f0d02) (w 0x5e401584b1096a 0x1006047803e87d7 0x13ac0d54407836e 0xb6c59e8675082f))) (q (q (w 0x179c20985a1172a 0x1e6c3c1834f0bd6 0xe8c136839e8877 0x13b61a784db864a) (w 0x1ed22a0c79f0f9a 0x150409a82fb064a 0x1194231802b1432 0x7a454e87ac864b)) (q (w 0x5fc43c89c50392 0x1ed4103810f071a 0x5fc10345418b7e 0x23f427687450a9b) (w 0xfcc35f83250a82 0x12bc20584cb172a 0x10ec06e84b1096a 0x118c50c84650056)))) (q (q (q (w 0xfac238454f8046 0x177e09a85d1969e 0x17a63cf8af50f99 0x243c2f5839510c9) (w 0x28643da8b4f0bdb 0x190623184130056 0xd742e8c1790ba1 0x12c425a8b950d7e)) (q (w 0x2d3c432435d8056 0x13542f58179072a 0xd742058413121e 0xc6c452879b06bb) (w 0xac50c82d3063e 0xd743c2465b88c6 0x12bc011879b052e 0x1194231802b1432))) (q (q (w 0x1744194435d8c4a 0x374059813a8cc7 0x1f3423284630056 0x1f420386fe8cd3) (w 0x23d43888109021a 0x5cc0bc817b1642 0xed423280dd0cd2 0x38431c440788c6)) (q (w 0x20e404781f30e8a 0xf140db885b007e 0x42408684710df2 0x1c8c03e898101fe) (w 0xca422584550276 0xed450c80dd09aa 0x174423284630056 0x2e541f986bf080e))))))) (q (q (q (q (q (q (w 0x286425884b50046 0xd7423284630056 0x8dc3e1440785a6 0x104c2f645d18f9a) (w 0x14f455b45ed88c6 0x19ce41786698372 0x2c8407f85d10bda 0xedc20584d502e6)) (q (w 0xed423280dd080e 0xce4169835d08c6 0x101e2d082da86bb 0x15542ae85e70356) (w 0x1e7c3e685e9069e 0xfcc33a85df8bbe 0xac25884b5172a 0x19ee0bc84631432))) (q (q (w 0x2ecc1bb837315a9 0x3fc23888690602 0xadc57a872315c2 0x17a432080e3024a) (w 0x5e40bd867b0826 0x37425a854f09aa 0x1194015835d0876 0xa5c01184631432)) (q (w 0x196a1aec625095e 0x177a2a7c4650046 0x1afc33a832502f2 0x12d40118b9507e6) (w 0x118c0158a190962 0x7fa192c54f08ca 0x7fe09a86ab0732 0x13542f481790c82)))) (q (q (q (w 0xc941db840b0826 0x286425884b50a9e 0xc961ae846508c6 0x12d45ca86bf0cc5) (w 0x20c22a7c02b0962 0x196c2a783b7046e 0xed450c80dd05a6 0x8de426879d08c6)) (q (w 0x1edc09a8a4d15e9 0xc9442687cf046e 0x286423184650046 0x27e211bc4b50962) (w 0x1d1c07080310d8a 0x2c843ee817f1076 0x1e74587810f1062 0xb1418d8a2306ba))) (q (q (w 0x119406e802305a6 0x12d42588a1908c6 0x1c92018c23705e6 0x43c2768ae102f6) (w 0x3741ae884d0f6e 0xac018843b046e 0x8c2318a1908ca 0x1afc2098af4864b)) (q (w 0xd74192884d0f6e 0x8dc018843b063a 0x11942318a190056 0xc601184b50962) (w 0x8c3c280b30ba1 0x118c1da846501ba 0xc96011878e846f 0xc941aec1731641))))) (q (q (q (q (w 0x40c1aa863509b6 0x11c407f80c9169e 0xac06e82d30866 0xc0a21dc46508c6) (w 0x1934026863306ee 0x164a26dc0ed158e 0x138428484ed8d26 0x1ab455185a506ee)) (q (w 0x2d3c23884db0196 0x2f9440f8b5906aa 0x8dc21d8a5108f6 0xb4c00280311426) (w 0x208c23284630056 0x1b7419442378062 0x2d3c25f85ed0db2 0xf9401585eb06aa))) (q (q (w 0xca6231841307ce 0xb4c00285d10ce6 0x118c1db83b501ba 0x1e6c19487848877) (w 0x8dc16980050876 0x8de23280310046 0xc4011831f0f1d 0x14e43894237846e)) (q (w 0x4c00c81c48877 0x143429c87c4838b 0x1f0c219843909fe 0xb6c0cc84eb14a2) (w 0x179c40f85a10b3e 0x1e7c2f4834f0aa6 0x1401880230f0a 0x153e11b8463076a)))) (q (q (q (w 0x2cf416d84eb16e9 0x49415b8af5069e 0x1746231846501c6 0xc4011854f0f52) (w 0xca22a7c237000a 0x153c20985e915ea 0x118c23280050062 0x90c1ce4237846e)) (q (w 0x772194c2db16ea 0xc041bb854f8a12 0x1a422efc46b05fe 0x208a2f4c3410696) (w 0x1caa11bc031046e 0xce43ce45ed86aa 0x196e11b80230c83 0xc6c23280dd0165))) (q (q (w 0xce44184663846e 0x37432d8b0f0cc6 0x179a32dc23708ca 0x19ce2758663880e) (w 0x19ee3d48af5069e 0x143427f85370f25 0xb6c21984390332 0x207c2d0859f14a2)) (q (w 0xd3c2a984130bce 0x28643c1879115ea 0x118c32d867b076a 0x1eda345c0230062) (w 0x37432d84af0a82 0x8dc345831d08ca 0xb6c17b81aa846f 0x104c2f385a1167a)))))) (q (q (q (q (q (w 0x19ec11b8af5069e 0x1194231802b0cb6 0xc441180310046 0x13bc2ac868c8063) (w 0xbb4469819904d2 0x18bc15a82bd05d6 0x8de26c81f30b4a 0x169217bc3970b39)) (q (w 0x11c42ef83730dd2 0x2d3c00380cb0d5a 0x24422a0c00901da 0x224c10a83a30486) (w 0x27e459f85a3057a 0x15040bc80e105f6 0xc42ee80230f0a 0x1afc232802b05a6))) (q (q (w 0x1a0432784b1096a 0x2423183b7172a 0x2c8408686fe842b 0xda40bf80c710aa) (w 0x374169872f01da 0x216c3e240c7863e 0x1c4232dc3c50792 0x11c407f898108aa)) (q (w 0x13544fc844b0cb6 0x20c063817901c2 0xac1da80dd05a6 0xe8a063c46508c6) (w 0xbb419f81991222 0xad42d182bd05d6 0x38417d89f9167e 0x1774011854102f2)))) (q (q (q (w 0xac06e803105a6 0x12c425a86bf08ca 0xedc5ca86810c9e 0xc7c063800908c6) (w 0xedc5ca864f042a 0x12c425a80090062 0x1344fc40c788c6 0x16741cb86ad0606)) (q (w 0x4ec26583eb0826 0x241698b4f08e2 0x118c01584b1096a 0x236210ac02308ca) (w 0xbee0bc84d50816 0x240118785042a 0x118c01584b1096a 0x4ea10ac0c708ca))) (q (q (w 0xe941b4872f02f2 0xda41d243eb8f86 0x104c17b84d48b47 0x2435688d90816) (w 0xbde23284630056 0x135419f839704a1 0x10540d682eb09b6 0xaf4181840b0826)) (q (w 0x13446c8677056a 0x3b44fc8651167e 0x8c5a7847105ee 0xac06e800905a6) (w 0xbec18f846508c6 0xac063821507d6 0x12c423280dd08c6 0x31e0048031096a))))) (q (q (q (q (w 0xaac38d41ad864a 0x3fc10ac981015e 0x1c0217bc43308e2 0x215459082c9021a) (w 0xc7c1b4817f1462 0x136e48a8b2a87d7 0xbac493836111a6 0x206c59f853b056a)) (q (w 0x8dc3b283c516be 0x1d941f5873901c2 0x8de06e831f0012 0x2841d1813d0169) (w 0x5cc38d89510556 0x18c06e8b211302 0x18bc313864b0c7a 0x3fc0648b4f0206))) (q (q (w 0xb4c011823708e2 0x294423d88250012 0x12bc06e82a105ee 0x6b406380090062) (w 0x28623283b70772 0x118a05ac4d909e1 0xe3c4eb40a18142 0xe9417688d30b5a)) (q (w 0x5ba09ec1b90346 0xe1c2d381ad9676 0x8de473823f0b7a 0x169a150c38f15a5) (w 0x17c427e42f7871e 0x6e41d2813d1336 0x20c21f5c819063e 0xc9418f83eb0cd2)))) (q (q (q (w 0x118c1da80dd095e 0xc406380a108ca 0x7841c48bce8143 0xbac0d188d30c82) (w 0xb14011846501ba 0x28601880a10636 0x15aa063c2f71085 0x54c2fd8093012a)) (q (w 0x11641e7885a864b 0x16f41c78b4287d7 0x6c00886fe89fb 0x12ac25481ce8c83) (w 0x2d2438883eb064a 0x8fc04b86fe864b 0x54c0a78129024e 0x210c192464b8c82))) (q (q (w 0x7cc3e284fd0c82 0xedc00580830082 0xed406e84af09be 0x8c3c284b10ba6) (w 0xc9647e872f02fe 0x28c00c84590185 0x4ac2ce86ff0526 0x109c0478553024e)) (q (w 0x5fc0a985fb029e 0x18841c788428c83 0x19462e985a9032e 0x13dc0c885f1018d) (w 0x16542b7865109f6 0xed429e88d90826 0x18841b682f4818f 0x13fc2d48197036a))))))))) (q (q (q (q (q (q (q (q (w 0x64411f465189ee 0x16a41c7838709f6 0x17bc2b388cd0b4e 0x104c2ca856f0ca2) (w 0x14f406388d90c82 0x2d24265871100fa 0x37400284af0276 0x1194231802b076a)) (q (w 0x1e1425884b50ba6 0x1cbc19287c30046 0x118c232879f11fa 0x1a0409a8540818f) (w 0x2e5435f83f30c9e 0x135209dc4b1096a 0x102c3d5832583fe 0x8c098813b076e))) (q (q (w 0x118c01580050bba 0x31c25884b508ca 0x216a327c0310142 0x112c23887ad078a) (w 0x1354041810303e6 0x5e4070878313f2 0xedc1f9813b026a 0x1401885dd0046)) (q (w 0x1194231802b076a 0x194625884b50142 0x19443d588fd0e75 0xc405080c70c9e) (w 0xc0c0268ac68c9f 0x11c42ce83970d5a 0x104c26a81ff169e 0x8c098813b0816)))) (q (q (q (w 0x118c01580050bba 0x31c25884b508ca 0x193c26f80310142 0x1e0c47e872a83ff) (w 0xac17d872c8ca3 0xc96205832485f7 0x7fc17d88fd0276 0x12c4063864f09be)) (q (w 0xc42ee8023096a 0x1194231802b000a 0x7fe3e080c78142 0x13840ee81410d19) (w 0x1654438829b054a 0x10cc2178439015e 0x239413a85968283 0xd2c34683770536))) (q (q (w 0x138427282db0682 0x504528847b0b4a 0x18bc0118141856e 0x1a1409a86e10546) (w 0x118c01581250c6a 0x7fc23280e3000a 0x1b8415183bd018e 0x143d481350d62)) (q (w 0x28423284630056 0x8da063c1ff018e 0x5fc39c41ff8542 0x4ec1db8324846f) (w 0xc42ee84b50962 0x8c231802b000a 0x11943db80e90f9e 0x50217dc0c70142))))) (q (q (q (q (w 0xac31a86850c5e 0x26dc23280e308c6 0x38c37082fb0546 0x1f3c3db8135024a) (w 0x1194231802b018e 0x31e0508023000a 0x60c0b98ab30e1d 0xbcc3c188a5040e)) (q (w 0x5fc0c187068283 0x5cc26a84550547 0x4c0478a8485f7 0xc743a586eb1086) (w 0x111c147861d166a 0x64204800a864b 0x49c09583250082 0x111c08780dd05e6))) (q (q (w 0x229c10386508017 0x5ac0b786210016 0xbcc257810f071a 0x37425885bf0ba6) (w 0x3a417d800b81d2 0x8c23280dd0282 0x31c3d48141895e 0x81a17dc0310142)) (q (w 0x1e3c30ec31d046e 0x3a406e84af0046 0xc40a0846505f6 0x1dea018c0c70142) (w 0xc74087814182fe 0x374074874705f7 0xc43ce87b708ca 0xc601180a1018e)))) (q (q (q (w 0x43437c80210a81 0x1f340bf8b210212 0x28606e879b0e8a 0xa8a063c17f0e55) (w 0x19462e9864f9692 0x294375838f15d1 0x49c3868021047e 0x1e145a485410252)) (q (w 0x53c1d285670e96 0x174c1b4829f0bf6 0x196e25780dd0ca2 0x4240868021003d) (w 0x1cbc3958b210a82 0x37405086510cb6 0x126424b84890046 0x1a1c24a84770d7e))) (q (q (w 0xc400284230caa 0x27401740a1896a 0xe3c4b5816d0502 0xfc1af8147011e) (w 0x4403b81b710aa 0x2c84084810d0df2 0x1d1418f80f902fe 0x1974148402f8f36)) (q (w 0xe3c05282bd06e6 0xa6c38686930ade 0xa942ca823f0526 0x1e1409488911692) (w 0x154c5c583a50e96 0x5fc2fd814f053e 0x2762e9836901f2 0x2cfc2ef83731689)))))) (q (q (q (q (q (w 0xbb419f82b5073e 0x11c400f81b705e2 0x2c8407f8109021a 0x1cbc34384950ca2) (w 0xbc04e872b063e 0x12bc24b8467076a 0x132425a80050846 0xc424c8489098e)) (q (w 0x26ec10d45418046 0xa4c2fd81b104ca 0xe1c1d088d3047e 0x28c0b78371071e) (w 0x1ac5a482a30e0e 0x3ec00f8017021a 0x1cac18f854101e6 0xed401785d3013a))) (q (q (w 0x1421180a108ce 0x12d424484af0046 0x13242638499092e 0x79c187402f8062) (w 0x6e42b5838507ee 0x2e442fd8a790362 0xb141b488ef11ee 0x288a04ec5d30b7e)) (q (w 0xbc17988f5044e 0xbe01884970932 0x1e3c39c85a3053d 0x104423380dd1046) (w 0x12240118a510942 0x8dc002803108ee 0x2c843c740a1805e 0x8dc01180f9053f)))) (q (q (q (w 0x1ce4219847101fe 0x234a050c02f0142 0x1c040c180a315be 0x3cc07d871b0bf6) (w 0x165410a82ab0aa6 0x174c23880ff015e 0x8c3c787651046 0x10e42178433095e)) (q (w 0x28425284a314a2 0xbc01884770912 0x144c40d40a1800a 0x10e418781c903d2) (w 0x16fc528838d0866 0x11dc25082158fb2 0x28418d82c50062 0x150601780230f1e))) (q (q (w 0x27439c84a30429 0x11dc24485411046 0x28418d82c50062 0xbe01780230f1e) (w 0x6c40db874911d1 0x3fc23840a18eca 0xe141af8896842b 0x125c3d4438b8716)) (q (w 0xb022a0c02f0062 0x25441d1859d06e6 0xab405e42c18556 0x5340a981591086) (w 0xb043874159811e 0x1c0c03b815982b2 0x1d3c2448109021a 0x108c35084c9098e))))) (q (q (q (q (w 0x12d424c872d02fe 0x1ed401187830f42 0xc401787a90a82 0x5fc01187830ef6) (w 0xc43d484990e5a 0x2f4c05e45a3805e 0x222c0b7814506e2 0x434160870f0146)) (q (w 0x3c407b870300d6 0x1a8426484c7095e 0x5fc3d084b50846 0x8c3c184990e5a) (w 0x177e018802f0a82 0x42408681590e05 0x131c3a784890232 0x12d421186a10992))) (q (q (w 0x1264396817f0f42 0x15043da80230f06 0x1ea42ef85a30062 0x29405e4119805e) (w 0x54c01f8843041e 0xed4160870f011e 0x8403b813b08ce 0x1324263874f0912)) (q (w 0x12d421186a1092a 0x1264396817f0f42 0x15043da80230f06 0x1ea42ef85a30062) (w 0x25c411f413b805e 0x28c0b7838f1086 0x4ec38182c10e1e 0x4641308129024e)))) (q (q (q (w 0x1cb4350817f0bbe 0x126426384c90846 0x122425787a9096a 0x1ed43a787a10062) (w 0x294208cc02f0a82 0x7a459d413b88ee 0x43c5e7816f02b3 0x166c155870f0302)) (q (w 0xe342e986210ade 0x126426387b50e5a 0x1e0c01884af092e 0x4643cf85bf0046) (w 0xbe01787a9005e 0x1c0208cc1111135 0x4ea107c0f101ee 0xc424b87d90942))) (q (q (w 0x2bc15281aa8277 0x3ac3138671155a 0x4043f4862d05b6 0x8c3ec8125056e) (w 0x10cc2388497069e 0xe3408c820e8583 0xb043e0831d0c3a 0x12943c787390276)) (q (w 0xc42578023092e 0xcac3cb413b805e 0x119c016862f0d5a 0x49415b813505be) (w 0x210c32542c18cce 0x2d34388432b8ea6 0xf2423880ff1692 0x174c19584fd0f8a))))))) (q (q (q (q (q (q (w 0x1043e6872f02fe 0x1286103879a8657 0x166c19182790701 0xc8e15589510746) (w 0x12863cd8b6b0941 0xb4c011817f0016 0xb0406e8b290656 0x12d421184950d86)) (q (w 0x4ec24c84770012 0x12bc0188489005e 0x174c32782068017 0x2c3958745114e) (w 0x8c06e8b290656 0xb0409d8489095e 0x12d421184950d86 0x11dc01784990012))) (q (q (w 0xd045a2400b8062 0x136431782bb05ba 0xe02103c4670772 0xcfc1cf82dd0572) (w 0x81c5ab85750c82 0x11dc00486c30912 0x1e1403e87cd0062 0x4a411f43818046)) (q (w 0x210c0a9814f0126 0xe043e284fd0a83 0x174c397817f0ea6 0x122400583230e22) (w 0x1a9409d87cd095e 0x1b0c16084c70992 0x2425a8423092a 0xc423b802f0932)))) (q (q (q (w 0x8fc15780bc8017 0x5bc0948145071e 0x1bfc08680a302d2 0x1f400580f101ee) (w 0x131c25783230e22 0x5fc3a986a50992 0xb0401187850e5e 0x12d421184950d86)) (q (w 0xc423b84990012 0x3dc37f400b805e 0x2c020832b01e2 0x4ec24484af0e5e) (w 0x108c24a86c30582 0xbc24c8009096a 0x1be2005c03108ee 0x128408c82cd01ee))) (q (q (w 0x43c0bf838d10f6 0xc9205ec79b16d6 0xc8c093812b038e 0xe34130816f0c42) (w 0x16fc3a580c7021e 0xc742a641698ba6 0x1324263848902d2 0xb0400580bd0d4a)) (q (w 0x12d421184950d86 0x11dc01784990012 0x8c257813b0062 0x28c191870c82d3) (w 0x1bac4e3838d02de 0x56431041c7818e 0x5fc1c6887902de 0xc742e985bf021e))))) (q (q (q (q (w 0x3c407b81c702b3 0x132426380bd02d2 0xb04011800b0d4a 0x12d421184950d86) (w 0xc424c84770012 0x2f601784af0276 0x15bc39e89a716ad 0x21e431081c903d2)) (q (w 0x229c2e9810f071a 0x16fc05e872b0e8a 0x108c36182c10016 0x12d424c84c7092a) (w 0xc423b84af0046 0x2e004813b005e 0x2cec2c483ff02e1 0x8cc11a81e9059a))) (q (q (w 0x9bc43c887b0c42 0x174c3b2810f071a 0x2f63e0831d0b7e 0x208c011878f095e) (w 0x119a0b4c13b0016 0x12fc20886e11652 0x1b3a0e3c47714a2 0x71c1a486d30582)) (q (w 0x255c004812508ee 0x4ec0058169056e 0x6aa005c02f0062 0x3743f0402f8ce2) (w 0x5a6271891e8277 0x2e420e3c54f0b49 0xe0c11f43238372 0x125c41243258712)))) (q (q (q (w 0x2fea195c00b0062 0xe7c1d083410696 0x3c437d811906e2 0x1d1c3db82fb01ee) (w 0x126426484950c8a 0xc743f98477096a 0x1e74195884d0f9e 0x2094018800b0046)) (q (w 0x3e415342fb8016 0xb043db831f06d2 0x108c3a38b9502fe 0x11dc25a8499092a) (w 0x1fcc011879d0062 0xbec005832b109a 0x1dc2005c00b104a 0x11bc236804b175a))) (q (q (w 0xa9e5d684648063 0xb06237846d0096 0x26e211ec23d08c9 0x1dea17dc4c30b0e) (w 0x119406e84d102e6 0x1692195c46f01fe 0xe0631c84e515f2 0x119c446802d13fa)) (q (w 0xe021ffc2b70fd2 0x119c16f82dd12da 0x69c15282508703 0x173c346834b0ab2) (w 0x2a4c26c808d0b4a 0x2d7c1f982b70c92 0x10b4160862f136e 0x3240158b290816)))))) (q (q (q (q (q (w 0x118c11e817902f6 0x242688465099e 0x236237846d0096 0x16fc07c838b17dd) (w 0x1df43e687450f6a 0x1e0a11ec8a50f36 0x9463c2872b044e 0x4bc0b9818512a5)) (q (w 0x79c43c409d813a 0x1dec07b80f10e06 0x3fc04e879f02fe 0xd9c0d88b90813b) (w 0x1cbc396872911d2 0x229411e8251013a 0x5fc097409d81fe 0x1e6c3a287b5025f))) (q (q (w 0x130c00c423d81fe 0x23c05286eb02e2 0x8fc5a4838f0e1a 0x2e2c09481270256) (w 0x17ec0a781530aca 0x31c1b480f9045e 0x174c3a5872b0f06 0x1eb442786c28583)) (q (w 0x137c1dc87510c5e 0x1304095888a8717 0x116422d80a30032 0x14f45a483e30e1e) (w 0xed4035838b0f56 0x3dc07884670e06 0xf14004877b01ba 0x1254245846d0096)))) (q (q (q (w 0x4bc0bf85d30202 0x27407f823d0582 0x23424484970932 0xe2e005846f0046) (w 0x184c250c0a5110d 0x5fc0a782611086 0x78c054805c89c7 0x15365c585fa89cb)) (q (w 0x1c0c2728843047e 0x153e3a78129024e 0x53c421838f0941 0x20c5a4870f0a9e) (w 0x2406e8ac70042 0x404236804b078a 0x4bc0bf874f0ba6 0x27407f823d0582))) (q (q (w 0x23424484970932 0x1c0a250c46f0046 0x4ac22d80750032 0x138c42d8293024e) (w 0x10d438787ad0b36 0x27640bd842b109e 0x18bc31c882b0d86 0x1d3c24a804b078a)) (q (w 0x119c04183b502fe 0x11b424581010942 0x8f4160812f0012 0x122424c8497013a) (w 0x8c23780ff011a 0x153c271870e80eb 0xf1403a80211692 0x20c0bf874f0ba6))))) (q (q (q (q (w 0x8f4160812f08da 0x2342448499092e 0x1d6011846f01fe 0x213c3d6853b09b5) (w 0xd8c1b588430d86 0x137c1dc89650c5e 0x842a744db8e9e 0x210c052838f02ce)) (q (w 0x27f45a485f90e1e 0x20c08e807509b6 0x5fc1c584a108ce 0xf14004812f0e9e) (w 0x1254245846d0096 0x8f416085d30202 0x122424c8497013a 0x2c23780ff011a))) (q (q (w 0x14f449140758046 0x108c31c83b90e76 0x1740f5873d109e 0x7c27280a311a6) (w 0x37407980fb08ce 0xa8c3838b2100fa 0x1cb4394831f1692 0x8f42e982c100ea)) (q (w 0x24011809d0202 0x11b402583c501fe 0x126424b848908de 0x2aa203ac00b011a) (w 0x16cc0f4809d8986 0xe3443d8879052e 0x774472423d8b7e 0xb062cd829b072e)))) (q (q (q (w 0x621c5c17b1215 0x23c375823f05f6 0x49c0958093012a 0x1d2c0a781530252) (w 0x2fc22d801885f7 0x5bc26081450986 0x3c437580a3110e 0x18b419f82fb01ee)) (q (w 0xe340bf8bad08ce 0x1e1424480ff0012 0xf141c5870d00fe 0x1cac237846d0096) (w 0x516011808d0932 0x18bc386817b1055 0x31c06e80eb166a 0xbcc08083ff0642))) (q (q (w 0x125c07f8023028a 0x11bc02582d30932 0x2c046807508da 0x2edc23640c78012) (w 0x54c1568842828b 0xbee22d8095018a 0x2e8429e82070f85 0x20ac225842d07c6)) (q (w 0xed423683c509a6 0x81c29f44a188ce 0x10d45d084db8d86 0x133431683990b36) (w 0x125c245804b0012 0x3a1ccc467092a 0x1c743b48185128e 0x128418e83e30a7a)))))))) (q (q (w 0x119c1da83c50106 0x20ac5d082070896 0x2423684d3085a 0x122c07f81450732) (w 0x11bc0258495092e 0x31c046807508da 0xb02250c00b0716 0x19fc42782c1886a)) (q (w 0x18ac21189d91056 0xffc0758b290c5e 0x122c01184a10202 0x11b4237804b092e) (w 0x24005808d00ea 0x943 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,67),(5,38085627907365398196707413),(7,77075810226505036154028182),(9,119860593524869),(10,468418347013824560),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,544992735355641897),(23,14315123785353289572356),(24,37782510954693660795912245),(27,108313439240333),(30,71335183677961894102401192),(42,8191336262859966857351),(43,98531291680769657035685929),(58,5172326446394993095449676016689204),(66,67076786413621),(67,27808430067862573416587269),(69,468430992672546863),(70,3911146644473501114453),(78,633902378359595182180152098990),(79,9408884439714383601799),(80,77075810226509983956377696),(87,57180980633648),(89,55617266090229096201887836),(90,468430992873914404),(92,8449437547608159887508),(93,69827377856572),(94,9408979010354728927286),(99,5172430434870003753244313514598485),(107,100067639189659),(109,7748456756011550802067),(140,855785096552456327),(146,47832447229959),(151,99517144998038),(153,68726725247027),(154,123615875171906914477318165),(155,34088081924117),(157,98416290398261),(158,5192928284427870871782033651474580),(160,828755250706038932),(162,28412966877248269764976661),(164,547232367410423296172934414472),(168,7564052382712339865754),(170,8228238735114278961292),(172,9408979010355669049501),(174,563003285842878496),(177,212945636320753039272520499204),(178,4685941425714160394281),(180,309516445619316224125420584997),(184,67103426624814250410000526),(195,1182075622925584638699248678375628351238979588),(196,7674633757517434462344),(197,572010484829134927),(198,8781695141208258961583),(199,9224227824150620070045),(209,101167217795220),(210,119989023840511190087385094),(213,10773348923201055662084),(214,8818579617206003564694),(215,55617266090229096470249509),(225,76473302878739515617616004),(226,1135026966690889852),(227,727945617956964711570090549254),(230,20771215902900592399545999120702521350),(231,8043708269823003770934),(234,10625756965009499586576),(237,10846928735012546469894),(238,10847144907794660253702),(239,55617339886213689806479454),(249,544992186539368455),(250,1035927981531652230),(253,222108194734179),(255,77380661294707545201705110),(258,21104030009139818081447655068085469228),(259,36264914492018204440254753431783131680017729355782),(261,101167352037439),(262,68723436593188),(263,86321663098976),(264,1319612968828518444),(266,10134151238),(268,68726725238869),(275,139100503318685),(278,218259904036963),(279,9408979013656687059101),(280,631425893006340758388262281364),(283,10805313564),(285,28413151353713248478396437),(286,77380661123576807480959126),(287,102266259734690),(296,9334809135724735299612),(302,6383316631413488566420),(304,549711874340253388804092772500),(311,9408668240540165546146),(313,30239925592079),(315,631424986976067851716553605270),(322,1107986125795221654),(325,10256777048639016419346),(331,1153061707239063735),(335,6678442013096541945896),(336,9445881505701805949078),(337,10804756496),(339,3394583745221254897670),(352,400189345531972710796936954692658757115910),(353,14905230450026009223186),(360,66497856775238581375606917),(362,824241754735673440),(363,14905446627756328017964),(369,1842030525804879918),(378,1148522920823586978),(379,1153061708313116847),(381,42041298004417267048426539611791171720),(390,855785096552431766),(394,828761848849604741),(401,1031427681043259561),(402,105015642783906),(404,2028404387190916764624879892971526),(405,55616823138670702941102165),(408,1135011022027194523),(410,76774980719648480066453646),(412,17114259637),(413,1108009767241474203),(420,12839492374438441771036),(430,815244451354148897),(431,851279847053607069),(438,1148553160883421371),(448,171522918010841304289805480451718147883014),(450,1148522920622260386),(453,6510329873),(456,563003284902903825),(460,1405091244512935305043258882219436498724511764),(461,468422192754098183),(466,1031427680908943508),(469,16912310364),(470,887298196832829572),(471,896305396087570564),(472,14631461010),(473,124804368744580),(477,1459212463857246212),(478,1459221259950268420),(481,125358017388676),(485,1468220762757849127),(486,1468229558850871302),(490,1062975419496824969),(492,53330475032593),(495,887310292400390292),(501,8523328114940160647304),(503,16913375373),(505,15053020595190753755202),(507,923326993851793540),(509,119989097627488584571437060),(510,932334193106534532),(511,20937856182685817221333017507341156358),(512,59243416400319521383055493),(513,986377388634980484),(514,9408884439714383839398),(515,67623992074276),(523,88255606532848564664836100),(525,572025878663045180),(529,123314344747336099095494722),(541,1040457421158686884),(543,139654017458350),(553,436899746557460497),(559,139654017433774),(577,139652943691931),(579,1148538865957093533),(592,5172403200189139474878265733865557),(610,554003234286264358),(621,51839621090394685854073196280005228742229287473606881279977095174),(625,42706622005503510368926361760004472977),(626,7305698876042572267655),(630,32040297805993102333558828),(638,1148555359436914863),(652,1071984270166769830),(654,125906229469331),(671,17614299425298978765985462970919084038),(672,626464157218677832465591206033),(677,20605062413336741328394044425954705412),(678,626473225859542497703018864788),(680,14610298722576773791788),(689,13429788191944442740780),(693,130307430383788),(694,138554371571884),(701,572024229798355023),(703,13503584176538181550126),(709,66498484090646673965162644),(713,224307217989731),(723,1153061708313116862),(744,309512818325312516277162909736),(756,1819512527668027438),(758,756690507694317608),(761,2287666511357753499685),(783,105015844151461),(787,1751936540138848260),(788,53332018438164),(789,1769950938648330244),(790,230282539526695494737429979142),(791,1787965337157812228),(792,8191210155471317213334),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,7748447747163028619411),(801,3318025),(803,74357498236005667501957255),(809,3318037),(810,3350805),(812,3252503),(815,3350807),(816,3186971),(817,563000534983155748),(818,3318043),(820,8449491592453157101716),(823,8523251547150365327510),(825,37782953708079374922121269),(826,3252517),(830,69275675443252),(832,3252519),(833,32040223973969267557703684),(835,3350823),(836,1769972931565568044),(838,1783483730447679532),(840,1819512527466643500),(841,1842030525603495980),(842,14352044320389790793794),(843,14499618272979467206722),(844,14794766178158820032578),(845,9297983254904349687932),(846,307041168527758110209454997532),(847,1153061709319823535),(849,38085074311363111413989420),(851,572025879535558743),(853,8275485593013860417286267382284336),(854,47832917008403),(855,3318085),(859,3252551),(861,3318087),(863,14942340130748496445506),(864,544992186539229222),(865,14610298737421724516418),(867,15053034108739421585474),(868,32040223973969267557703701),(872,262471398990104467994314973190),(874,3187039),(879,80273342496875),(881,14757962780698666025018),(882,15053110685878018850874),(883,10773389486384832880644),(885,756685010740740136),(886,262474119626695511910847709250),(888,1026940575633997924),(891,80273342496852),(892,1134987379439861884),(893,1143994578694602878),(894,80273342496854),(895,819735405523927094),(896,80273342496864),(897,810728206269186100),(898,657604719426961424),(900,468429893161099341),(901,74355727132377067843403924),(905,1044962122512498852),(906,3984965149811403989012),(911,53803323994527483543601180),(915,69825901404230),(920,544994935452770340),(928,1148518522441482390),(934,68726255427661),(936,8523422683936004055175),(938,307042076661112988414421516332),(939,3984965149812410720297),(941,563016480653590596),(945,8388976672),(947,71637267518359673010102420),(951,563007134804615245),(952,68725986992148),(954,6789163015433608151173),(955,53332018831392),(957,828755250907365524),(959,68725181653069),(964,3837377668281373466665),(971,3209981194294503047187),(977,2150098844208105591415721020260358),(988,70126147029243144514740388),(989,119860593524856),(996,69827377684559),(1001,100615448461432),(1003,8560329705973257527462),(1005,8560329705973257527465),(1006,8523224525002509721750),(1007,455617248347862546894679744606),(1010,2515281263158786803703400460992540),(1011,454893802491289620),(1012,32989040254996),(1014,80273342496888),(1016,8449437547607555735699),(1018,77075810226508334890238102),(1024,1134990128218931324),(1032,12027736554903505084422),(1039,68725584339004),(1045,980480551227332701892322541600),(1057,1139514621251829917),(1059,98531955759052710952189958),(1063,56631359103055),(1064,1035927977974374454),(1065,990895282853224595),(1066,6936804533563372576901),(1067,69827377741886),(1069,8523332619641111781512),(1070,279253416822562857),(1071,139654017376430),(1072,1071984270166614182),(1073,4685968447862754295870),(1074,67624126308374),(1075,69825297047574),(1076,34088551882774),(1077,6936791011218812985484),(1078,10134519892),(1079,1040432680804884615),(1081,101716973256744),(1082,69823015346224),(1083,544996034964226096),(1084,1148519072331514006),(1085,1148519072331612310),(1086,101712879058984),(1087,1153061709319864508),(1088,76473265944723366846775390),(1089,69827176415287),(1090,2435213424755130548228),(1091,855770251199168654),(1092,1112492474403037332),(1093,999885439275024526),(1094,30240126828564),(1097,262470492037476332793191841836),(1098,846777897163399315),(1100,9408695262688423854230),(1104,1153060607526084765),(1105,81919253839900),(1106,101708449873960),(1108,1842001935952134150),(1109,936835043887792261),(1110,101712006660136),(1111,101716167950390),(1112,1787958740423688198),(1114,1044936279962443912),(1115,1153060607593250925),(1116,69825498669118),(1118,9445872477612233072813),(1119,5172588922931659683369712834707592),(1120,10134519894),(1121,454896551270359060),(1122,4026867744),(1123,69822679760934),(1124,9371842310234642235534),(1125,9224322400842373619866),(1126,9445881522749001547998),(1127,17614360195764021198591594200123359236),(1128,9298203974172413624516),(1129,1139514621721690274),(1130,7181500457),(1131,32989040255012),(1132,262473514794756239832709087236),(1133,828762948898160788),(1134,69825498636358),(1135,9335097462319832735940),(1137,4058752127206357917734),(1138,34088551882790),(1139,77380661402821424854696098),(1140,77075810226509984157679766),(1141,9224412492627606724791),(1142,8707908163813707055189),(1144,3837377660034230853670),(1145,454892702644117542),(1148,69827377856604),(1149,69822679785510),(1150,53332018634781),(1151,68723033915412),(1152,3689691126247949647876),(1153,1148555905367113890),(1154,8389607469),(1155,68727664451629),(1156,4686036011750017957937),(1158,68727664844892),(1159,68727664713805),(1161,846777897297813668),(1162,1040433780048076967),(1163,752158319288533062),(1164,1044961022798503973),(1165,67623992074260),(1166,9224480046622017282195),(1168,119688268305299409180672066),(1170,55528894308390),(1171,828761849185280148),(1172,9224227824150620029085),(1173,9335097462319832473764),(1175,572008833883758630),(1176,55531847458893),(1177,436900846605959197),(1178,1148555359906676919),(1179,77380587633858430155210914),(1180,9408965512754617868478),(1181,9224480046622621188243),(1182,13221199957),(1184,30240126844950),(1185,68727664902197),(1186,8523251546600273920150),(1188,563000534983155732),(1189,1144006670839177256),(1190,314470321470415540720478142508),(1191,981897982156251301),(1192,4161011729),(1194,8117553784115428565140),(1195,46732801359901),(1196,562996686222671901),(1197,32988100558865),(1198,1107986675685277862),(1200,572025878663061559),(1201,130299510718512),(1202,633901773084911518938060529812),(1203,68725181227028),(1204,100617462030469),(1206,454892702778163205),(1208,66497856833787026402869393),(1209,9408915964908889538722),(1210,846777897163571221),(1211,563017029335351325),(1212,9076694401758298259591),(1214,1026919679208005684),(1215,1144039658134380649),(1216,815244451354149009),(1217,262463237818372264576912883718),(1218,68727664844860),(1219,9076838540034976899143),(1220,846777897163456669),(1221,69827377725500),(1222,9076843046387409870919),(1223,8117414171977224265876),(1224,1002768005627685544232784904196),(1225,126452360929364),(1226,815233454559920213),(1227,1022420481855627428),(1228,144296839210555928168030771995941166981159),(1229,1022418282630906004),(1230,8191210148874247389329),(1231,1135011021691650204),(1232,1031424932129947781),(1233,9445881521099733065791),(1235,495453140528439334),(1236,8523251547150365401238),(1238,1026920778719633462),(1239,572016533284118576),(1240,76473265944715673285705885),(1242,66497856797758229383905413),(1243,30225949706249592599789572),(1244,1071978770998018193),(1246,68725181423645),(1247,77380661402821421431185430),(1248,1135032458745421929),(1249,71939646596761015184359593),(1253,454896551270432809),(1254,563005482785480745),(1255,69825297080375),(1256,1747442840008957956),(1257,4612172464368527310884),(1258,243207025671061508),(1259,9445881522749001416894),(1260,15053020599039849799746),(1261,9445872513899807023124),(1262,9408965480865357799581),(1263,7181500464),(1264,463901001544704022),(1265,1153061709319749815),(1267,15301681193),(1268,53332421550148),(1269,572010485097168925),(1270,572010485097603104),(1272,1153060605445120093),(1273,130307430523052),(1275,26391299227677),(1277,69822679752751),(1278,30226281734106831722168324),(1279,247725470047715335),(1280,1144034165945630846),(1281,468400752277233669),(1282,14831755284),(1283,8389484597),(1284,9408979012556504359090),(1286,69827377799228),(1287,4612154448320481894436),(1288,8389484636),(1289,8389361723),(1291,69827176046639),(1295,1652879341253935148),(1296,3099395315889445421062),(1298,58830852235300),(1300,30239858483222),(1301,172884213733456389037998651504255488417796),(1302,68725651120160),(1303,55531511914573),(1304,846776247694729373),(1305,468430992672219143),(1306,486445941273698340),(1307,3837386691975785865248),(1309,8523702366),(1310,8523595835),(1311,262474118076966323544475885574),(1312,468430992873545735),(1313,572024229395554336),(1314,69827377455136),(1315,108312969494662),(1316,74357461157846294518423702),(1319,8560118013149324804231),(1322,58830852235332),(1323,69826370846779),(1324,66800715437450194964250757),(1326,119860593524822),(1327,1139532215585316984),(1329,119860592836685),(1331,7305658333200229924999),(1333,68727664812061),(1334,122408425186410819356295234),(1335,906210193905181372407999758382),(1336,563007134804607024),(1337,563003286044188704),(1338,68725987065885),(1339,1010197460063806521014512951362),(1340,103366442524835),(1341,1130504673687797908),(1342,68726725247067),(1344,55528894341140),(1347,69827377872990),(1348,6493974569610130817159),(1349,981896878684758136),(1350,3837386693622704234528),(1352,8560081976655522889765),(1353,56628540227631),(1354,463901001544548359),(1355,2535563670948496279326199804018734),(1356,130300517253180),(1357,1076417492459208742),(1359,53332622876701),(1360,2251609940426824538008949281472556),(1361,47832447107091),(1362,572016533284118608),(1365,9224480046622554079378),(1367,1026913082138239016),(1368,486445940870610961),(1369,53332488224785),(1370,69825901346878),(1372,13503584176538181550119),(1374,9335178527112722612397),(1375,1010197459362776192571587182654),(1376,3837377684775725506565),(1377,69827377872958),(1378,52232909922324),(1380,68726255165481),(1384,572010484829167645),(1387,1148545463832297679),(1388,309517049676330112222436499502),(1389,70126220762173494038659208),(1390,3136189702854964060166),(1392,828755250236260497),(1393,1040435979809628310),(1394,69827176546359),(1395,69822679785494),(1397,81917643235378),(1398,29140413816852),(1399,138554371571901),(1400,60480119504937),(1402,68726725247029),(1403,68723033915428),(1404,15053110685878018875453),(1405,1062977070777794597),(1406,53329871110173),(1407,53330475188253),(1408,4161241129),(1409,68725986992196),(1410,9076870068535266394247),(1411,846777347407683732),(1412,53330340872209),(1413,9408947464267556602022),(1414,876594),(1415,1031424932129874068),(1416,8523224517305122979973),(1417,119860593524820),(1418,86321663098964),(1419,139654017433777),(1420,8449455565305607004329),(1421,572013784035156047),(1422,8523251547150365376678),(1423,9408911461862038323398),(1424,815244452025254036),(1425,21104029996757394931255398484823957557),(1426,1040457421293019305),(1428,15089819494550180372486),(1430,17614380564842425028692158333682303012),(1432,170161456337575601869779096912309474443270),(1433,563017029805056045),(1434,828750302433935505),(1435,707147064107106424),(1436,15053110685878018891834),(1437,16040902799),(1438,563000534513369133),(1439,47832447205383),(1440,1468229559052197894),(1443,10134519904),(1444,1139548151658323985),(1445,950360688592978068),(1447,215421516141055859897210675204),(1448,77078245480485829778735136),(1449,9335097462319832539309),(1452,68727664771117),(1453,69826371084375),(1454,572017629976780822),(1455,30830486412040401280090116),(1456,2576128491667288936085707345477676),(1457,53332622811168),(1458,8560118013149794607239),(1459,86321663099000),(1460,252559716987521837668862312452),(1461,1135008822265348150),(1462,262463237744553761983627837444),(1463,631424986976103888759909777558),(1464,9076870067985376010409),(1465,2435051291319650533380),(1466,2028404386586195586886435954900998),(1467,572017631654699070),(1468,436899197473169440),(1469,572017632325853246),(1471,119860593524832),(1472,262470492037476332790507159556),(1473,14905446626106859135008),(1474,8523726907),(1476,1071983716921057446),(1477,8744747577974843482260),(1479,572024230133956687),(1480,846777347407683748),(1481,19949194611138482535448580),(1482,119687567288493311217205314),(1484,59380607868999),(1485,1071983720276615337),(1486,172884047579944536523232365190066219761692),(1487,25692293401736602496196629),(1488,262474119257666047147430658054),(1489,29140078370836),(1490,51682885427219),(1491,463904850171043881),(1493,69827377815614),(1494,3136189716049103593478),(1495,2535571103424878000936832075251758),(1496,3837386668332997222408),(1499,3136266277794537988117),(1501,6789122481387224498309),(1504,32947065962167475334619174),(1505,51682885640271),(1507,69825297104943),(1510,104465954168998),(1511,104465886945446),(1512,69825297096763),(1513,11878776864),(1515,56630687752199),(1517,97318457409577),(1518,17613609726801645310645872814238875652),(1519,13355434071),(1520,5213210680429446585336746107535495),(1521,59380607877161),(1523,68726724976693),(1528,69827377815646),(1529,4161241133),(1530,8389115949),(1531,123314344747336649186754592),(1532,13221142548),(1536,262474118076930293647676858374),(1538,563017031013433421),(1540,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745328 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea2a7c25b0bf9 0xf8c5d0853d040e 0x134c415844b085a 0x51423383b50732) (w 0x125424b848b078a 0x12c24c84a10106 0x23403a846d08de 0x31e06380090016)) (q (w 0x19fc427842d0581 0x18bc31584231056 0x4041ff80eb1652 0x23424b8075018e) (w 0x24237846d0096 0x206203ac00b0046 0x13ba063c7a9161e 0x49c13042078332))) (q (q (w 0xb0656e846484c3 0xddc09b826b05f9 0x26dc2b0868d0582 0x17ac2f384130b42) (w 0x8ec07383550c5e 0x11942318a130192 0x11bc236804b0012 0x1e3c0978738826f)) (q (w 0x11bc07f80230477 0x4de3d48137094a 0x23a4050836705d1 0xb0618f8765058a) (w 0xe6626084c316fd 0xddc1b989f70d19 0x5cc38d82ab12a2 0xac14f89810c5e)))) (q (q (q (w 0x1194231823b01ba 0xb043e081010206 0x1e3c411846f01fe 0x1d409b80090046) (w 0xffe03a87a90016 0x25a417680d105a9 0xc7c16280a10582 0x20641dc862e8143)) (q (w 0xd441d284670d1a 0xdcc1d1833f027e 0x1c6c4a882ab06ee 0x2414f898102e6) (w 0x8c3c780a10f82 0x6e429e87b8827f 0x1b0c31783b91032 0x234c2fd85531732))) (q (q (w 0x1c041da806b09ca 0x37407980fb08ce 0xf142518493027e 0x404081846d0476) (w 0x2843e0846f01fe 0x1d94411831f0ba6 0x122400480230f1e 0x4fe34d87cc8143)) (q (w 0x2c03a81370141 0x28603a87a907fe 0xb7c1c0802d13f9 0x8ee107877a826f) (w 0xb42f284eb13f9 0xb8423385a10576 0x2dc0ea429f85ba 0x2dd4031824b0486))))) (q (q (q (q (w 0x24840b4842d086e 0xadc2e882db0c5a 0x18bc31f866b175a 0xa7c06480eb0c56) (w 0x8c3ec89bd069e 0x15a42fd41698096 0x130c19f8b7f03ab 0x1f6405e862d0982)) (q (w 0x3fc3b2800f0ba6 0x2f624487c1063a 0x4de233813708c9 0x92e2b3836b0bf5) (w 0x2eb423280bd08cd 0x11b402581691046 0x1d423780230f1e 0x1a4205ec00b0142))) (q (q (w 0x2a4c1f985a50b9e 0x1a42160c3c709b2 0xa6c2d282db064e 0x2e642cd84e109d6) (w 0xb045af8b41086a 0xb5635e8635056e 0xc9e1a581a705b5 0x2ca415b83b705aa)) (q (w 0x2dfa16ac7d901d6 0xa9446743818982 0x2d7c2ca859d0a16 0x26dc2a5840b0826) (w 0xadc4ab87d905aa 0x1c2416042d581d6 0xb0615b832709b2 0xffe5ba83410d21)))) (q (q (q (w 0x141c25384790b49 0x9342ce8597081a 0xffc1a582a505b6 0xd245af8a930582) (w 0x255c01182d508c6 0x1b4c0758635056e 0x40409b87d91652 0x12c0b480bd056e)) (q (w 0x2c3ec846f08da 0x1f7203ac0a100ea 0x2dc0be40a1859a 0x2ae41bb88e4816f) (w 0xd3431640bd8afe 0x5f600c81ce82d3 0x1d1a0e7c0a5017d 0x23424c811f02fe))) (q (q (w 0x8c3ce88250106 0x1d4005846f01fe 0x1e7418f80dd0583 0x1d1a16ac0750046) (w 0x2094160849901f2 0x1d4011879d063e 0x2a42160c2d508ca 0x210c16d81e5055a)) (q (w 0x2804095814f067e 0x20ec392853b05f6 0x2134215884f02f6 0x125c211882b0912) (w 0x1e740418825011a 0x2ca406e87810046 0x11b402580eb0c5e 0x5fc15b87f301c6)))))) (q (q (q (q (q (w 0x3a43a3800b08de 0xb5603a82c10f6e 0xd261bb829b0741 0x10ae421898f047d) (w 0x1edc23782d50289 0xb5600580750582 0x12c3f983c709b5 0x119424584670822)) (q (w 0x1f742db87da886f 0xc421b444b8a76 0xc74225883b05aa 0x3fc23683c50f9e) (w 0x2c16087b708de 0x209403a80230f3a 0xd3c09b403180ea 0xc415b810105ba))) (q (q (w 0x11bc236804b0fe6 0x2c03a82c10f6e 0x9c40ee400b85aa 0x1d604c80128063) (w 0xc04301837f038d 0xcf411f413785fe 0x1ac086811e838f 0x98608482608583)) (q (w 0xf3216ac27503b9 0x10de0ee86850d76 0xc0c2858275009a 0xde425e847116ba) (w 0x1e3a23cc0230016 0x124e011800b096e 0x142c13a868703b9 0xde4306892f157e)))) (q (q (q (w 0x125424b879b04a2 0x8c3c38ad1011a 0x2c237846d0096 0x142c13a8436811b) (w 0xde4306892f086a 0x11bc236804b0046 0x2343c742518016 0xb0a046c0230926)) (q (w 0x23e427085a50196 0xac23088d91426 0x1822161c6bf0b8a 0x243c16144378af2) (w 0x32c42342c38b8a 0x2d41e640cb800e 0x32c07680010052 0x171423887c1018e))) (q (q (w 0x2425e86970d6a 0x3b2065c4b70976 0x32c06481050002 0x2341618463094a) (w 0x171448784bd0976 0x2453b865f0caa 0x43c59040cb8016 0x982076c2370f82)) (q (w 0x259c07642618036 0x23400584b70196 0x3b61928bce8197 0x2c1c49388d303c2) (w 0x1f0418f81a3058a 0x12dc06582c39046 0x1ce2065c08d0016 0x6c4192449392ce))))) (q (q (q (q (w 0x128646981191722 0x128e0f585390441 0xe2418f80170941 0xc7c41187010232) (w 0x3ec24984a18f82 0x32c06e80f901e6 0x32e046800b096e 0x124e07382371641)) (q (w 0xe9419f835d073d 0x1b4423183b71032 0x124c31c8b4f07e6 0x129e08180ff0012) (w 0x18e41dc86691031 0x119c1da841107e6 0xc7c25b84a708ca 0x40c1bc86ad011a))) (q (q (w 0x12f400480cb08f2 0x245a253c00b0976 0x13ec110881b09ae 0x20640dc853d0946) (w 0xed418f870100d6 0x10441f986390772 0x3cc07d846508ce 0x11ac08184a701ba)) (q (w 0x32c1bc84790d5a 0x12dc25d84bd0012 0x108a065c08d0016 0x31c3e044799152) (w 0x3fc2498884818f 0x324236804b0752 0x124e065808d08de 0x1dec0b988b11055)))) (q (q (q (w 0xea407f80c90926 0x32c237846d0096 0x28aa249c08d063e 0xee416183a90922) (w 0x31e208846d018e 0xdec30081db134d 0x33426c85a5156a 0x1a045d081050a7e)) (q (w 0x134c415842d0cb2 0x31c245877b02e6 0x124c23284670822 0x12c1d480ff0046) (w 0x2c065846f08da 0x1282063c08d063e 0x2ad2066c739094a 0x46439e810586e2))) (q (q (w 0x2b44397801f0896 0x3cc07d8465019a 0xc7c06380dd01f2 0xf1423780ff011a) (w 0x7e00580cb08da 0x1c4a046c4d90e11 0x94400f40c78372 0x217c5b8401f8196)) (q (w 0x1ea2065c5c1164a 0x7c00580cd896e 0x1ea458d847883b7 0x1e84452844b0f5a) (w 0x3fc3cf80230f06 0x324236804b078a 0x2c231846f08ce 0x1ea2161c01f03b6))))))) (q (q (q (q (q (q (w 0x8c3c184610656 0x112c3ef87ac8657 0x229423780ff078a 0x8c3c1879f08da) (w 0x14fc005801f03b6 0xf1c19584650f52 0x3fc452844b0f5a 0x11b4237804b078a)) (q (w 0x7c01187830f3e 0x9420edc1db0586 0x2c00f81db019a 0x3a411b811e803f) (w 0x43c23380cd81ba 0x2c25b801f0106 0x16341ce41db863a 0x76c3e042c38c12))) (q (q (w 0x8c3c7800b096e 0x8fa0edc00b096e 0xe72195c3250c62 0x30245b0844b942e) (w 0xd3c14f44799502 0x1dec06e820f0082 0x7c4de82370e72 0x43c18e81db074e)) (q (w 0x206a14fc00b096e 0x1f7431c88d903e6 0xb8415a82bb005a 0xe9c1f9834d12ae) (w 0x1f9400f810f063a 0x12f425d84610822 0x7ce00584b7074e 0x37407482370ef5)))) (q (q (q (w 0x43c14f81f308ca 0x2c25b801f063a 0x2c25b87c103b6 0x934016841683b7) (w 0x7ce1a785e505c2 0xef214fc5790b2d 0x168415c802d08f2 0x7c1a6895705c2)) (q (w 0x1a5435486bf08c2 0x2c25d84bd0822 0x12dc20887e5074e 0xe9c00584bd0976) (w 0xc94421854c882f 0x16bc2db83170712 0x12dc0ed878e88f3 0x24820edc00b0046))) (q (q (w 0x118c07180eb0c5e 0x19d40f9449188ce 0x12442e284611242 0x11b40258a87086a) (w 0x3ac5b641f38012 0x11945998bd101c6 0x12c13c81f31316 0x24237846d150e)) (q (w 0x2c01185c510ae 0x1db20f9c1db003e 0x11b2249c1950fba 0x242378467173e) (w 0x5a2250c1db003e 0x25343064169874e 0xd2c31644a39812 0x10441d386bf0946))))) (q (q (q (q (w 0x5fc08c823a8947 0x122c39c8b9d06e2 0xf1c251423b863a 0x134c40d44a38096) (w 0xb74186839503d2 0x181c30685a106e2 0x128c5d0842d086a 0xe9c51e81690476)) (q (w 0x3fc18e841108c2 0xe0c30f41698096 0x4645278b650477 0x129e07886f88707) (w 0x2c237816908d9 0x12840f981db003e 0x18341ca862c82d3 0x2e84216843509a6))) (q (q (w 0x10441d38a3d0946 0x11b40f9c04b0916 0x7c00587c108de 0x5a60b484a103b6) (w 0x11940ed814508dd 0x6aa0a2c01f02d2 0x5a616f82dd0492 0x11b400581f30941)) (q (w 0x7c3c781db08de 0x7c1538023028a 0x76c237846d0096 0x169428483cc828b) (w 0xbfc34286030d76 0x12f423581370602 0x9cc05b83a0826f 0xffa05bc37913f6)))) (q (q (q (w 0x2340edc3290696 0x19fc03180b703ba 0x103420c866d0c7a 0x18bc313862b0c6a) (w 0x119c24880eb0fca 0xde447d82f3000a 0x18b20f9c2b712ae 0x140f984171646)) (q (w 0x40425e84bb05e6 0xadc092813708e2 0x51400f80230016 0x239416a860c826f) (w 0x2c25b813683e7 0x76a09bc14504a2 0x1415b8379016e 0xedc20a840b05e6))) (q (q (w 0x12ec25e83f300c6 0x118c0058023096e 0x19b431a813501d2 0x3ac313863d0c5e) (w 0x38c1798005024a 0x7c0a2813708ca 0x2072005c14504a2 0x15142a48607096e)) (q (w 0x143c419401f8016 0x151c2a281c903d2 0x8c3ca8b0b00c7 0xb1400f88450b7e) (w 0x2c3d787c70636 0x3fc0318312816f 0x8c005879508de 0x20a406e80b8826f)))))) (q (q (q (q (q (w 0x26da05cca5508ce 0x37401582ed040e 0x12fc36a86ca828b 0x165415584c708ae) (w 0xfa41f6854313be 0x11940edc54507e2 0xfa42a180b9028a 0x1ebc01187950fc6)) (q (w 0x169415f82b5003e 0x2dc00585470a92 0x17941c989de828b 0x81e00585490a86) (w 0x13f423288d312e9 0x81c42085d303b6 0xf2402688330606 0x1dcc0a2810308e2))) (q (q (w 0x12bc05b801f108a 0x151c2a485a5056a 0x1ebc18f800b0f5e 0x7e00580230f2a) (w 0x14ec1dc80c71051 0x143c1da883316be 0xad417c846d0172 0x11bc08081030b4a)) (q (w 0x151c2a283ed0a92 0x2dc00f831f0fc6 0x8c00587950f5e 0x21142df8b0a803f) (w 0x1e54031881d096e 0xad415b87c70046 0x7c2a385490b4a 0x16fc42240638016)))) (q (q (q (w 0x15140318607026e 0x169415b87c7056a 0x2c00f85470a92 0x169415b8023115a) (w 0x2c00f85470a92 0x7e42f85168017 0xf8a011c00b1041 0xfbc01f4063876a)) (q (w 0x1eca05cc4ff016f 0x1f4c47440c78016 0x17141aa8976826f 0x76e59d816c828b) (w 0x1fb2103c1b51255 0x11ba124c109021a 0x240c4ee4251896e 0x15542f542a7847e))) (q (q (w 0x125c1248855067e 0xb56097800b1042 0x129417cc3550bd5 0x2c16a87430aaa) (w 0xbc40db824885ab 0x2154124430395c2 0x8921f4c369025e 0x30c12481b707c2)) (q (w 0x1c8405282ad02de 0x1de4469838f1566 0xabc06143ed8106 0x119220ac23f07e3) (w 0x1c84181841781ba 0x1c82181c3ed1566 0xc0c0c183ed9566 0x134425784b71096))))) (q (q (q (q (w 0xfa43a181790932 0x13043dd43038016 0x2124181802287d3 0xaac39043038016) (w 0xb5616a83028833 0x1dc14482830435 0xb041c787ed0c42 0x115e29e84f88607)) (q (w 0x266c163836f04c6 0xdbe2ee81b905da 0x13043dd83bf0cd1 0x14740bf83030986) (w 0x16b43bc82f106be 0x6e407c82ed0b66 0x6e41b782f08607 0x9444258303132a))) (q (q (w 0x125c57083ec8607 0x4bc3a18179132a 0x20b4011830301fe 0x2622097c00b05aa) (w 0x17c422b430386d2 0x6e4178899b027a 0xdbe2b3823e827b 0x12bc25b813d1095)) (q (w 0x126420b817909a2 0x20840dc83030e86 0x4f60058849105a 0x4f21f6c92b047d) (w 0xfb2097c2d5025e 0x9f44698b19132e 0x1bfa09ec221044a 0xd7c15342d58212)))) (q (q (q (w 0xfcc5eb8638854f 0x1ac37c43ed909e 0x10842b6441780ee 0x124627d84f908af) (w 0x128607c835f05e1 0x4f60dc88b50279 0x2d7a251ca17053d 0xf2423844bd809a)) (q (w 0xfd41e1885a897f 0x14641418b17087e 0x1bc0f5886f07a2 0xb1c0d8823e8787) (w 0xd7c1fac2eb05e2 0x131e1528690887f 0x136e2ba81d70a1d 0x31a270c55b175d))) (q (q (w 0x9d430440c7825e 0x139609587ba825f 0x13be2ce84310b2d 0x1882283c4870f75) (w 0x1eec26185098b0e 0x14fe2d685b9090e 0x7dc005887d018d 0xfa626183e8818f)) (q (w 0x2002225c37b0895 0x15bc28c4547821a 0x6ec1e084fe8a97 0x49c3f6454d8a7a) (w 0xf0405b854c8ab3 0xb423340b78376 0x15862d484fa8a9b 0xb522b4c1bb0782)))))))) (q (q (q (q (q (q (q (w 0x13ac57a42d5821a 0x125c1a78b0305b6 0x10cc25e44eb856e 0x12f6238846f0602) (w 0x5ec5594589856e 0x16564bc83ae8b1b 0x1dd202fc05f0199 0x9f40fa40cd82fe)) (q (w 0x173e11282210b47 0x125c0fb83c90399 0x174606380e3056e 0x252407580e30b11) (w 0xc022c4c497069e 0x174423845df8392 0x31c24b834f1292 0x73608181cc8ba3))) (q (q (w 0x38c15b81f70ba2 0x31c24b834f1292 0x180621184628ba3 0x283a309c53915b5) (w 0x155424b85eb05b2 0x1876063849708ca 0x8f2316c3870c61 0x8f618e800f0466)) (q (w 0x37405b861d1059 0x31c1a782491292 0x2c0418849092e 0xd3c20d884a8c3b) (w 0x13ae27580c68c63 0x162231fc811099d 0x38c27585d1039a 0x8f43e582b71292)))) (q (q (q (w 0x8c24b861d0c62 0x1de43f5862503ee 0x31c0058849069e 0x13ae1c48316839b) (w 0xf1e1e483c71701 0x147a2c4c1d916d9 0xf142a545d18b6e 0x3c41c187ec8a97)) (q (w 0x43c0bf877b0eea 0x18762ff86228707 0x166a320c4b71569 0x14f41c1464588aa) (w 0xb7c2a689fc8c93 0xb2c4b988608c97 0x2ca416e464f963a 0x1a643718341097e))) (q (q (w 0x177404685a507e6 0x136406382b7039a 0xddc4988892811b 0xadc193886906e6) (w 0x1fac25a84b1097f 0x11bc328c0c70016 0x2c08787cb01fe 0x13ec26e85ce8cab)) (q (w 0x14f41e081bb0b9f 0x9240868655105a 0x19560058083021e 0x1fb406688fd0e85) (w 0xe3443d8119059a 0x208432a80c71096 0x254232cc61d0016 0x75c182465b82f6))))) (q (q (q (q (w 0x18e4349810106ee 0x25b4232834115f2 0x17742d2832705ba 0x136406382b7039a) (w 0x1043a88837060b 0x1dd406e80f10fda 0x19543f582d30ef6 0x1f2c47e874309be)) (q (w 0x31c30e88210cb2 0x23f43a1817f0016 0x19660058821018e 0x6d427c85b710f5) (w 0x19763bc800f0ace 0x236204fc53d013d 0x1194001865f892a 0x19c2333c64b08ce))) (q (q (w 0x6ac24581230cc2 0x404067834b0682 0xb7416f84650006 0x19ae47e82b70c96) (w 0x374336c7eb03ee 0x1dec07887ed0082 0x1f2c47e87430eea 0x1954063853d0cba)) (q (w 0x196441681cd1042 0x5fc005861d1096 0x31c41088fd0e86 0x29c061461d8016) (w 0x19fc1bc81f28cab 0x29c53146598c56 0x5ac0b788930256 0x19de3f5837106e6)))) (q (q (q (w 0x8c30e8651115d 0x28bc1f946518016 0xee4233467b8846 0x1a1e59486390d03) (w 0x194408181010cf6 0x187445787eb018e 0x2c01184b1096a 0x1a2e59486008ca3)) (q (w 0x16ec31084dd1675 0x1a2c02087ed0ad2 0x35c09581270762 0xbfc1b8816b02de) (w 0xadc0bf87eb05a6 0x12d425788fd0e86 0x2c25b884b0ba6 0x106063853d039a))) (q (q (w 0x5ac0b7812b1515 0x163439082ff06e2 0x10423088d90812 0x5fc3f580eb0236) (w 0x23f43a1831d056e 0x12bc063861d115e 0x20b401184b1096a 0x197a020c00b0ca2)) (q (w 0x19ac23280018002 0x22bc3f5804108ce 0x12d406381f70c3a 0x2c32880230962) (w 0x8ac37285a48083 0x2fca115cb690b26 0x75c1ff465f8696 0xbf431a82b70456)))))) (q (q (q (q (q (w 0x197c15b85dd03ee 0x29411f422b8fd6 0xddc33b816f0482 0x1634390822b06e2) (w 0x1fac0758b290846 0x73425884b50ef2 0x18b408081030ca2 0x212c257804101fe)) (q (w 0x23f43a1817f096e 0x187445780c70046 0xab411f422b8016 0x8ac33543ff855e) (w 0x1fac32880410206 0x7dc30e88af0046 0x1392020c00b018e 0x20c3bc84e305f6))) (q (q (w 0x1052115ca5f02fe 0x1164053862d0312 0x196c390822b0986 0x20c3bc846f01fe) (w 0xc9c346422b82fe 0xddc23781030c5e 0x734311822b06e6 0x23f43a182b70fd6)) (q (w 0x2c30e88af0046 0x3ac07180dd0082 0x142c0f94415818e 0x7ce47d88dd0c1a) (w 0x23f43a1822b0c45 0x10423744e581ba 0x276400a868a8ca3 0x18bc34682a51652)))) (q (q (q (w 0x27a406380eb01c6 0xddc328810308da 0x8c0e684e506e6 0x22bc02080c70fd6) (w 0x1aaa00ac00b0c3a 0x544db83e507ce 0x2ca4317868d054a 0xdcc1bb86510206)) (q (w 0x38c075841509ca 0x22bc3f581cd018e 0x104011800b0c3a 0x73408e822a802b) (w 0x10406388fd0e86 0x8c005861d0c46 0x18bc540868c87cb 0x11bc08084670772))) (q (q (w 0x40c2374415818e 0xdcc1bb841509cb 0x10445787eb07ca 0xf96005861d002a) (w 0x7dc23781030cd5 0x2de45fb44158fd6 0x19461a583950d26 0x105232fc2110355)) (q (w 0x8c020801507ca 0x2c063861d115e 0x275c1b882fe802b 0x1fac04688370b7a) (w 0x1f2c15b84b1096a 0x73425b884b13c6 0x31c00584af002a 0x1a1c3f5867a8083))))) (q (q (q (q (w 0x1f2c02081030202 0x12d4258884b13c6 0x31c2578023096e 0x2c00a87eb039a) (w 0x2360bf87428083 0x2ac21f2c84b15a2 0x10423744158556 0x38c0fb86588c3b)) (q (w 0xbea32cc0c701d6 0x2ad432c42fb8956 0x1dec45783790206 0x3fc3f580dd07ca) (w 0x46232cc00b1096 0x1fb43a88837020a 0x1d0c3ba877b01e2 0x31c169884b15a2))) (q (q (w 0x1902082c00b09be 0x20dc08287cb06f2 0x1dd407887ed0ea2 0x1d0c26f82d30ef6) (w 0x2c063884b15a2 0x108c2bb8b76820b 0xee4232863906f2 0x22bc23381030202)) (q (w 0x1964005884b0fd6 0xee40bf81048773 0x2c4258ad10e86 0x213c211410581fe) (w 0x40c59484630773 0x29c22c83f08c83 0xbec1f487bb03fe 0xdcc16b43f18ef2)))) (q (q (q (w 0xfc42c6872085af 0x19041db83ed08ea 0x3fc00a81cd0772 0x38c074874301ba) (w 0x1fac0818b2901d6 0x23321dcc00b018e 0x12a41f487bb0b02 0x210c1f6c9650956)) (q (w 0x20dc2de83f18d3e 0x1de40e680830772 0x1d0c08284df002a 0x3fc3bd88af01d2) (w 0x5fc063800b01ba 0x2c06380e90e86 0x190625487428773 0x2c3bc823d0f95))) (q (q (w 0x1d4459b4659802a 0xfb233bc77b019a 0x1a7c4218677023a 0x1d0c18288370b7a) (w 0xb4c32c88fd0206 0x1de43f581cd018e 0x3fc26f80150016 0x4161dc81050bfe)) (q (w 0x2c08288fd0119 0x104011861d018e 0x16ac2c385068083 0x210c1c7861b0b4e) (w 0x1de42fa85f90aca 0xf042e7408d8ba6 0x4160dd80770a7a 0x20b4124810d0236))))))) (q (q (q (q (q (q (w 0x12dc42589e30082 0x8c2578015039a 0x159c43f43058016 0xa843168843047e) (w 0x1d0c0bf83050543 0x12bc25b884b11fa 0x543bc81cd018e 0x8c0058041105a)) (q (w 0x22bc32487ca860b 0xf961f2877a8773 0x20b456883b90e85 0xee600580230082) (w 0xee4425810f0479 0x2c00a87790f96 0x1dec06e864a847b 0xee60bf82b70fd6))) (q (q (w 0x1fac0fb833f0651 0x40408182b70082 0xde4063802304a2 0x6221f6c00b047a) (w 0x159c3dd823f08b2 0x17e42fe85d70baa 0x1de406e82fb07da 0x1f447e874302fe)) (q (w 0x104416865b0e42 0x31c01181cd002a 0x192c005823d06f2 0x2c15b80410fd6) (w 0x31c12881010206 0x20da1f6c23d0046 0x11142208519156a 0x62406183350412)))) (q (q (q (w 0x5fc179853d08b2 0x40c08083b90bfe 0x29c03e825101fe 0x104416865b0e42) (w 0x12a43dd8379060a 0x1d0c0e683ed0956 0x8c11e80c711fa 0x15941f441898016)) (q (w 0x2362e9808d0bea 0x11ba104c53d0ad1 0x12ac1f482a101fe 0x5fc0c4884b011a) (w 0x31c18288fd0e86 0x20b400a8779039a 0x56011800b0082 0x8e0cc83b50875))) (q (q (w 0x562020c42308c9 0x49c55540c7895e 0x111c19a415981ae 0x77a0c4c585088a) (w 0x48a0e6c46f01fe 0x8fa0efc6a90cc2 0x1114195423d9252 0x2a411f42a188be)) (q (w 0xd42f78152860b 0x232201ac4fb09ee 0x1e45dd428f851e 0x7c416687ed00f3) (w 0xcd62e0830d0622 0xd61e080f70069 0x9241dcc06d023d 0x3e444a83150fda))))) (q (q (q (q (w 0xfb613e8518862b 0x70e27b81c309f5 0x13ea220cb350e41 0x1fb2283c3c10382) (w 0x2ca435e43c38786 0x2aba2b4c4650c7e 0x14d439545858a6a 0x173e29a879c8b0f)) (q (w 0x20622fac5350e95 0x20c45a461d8a5e 0x19262c185168c7f 0x19663d585330f05) (w 0x1e4a330c5350f05 0x6ec21d46778a6a 0x27c438a46878782 0xa3c28d468b88ca))) (q (q (w 0xb2c1838861047e 0x22342748466851f 0x209a347c00b060f 0x8c44646978a52) (w 0x2454324402388ce 0x237a324c5bd047e 0x26c3dd4699877e 0x297c0a781530256)) (q (w 0x63e0c7823e8137 0x17ea34dc17b00c1 0x152a2eac5d50952 0xdd44a6454b8392) (w 0xbd2350c60b0c0e 0x13447942f5870e 0x2415488dd16be 0x996132814a8d4b)))) (q (q (q (w 0x210a354c459017d 0xc9452446ab8d3e 0x11342bb859a8d67 0x1a9629882a90d4a) (w 0x1a2a35cc1790745 0x1134269468b8a62 0x1b16192866e8d7b 0x1b1419285b7051d)) (q (w 0x113e22784d2851f 0x2492362c6350bd1 0x17a416d46cb8396 0xadc0d084e50c6a) (w 0x40c25f46cd8d96 0x12d4258867b1652 0x2407180eb0d9a 0xf245d6846e897f))) (q (q (w 0x1b34352867b91ba 0x38c07584b71476 0x15944ed46a58012 0xdbe2eb836e8d9b) (w 0x17ec2b38325031d 0x33c0ef83bc831f 0x192c23380030202 0x2de415b88fd0682)) (q (w 0x33e1d184d1092a 0x199c232800108cd 0x77e080864a8003 0x2415b82510206) (w 0xf261e4846c8ccf 0x2425b837b0ca1 0x1aac4b246518682 0x17e41b785fc8d57)))))) (q (q (q (q (q (w 0x7b4275436f9086 0x159c2a7892a89d7 0x1b3e2c1818c8a9f 0x275c47e8641126d) (w 0x1b3434f87bb07d2 0x2b5c2de85d30ef2 0x253c27c464189ba 0x70c2f784a90956)) (q (w 0x1b3c4218035031e 0x5fc26e8ad70ba6 0x13e44a784f6831f 0x1b362f784a90956) (w 0x3dc5f083db0385 0x1c8459a807f16ce 0x139407f80cf02f6 0x14c415487eb08de))) (q (q (w 0x1f2c190817f09ba 0x14ac41b8641031e 0x1de4290879913ce 0x18b411f40cf8f66) (w 0x17ec1248567031f 0x12bc27e8843006a 0x1de40bf86cd019e 0x190426e8ad70ba6)) (q (w 0x1e644f3852b106e 0x23f43a187b30a42 0x160449a40cf8f66 0x12a425587bb07d2) (w 0x4743b344e58ba6 0x43c19a85fb02fe 0x2540e7411d82fe 0xcd6390807f08b6)))) (q (q (q (w 0x472368c33f1185 0x4762e9838d09ca 0x1b4408e888d0f95 0x23f43a1882d0342) (w 0x63a08ec7b30f32 0x159412483e909fa 0x1de42fd80350ace 0x137456b86cd0ba6)) (q (w 0xf20c7c17f0a6e 0x63e0c785f106d6 0x47426e85370c82 0x4763d988fd0e86) (w 0x14321b5c5731541 0xd041b588f11332 0xaa45bc88c30696 0x68426c84f1076e))) (q (q (w 0xd041b58af08ae7 0x122c26682e10696 0x136427883b708ca 0x6b449a44f18342) (w 0x20f42788572835b 0x1ecc3cc88370fd6 0x17ec1b5896289e3 0xe8c19f834b0682)) (q (w 0x20f42688489092a 0x6b22b9cb790fd6 0x20d6c38d021e 0x12d40d687cb056e) (w 0x2de40bf8573095e 0x23f43a187eb107a 0x20dc3d987990552 0x174c067811d09e2))))) (q (q (q (q (w 0x116c04a84288003 0x10a62b283bf0956 0x2f5c26481df08dd 0x6b43e582b708ca) (w 0x5ec390842907d2 0x1d0c3f5800102e6 0x20b441b87b311fa 0x174c067811d09e2)) (q (w 0x8c2000c84b1042 0xcfc1d140cf89ca 0x374154817f019e 0x1f2c26f80e90e86) (w 0xfa422d80be823b 0x138c27e80a5028e 0x139406786ab1086 0x5ec390807f021e))) (q (q (w 0x12fc3e5811d02e6 0x174c3bc883d09be 0x3a43a180dd1096 0x297c0c7808c819f) (w 0x20b426e853715ae 0x1d0c4258799019e 0x8c2046c7b301d2 0x5ec19a40cf94be)) (q (w 0x33c19f88430746 0x5fc0d684c307d2 0x3742e982a90ef2 0x1f2c26f80e90e86) (w 0x33e425883d097e 0x17ec390833f1611 0xfa452f85650852 0x7f208ec5d30986)))) (q (q (q (w 0xb6a0a3c1d305b2 0x184100418f8336 0x18f40a383a302f6 0x51e0e98bd70c4e) (w 0x174c0bf811d0359 0x33c41681470f96 0x1fac04688370a56 0x3ac42587990552)) (q (w 0x4074874301c6 0x1a2a000c8210f66 0x18a046c8c3067e 0x1aca031c3cf08b2) (w 0x13742a7836f051e 0x43c50280cf8b82 0x17fc311877902fe 0x1f2c29b8ad10e86))) (q (q (w 0x188c046882d0cce 0x19444c1408d8bfe 0x20dc1e48ab506f6 0x1fac41e84b7011a) (w 0x6b607b82d0811b 0x1ecc3cc808d1041 0xf7c27b408d8002 0xa840b785670612)) (q (w 0x14540f68445088e 0x33c52f83cf0a36 0x13743bc85c1021e 0x1102067c17f0a6e) (w 0xde4128865b01fe 0x5fc06787cb0642 0x188c074874301ba 0x234352882d0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x33e3d980010f32 0x20dc29581470cf5 0xaa43f584b7019e 0x38c07580010f32) (w 0x641087b3011a 0xec2046c5c109d5 0xcf4067c0d9090a 0x268206cc2cb11d6)) (q (w 0x178457c4147858a 0x46618e811883bf 0x293a100c10f05a9 0xc745b24231863a) (w 0xa8629a88d4851f 0x2ec2168c08107d5 0x245b942d58a5a 0xf260048b92866b))) (q (q (w 0x9ba15fc2bf0f2d 0x68c21f426f863a 0x1ee03d80b687bf 0x1c2a05bca7907e9) (w 0x14cc0fe41a38346 0xfd61d48ba087d7 0x13820c4c5810311 0xea41e3443f8a86)) (q (w 0xdae2a2836a878f 0x2662040c08105f5 0x16cc29f42fb8752 0x11062d484788753) (w 0x12f2222ca251659 0xda444a44798012 0x9860788260890b 0x2ca1d4c38f0751)))) (q (q (q (w 0x65c22040b38a5e 0x12f624c84d48883 0x12fe1b480f91111 0x562270c0830279) (w 0xbec39341598256 0x20dc291882c85f7 0x21e42db81e9040e 0x2b44425826f10f6)) (q (w 0x1de441083830e86 0xc7441e80150a42 0x52137c10f0002 0x1f2c41e8001060e) (w 0x19aa183c7b304de 0x7dc12881030fd6 0x15940a884f68707 0x3dc52f814e82a3))) (q (q (w 0x18b41b682490b02 0x19241b1815107d2 0x13742de820702b2 0x5462e9817f0ef2) (w 0xfa408e84290831 0x81c18287ec823b 0x19b2104c5a90412 0x212c0a8883717ae)) (q (w 0x1d0c183882d0706 0x54290882111fa 0x1f2c3d98001107a 0x43c32e426f84de) (w 0xc1e41e80150a42 0xdb61138ad10e85 0x1f2c410884b04de 0x8fc2eb80d88707))))) (q (q (q (q (w 0x2345a988d3064a 0x23629b82c509ba 0xcaa20cc24f0b2d 0x2592271c325133a) (w 0xa8c07c8369140a 0x188c568865b0e86 0x137c1bc826f1042 0xf0a272c3831096)) (q (w 0xf0e1b48855112a 0x14dc3dd806308cd 0x1d0c41b88a10852 0x1fc3118ad1156a) (w 0x20b425b865b0e42 0xe0c1bc826f09ca 0x26e2031c8211096 0x1d0a1c1c4c30b02))) (q (q (w 0x11942448499045e 0x139626f806304de 0x5c2275c0250669 0x1eec15380ad071e) (w 0x984213812b0ace 0x54c0a785fb0c5a 0x3e41b4817f023a 0x1de424484990e86)) (q (w 0x4b419e41718ba6 0x8fc3dd8387058e 0x2b5c5a9869911a6 0x1de429b84dd09fa) (w 0x524445412d8ba6 0x5fc52f80a708b2 0xea4153414980fe 0x17ec5c582ef0aca)))) (q (q (q (w 0xda40bf80f90382 0x12640b887430492 0x5c62e987790912 0x1192130c52b03f9) (w 0x9bc272882d02e2 0x15fa031c82100c6 0xb1c3244171943e 0xc0c51881b10b6e)) (q (w 0x4ac0b5426f86d2 0x109e22a84bc8753 0x118c1db83c70a21 0x12f629581d309b2) (w 0x279c5688a030791 0x40c16980630552 0xdb43e584b708de 0x20843cc884b0002))) (q (q (w 0x59c02e855889cb 0xac413f827d1192 0x116405f80c30126 0x1fc21487bb014e) (w 0x196c450872102fe 0x1d0c1e480210c46 0x3fc08184e515a2 0xdb43e5837908de)) (q (w 0x212c25b800105a6 0x1b3a02ec0631042 0x137406c823f0a6e 0xce400042b1870a) (w 0xa9c1f482f686db 0x56c0a442f78ef2 0x196c39080930296 0x1604153862106e2)))))) (q (q (q (q (q (w 0x1de42e985bd09fa 0x297c261817f06d2 0x130c1c785088293 0x174c54d861682b7) (w 0x111c08d816e89cb 0x26e2223c4c30c42 0x196c2388721078a 0x139422383710c22)) (q (w 0x174c0ad82a7062a 0x130c0bf83690ef2 0x6640fe4315906e 0x16b4272c2ef088f) (w 0x118c0158b4f062a 0x52441b81d309b2 0xb4c117848914be 0x4c43e5882d0fd6))) (q (q (w 0x18c06e800106d2 0x1741b689e70552 0x2e5426841498f32 0x15c238422f8c5e) (w 0x40c2688b950d6e 0x166c228844d045e 0x12bc5a840578552 0x16f402b856f09a2)) (q (w 0x8ba02bc2a90a02 0x12c425e422f82f2 0x5e407080e709a2 0x15c41b43158932) (w 0x5e424c89e7062a 0x5243a180e701c2 0x18c416836d0f96 0x1fac41e805d0ba6)))) (q (q (q (w 0x249c09b40578f32 0x1de418d82c5028e 0x408e812c826f 0x2d3a0a3c05700ba) (w 0xad418041499406 0xb4c06e814909ca 0x74c15481310fd6 0x5263cc88370a56)) (q (w 0x24c18ac0a70d51 0x52225ec09b06db 0x409b87cb06d2 0x15c0a3806301ba) (w 0x1a641f4414780ba 0x4b626e812d0a6e 0x3840738777045d 0x20dc5eb849902f2))) (q (q (w 0x1f2c0a38743025a 0x20f43f58057026e 0x17403180dd0002 0xf3c1c140019042) (w 0x17625b8bc680af 0x4f41e0806f0759 0xfc2037c6690fe2 0x1c82096c5bd0ef2)) (q (w 0x2063bc80810716 0x26c52f856b1361 0x13f431088430b02 0x8ac1b8808107d2) (w 0x16f42e987790002 0x3a43a1817f025a 0x26c2040c06301ba 0x210c52f809b0ece))))) (q (q (q (q (w 0xdc432d409b8ef2 0xf3c4dc86210e42 0x12bc27e809b0b02 0x1d0c0bf80dd0102) (w 0x16f42e9806301d2 0x400a852102a2 0x1ecc0748743107a 0x196c390408180c6)) (q (w 0xe3c421823f097a 0x20c3bc80dd06e2 0x3a43a1817f0002 0x49c104409b80c6) (w 0x26c0b5816f16de 0x20b408e811b0c5a 0x174c04088370a46 0x20f400a85210ef2))) (q (q (w 0x2084000817f063a 0x18c3d980e90e86 0x21d42e684c68137 0x12dc02e85e90c16) (w 0x944081863506f2 0x1fac457809b1096 0x38c410883d0002 0x17603187b301d6)) (q (w 0x208406e80ff07c9 0x26e42584b708de 0x148c0c288bf106d 0xc1c087882d0ef6) (w 0x20f400a852101ba 0x18c04180e90e86 0x414124411d8002 0x5fc416877b0582)))) (q (q (q (w 0x47404088370a46 0x20f4000801501ba 0x1ecc07487431042 0x18c02e809b00c6) (w 0x21ca02ec8210002 0xbaa040c00103ee 0xf0c0f285831712 0x1de403783df06d2)) (q (w 0x416568884a8137 0x13f405bc8d3016d 0x4142e984d1095e 0x26c3a181790932) (w 0x1bc4168523106e 0x18c06e805d0102 0x400a85210ef2 0x23ea000c821107a))) (q (q (w 0x14d43c7405d96d2 0x2eb41ca891a80c7 0x10d426986070c1a 0x11bc46e804b085a) (w 0x122c1fa406f896e 0x11bc0258569092a 0x1be25b88dd00de 0x2374497854b0c19)) (q (w 0x17544a74081896e 0xac42b3892b09ee 0x1b3c2e984dd1086 0x161c47e80628137) (w 0x1a642fa8ad70136 0x19dc2c2852109ba 0x400586610a52 0x12dc51d806e820b))))))) (q (q (q (q (q (q (w 0x119c48c82e080df 0x2c29080e9069a 0x173c0378062823b 0xbcc18d8661020a) (w 0x400585290012 0x12bc5ef8b1e825b 0x17d415384fd0b06 0x1374096832116a6)) (q (w 0x14842c285290cee 0x400585cf0ba6 0x51e29a8794826f 0x10bc20584b10d05) (w 0x119426a89330056 0x161c24c817908c6 0x161426f81370293 0x4de000800b028e))) (q (q (w 0x18a0a8c5350f09 0x4de000800b026e 0x82624485ef11d9 0x4dc1bc808100c5) (w 0x14a433b812d02a2 0x4b6000800b0a42 0xc4209bc3790101 0x15a2115c5a90b6e)) (q (w 0x239c1b784af0912 0x16f42c285f50d3e 0x23f42c385290cee 0x70a117c0010016) (w 0x53c01a80dd17f2 0x159c11782090be2 0x5fc09280050a42 0x4142e9815102b2)))) (q (q (q (w 0x14a433b84dd0b7a 0x198447e85870b0a 0x175201ac0010016 0x13e401e894f04b6) (w 0x23f42c3803509ee 0x148456b86610d32 0x1614294867709ba 0x2c03180010016)) (q (w 0x4dc03740358002 0xf6004800b0a42 0xa341e282150cdd 0x17040f6818d0a36) (w 0x41626e800b0a42 0xd42e7803d00c5 0x2c29486770cc2 0xf441d740358002))) (q (q (w 0x12141538583163e 0x51c09685f50292 0x13742838b5309be 0x19dc2e785210b0a) (w 0x400580350a52 0x51e000800b00c6 0x11bc0a880ff0119 0x17d429084b7026e)) (q (w 0x2c2c285290cee 0x18c0008147006a 0x183201ac0010016 0x16dc2b7831706e2) (w 0xf1407f851b0a32 0x12dc2e088dd08de 0x118c36384f280c7 0xb641f9859f076e))))) (q (q (q (q (w 0x2d6c3068b770c12 0x2da44fd827510ea 0x49435680eb1652 0x1f041bc88fb0d1e) (w 0x14280803d103a 0x1e7c09b87a8811b 0x206409b87c2828f 0x2c2908147011a)) (q (w 0x5260ef8084811b 0xca20a7c50308d9 0x5461bc82b7024a 0xeca0e1c5210c7d) (w 0x82600c801d0026 0x3b210ac52f0d2d 0x148456d822304a6 0x70c10a81e90106))) (q (q (w 0xd4000800b063a 0x1a3c092866a81db 0x7dc4be861d045f 0x3b44d68009006a) (w 0x1cea128c0010016 0x9bc23284990a5e 0x854290813712fe 0xc7c0e180ed135a)) (q (w 0x4005803504a2 0x3b6000800b0c3a 0x2c742db82cb0c91 0x1872128c1e9070a) (w 0x94c128897f007a 0xc7411082230386 0x854280852103d2 0x70e005897d0106)))) (q (q (q (w 0x2a12dc52f0ed1 0xac6000826f8a5e 0xb443bb817b0e39 0x118c37883b51202) (w 0xb0624484a90956 0x210c21589710e39 0x12bc3bb84fd02f6 0x140423185691202)) (q (w 0x174c12d80dd0012 0x3a439d82c102fe 0x85407680e301d6 0x3a600080350016) (w 0x77c372822916e9 0x164c04280e90916 0x25fc09281350562 0x7dc2ee861d011a))) (q (q (w 0x38c00482150a02 0x70c4d682b701da 0x4005897d006a 0xe8c07f835c811b) (w 0xf14175833f08e2 0xa4c14189c31712 0x8cc11c81e50446 0x96c046831f016e)) (q (w 0x85404180ed01ba 0xd4000800b0a42 0x26c14680ca811b 0x1704179871f062e) (w 0x2c945cd844303d2 0xb7c32487b68137 0x126404d82b50596 0x11940c881990aca)))))) (q (q (q (q (q (w 0x3fc031843b09ee 0x7a42338471076a 0x2c29084dd040e 0xd459283c50002) (w 0x1bc41d409b811a 0x3a037c00b0a52 0x31c23780ff0496 0x1bc2e985290e7a)) (q (w 0x18fc00482f3011a 0xd418e800b0a42 0x423284990912 0x31e29487ac816f) (w 0x4005809b016e 0x3fc24982508137 0x148408284710196 0x2c941e285010016))) (q (q (w 0x2c29084dd040e 0xd418e808d0002 0x8941b88bd2816f 0x81c0da81730456) (w 0x43c18e800f0ef6 0x148431f808d0106 0xd418e80010016 0xbcc04d80dd00de)) (q (w 0x2c05b80c70012 0x14a440d406f8002 0x2c05b806f0137 0x117437f406f8002) (w 0x2b5c04f85bb02fa 0xf43e785d30b7a 0x140444682df056a 0xd421d81bb0332)))) (q (q (q (w 0x119c1da84f70aca 0x4005852109ba 0xb3c19e40b7811a 0x5641c383630e06) (w 0x174c2de8649013e 0x2dc0a3872d0f6e 0x126421d81910376 0x1bc2338465076a)) (q (w 0x23401a84dd040e 0x2de000800b0a42 0x5f437f845d1239 0x16f456b8649013e) (w 0x1a1c34c87cf0ba6 0x81c2808753007a 0x1484046803509ba 0x2dd201ec0010016))) (q (q (w 0x118a065c2290682 0x1b941f3848b077a 0x164c04280cb01d3 0xadc09281350d62) (w 0x38c075803d026e 0x7dc00585210bba 0x1404684df006a 0x2dc280800100de)) (q (w 0xb3c49d801c807b 0x1a6456b809f0e06 0x174c2de86490d0e 0x1bc3a781470f6e) (w 0x23401a84dd040e 0x27e000800b0a42 0xfcc231840b0b31 0x17dc5bb84890aa6))))) (q (q (q (q (w 0xcfc2bc829b0bf2 0xde40a8805d0b96 0xd40fb88250c46 0x2142e18125103a) (w 0x17604684df0b26 0x192456b83810c59 0x1a6411b80ff00ba 0x4d407180eb08f2)) (q (w 0x1f0439c8023056e 0x27c08e803d0eca 0x148428084dd040e 0x1404680350016) (w 0x212011c00100de 0xf9c27d86e509ae 0xb6c1da89010332 0x108c2f4846302a2))) (q (q (w 0x2c290884f1526 0x18d426f82b70196 0xf611780e301d6 0x3a41bc84b703e5) (w 0x19fc01e8593010a 0x4d4065862b0d62 0x137c11780e301d6 0x26c15b8b0d024a)) (q (w 0x1401180c710a2 0x400585dd00de 0x8e046803503ee 0x2c290831f09c1) (w 0x8c04680350002 0x8e60483a08003 0x30a01ac0a702dd 0xf6053816f087a)))) (q (q (q (w 0x302202ec27f047d 0xebc3ed406f854a 0xd44348408d8766 0x1bc1d1409b8686) (w 0x172c23e406f873e 0xae416e409f8976 0x2f44ec8598816f 0xbcc00284b50962)) (q (w 0x13423940bd8dea 0x18a061c1030602 0x66c0c3406383d2 0xd4401140cb8342) (w 0x32a011c06f0552 0x1be1798005056e 0x29c1e784590891 0x189c32680ee8197))) (q (q (w 0x6042a040e98012 0x4164ea846e81db 0x4761bf81cb11c9 0x11b209ac49d1125) (w 0x42c0504147930e 0x37c31a40a1863a 0x51e0a3860c82a3 0x27fa0acc0a3017d)) (q (w 0x39431a417d8206 0xadc4e5418781be 0x77e072896c8387 0x7ce17082bb1441) (w 0x5ba103c10f10f1 0x29401e81670906 0x8a62ef851a807b 0x2e0a115c37d0d21)))))))) (q (q (q (q (q (q (w 0x127426a422f8136 0x96e14a83a08497 0x96a117c22f06ee 0x27ac35f425b86f6) (w 0x3a2011cb630046 0x154c27b427f974a 0x7f455184ea8563 0xb060e982d517ae)) (q (w 0xb5a167c2790d45 0xb461d1839f054a 0x1e22125c4510495 0x7ce0d089cb03e6) (w 0x134a032c065023d 0x28ec422418b8316 0xd4414e83a2860f 0x11bc02583f4853b))) (q (q (w 0x123c268431188da 0xc6c0d1433d8962 0xd762b88b5a86a3 0x1afc16883490135) (w 0xe0608083fa86c7 0x1a221c1c09b05a1 0x11ac114438786e6 0x92c1b14229878a)) (q (w 0xf7e22c86548787 0x4f21f2c6bb0d09 0x14a439e413d8a7a 0x45608a831687e3) (w 0x4521fac37b0739 0x324074411583e2 0xaa41bc83a087f7 0x10d61ba8892885b)))) (q (q (q (w 0x10ee0bc817b0e0d 0x6a4344834105b5 0xc9c0ee8b690cfe 0x239435682ff0206) (w 0x12042564103856e 0x3140a9814b083a 0x112624b85e683bb 0x2f72228c2a90d71)) (q (w 0x14c42cb445d8396 0x43d344738aaa 0x437b447d8f4a 0x29740008b128903) (w 0x12e42bb860c8907 0x15742aa8b748927 0xd4c1a28b60893b 0x17ec2e98622897b))) (q (q (w 0xd5c0c744c78bfa 0x41613f8104831f 0x9fe3df80010f79 0x135e34986ef0ac5) (w 0x10fa270c10f15c5 0xe72272c5c90b8e 0x1dc04644eb869e 0xc740f482210462)) (q (w 0x43fc408d8142 0x1bfc10089448143 0x1bda100c37106f2 0x6c3b084f18016) (w 0x1bda279c0170022 0x142600b80110036 0x440ca801b0401 0x1c0a0cac193002e))))) (q (q (q (q (w 0x87c18f829309d6 0x6c2fa80830c7e 0x64c0c880170022 0x1d92100c4f30a42) (w 0x404594849d017a 0xd3c15b82dd024a 0x1bfc381847108da 0xc7418f83c50526)) (q (w 0x20c31f851b043e 0x1bec2fa85bd03ee 0x1d842848201032a 0x64c0c884f30a42) (w 0x6c3b98759032e 0x2f63b680170022 0x2f43be84810df9 0x2f600b80110036))) (q (q (w 0x64628b83d70a3d 0x1d740cac5290015 0x106a05ec779017a 0x15943b34197869e) (w 0x58a100c4ab0bf6 0x58e15b80e301d6 0x1bf20d2c0e30349 0x5c008801b017a)) (q (w 0x143c1e5850c8023 0x2f62468a7c802f 0x17141bc890910e9 0xf5e2ad85e28797) (w 0x146c28a828908bd 0x14bc46886f08837 0x14d427844818a42 0xfdc1fe8a5d0fda)))) (q (q (q (w 0x5224ec0110806 0x1b7c1d987ed0902 0x120c37b8a5d075a 0x441fe83f70806) (w 0xf8a1d9c49d0dd6 0x158428d43e388b6 0x3ec37e440389ba 0x1dc37e448181e6)) (q (w 0x22c546449d80d6 0x4c1d944f189b2 0x1a603481588027 0x21320acc17b12b5) (w 0x2502279c001092e 0xaa4130450983a6 0x144615484ea84c3 0x30606081570189))) (q (q (w 0x55e12782470745 0x54a127c2b715ed 0xe8a198c14d0662 0x299a28cc35502ea) (w 0x28c464803d04fa 0x147e1bc8ab4807b 0x148e30684c90741 0x14fe543898d08d9)) (q (w 0x11bc015804b0791 0x5ec26a454188da 0x153e57784fe8a97 0x2f8a0edc1db0c41) (w 0x15c443145598aaa 0x159600587a68ac7 0x11922b4ca331529 0x15ae25884630d92)))))) (q (q (q (w 0x2a1c13c8bd1152d 0xf622b9c5c50c16 0xa3422f457f86f2 0x62e25b818a88bf) (w 0x446088810b0ded 0x176197825500b9 0x191a034c45b00d1 0x145a2c0c5c107a2)) (q (w 0xbac184838508be 0x161e16285c101b2 0xb14175830b0c75 0x63414683168617) (w 0x161a0c6c5c103da 0x1f5c18b8443065e 0x6c16284dd0b82 0x35406985b1046a))) (q (w 0xcbc18482ea851b 0xb942484309858a 0x137406c89a906c2 0x35606a85b1046a) (w 0x354184828d0a2d 0x35626e85c101a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,1491011),(4,67),(5,66527433515093),(7,77075810226505036154028182),(8,163),(9,981897982155833478),(10,761166618121920597),(11,98531513050719486512644174),(12,119860593524871),(14,119860593524883),(15,628947897455209185316324098214),(17,2576128492272010109317251980328989),(23,14315123785353289572356),(24,10847144917140509089798),(26,8191286718314249896081),(27,108313439240333),(30,628930970390485958746379976839),(32,123314344747331700579123220),(42,8191336262859966857351),(43,140203236384913),(46,105016045478050),(47,55616122157887351930658825),(49,70126220757662195010773079),(50,6789122477538799657095),(52,923325894273106055),(55,17614035657403322253988199937570127876),(58,981897979001675909),(60,828750302903713925),(61,1135033011521355909),(64,70126220505421030774784055),(66,67076786413621),(67,27808430067862573416587269),(69,468430992672546863),(70,8560329682331811217570),(77,1819512527667970077),(78,633902378359595182180152098990),(79,572007736318550042),(80,16979329111),(87,57180980633648),(89,55617266090229097342738524),(90,468430992873914404),(91,32989308690452),(92,623991905946860888497117528197),(93,69827377856572),(94,68726725288027),(96,8228184702363708260488),(97,423386197420032007),(99,1035926878462746676),(101,1071983719807049873),(102,828755250706038917),(103,1728667),(106,574474002144058340485002338451),(107,100067639189659),(109,7748456756011550802067),(116,3099179116718851145732),(118,76472675441733133644497041),(129,17614340000019892293831591029203386408),(130,28412966872730374338822148),(136,100615448461396),(138,9076838520244908998791),(140,104465886945415),(142,571987392802971689),(146,47832447229959),(150,1139512421825306709),(151,572024227046481959),(153,68726725247027),(154,17614238568165740544017971682778382365),(155,8560329651540653170743),(157,98416290398261),(158,9335083926778918805640),(159,9297839136966555172918),(160,828755250706038932),(162,69827377668125),(163,609136323133165828765366542398),(164,123315082621602645494128693),(167,499957289911566423),(168,122406174444905658178387972),(170,8228238735114278961292),(171,7315234848),(172,53330340814865),(173,1148555360443424943),(174,563003285842878496),(177,212951378866001689299296362502),(178,4685941425714160394281),(180,88255274419400942389723140),(184,311994441502579288907440308268),(190,391843407506776071),(195,14942159966419147726854),(196,8818584112558756855958),(197,572010484829118496),(198,70126220964835477874401430),(199,562979093835259945),(200,1108016365720846502),(202,66527366406229),(203,572025878663045173),(209,9076626847213997441172),(210,14647097636781151133702),(213,10773348923201055662084),(214,8117414157133615865989),(215,55617266090229096470249509),(225,454896551404675113),(226,1135026966690889852),(227,619027450555899340452879679642),(230,55617339782618253926056023),(231,7674633752568625463432),(234,9335178522163913654445),(237,631424986976103888759909777562),(238,5111632738773631978111855227928712),(239,454892702778236933),(249,257522056647699677509469937670),(250,1035927981531652230),(253,222108194734179),(255,77380661294707545201705110),(256,76473782386003438518640788),(258,21104030009139818081447655068085469228),(259,140200082071718),(260,124809201172684),(261,101167352037439),(262,68723436593188),(263,86321663098976),(264,1319612968828518444),(266,126459139006569),(268,68726725238869),(275,139100503318685),(276,4990047236500343779694526687797298),(277,122106193731488467680346156),(278,218259904036963),(279,14905446623357140467741),(280,1044935730206638215),(283,10805313564),(285,105015642824869),(286,619027450555899340452879679645),(287,102266259734690),(292,10134519928),(293,53331481591837),(295,68723168157732),(296,631419546256306113692793381026),(301,69822142816288),(302,6383316631413488566420),(304,56627600605220),(306,71635791567149200395419796),(311,66527232188501),(313,30239925592079),(315,631424986976067851716553605270),(319,16980033590),(322,1107986125795221654),(325,10256777048639016419346),(327,1044935730676441223),(331,1153061707239063735),(334,24741763350557),(335,572016533283668015),(336,8121049129),(337,10804756496),(339,9408654724793481052317),(344,1044961022799544429),(351,391843405895991315),(352,299612925378793129475670614032),(353,572024230200721468),(359,38085258972461381534007340),(360,1819512527600934944),(362,4464575966839121977352),(363,1819512527802261548),(369,1842030525804879918),(378,140200551743650),(379,633902377916684146285315596408),(380,68726725247005),(381,172881056756119169842808993604425834897447),(385,1139511872942538909),(386,837764099563708551),(387,17046528094),(389,519991642765705177358650212499),(390,855785096552431766),(392,32040297778966558713430092),(394,932333093527847048),(401,1031427681043259561),(402,105015642783906),(403,55528894382125),(404,2028404387190916764624879892971526),(405,549700692219197857197966205078),(408,623988277361513036796581281932),(410,81073589989720068),(412,17114259637),(413,1108009767241474203),(414,436899197472735261),(420,3691372576),(424,1107986125795016852),(430,69825901322327),(431,851279847053607069),(433,262470492037476332792990400541),(437,33551491928950896100589612),(438,7637731257222756966536),(439,77380587539282836839481501),(448,14647106643980540108804),(449,14905446623357476012061),(450,1148522920622260386),(451,14499618258134516482092),(453,6510329873),(456,563003284902903825),(460,140202699489376),(461,468422192754098183),(466,1031427680908943508),(468,8191340761509778399382),(469,16912310364),(470,887298196832829572),(471,896305396087570564),(472,14631461010),(473,9798992004),(476,828750302433935495),(477,1459212463857246212),(478,1459221259950268420),(481,262472608100391523362330116125),(483,262474421489161483201370275844),(484,1918587497101152796676),(485,69827377463351),(486,1468229558850871302),(490,1062975419496824969),(491,68727664771149),(492,53330475032593),(495,932341890627543176),(497,8560212596989648576648),(498,2679079),(500,140202699489400),(501,4464566955791106752548),(502,8781695141206178537647),(503,16913375373),(504,1035913684323213340),(505,15053020595190753755202),(506,69823015288879),(507,923326993851793540),(509,3099179117818564100100),(510,932334193106534532),(511,837766848812695697),(512,59243416400319521383055493),(513,70126220964843725419495588),(514,9408884439714383839398),(515,67623992074276),(522,59380608016401),(523,1135000024628928636),(524,495453137709432877),(525,76775866388575340004491462),(529,123314344747336099095494722),(531,436895895246839825),(532,1139536613564719249),(533,626464157218722869561577939092),(534,69822679687200),(538,2576128490155799620174094440710188),(539,69827176153135),(541,85771571437601),(543,37782953658532082238308398),(544,5132011720999380514724550693535892),(546,2109620692289712716714784967737380),(547,743151116342337574),(548,563017030140862524),(549,69827176136751),(551,436900846203306001),(552,53330340814877),(553,436899746557460497),(555,138554371514540),(558,2150098843603716459575852614696964),(559,139654017433791),(569,563010433339228201),(572,30830818381367338189602820),(574,16980017204),(576,99515802632278),(577,139102852333772),(578,1139511872942481555),(579,1148538865957093533),(584,9298203974172413362340),(585,69825498570814),(590,92918531563606),(592,6789217066326187851933),(593,572024230133956655),(595,9297866160213721120892),(606,2576175536713622981926657091674158),(607,1139546507760279709),(610,554003234286264358),(611,139104060407996),(619,307042076882518952194490089516),(621,468430992672481327),(624,127006345191605),(625,549700692145365843807141281937),(626,4612240021110173220910),(629,68723637919792),(630,32040297805993102333558828),(631,59380607868976),(632,468430992873742368),(633,9371513496330056687701),(638,1148555359436914863),(643,1044961022799421573),(644,463901001746030614),(648,68723637919785),(652,68722698199057),(654,125906229469331),(655,69825901346871),(657,4685968444013792444464),(671,609136625549358389139478397015),(672,3468379736961617985557),(675,138548599619708),(677,53332488618001),(678,46731727372293),(679,76170886956408317247201444),(680,14610298722576773791788),(684,563007134804607017),(688,1112516666678870180),(689,572014334193483838),(690,810714460360187956),(692,3837386691972967055367),(693,2150183035314890562401150941380684),(694,138554371571884),(697,2576175536713586101950408737439805),(701,572024229798355023),(703,572010482681323537),(704,1044962122311065735),(706,125355600846953),(708,17614360195764928077432756408097587204),(709,66498484090646673965162644),(710,6510313489),(713,224307217989731),(714,609126650177158998776142250116),(721,1035927981732978822),(723,1153061708313116862),(744,9076870067983295602854),(751,91812912316438),(756,1819512527668027438),(758,756690507694317608),(761,2287666511357753499685),(768,123314344747331700579139650),(777,69823915520293541906776200),(783,105015844151461),(787,1751936540138848260),(788,53332018438164),(789,1769950938648330244),(791,1787965337157812228),(792,9371509005375081455669),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(801,3318025),(802,495453140125351953),(805,247613699965951801848831819782),(807,5172588922931881048809895034667170),(809,3318037),(812,8412526037911579992116),(813,6510067729),(815,262473513614020486333089488900),(816,810740300024455220),(817,563000534983155748),(818,3318043),(825,37782953708079374922121269),(826,3252517),(827,1035920281392980070),(830,69275675443252),(832,55531041619973),(833,32040223973969267557703684),(836,1769972931565568044),(838,1783483730447679532),(840,1819512527466643500),(841,1842030525603495980),(842,14352044320389790793794),(844,1139538264443338957),(845,9740317738225044078596),(846,307041168527758110209454997532),(848,314473646016437503046470615084),(849,38085074311363111413989420),(851,572025879535558743),(854,47832917008403),(855,3318085),(861,3318087),(862,53332622827552),(863,14942340130748496445506),(864,544992186539229222),(865,14610298737421724516418),(866,262463237855265752722788368388),(867,15053034108739421585474),(868,32040223973969267557703701),(869,454893802491338793),(882,15053110685878018850874),(883,10773389486384832880644),(886,262474119626695511910847709250),(891,80273342496852),(892,1134987379439861884),(894,80273342496854),(896,80273342496864),(897,810728206269186100),(898,657604719426961424),(900,468429893161099341),(920,544994935452770340),(928,1148518522441482390),(934,68726255427661),(936,8523422683936004055175),(938,307042076661112988414421516332),(939,3984965149812410720297),(941,563016480653590596),(945,8388976672),(951,563007134804615245),(952,68725986992148),(955,53332018831392),(957,828755250907365524),(959,68725181653069),(977,2150098844208105591415721020260358),(989,119860593524856),(996,69827377684559),(1003,8560329705973257527462),(1006,8523224525002509721750),(1011,454893802491289620),(1012,32989040254996),(1018,77075810226508334890238102),(1039,68725584339004),(1057,1139514621251829917),(1063,56631359103055),(1064,1035927977974374454),(1065,990895282853224595),(1067,69827377741886),(1070,279253416822562857),(1074,67624126308374),(1075,69825297047574),(1076,34088551882774),(1077,6936791011218812985484),(1078,10134519892),(1082,69823015346224),(1083,544996034964226096),(1084,1148519072331514006),(1085,1148519072331612310),(1086,101712879058984),(1088,76473265944723366846775390),(1089,69827176415287),(1091,855770251199168654),(1094,30240126828564),(1097,262470492037476332793191841836),(1100,9408695262688423854230),(1104,1153060607526084765),(1105,81919253839900),(1106,101708449873960),(1109,936835043887792261),(1115,1153060607593250925),(1116,69825498669118),(1118,9445872477612233072813),(1120,10134519894),(1122,4026867744),(1123,69822679760934),(1125,9224322400842373619866),(1128,9298203974172413624516),(1129,1139514621721690274),(1131,32989040255012),(1133,828762948898160788),(1134,69825498636358),(1137,4058752127206357917734),(1138,34088551882790),(1139,77380661402821424854696098),(1148,69827377856604),(1149,69822679785510),(1150,53332018634781),(1151,68723033915412),(1152,3689691126247949647876),(1153,1148555905367113890),(1154,8389607469),(1155,68727664451629),(1158,68727664844892),(1159,68727664713805),(1161,846777897297813668),(1170,55528894308390),(1171,828761849185280148),(1175,572008833883758630),(1180,9408965512754617868478),(1182,13221199957),(1184,30240126844950),(1185,68727664902197),(1188,563000534983155732),(1189,1144006670839177256),(1194,8117553784115428565140),(1195,46732801359901),(1196,562996686222671901),(1198,1107986675685277862),(1200,572025878663061559),(1201,130299510718512),(1202,633901773084911518938060529812),(1203,68725181227028),(1206,454892702778163205),(1208,66497856833787026402869393),(1215,1144039658134380649),(1216,815244451354149009),(1218,68727664844860),(1221,69827377725500),(1223,8117414171977224265876),(1224,1002768005627685544232784904196),(1225,126452360929364),(1226,815233454559920213),(1227,1022420481855627428),(1229,1022418282630906004),(1231,1135011021691650204),(1233,9445881521099733065791),(1236,8523251547150365401238),(1238,1026920778719633462),(1239,572016533284118576),(1242,66497856797758229383905413),(1247,77380661402821421431185430),(1248,1135032458745421929),(1253,454896551270432809),(1254,563005482785480745),(1255,69825297080375),(1256,1747442840008957956),(1257,4612172464368527310884),(1260,15053020599039849799746),(1264,463901001544704022),(1267,15301681193),(1268,53332421550148),(1270,572010485097603104),(1273,130307430523052),(1277,69822679752751),(1281,468400752277233669),(1282,14831755284),(1283,8389484597),(1284,9408979012556504359090),(1286,69827377799228),(1287,4612154448320481894436),(1288,8389484636),(1289,8389361723),(1300,30239858483222),(1302,68725651120160),(1306,486445941273698340),(1307,3837386691975785865248),(1309,8523702366),(1310,8523595835),(1311,262474118076966323544475885574),(1312,468430992873545735),(1313,572024229395554336),(1314,69827377455136),(1315,108312969494662),(1323,69826370846779),(1324,66800715437450194964250757),(1326,119860593524822),(1333,68727664812061),(1334,122408425186410819356295234),(1335,906210193905181372407999758382),(1336,563007134804607024),(1337,563003286044188704),(1338,68725987065885),(1341,1130504673687797908),(1347,69827377872990),(1348,6493974569610130817159),(1353,56628540227631),(1356,130300517253180),(1359,53332622876701),(1361,47832447107091),(1362,572016533284118608),(1370,69825901346878),(1374,9335178527112722612397),(1376,3837377684775725506565),(1377,69827377872958),(1378,52232909922324),(1380,68726255165481),(1384,572010484829167645),(1387,1148545463832297679),(1388,309517049676330112222436499502),(1392,828755250236260497),(1394,69827176546359),(1395,69822679785494),(1397,81917643235378),(1398,29140413816852),(1400,60480119504937),(1402,68726725247029),(1403,68723033915428),(1405,1062977070777794597),(1406,53329871110173),(1407,53330475188253),(1408,4161241129),(1409,68725986992196),(1410,9076870068535266394247),(1412,53330340872209),(1414,876594),(1416,8523224517305122979973),(1417,119860593524820),(1418,86321663098964),(1422,8523251547150365376678),(1426,1040457421293019305),(1428,15089819494550180372486),(1432,170161456337575601869779096912309474443270),(1434,828750302433935505),(1436,15053110685878018891834),(1438,563000534513369133),(1439,47832447205383),(1443,10134519904),(1444,1139548151658323985),(1445,950360688592978068),(1447,215421516141055859897210675204),(1449,9335097462319832539309),(1452,68727664771117),(1456,2576128491667288936085707345477676),(1460,252559716987521837668862312452),(1461,1135008822265348150),(1463,631424986976103888759909777558),(1466,2028404386586195586886435954900998),(1469,572017632325853246),(1474,8523726907),(1477,8744747577974843482260),(1479,572024230133956687),(1482,119687567288493311217205314),(1489,29140078370836),(1490,51682885427219),(1491,463904850171043881),(1493,69827377815614),(1494,3136189716049103593478),(1499,3136266277794537988117),(1504,32947065962167475334619174),(1505,51682885640271),(1507,69825297104943),(1510,104465954168998),(1515,56630687752199),(1517,97318457409577),(1521,59380607877161),(1523,68726724976693),(1528,69827377815646),(1530,8389115949),(1536,262474118076930293647676858374),(1538,563017031013433421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745328 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec481801f0fad 0x170426e82c501aa 0x7e11a82390036 0x3444d482e70921) (w 0xccc19b801f0616 0x3542dd833b0bae 0xb1426e85c1046a 0x3561aa8734803f)) (q (w 0x13e413180f305dd 0x13740f6823f037e 0x36600f801b058a 0xc5c2dd861508bd) (w 0x110c16280d101a6 0x137406c85170fae 0x98c17740d18b82 0x632069c1bf09f2))) (q (q (w 0x344069823f0226 0xb1426e801b003e 0x106c0f883fc8037 0x170428385950a36) (w 0x7e00d82c509ba 0x1bf2068c4dd0b01 0x6c06886f7025a 0x137400f85070632)) (q (w 0x36628383ae803f 0x145c28a819303e2 0x4b600d84dd0b82 0xe1406788d3038d) (w 0x7c50485d30b06 0x4b416284dd16a6 0x13e42c08a46803f 0xec41fc856d11a2)))) (q (q (q (w 0x13742e089030b76 0x7e00f801b058a 0x13ec01d85810759 0xb1426e81bf01a6) (w 0xff420d403b8036 0x13742e080d1075e 0x141c01d801f0036 0x16406c401f89ba)) (q (w 0x7c0f6818d0fae 0x4400d82c509ba 0x7e07e803e8037 0x45200dc5370035) (w 0x3f41d9403b8b82 0x43c6405981ea 0x25643a140d18f16 0x36640187b31092))) (q (q (w 0x3d63d285650f65 0x45640180011025 0xd3c2e282c31285 0x636165861e825b) (w 0x20c3ee830d0446 0x64e29d808d063a 0x26142bc876f0979 0x64a0e3c5c50ab2)) (q (w 0x103c449419383d2 0xe8c1cf85eb04da 0xc20f6ca2d1426 0x19211ac3cd07ca) (w 0xc41804065821a 0x91c2f2403185fe 0x19da11cc353073a 0x6140d642478a52))))) (q (q (q (q (w 0x9b62a184d6835b 0x7fa11ac04d0469 0x60427141ff8022 0x8062e98200851b) (w 0x58a161c5271469 0x28ec2b941638012 0xb9e0bc83c285cb 0x8a0f6ca1103d9)) (q (w 0x14d43cd402382f2 0xc2e29488388613 0x2bea18bc4131201 0x118457a86630aa6) (w 0xcc2197c34f076a 0xcc2199c3ef1716 0x28443644037806e 0xc4219bc46308ca))) (q (q (w 0x53c5434307860e 0xc460088384829f 0x1e6a19dc90f066d 0x145a1b0c82f0a66) (w 0x16f42d7890304fa 0x4ac0938012875b 0x27e090809e875f 0x48658686ed0b49)) (q (w 0xd5c05d824d11ad 0xf0e119899e8763 0xf362e384770bcd 0x24321f2c0010ff5) (w 0xf0427d43ef8b8a 0x25403443f98a6e 0x104e282847887fb 0xf5a20dc0010ff9)))) (q (q (q (w 0xd3c1d143d78822 0x110e0bf83a88823 0x54402445f8982 0x270400ac841102a) (w 0x6cc01f83c108c3 0x4a43be823f012e 0x5ac09384171092 0xfc0dd8460812f)) (q (w 0x71404c8331083e 0x5bc04b8233015a 0x47c424831f0886 0xfe0b58127082e) (w 0xc2c0da83bf0805 0x5600a85211382 0x2a40298019047e 0xfc37c80550156))) (q (q (w 0x110c0b7877d1092 0xfe0b581270252 0x6402980550029 0x2a411f84430156) (w 0x1be4094877d02de 0xfc0b5812701ee 0x14ac4d740159092 0x14e1968b38807f)) (q (w 0x8fc0e281bd14b1 0x54c37c81290256 0x1df41af886b0296 0x57c0b0801480ab) (w 0x85c27f8460812f 0x1074212841f018a 0x53408f82f30642 0x149400540998306)))))) (q (q (q (q (q (w 0x1245b48b7502c6 0x21a4472826b0486 0x540718371073a 0x2640e2847f100a) (w 0x1fa446b80290332 0x25c0a5814d067e 0x1ed419082b703ee 0x60c3f7811f00aa)) (q (w 0xbcc05180a7014a 0x1484031405580fe 0x18e41188490016 0xdec0c583950f45) (w 0x122c24a8b7b060e 0x14542328ba30ade 0x11bc1e2804b175a 0x137400d87b511ba))) (q (q (w 0x1704031879b06c2 0x14843f788410a02 0x212442684b70016 0x1dea031c2f31046) (w 0x5fc0668119094e 0x3fc3a28b7b06e2 0x23742378ad10a06 0x1e6c18e8823096e)) (q (w 0x20e4424800b0a5a 0x11b2031c84d00c6 0x4dc49788390a0a 0x148403187cd06f2) (w 0x212442684b70016 0x18a43a240639046 0x192c0e48aa2812f 0x20c0cc81250442)))) (q (q (q (w 0x14843f7852f111a 0x26615b88490016 0x2643da80f9012d 0x25e06e88230f9a) (w 0x8c41478253001d 0xbcc3be86f9027e 0xe4046830a801f 0x3e290877d001e)) (q (w 0x3c08582cd10f5 0x18c424800b012e 0x189c5ca8ba4801f 0x11943388675092a) (w 0x494274802d02d2 0x1ed44468467056e 0x3740078b6b063e 0x2c41187ef1082))) (q (q (w 0x192a007c1f71092 0x2c446846709d2 0x107405f4039856e 0x25403e80550662) (w 0x130c0bd81c50e46 0x90c22f80150746 0xca40d583710482 0x5fc3da82b703ee)) (q (w 0xb643f786270ce2 0x72420240158f6a 0xb5c54988e51072 0x5446b834b0bd2) (w 0x3ac31a852f105e 0x2e941e280ff0072 0x1fbc420846d08de 0x3c031800b0a42))))) (q (q (q (q (w 0x21244ab8745024a 0xc7c3da82b71046 0x2a4c0fd403996d6 0x1a3423183b7010a) (w 0x18d421183f30dca 0x2ca41a0834b0c5e 0x223446b80e301d6 0x15615b87ef1082)) (q (w 0x108c232811b0029 0x3c3f788410c72 0x15415b89570e8a 0x49401c84b50962) (w 0x17fc5b5831f0f6a 0x56411884900c6 0x8d2046c0eb0a99 0x2a8c35684710a0a))) (q (q (w 0x180204bc00b0202 0x25c00a863909d2 0x12d42588055011a 0xc7c3da81250072) (w 0x208c3f7884116d6 0x18c2ff88490016 0x2704005401583ee 0x5043a240399092)) (q (w 0x3c2378a9f01fe 0x1a0a02ac823002a 0x118c2a580e70816 0x1c8c3a284990c52) (w 0x21043bd8ae102fe 0x137c2588015001e 0x208c02a84b50072 0x5403d8546802b)))) (q (q (q (w 0x2c184800f0072 0xefc1f1400f9092 0x176409581da802b 0x1560c180648073) (w 0x18e402800f1029 0x2742032c2ab0a31 0x2f44ec407b8d2a 0x35c2dd408d8aaa)) (q (w 0x5e424f84d48133 0x26606780988153 0x44c38181b31621 0x1e9c25b853e8157) (w 0x1edc2e084dd0a6e 0x2b623e87b50f52 0x7dc056865901e9 0x1d3c0c940ad8f66))) (q (q (w 0x2b608780ad0f06 0xf52066c1e910f2 0x6d410e861304b2 0x7a4592853904a2) (w 0x1d440558250819f 0x1d3c06680cf0a76 0xbcc45281e9015a 0x19843d940ab83ee)) (q (w 0x1892055c0f50156 0x14a407a40ad8ba6 0x2ae05587ad0f66 0xd54066c1ed09a9) (w 0x103c2f140cf893e 0x18ca06bc49b099e 0xb410140e786ee 0x25843da4027804e))))))) (q (q (q (q (q (q (w 0x2ac3cf87a908fa 0x12d426740f58f4e 0x1e92080c7a9089a 0x1ed40808113892e) (w 0x1ea2080c7a908fa 0x44e23e87b50226 0x1e842378a9f169d 0x26fa08cc0ab0f3e)) (q (w 0x15ac17383d7169e 0x16f408c84af0962 0x118c063852f0056 0x1ebc3d2800b08ca) (w 0x40407a87b70f42 0x11f43da86250226 0x1ea4055879f0f66 0x2a7c39b40ab8f4e))) (q (q (w 0x10cc28640c79012 0x17a4321869a81eb 0x80c36582b71396 0x14c415481fd03a2) (w 0xc14541018342 0x272c2f486370202 0x1b2c4078379056e 0x4061bc82a90742)) (q (w 0x14a065c56f0195 0x14e19686030d26 0x1542089c5ab06a1 0x194c07786ad06ee) (w 0xa40d586790cea 0x30e06181048233 0x182421c84371125 0x17cc46b411b90ae)))) (q (q (q (w 0x4fe0c083fc826f 0x9ea0a0c4b714e5 0x9cc2be81d713f6 0x9c42c4414d86fe) (w 0x54e15b88690602 0x13520afc0f10765 0x91c0054161885e 0x6ce15d85a48327)) (q (w 0x13e028804f0619 0xb82028cbe71125 0x6f61ab80bb049a 0x71624b849f0e69) (w 0x20220e8c41b1019 0xf9440540a18142 0x76e24d820483af 0x97427c826304c9))) (q (q (w 0x7ee26083a883db 0x1cda102c3530d25 0x1cba10bc7350002 0x12ac589423194ea) (w 0xaa423942358952 0x9463bf8892848f 0x3a12ec2b711fd 0x33a132c0010ee2)) (q (w 0x12c423740cf879a 0x9ce1558b0884e3 0x142081c26b0205 0x1240b14051920e) (w 0x2b9c47d82df02c7 0xbf2135c2b706f2 0x58e15b82ff02c6 0x9ee1bc837702e1))))) (q (q (q (q (w 0x125c2aa81af141d 0x2941c7816c835f 0x52c04982a6851f 0x6400942e7851e) (w 0x662f6879a8027 0x4a183c3550e6d 0x15dc21f4013803a 0x12a42558012803b)) (q (w 0x1d5c205859c8613 0x1674206836a8617 0x74c130432d8b2e 0x39e1b980e684c3) (w 0xd460008967001d 0x18bc5ba855f0d85 0x171c06f80e5167e 0x2cf42f387e90bd6))) (q (q (w 0x2f0c06fc2b706b2 0x178c273833681cb 0x104c1804337921e 0x11c401583370b42) (w 0x2c5818265012e 0x130c13b4097892e 0xd6261803484ef 0xf4401d81f10ba1)) (q (w 0x2c3c641f18b82 0x3e405543378f16 0xd5e1a7894881f3 0x2aa1b0c55b0bd5) (w 0x157c2f542c98592 0x250c12184068753 0xede1a581570746 0x2aa0a1c4a50285)))) (q (q (q (w 0x6c4055436586ca 0xba617480aa8363 0x2aa176c2ed0155 0xbbc05542eb85d6) (w 0xbc617880aa85df 0x2aa1e2c86b0155 0x3cc05540fd81fa 0x3ee07d80aa81e7)) (q (w 0x2aa18fc31f0155 0xc6405541b7836e 0xc6e18d80aa8633 0x2aa162c2c50155) (w 0x6e405542c7858e 0x6fe0df80aa8373 0xc820e0c1c10155 0xda4055432185a6))) (q (q (w 0xd9e1b380aa86d3 0x2aa1eac9130155 0xd7c05541a38346 0xce619c80aa86bf) (w 0x2aa1f1c8bd0155 0x234c05543e5924e 0x100e4ca80aa87fb 0x2aa202c9970155)) (q (w 0xe9405544079336 0x102e46d80aa874b 0x2aa206c51d0155 0x228405544139302) (w 0xa1614280aa882f 0x2aa113c2270155 0x2cc055441d8e82 0xa9e15380aa8167)))))) (q (q (q (q (q (w 0x2aa191c3230155 0xc0c05544238942 0x10965a980aa8607 0x2aa21bc4bf0155) (w 0xbdc0554439890a 0x10fe28380aa85ef 0x2aa09ec13d0155 0xb4c198444389c2)) (q (w 0x36616980d88663 0xda00fc01f0155 0x34c055403785a6 0x16602c80aa81a7) (w 0xcca00dc01b0155 0x29ec055433385a6 0x119e5a580aa88c3 0x2aa04cc2d30131))) (q (q (w 0x44c05542d38902 0x6be0d780aa8227 0xfe2055c2e70155 0x128c02842e789ba) (w 0x17142aa8b8f0432 0xb82028c52f0e9a 0x1002170c0eb0a9a 0x2b42d343f981ee)) (q (w 0x37a056c5bd0c42 0x39426740df893e 0x179c2a480df096a 0xd641798005093e) (w 0x176c16385ba81bf 0x10c43b7889281cb 0x15541238be304f2 0xd7c4b882a6848f)))) (q (q (q (w 0x8161a2820484f3 0x2ae055828f06bd 0x15542ae82110dcd 0xa3e24d83608423) (w 0x2d82218c1270765 0x11b62e288570472 0x3a05ac0b50ff5 0x16b4176400f8002)) (q (w 0x3dc07883f688e7 0x11de521889281ef 0x235c017c0e7005d 0x2c0a23cc0eb02c6) (w 0xcbe24b8357065e 0x2bfc12d829d0869 0x27843df443582f2 0x11f63c682b5058a))) (q (q (w 0x11fe1b480f905d5 0x17ac2e485550cbd 0xbaa240c5e7167a 0xc1c40a44858592) (w 0x103424e813d01f2 0x202209ec33f074a 0x12bc06343a59692 0x1c640c180a302de)) (q (w 0x1fdc2e98535074a 0xb4c07d88c11026 0x28e07c8307102a 0x6640e4852d03f9) (w 0x110c1ea830d101a 0x28c40b83790f7e 0x230419f881306e2 0x5e440440a381f6))))) (q (q (q (q (w 0x1cdc05183a1060f 0x109c39b40a381f2 0x47c404817302fe 0x1bf402a806d0e32) (w 0xbac0e082c91182 0xcfc3fb80a305e2 0x28e0e088c080db 0x1e32036c2a900d9)) (q (w 0xe8a036c06d027a 0x14f4112413d860e 0x3e439b813d0526 0x103424e81b900da) (w 0x104c07f8300827b 0xaac10d87190392 0x1efc206849d0526 0x4f417682b50816))) (q (q (w 0x177c10d41c18372 0x5ec40443a587fe 0x3fc1d287190746 0x103424e806d0ec2) (w 0xb1c15a840b0f7e 0x7040dc813d05da 0x47c0b983a2874b 0x1b409e81c1074a)) (q (w 0x230209ec40d093a 0xb9c406400d801a 0xbb407f86fd08fa 0xb2409e800d05a6) (w 0x28c00682d305da 0x1e3403688c4801b 0xc1c39b40a3827a 0x2cd20e0c05501f2)))) (q (q (q (w 0xb4a006c00d02e6 0x36051800d0382 0x3438c81591011 0x3609e878d00da) (w 0x33a036c49f0bcd 0x6439584d1096a 0x4d200cc78d0f1e 0x3740de40a3891e)) (q (w 0x4d606b82e4819f 0x2e5209eca9909fd 0x6f631784d30722 0x1e6a0e0c4590025) (w 0x1cac0bc87870032 0x4c43cd849f0f1e 0xc1e25a86bc8033 0x11da1d2c1bf05dd))) (q (q (w 0x1ab419443ff948a 0xb6c1268596881b 0x2da209c34b054a 0x64c3c640b78682) (w 0x1e640c9c78b0a02 0x110e1bd8bc6884f 0x1dc222cc24311ad 0x641978b030a82)) (q (w 0x1e34068800f0f1e 0x109c3c985370f16 0x167c35a8016884f 0x11de52b86090d12) (w 0x2d3c099822908e1 0x6c27b87850aa6 0x64c3c984dd0b7a 0x99419783b50056)))))))) (q (q (q (q (q (q (q (w 0x252c24b80191606 0x1e1c19b85210f1e 0x1e3400780d1084e 0x21a200cc7990f16) (w 0x11e2068c8e50092 0xd3c1ab82b7167a 0x8a64b0800e8327 0xfba19dc33b001d)) (q (w 0x19cc58143ef892e 0x109e24b834f15ea 0x25a23ec0eb0d01 0x9945a7846f096a) (w 0x161419b4097801e 0x300200cc0190f32 0xddc1c3433781a2 0x32401888690cfe))) (q (q (w 0x1172003c2b7000e 0x27cc2fc40318682 0x4bc47240c98bee 0xdec5b0412f86fe) (w 0x2eac5f88c05170a 0xdee2e289050ae2 0x1432191c3230031 0x167c26281a5009a)) (q (w 0x284c2f389490d1a 0xde4096404d869e 0xdfc1d8822a870f 0x201c00088168457) (w 0x11540bb84d486ff 0x1c5c000871882ef 0x18842618a5c891f 0xc6c3df44919272)))) (q (q (q (w 0x15544e9449d801a 0x89611280188943 0x62251c5b705d5 0xb2417641b98372) (w 0x3cc24242ed81e6 0x129e581800e890b 0x215a1dcc10d0771 0x16cc17544a9896e)) (q (w 0x12f629a800a8957 0x6225fc52d0015 0x88400c406b80d6 0x17142728a6e8443) (w 0x8b437a81f90b4a 0x1bc34686931546 0x7e60d0819f056e 0x9b2081c10311c9))) (q (q (w 0x156c552422d881e 0xfee01483fa881f 0xc92262c86901a2 0x13e162804f07ca) (w 0x10ec38d81750e71 0xcc23982850846 0x5cc07d811f00e2 0xce08780110636)) (q (w 0x44c02780db0e01 0x4418d80f9023e 0xf9618d8b34850b 0x1fe4050814500c5) (w 0x209414281458e72 0xcc087833902e6 0x3741328736850b 0x133e0bc80f91146))))) (q (q (q (q (w 0x5cc08f807f0875 0xc6c0878285099e 0x13c06d87048877 0x47c089843b07ca) (w 0x5cc142817b099e 0xcc08780110636 0x13e00787fe8067 0x14a06dc141001d)) (q (w 0x1c41fc40538a92 0x44e487800e80e3 0x1ea0a0c54502e1 0x151413d407b874e) (w 0x762bc801c82e3 0x200a108c5430421 0x130401c427b8806 0xa162e2844a8073))) (q (q (w 0x9e2055c1810155 0x14bc25042798302 0x1be0cf806e874f 0xc2a0e6c5290399) (w 0xabc00c430b8aae 0x6c60d88018855f 0x621f2c5390031 0x14ec00c43f98a7a)) (q (w 0xab615680188807 0x6203ec07d0031 0x1dc00c40838106 0x1ce039801880ef) (w 0x62033c0670031 0xc7400c41b7836e 0xc6618c8018863b 0x620f0c1e10031)))) (q (q (q (w 0x79400c41e383c6 0x7ae0f5801883cb 0x620f4c1e90031 0x6ec00c41b5836a) (w 0x84e10980188377 0x620f3c1e70031 0x87400c431f863e 0x86e10d8018843b)) (q (w 0x62111c2230031 0x7dc1904019843e 0x46e2a1811a83ef 0x250a10fc1bb10d9) (w 0x7ca190caf70b42 0xcfc17541f38736 0x10bc1e680cc8737 0x20c11040cd89aa))) (q (q (w 0x1cc06243cd863a 0xeca039c091055e 0x160c056409183ce 0xc0d540ad871e) (w 0x18dc31981070ce2 0xb7c2f483410696 0x58c17f81d905ba 0x2bd2001c2b705fa)) (q (w 0xf0405c4107892e 0x16dc0a340b98376 0x3fc186831306e2 0x51e2e081e908de) (w 0x131a17fc06b0765 0x2bb439c442f8612 0x112e18f82f08877 0x83e06e820f0875)))))) (q (q (q (q (q (w 0x10ee07d81b705e1 0x8820a2c0f90289 0x88a250c2250b46 0x6361868313031a) (w 0xb2c18681e1047d 0xeca165c7f5070a 0x5bc0938129060a 0x1f641bd416f82d6)) (q (w 0x14a40508823103a 0x6e420543059042 0xc74105812c8627 0x2572105c81b03d2) (w 0x7a418e85c1058a 0xc1410583051036 0x1fe2105c0a11046 0x12f43fc43858016))) (q (q (w 0x82e410820b098f 0xdf41a386ad1661 0xdf615b85c5139e 0x208c10583870f81) (w 0x8dc4c744cf8142 0xcfc1aa84890e72 0x9a414285e3047e 0xaf434980d30236)) (q (w 0x12ec09083f3056a 0xde44418239028a 0x137c40e87650fb2 0x44c182881b09ba) (w 0x1f2400585210b8a 0x208c10587c10ff2 0x13b2069c8210142 0x4bc092808506fa)))) (q (q (q (w 0x137c3e480d30762 0xc142e2881d0fb2 0x284411820b0f82 0x44e1a283ca81a7) (w 0x13d40e381990895 0x11b42aa83d70a5e 0x1ce407c85790b8a 0x44c1e5833f06aa)) (q (w 0x133c1bc888315ca 0x82c3e080d31032 0x208c40e87d90b8a 0xbba069c8210142) (w 0xc7c0e582fd056a 0xfac40c411385e2 0x6c40df82950396 0xddc08982a70332))) (q (q (w 0x9a406988250eca 0xb1417541139042 0x1f408f411b8636 0xa5438d80ff063e) (w 0xe740b981751452 0x1ce41aa8121873e 0x46c3e083770226 0x1ce2089c0a11046)) (q (w 0x37407c87f906a2 0x34c179867c8237 0x1f041bb8120825f 0xcfc1af8739025e) (w 0x9a43b2811b0226 0x2a4c08183288227 0x4dc068839d0d5a 0x47a081c377056e))))) (q (q (q (q (w 0xb3410783b300ee 0xc3443d81e7056a 0xe740b98371021e 0xd3c18e829b0822) (w 0x4be26388208243 0xd3c08187c10242 0x208c40e87d90226 0x44e06988250142)) (q (w 0xb6016802b1119 0x486238843308dd 0x1dc10982ed0765 0x1a8c275414580d6) (w 0xc842ae820d049e 0x16441c2882082eb 0x34c40e832102ea 0x5d605088230226))) (q (q (w 0x1f0418e83f90449 0xaac38d807d0526 0x39c068840c80fb 0x97401481ab0ce2) (w 0x1f64121807d056e 0x284411834f103a 0x206409781750332 0xdc1fc84fe80fb)) (q (w 0x208c20881730162 0x2d1c1cc81fe806f 0xdc38d808f012a 0xccc01782410662) (w 0x120424481390e72 0xadc12e80dd0052 0x44c0698825103a 0x5d40cc834f0c4a)))) (q (q (q (w 0x5cc2758819025e 0x284411807d0822 0x7a404e861a805f 0x226418682330b66) (w 0x16fc18e810f0596 0x13ac1b8802f0f82 0x20943b2812f00fa 0x284312882301a6)) (q (w 0x86c02a81f4805f 0x1941f281450e36 0xd94131873909f2 0x101c205823304aa) (w 0xde0dc831f05e2 0xa2410d81450439 0xbd411f86190506 0x118420380e5006e))) (q (q (w 0x6e418f846708e6 0x208c06988250eca 0xbc08d80a10c4a 0xbe41084c71032) (w 0x2084017852f0709 0xde0338a88805f 0x872032c18d0441 0x238a02ec30f00ba)) (q (w 0xabc133406783a6 0x2760da807d8126 0x2c62b381b509f1 0x34e12c825f0449) (w 0x68a072c1b107a9 0x242079c10b01e6 0x3cc0d1841d01f6 0x392079c31f0b7e))))))) (q (q (q (q (q (q (w 0x2022072c31906ce 0x2c3df40fb805e 0x125c0c9410b8f7a 0x6c42114113884e) (w 0xc4c08b80f28237 0x90c23c40f3863a 0x2c46b87e90746 0x35406684d0825f)) (q (w 0x54a09cc7d1038a 0x156c1b541459322 0xc7c006404d809a 0xc7c08d82a6801b) (w 0x5d615586448237 0x5a426c8a370081 0x1061798005056e 0xc26c814908c9))) (q (q (w 0x21ec09d811e8293 0x18d209dc17f021e 0x4bc16884d90ad2 0x4be3f480e3056e) (w 0x2416b814508f1 0x5160b1837301c6 0x1334248893d0ac1 0x202c2ce83f90852)) (q (w 0x104c193824d0ade 0x5ec1cb848f028a 0x18c1b885d3025e 0x235c08981630332) (w 0x1cdc00482b70fd2 0xb84005880f11fa 0x1efc18e813a825f 0x23f439b8083025e)))) (q (q (q (w 0x3c4048412f8016 0x43c08f830d00f2 0x5fc041831d071a 0x27a419684688123) (w 0x1040d4802d04da 0x1a3433a8009111a 0x4ee3bb82b71526 0xef428989e906d5)) (q (w 0x54c52081d90096 0x2407180eb034a 0x6a41c980028097 0x12c44680410276) (w 0xb8c1a7800b0eee 0x1a3433a85e90d5e 0xd041a582b71526 0xe540b181488083))) (q (q (w 0xadc54982e30082 0x1cdc2ff80910216 0x4bc005880f11fa 0x1060058809101a) (w 0x206c0e8832f1071 0x10429082150a52 0xe413b80128083 0x614214810f071a)) (q (w 0x12e2df88050ba6 0x6d40dd81110595 0xd341d18293044a 0xc74025873502f2) (w 0x1c5c1fc80830022 0x12e40285d31692 0x104c4a0850b08e1 0x1fa446b811907f6))))) (q (q (q (q (w 0x4a088cbd7056e 0x4be0c1845f006a 0x4bc17a856700f9 0x5a40cc802110da) (w 0xadc3fd8011111a 0x2762b3809c80fb 0x21b410f83c10801 0x37404e82f5025e)) (q (w 0xd04346867500fa 0x10a4088833f0696 0x20c3ff80110262 0x1f615b8a930ff6) (w 0x5e41c1818715d9 0x2a4c5eb807d0e6a 0x1c5c02587bd056e 0x1ff43e887ff1692))) (q (q (w 0x12e40287fb0ba6 0x47c18681e71629 0xc74087838d02fe 0x2763de808300fb) (w 0x1a8c08f82b915d5 0xaac38b810f0306 0x2bfc1d184f1054a 0x27439a8179069a)) (q (w 0x1ffc2ff87bd063a 0x6ca04ec0830ff2 0x131408280e900a6 0x14e3f488d70052) (w 0xe0415f82710245 0x199415b896d0c6a 0xf9c01583ba81d3 0x3a416c8445016a)))) (q (q (q (w 0xd042f4868d0d5e 0x137c3e887ff00a6 0x2f5c549884f09b2 0x542029c2b7064e) (w 0x5e41c18aed03be 0xadc5498bd700a6 0x1fe43e887ff013a 0x12e3fc87fd0096)) (q (w 0x14e39a81790271 0x2761db84c91679 0x46424d855f15e9 0x9c4090809d1126) (w 0x13141fd810506e6 0x9745498bd70052 0x1f43de82b7049e 0x20c02580530262))) (q (q (w 0x1fdc3fe87d10ffe 0x2e2025c0410ff2 0x274061407d87f2 0x93c01482b70232) (w 0x14a4025409d84ba 0x10ba020c0410ffa 0x1cc4153855302b6 0xda42e981990362)) (q (w 0x2d602083388097 0xc7c18184370095 0xad41cd83a28097 0x5c06e85a50b1e) (w 0x135435d8ac508f6 0x31c24c838306c6 0x1d8451b804b0e6e 0x136c18f87d5101e)))))) (q (q (q (q (q (w 0x202c26c87090216 0x5e0058809001a 0x5c0bc804b0e6d 0x3440588090ec2) (w 0x3743b840178016 0x5c03181af0173 0x202418f800d1016 0x203402080b50016)) (q (w 0x9442ce40178016 0xd7a05ac21909de 0x6e4191805d03c2 0x17618c82c507f2) (w 0x108c11081e30941 0x742074c083063e 0x148407441118a52 0x46610a81b90022))) (q (q (w 0x4408c85bf00b9 0xed409e405d842a 0xfc4252835508c6 0x6e4088806300ba) (w 0x5c2908041042a 0x6e407980e8802f 0x8403d405d87f2 0x1d6c436848d0936)) (q (w 0x5fc402811f0166 0x1fe43ff875d0096 0x213c26c80f9063e 0x104041805d0ff6) (w 0x1fe43fe87f70eba 0x5e419e4021802e 0xd8c19c87bc8097 0x5e4427824b0096)))) (q (q (q (w 0x1f443ff80410ff2 0x8439a87fd0fee 0x14c4024017802e 0x88402d84a08043) (w 0x16e428810a8083 0x17640d81951011 0xb9a03dc31d040d 0x210c11e40e98376)) (q (w 0x130405682f50b72 0x1a641848013090e 0x18c39b85d30162 0x13741978ad7001e) (w 0x23f400b84030022 0x57c07640b181f6 0x5d44218719035a 0xc241e8856f0b06))) (q (q (w 0x16f456b851b0a2e 0xabc21540f38806 0x4fc06280f7055a 0x121c104845b012a) (w 0x2d2438c80570612 0x5fc2e980830b6a 0x3dc2c5842a8223 0xdc407f81fb0026)) (q (w 0x79447289411086 0x3cc18481c903d6 0x18c0bf811115ae 0x42c40781130e6e) (w 0x5c20180110016 0x3ac18b40f391fa 0x129c083812501c6 0x14bc405800f04ca))))) (q (q (q (q (w 0x3ec05880f3135a 0x94c188864e8163 0x20c18e83cd0446 0x5c05881e90806) (w 0x130400940b18022 0x8fc2c18b0481e7 0x128c16381b10766 0x11fc21c83030876)) (q (w 0xc7c2de836901f2 0x44e49e84fa8223 0xba208cc4dd0372 0x5841b14121858e) (w 0xbcc0028499153e 0xabc06241238eee 0xeca092c1810126 0xf9408c413b83d6))) (q (q (w 0x3941888b1c8233 0x4f6162831903d2 0x4c21d848507ed 0x2b402b805507fa) (w 0x1c6423a8ac501ba 0x5e40bb84af0246 0x44439b80c70932 0x4f413f880f063e)) (q (w 0x4400780630806 0x42a02ac0b1002e 0xe3458e4145935a 0x526162831903d2) (w 0x25a0a2c1190289 0x48a04bcb4f04e2 0xac04b81790096 0xae40584a704ca)))) (q (q (q (w 0xc7c24b80b90165 0x177408c83ab0056 0x5240028145092e 0x2c400b8055092e) (w 0x2bb439a402b81f6 0x193202ac0dd162a 0xa407784c501ce 0x5c0f4807a812f)) (q (w 0x21b411a81ac80f7 0x5b40b58843014e 0x4a40c18011015a 0x2b400882f5047e) (w 0xdcc0ab8170814f 0x10540ba84d3015e 0x5ec15584550cb6 0x24c01b8b148163))) (q (q (w 0x2b405380ed055e 0x10aa01bc17f0022 0x4940628055055a 0x4c22d809500d2) (w 0x5fc11a80370982 0x15c04182b70022 0x5c015807b0f7a 0x92c1838362806f)) (q (w 0x1662025c1790096 0xb8c25a81410d8e 0x134c26a83730696 0x115432d83490746) (w 0xdc38b817b0556 0x1ec3de804b0e6a 0x1ffc00b85010bfe 0xac3fc87f70fa2))))))))) (q (q (q (q (q (q (q (q (w 0x69c0038096806f 0x93c3f48007813a 0xd3c098807b0f7a 0x1fdc01b80630042) (w 0x1fe43ff80170a02 0x1c12e40218056 0x1cd2003c0df049e 0x1ffc008804b0222)) (q (w 0x8409e87bd0fa2 0x1fdc00b84030056 0xa4201bc02b0ff2 0x7941c780a5055a) (w 0x5c008811b0b06 0x8601580530042 0xe8c25a84b115b1 0x11541c8834909a6))) (q (q (w 0x8438b817b0556 0x1fdc3fc87d10ffe 0x1ec3de8037100a 0x13c43aa40218056) (w 0x122c22686a3065a 0x1344269834b0682 0x203c2ee88c50742 0x14d400482a90002)) (q (w 0x2fc14080ec8057 0x116c04a80f70182 0x5ec38c807f027e 0x4c18484090056) (w 0x117c5b78277095e 0x442ff810f02fe 0x16fc1c688fd0e6e 0x842e9880d00b6)))) (q (q (q (w 0xae00088090002 0x1444406808b0d45 0x167c2e48535097a 0x198c2f3819b0a92) (w 0x17fc0318497069e 0xae02e802b0042 0xb5c5a4864300c1 0xb540cd819f0086)) (q (w 0x7445d3850904c2 0x174c15082a90a6a 0xde05080210056 0x41c5498a130099) (w 0x125c1a7818f103e 0x14d425e8063101a 0xa841798005056e 0x10e01b80210056))) (q (q (w 0x97407f805f05a9 0x206c41185090552 0xbcc0fb80370086 0x1192015c0210056) (w 0x3dc076403781c6 0x22da021c309025e 0x160c30785971086 0x38c018404d8ade)) (q (w 0x70c23e8925064e 0xc615b80090fce 0x1561a385c90891 0x2b4195884303a9) (w 0x16f41c682770612 0x14dc34c405b8ba6 0x11040c8405f89ba 0x17c40589250392))))) (q (q (q (q (w 0x16c02681f101ee 0x117c13b83090026 0x16f4008810f071a 0x5fc15485d30056) (w 0x202429a88fd042e 0x8fa026c021097a 0x2af424382f51196 0x15c02f83090026)) (q (w 0x123c00880ad1086 0x202401085351692 0x17c009405b8ba6 0x26402d84c30982) (w 0x9fc018880b09ba 0x174c47e8217009a 0x2024407802b0b7a 0xcba018c021097a))) (q (q (w 0x18c564880b0a6e 0x12f4404802b0062 0x2f042cb402b8042 0x84405a403188ba) (w 0xb542ba8025009b 0x2fd4154806704c2 0xd14026405b8a6a 0x14d4462834906a6)) (q (w 0xd1402d404d8552 0x26d4177405b9602 0xd941d2405f81fa 0x12f419c87be80cf) (w 0x4ba034c02b0042 0xbf4180837101fe 0x2d241778719056a 0x3e42e983690402)))) (q (q (q (w 0x8442f5407b82fe 0x16c509839506ee 0xb540128497009a 0x1b02026c2610552) (w 0x1abc03083bd008e 0x48c11789e90c86 0x1ec39b81790496 0xb54012819903a6)) (q (w 0x2d2440782610552 0x12f440485350ba6 0x1f54015804d00c6 0x1a425e8809101e) (w 0x8425e880d0042 0x1364aa8012808f 0x2d2438c80570612 0x11c2e983690402))) (q (q (w 0x14d40bf802b01f2 0xae01084bd1012 0x15bc1e982b10b2d 0x14dc26e85170a36) (w 0x7f40cc811280b7 0x137429b805b0392 0x91c42e405b8a6a 0x17ac0998205033a)) (q (w 0x29c404683a7017a 0x284c02d880b0aaa 0x1f540158063092e 0xaa402385bd101e) (w 0x12f403488090a6a 0xc41de402b8042 0xd0c0b8802701c2 0xe844f48ac50d5e)))))) (q (q (q (q (q (w 0x48c14e822f118a 0x1cdc05781790496 0x202440787d5018e 0xac1548535097a) (w 0x11c280802100d2 0xecc1648066804f 0x160c1e882a700b2 0x10fc2de85170a36)) (q (w 0x1142015c4dd0a6e 0xb3a018c73501aa 0x5641ec81570682 0x14d40bd841502ea) (w 0x116c0e78042808f 0x1fc097813f012a 0x1cd2021c183006a 0x11c38b804315fa))) (q (q (w 0x1ffc00885ff0552 0x43c1c687f90042 0x16601388050f7a 0x94c0a584010861) (w 0x2fc1408bdb04aa 0x116c58a805b818a 0x25409f83bf00fe 0x117c38b80350026)) (q (w 0xc402387fb02fe 0x1fe43ff85ff1592 0x1ef4087838d0042 0x2d22018c059004e) (w 0x1ba023c5d30a6a 0x4dc44681cb0682 0xdc406e86ad11ca 0x7dc0088043166a)))) (q (q (q (w 0x12c39a817f05e6 0x843fb87ff0fa2 0x10e01380310ff2 0x8d4076815509f9) (w 0x142404787fd062a 0x10c07f886d022e 0x5fc023871700fe 0x1ffc008804b0e6a)) (q (w 0x1fdc01087f90fa2 0x9c40285d30062 0xd407981fe8087 0x12d428481f8806b) (w 0x4141fd810306e6 0x12c1a785110052 0x5f429a825d049e 0xc402182b7031e))) (q (q (w 0x1ffc3e887f70ff2 0xce4018c0270042 0x14d415482c08087 0x15c11a804c808f) (w 0xda410080470ffa 0x12c15187351146 0x2d2438b80430f7a 0x1f443ff88050ba6)) (q (w 0x14d401887f90fee 0x6f2026c021004e 0x2a8c012817b08aa 0x2f5c13082d5008e) (w 0xeca012c2a903a6 0x9e41e2841f00e2 0x31405f828106be 0x5fc07c8095027e))))) (q (q (q (q (w 0x4ac055404780fe 0x94c5ed40598982 0x2fc02380618502 0x4c04a845b018a) (w 0x1c5c03f805700b2 0x5fc01287fd0162 0x14c07c80430f7a 0x1f443ff8011009a)) (q (w 0x1fe43fb80210a6a 0x63a010c031004e 0x3e41774025856e 0xbf40fe82b50332) (w 0x43c097402783a6 0x10e0d081f28063 0xd5453a849f0199 0xd64036404d82f2))) (q (q (w 0x11a4016862a80cf 0x34414581630cae 0xb601b82b70012 0xe2c1ec860502e9) (w 0x4dc06886c4806f 0x5ba034c11d06f2 0x44047809305ea 0x1c603b807c80db)) (q (w 0xd7a03dc011047d 0x441fe407d8022 0x23600888e68117 0xa9a047c0110649) (w 0x4421140938022 0x266008836e812f 0xbd204ec0110519 0x441d640a78022)))) (q (q (q (w 0x2b600882788157 0x46a057c01102dd 0x4401540b18022 0x11e00880468057) (w 0x362008c01100b1 0xcbc4164059856e 0x276420740b3884e 0x2c0a05ac4b314da)) (q (w 0x125c4a480eb0d06 0x27341b084b50962 0x2e624b8813107a 0x51a060c1151091) (w 0x18c400740cd863a 0x29aa068c8131006 0xcba06ac8930b92 0x200c007882d07f2))) (q (q (w 0x200c00784271026 0xaa420840d99026 0x200c409800f01b2 0x116c1ed854e81b3) (w 0xabc09281b503ba 0x1c412481ff00da 0x1b603f817f07f2 0x200c038c427001d)) (q (w 0x3fc59a40df9026 0x20b405c806c81cf 0xd3c06884af01be 0x3c24b835701ba) (w 0x204c40187cb00b2 0x189406c817b0e42 0xfe4059406d822a 0x2ce4098803001e))))))) (q (q (q (q (q (q (w 0x2cc0fb80e708dd 0x3740368071105a 0x3c24b817f06ae 0x200c3e5811500b2) (w 0x3640bd87211026 0x170c564833a80b3 0x189414b861b063a 0x200c08a800f092e)) (q (w 0x12bc25884b5071a 0x34402c85bf1026 0x1c60bc8a7280db 0x116c09f83bf00b5) (w 0x1c8403f8031012a 0xd5c139882d01ba 0xe34048817f1592 0x125c1a780710e86))) (q (q (w 0x3440368803001e 0xc641080591026 0x1663aa8299053d 0x2fc202dc2450831) (w 0x74441c406d816a 0x16602c889280e3 0x21d2048c27f0f99 0x23ea059c34b08b2)) (q (w 0x220205ac379066e 0x183419f839312c6 0x224c536844e8173 0x116c0e040d18bd2) (w 0x13e027880e81b3 0x3d206fc02106fd 0x2b9423b860d0b3e 0x39e2b88379101e)))) (q (q (q (w 0x1b2075c021100d 0xc2036c0310a52 0xec1d9405180a2 0x3c0a7800a8077) (w 0xc740f48bcc81db 0xe1c09687bf06e2 0x43c03240ef901a 0x1e00380fa80cb)) (q (w 0xb7416d80290185 0xcbc4bf4029856e 0x8440388170016 0x148a061c3870062) (w 0x6405a829304ea 0x58c0168199016e 0x2040e487f704d6 0xdfc1bc80b3118e))) (q (q (w 0x100c0618063009e 0x8428080fb0106 0x1ef200cc031056e 0x12dc00c80cd032e) (w 0x1704032404f81f6 0x1f3c032c31d03d2 0x20c01880190042 0x13c03140b58806)) (q (w 0x140403180ef016a 0x19413f404f816a 0x640418403009e 0x9945db846e8033) (w 0x1a027c8dd096e 0x1e00c88391066 0x76c1728665013d 0xa44e7822b0af6))))) (q (q (q (q (w 0x2400383b1174a 0x12dc2e2860b0d4e 0x201c0ca883a800f 0xa60188019002e) (w 0x1ef2032c3870f89 0x35c03280ed000e 0x6425b8067140e 0xa42e285dd0062)) (q (w 0x11ac2b1400781f6 0x14a41bc8ae7156a 0x6400380710122 0x1ff2003c0290062) (w 0x33c08f404f809e 0x12340bf810f0d42 0x11244c580530936 0x12dc0278083069e))) (q (q (w 0xc7417980190012 0x3ec01485c5000e 0x88411d8222809f 0x12dc0e64053861a) (w 0x1c40148007063a 0x284018804f0032 0x2022003c04f00c6 0x17143fb834f0892)) (q (w 0xc400c8017102e 0x2cc0734029800e 0x205c40682b7029a 0x1c0188019002e) (w 0x13c2928002809f 0x203440787f7029a 0x1c40b8379056e 0xe0188019002e)))) (q (q (q (w 0xf84092865b091d 0xc340298371011e 0x47c07883b303ce 0x43c0bf808300f2) (w 0x1c3fb88fd042e 0xc048831d00c6 0xe00388090052 0xfd2003c34b01a1)) (q (w 0x7200bc003052a 0x262c05d8375091a 0xd3c00484a90d4e 0xd0424a80588033) (w 0x4dc45c8493005a 0x2405983790202 0x203c07d810b0006 0xc401088170fee))) (q (q (w 0x1b42c980848053 0x15402886910d26 0x47401480250b8a 0x2440787f7102e) (w 0x3ec08580210006 0x280c44640258062 0x2e9403782a900d2 0x1ffc08e84b7139e)) (q (w 0x3ec01284bd100e 0x42c01080030012 0x125422940258062 0x27b412d8341000e) (w 0xc004817b02b2 0x22ac1d9400781f6 0x59c1d78127087a 0xe24052803d013a)))))) (q (q (q (q (q (w 0x2f6a014c10f0466 0xc241ef831504ae 0x10a403f80290132 0x85c014c6230006) (w 0x8400382a3091e 0x1fdc407803101be 0xb7a016c025102a 0x11419a82bb01c6)) (q (w 0x68423e89250406 0xaa4003802d03ae 0xc40a80df101e 0x3ec47e80310fee) (w 0x65c40b40078fee 0x1c01880210fee 0x28c268400781f6 0x5e400b829d0316))) (q (q (w 0x28f43ff8009069a 0x201c00180fb096e 0xc4003800b0042 0x28fc1ae82fa802f) (w 0x80c02280430696 0x1fec0d089250616 0x110c51e848f0052 0x12dc01b82170546)) (q (w 0x9417980fb002e 0x20143ff8021100e 0xaa401880070016 0x6407d40178006) (w 0x1c0058021100e 0xc429a80170062 0x26c21a40038006 0x36001800c800f)))) (q (q (q (w 0x127200bc40509f1 0x1dc25040198006 0xc18f40258766 0x22c090807a8053) (w 0x89411083e303c6 0x22a016c00300d6 0x1dc21d822103ca 0xbb401683b3004a)) (q (w 0xd541cf402d8006 0x284c00e403182f2 0x7624b88f91586 0xf3c0c483ed17b5) (w 0x10a4212848307be 0x230400e8063082e 0x203426e8537087e 0x22e403f833f004e))) (q (q (w 0x5ec39b871910ea 0xde41d0817302f2 0x1fdc40b85350552 0x84311800d000a) (w 0x3640987bf0006 0x7625b89610461 0xde40b280810835 0x18c1fc802c806f)) (q (w 0xb6001831f0372 0x214404b81e50441 0x42c00e83f90106 0xc7c0dc802d12c2) (w 0x46441d401d8006 0x7440384f3032a 0xda00ec0030042 0x147c29a841b0a6e))))) (q (q (q (q (w 0xb625b896100c6 0x201a01bc4bd0f79 0x7401b802d097a 0x76010800d0c46) (w 0x1d8c1bb844d01a9 0xb60bc80310152 0x5a018c0e90275 0x6e4112825501a6)) (q (w 0x5401a40178006 0x5c05382b30306 0xc40128041021a 0x20c112822104fa) (w 0xc0dc82ed07f2 0x1f2c114884b10fa 0xc08a86251006 0x5e0cc8260802b))) (q (q (w 0x115432d89a30b35 0x12b2018c5b30b5a 0x4405680d9008e 0x1f417780310e42) (w 0x1632018c00301f2 0xfa40574035892e 0x36445580470492 0xd43908011014a)) (q (w 0x5c0188233071e 0x5fc07c82a9022a 0x5e0018803001e 0x13e427d823308ad) (w 0x72422386250062 0x20dc26e85370056 0xaa408a8625002e 0x57401640178006)))) (q (q (q (w 0xb60bc8355051e 0x1eec2b6812b03d9 0xc627c84fb0842 0xa1c0f78431110d) (w 0xc40df8093014e 0xac56b843f0492 0x1484295883709ba 0x5fc07c8115002e)) (q (w 0x5401687430006 0x1f2c00782291096 0x1400e8803107a 0xc175400d801a) (w 0x5e00182c4802b 0x1f200ec00306d1 0xc19c402b8006 0xd6001808a8063))) (q (q (w 0x1a7201bc00304f5 0xc1e4403d8006 0x10e00182268083 0x10e2022c0030605) (w 0xc17b404f8006 0x7e001801e80a3 0x118200dc0030035 0xc16940538006)) (q (w 0x166001831a80ab 0x11ca032c00301f1 0xc0dc40678006 0x1ae00184aa80d3) (w 0xca036c003036d 0xc0d840338006 0x1de001832280df 0x10ea03cc0030625)))))))) (q (q (q (q (q (q (w 0xc058407b8006 0x20600180e480fb 0x11a013c003004d 0xc02f40478006) (w 0xe001801080bf 0x21942fc80411409 0x4600e81310b86 0x205a020c0eb1005)) (q (w 0x3ea042c8130042 0xab410e400d801a 0x12dc1c5871707f2 0x1fdc18e80690ff2) (w 0x1a6006804103c2 0x22e0068077006a 0x1fe4034802b0271 0x2014006803300ee))) (q (q (w 0x3c00c402b8116 0x1a6015800d05e6 0x37400d877100b9 0x1a4006831d00f2) (w 0x994410405d8056 0x1e406e805d1026 0xae015800d063a 0x21dc01f805b0459)) (q (w 0x137c462825b170a 0x3429582a90066 0x212a01fc5710056 0x3400d883b097e) (w 0x30202dc0410056 0x3ea02ec06301be 0x1a6006803301b6 0x6600682f30031)))) (q (q (q (w 0xac295837b007d 0x1f443fe88030082 0x64006801b0ffe 0x16a00dc01900d2) (w 0x64006801b0062 0x6617f811e801b 0x114035806f0191 0x3400e80650052)) (q (w 0x1ec46080188037 0x194014801d009e 0x1ec460811e8033 0x1714224833f0106) (w 0x1940bf801900c6 0x5e409140198052 0x203c00c802b8e6e 0xfe40483791172))) (q (q (w 0x12456086230021 0x182c433892f0b3e 0xfc405853306f2 0x3440987f70bfe) (w 0x2bc406583088023 0x9c406862312ca 0x7440588130a66 0x1940c182a9001a)) (q (w 0x44257842d0996 0x15fc38c837900c6 0x1fdc40485ff007e 0x203c40583ef0056) (w 0x20243fb83791172 0x15400a4011801a 0xc340f081e7006a 0x1340318081011e))))) (q (q (q (q (w 0x16400b80190e6e 0xffa00ac7d5021e 0x27b42e2849716b2 0x12e453680068033) (w 0x18c0218737018e 0x5412d87770032 0xcc4f6880f0faa 0x1fdc00887bf1012)) (q (w 0xd6c0448142800f 0x67401e8b008023 0x167c10b84450036 0x28f444188b90096) (w 0xde429784430926 0x200c03187fb0ffe 0x188c25b82f3000a 0x34003800f0bfe))) (q (q (w 0x340eb882e802b 0x7340a380708033 0x17c01d401b863a 0xdc44c9818110a6) (w 0xe8419f80b9042e 0x6c15488c50046 0x62c26887170912 0x1f44019852f0716)) (q (w 0x6440180630ffe 0x3c00a8091002e 0x4d200ac007096e 0x14bc5c78a0d017a) (w 0x155400485c5096e 0x5e0198a728013 0x1f0a00cc8030f96 0x258425b87fb002e)))) (q (q (q (w 0x2400c4017801a 0x12dc00a8961002e 0xbc0034009800e 0x8441840078012) (w 0x26003800d105a 0x21200ac00700b9 0x2c0204017800e 0x1c00b80090a4a)) (q (w 0xe403a801e8033 0x14c03383dd02b6 0x924084806d004a 0x1f41dc811f071e) (w 0xa4425806502fe 0x128200dc0070106 0xa4086824900da 0x7e25a8a74803b))) (q (q (w 0x3841cf801105ad 0xf1c238401186aa 0x1afc36183810022 0x57424b80870752) (w 0x4600f835502f2 0x19c31280730119 0x1b41f084af0786 0x92400e84d100f6)) (q (w 0x443908183166a 0x6c3a18179006e 0x177400280fb092e 0x20f42808009002a) (w 0x20c01487cb1096 0x1c00b80410032 0x1c018884a800b 0x205a002c0050032)))))) (q (q (q (w 0x1c0204009800e 0x1c13788308023 0x840048011001a 0x88c05586188013) (w 0x8cc2c181e5071e 0xbe43a140158b7a 0x18942aa801500fa 0x45424b84030106)) (q (w 0x20b4014880300ba 0x244258005106e 0x24410800d000e 0x2600689e7000b) (w 0x20c4299800b0109 0x1400380111096 0xdb40094007801a 0x6642b7804700a2))) (q (q (w 0x13640e982c30a1e 0x36403f8021105a 0x3400280650006 0x31403080be8017) (w 0x15c0098047012a 0xc06c800b106e 0x1c84151806500fe 0x1554016858d0e86)) (q (w 0x20b43f5883d0c4a 0x5c00784970002 0x1c01087cb1042 0x240068011000a) (w 0x70062 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  intro h12 h28 h32 h41 h44 h56 h58 h59 h64 h76 h79 h100 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2745328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4119 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1896 101),Z3226⟩,⟨(R u100 Z186 100),(R u85 Z1158 85),(R u101 Z2311 101),Z3501⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2594,Z3870⟩,⟨(R u79 Z805 79),(R Z1579 u15 15),Z2849,Z4016⟩⟩,⟨⟨⟨Z35,(R (R Z4138 u112 112) u124 124),Z35,Z35⟩,Z1039,(R u101 Z1937 101),Z3263⟩,⟨(R (R Z326 u5 5) u15 15),(R u56 Z1195 56),Z2346,Z3604⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1442 u96 96) u124 124),Z2647,(R Z3915 u124 124)⟩,⟨Z898,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z2925 57),Z4036⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z1076,(R u101 Z1995 101),Z3353⟩,⟨Z402,(R u57 Z1254 57),(R u79 Z2424 79),Z3663⟩,⟨(R Z695 u142 142),(R u32 Z1501 32),Z2700,Z3956⟩,⟨Z929,(R u100 Z1754 100),(R u121 Z3040 121),(R Z4056 u112 112)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u85 Z1110 85),Z2135,Z3441⟩,⟨Z466,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2547,Z3757⟩,⟨(R u79 Z765 79),Z1533,Z2771,(R Z3998 u107 107)⟩,⟨Z967,(R u108 (R u100 Z1861 100) 108),Z3168,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4124 u107 107) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1020,Z1905,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z261,(R u85 Z1168 85),Z2329,Z3517⟩,⟨(R u79 (R u76 Z539 76) 79),Z1372,Z2610,Z3898⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1596 79),(R Z2855 u120 120),Z4021⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),Z1957,Z3318⟩,⟨(R u79 Z343 79),(R u56 (R u32 Z1200 32) 56),Z2365,Z3632⟩,⟨(R u79 Z647 79),(R u21 Z1458 21),(R u56 Z2652 56),Z3942⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),(R u121 Z2936 121),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4165 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),Z2009,Z3375⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),Z2439,Z3670⟩,⟨Z706,Z1510,(R u37 (R u21 Z2720 21) 37),Z3981⟩,⟨Z936,Z1785,(R u57 Z3112 57),Z4060⟩⟩,⟨⟨(R u100 Z174 100),Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3469⟩,⟨Z478,(R Z1336 u122 122),Z2557,Z3773⟩,⟨(R u79 Z772 79),Z1545,Z2799,Z4002⟩,⟨Z971,(R u37 Z1876 37),(R (R Z3183 u58 58) u190 190),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4128 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u37 Z1910 37),Z3246⟩,⟨Z285,Z1180,Z2335,Z3524⟩,⟨(R u76 Z546 76),Z1390,(R (R Z2618 u59 59) u179 179),Z3902⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1601 u96 96),(R u56 Z2872 56),Z4026⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z3322⟩,⟨Z353,(R (R Z1230 u96 96) u120 120),Z2383,Z3641⟩,⟨Z671,(R u85 Z1481 85),(R u56 Z2660 56),Z3947⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),Z4045⟩⟩,⟨⟨(R u65 Z117 65),(R Z1102 u150 150),(R u56 Z2025 56),Z3417⟩,⟨(R u65 Z434 65),Z1282,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨Z721,(R u32 Z1514 32),(R u101 (R u85 Z2746 85) 101),Z3985⟩,⟨Z944,(R u100 Z1801 100),Z3129,(R Z4081 u106 106)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1140 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3488⟩,⟨(R u76 Z486 76),(R Z1340 u122 122),(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨(R u79 Z776 79),Z1553,(R u56 Z2811 56),Z4006⟩,⟨Z982,(R u37 Z1885 37),Z3199,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4133 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u37 Z1914 37),Z3259⟩,⟨Z291,(R u56 Z1189 56),Z2342,Z3560⟩,⟨(R u76 Z599 76),Z1422,Z2643,(R Z3908 u107 107)⟩,⟨Z883,(R u32 Z1620 32),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4152,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u37 Z1972 37),Z3327⟩,⟨(R Z377 u136 136),(R u57 Z1242 57),Z2390,Z3647⟩,⟨Z684,(R u85 Z1490 85),Z2677,(R Z3952 u112 112)⟩,⟨Z924,Z1732,(R u121 Z2944 121),Z4051⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1106 85),(R u100 Z2044 100),Z3425⟩,⟨(R u65 Z450 65),Z1305,(R u57 Z2490 57),Z3753⟩,⟨(R u79 Z761 79),Z1519,(R u56 Z2766 56),Z3991⟩,⟨Z956,(R u100 Z1854 100),(R u121 Z3143 121),(R Z4085 u112 112)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u21 Z1144 21),(R u37 Z2284 37),Z3495⟩,⟨(R u76 Z497 76),Z1355,(R Z2589 u122 122),Z3865⟩,⟨(R u32 Z793 32),(R u32 Z1560 32),(R u56 Z2815 56),(R Z4012 u124 124)⟩,⟨Z990,(R u101 Z1891 101),(R Z3207 u122 122),(R (R Z4115 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4121 u106 106) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1898 101),Z3227⟩,⟨(R u100 (R u76 Z187 76) 100),(R u85 Z1159 85),(R u101 Z2317 101),Z3503⟩,⟨Z532,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2600,Z3871⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1591 79),Z2850,Z4017⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4139 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,(R u101 Z1938 101),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨(R u79 Z331 79),(R u32 Z1196 32),Z2347,Z3610⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1449 21),(R u56 Z2648 56),Z3916⟩,⟨Z899,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2927 57),Z4037⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4159,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z3357⟩,⟨Z404,Z1256,(R u79 Z2428 79),Z3665⟩,⟨(R Z697 u142 142),(R u32 Z1503 32),(R u37 (R u21 Z2710 21) 37),(R Z3958 u124 124)⟩,⟨Z930,(R Z1763 u106 106),Z3105,Z4057⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u85 Z1111 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3445⟩,⟨Z469,Z1322,Z2548,Z3765⟩,⟨(R u79 Z766 79),Z1536,Z2778,(R Z3999 u112 112)⟩,⟨Z968,(R u100 Z1867 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4125 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R u37 Z1906 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z268 u5 5),(R u85 Z1169 85),Z2330,Z3519⟩,⟨(R u76 Z541 76),Z1375,Z2613,Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),Z1597,(R Z2856 u120 120),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),Z1958,Z3319⟩,⟨(R u79 Z344 79),(R u56 (R u32 Z1202 32) 56),Z2375,Z3635⟩,⟨(R u79 Z648 79),(R u21 Z1461 21),(R u56 Z2654 56),Z3943⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),(R u121 Z2937 121),Z4042⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4166 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),Z2011,Z3385⟩,⟨(R u1 Z414 1),(R u121 Z1274 121),Z2444,Z3689⟩,⟨Z718,(R u32 Z1511 32),(R u101 (R u85 Z2736 85) 101),Z3982⟩,⟨Z941,(R Z1787 u36 36),(R u57 Z3117 57),(R Z4062 u124 124)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1130 21),Z2188,Z3470⟩,⟨Z479,(R Z1337 u122 122),Z2560,Z3774⟩,⟨(R u79 Z773 79),Z1546,(R Z2802 u120 120),Z4003⟩,⟨Z972,(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4130 u107 107) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,(R u37 Z1911 37),Z3247⟩,⟨Z287,Z1182,Z2336,Z3525⟩,⟨(R u79 Z550 79),Z1391,(R (R Z2619 u59 59) u179 179),Z3904⟩,⟨(R u85 (R u65 Z868 65) 85),(R u32 Z1608 32),(R u56 Z2875 56),Z4027⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u37 Z1969 37),Z3323⟩,⟨Z370,(R (R Z1232 u96 96) u120 120),Z2385,Z3642⟩,⟨Z677,(R u85 Z1482 85),Z2662,Z3948⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121),(R Z4047 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),Z2026,Z3418⟩,⟨(R u65 Z441 65),Z1288,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3749⟩,⟨Z723,(R u32 Z1515 32),Z2753,Z3986⟩,⟨Z945,(R u108 (R u100 Z1846 100) 108),(R u121 Z3132 121),(R Z4082 u106 106)⟩⟩,⟨⟨Z179,(R u21 Z1141 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3489⟩,⟨(R u76 Z488 76),Z1341,(R (R Z2566 u58 58) u178 178),Z3824⟩,⟨Z777,(R u32 Z1554 32),(R u56 Z2812 56),Z4007⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z3200,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4134 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R Z1931 u166 166),Z3260⟩,⟨Z293,(R u56 (R u32 Z1191 32) 56),Z2343,Z3599⟩,⟨(R u108 (R u76 Z601 76) 108),(R u76 Z1423 76),Z2644,(R Z3909 u112 112)⟩,⟨Z894,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u37 Z1973 37),Z3328⟩,⟨Z395,(R u57 Z1245 57),Z2394,Z3649⟩,⟨Z687,(R u85 Z1493 85),(R u100 Z2683 100),Z3953⟩,⟨Z925,(R Z1734 u36 36),(R (R u121 Z2945 121) u122 122),Z4052⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1107 85),(R u100 Z2050 100),Z3427⟩,⟨Z455,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2511,Z3754⟩,⟨(R u79 Z762 79),Z1520,(R u56 Z2767 56),(R Z3995 u106 106)⟩,⟨Z957,(R u108 (R u100 Z1855 100) 108),(R u121 Z3144 121),(R Z4086 u112 112)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1154 u151 151),(R u37 Z2290 37),Z3496⟩,⟨(R u76 Z499 76),Z1358,(R Z2591 u122 122),Z3866⟩,⟨(R u32 Z797 32),(R u32 Z1562 32),Z2823,Z4013⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1892 101),(R Z3209 u122 122),(R Z4116 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4122 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1016,(R u101 Z1901 101),Z3231⟩,⟨Z247,(R u85 Z1166 85),(R u101 Z2320 101),Z3505⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1367 u59 59) u155 155),Z2604,Z3872⟩,⟨(R u76 Z814 76),Z1592,Z2851,Z4018⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R u101 Z1939 101),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨(R u79 Z334 79),(R u56 (R u32 Z1197 32) 56),Z2348,Z3612⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1452 21),Z2649,Z3917⟩,⟨Z900,Z1659,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R Z4039 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z3359⟩,⟨Z405,(R u121 Z1265 121),(R (R Z2429 u107 107) u112 112),Z3666⟩,⟨Z702,(R u32 Z1504 32),(R u37 (R u21 Z2716 21) 37),Z3959⟩,⟨Z932,Z1765,(R u57 Z3106 57),Z4058⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1112 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3447⟩,⟨Z476,Z1325,Z2551,Z3767⟩,⟨(R u79 Z769 79),Z1543,Z2796,(R Z4000 u112 112)⟩,⟨Z969,(R u37 Z1873 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u37 Z1907 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z269 u5 5),(R u85 Z1170 85),Z2332,Z3521⟩,⟨(R u79 (R u76 Z543 76) 79),Z1388,(R (R Z2615 u59 59) u179 179),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1598 79),(R u56 Z2863 56),(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4145 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1053 21),(R u37 Z1959 37),Z3320⟩,⟨(R u79 Z346 79),Z1214,(R (R Z2376 u106 106) u112 112),Z3637⟩,⟨(R u79 Z660 79),(R u21 Z1462 21),Z2656,Z3944⟩,⟨Z907,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),Z4043⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u56 Z2019 56),Z3412⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),Z2450,Z3742⟩,⟨Z719,(R u32 Z1512 32),(R u101 (R u85 Z2742 85) 101),Z3983⟩,⟨Z942,(R Z1788 u36 36),(R u57 Z3118 57),Z4063⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u21 Z1131 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3471⟩,⟨(R Z480 u12 12),(R Z1338 u122 122),(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨(R u79 Z774 79),(R Z1548 u96 96),(R Z2803 u120 120),Z4004⟩,⟨Z980,(R u37 Z1880 37),Z3187,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u37 Z1912 37),Z3252⟩,⟨Z288,(R u32 Z1187 32),Z2340,Z3557⟩,⟨(R u79 Z555 79),Z1392,Z2641,Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R u32 Z1609 32),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4028⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4149,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z3325⟩,⟨(R Z374 u136 136),Z1235,Z2387,Z3644⟩,⟨Z681,(R u85 Z1487 85),(R u56 Z2665 56),(R Z3950 u106 106)⟩,⟨Z922,Z1712,(R u121 Z2942 121),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1104 85),(R u56 Z2031 56),Z3420⟩,⟨(R u65 Z447 65),Z1294,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3750⟩,⟨(R u79 Z757 79),(R u32 Z1516 32),(R u56 Z2764 56),Z3989⟩,⟨Z946,(R u100 Z1848 100),(R u121 Z3137 121),(R Z4083 u107 107)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1142 21),Z2276,Z3491⟩,⟨Z491,Z1352,(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨(R u32 Z791 32),(R u32 Z1557 32),(R u56 Z2813 56),Z4008⟩,⟨Z988,(R u101 Z1889 101),(R Z3205 u122 122),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4135 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u101 Z1933 101),Z3261⟩,⟨(R Z296 u69 69),(R u32 Z1193 32),Z2344,Z3602⟩,⟨(R u108 (R u76 Z607 76) 108),(R u76 Z1428 76),Z2645,Z3910⟩,⟨Z896,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4033⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4156 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z3351⟩,⟨Z400,(R u57 Z1248 57),Z2399,Z3651⟩,⟨Z688,Z1496,(R u100 Z2689 100),Z3954⟩,⟨Z926,(R Z1735 u36 36),(R u121 Z3036 121),(R Z4054 u106 106)⟩⟩,⟨⟨Z139,(R u85 Z1108 85),(R u121 Z2109 121),Z3428⟩,⟨Z459,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3755⟩,⟨(R u79 Z763 79),Z1525,(R u56 Z2768 56),(R Z3996 u106 106)⟩,⟨Z959,(R u108 (R u100 Z1858 100) 108),Z3158,Z4087⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1156 85),(R (R Z2299 u41 41) u173 173),Z3498⟩,⟨Z502,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2592 u122 122),Z3867⟩,⟨(R (R Z799 u12 12) u15 15),Z1566,Z2824,Z4014⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1894 101),(R Z3210 u122 122),(R Z4117 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4123 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1019,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z258,(R u85 Z1167 85),Z2325,Z3506⟩,⟨(R (R Z534 u12 12) u15 15),Z1369,Z2606,Z3896⟩,⟨Z830,(R u79 Z1595 79),Z2852,Z4020⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4141,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u101 Z1941 101),Z3317⟩,⟨(R u79 Z335 79),(R u32 Z1199 32),Z2353,Z3613⟩,⟨(R u79 Z645 79),(R u21 Z1456 21),Z2651,Z3941⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),(R u121 Z2935 121),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4161,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z3372⟩,⟨Z406,(R u121 Z1268 121),Z2437,Z3668⟩,⟨Z705,Z1507,(R u37 (R u21 Z2719 21) 37),Z3960⟩,⟨Z934,Z1782,(R u57 Z3111 57),Z4059⟩⟩,⟨⟨Z173,Z1128,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3449⟩,⟨Z477,Z1328,Z2553,Z3769⟩,⟨(R u79 Z771 79),Z1544,Z2797,Z4001⟩,⟨Z970,(R u37 Z1875 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4127 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1026,(R u37 Z1908 37),Z3245⟩,⟨Z284,(R u85 Z1171 85),Z2333,Z3522⟩,⟨(R u79 (R u76 Z544 76) 79),Z1389,(R (R Z2616 u59 59) u179 179),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1599 79),(R u56 Z2869 56),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1057 21),(R u37 Z1960 37),Z3321⟩,⟨(R Z349 u69 69),Z1220,Z2382,Z3639⟩,⟨(R Z669 u69 69),(R u85 Z1475 85),(R u56 Z2658 56),Z3945⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z4044⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1085 21),Z2020,Z3415⟩,⟨(R (R Z429 u41 41) u137 137),(R u121 Z1280 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨Z720,(R u32 Z1513 32),(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨Z943,(R u100 Z1797 100),(R u57 Z3124 57),Z4064⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1133 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3475⟩,⟨(R Z481 u12 12),(R Z1339 u122 122),(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨(R u79 Z775 79),(R Z1550 u96 96),Z2806,Z4005⟩,⟨Z981,(R u37 Z1882 37),Z3198,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1033,(R u37 Z1913 37),Z3258⟩,⟨Z290,Z1188,Z2341,Z3559⟩,⟨(R u108 (R u76 Z595 76) 108),Z1393,Z2642,(R Z3907 u106 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 Z1614 32),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4029⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u37 Z1971 37),Z3326⟩,⟨(R Z376 u136 136),(R u57 Z1239 57),Z2388,Z3645⟩,⟨Z683,(R u85 Z1488 85),(R u100 Z2676 100),(R Z3951 u107 107)⟩,⟨Z923,Z1729,(R u121 Z2943 121),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1105 85),(R Z2033 u36 36),Z3424⟩,⟨(R u65 Z449 65),Z1296,Z2488,Z3752⟩,⟨(R u79 Z759 79),Z1518,(R u56 Z2765 56),Z3990⟩,⟨Z954,(R u108 (R u100 Z1852 100) 108),(R u121 Z3138 121),(R Z4084 u107 107)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1143 21),(R u37 Z2278 37),Z3493⟩,⟨(R u76 Z496 76),Z1353,(R Z2588 u122 122),Z3854⟩,⟨Z792,(R u32 Z1558 32),(R u56 Z2814 56),(R Z4011 u124 124)⟩,⟨Z989,(R u101 Z1890 101),(R Z3206 u122 122),(R (R Z4114 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4136 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,(R u101 Z1936 101),Z3262⟩,⟨Z300,Z1194,Z2345,Z3603⟩,⟨(R u76 Z612 76),(R u76 Z1434 76),Z2646,Z3913⟩,⟨Z897,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2923 57),Z4034⟩⟩,⟨⟨⟨Z87,(R Z4157 u124 124),Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3352⟩,⟨Z401,(R u57 Z1251 57),(R Z2406 u15 15),Z3661⟩,⟨Z690,Z1500,(R (R Z2695 u120 120) u124 124),Z3955⟩,⟨Z927,(R u100 Z1750 100),(R u121 Z3038 121),(R Z4055 u107 107)⟩⟩,⟨⟨Z141,(R u85 Z1109 85),(R (R Z2112 u106 106) u107 107),Z3430⟩,⟨Z465,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2541,Z3756⟩,⟨(R u79 Z764 79),Z1532,Z2770,(R Z3997 u107 107)⟩,⟨Z962,(R u108 (R u100 Z1859 100) 108),Z3166,Z4088⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u85 Z1157 85),(R u101 Z2304 101),Z3500⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2593 u122 122),Z3868⟩,⟨(R u79 (R u76 Z804 76) 79),Z1571,Z2832,Z4015⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),Z3211,(R Z4118 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
