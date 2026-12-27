import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s2697845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (lf 88859811120682653817520134) (lf 6241787981) (lf 7449747505)) (node (lf 10268844169) (lf 15906218125) (lf 51682885648406) (lf 3318163)) (node (lf 10268893331) (lf 30239925518358) (lf 69825498701915) (lf 3293521)) (node (lf 14966546575) (lf 4228259873) (lf 495453140528414758) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 7449747535) (lf 2039989)) (node (lf 13892968591) (lf 11745419407) (lf 14564384921) (lf 3293467)) (node (lf 1253401) (lf 101716973658265) (lf 15101321423) (lf 3178861)) (node (lf 6509830169) (lf 13758931077) (lf 66527500754985) (lf 14362632278))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 53331750412305) (lf 1153060608667254972)) (node (lf 10134659219) (lf 401453) (lf 4501428942933745877018) (lf 3260715)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 53332622835744) (lf 100065222246416)) (node (lf 1351843) (lf 8486466157489704943750) (lf 876643) (lf 125355600674856))) (node (node (node (lf 22541666230281) (lf 17047576702) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 6107603027) (lf 141304359002361)) (node (lf 117108525670533) (lf 92484965266054652776169490) (lf 123709890978005) (lf 3293509)) (node (lf 121506572230805) (lf 4228309039) (lf 59930162520101) (lf 100065759117336)) (node (lf 125905424130181) (lf 876621) (lf 7449927759) (lf 136351522422836)))) (node (node (node (node (lf 1106053) (lf 1925315) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 7315628109) (lf 60480119504944)) (node (lf 9887797121270329483268) (lf 7449485359) (lf 999917878962077846) (lf 3211529)) (node (lf 12282175639) (lf 105015777091735) (lf 69825364451415) (lf 3244381)) (node (lf 999903581619568790) (lf 4161241120) (lf 131407143297191) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 14362173526) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 6375989263) (lf 1876181)) (node (lf 26940249612297) (lf 16040452239) (lf 16711885013) (lf 3227941)) (node (lf 1677901832) (lf 1116994424628740248) (lf 17114587355) (lf 3342703)) (node (lf 15100813469) (lf 8412670172895966150788) (lf 8121032745) (lf 1335403))) (node (node (node (lf 11208302727) (lf 16913301604) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 5436448785) (lf 69826438225983)) (node (lf 86321931657363) (lf 401425) (lf 1810525) (lf 3277107)) (node (lf 1270064576834265106) (lf 4094074909) (lf 141302345474257) (lf 123154966773776)) (node (lf 55528357437477) (lf 14564253833) (lf 1941613) (lf 136350717116456))) (node (node (lf 92918464454791) (lf 3288703013) (lf 12470404365078758055954) (lf 141304291885304)) (node (lf 7822230220957683957892) (lf 4026966066) (lf 139103053766813) (lf 3227975)) (node (lf 8117288054694580748428) (lf 69823216672815) (lf 486445941139456068) (lf 123155503644696)) (node (lf 8412526040113556504708) (lf 1486246157188972620) (lf 69826438291535) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 14027432077) (lf 1007667)) (node (lf 95118293049477) (lf 4228243471) (lf 122060220711062) (lf 3211543)) (node (lf 118209782161559) (lf 101167352037526) (lf 12913288357382577635406) (lf 3211615)) (node (lf 1318945) (lf 1630403) (lf 127558852591782) (lf 16912711708))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 14966972615) (lf 17249018041)) (node (lf 7674638247921714299016) (lf 26941189333009) (lf 136904298930329) (lf 3211559)) (node (lf 119307280507029) (lf 4094124083) (lf 17114587343) (lf 3277179)) (node (lf 88521223381137) (lf 1468220762757849094) (lf 15638257833) (lf 2064547))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 14027448465) (lf 69826371108926)) (node (lf 117108525670547) (lf 97318457409680) (lf 53332555767885) (lf 3309885)) (node (lf 14698111123) (lf 103916399665309) (lf 9445746397716005191840) (lf 15771762704)) (node (lf 29140078338053) (lf 1044953874766020804) (lf 13429720636300764741676) (lf 13087703092))) (node (node (lf 11342520455) (lf 3020201997) (lf 5704925252) (lf 3162371)) (node (lf 30238247673863) (lf 12416622741) (lf 139103322218701) (lf 3195211)) (node (lf 10805797015) (lf 17114325179) (lf 1062977070777794724) (lf 15771828248)) (node (lf 30239321546759) (lf 1695939) (lf 140203773452463) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 8707854109071898083468) (lf 67076786634802)) (node (lf 9731956871) (lf 12819243183) (lf 15101272279) (lf 3326231)) (node (lf 12282159239) (lf 136901614297269) (lf 123710025162959) (lf 3342687)) (node (lf 2214830097) (lf 1459212463857246212) (lf 66527500755045) (lf 12080930868))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 16040714383) (lf 8523833403)) (node (lf 1812127763) (lf 3288703017) (lf 6376104027) (lf 3326247)) (node (lf 119309428007061) (lf 8254906427) (lf 53332690051105) (lf 85771570872336)) (node (lf 303139) (lf 15503909063) (lf 1117020816129425576) (lf 13087604776))) (node (node (node (lf 22541666164743) (lf 16644923512) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 123709085556881) (lf 140754603065534)) (node (lf 99516071190661) (lf 3959857203) (lf 12839366271999406669852) (lf 3350935)) (node (lf 51131384602653) (lf 139100905906333) (lf 6913040483) (lf 85772107743256)) (node (lf 88255274414894044026257412) (lf 1044953874766020744) (lf 1067481769849749676) (lf 125356405981236))) (node (node (lf 92919001325701) (lf 15906250925) (lf 1761367) (lf 3227907)) (node (lf 47832446984199) (lf 34638307680279) (lf 139103053717661) (lf 3342667)) (node (lf 10403111055) (lf 17114325167) (lf 61029808365639) (lf 10940022812)) (node (lf 56628003266567) (lf 1925339) (lf 1076488969238724782) (lf 16912924726))))) (node (node (node (node (node (lf 155653) (lf 15302418532) (lf 155653) (lf 155653)) (lf 88859811120685952352403462) (lf 7315529805) (lf 60480388137040)) (node (lf 11342585993) (lf 8707709976289488437388) (lf 47834259308566) (lf 3326211)) (node (lf 100615582834835) (lf 34088551759894) (lf 53332690001999) (lf 3342673)) (node (lf 14966841495) (lf 4094042145) (lf 468430992672604198) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 6375989319) (lf 2072805)) (node (lf 927837190414786694) (lf 16040452263) (lf 136903762043033) (lf 3326235)) (node (lf 18143619768329) (lf 136901614280857) (lf 17114603743) (lf 3309933)) (node (lf 6509830161) (lf 14295801989) (lf 8121032805) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 15301697636) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 5436465169) (lf 2089087)) (node (lf 10403094675) (lf 3288670225) (lf 14832853147) (lf 3309867)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 53332488618016) (lf 13087408144)) (node (lf 1368227) (lf 15638077639) (lf 1007723) (lf 126455112319016))) (node (node (node (lf 9739988966106397196292) (lf 16913465464) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925307) (lf 5704933395) (lf 141304359002337)) (node (lf 117110136348821) (lf 1482805) (lf 139103322218715) (lf 3342661)) (node (lf 103914386186381) (lf 8523341879) (lf 55531981545509) (lf 13087473688)) (node (lf 99517413499013) (lf 745551) (lf 7449927727) (lf 16912908340)))) (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 14027432133) (lf 59380607877168)) (node (lf 86321394720901) (lf 4228243495) (lf 122060287959190) (lf 3293449)) (node (lf 14429659287) (lf 855785096552431766) (lf 69825364418639) (lf 3277149)) (node (lf 999903581619568782) (lf 4161142816) (lf 130857454854342) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 15772336214) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 14027448519) (lf 1876149)) (node (lf 114908697059465) (lf 8781505959783715618958) (lf 14564368537) (lf 3309861)) (node (lf 17593863946248) (lf 1116994424628641944) (lf 140202699579599) (lf 3252619)) (node (lf 10805780625) (lf 1630279) (lf 15638257893) (lf 1925283))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 876589) (lf 6510223377) (lf 69827176546398)) (node (lf 99516071190675) (lf 97318524493969) (lf 53332555817045) (lf 3309875)) (node (lf 10537361555) (lf 4094009373) (lf 141302345375905) (lf 125353990062096)) (node (lf 29139809902597) (lf 14564335813) (lf 7315693645) (lf 16912810024))) (node (node (lf 9731907719) (lf 4094042157) (lf 1744981) (lf 141304291885280)) (node (lf 1237015) (lf 3557179428) (lf 123709890928845) (lf 3293511)) (node (lf 8117414157133615939732) (lf 11732696719070832541742) (lf 486445941139456036) (lf 125354526933016)) (node (lf 1368103) (lf 1695949) (lf 69826438291503) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 14832738501) (lf 811091)) (node (lf 112710479093893) (lf 7449600047) (lf 123709622509781) (lf 3227927)) (node (lf 12282159251) (lf 104465886920854) (lf 123710025195735) (lf 3244383)) (node (lf 18143888220177) (lf 1613893) (lf 130857387475110) (lf 139648446742556))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 128105521160359) (lf 16040714439) (lf 141303956185305)) (node (lf 7674638256168252850312) (lf 3288719401) (lf 16711884953) (lf 3227943)) (node (lf 101715094462601) (lf 8254890043) (lf 9371954918371161194702) (lf 3309947)) (node (lf 123705863938201) (lf 1468229558850871302) (lf 16712016101) (lf 17046986878))) (node (node (node (lf 13356032135) (lf 16913317990) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 123709085573265) (lf 141304358887647)) (node (lf 86321931657349) (lf 97318457376912) (lf 53332555767837) (lf 3326269)) (node (lf 981886983818403986) (lf 139100906021021) (lf 9445746397716005126304) (lf 136349106503696)) (node (lf 55528894341157) (lf 972891882010476680) (lf 139104127590605) (lf 116560312827956))) (node (node (lf 84122371432581) (lf 7315234853) (lf 6174711876) (lf 3187075)) (node (lf 47830433718279) (lf 846777897163456660) (lf 123709890863261) (lf 3244363)) (node (lf 12819112087) (lf 12819292335) (lf 1892455) (lf 136349643374616)) (node (lf 56628540153895) (lf 1794255) (lf 131407143362735) (lf 12214689846)))) (node (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 1695823) (lf 2072825)) (node (lf 11745239183) (lf 11879702671) (lf 136904298930391) (lf 3162395)) (node (lf 14429642887) (lf 101717107875993) (lf 140202833862871) (lf 3162467)) (node (lf 6509830173) (lf 1459221259950268420) (lf 57731273498665) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 136354475212896) (lf 1543577607) (lf 1543577607)) (lf 128104984289417) (lf 8781650092566125265038) (lf 13946306040904549089338)) (node (lf 3422740499) (lf 26941055115281) (lf 8255152219) (lf 3162411)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 53332555735073) (lf 10939924496)) (node (lf 319523) (lf 14430036103) (lf 1925227) (lf 116559507521576))) (node (node (node (lf 13745036271621) (lf 2064491) (lf 13745036271621) (lf 13745036271621)) (lf 1433763) (lf 15101206673) (lf 140754602934462)) (node (lf 117108257235077) (lf 3557187603) (lf 12839366271999406604316) (lf 3178821)) (node (lf 270233571774644236) (lf 1564735) (lf 13060772241828668530722) (lf 10939990040)) (node (lf 99517413531813) (lf 1044953874766004360) (lf 1135037413930401964) (lf 126455917625396))) (node (node (lf 10268778629) (lf 11611185293) (lf 52232641470535) (lf 3252619)) (node (lf 10256632912558071889926) (lf 34638307581975) (lf 139103053652125) (lf 3178833)) (node (lf 12819062935) (lf 1144019321196298414) (lf 56631493189671) (lf 92369446043676)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 1144045712696787118) (lf 139650191573046))))) (node (node (node (node (node (lf 155655) (lf 15436636262) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 6241755205) (lf 60480388137008)) (node (lf 11342651529) (lf 3288719399) (lf 51682885550102) (lf 3350935)) (node (lf 118207768879251) (lf 279253416822489110) (lf 69825498701911) (lf 3277139)) (node (lf 855771900466610318) (lf 34088887386144) (lf 495453140528185382) (lf 117658213859356))) (node (node (node (lf 9463472261) (lf 125358687682646) (lf 9463472261) (lf 9463472261)) (lf 468400752277372936) (lf 7449731143) (lf 2072789)) (node (lf 1187857) (lf 12819226767) (lf 15101272277) (lf 3178789)) (node (lf 17593863946248) (lf 136901614182553) (lf 140202699612375) (lf 3342701)) (node (lf 10805813401) (lf 15369543813) (lf 7047258153) (lf 15302156388))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 6510223437) (lf 69827243663423)) (node (lf 10403111059) (lf 401449) (lf 14967070875) (lf 3326251)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 141302345490641) (lf 116557896908816)) (node (lf 1351717) (lf 14027382921) (lf 1941739) (lf 11275165736))) (node (node (node (lf 9740061023700435124228) (lf 139654620758136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1053944579064430754) (lf 6107619411) (lf 141304358969569)) (node (lf 6641530511650192507012) (lf 33538661834789) (lf 123709890977949) (lf 3162439)) (node (lf 121506572230797) (lf 8523341871) (lf 57731139018789) (lf 116558433779736)) (node (lf 8412526040113757855906) (lf 876623) (lf 8523735119) (lf 139650057355316)))) (node (node (node (node (lf 1335429) (lf 2064579) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 14832771277) (lf 1007715)) (node (lf 95118293082253) (lf 3154436111) (lf 118761685827734) (lf 3326217)) (node (lf 100615582834823) (lf 104465954168998) (lf 12913153249393756520526) (lf 3293533)) (node (lf 999903581619536014) (lf 4026925088) (lf 130857454854310) (lf 15771861020))) (node (node (node (lf 10000375941) (lf 136353804124246) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 14966989007) (lf 1745077)) (node (lf 6493974569610265067656) (lf 1450033) (lf 16711950553) (lf 3326245)) (node (lf 2147688456) (lf 1116994424494424216) (lf 14967038159) (lf 3187075)) (node (lf 15100813465) (lf 56630687948871) (lf 128108608659625) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 15435915366) (lf 11208351879) (lf 11208351879)) (lf 483375) (lf 12396644407632502292496) (lf 69827176546366)) (node (lf 117108257235091) (lf 97318390276241) (lf 53332555816989) (lf 3195197)) (node (lf 12550643867) (lf 33538661785629) (lf 9445746397716005191888) (lf 126453501706256)) (node (lf 55528894308389) (lf 14027366537) (lf 7315693613) (lf 139649252048936))) (node (node (lf 92919001325703) (lf 7315267629) (lf 50583239802948) (lf 141304291852512)) (node (lf 30238247673875) (lf 4026966052) (lf 139103322218709) (lf 3342663)) (node (lf 8117414157133615939724) (lf 12819325111) (lf 468429893160960036) (lf 126454038577176)) (node (lf 30239724216359) (lf 1679555) (lf 110621361574202983892762670) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 15906480325) (lf 811059)) (node (lf 112711552966797) (lf 4058562945784431820814) (lf 14564384981) (lf 3277079)) (node (lf 14429642899) (lf 101717107974313) (lf 140202833862875) (lf 3293535)) (node (lf 2214830105) (lf 55531042086981) (lf 1908841) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 13893165199) (lf 1153058409375531192)) (node (lf 7674638256168252833928) (lf 3288719377) (lf 9150593986187843240088) (lf 3260711)) (node (lf 119309428007063) (lf 4228341811) (lf 1843297) (lf 3342715)) (node (lf 123705863938193) (lf 14430101703) (lf 15638241449) (lf 98967321215016))) (node (node (node (lf 7305658333200028598407) (lf 139653412798566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 15101206733) (lf 141304358756543)) (node (lf 99516339658901) (lf 97318323159184) (lf 53332555702301) (lf 3277119)) (node (lf 1286173) (lf 103915996946589) (lf 9445746397715736690848) (lf 16912613392)) (node (lf 55528894275589) (lf 1044949476048404616) (lf 139104127393965) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 7315365933) (lf 121510330671253) (lf 3195139)) (node (lf 47832447000599) (lf 1499191) (lf 139103322218653) (lf 3260747)) (node (lf 14966595735) (lf 140200551833775) (lf 61029942616135) (lf 16912678936)) (node (lf 56627600613383) (lf 1925327) (lf 140203773255855) (lf 15772074038)))) (node (node (node (node (lf 1089541) (lf 136353669906516) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 5436465223) (lf 2040037)) (node (lf 13892722831) (lf 16040468655) (lf 123709622509721) (lf 3195163)) (node (lf 14429905047) (lf 136901614297257) (lf 15101321431) (lf 3309923)) (node (lf 2214797329) (lf 14295867589) (lf 8121032807) (lf 1597603))) (node (node (node (lf 2617319431) (lf 16913268832) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 1712209) (lf 17249050813)) (node (lf 5570224147) (lf 3288703017) (lf 6376087635) (lf 3195179)) (node (lf 7969714099905612644488) (lf 104466222637210) (lf 53332622934096) (lf 92368640737296)) (node (lf 417827) (lf 15503777927) (lf 893035) (lf 117659019165736))) (node (node (node (lf 22541129293829) (lf 2064619) (lf 22541129293829) (lf 22541129293829)) (lf 1532079) (lf 1008921229322190992) (lf 1153061708313116862)) (node (lf 117110136316053) (lf 3959873587) (lf 12839352759550854397980) (lf 3227973)) (node (lf 414364153214640140) (lf 4228341815) (lf 1876069) (lf 92369177608216)) (node (lf 125905692598437) (lf 647245) (lf 1957999) (lf 12080472116))) (node (node (lf 11342520453) (lf 15906218149) (lf 52232641372183) (lf 3260675)) (node (lf 10256777027746147745798) (lf 34088551858214) (lf 1826911) (lf 3211601)) (node (lf 14966546583) (lf 4228358193) (lf 61029808136231) (lf 98966515908636)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 7449976913) (lf 14228676692))))) (node (node (node (node (node (lf 1161947396767268868) (lf 1597547) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127005338443943) (lf 7315497029) (lf 60480387940400)) (node (lf 42333143965709) (lf 4228259887) (lf 122060287959238) (lf 3178761)) (node (lf 10268893319) (lf 105015777091751) (lf 69825498701903) (lf 3178845)) (node (lf 999887088542466190) (lf 4161241136) (lf 131407277777063) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 468400752277356552) (lf 7449862223) (lf 2072757)) (node (lf 26939175837705) (lf 16040583343) (lf 123709622493337) (lf 3195173)) (node (lf 2147688470) (lf 1116994424628740264) (lf 14967070935) (lf 3285391)) (node (lf 10805813393) (lf 117111747289221) (lf 66527500738601) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 136354743648356) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 53331750395921) (lf 69827243532351)) (node (lf 84672462880915) (lf 3288670225) (lf 122060556427418) (lf 3227955)) (node (lf 1270064576834273307) (lf 4094074925) (lf 141302345474265) (lf 117657408552976)) (node (lf 29140078370853) (lf 15638143175) (lf 1958123) (lf 15771959336))) (node (node (node (lf 84122371432583) (lf 17047715966) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 5839151123) (lf 141304224751841)) (node (lf 7822230218758660702340) (lf 32988906012708) (lf 121510733455517) (lf 3211591)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 59930162274341) (lf 117657945423896)) (node (lf 8412526037914533249156) (lf 876635) (lf 8523735087) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 15906513101) (lf 1007699)) (node (lf 112710479126669) (lf 7449468967) (lf 999917878962077846) (lf 3244301)) (node (lf 118207768879239) (lf 104465954168982) (lf 12913288357932669026382) (lf 3342685)) (node (lf 999903581216882830) (lf 1614019) (lf 1071984270166769830) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 16913186902) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 16040730831) (lf 2039929)) (node (lf 7674566190327676371080) (lf 3288719401) (lf 15101272217) (lf 3162407)) (node (lf 101715094462613) (lf 4228358203) (lf 17114587351) (lf 3219847)) (node (lf 15100813457) (lf 56630687883271) (lf 16712016103) (lf 2064419))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 876591) (lf 15101206735) (lf 69827176415294)) (node (lf 99516339626131) (lf 97318457409704) (lf 51133398294557) (lf 3277117)) (node (lf 14698127515) (lf 11658617006051033448476) (lf 8302034753247350751392) (lf 9664552976)) (node (lf 55528088969221) (lf 15638143185) (lf 7315497005) (lf 100067638165556))) (node (node (lf 10268778631) (lf 4094009381) (lf 6174711890) (lf 141304157634784)) (node (lf 47830433718291) (lf 103916265447589) (lf 123709890928797) (lf 3162443)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 486445941139210276) (lf 10201423896)) (node (lf 56628003282983) (lf 1925325) (lf 140203773452495) (lf 125356540198966)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 15906480269) (lf 679987)) (node (lf 918828891648401540) (lf 11879702695) (lf 119311441764505) (lf 3293463)) (node (lf 118209782145171) (lf 101717107974297) (lf 15101321435) (lf 3318163)) (node (lf 53328528777241) (lf 55531042021381) (lf 7047274597) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 15033262176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289445) (lf 16040845519) (lf 8523833435)) (node (lf 1204243) (lf 401455) (lf 1794139) (lf 3309863)) (node (lf 101715094446217) (lf 4228341787) (lf 53332690051153) (lf 83572547584016)) (node (lf 123705863905425) (lf 15503843527) (lf 16712016041) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 16643981419) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 14027432081) (lf 140754603065566)) (node (lf 117108525703317) (lf 3691421747) (lf 51132995575837) (lf 3326271)) (node (lf 51131384569883) (lf 139100905971869) (lf 9445746396616225063072) (lf 139647641436176)) (node (lf 88255274378863047984037892) (lf 1044953874094915720) (lf 1135037413930598572) (lf 123157382692916))) (node (node (lf 9731907717) (lf 11879686309) (lf 990910679573102740) (lf 3219847)) (node (lf 47832446984211) (lf 34638307680295) (lf 121510330736797) (lf 3293515)) (node (lf 14966595727) (lf 17114325175) (lf 57731273252903) (lf 139648178307096)) (node (lf 56628540203047) (lf 1794243) (lf 1144045712696983758) (lf 136351656640566)))) (node (node (node (node (lf 2483101701) (lf 16913170516) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 6376005711) (lf 2040021)) (node (lf 11745222791) (lf 12819226791) (lf 16711885015) (lf 3244315)) (node (lf 118209782145159) (lf 136901614297241) (lf 140202833862863) (lf 3342691)) (node (lf 53328528744465) (lf 15369609413) (lf 7047274537) (lf 14228414548))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 6510223439) (lf 141304224522429)) (node (lf 369322658980085779) (lf 3288702993) (lf 8255168603) (lf 3244331)) (node (lf 7969822190145161576596) (lf 1548349) (lf 53332622934048) (lf 98965710602256)) (node (lf 811043) (lf 127008023044231) (lf 909419) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 17046683755) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 5839167571) (lf 140203706269886)) (node (lf 99516339626117) (lf 3691405331) (lf 12839366271999003951132) (lf 3260741)) (node (lf 86322065875085) (lf 8523341883) (lf 59930162520133) (lf 98966247473176)) (node (lf 99517145063557) (lf 745549) (lf 8523735143) (lf 15772057652))) (node (node (lf 92919001391241) (lf 12684992653) (lf 51682885648454) (lf 3293443)) (node (lf 10256777044238822162438) (lf 34088551858198) (lf 53332690034775) (lf 3244369)) (node (lf 12819062927) (lf 4228358177) (lf 495453140528414790) (lf 100066027552796)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 7449976881) (lf 14362894422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fa31dc5c30c75 0x1fc2434c3ad0a06 0xd54179486b8b3a 0xbca436c0df03c6) (w 0x1202437c0df03be 0x183c327487188be 0x21d62d883d490e7 0x121a43bc2d705d1)) (q (w 0x7b417e48798a56 0x1afc0eb825306d2 0x19e4339867b0d4a 0x28a43dc0070ce2) (w 0x3d4093487d8552 0x22062ef864c90ff 0x193c441c61105fd 0x221e30b8480910b))) (q (q (w 0x11ba444c2d705fd 0x42c245488b88be 0x52c0678166911b 0x404083801a911f) (w 0x14641da84889123 0x22561a482e89127 0xc1e14f8307042d 0x1f8a35ac7270d69)) (q (w 0x22663f088978c36 0x226e310862710c5 0x15fa44ec1ad0285 0x12bc41d489f8ab2) (w 0x12b43b448a18966 0x1bc2451c8a10ee6 0x117c23f48a58e5e 0x12bc2558812914f)))) (q (q (q (w 0x22ae2ce86089153 0x22b625784a11045 0x18d2457c3770615 0xddc18748b18b6e) (w 0x22d62da876a9167 0x164245bc8b30eed 0x22ee1dc88b98416 0x1d8245ec3b90b21)) (q (w 0xee424648b7916e 0x230628e848a917f 0x20fa461c60f0c95 0xeec24748c5895e) (w 0x193a463c52f091f 0x1cbc34e48c986c6 0x232e34880fa8d3b 0x1e0a466c1a50309))) (q (q (w 0xbf2467c77d01ba 0x11da146c291051a 0x6940c34291873a 0x234e257878691a3) (w 0x225a46ac2d705d5 0x14bc24448978c42 0x1a06340869691af 0x1a5e30d86251039)) (q (w 0x236631386250fa5 0x1bda46dc5df1155 0x94c1f486c30e2e 0x237e104831091bb) (w 0xbca470c3bb0035 0xd6c18748e383b6 0x94c34286c491cb 0x239e104830a8d8b))))) (q (q (q (q (w 0x2232474c35b0715 0x1cac34948eb8a5e 0x35406b87d28d27 0xc6c3e748cf919e) (w 0xc5c3db48ed8f6a 0x1dfa476c8ed0642 0xf62477c77b0636 0x1a62478c3d70816)) (q (w 0x9dc13246998d0a 0x1eb4405801a91e7 0x1f1418d87f29017 0xc6c19287f691eb) (w 0x1284259882c91ef 0x23ee1dd848c91f3 0x99247ec5a30ed5 0xe44470436f86de))) (q (q (w 0x7040e1824091c3 0x24062e4864091ff 0x1222481c45f08e1 0x18dc32749058a3a) (w 0x242630b8470920f 0x1552361c6c304a5 0x1542485c1ad0a46 0x834121490d8986)) (q (w 0x82c188490f8b62 0x244e43984809223 0x42c3d087ff1121 0x1ff43cf8890922b) (w 0x70c188879a9123 0x434081801a922f 0xbb248cc80f0ff6 0x13dc148491b839a)))) (q (q (q (w 0x247e040813c923b 0xbf2490c2c50719 0x734173492386c6 0x249e0698144924b) (w 0x19e2494c61705d1 0x1c35f892b8e56 0x1c49586f2925b 0x8c111492b87d2)) (q (w 0x19d433b88ca925f 0xb5c1734677800e 0x24ce39586f29263 0xe2a49ac50508fd) (w 0x13a4263493786c6 0x185417e4939829e 0x24f616b82fc9277 0x24fe1a9835904c9))) (q (q (w 0x15b24a0c0330831 0x1a143414943839a 0x11b430985688d07 0x251630d87748d0b) (w 0x16944a3c1cd0441 0x252e1b1893c9293 0x14fa4a6c4d308dd 0xddc32c494f8342)) (q (w 0x254e162838a92a3 0x15024aac5270915 0x19e400349578896 0x185c23746798cf6) (w 0x684096467b85d6 0x256e0a6818892b3 0x120a4aec45f1269 0x3ac093495f81ea)))))) (q (q (q (q (q (w 0x258e103826492c3 0xba2496c92d04a5 0x1afc12949658c22 0x1bce37983e88d7f) (w 0xd461aa835104c9 0x14a41aac14f098d 0x25a6269847292cf 0xa0a4b5c2c51291)) (q (w 0x22c0b7496d811a 0x25c60a6833c92df 0x193a4b9c319061d 0x25de49189758c22) (w 0x1a4bcc4d108d9 0x2122338c6730ce2 0x19ce30e8897039a 0x14fa4bdc5a51091))) (q (q (w 0x3ac242497d89a6 0x26061bb865e92ff 0x6f4175498389fa 0x14a432f49858372) (w 0x262616b8300930f 0xc024c5c6010a81 0x120a4c6c4830c2e 0x3d44c6498f8c2e)) (q (w 0x264630d881e931b 0x5aa4c9c631061d 0xb3405a49958296 0x1cb434d4997811a) (w 0x26660a580c68d37 0x1cc057499b81a2 0x1f2c4b58848933b 0x225c0f5861b0c3a)))) (q (q (q (w 0xb0c3aa499f8416 0x268e22f894c9343 0x229a4d2c95d10cd 0xd6c17e49a78756) (w 0x1fe416b81eb1353 0x197c27e89a69357 0x20bc4d2882f1356 0x186c30f881f0772)) (q (w 0x16241d58897133e 0xfa44528710933f 0x26724d2c511114b 0xa84051499d8116) (w 0x26ae0428144934f 0xe324d6c4b3064a 0x26a432f49af8586 0x26c6164838c9353))) (q (q (w 0x23aa4d9c1091165 0x112c2a149b58946 0x26e62598634936f 0xc3a4ddc5e70c95) (w 0xc7c4dc49bd8212 0x270616b8924937f 0x195a4e1c5230cad 0x117c4af49c58a36)) (q (w 0x272628e854e938f 0x120a4e5c61f1041 0x6944d649cd88be 0x273e18f89bc935b) (w 0xbac4e8c6150ad5 0x120c309857e93a7 0x286050818a93ab 0x192a4ebc09b0165))))) (q (q (q (q (w 0x2340b749d98bbe 0x27762f8826493b7 0x12324efc513090d 0x148c32d49e1822e) (w 0x27962ac858093c7 0x14e02880530621 0x23724f3c4330bf5 0x160a4f4c5e90bd6)) (q (w 0xa7c10a49eb8c26 0x130e261815293db 0xc44187805313d9 0x15fa4f6c111091a) (w 0x11542ab49ef8c1a 0x15524f9c4f113e3 0x44448b49f58a3a 0x155a4f6c9ed122f))) (q (q (w 0x1ec49349f789e6 0x50c013813e93f3 0x27f61d5859093f7 0x120a4ffc20f0619) (w 0x124c24549eb93d6 0x280e0a6816a9403 0x23ca502c5df102d 0x12c2c842998532)) (q (w 0x1a0e34180068097 0xc42479c51b0911 0x8441884a078092 0x282e04d818c9413) (w 0xdba506c0990165 0xa8c186436f86ea 0xc3c14f8310941f 0x28461de83d8853f)))) (q (q (q (w 0xc2a509c51b0915 0x194450ac1eb06b6 0x28662ef8604942f 0xc3250dc5dd0cbd) (w 0xa840c64a1d86b6 0xc3a50fc3730616 0x15642c14a2186de 0xb1e16387369447)) (q (w 0x245a512c09d0875 0xd6c32d491785ea 0x1b72514c2ff144f 0x24ce1cd83e91266) (w 0x28ae13283710cb5 0x269a43ec43910f9 0x171c2fb49a7809a 0xf061c883c08bef))) (q (q (w 0xea22fcc5c70bf1 0x126444943a9871e 0x84e0e182129127 0x85210bc1c3042d) (w 0x171c2fd42158386 0x17662e285d88bf7 0x175a2edc5c50bb5 0x7040f345d78b8a)) (q (w 0x7a60e081e883cf 0xc1a0f2c1c103c9 0x186c33943078386 0x28b618b89b28ce7) (w 0x279a0e0c1c10531 0x16f42e842998b8e 0x8060dd82008ba3 0x80a0fec1bb03f9))))))) (q (q (q (q (q (q (w 0x6ec0ff42038376 0x6f60de82e083ff 0x156a170c5bf0bd9 0x6e40eb455b8b82) (w 0x7660dc81d883af 0x243a2f6c11b118d 0x1ecc48c48c780e2 0x24660d8899c921f)) (q (w 0x27b24cec5bf13d1 0x6e443d49e785ea 0x19fe33f800690f7 0x1a33ac675000d) (w 0x1aec12940078cfa 0x1aee35e82528cfb 0x6f2129c6c104a5 0x1b240de46bd8d8e))) (q (q (w 0x6f636581bc8d83 0xfa2363c6ef07d1 0x1bd41f446c98de2 0x1bbe37b83e88d97) (w 0x11a21f4c6f907d1 0x1c7c2ad44698e0a 0x1bd638e855a8de3 0x18ea2adc71b0ab5)) (q (w 0x1cd431d46f78e62 0x18ee399863a8df3 0x1b92357c72d0d5d 0x1cb433e46e58e5a) (w 0x1b1e39686c68cfb 0x1a9a2adc72d0ab5 0x1cbc36646a78e5e 0x19d639786748d9b)))) (q (q (q (w 0x1b2235dc72f0d75 0x1cac35446c98e5e 0x1ace39586b28d53 0x1ba236ec72b0db9) (w 0x1cac35e46e98e56 0x1b7e39386de8d7b 0x94a003c727000d 0x1c9c36542538e4e)) (q (w 0x1a2e38b868a8d97 0x1b82350c7170d41 0x1c5c37546e18e2e 0x1c0638b87008dd7) (w 0x1c52382c7170e19 0x1c5c33f470d8e2e 0x1bbe38b86ee8cff 0x1ab236bc6d90dad))) (q (q (w 0x1b6435146ad8db2 0x1ae636c86b88d47 0x1b4a346c6d90d19 0x202400d46d38db2) (w 0xfc61f8801a8db3 0x6a1c7c38f0035 0xe4400d4715900e 0xfb61f6801a8723)) (q (w 0x6a1fbc3f70035 0x200c00d47178f72 0x1c763fe801a8e37 0x6a38fc80d0035) (w 0x1ffc00d4727901e 0x1cb63f3801a8e57 0x6a397c8050035 0x200400d47318ec6))))) (q (q (q (q (w 0x1cd63e8801a8e67 0x6a3a1c7430035 0x641fd401b8f02 0x1d8e3ce83fa8033) (w 0xfea007c00f07f5 0x1eac3b14015802a 0x1b663d586d887f7 0x1bc238ac7a90e29)) (q (w 0x6fc37a46f1837e 0x6fe0df855a8deb 0x1c6a2adc7950e2d 0x1e7c38e47178f4a) (w 0x1c763d8871e8e37 0x1caa38fc7b30e4d 0x1e6c39647278f42 0x1cb63d3872e8e57))) (q (q (w 0x1cca397c75b0e61 0x1e6439a47318f46 0x1cd639d87428e67 0xbaa00dc7790035) (w 0x7344e9473b8c2a 0x15be0e6856e8e87 0x24b23b1c3490f21 0x72c3c0c2db05b2)) (q (w 0x202a3cec2ed05d2 0x216400780150032 0x434081838e8f73 0x1f461a4838c871f) (w 0x1f9e2ef8a1713c9 0x231c120827703d1 0x1f6a3fec20d0b62 0xb241c547ff8bbe)))) (q (q (q (w 0xe3c1c883d69003 0x1f621c7c103021a 0x168c42548038b46 0x201e2d187ee900b) (w 0x2052404c5a31091 0x40c2ad480d8b46 0x82c2c6480f821a 0x274e31c88c8918f)) (q (w 0x24aa4f4c52f0cb5 0x150a4f6c46308c2 0x27b42374a17888a 0x28be096805f00b2) (w 0x24b2518c90905d1 0x1812496c1ef03ea 0x3b433c4a338bba 0x241e2808906946b))) (q (q (w 0x28de21f844507d1 0x28e651b86370c95 0x279251dc5cb0c05 0x1a5407f4a3d83e6) (w 0xbec1124a3f800e 0x16fc3024a418256 0x6e41104a438b7a 0x149c49c41b98376)) (q (w 0x52c08a80c68377 0x134c51740c7819e 0x29161dc85929273 0x291e37787230ba1) (w 0x159c0f889ed08d9 0x29261138225039e 0x1a0a525c0ed024d 0x292c096805f00b2)))))) (q (q (q (q (q (w 0x293e16f82fe949b 0x16944234a5181da 0x132c2364a538b52 0x295e280853e94ab) (w 0x80c1104a598996 0x13244804a5b8ac6 0x297e30b82fe94bb 0x1774530c52f0cbd)) (q (w 0xd3c12986ce94c7 0x285e2688a168d9f 0x160a52bc4cd14ad 0xed443c4a6583e6) (w 0x14b429387b894cf 0x15642ef857e94d3 0x29b621f854294d7 0x24e650b84d31272))) (q (q (w 0xbf2537c5670c15 0x134446e4a718c22 0x193c29e85e50c72 0xc02539c9070ca2) (w 0x5438f4a7583e2 0x2d253bc861001e 0x283253cc08b00ee 0x114405a4a0d80d6)) (q (w 0x29ee0458077001e 0x29f62de85bf0c05 0x123a51ac0f11469 0xb74361448f8236) (w 0x157c110861903da 0x164236867f0ace 0x292423084bf00be 0x14fc2a1843f146e)))) (q (q (q (w 0x29262e68a170372 0xfa430484270a81 0x28ba53fca43146e 0x28be0dc8543087e) (w 0x8842b585590405 0x16412385cd0392 0x1ae4369812d069e 0xb8c51784cb14fe)) (q (w 0x6e45218939142e 0x19745248a329273 0x219c53f852f0996 0x24e41b18a4b149a) (w 0xe2c50b835b065e 0x6e442481a1071a 0xb14337881f1486 0x6e652986270a6a))) (q (q (w 0x122249cc2dd0c31 0x18b40dc4a2f8a5a 0x19320dcc627105e 0x1932519c2870512) (w 0x28ca524c5c30b7e 0x292e143828514e2 0x121a526c6c70df5 0x12542454a718772)) (q (w 0x2a061bb865a94ff 0x160a541c5c10ad5 0x10c2c14a858c2a 0xa2414289e4950f) (w 0x2a2e02f812c9513 0x27b2546c5590ad5 0x2a3e2378473072a 0x108c548c4270afd))))) (q (q (q (q (w 0x2a5637183989527 0x219a543c041150d 0x15642b44a978a5e 0x170c2df864a9533) (w 0xd7c31c864e9537 0x2a7e2048568953b 0x162a550c62d103d 0x15645434aa38772)) (q (w 0x1504210864a954b 0x16f45414aa78a0e 0x2aa62b086189507 0x11ba555c52f0ff5) (w 0x5438b4aad817a 0x196a557c00f0032 0x17c1134ab18cde 0x125445f4ab3839e))) (q (q (w 0x2a863138aa0956b 0x122255bc11d0625 0x100c3424ab989fa 0xeac55c4abb87fe) (w 0x193a55ec0eb1573 0x17042b44abf8a0e 0x18e43264ac18b7a 0x2b160f583129587)) (q (w 0x1b0a563c0190721 0xe2a564c2af0572 0x543934acb86ca 0x2b364158019001e) (w 0x123236ac6d506d5 0x1ee2567c3bb023e 0x29c2568c4fb09d2 0xeac2444ad3892a)))) (q (q (q (w 0x2b5e1dc83d895ab 0x2b6628385010ddd 0x2b6e28385010de5 0x29da52ac46114a9) (w 0x208253bc8610032 0x17743284add8a5e 0x2b8608e88b295bf 0x2b1a223c4470a85)) (q (w 0xf6a563c3b50776 0x1222571c4570742 0x14b42434ae58772 0x11441ec4ae7876a) (w 0x23c41d483d695d3 0x22161b1888495d7 0x16442c582a30425 0x2bb629384868427))) (q (q (w 0x6e2571c07715c5 0xac1e841b98c42 0xea41e84aef87b2 0x2bce27d816e95e3) (w 0x195c57ac2a70bf1 0x115c1e94af78cb6 0x122257cc0770742 0x27fa57dc3bb023e)) (q (w 0x26405649ff86e6 0x2bfe21785fa95fb 0x8fa580ca890715 0x2a4c2a04b03838a) (w 0x2c1602283b09527 0x2c1e1cd86e10e45 0x2c261b081f705f9 0x28d4585c1fb0601)))))))) (q (q (q (q (q (q (q (w 0x2c3636186bf0cfe 0x2c3e210841d0afd 0xafc1c64a939526 0x2c4e29284869623) (w 0x25f258ac39708e5 0x3ac1854b178336 0x148422785549633 0x61c15280a29637)) (q (w 0xfcc28b8b1d8312 0x10c621883c0963f 0x2c8603d80d90289 0x2c8e24e810b1181) (w 0x122a025c0490095 0x168c3e04b258222 0x2ca6088848c964f 0x50a595c44b0c15))) (q (q (w 0x19c0d58b2d820e 0x2cbe2ef865080cf 0x512598c4fd091d 0xe6a599c13f008e) (w 0x237259ac6710db6 0x193c21285e70c72 0x156a59bc47f0ca2 0x163259cc0c901a6)) (q (w 0x4ea4cfc58b133e 0x283a59dc0d300e6 0x4642ad4a0f854e 0x33c2ad4b3d8226) (w 0x2d060278214967f 0x192a5a1c1eb0615 0xa5c10a4b458bca 0x2d262768640968f)))) (q (q (q (w 0x2d2e2ac85970ad5 0x5a259fc0df167d 0x11ba0bac17502fa 0x249a0bec4b9097a) (w 0x65c09344bd80f2 0x2d360d08126924f 0x2c5a5a7c2d70c31 0xaa40c64b518a0a)) (q (w 0xe8c23b4b538cba 0x94c37b4b5581c2 0x2d6622d854e96af 0x6b45adc4af0aa1) (w 0x2d7e075848296bb 0x2d862f783b70b15 0x23aa49cc3331271 0x113c2a74b638942))) (q (q (w 0x8a42c64b658a32 0x2da6042814096cf 0x2bc25b5c5230cb9 0x9409e4af195de) (w 0x4f25b6c0d302de 0xed42464b6f80f6 0x2dce0d5891e96e3 0x4ea5bac49b1181)) (q (w 0x196a5bbc1ab00fe 0xb0c1c54b798cc2 0xee42d788f096f7 0x2dfe2ee857e96fb) (w 0x15525c0c3630c99 0x127c2464b83835e 0x15425c2c591009e 0x17bc32b4b878366))))) (q (q (q (q (w 0x18740258aea9713 0x242d783bd0c3e 0x2e360d485509717 0x2e3e16b836305fd) (w 0x255a5c8c0f505fd 0x6641c54b93833e 0x2e5e037813c972b 0x2e6628e8499091d)) (q (w 0x153a262c4c51219 0x184096490d88aa 0x176e14085da9737 0x153a5cec195024d) (w 0xd8c1c34b9f8a42 0x2e8e0d4854e9743 0x3d45c74ba589e6 0x2e0e2918b82974f))) (q (q (w 0x17745d4c2c50c11 0xee45c282129757 0x3ac17f4b858b5e 0x2ebe0cd87d0975b) (w 0x162a5d8c19b0711 0xd6c1894bb3877a 0x2ede0d18800976b 0x50a5dcc20b0481)) (q (w 0x2ef60868bbb80de 0xd6c5dfc2c5070d 0x2f0e1bb83129783 0x24425e2c1a30719) (w 0x17744c04bc78636 0x2f2e1bb830c9793 0x4fa5e6c0851139 0xcc0a04bcf835a)))) (q (q (q (w 0x2140a1402b8056 0xe1a5e9c4af17a3 0x1acc1014bd58672 0x2f66443830097af) (w 0x5400780190e35 0xdc44b84bdb9036 0x324069871a97bb 0xa7614e85fa97bf)) (q (w 0x11d601984750751 0x2f8620484b907d1 0x15fc2c1828f03f9 0x2f9618e88b097c7) (w 0x1cba512c4511449 0x1dc400780150032 0x2fa60e685d097cf 0x2fae22784550029))) (q (q (w 0x2fb607a888705fd 0x8f219dc33b04c9 0x8f2012c02f004a 0xba2017c031004e) (w 0x20409d47818f02 0xb6c011867697df 0x19de17482ed05ae 0x75a5f8c5ad1171)) (q (w 0x19fc35480f914ea 0x1be25f9c6c30d7e 0xd1c5ab4bf5897e 0x15ec30c84bf05d2) (w 0x12fe43889cd08be 0x15ee15484390bf1 0x3e418080450905 0x2fde20e83b296af)))))) (q (q (q (q (q (w 0x244e1b185051225 0xc325fcc6ef0c75 0x47c46f4bfb8416 0x2ff608e831091bf) (w 0x12023d7c6270f5d 0x12425ffc65f09fa 0x300e27e8c01823a 0x26e2461c8c30901)) (q (w 0xc845bb49b98b6e 0x301e24c848a980b 0x1e5a604c4990911 0x11ba3cbc7af130a) (w 0xcfc48047af8992 0x105c14085d89203 0x19040b786230bb3 0x26ae25789aa930b))) (q (q (w 0x275a605c0850275 0x21409e49d78596 0x303e20084dc981b 0x2a9c20e860f1269) (w 0x304e21e85409823 0xf5a60ac1a10719 0x41445f4c178756 0x306e25088be9833)) (q (w 0x176a60ec1a51819 0x104c23a4417882e 0x176e2508c1888eb 0x2792511c5991445) (w 0x16645524c198b32 0x2df624f8b7c983f 0x2f825b2c49916c9 0x16b445d4be18b7a)))) (q (q (q (w 0x29ae2cb8a6a9177 0x1ff2610c5991519 0x16f452347fd8012 0x2fa61378be8948f) (w 0xb4e169825505a9 0x1ff216ac59b1479 0x100455d47fd80e2 0xf5c0198aea947b)) (q (w 0x16842d388408067 0x1f2404187529577 0x30960e688d49847 0x309e26584d107d1) (w 0x5ba4a1c5591285 0x30a632085d98bb2 0xbaa615c6f10c31 0x1641114c2d83aa))) (q (q (w 0x1e5c59a4c2f83ea 0x30c63318656966b 0x155a619c4150c81 0x26ec3c04c3588b6) (w 0xbb417481d30c22 0xcc417e49bb8f2e 0x24ec2c04c37865e 0x4a249dc289050e)) (q (w 0x21145574c3981ea 0x1fe45168866955f 0x120261dc7e30eea 0x8241204c3d81de) (w 0x240744c3f80da 0xeb44954c418022 0x1e5c438847f01de 0x1b24388850e9257))))) (q (q (q (q (w 0x15a2622c85f1887 0x6940a94c478b96 0xc020c7c18d031e 0x302a624c0f705be) (w 0x9a40ec4c4b8642 0x414065813e989b 0x314607a8bd8989f 0x197a629c5f10b1d)) (q (w 0x171c4ee4c558be2 0x198432b49dd8b26 0xa14147860898af 0x2d163078b4498b3) (w 0x316e227851f0aa5 0x180c304826d148d 0x19e402c81d698bb 0x2c4262fc7970d52))) (q (q (w 0xde40504b11833a 0xa9413f833a8143 0x624468816902d6 0xbf402080fc84ff) (w 0x45424542a585fe 0x2372630c51d0677 0x15b42b584070b9a 0xee44ef4c638f2e)) (q (w 0x18dc284864a98cb 0x31a6441864c98cf 0x153a635c6ed0765 0x142c46e4c6d8f5e) (w 0xba2637c7970a12 0x114c0074c7185b2 0x198c5404c7388b2 0x1504200853e98eb)))) (q (q (q (w 0x26763cb899c98ef 0x1e72539c79714e5 0x1e5c496479d8f2e 0x19c63cb8670925b) (w 0x19d2003c797000d 0x1e5c4f646758f2e 0x1a0e3cb868293db 0x19fa33cc7970cf1)) (q (w 0x1e5c361467f8f2e 0x1b163cb86c48d87 0x19f235fc7970d7d 0x1e5c35d467d8f2e) (w 0x94e3cb82528d77 0x28fa547c797151d 0x1e5c46e4a3f8f2e 0x2b263cb8ac891bb))) (q (q (w 0x28d2367c7970d9d 0x1e5c5864a358f2e 0x2cde3cb8b36961b 0x19da25fc797097d) (w 0x1e5c3c046778f2e 0x1e5e3cb8bf28f03 0x90a5f9c0c91015 0x202a63cc06d0412)) (q (w 0x7fa63dc0c901a6 0x1fe263ec67f0d6e 0x1c2a63fc7750636 0x18a44124c818d96) (w 0x32162d58aa29907 0x1632643c67f0d85 0x1fba644c20b0b5a 0x19c43434c8b839a))))))) (q (q (q (q (q (q (w 0x734646c0650d0f 0x1aaa647c2eb185a 0x7c648c1d70cfe 0x323e1758c8f043e) (w 0x324e35f86b303f9 0x2fe264ac50b0ca1 0x2fe630c8a8f0976 0x325e27f84cb0a7d)) (q (w 0x1bdc64cc5050ca1 0x5439846f78c32 0x326e41c8019001e 0x2f9a64ec68307d1) (w 0x2b2264fc4fb09d2 0x32861c4838d06ba 0xc04651c6150b01 0x329e08b848a994b))) (q (q (w 0xbaa619c4131865 0x16c42c64ca9839a 0x258e0e189629957 0x232a14fc317053d) (w 0x9a43c048cb8cea 0x4b417680f3003e 0x94c36a4cad824e 0x1b56250891e84a7)) (q (w 0x247e28184ff0de5 0xe8c06d84ab08ed 0x11dc01383d2995f 0xb5c5c84cb18746) (w 0x32ce10585929723 0x1714264864110b9 0x171c11b8b66996b 0x2d9e2e38bb2846f)))) (q (q (q (w 0xeca5d9c0d50ee1 0x51265bc6f30dd2 0x1b6265cc1430182 0x24f265dc103021a) (w 0x3e464e4cbd83e6 0x33060e6867a997f 0x190431184c9155e 0x17141fc83f507de)) (q (w 0x2936526844c87df 0x319c282850b0806 0x177c50c88c30c12 0x2b542c24aaf8b76) (w 0x330e2e38b6a95ab 0x892662c0cd0db1 0xfbc3ef4cc783e6 0x17145a486271036))) (q (q (w 0xc345a0830e87df 0x2d2632483029683 0x163a664c0db0289 0x1a0c6354ccb8756) (w 0xc4c1d5897e98d7 0x3336312885c92ff 0x333e180861712bd 0x82c1d5898d0fe9)) (q (w 0x20ac2c6858b03d6 0x16324c6c5c71546 0x119c30c4cd183d6 0x3356069813a99a7) (w 0x120265dccbb061d 0x36436c4cd781ee 0x16c41674cd98196 0x50266dc25f04b2))))) (q (q (q (q (w 0x50a66ec105019a 0x171c4c14cdf8222 0x34c06483909307 0xb3a670c1b1027a) (w 0x120a671c25f04b2 0x107c64e4ce59196 0x82c49b87f499cf 0x171c67182ad0b1a)) (q (w 0x2184474865e99d3 0x23a62e382ad19d2 0x1f7c07580d51809 0x7ac3fa893d0606) (w 0x197c2c6835b06ee 0x2a8c4154c058b8e 0x1dc460288610a0a 0x66c0d087510f1a))) (q (q (w 0x338c2e388e90346 0x231a474c83919b6 0x336c2c648c78b8e 0x7ac4bb4ce98b8e) (w 0x23a4430836319d2 0x336c67188c70fea 0x2ece5d9878c91d3 0x66c0d087df05e6)) (q (w 0xe1c1c5893d067e 0x16341ad81eb0456 0x1fd4474865f046e 0x171c41c8cdb118e) (w 0x217211bcce3055a 0x8de11b85c71862 0x30c1c880df02a5 0x3ac17981890b16)))) (q (q (q (w 0xe2c181833f0322 0x21841bd83631742 0x8341158229046e 0x97c3d585c703d6) (w 0x338c15683f904c6 0x297c4af423785ea 0x8dc2c648e981ea 0x334449e42378b8e)) (q (w 0x197c4304a5f8b8e 0x33462e3835b06c6 0x334411b8a5f0fbd 0x336c463423799b6) (w 0x8de67182370fea 0x318c358826f0d75 0x179c306863703fe 0x194446480410bca))) (q (q (w 0x25dc4428ba1153a 0x15cc15685bb06c6 0x165411b84fd0432 0x297e67185ad108a) (w 0x2182659c5c71965 0x9642c789dd14be 0x1fd413187ab0b8e 0x162a4eecce31966)) (q (w 0x338c2e389dd045e 0x50406d8cc493bb 0x229c075881b0956 0x13f44c6877117b2) (w 0x8ac116882b0756 0x8dc1dc83bd03d6 0x277466d88c70fea 0x171c66d858d19c6)))))) (q (q (q (q (q (w 0x2776084889c846f 0x237252fc085095e 0x100c13a8b0f1612 0x2b0c308860d0c6e) (w 0x177c4408a190c12 0x213c15685bb0b3a 0xab45d08363046e 0x15fc23e8aae961f)) (q (w 0x177c44086510c1a 0x8dc42782ad0b3a 0xc6c084830a97b3 0x16741568aae998b) (w 0x2172557c237109e 0x10f43054cdb8c46 0x307c4f64ce9855a 0x1dc40d081271526))) (q (q (w 0x16ec24c84a11072 0x8dc42785590b32 0x1dc4475886099d7 0x2a4c1bf81a1157e) (w 0x2792676c237109e 0x23744f685e303f2 0x22020fcc4610b76 0x1c1c430867d06ca)) (q (w 0x33b441c84db0cc6 0x10243208ceb03f2 0x11cc30784610992 0x15b42b481d508e2) (w 0x15642cc85c50b76 0xd2419f8237109e 0x206c42e8341068e 0x20c1ed41f9999a)))) (q (q (q (w 0x96424c82d108b6 0x132c33d4ced84be 0x159c2f085e318c6 0xf6c21e8ce91156) (w 0x97c12c82d10106 0x15642cc82ad0b76 0x33a61c98237109e 0x132c3fa836111b9)) (q (w 0x3ac237835b0626 0x49c675838b1526 0x33a425087710342 0xe5c1ca8ced1072) (w 0x333440d81f90726 0xab42dd83470682 0x336c42285590b32 0x2182675c237109e))) (q (q (w 0x33be1b18ced94c2 0x6843b88cc50fea 0x197a678c35b0b8e 0x1fd2679c5c70a36) (w 0x33cc4308ba1156e 0xe341ad8cf11072 0x33ae1568ceb070e 0xd6c1bf89610625)) (q (w 0x324a678c3630fea 0x286407989e50b9a 0xe340ce8aaf0bbe 0x1fd4662877119e2) (w 0x16ec1af836306ca 0x213c2cc8219055a 0x197a678c35b046e 0x33c44308cf58a46))))) (q (q (q (q (w 0x2f6267bc5c706b6 0x198c43082d1014a 0x1e3442e84f50c82 0x33dc1c3833f0692) (w 0xab42e2825f04b2 0x33e6616867899ef 0x3dc16b8b090d7e 0x33145ff87f5183e)) (q (w 0x8dc42785bb0b8e 0x3dc67c4bff88be 0x2c2417f8b570d7e 0x2ffc1bb87f505ae) (w 0x2f6440d886108be 0xd1c1a08ccd0ee2 0xe2c1c381a10346 0x8dc42782ad0b76))) (q (q (w 0x11c267cccf71072 0x117c5ff84b519d2 0xd1c1a08ccd1036 0x33c443088390c5e) (w 0x20ac67b8cf906b6 0x2ffe6758cdb108a 0x6843fa8cc50ee1 0xd6c5ff838d10ee)) (q (w 0x20ac67b883919f2 0xab466d884519d6 0x4040ef86d897ff 0x33c618a830c99d7) (w 0xc0a67bc62b1089 0x189c42e4cfb88fa 0x2ffc67fc7df19fb 0x171c1ad8cee97ff)))) (q (q (q (w 0x9bc13a856a99df 0x354085813a9a03 0x171c4e24d038642 0x341630d885c938b) (w 0x2ffe5ff8d0790b2 0x34261a083470d89 0x4241884d0b984e 0x166c0f989469a1b)) (q (w 0x344604083d89a1f 0x344e16c82db1259 0x248a68ac11d0911 0x206a542c1f3150a) (w 0x344268bc3931206 0x3ac1894d118942 0x18a68dc35b1a33 0x3e44f546878d0e))) (q (q (w 0x2ffc16749eb875e 0xe2a5ffc25f04b2 0x8641674d1d8342 0x348612f82591a3f) (w 0x2ddc67c80d50fbd 0x195c29781831056 0x96416882390b8e 0x1e340d0877104be)) (q (w 0x16d4422838b0336 0xd6c69087c717fe 0x66c5d94183855a 0x171c0c186588caf) (w 0x2ece27f882a8307 0x216267cc0c90db1 0x34843e381830b6e 0xab41c5418397fe))))))))) (q (q (q (q (q (q (q (q (w 0x19c25e86d89a43 0x4045bb4d239972 0x19544684d258192 0x2bc09d815f030a) (w 0x19ba0c2c099020e 0x18cc0b481670c7e 0x22c0698b7702f2 0x34940c286d91232)) (q (w 0x1dc43c68d23079e 0x14d40c881a10336 0x59c0bc8b768c67 0xcfc48c808b01a6) (w 0xf3c0c2838d0db2 0x18cc1568d231a4a 0x6c4167823b0472 0x97c5ff818305a2))) (q (q (w 0x2874690418584b2 0xb3c11d82390c66 0x60c12c825f05a2 0x21fc415463f97fe) (w 0x1dc431f87f519de 0x8e43198d21030a 0x97c16882cf0476 0x6165ff818304b2)) (q (w 0x1f4431fc6270fbd 0x6143c685b70cde 0xb3c11d82390c66 0x96429a818305a2) (w 0x60e5ff82ad04be 0x60c41c866310b9 0x171c1ad8b6a830b 0x20e40c289c28477)))) (q (q (q (w 0x338a0c1c5c70306 0x21620c2cbff0b6e 0x2184319c185161e 0x6843b849c38306) (w 0x2c3e24c84a11072 0x2ffc671823917f9 0x2c624e1c9c30fea 0x8e45ec8aaf06b6)) (q (w 0x96416882cf014a 0x61442c8bff04be 0x270c415818310c2 0x29431987f4814b) (w 0x25da052c18310c2 0x7cc1b18a8519f6 0x12411682148307 0x8b63628728830b))) (q (q (w 0x8a611782290ae1 0x20aa11cccdb1089 0xe4c24c86339206 0x8bc1ec47299036) (w 0x96416882cf08b6 0x288c1d5825f030a 0x2940f58237109e 0x171468b82289387)) (q (w 0x9641678ccd014a 0x8a624c882b04be 0x97c12c822f059d 0x1ca41ea4aaf814a) (w 0xeac55782d108b6 0x96411488451446 0x97c052818503d6 0x20e46668237109e))))) (q (q (q (q (w 0x8a44e188388453 0x7e431942298472 0x336c4228ccd1036 0xb462f188dc83f3) (w 0x2c3c5d946338b76 0x18cc26585430a7a 0xe5467483d5087a 0x34041a081f90726)) (q (w 0x156440d825f030a 0x288c1d589e5084a 0x213c42282290b32 0x336c05281eb046e) (w 0x26f43fa4185999a 0x6841ad877110ee 0xab40c2838d070e 0x8bc052822b0452))) (q (q (w 0x7ac15689470f8e 0x336c4228599014a 0x29667f8237109e 0x341a0c2c1a10cad) (w 0xa2c46e40a5814a 0x8a61b1865083f3 0x2372115c3971255 0x7ac4a5422f8582)) (q (w 0x171c463858d0fea 0x17342e588dc846f 0x1ca651a86be8caf 0x26f605b80990db1) (w 0x270e0e482b9044d 0x16405989bd0d05 0x26f6052805700be 0x4a2557c1131335)))) (q (q (q (w 0xe5c2b64b0f81de 0xebc51141cf839e 0x142c1f44b1983ea 0x2dde1af8ac296d7) (w 0x7bc22686fd0d76 0x29ac60c85cd083a 0x22ac2018623108a 0x16a42dd85df1432)) (q (w 0x1f1c1628d0510b2 0x27325d9c771033a 0x26f40798225008a 0x16ec37983e90cf2) (w 0x172c51e860a97b3 0x1435e861897fb 0x89c10181cd0ac2 0x88235ec6b3044a))) (q (q (w 0x16410184710ace 0x1af635984610d7a 0x1af45ffc6251035 0x1afc46e86371192) (w 0x17342e585e70bca 0xb142dd860b0c12 0x21642d48771153a 0xa3c36246bd9a0a)) (q (w 0x18dc4e182250c96 0x1bf438186c9137a 0x29453c85bb089a 0x116c0c881950f1a) (w 0x2a740ce87511072 0x272624c89c88dfb 0x2d1620e8b4508fd 0x2d1437e8a3d17fd)))))) (q (q (q (q (q (w 0x341442c85a90d7a 0x116c4e4882b058a 0x1e3427a819d0ea2 0x20e40c88771032a) (w 0x2f644de8b0e8d7b 0x206c5fe85bb07d2 0x142c284854f094a 0x211455986bd09fa)) (q (w 0x2ecc4e4882b0c46 0x16a4052845b14f2 0x1f1c1628d0510b2 0x13d40ce87510322) (w 0x20e43b881950f1a 0x25240f5830c8d7b 0x55431386cf065a 0x1f1c1628d050b76))) (q (q (w 0x1bf41a387de8dfb 0xd243c646fd8c4e 0x189c42287df0dfa 0xd8c1b287f50c46) (w 0xe341c5832f06b6 0x21743e382c50d7a 0x107c2f286088d7b 0x150c3628a368dfb)) (q (w 0x9d465a835f06ca 0x19b41c58a59067e 0x190c2dd81a1071a 0x2ece68287710a6a) (w 0x2f6635f81f10cf1 0x1f1c35e82c51765 0x2ecc666881a9767 0x29e44de812c9767)))) (q (q (q (w 0x25f451b878d034e 0x2942dd81a114b2 0x182c2258751087a 0x341442c85a90ee2) (w 0x6e43a187de937b 0x14144158c85108a 0x171c50c884f137a 0x341442c85a90ee2)) (q (w 0x2ecc42e8bff058a 0x182a35ec7c70d7a 0x2f0466149bd858a 0x1f1c33183ef067e) (w 0x33d21f7c6bd10c2 0x3d43fa8bb386ee 0x21725e0c5c710e2 0x197a1f7c83907de))) (q (q (w 0x1af443085c706b6 0x132c0fc4ce389fa 0x1f7c40d83471292 0x188c3138625108a) (w 0xe3463b843f065e 0x16ec0d0853f0a82 0x33a61f787c70ee2 0x171c67ac66f0cb1)) (q (w 0xfbc29a86bd10c2 0x1af6674835b1a0a 0x33a607780f30d05 0xfbc3b886bd1a39) (w 0xfbc3b88d1d19c6 0x231a1f7c7c7058a 0x338e42786bd8b62 0xfbc3048cfb8bbe))))) (q (q (q (q (w 0x213c1d58cb29a0f 0x276468bc47f1967 0x348e1f7863708ca 0x338a526c5bb1499) (w 0x2934692c4031432 0xfbc0ce8d07168a 0xd8c3fa87711a46 0x172c6448844949b)) (q (w 0x177c2f288dd109e 0x171c305860904ea 0x18fa693c3ef0b76 0x349446e4d29868e) (w 0xe346938b451a52 0xfbc2dd8d23149a 0xd8c3fa835f06ca 0x1674463884e949b))) (q (q (w 0x1fd45268d238b2a 0xfbc682885906c6 0x8ee331823a949b 0x293641c8a4d10c2) (w 0x21cc3fa85df1a2d 0x1dc41f78bed0ca2 0x18945e0881a9a4b 0x29346928bc190c2)) (q (w 0x293642e87711072 0x1d4045845b0169 0x1d440a580990db2 0x6740c4818d0f1a) (w 0xfbc0528191032a 0x1d63b8851d023a 0x33bc3fa835b156d 0x306420185d09a4b)))) (q (q (q (w 0x82c42785df1432 0x1c946838d2503d6 0x1d41c68d290d8a 0xd9442e83ef0b76) (w 0x1fd4679886106be 0x341442c835b19de 0x3414691885880eb 0x1fd403a8cf387de)) (q (w 0x1474603407599de 0x179c35f4d25823a 0xbfc6168651146a 0xd0416b884510c2) (w 0x14743ef86231862 0x171c1c38d290c4e 0x34943fa87710b76 0x132419f86409a4b))) (q (q (w 0x34ae23782e91a4f 0x293441580751a49 0x1602526c85d1072 0x230c30680f31926) (w 0x338c461c5df13b2 0xfbc10c85bb06be 0x1fd467982f50ee2 0x338e11d886106c6)) (q (w 0x2a7443988c31a2d 0x1fd467982190b76 0x2f043b883ef17da 0x1dc416082b719c6) (w 0xc5418748c390ba 0xb6c4dd8c5e9783 0xba417680210076 0x16ec5188127025a))))))) (q (q (q (q (q (q (w 0x1f7c500881b0ee2 0x1afc08e851d1782 0x8ec3fa886106be 0xd6c1c0837d19de) (w 0xadc16083ef0b76 0xfbc67d86508477 0x271633189c49377 0x25dc441804103fd)) (q (w 0x1aec35889bb0fea 0x193c3288a9d0bbe 0xb041f782190b76 0x2714430823b056e) (w 0x20e452688c31056 0x171c5d9423b90ba 0x230e677882a9107 0xfbc3b885b11319))) (q (q (w 0x26ee51b8540931b 0x2936304826d0c05 0x324c0fe86b9146e 0x16042bf828b008a) (w 0x177c30686370c72 0x16ec4c6884f13b2 0x33cc17a83ef0432 0xe4c4814bb38476)) (q (w 0x11fc1d583d317db 0x14d4235845f096a 0x2ffc4158d050476 0x112c3a88083087a) (w 0x1dc40d0854107de 0x34a41c643ef8476 0x14bc1f74c5f8582 0x171c5d988610cbe)))) (q (q (q (w 0x8ea1f7c85d06b6 0x2ece3b880f5169a 0x168c671c6231089 0x1fd45d988c299e7) (w 0xd0431f43ef87de 0xadc265843f11ba 0x150463b83890582 0x16ec0d08d1d0a7e)) (q (w 0xfbc42e87710476 0x254211dc85d17fe 0x21c21f7c8610b8e 0x6543b8463f81ea) (w 0x3cc01086829187 0x230c093812d01de 0x1b2c1f4870b09b6 0x8ec2dd850b0a12))) (q (q (w 0x330a461c4050ee2 0x20e446188610cc6 0xadc63748c390ba 0xe2c694834312a3) (w 0x1c2c26d81950712 0x1dc42dd850b0d96 0x2ece1ad885d0476 0x230a661c5c71861)) (q (w 0x240c44584051766 0x20e466188610a12 0x230e11d84fd10ba 0x2ffa5d9c4a50a9d) (w 0x1d2461c85d1186 0xe0c51840758702 0x100420484050c16 0xb0415b86c29987))))) (q (q (q (q (w 0x1b1c2f286fd1586 0x330c26d87070e0a 0x1f7c11d817d0b76 0x21743b881950c4e) (w 0x341c1ff88dc8dfb 0xe0c1a085e70bca 0x183c174864d1a52 0x1bf423784730c2e)) (q (w 0x5f42dd86270fbe 0x271443080750476 0x301a03ac83910ba 0x49c075823b09fa) (w 0x230c41580750ee2 0x2a3c43d40759072 0x8c69483410bca 0xbac174864d0082))) (q (q (w 0x183c3ef82fd05fe 0x11bc23986270c2e 0x16ec1b18a510dfa 0x230c41589c510c2) (w 0x1fd43b8883910ba 0xb5c64746fd80ea 0x200469486270fbe 0x3b41b183890716)) (q (w 0x2184093812d01e2 0x1d437e87710fea 0x2174461882b138a 0x1d642e8bff1072) (w 0x1bf6282898310c1 0xcfc15b8c710d85 0x32d462f860915b2 0x8ec2dd853709a2)))) (q (q (q (w 0x190c33687710342 0x27b2461c5351a0a 0x11cc33d84450046 0x177c461854308de) (w 0x263442785bb0a0e 0x49c096803b0476 0x1dc40d086270fbe 0x230e15b88dc8cf7)) (q (w 0x171c33d898110c1 0x1dc211dc23b09fa 0x104647467b90fe 0xb5c49e8127025a) (w 0xb0431388010fbe 0x20ac677838b14a2 0x68411d87f50cf6 0x1d603a885d0ee2))) (q (q (w 0x3d401f803d199d 0x217403a8bfe8477 0x341442c885d19e6 0x19ee22d855280eb) (w 0x2fc19bc337028d 0x260e35d86b08ee3 0xe224c6c4010c15 0x2c4403249c586b6)) (q (w 0x260e4c181fe97ff 0x4745004c5f8bce 0xd941af86c2991f 0x330e4f78880996b) (w 0x2732667c1990711 0x12bc03a4cf3983e 0x7ac4b58ce299f7 0x2112671c7df0626)))))) (q (q (q (q (q (w 0x1e3431183491236 0x1f1a683c07501a6 0xd6c03a831b19c6 0x2f82671ccfd10ba) (w 0x25d4341864d084e 0xbac1cb861105b6 0xf43a1888b1206 0x21144a481cd044e)) (q (w 0x338c666881b0c46 0x1d418d87c7058a 0x338e42e8cfd0fbe 0x74c1c3895112e9) (w 0x135c65d884506b6 0x222c17682d90c46 0x1e3440d8349112a 0x4fc36c80c9019a))) (q (q (w 0x1d42dd8cfb13f6 0x338a4a8ccfd0fbe 0x2ef265dc0750212 0x42403a895119f6) (w 0x20e442e80751976 0x32ee0d6807492a3 0x2652671c6391101 0x18dc26d4cfb8192)) (q (w 0x158c20287070c32 0x235444589030ce2 0x117c3118845185a 0x21dc66683491036) (w 0xbfc07b80f910ba 0x33f43ef82d706c6 0x20e465d89510fea 0x32ee591807492a3)))) (q (q (q (w 0x213a62fcc5f0ca1 0x32ec4154a45948a 0xfa24a8c83912a2 0x117c6954cbb884a) (w 0xc0a68bc2d70b8a 0xc844d54d2583d6 0x189468b881a9a53 0x220c3fa885d0cc6)) (q (w 0x1f7c4a888611072 0x1274475488399fa 0x2184441882b00ea 0x33da441c83912a2) (w 0x341442c89518b46 0x16a442c4cf79106 0x216268bc8831a0a 0x34ae4418d050b3a))) (q (q (w 0x1f1c6958237109d 0x1f7c44185951a2e 0x334449e423799ee 0x33dc3ef88390a46) (w 0x345c3e388c70fea 0x8dc430858d03d6 0x16542e38d2b109e 0x35462542379106)) (q (w 0xdc31181e49073 0x22c53c8b730796 0x20404c86d91a0e 0x68c3c687510296) (w 0x1d405282590336 0x7963e387df046e 0x171429f8d270719 0x7940c443cb846e))))) (q (q (q (q (w 0x111453941e5831a 0x33341a3881b166e 0x194448383870bce 0x8dc28285bb10e6) (w 0x21740f283ca8b8b 0xb1433685c506b6 0xfe41fa85350a66 0x341467e87df08f2)) (q (w 0x1f1c11b88610a0a 0xf2e03a810903cb 0x1d44299c2c30fa1 0x6440d281ab0f1a) (w 0x3ac0f245c580ea 0x17141e587f5110a 0x8dc43085050f8e 0x16020f2ccfd0fbe))) (q (q (w 0x177c4ec83cb8c1a 0x1af40f5884f1107 0x1d411b8505198a 0x2cbc65989348d7b) (w 0x141435e835b10e6 0x74417346bd846e 0x1ac435d8675068e 0x24d4147857d03fe)) (q (w 0x3dc07c88730ca2 0xb5c442894b06c6 0x8dc2828a9d0b76 0x231c35e87f4918f) (w 0x1f7c43081e50432 0x7ac5e141e599fa 0x4245e146bd92d6 0x21144b581eb00ea)))) (q (q (q (w 0x28b43ef87c70c46 0xfbc33781e500ea 0x8dc29a81e50c86 0xc6c45943ef9a0a) (w 0x1d408483ef14e7 0xc6c4d941e583ca 0x32ce03c8cd487df 0x1f1c3118c251089)) (q (w 0x79443b87f499a3 0x33443fa4cf799fe 0x334642e8cff03ca 0x11ba67ec0f90cf1) (w 0x21a43628d17984e 0xb5c11b85bb1612 0x16c42c54d2788be 0x229c1d58d27109e))) (q (q (w 0x33341a383411036 0x7943fa85c719ee 0x27aa695ccd119fe 0x285c46e4d2d83f6) (w 0x8dc2dd836106fe 0x349c655884e9a5f 0x171c697893d03d6 0xd1c11b84ff0a06)) (q (w 0x33dc666881b0682 0x334467f81e50fea 0xa4c2c041e59a56 0x31c36c4cab8516) (w 0x1e343a8804900e6 0x66c0d181850276 0x12611b80750322 0xc3c188835b0712)))))))) (q (q (q (q (q (q (q (w 0x20ac03a8111062e 0x32144224cd183ca 0x27640f5884f12d6 0x171c17486110626) (w 0x79441580750222 0x33b466887df06b6 0xd6c0f2882b0b8e 0x1f1c18d830e99db)) (q (w 0x20ac03a811119da 0x502676c35b03ca 0x14bc5584cf781b6 0x34ae2e38a609a4f) (w 0x34be430897505d1 0x33b40f2882b1a56 0x34ba695ccd10fbe 0x33443ef8d2b06ee))) (q (q (w 0x42c36a4cd199da 0x6440d181850ea2 0x33bc11b80750712 0x33443fa81e51056) (w 0x24f410d82e6830b 0x1f7c10dc2d7070e 0x7944158cef030a 0x1f7a0c2ccd10fea)) (q (w 0x1d4403f8d0310ee 0x6440cd81a30f1a 0x33bc11b80750712 0x1f1c676c1e51056) (w 0x61666887f5030a 0x29125b4c4a116d1 0x29162e381eb03e6 0x6440d186d50ea1)))) (q (q (q (w 0x32f236ac23700ea 0x306c3fa884f19de 0x1b6403a84a1159e 0x1f1c03a8d070192) (w 0x15fc549863299a3 0x21141d5884f0ab2 0x132c311848d1836 0x128436a853f18ee)) (q (w 0xd1c0f2882b00ea 0x333440d885d0682 0x334467f8237030a 0x1e3442e81e51056) (w 0x42c67f81850692 0x18ce0f2882b00ea 0x217603a84a111f5 0x23ee03a831b11bd))) (q (q (w 0x34c064885d0db1 0x1e340f2882b00ea 0x128460e485d8692 0x2174666c075183b) (w 0xd243c681e51056 0x6163198cff030a 0x4443fa8cef1111 0x1d467f818501d6)) (q (w 0xf4a0c2c1e51056 0x12845e84633887a 0xd6c024895299a3 0x1d418b830f0622) (w 0x1263e381e51056 0xee430a8583109d 0x291424482fd0756 0x79441580750942))))) (q (q (q (q (w 0x2916677818509fa 0x1fd267fc1e51056 0x20ac3ef8049148a 0x2dca024c7c703ca) (w 0x123c36c80a301a6 0x1d41fa825f0942 0x61427e81e51056 0x17140c4818d0296)) (q (w 0x17160c284fd06b6 0x338436a8b7b0ea1 0x122436c807b01a6 0x1eac2508ca715f6) (w 0x13f40f2882b00ea 0x34c67c46d5830a 0x68c5bd47ab80ea 0x1f1c2e286d4948b))) (q (q (w 0x185c4a645c58092 0x33fc3fa46d5912a 0x12436a878d0b8a 0x122a024c2370f8e) (w 0x1242e2c81b092e 0x13f40f2882b00ea 0x3545b44049830a 0x20ac57dc0750642)) (q (w 0x1eaa67cc04903ca 0x1d418d8b6911f6 0x23ee02481e51056 0x307267fc4a11819) (w 0x23ec3fa8ced10ba 0x20ac03a8cf90fbe 0xf4a42ec04903ca 0x1b41c984a10776)))) (q (q (q (w 0x20ac03a8cd908e6 0x150c21e8b6903ca 0x79441580750642 0x1e34269819b0092) (w 0x1f7a024c23710ba 0x21743c680490daa 0x20ac03a85c5046e 0x42c0c284fd03ca)) (q (w 0x12603a81e51056 0x216402485a90f8d 0x167442741859a0a 0x2164691804883cb) (w 0x8e22e2c1851a0a 0x11c43ef88d50aca 0x117c024807501aa 0xeac2c581e48473))) (q (q (w 0x341442c85c708fe 0x7a23e3c0490b2a 0x3014183823f19b6 0x1b640a58b1d0312) (w 0x165405283f504b2 0x1f7c46388610092 0x69409d81850432 0x1d42e287f50472)) (q (w 0x165460281e484b3 0x61468288590092 0xd04643430780ea 0xe2407b82bf050a) (w 0xd6c44482fd0716 0x1d4405181a3031e 0x964005801d060e 0xfe41fa826304be)))))) (q (q (q (q (q (w 0x117c16b8b570b76 0x8dc3ef88c710c2 0x21410c85c50fea 0x1f1c27e818500ea) (w 0x69411c8c4b08be 0x17143fa882b00ea 0x16545b3400b830a 0x12400581e50092)) (q (w 0x1f7a005cd0510b2 0x216402486d512a2 0x2c0a0c7c2371a0a 0x2943d588d500da) (w 0x3334024859500ea 0x1f7c677893d03d6 0x63c3c6800b15f6 0x2e0c285c50fea))) (q (q (w 0x90c122804f19d5 0x165403a80a50642 0x2960c2800b0092 0xd741b084bf109d) (w 0xb5c444858b0602 0x120437e85050fea 0x16ec2e389cd0756 0x2c07580490b2a)) (q (w 0x2920c7c23708be 0x1d40c787df010a 0x42c41540a5830a 0x2e0058075014a) (w 0x206c31485a31089 0x341442c80490016 0x12621286088017 0x19d43738bf70766)))) (q (q (q (w 0x21c423f80ef01e6 0x724361407588be 0x3cc09440a58dde 0x114112418580b2) (w 0x1b220c7c3b3007e 0x63c3ac86e7099e 0x290c22f847f00ea 0x1d643248b9483cb)) (q (w 0x63c4e68ce90eee 0xfa437d86e7089a 0x7940be86c70d92 0x290c302860b0842) (w 0x11bc2388405058a 0x2b14110423788be 0x8dc1c5856706b6 0x117c2388397058a))) (q (q (w 0x33a40c78482846f 0x8e636483e90dce 0x11fc0f2841d0091 0x107c30441e588be) (w 0x5f411c8259884e 0xb1452181e504bf 0x117c2378471080a 0xafe0ce880084c7)) (q (w 0x32d2183c0990e79 0x31ba1fac38d0696 0x18243028a3d0b9a 0x290c1af83650c92) (w 0x29e44cc855a87f3 0x1a0c39e803908b6 0xfe41f482bf0352 0x2ff43e287cd0a12))))) (q (q (q (q (w 0x1f2a25fc07504b2 0x1d427e84bf1862 0xdb419e44bf8f7e 0x156c1a882650296) (w 0x2c3ca80990136 0x2d453c80b3011a 0xcf639e845b036a 0x97c03a45bb8592)) (q (w 0x117c2378471080a 0x179c52d425f9486 0x2ec31b8c670c32 0x1bb433a86c90d72) (w 0x1716021818f0dce 0x290c2e28b450091 0x148c63a45c588fe 0x17143bb87750b8f))) (q (q (w 0x97c237840510e2 0x1b6622f8471072e 0x1b1c37dc70709b5 0xb1452182590dfb) (w 0x11bc0be8471080a 0x97c3b486d908be 0x117c2388397058a 0x96465b84828db3)) (q (w 0x1d400280ef02fa 0xe5c2378405097e 0x16ec3e2845f08e2 0x55436c875d0f7e) (w 0x17c0118226897f 0x1f043b582c504be 0x15cc22f8471097e 0x63c5fb8048897f)))) (q (q (q (w 0x11fc02186830dda 0xe1a024c45f10e2 0x8dc3bb815907f2 0x13f43b487751862) (w 0x1b641cb81e504c6 0xb145fe846f08e2 0x1d20f2c57308be 0x1a2403282c904b2)) (q (w 0x135c341867507d2 0x3bc0798021099e 0x49c096846f08e2 0x1f143ae877b032a) (w 0x2a2c131423788be 0x7943b58789032a 0x7962b984bf046e 0x98e317832b05e2))) (q (q (w 0x8436c825f0ed5 0xe2c1c3822502b2 0x117c238846f058a 0xbc459f823685e3) (w 0xd6c18881eb0422 0x97a178c573061e 0x1d843f782c51566 0xbc62b982f10f6e)) (q (w 0x14243fd8c310ff1 0x2ff427e82590472 0x1fbc1628ab300ea 0x1fcc3f687b70ec2) (w 0x15cc22f82f103ca 0x189c3ba41e584c6 0x189c36c88488473 0xe2c1c3846f02b2))))))) (q (q (q (q (q (q (w 0x98e2b9845f058a 0x1efc11b82bf0679 0xc4c1ad82630eba 0x189c3fc42638ae6) (w 0x7942c3826305e3 0x8412f42638b56 0xcae22f84711872 0x12643880f70091)) (q (w 0x273407b80f90d05 0xfa437986e9031e 0xe5c024817d04b2 0xb14521832b0ed6) (w 0x117c2378471080a 0x5f434683e88657 0x108c0ce823b00ca 0x21fc61c839710e2))) (q (q (w 0x1d743e080f512be 0x11c4202832b0f8a 0x196a195c45f08de 0x189c3e5433d8cc6) (w 0x16ac2b9832a897f 0xebc241426384c6 0x852195cce90d06 0xddc0c6804d0542)) (q (w 0x3252150c1a91786 0xcc41c34587996a 0x214a2ddc1bd066a 0x2a7c23646d98c4e) (w 0x2f0c3c94751872a 0x1b0430c478d8efe 0x1862360c5c304a2 0x1c3c2dd84db0976)))) (q (q (q (w 0x2792195c32b0cfe 0x1eae2df8a83043a 0x108c26d87070d8e 0x2c3c438848302fa) (w 0x1014171832b01de 0x117c238839708de 0x2a42195cb190ab2 0xfa43e3c92b075a)) (q (w 0x8840e4899c8fbf 0x1b043ef47f593ca 0x49c0778ce9000e 0x2c641958195099e) (w 0x11bc20282e30ab2 0xcae22f8471072e 0x33ca150c5230541 0x67403247df875e))) (q (q (w 0x1b043e386f29037 0x1f1e22f80070cf2 0x11c41cb832b04bd 0x2641e0432b88be) (w 0x20ae1ea80b3086a 0x136a195c2c50655 0x11fc674817d0e1e 0x11bc23884050906)) (q (w 0xf8c26d484588be 0x136c1f183b2909f 0x654376870f108a 0x4a409680f319d2) (w 0x117c2378471080a 0x16245e1829890b3 0x7941ea80b30552 0x2fdc23f41e584c6))))) (q (q (q (q (w 0x21a461342638a82 0x33a41628a4304be 0xe5c23781a1024e 0xcac12fc45f08e2) (w 0x3bc07987c68657 0x10140ca84cf024e 0x217622f846f08e2 0x1bf2430c68d00c9)) (q (w 0x29ac2ef83ad18ce 0x148c63a87ca918f 0x156442e88c70f9a 0xe5c237840505c6) (w 0x1edc22f84710f8a 0xeca463c32b0f7e 0x1ba42418129007e 0x9641f486f319d2))) (q (q (w 0x1014463807502fa 0x117c238839708de 0x1f3203ac32b0f8a 0xe0425c82a1165e) (w 0x4a409687c701d6 0x20ac3bd8057161e 0x15643ef85b910ba 0x157423c862f0ae6)) (q (w 0xe5c23784050726 0x11c422d82ad0f6e 0xb2439e81af08be 0x79402b88588f8f) (w 0x1f0c11b8a79167a 0x1cf422d81af0f8e 0x1efc03a82ad0592 0xe4c2ae82e30242)))) (q (q (q (w 0x1edc22f8471072e 0x21a413140758656 0x19e437683e9123e 0x49c07780f319d2) (w 0x1f1403a81a10996 0x11c420283970656 0x1bca03ac45f08de 0x31dc29f841d0996)) (q (w 0x79622f854108fe 0x309c1f4839508d9 0x31242df8c9c846f 0x1b22131c1f305aa) (w 0x3124373821d1506 0x8ec1318c6b0766 0x30e40be8405072e 0x257c211846f08e2))) (q (q (w 0xb5607a887108be 0x12fa195c42318d5 0x6f203ac07505aa 0xa141014335866a) (w 0x1b1a3e3c223044e 0x136c42287070846 0x11bc238840502fa 0x33a4613482b88be)) (q (w 0x14e42818127108b 0x4a2463c45f08de 0x23ee674868300b2 0x1b9c24180050765) (w 0xfa43648ce911f6 0x296e022822292a3 0x294416f81930ee1 0x1a8c346868300ca)))))) (q (q (q (q (q (w 0x10141cb823b07d2 0x11c443f8c3902fa 0x117c4af842308de 0x6f23b8c0f510e2) (w 0x2cd2124c1d90492 0x1014079895f81de 0x8c16282269523 0x2a4457dc021153f)) (q (w 0x117c2378b0388e2 0x91c1014b0f90e2 0x1f1c62681d9044a 0x2c3e03a8b0e83b3) (w 0x117c23780751605 0x1bfc22686029607 0xe6c2de85bf0dba 0x17c03085391266))) (q (q (w 0x120c09481270846 0x11c40be84051606 0x2c3c03a845f08de 0x18e42be864c9607) (w 0xc0c0f88c6a8c73 0x120c21183630306 0x3134112418388be 0x101459a4b0f8446)) (q (w 0x1d431587c0963b 0x8459a40759606 0x108c01089329607 0x4b259fc4830252) (w 0x231c29c8b458042 0x231e22f847108de 0x1014438817d167d 0x2d9e22f846f08e2)))) (q (q (q (w 0xd8c634857d0605 0x19d463587110a1e 0xb243054b958846 0x319c2be894697fb) (w 0xf9c54e8ac9037a 0x307645987e4980b 0xb641a3892d12d5 0x1f3a626c1cd05da)) (q (w 0x18646028c4d183a 0xf9c25d8c6b0ab2 0x301633f84db07c6 0x1eae63587ab07d1) (w 0x2a7456483f50715 0x1f5c2e387e487eb 0xbb2626c7cf0fc6 0x3134666c1cd0692))) (q (q (w 0x4b43d583e507ea 0x3ac60284cf032a 0x19fc237840501ea 0x11fc47d870f01e6) (w 0x117c238887101de 0x11bc23888711522 0x117c2388afb08be 0x18bc0908075065a)) (q (w 0x23ee1f384da8f57 0x142c4a8855910b9 0x5f43ee8c4d1056 0x117c238846f080a) (w 0xd2441542d585aa 0x1d0c0e682ed0b7a 0x257c59f42d585aa 0x257a42ec1850fba))))) (q (q (q (w 0x11bc2388405030a 0xb6c30c495188be 0x2d9c58185c30b82 0xb5442e89510252) (w 0x11c4202817d030a 0x1d43d5845f08de 0x33a45b58c4c85ab 0x19fc0de47ab8fba)) (q (w 0x117c54f847090bb 0x2a4216ac2d500be 0x11bc238887104be 0x684545425f88be) (w 0xe544bc425f84be 0x257e581895892a3 0x1fcc075832d1165 0x14e442f887f024e))) (q (w 0x97c282846f118e 0x48403a845f05aa 0x74c176425f8c5e 0x12ec65d42d5868e) (w 0x25e665a864f0ca2 0xb546748a9f8cfe 0x3cc0778405072e 0x16d7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,235),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,6789194545579405975685),(21,7969880750134456926341),(23,6789194545579406041221),(25,70126110225840184721842312),(36,2109623166960754818915412740481028),(37,127558852092039),(41,109413756493959),(51,972878684850626695),(58,54710091988563471920439321),(80,9408839390520346411162),(82,2150185509078721687464053985058853),(99,118209647976595),(186,8228238735114278961292),(190,6376087637),(193,21103604038919223993065111063061741572),(194,47831507476487),(199,98531291680769657035685929),(220,8412530502476195242009),(221,139102919516317),(222,14905230450026009223186),(223,213861857525859),(224,1053947328648847525),(231,3837377684775725506565),(235,10773348923201055662084),(236,400220582430492951235215441899464352120836),(242,119687567288492761461465120),(243,1026919682362613892),(244,1026919682631049348),(252,262470492037476331143924383783),(254,10846928735012546469894),(255,10847144907794660253702),(256,10847144912192706764806),(257,10847144912193109417990),(265,8560329690579020873862),(266,1035923583082487942),(267,1035927981531652230),(269,279256165937225769),(276,69826371108919),(277,1182079708640704669291150475479937378513264646),(278,1652879341253935148),(279,32039854985043497118474286),(283,1010191112317769293527727620174),(284,12147949592),(285,391843405828792327),(292,8194816467083355486296141260275716),(297,38085074311363111413989420),(300,57180980633648),(303,50779349004302458756079641),(305,17115859191956264768328781549573029892),(319,38884422116383384638197439641393741972),(326,30239925592079),(328,990910679573176468),(332,139654017376430),(334,139654017433777),(335,824258249356419222),(336,77077507516117049029140630),(338,84023517582450822507331602),(351,4160954385),(355,684626311486185496),(360,274854729056008854737420501036),(361,11879645328),(362,6778429485),(368,13503584176538181550126),(376,12215296054),(387,756683361539653648),(405,3763563672035219521540),(410,14905252968024146075666),(411,1270064577169817627),(413,122060287959187),(414,1148557008301703358),(424,8633927506343123763357),(426,122060556427421),(439,9408893424920318804130),(455,574469466974913635768731762820),(456,896305396087570564),(468,1026937276964839556),(480,1035945575865442438),(485,554003234286264358),(500,1837526928123871308),(502,923326993851793540),(503,140200014848153),(504,932334193106534532),(506,122106193731505509170937885),(507,986377388634980484),(508,314468205776466762871310114864),(509,119860593524899),(523,16913375373),(536,1035950524204638342),(547,436899746557460497),(564,14757800630218742456338),(570,125359158239381),(583,122060287959175),(606,65288783422205409042309253),(607,12148080680),(609,995397782700515474),(610,9445746396066468855963),(665,238713322386726929),(685,756685010740740136),(695,3984965149812410720297),(701,16040902799),(707,122106193749526507837579308),(733,14905212434527920979986),(738,95042183363922777043736289024934859371766342157000708),(739,140204712927415),(744,1639370194458083372),(747,138554371768492),(748,71637267518359673010102420),(749,127008022667411),(758,140202229817479),(763,139654017630414),(764,131407076245678),(765,139654017433774),(793,972886384317628497),(796,4685936904520669290535),(797,1819523526945357882),(799,423386199433338905),(811,32947139749155317058322478),(824,213856219611140),(825,16710443045),(826,216055242866692),(827,2545920927288229289990),(828,218254266122244),(829,9445746397716004733073),(830,1751958533056086060),(831,222652312633348),(832,3318039),(833,224851335888900),(834,3984965149814021595204),(835,885524789128048197636),(837,3318025),(838,3350793),(841,3252503),(843,16979525716),(844,3350807),(845,3186971),(846,3219739),(848,3318043),(849,3350811),(851,3219749),(852,3252517),(854,3350821),(855,3186983),(857,3252519),(858,3285287),(860,3350823),(861,1769972931565568044),(862,9408663718793830637609),(863,1783483730447679532),(864,120896530006092538398015506),(865,1819512527466643500),(866,1842030525603495980),(867,1751958535203831884),(868,1769972933713313868),(869,1806001730732277836),(870,3219773),(871,32038784983802034472189980),(873,3350845),(874,53332018634781),(875,3350847),(876,15436521574),(878,3252549),(879,3285317),(880,3318085),(882,3187015),(884,3252551),(885,3318087),(887,1824016129241759820),(888,224307217989731),(889,1783483732595425356),(890,222108194734179),(891,66463631096967762800802967368812150834),(892,1837537925454839866),(893,14315105797896170733596),(894,32040076413534073967443996),(896,3318097),(898,3318109),(902,3318111),(906,80273342496875),(907,1026900988382969956),(909,954843394345042004),(910,138548264091780),(911,1143994578694602878),(915,963850593599782998),(916,262460819782234068283491016708),(917,819735405523927094),(918,1035908187637710950),(919,684627416702812184),(920,1008886589873487968),(921,810728206269186100),(922,657604719426961424),(925,6644211748),(929,486445941139087401),(936,3837377684775725842509),(945,138548934582325),(952,32040260853950462975868953),(960,32038748067792590246821892),(966,6125021676485269176348),(971,144296340689138473143709463432919091658756),(974,32038748067792590247108614),(981,245019256846076880535025346700424450859012),(983,14831755346),(988,1117012568181407864),(995,727940178934492589958258294790),(1000,29140279623709),(1007,4464575992130507022343),(1011,455617248347862546894679744606),(1018,21103604058730496046561872340423352358),(1022,8523422683936004055175),(1023,1035926878865449012),(1024,4161011729),(1025,1026919679208005684),(1026,1144039658134380649),(1027,1026920778719633462),(1028,138553766912105),(1029,1116972980930379896),(1030,1026937271394050132),(1031,6752265019837868179496),(1037,79790579982723954497339396),(1045,262472306053444603282326757380),(1052,6678482550991350866070),(1058,2150175606465433851069543798202372),(1063,12839366271998668406812),(1068,30831150566895094692118532),(1070,17531416866987303042596868),(1072,15089616805076205092868),(1076,463924093772251215),(1077,1035927977974374454),(1078,828761848849604741),(1079,6936804533563372576901),(1080,51682885672982),(1081,69825297276990),(1082,8523332619641111781512),(1083,4026982453),(1084,1148536666665377990),(1085,172881056695165467609009314812748277792772),(1086,131401304367238),(1087,47832447057945),(1088,69827176489022),(1089,572014334193680422),(1090,69825297047574),(1091,51682885394454),(1092,34088551882774),(1093,6174728277),(1094,122060287959193),(1095,6936791011218812985484),(1096,954847243776589908),(1097,123709488226454),(1098,3557179421),(1099,2039860),(1100,12080578612),(1101,1482872),(1102,8302007711854148894856),(1103,495453140528439366),(1104,119307280253024),(1105,119305065463832),(1106,1580821749363753036),(1107,51682885673030),(1108,119307280056404),(1109,544996034964226096),(1110,119307280056406),(1111,1148519072331514006),(1112,1153058408301527209),(1113,140200082071702),(1114,1049431632111239192),(1115,6789086448740303552536),(1116,1044962120432017577),(1117,1040457422433869993),(1118,127558852731046),(1119,127008090284182),(1120,123709555400854),(1121,32039854985043497118474284),(1122,1144033612632408160),(1123,3911146645022921367577),(1124,69827176415287),(1125,1992356458997280194564),(1126,7010469897823791005838),(1127,689132662241525788),(1128,8191061518541202309262),(1129,977366891314806812),(1130,3691421732),(1131,1148536666665304214),(1132,16979230772),(1133,572023680042401840),(1134,32039854985043497118449708),(1135,968375087236718727),(1136,968383332164452484),(1137,6936804533563641110676),(1138,101167351906367),(1139,7010591510957722353799),(1140,391851654649405465),(1141,140202229817497),(1142,833250047327371304),(1143,6825997952930667626524),(1144,1044953874564694152),(1145,9408852906269715513494),(1146,833250050884157480),(1147,833258850064728118),(1148,119307280253014),(1149,12839415813244776448028),(1150,1026904286045216792),(1151,1044936279962443912),(1152,1153060607592603709),(1153,5839167556),(1154,1013428677844189334),(1155,69825498669118),(1156,5704810547),(1157,9445881507353825247385),(1158,8302034753247350726816),(1159,9371635123209427206198),(1160,1040432681274646678),(1161,572010484828921878),(1162,84122774044758),(1163,968375087236669593),(1164,7674552683927042113669),(1165,55529364168745),(1166,972894631258988692),(1167,14610298741271156154444),(1168,4026867744),(1169,69822679760934),(1170,454896551270432809),(1171,53328260309014),(1172,5570527285),(1173,144296839291692997547935750815162031980548),(1174,262474420308376188456381071364),(1175,3837233538248413872133),(1176,32989040255012),(1177,32040223973969267557703684),(1178,572010484829143110),(1179,69822679744544),(1180,441397847553171511),(1181,3837386668333064380454),(1182,34088551882790),(1183,9335106447525364908189),(1184,71334740861516985945653381),(1185,3837386693623106936873),(1186,16711352344),(1187,3837377660034230853670),(1188,454892702644117542),(1189,69822679785510),(1190,53332018872349),(1191,53332622934041),(1192,454916894383292493),(1193,4161085472),(1194,120411020517526),(1195,53332622442513),(1196,6509764616),(1197,8191210155471317213334),(1198,572010484829167686),(1199,30226724501027535529852934),(1200,10133700633),(1201,8634116660276118233255),(1202,8254881845),(1203,140202498285725),(1204,53332018757661),(1205,55528894308390),(1206,71333560125763489279221905),(1207,66497856775238581375606917),(1208,104466222637213),(1209,1121500773102297238),(1210,69825297104947),(1211,572008833883758630),(1212,8276223412228930026130197103304748),(1213,138553766780969),(1214,436900846605959197),(1215,7342659925882056720471),(1216,140203706269879),(1217,262474118076930293647676858374),(1218,77380587498732847067537556),(1219,140203706245310),(1220,30240126844950),(1221,499952891260706848),(1222,486445940602413104),(1223,47833453846550),(1224,16711843924),(1225,1157562006184059030),(1226,8117414157133615890579),(1227,62870525954606529082695816),(1228,86321730322579),(1229,117108525678739),(1230,38387490413869084560539692),(1231,1121527164670107745),(1232,138548129177641),(1233,53332153114653),(1234,38085074455495893823635532),(1235,113260906021007),(1236,9408911456352667582502),(1237,8301863588420205617300),(1238,1121489226485145748),(1239,32988100558865),(1240,4026794001),(1241,140200082071705),(1242,140204444410009),(1243,53332488224785),(1244,1153058406153920665),(1245,15053020599040118308896),(1246,59380607877161),(1247,1153058409375260825),(1248,454896551404675113),(1249,468429889603969032),(1250,12818284576),(1251,391859901523484697),(1252,1013430876867526816),(1253,139654687866964),(1254,47834460635158),(1255,136901949841561),(1256,486445941139071012),(1257,69825297080375),(1258,4058752127208035762198),(1259,7674633757517434462344),(1260,69827176489054),(1261,66497856833787026402869393),(1262,8302007711856162185352),(1263,1013430327178879174),(1264,972895730301067411),(1265,140754602959038),(1266,495453140528439334),(1267,69521204589656107308613785),(1268,140754602877118),(1269,3837386685925653004295),(1270,32039670540121858879045636),(1271,554003234286264390),(1272,9445746396616225038496),(1273,9445872500154570481824),(1274,9445746394417134698656),(1275,77379554463061318959366301),(1276,7969822190145430036613),(1277,7969822190145161576581),(1278,127558852329543),(1279,127005942538415),(1280,1013431976379195542),(1281,8117414171977224265876),(1282,1035944471051493460),(1283,828762946817564807),(1284,1040432681274491015),(1285,8191210148874247389329),(1286,936845490254913671),(1287,131403989049519),(1288,8560329700476370092167),(1289,1148541614534877334),(1290,828762946816958503),(1291,53332018831392),(1292,572016533284118576),(1293,140202632265839),(1294,101167352037439),(1295,8191183131675536392342),(1296,77077654905422054251839638),(1297,544992186539229222),(1298,1071978770998018193),(1299,140754602934335),(1300,9445881505693751984150),(1301,77380661348778229326250146),(1302,140200014946457),(1303,972895730905170070),(1304,46733808074805),(1305,69827176046639),(1306,1787959290313760772),(1307,1837526928593731665),(1308,123315119569141137683497041),(1309,495453140394049613),(1310,468429892288651341),(1311,3173083187703512612868),(1312,257510570782376071020819980296),(1313,7181500464),(1314,53330475032593),(1315,4021840617514677665836),(1316,8523702334),(1317,69822679752751),(1318,60480119504941),(1319,34088551628819),(1320,34088551653395),(1321,136354743525417),(1322,53332421550148),(1323,572010485097168925),(1324,572010485097603104),(1325,3837242545447534395399),(1326,1153060605445120093),(1327,1013411083510423705),(1328,140203706212542),(1329,140202162503791),(1330,3837386691973973729321),(1331,140202229817551),(1332,1117015317564457080),(1333,69825901404230),(1334,53332488609824),(1335,3837377674879047172133),(1336,127008492945623),(1337,1148518521636069526),(1338,247725470047715335),(1339,1144034165945630846),(1340,7674638256169058181253),(1341,579421832369791269522193391749),(1342,7181500496),(1343,122060220833942),(1344,140754602934455),(1345,58830852235300),(1346,4685941425713019543593),(1347,468430992672219143),(1348,468430992873758767),(1349,22542136057861),(1350,486445941273698340),(1351,32040260876468462655946756),(1352,30226576976614541754556420),(1353,3837386691975785865248),(1354,1837514832556367876),(1355,138553432137854),(1356,486445941273698372),(1357,8523702366),(1358,8523595835),(1359,555361926459572836736501954614913514127364),(1360,1482836),(1361,130857454854359),(1362,468430992873545735),(1363,572024229395554336),(1364,4501496501875354517541),(1365,1004420926618452022),(1366,50583239319571),(1367,117110270566547),(1368,9408974521052444737726),(1369,3837377657284981891077),(1370,127008023158934),(1371,118210252169382),(1372,972895727079120967),(1373,1035953266741813289),(1374,972895723387936791),(1375,572024229395554366),(1376,58830852235332),(1377,69826370846779),(1378,104465886789671),(1379,70730204196258027511496836),(1380,1819512527466668073),(1381,69822209974304),(1382,981902380337037398),(1383,118761685704839),(1384,9335169515514481582200),(1385,127008492937429),(1386,549710667369743584149977751590),(1387,8560329700476840444040),(1388,14942434715138039472204),(1389,14610393321811267543116),(1390,1004420928631717972),(1391,131400163115070),(1392,140202162454711),(1393,1044953874564259973),(1394,1040453574210543766),(1395,14497276111),(1396,8560262141533486194824),(1397,70126110225840184721735812),(1398,120411020517574),(1399,1044953874766020741),(1400,70126110225840185393381574),(1401,76472122102460217629507724),(1402,131407076245695),(1403,1153061707776245966),(1404,972890232742617221),(1405,57179235491845),(1406,6493974569610130817159),(1407,139654017458350),(1408,3837386693622704234528),(1409,3689691126247949672454),(1410,1468220762757849127),(1411,1643868844672458756),(1412,56628540227631),(1413,463901001544548359),(1414,17614360175956980570034520299795529732),(1415,722988418703555085364703068164),(1416,32988368936977),(1417,1148538315999994054),(1418,55531511914501),(1419,53332622876701),(1420,4464575992130506661895),(1421,1153045214162182304),(1422,3689767687441614946308),(1423,68010157747887788702957702),(1424,7969822201690503454853),(1425,15101255833),(1426,999917878961954969),(1427,1026913082138239016),(1428,972895730301067417),(1429,486445940870610961),(1430,7969822190145161461895),(1431,69825901346878),(1432,118761685311583),(1433,7969822190145161560199),(1434,3689691126247949647876),(1435,2576128491365168211194885511299116),(1436,6198813158030546354216),(1437,55616491367525793297211525),(1438,824251100920053800),(1439,17614299420346311988284225442086592534),(1440,8486358059002946240680),(1441,855785096552300583),(1442,37935298846725),(1443,1035925232349929606),(1444,4685972946511357853718),(1445,59380540940324),(1446,6509764630),(1447,549493036112338997),(1448,572010484829167645),(1449,77380661294717441678770326),(1450,990910679572783237),(1451,391858251249369095),(1452,8302034753247350358161),(1453,9445746397716004733081),(1454,1153045214564941977),(1455,83018967040070),(1456,140203303690447),(1457,17114521753),(1458,1013430876867518624),(1459,3911160151423622258710),(1460,7932928706945544798356),(1461,1416241616613679270966477313500772559673827351),(1462,544758906216522944908151144581),(1463,7969714099905612644485),(1464,118761685901462),(1465,972861642219094161),(1466,136904298913942),(1467,8523726907),(1468,1148557009912316094),(1469,34087612186641),(1470,1121523315238346888),(1471,1076417492459208774),(1472,69827176546359),(1473,9445881507353825247377),(1474,1121523315238158504),(1475,77379554490089514531528857),(1476,1153061707843354831),(1477,136904701575303),(1478,9445746397716005191837),(1479,69822679785494),(1480,391847256133115929),(1481,53332622385169),(1482,1947346557761475209648865485570052),(1483,7969714099905612644487),(1484,15101255815),(1485,22542136057873),(1486,1946361878),(1487,8302025743848535875744),(1488,69823015346224),(1489,8302034753247350751389),(1490,8302034751047790600349),(1491,572004985123282969),(1492,60480119504937),(1493,131398619496489),(1494,83017289097266),(1495,53329871110173),(1496,53330475188253),(1497,8302034753247149424800),(1498,100616455241791),(1499,6510067729),(1500,70126220762173494038659208),(1501,7969822190145161576583),(1502,7969822202790015082631),(1503,4161241129),(1504,855784546662424726),(1505,140200014823574),(1506,53330340872209),(1507,1040432130579177622),(1508,140202632208495),(1509,140200082071718),(1510,8302007711855222661270),(1511,8302007711854148894868),(1512,7969822195093433688214),(1513,8301863588420205617302),(1514,67623992123440),(1515,14647174191377277050886),(1516,2150079035656061487387155575750660),(1517,981901280825409620),(1518,140200350539933),(1519,7822126636516986896468),(1520,1837528577726980174),(1521,727940178971584252433408524294),(1522,1153058408301519017),(1523,981897982155882520),(1524,110016271317446433922424869),(1525,1053966022494265479),(1526,13221158997),(1527,6789122479188201341073),(1528,1040457421293019305),(1529,74959193782878819228614776),(1530,1837537925454880826),(1531,1468229559052197894),(1532,1405091244014495069225572016973636401759305732),(1533,1040435979876753577),(1534,59380607877137),(1535,653650476290362128947812024324),(1536,122060220711095),(1537,118210789040223),(1539,123709958054038),(1540,1013431976379072662),(1541,6789163015433339715732),(1542,7969754636150751019156),(1543,12839352759550854438940),(1544,4685909891720273322016),(1545,114905475432480),(1546,53330340872217),(1547,1044953873960206407),(1548,544996034964398118),(1549,127008022667414),(1550,6789226076823037657140),(1551,544992186538844167),(1552,544994935452770340),(1553,1116968032187777040),(1554,55529028624425),(1555,15053020599040051159118),(1556,633901773084911518938060529812),(1557,15053092659383337893938),(1558,55528894382085),(1559,3837386660635610390535),(1560,1148557009174143198),(1561,1153060606586691772),(1562,9445746396616224669841),(1563,33539064520742),(1564,47832447000584),(1565,1134976378954219544),(1566,423386199231766547),(1567,70124486763719268796407943),(1568,954862087519248519),(1569,38085074460002242498510924),(1570,76771438557433324471173196),(1571,468429893161033796),(1572,47832447107091),(1573,6678482550991082406036),(1574,810717208602132532),(1575,65289927187903518518485139),(1576,423386197419933721),(1577,9408884439712303276198),(1578,1148544913472209071),(1579,1148557009912447198),(1580,57179973738535),(1581,9445881507354093674656),(1582,33249297412579080020803660),(1583,21103644621071706618048893465926098950),(1584,123709555400851),(1585,2150192940044241336510272697122852),(1586,1040455223679320279),(1587,69826371084375),(1588,572017629976780822),(1589,3763487110841554223108),(1590,68010268680583497577570386),(1591,314468810017979606455237853228),(1592,4027015221),(1593,8634089656273022886021),(1594,1148557008301703351),(1595,53332622811168),(1596,70124486763723117422649479),(1597,9150292209824074612856),(1598,30829305680793252013326340),(1599,1135008822264774680),(1600,1571814550109012044),(1601,117662039179350),(1602,130857387729111),(1603,32038674249289996760563716),(1604,1071983720276615337),(1605,8412534982434108022821),(1606,1475820599486753849348),(1607,1013431976379195575),(1608,30224768984008543076139012),(1609,262460819745340580137078677510),(1610,572017631654699070),(1611,436899197473169440),(1612,572017632325853246),(1613,1008926177124515936),(1614,32039854985043494433767428),(1615,9335047910074916995096),(1616,14905446626106859135008),(1617,495453140528029734),(1618,4058752127205888016406),(1619,999917878961954963),(1620,55528894382121),(1621,468430992672546863),(1622,262469584678925243029683175449),(1623,120960574496901),(1624,8117540287063663362181),(1625,55616823422432118175875205),(1626,1819524075560099884),(1627,32040297760945562395926534),(1628,7969822190145161552008),(1630,463904850171043881),(1631,2150158273491163044385383512162308),(1632,454914145603985449),(1633,4685968447862754295870),(1634,855784545857093785),(1635,3837386668332997222408),(1636,65289853400915678338285701),(1637,1071984270166507591),(1638,55528894308381),(1639,34088887230481),(1640,7932928706946014584982),(1641,549493036447842323),(1642,55616491367525793297137797),(1643,423386199232012307),(1646,65289927318509556509859976),(1647,65289927187904618030112904),(1648,4381493223491685054086858595696774),(1649,69825901084731),(1650,215426352397745645625091866628),(1651,262472003637495232341699772420),(1652,1842020078028251140),(1656,855784546662424742),(1658,9408974521053384278206),(1659,65289853400911829846261893),(1661,8117414157133615931539),(1662,14647106637931078631428),(1663,7932861148003331915924),(1664,468429893160902701),(1668,1842030525804879918),(1669,262472608211103519599451611182),(1670,101167352037529),(1671,3800484172986658979881),(1672,8560257638483614703761),(1673,262474420123940274566078980100),(1674,999917878962077879),(1675,15053020599039514263630),(1676,104465886920727),(1677,100616454529047),(1678,53330475089945),(1679,97318457409577),(1680,11878776864),(1682,91813382119446),(1683,9408974521052444680382),(1684,8301850077621323505812),(1686,468430991934283783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2697845,get4 s2697845 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2697845 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac176837f12e9 0x2c0c0968a910046 0xcb445987cd16d6 0x11bc23884050f8a) (w 0x3ac22f847f0f6a 0x3d43db80f301de 0x18bc090807510e2 0xfc40d4a9184be)) (q (w 0x33a42418129024e 0x3ac459481b8d1a 0x142c24187cd180b 0x1edc40d83e90846) (w 0x10143e283970ee2 0x5f422f846f08e2 0x18bc090832d1522 0x136a65dc25f00ea))) (q (q (w 0x1c1c010812d032a 0x142c1f486c719d2 0x3d43db88b30f9a 0xcb465d8b6701d6) (w 0x11bc23884050f8a 0x97c548817d08be 0x1d6317812100ea 0x3bc0798cbb12bd)) (q (w 0x101403a88c710e2 0x97c3e2846f08e2 0x2b242e2407588be 0x18642ac83b30dd6) (w 0x2a7446488cb0176 0x12ec1f1847f0086 0x1014438807508be 0x270c65a495f872e)))) (q (q (q (w 0x6640ac8063070e 0x1bbc3468ac907ea 0x1b1c37d8a9d07d2 0x2a460e482208df7) (w 0x1adc4bc8ac90406 0xb142e24979953a 0x10941d68c9506c6 0x101403a895f0df6)) (q (w 0x21c423f804308de 0x171622f8471072e 0x16ea37dc2390ebd 0x186405d867f058a) (w 0xd3c1c345bb8ab2 0x934123828b12bf 0x18c16182210406 0x1ae434685630f8e))) (q (q (w 0x1b9c37686190d9a 0x16ec63583b30176 0x32ee23f85bb8086 0x2b2411081c912bd) (w 0x7cc30c82f905ba 0x19fc63586d10ab2 0x11fc0218cbb01ee 0x117c1f184bb099e)) (q (w 0xbe61cb887100ea 0x1962368c5c70ec1 0x2efa4afc5f106f2 0x18645fc83430672) (w 0x2ec1d984db0ab2 0x1b1c34186e90e0e 0x11bc20283e90de6 0x117c23883970086))))) (q (q (q (q (w 0x109420e8ba89977 0x11c417c8cbb19b3 0x11fc43885c508de 0x15ec32f42f988be) (w 0x32ee1bb85c5831a 0x31aa66dc06f0e39 0x2ec00386c104c6 0xf941f385c10c32)) (q (w 0x10141cb82f90b86 0x11fc021846f08e2 0x186217cc87108be 0x12ec63383b30af2) (w 0x66403146c187c6 0x136c1d683f503b2 0x1a3438486c11266 0x1b7435786e50d5a))) (q (q (w 0x2ec36d86e30dc2 0x10c2028b350736 0x3dc59a41d988fe 0x11fc021840503b2) (w 0x76657d887108be 0x31321facadf0b1d 0x2cd407b8c3b0c4e 0x1fb2371c4050086)) (q (w 0x1a0407d46e5945a 0x186437586f495bf 0x33ae1f184bb0766 0x11fc4388afb0dc5) (w 0x2cd20ecc1d908be 0x1b8e58181f3125e 0x11c2497c4af16e5 0xbe422f846f03b2)))) (q (q (q (w 0xb1452141d980ea 0x2a7a0ecc1d905f3 0xe0464a4a9f8d06 0x237420e84250a82) (w 0x2372676ca9d055e 0x1afa677c3ad03de 0x32541b28bd797ae 0x8946778cb7084a)) (q (w 0x33ce54e89c319da 0xbec36181c90445 0x109464a836906ce 0x3dc341867f184e) (w 0x117c23f804319e6 0x33b2679c4cb10e2 0x2f140314ced8572 0x309c677868d1a02))) (q (q (w 0x132c2ac83ad0fea 0x1a3434589788feb 0x32540d1836500c6 0x32dc20e84250a82) (w 0x10c54e8ced0fea 0x132c438845f08fe 0x2a4435f406399e6 0x2a41b4836705f6)) (q (w 0x10742128541192a 0x1a1c3418679184e 0x10c679806301ee 0x1014438845f08fe) (w 0xccc5ea4063872e 0x336437785bb0c76 0x309c43480488153 0xb1405480f70d06)))))) (q (q (q (q (q (w 0x101403a839700c6 0x21c422f847f0086 0x3ea024c4d30996 0x309c49986990006) (w 0x1b8a031c4cb080a 0x24cc65b80630006 0x101403a804919b2 0x21c422f847f0086)) (q (w 0x189c42d40498996 0x76402480a98fba 0x12622f846f08e2 0x7664418a15165d) (w 0x16ee3ba83170ff1 0x1862346cadf1591 0x232a34cc5c30b82 0xac435f47f58086))) (q (q (w 0x71c1a382ec8563 0x177c633893292f3 0x109437e4a91875a 0x2b7e32786510c6e) (w 0x19425e2c6e10735 0x71c43d4bd58bce 0x15243dc1cd05ae 0xaf43624cd98132)) (q (w 0x33ce20e854099db 0x33e602181cb1195 0x1fd4010868d044d 0x10c67c82eb05b2) (w 0x117c23f84710d1b 0x2fa430247f590e2 0xe6c2bc86e10e46 0x117c25d861919d6)))) (q (q (q (w 0x15e615781cd080a 0x136c38586df0735 0x1b741cd4723880a 0xd0439185790d7e) (w 0x71c0e68405112a 0xc16d82eb05d2 0x10c23784710fea 0xbe4438845f08fe)) (q (w 0x23ea2bcc0750092 0x12bc09f43e187c2 0xaf415986be8e47 0x1fd620485d0857b) (w 0x88a158c2bb0561 0x1afc15882850d0e 0xf7442742b18cf2 0x24b415882208577))) (q (q (w 0x11bc58e8470909f 0x12ec19986f891f7 0x2c760e588d48977 0x2c7422f8c2511f5) (w 0x12407c8b1d81ee 0x1bda2bcc57910e2 0x1b7c1a0837f037e 0xe6c17485410db6)) (q (w 0xb6c434841d084a 0x10c34680630006 0x132c438845f08fe 0x10c58e41bf89a2) (w 0x1a3417c81be8d1b 0x11c422f847f10e2 0x15e422f846f08be 0x31620dfc04900ea))))) (q (q (q (q (w 0xac4376894717ee 0x1a0c33f884f0d86 0xe5c13a82db05b2 0x11c43a182eb05da) (w 0x21c402181cd1506 0x6fc22f807508fe 0xb6456440498092 0x1360268214837f)) (q (w 0xac60c684390cbd 0x5ba2bcc03f14b5 0xec111468d812a 0x15e62bc84830082) (w 0xd2444a81bf070d 0x1b2c65a870b09b6 0x1c4429b850f0dde 0x101452386c90c16))) (q (q (w 0x11bc238817d12f2 0x6fe162825905f2 0x1b7e37e84091319 0x1b7a368c6d10eed) (w 0x6fa36fc2590972 0xc320dfc04908be 0xd3417646f78386 0xb6c341484f838e)) (q (w 0x1d0c175839717c2 0x26360e6846f08e2 0xe5c16d842319c9 0x117c23882eb131a) (w 0x6fc0e68579039a 0x2636024807508be 0x30aa52dc0f7017d 0xc0417f81f30c8e)))) (q (q (q (w 0x263461281be963b 0x107c2138ba8837f 0x2fde0f98584931b 0x3ec28786390905) (w 0x1f1c36487110d22 0x143e11186ef0d6e 0xcc428785390711 0x8c01081bd066a)) (q (w 0x1b1c36d839b0006 0x11c4202817d0dde 0x1f1a0dec45f08de 0x1a5401180210d6a) (w 0x15fc05d80fb1196 0x6f421184270906 0x6f622f84710c2a 0x15e45e286ab0491))) (q (q (w 0x10140de80050002 0x1d422f846f08e2 0x6f617c81bf0092 0x9264c684051885) (w 0x2b242be8cb51585 0x89c11184830572 0x8c01080fb0f8e 0x1a4449986b70006)) (q (w 0x92428586ef0d92 0x5f40de869900ea 0x11bc23884050092 0x1b84355424988be) (w 0x10458783358736 0x421184830076 0x924287c0011266 0x11bc238817d080a))))))) (q (q (q (q (q (q (w 0x6fc024845f0d32 0x2f2462e41bd837a 0x134431387e50f9e 0x13f422f846f0a6e) (w 0x141461d84ff0a06 0x6fc0248075037a 0x926086871c837b 0x278a31cc6e50ed1)) (q (w 0x6b4391469586b6 0x20f42dd86b58212 0x1b963f187750ff2 0x310a0acc1590715) (w 0x293a388c98d05f2 0x2bec341472381ee 0x2924285850f07d2 0x1c4638883630e46))) (q (q (w 0x1a0c01180210445 0x5f438842239892 0x117c2378471080a 0x29264c68c428e23) (w 0x1240df87110379 0xd8c39181828e23 0x99600582648307 0xd4249fc00b127d)) (q (w 0x2c0e043518016 0xdbe005836e8383 0x2882515c00b1455 0x2c0074a218016) (w 0x560058014801f 0x29ea00cc00b0031 0x2c5634a4f8016 0x2b1e0058bea94f7)))) (q (q (q (w 0x9fa57dc00b18e5 0x2c4b1427f8016 0x1c4610c87108017 0x18624b1c3ff0a85) (w 0x2b2431d838b05ee 0x1bd465082231272 0x134461386ef0a1e 0xbe423784710a72)) (q (w 0x140c0de81bf08be 0x86402484ff0a0a 0x134437142238e22 0x31244f5846f08e2) (w 0x6f4388822303e6 0x120a0dec21908be 0x40438e42238766 0x143e599813f05ef))) (q (q (w 0x18e63eb8639107d 0xc2a31dc00f0e65 0x108c62146e38232 0x1c461b086c28deb) (w 0x1407b82630445 0x63c14386c2800b 0x120c16e83030392 0x2d5c0f885791632)) (q (w 0x1ba4002867901f2 0x140c27f891f0dde 0xddc5d5865e800b 0x14dc31387cf0fca) (w 0x6fc12f8c3b1116 0x864024850509fa 0xe5c1ca8004831f 0x6f4024845f08da))))) (q (q (q (q (w 0x120e4c18f0432 0x864024845f072e 0x724268818f037a 0x63e13a834e800b) (w 0x1622f800508e1 0x86412f81bf1875 0x3c00c872a8393 0x313431381c883e3)) (q (w 0x6fe10c8005037e 0xe1a0e4c6270dc9 0x56616283f902b2 0x1bf451e84091379) (w 0x6f40ac80488447 0x140de82230432 0x124285888b0972 0x1c720acc1bf0432))) (q (q (w 0x2b1c00781bf8032 0x11c2111c455089e 0x6f422f86fd072a 0x86402484b9000a) (w 0x11542278a7684bf 0x6400a872c84c7 0x198c5ad43f9801e 0x1b9626b8a488af3)) (q (w 0x124445898d04bd 0x12e400286e50432 0x1610c80491116 0xe5c1ca8cbf0305) (w 0x1242858509037a 0x86400283630e46 0xbe422f847102b2 0x1403a875c800b)))) (q (q (q (w 0x56604183d28093 0x120a0c1c5b107a1 0xb5c5ab41bd8756 0x6400a863a84bf) (w 0x3c00c855a8c77 0x1cb61bc82648dcb 0x12249cc08b006d 0x26aa4c6c317062a)) (q (w 0x143e589bd835a 0x28f604183d493d7 0x6fe0078015037d 0x1b0a524c4af1819) (w 0x21ba53bc341068e 0x44c102871d06a2 0x22cc37b830d0232 0x82c2fc4b0f86ee))) (q (q (w 0x2cce63f89b29633 0x1d025abc19d0e71 0x23145e64b5b8896 0x2c6294bab907e) (w 0x2f162ac856c8017 0x6325e4c45b0aa9 0xde45a94bcd8af6 0x2fae0d4855296a7)) (q (w 0x3ac09a8c170905 0x30361bc8c54826b 0x305e00b800d0e55 0x52c13280910e55) (w 0x305c0b7816b029a 0x30ae31187ee982f 0x1e1a5a9cb531455 0x2bca629c1a5035a)))))) (q (q (q (q (q (w 0x156c49f800f0116 0x21f45f7831b0f2a 0x237221cc4390552 0x694605487d868e) (w 0x1dea579c31b0212 0x231c3ba4c55834a 0x269c0124c738c4e 0xde4050818b0536)) (q (w 0xdc1a881630116 0x3403c81df10de 0x312c08081070e3a 0x1e4419080d5034a) (w 0xe4c63986270f96 0x13f4002845f08e2 0x30ea012c88b09a6 0x11c2050c1210c4e))) (q (q (w 0x108c37e8163880a 0x117c3fc8775138e 0x271a4d3c88b0972 0x135c3fc87750dea) (w 0x189c44584b9134e 0x58c62146f5804a 0x222c25c845f02c7 0x312c3df49a7804a)) (q (w 0x2b1c03d855a938f 0x53c257854f027a 0x143ca827f0296 0x273407584c909fa) (w 0x3544e38d290846 0x27340758c53000a 0x234c44e49c78846 0x32c06c801b00da)))) (q (q (q (w 0x1dec3c38321137a 0x144e680eb138e 0x9444589a70846 0x189c41e48d38dea) (w 0xc8431389ea934f 0x22724dec005097e 0x1c74036889d895e 0x3ac25f8321138f)) (q (w 0x32c00284230906 0x189c22f89bd01b2 0x234c26b8c43134e 0x1bd4012888b0972) (w 0xdbc1a888e2804b 0x1425f46f586ea 0x238e3138b0e91a7 0x49a4dec6270f21))) (q (q (w 0x26f40ca89eb980a 0x234c4c686fb11c6 0x214257814091a7 0xbd405088d291c7) (w 0x64443f4025804a 0x67443f40a18ebe 0x154c22d873f11a7 0x231c3eb86630142)) (q (w 0x132427e875f0fc6 0x63a050c0251116 0x20041c6860b06ba 0xb2c056418f8592) (w 0x5bc0bc893f137b 0x1cfa587c08b02d2 0x1e4587cb0f031e 0x132408081070e66))))) (q (q (q (q (w 0x1b4c29c85370f32 0x134c3be81a5184e 0x1f8c00287b50a06 0x222c01287d70142) (w 0x69400287b51816 0x1f5c269877d0142 0x2b2602c0251116 0x6340af835b1a42)) (q (w 0x63c39f809911a2 0x34c399806d020e 0x14e429b84fd0192 0x6942818c270da6) (w 0x143da84d30efa 0x30ee44580250142 0x4040838b0f0e65 0x14dc3cc84c90266))) (q (q (w 0x140c61386d30a72 0x1ed4269877d034a 0x222c05087e3000a 0x943eb8c3b180a) (w 0x312e04d80ac961f 0x5bc01b893f046a 0xe4c0c7873f0116 0x132422f807908e2)) (q (w 0x1b4c29c85370f32 0x1df40d28503184e 0x1f8c00287b509a6 0x30ec602888b0142) (w 0x99211ac0250fae 0x6341bc893f13b6 0x1ccc0c7873f0132 0x9fc0a6814b046a)))) (q (q (q (w 0x1b4c0d28c3b161e 0x14dc29c8c270efa 0x13f43eb850309a6 0x2843cc888b0992) (w 0x310a0c7c0250fc6 0x198c5ae42358972 0x13f405087e3031e 0x286012888b0992)) (q (w 0x6340c7c20b0af5 0x231c3af8109198a 0x1824164873f034e 0x1df41bb865f0bba) (w 0x222c27e84d30a6e 0x2843e780050f6a 0x8d444546d3804a 0x2843698c4c846b))) (q (q (w 0x4344734025804a 0x32406987308143 0x239e16081d68da7 0x1d82587c3ef0fd9) (w 0xcdc52d4c05918e 0x11c401186790e46 0x117c12f82d705d6 0xb6463143378d46)) (q (w 0x159c2af82b705d6 0x177462e86030c12 0x117c23883770cbe 0xcdc602850309fa) (w 0x14dc268891f184e 0x222c25c850309a6 0x3d45b3455f804a 0xe0c36f46a38ee2)))))))) (q (q (q (q (q (q (q (w 0x84011812d05da 0x117c23887719056 0x1f4415b8cac980b 0x1da460281950692) (w 0x157e012888b0abe 0x30163cd893f182d 0x30343f887df1855 0x1fe43bf81a5180a)) (q (w 0xa4c1b547df8072 0x20041c68609065e 0x2ccc3e5436b8592 0xd045fc4b338242) (w 0x156433c82db05d2 0x30ac5fcc471072e 0x222c25c86f308be 0x5341324c058ff2))) (q (q (w 0x24fc0b7816b011a 0x30143f88c0d182f 0x1d043bf81a50f36 0x1fe427e84c906d6) (w 0xcdc29b85390dae 0x140c61384d10de6 0x12e401284d30abe 0xb340564c059116)) (q (w 0x5340af837904ca 0x41c04c8187031a 0x301406480d30e56 0x13f41b5874100fe) (w 0x1e6c36b85390a6e 0x143db877f034a 0x309c26886f3066e 0x12e4269855f0a06)))) (q (q (q (w 0x1caa602c0251116 0xe43ef80c901a6 0x132427e877f180a 0x309c26886f3066e) (w 0x94269855f0a06 0x10e23efc88b0972 0xdac0a5814f060e 0xddc13f818d0cbe)) (q (w 0xfbc3ca8c550212 0x1b5c29c85370992 0x1bcc19b87df1666 0x134c2818c2709a2) (w 0x157c44584b9004a 0x1cf2183c00509fa 0xddc0c6809906d6 0xdae62a855b101e))) (q (q (w 0x22bc0c6818f0cbd 0xc6c08481a506ee 0xc1c06480d306d6 0x1f7c36b85390a6e) (w 0x13443798337000a 0x134c25c8503184e 0x9427e855f1116 0x1e2c4f28c5c831f)) (q (w 0x197c0f5820b0bba 0x23bc0848377115e 0xcdc3ef818f0ef6 0x14dc2688c270de6) (w 0x13f4002850309a6 0x157c012888b0972 0x1efc587855e831f 0x58a183c18f000a))))) (q (q (q (q (w 0xcdc38441638972 0x12e40b182bb0e1e 0xb5c44a816388be 0x222c0c7830706d7) (w 0x1b443ba418f804a 0x19f41008294860f 0xe0c1bf83470d5e 0x109c38382d90afe)) (q (w 0x1cec17684230852 0x1bf426d812d05d6 0x101401080230002 0x117c18384711056) (w 0x9444584b9000a 0x1f42100c18f0a6a 0x1e040448429856a 0x1a7c0a4815b04e2))) (q (q (w 0xbb401186790d1e 0x3bc1a4819518e2 0x310c211848301e6 0x12e422f830708e2) (w 0x135c012818f0a6a 0x1fe2100c88b0402 0x12bc5ac44398af2 0x8040d6818e8a6f)) (q (w 0x1f2c2e387b68abf 0xfbc21c4579800a 0x13f4100855f0af2 0x8060c7888b0992) (w 0x63c29a81631115 0x75a0b1c0250402 0x1be435286190ac6 0xd3452d86830ce2)))) (q (q (q (w 0x11c4011834502ae 0xb5c0b188d505d2 0x117c012820104be 0x9644584b9000a) (w 0x55e1b9836d04c9 0x12f4042890f0285 0x189c4334163918a 0x1dc2100c025031f)) (q (w 0x117c238888b118e 0x9c40538088868b 0x5241ad815b070a 0x82c347869f0626) (w 0x15fc01088550cf2 0x185416c812d05da 0xd1444a81950692 0x120c07580f301de))) (q (q (w 0x101411a8423084e 0x231c10087e508e2 0x222c25c845f0eee 0x943fd80050f9a) (w 0xd041a388c28113 0xd6c053c3890716 0x34c064871f0142 0x189c3c987e515e6)) (q (w 0x140c269853909a2 0x2243fd831b0972 0x9400287cd10ce 0x6b441f41499116) (w 0x56e01280890292 0x135c0b1c1630f25 0x1fec18d84b9188a 0x143e680890292)))))) (q (q (q (q (q (w 0x8d60ad888b004a 0x5243fd831b02c5 0x143e6808902b6 0x244442a4149804a) (w 0x225433b8615150e 0x3ac0a4834908e2 0x1f9411a84230906 0x224090831b0402)) (q (w 0x143e6845f0ff6 0x189c3f24089804a 0x1344613891f066e 0x222c25c850309a6) (w 0x526044802510ce 0x524100836b0fc9 0x9644580250112 0x117c6748b4508e1))) (q (q (w 0x150420e8c268113 0x1bec0d081498112 0x117c445887108fe 0x8c495415b804a) (w 0x150402b863282c7 0x2fe445a4201825a 0x240c1c98cb707a2 0x15040f2843d083a)) (q (w 0x11ac3178479096a 0x117c23f83ab0a6a 0x1daa11ac4d10996 0x20c1eb85b514de) (w 0x8cc5e142718726 0x240c1c9808307ae 0x8d40d18737116e 0x12d402487611116)))) (q (q (q (w 0x14d4235862f08f2 0x11fc02183ab01d6 0x940ad887108be 0x6840a4846e82b7) (w 0x117c438847f02b6 0x17d45124149804a 0x18fc37d415b8a62 0xd160128149066f)) (q (w 0x68c21e81590e6d 0x11b429f853d0726 0x18bc23c84b508be 0x5661d5853508d6) (w 0x21dc481838304e1 0x14ec0d1873711aa 0xeac1a28159046a 0x18fc43880f908fe))) (q (q (w 0x11ac02484b50292 0x94317845f08f2 0x12ec30c41498a6a 0x23ec0acc6830ac6) (w 0x21dc23888d50046 0x30b40ac423585ae 0x56623882eb05d2 0x1f8c06a86f51781)) (q (w 0x1f2c3d887f90f22 0x189c3da427191da 0x1ccc10488ae868b 0x69460580d30192) (w 0xd3607586270f9e 0xd341b5c6270ef9 0x3ac4768271068a 0xd360d2883884e3))))) (q (q (q (q (w 0x3ac3e587910fc6 0x1f6c43486f2870b 0x15741cb87fd0cf2 0x188c3ec43ef88be) (w 0x11c439983ef0873 0x10c60580d30192 0x1344265845f08fe 0xd141a681a501ee)) (q (w 0x134c13880eb070a 0x9443880051116 0x26c46643ef8292 0x5ac13f893f0caa) (w 0x54399446d834a 0x52c0a78457149e 0x18242368875055a 0x21a4212873f0fb6))) (q (q (w 0x1bcc51b81a30836 0xeac33c868303ca 0x6943cc84d10086 0x3dc23880850726) (w 0xd3422f847f0996 0x134c1388385068a 0x21c4075888b0992 0xe5c21c453d800a)) (q (w 0xd3422f84710a7a 0x222c2698385068a 0x14f6002887101d6 0x1540d180990e7d) (w 0x1ccc21e82330a82 0x34c06483d307ae 0x2a2afc0850272 0x1bcc43487db0b62)))) (q (q (q (w 0x19e41a98359127e 0x117c2ae83971852 0x157c29e84390f32 0x6941f784710726) (w 0x11fc02183ab069a 0x3dc26884cb08be 0x134c1388385068a 0x21c4075888b0992)) (q (w 0x2e0028149004a 0x3c00c80150035 0xe14005836a84e3 0x222c2698871000a) (w 0x255a005c0250292 0x56c00a434d8346 0x23c045855b04ca 0x5340a5814f011a))) (q (q (w 0x56e3ca816b02de 0x14c405784570029 0x23340c6852902be 0x34c064855b0132) (w 0x11c433b833f02b6 0x3ac0908377034a 0x1cf404087b70992 0x11fc02183ab069a)) (q (w 0x134c3bd887108be 0x8d20adc0051116 0x10c0ad823581ee 0x2c22f847f10e2) (w 0x56e0a480251116 0x2d40b782cb127d 0x1fba1a9c457011e 0xf5465b85b517f2))))))) (q (q (q (q (q (q (w 0x15040f2843d083a 0x11c41c9847f0756 0x2fe4031436b88be 0x109465b83858de6) (w 0x14ec33b83830c12 0x11c426884cb0086 0x6c44cb8a2087df 0xf542da874b0f4a)) (q (w 0xeac042836b0636 0x2fe421e84710726 0x150420e81e5196e 0x3ac1f7845f08fe) (w 0x21c402184d10996 0x222c005845f08fe 0xd340ad81490242 0x21c40218235004a))) (q (q (w 0x222c005845f08fe 0x2fe43c4436b804a 0x10741ea8cb70b6a 0xfbc2a081e5087a) (w 0x132c1d584710726 0x134c1b5808509a2 0x117c23f88710086 0x484012888b0016)) (q (w 0x2c11a815b0292 0x21c423f80431116 0x20ca005c02508be 0x7142b541498c56) (w 0x8d60a5827e82b7 0x1d6406780df0e5d 0x3ac45982f084ff 0x30721b5c02510e2)))) (q (q (q (w 0xdac3e7887101d6 0x116c51e436b804a 0x10e64c682f087df 0xcdc005836b189a) (w 0xc844714337804a 0x9243fc436b897e 0x14075836a8493 0x32c06c89c686d7)) (q (w 0x3ac25f832106d6 0x269c4388627000a 0xdae012800b066e 0x1f8c331852316b9) (w 0x222c264836b0fae 0x23ea19bc00b066e 0xbac0ac836b8046 0x14f61198312897f))) (q (q (w 0x20c096819d0e91 0xe4c29e83d700ae 0xeac1bb88b308e2 0x21c43f680eb08fe) (w 0x11ac25a87690c7e 0x94317845f08f2 0x14f600580050f7e 0x11ba2afc6d31815)) (q (w 0x1efa25fc471097e 0x2c29e8005161e 0xd1c0e982e68a7b 0xb5c07b84be8c67) (w 0x11fc021853d0cab 0xcdc012845f10e2 0x1a3e311876a8a7b 0x1a7e3ba846f02b2))))) (q (q (q (q (w 0x2ff2183c3070a79 0x116c32087410b92 0x2d4c2a98359087a 0x1e6c075877f0352) (w 0x192368c5230cc6 0xb5434486c30852 0x8c58186750cfe 0x65416c82ed025a)) (q (w 0x1b44214c8950692 0x11fc02180050ff2 0x11c423784050992 0x1b4643880ef08be) (w 0x2f0c119823107a9 0x11c41c982231166 0x148c1bb8189029e 0x117c1d587910352))) (q (q (w 0x11fc07580490b8e 0xc1c368887108be 0x10a401283370a7a 0x11c4202830701de) (w 0x11fc021800508de 0x9419b887108be 0xb5c07b869e8093 0x11fc02180490c7e)) (q (w 0xcdc012845f10e2 0xc1e1a486768093 0x11c4021812118a6 0x54372442988be) (w 0x15e62bc853c8d3f 0x1b460908c7f17a5 0xc6c0f8c01503e1 0x15440a189f30a2a)))) (q (q (q (w 0x198c04284af18b6 0x11bc26480eb0da2 0x11fc214857908be 0x14f4024802510e2) (w 0x2e19b845f0016 0x12601183471921 0x3dc46a82e902b2 0x11bc238800b05ae)) (q (w 0xcdc438847f0086 0x2e012800508be 0x2f420acc4d30f25 0xe5c64e4337918a) (w 0x14fc0448c268853 0x26c05740898342 0x2c0c787e48a7b 0x12d40d08200831f))) (q (q (w 0x18bc23c846b107e 0x11c41c9847f0756 0x18222bcc45f0eee 0x67422686d78bc6) (w 0x1b0c5448cab0716 0x23ec33f870305aa 0x14d4238840519d2 0xb6430a846f0af2)) (q (w 0x21c407980ef097e 0x1ddc23f83ad031e 0x12fe012845f0016 0x6742da8a3d0ead) (w 0x841cb812d1096 0x12dc13184bf0726 0x14d420283ab0dfa 0xeb400287cd08e2)))))) (q (q (q (q (q (w 0x117c237857908fe 0x98e012800b0eee 0xd24267816305d9 0x9443880f304c6) (w 0x63c238846f080a 0x58e005877708be 0xe5c635841b0bf5 0xc4c425858f06e6)) (q (w 0x21545f8820b0b62 0x11fc1d5847102c6 0x21c407580f301de 0x117c3bb863f0ff6) (w 0x2c00287cd004a 0x4ec0d2879282c7 0x2eac042888b09a6 0x3ac0b180050f9a))) (q (q (w 0x63e005802510e2 0x63c26980d50f25 0x1f340b183211756 0x9443880eb000a) (w 0x63e22f846f0016 0x98e1b082b70715 0x12de49f8a0304c9 0x101402183ad0709)) (q (w 0x117c23784cb08e2 0xc6c48888550242 0x117c23f87fb02c6 0x63c3f2887101d6) (w 0x2c00287cd004a 0x12fe16487d0870b 0x6cc0db87930eae 0xe1441f83370322)))) (q (q (q (w 0x143e687fb0636 0x1f9443880eb02c6 0x19540058025031e 0x21c422f847f0086) (w 0x94005818f0fca 0x9614581fe8017 0x16d43f8822b0fdd 0x8d20b1c3d70b62)) (q (w 0xa3c0ff418f8202 0x8d62578bbc8457 0x7fc35b86eb0765 0x15f41478045066f) (w 0x117c2418c690606 0x1400583630a16 0x15e62578b96870b 0x63e0d684f5031d))) (q (q (w 0xd1600283450f95 0x10942be828f066d 0x141b1865112ee 0x21c422f847f0086) (w 0x46439843378016 0xe5c40d46558226 0x1b9659f800508be 0x212236cc9110db1)) (q (w 0x1b941f446f58c4e 0x1424238888b080a 0x1b9622f800b0a16 0x206c37dc1951689) (w 0x11c420283e90dfa 0x1422f82391116 0x2c28585090a0a 0x1cee2f3864c8e0f))))) (q (q (q (q (w 0x7223b8c1571989 0x1c1c090800b0a0a 0x20f40d686d08393 0x1f7e042889c8da3) (w 0x189c368480f8e62 0x2cb2415c1090da3 0x1cac0d68085095e 0x32c06c882b0fda)) (q (w 0xc8400585050392 0x20ca0e4c707068a 0x1a0c1cb862b11c6 0x222c238840507d2) (w 0xd14190850508be 0x3e407583630e46 0x142c38381c9070a 0x522415c00b0a12))) (q (q (w 0xc84407806d113a 0x10141f48683072e 0x32c06c888b08e2 0x1c8c07580f91056) (w 0x1c1c0e48363070a 0x117c28285090a16 0x1b420a4c3450016 0x7f44f241c981d6)) (q (w 0x186459783650c8a 0x3ec03180bb0ab2 0x107434986b3196e 0x302c0c8854103ca) (w 0x11c420281c90996 0x10c07580051116 0x524438845f08fe 0xd1419081210016)))) (q (q (q (w 0x3ee0e488708177 0x1e2c0e4c35b165d 0x1dfc00d89110142 0x32c06c80fb16a2) (w 0xd1419080bb01aa 0x2c0a4887101d6 0x1db44c689108177 0x3ac36c40fb8ec2)) (q (w 0xe5c37a41e590e2 0x24ac37686c08d27 0x794349881b10ba 0xd14002862b0472) (w 0x117c23f8043153a 0x10140a480bb10e2 0xbc4481800b1116 0x8e631b89d883cb))) (q (q (w 0x2ffc42c42f18dfa 0x1b0426d892b0696 0x232c376870f0d12 0x1a0c33a885d153e) (w 0x117c23f8043153a 0xbc61d682f08d27 0x1d820f2c43903c9 0x3ec4c68a910fce)) (q (w 0x79400180ef0ec2 0x117c23f80eb068a 0x10140a480bb10e2 0xcdc481800b1116) (w 0x9ec0f440bb8292 0x3ee11f8a79016a 0x5265f882991911 0x143da88ed14bd))))))))) (q (q (q (q (q (q (q (q (w 0x2c28287d70f9e 0xfbc39f41e58176 0x1bf437d87aa83d3 0x1d7c44586e5080a) (w 0x1424285890303ca 0x79605d800b0a0a 0x1f9c633843d18b9 0x21425787ff07a6)) (q (w 0x1f6a13dc9110fb6 0x21c407589110fce 0x143da87cf11da 0x18c00580bb03ca) (w 0x222c202827b0fae 0x23b448887db075a 0x10c1d580eb0242 0x117c23f839310e2))) (q (q (w 0x143da87cf0016 0x18e0f289030176 0x1f640ce85b503d1 0x1a4c0108397025a) (w 0x11fc1c983ab0fae 0x101407787b508be 0x2240d08cf283d3 0x11ba044c45f08fe)) (q (w 0x18c3af808903d2 0x117c0f288711206 0x18e00280bb0016 0x1c2c400819909b5) (w 0x101422d86cb0e7e 0x6b4445847118da 0x1f5c07a875f095e 0x1414284850b070a)))) (q (q (q (w 0x18c1b1833709fa 0x18e005845f0176 0x3ea05dc27305cd 0x99207dc08308b6) (w 0x297a0f2c15712b6 0x28cc1c341e98636 0x9ee16a8cb518de 0x18121a2c199097d)) (q (w 0x9ec1cd43858bce 0xbb430882d90046 0x1bbc0318349112a 0x142c20286c70db6) (w 0x101437e800b0a12 0x2c28585090a0a 0xfbe445827b9206 0xbb221cc4050df9))) (q (q (w 0x23ec096802306fe 0x117c5b580ef1606 0x25d4349c043080a 0x1b060218895060e) (w 0x1c1444182bb0765 0xd1c65a8c930dd6 0x2b7c1b286930cee 0x2c0028a9d0d82)) (q (w 0x10c29a840500c6 0xfbc438845f08fe 0x267432842bb9206 0xd1c33b46c7996a) (w 0x1b1e20286ef0d8e 0xd6c0d280a10abd 0xc6c265878715be 0x10c1d686c68abf))))) (q (q (q (q (w 0x82c2a088348d8f 0xd6c174830b06fe 0x109432586510c22 0x157c3638cb7083a) (w 0x4842028a9d060e 0xc1e02180eb0636 0x31e40e0c36d0381 0x1c721b6c0a1187e)) (q (w 0xc1c23f455f8192 0x18c005845f10e2 0xc1e15d890307de 0x10143b4869315bd) (w 0x19441bf86768d27 0x32dc20e84250a82 0x132c04484258d8e 0x101454e86c10d26))) (q (q (w 0x21c422f847f0086 0x240c15d830700c6 0x1bca044c00b07de 0x133c65581fd0d66) (w 0xbc459788830ab2 0x16d43f887ef075a 0xeac02183d70b62 0x14d4257887108fe)) (q (w 0xfbc005800508be 0x21448184050726 0x2a7421243078112 0x109602184cb080a) (w 0xc1c3f6887108fe 0x18c005845f0242 0xc1e044890307de 0x67c3a0808302c5)))) (q (q (q (w 0x1fb425a84cb0402 0x3cc23f83ab0576 0x224183876110e2 0x11ac4818393080a) (w 0xfbc317845f08f2 0xaec23740899116 0x9bc0eb416388be 0xaee17582e90403)) (q (w 0x1d400584251205 0x1efc1f7887108fe 0x224031845f02c6 0x2e22f846f000a) (w 0x18e49e822b0ca1 0x11bc005827b066d 0x1604426400b88be 0x17042df81eb0416))) (q (q (w 0x21c4075831100eb 0x226002800b0f8a 0x1932054c0a90015 0x170c2e3885f143a) (w 0x1f143f980750b7e 0x14145e5885e82c7 0x8ac0b188368457 0x143e2807510b6)) (q (w 0x170c30c82d70fe6 0x2c22f80a90b82 0x186416b87f30112 0x2a42e0845f0b86) (w 0x1c3c1f040898016 0x49c01081951036 0x19341ad8d190252 0x16fc41b85c710be)))))) (q (q (q (q (q (w 0x1dbc238846f00ea 0x1fcc044885b11ea 0x170422f861905ae 0x170c05480050f8a) (w 0x3ac5e141638016 0x217c13dc1270457 0x1d40b185050a72 0x1dbc3e287f308de)) (q (w 0xb5c002808911ea 0x170422f85c30c32 0x217a044c00b0152 0x21c432580eb1786) (w 0xb5c3f980750112 0x16fc2e1845f0c32 0x1400587c50b82 0x4245e740058152))) (q (q (w 0x1d60ab830e8017 0x1f5a044c2990b19 0x226c44c40a9934e 0xc1e25688b082c7) (w 0x12c409f43378cca 0x105c01b43e18366 0x135c043815c87df 0x5762bd818a810f)) (q (w 0x99220bc4b317a1 0x234c3a9442597ba 0x19de1ca86fc8af7 0x2ca0a8c151163d) (w 0x1ee2349c265059a 0x177c4f746c18a52 0x16c41de80328d8f 0x10961a884248d97)))) (q (q (q (w 0x1b4603c806d0e39 0xbce06a835105e5 0xbfa017c217005d 0x51c05f46958d2a) (w 0x1b6e563854e8db3 0x11c2372c3ad0909 0x134449586f5872e 0x68422f8c970a0a)) (q (w 0x178c0fb85808df7 0x139427980188e0f 0x1eae0a787b88e17 0x108630584210c09) (w 0x197a3f3c0051135 0xa9c49f45f58bea 0x206e27a8b8c901f 0x1f9e3f380051131))) (q (q (w 0x20ae1d6850b08fd 0x1b0241cc5ef1861 0x1443146c18a62 0xe1615b838490b3) (w 0x217643b8a5f0ff1 0x21a61eb83ab08fd 0x1b4242ec85d0fcd 0x12c40a183e10192)) (q (w 0x41c17b43e18366 0x6cc25e83e105ef 0x1f9c258885d0ec6 0x22e44ff808887c3) (w 0x10ac1e040898416 0xf061c983d707b6 0x1c7403e80891462 0x1b4623c81130232))))) (q (q (q (q (w 0x21764c9835b1101 0x12b404488530da2 0x19943f388670b6e 0x1b4642c87e712ca) (w 0x11c244cc5dd0b1d 0x46438e807d0782 0x224429885d0226 0x219c22f84790b6e)) (q (w 0xf0642c84ad0cca 0x11ba372c50b0dc9 0x11c41ca86e50dfa 0x117c2db808910a6) (w 0x22643386370a6a 0xc442ef81eb13c9 0x224075891110a6 0x219c36883490782))) (q (q (w 0x2263f388590cca 0x1dd40448ba70ff1 0x199443387e707c2 0x2e9c3ba408990b2) (w 0x22418e83250ff2 0x216433287e710ce 0x14438e40899092 0x7841d2857080a3)) (q (w 0x7841d283ef0b6a 0x32740118a3083c3 0x216430e80888783 0xf8625e871c8113) (w 0x5840a786db1015 0x58606181ad01a6 0x19aa1f7c0890cdd 0x68c4db44bd8112)))) (q (q (q (w 0x105e0d284168da3 0x142029c0530721 0x26b4060803301a6 0x11ac04284b30b6e) (w 0x105c22f894d0f22 0x20f422f894d0f22 0x1461f783250112 0x1443ba81a112c1)) (q (w 0x1bea20bc089107a 0x14fc0d0812701e6 0x105c45984bc8db7 0x1fe220bc3ef063a) (w 0x68420b84bd90fe 0x22441e80510eea 0x32ca028c3ef0c3a 0xa5c10b4089834a))) (q (q (w 0x1c7210bc2450482 0x237214bc1130232 0x10d41e943ef8bca 0x10d62b18470882f) (w 0x256a2b1c19f136d 0xdcc18946e586e2 0x526105814906e7 0xc1a37dc31d060d)) (q (w 0x228c2a84307864a 0x144183877490bb 0x2f243aa430790b2 0x21c40c8819d09fa) (w 0x1fe425680f5024e 0x216402883070df6 0x1bee1bb89ce860f 0x196c07584fd10e1))))))) (q (q (q (q (q (q (w 0x26e244ec3771166 0x21640288775064a 0x68428286da915f 0xc1c41e889d10ce) (w 0x2164028831d115e 0x2ee40e082428db7 0x82c45c830d0792 0xc745f286db10a6)) (q (w 0x12f442c85b700a2 0xc1c41e88af0342 0xc1e30e884880a3 0x2262028c85900a2) (w 0x2eb43ef44bd8756 0x297c3fb82d706c6 0x202a36dc7e7000a 0x302c65980c906da))) (q (q (w 0x26721b6c109034a 0x190c336485989a2 0x141459746db8db6 0x227622586089133) (w 0xbac47d802308e1 0xd844a888dc915f 0xb5c319888906ba 0x1f9c22f850309fe)) (q (w 0x1fdc07588711163 0x211a45ac0050212 0x14445a88b78c46 0x22cc43248b5800a) (w 0x198c41d88b51187 0x1b6c028800510ca 0xd840fb8304918b 0x12ec34186c501ee)))) (q (q (q (w 0xba4616846f0682 0xb5c22f86190c66 0x2144182c5590fce 0x202c01c87fd118f) (w 0xb8c6058cb30192 0x25343c7855d116a 0x198c41d88c50fee 0x1f9c02886db10ca)) (q (w 0x1e3c0d2800508be 0x198c41d845f129a 0x1402886db10ca 0x51c34d86a48db7) (w 0xd1c1a081d70996 0x11bc00180f7017e 0xb5c45782e905d6 0x14205fc45f129a))) (q (q (w 0x1b6c34dc8470c46 0x1b6e0028773000a 0x18a45ac09d0165 0x18e33a86b106c6) (w 0x2254238867708dd 0x10a61ca84288cef 0x142c16b845f0ced 0x3dc45748c58a12)) (q (w 0x117c462888901f2 0x23161b187e705ae 0xe5c597821900c5 0x3e43f3845f08e2) (w 0x22bc1b1887101ee 0x231443880f901ee 0x117c41d866310ca 0x1b6c47b82d700a2))))) (q (q (q (q (w 0x18e00287730fce 0x1b6c3b988b111ed 0x1a0a458c00500c6 0x3e407b82370dea) (w 0x23dc22f88b1046f 0x13fc28187730db6 0x1434d800500c6 0x11b41a987aa8d37)) (q (w 0x2b440d280850f5a 0x1b944eb869286a7 0xd4c2988451013a 0x21c40758bb70ea6) (w 0xd4e0d280850f5a 0x34c40586cb118d 0xd4c07c81390192 0x214028846b10e2))) (q (q (w 0x23dc22f894d0f1e 0x1b6c33686430d36 0x18c29a80050ee6 0xb5435f43538aba) (w 0x3dc23883970cf2 0x11b622f87e710e2 0xd8423680f910e1 0x1a6c47b835306ba)) (q (w 0xd4e00287730db6 0x86443880f9017d 0x1b1464b89ba88db 0x11b2349c34706fe) (w 0x23dc031869b06a6 0x143f387730db6 0x1a7436c867480c7 0x11c21a9c0650d12)))) (q (q (q (w 0x10a633b82db0852 0x1bf2236c7e708be 0x11c42378395173a 0x18c22f846d01e6) (w 0x198c43285090a16 0x19de00280511076 0xbb416d84d70781 0xf061a4889508de)) (q (w 0x135e238843908dd 0x142c3f3845f0782 0x20ec33188650a12 0xbaa1e0c00500a2) (w 0xe32024c2e90092 0x65435682ed11ce 0x101421c83e90692 0xf04000847108de))) (q (q (w 0x219428585090cee 0x86422f883b0cc6 0x1f9c031800500a2 0x11bc1cb88448783) (w 0x2d3433bc45f08e2 0x1a6e1e080630a06 0x18a34ec0f3024d 0xf62356c3c1169a)) (q (w 0x82c2fc842f0866 0x22cc5e18231040a 0x3d43fb89810b6a 0x1a6c42386ad01d6) (w 0x14d428284b510ca 0x11e423584fd0782 0xf060318121000a 0x136c2f287050b0d)))))) (q (q (q (q (q (w 0x225426d44398872 0x11bc1cb8ce90e1e 0x10a41ee845f08e2 0x117c3f3887101e6) (w 0x161c308864a8b0f 0x1f9c22f84290bca 0x193a214c87101e6 0xe5c33f82d5196a)) (q (w 0x3cc077845f08e2 0x1f9c43884290c6e 0x117c02484708853 0x219421487e70432) (w 0xf04028883b0cc6 0x1403180f301de 0x5244ec88508093 0x3d43fb80490c22))) (q (q (w 0x10a4423887101d6 0x14441d866310ca 0x12600280630782 0x19dc2c3c43f0a81) (w 0x68434dc1270342 0x18c02483c10d5b 0x3cc0778b028783 0x11c42378405025a)) (q (w 0xf045a6845f0342 0x2172024c0630092 0x1dca031c4f50366 0xf06002883b03d2) (w 0x18c36cc8950f1d 0x1f9c1e087f705ae 0x13f43b9804900a2 0x1ee2031c0051076)))) (q (q (q (w 0x27cc2a88b1b09c6 0x321a1e0c1ad1146 0x28a236dc35d06c2 0x219454087f705ae) (w 0x1427e80490a0a 0x2a043fb82370fce 0x141428184ff10ca 0x12422f84fd00c6)) (q (w 0x8de4388063800a 0x1b9641d88a313e5 0x1bd658d85170f71 0x6b445186e51036) (w 0xb5c36c883b0ee6 0x1443f381e90fee 0x1441d87730092 0x1eae0d2878e8dfb))) (q (q (w 0x28240dc2c91655 0x202c3fe88510392 0x1e3c6598c0b0192 0x1f9c171886516a2) (w 0x22620e4c0050aba 0x21440e487f706c6 0x32cc064880b0ffa 0x1e3c2ae82e31816)) (q (w 0x143f3886516a2 0x309c2f28c948393 0xe5c237868306c6 0x23dc48180f901ee) (w 0x2116002886508be 0x1e3c42281a50391 0x3ac002886516a2 0x1c461ae87108393))))) (q (q (q (q (w 0x13a43608b890f71 0x1fda422cc2909f6 0x2fca42ec00514e6 0x226660580890ffa) (w 0x32406986cb1015 0x226442280850272 0xc14428895f127e 0x21744a680f90f1e)) (q (w 0x1f9c171845f08d6 0x12400287ad00a2 0x72432180eb0aba 0x4e44a687aa8273) (w 0x1bf411b800508be 0x18e002877300c6 0x4e641d83c10ee5 0x228c09c86e50de9))) (q (q (w 0x4e641d8773035a 0x22da0e4c4f50db1 0x18e002805100c6 0x1d4c236819d0d39) (w 0x142c284855308b6 0x13d4031804909fa 0x1441d81a900a2 0x1442e388650852)) (q (w 0x8de002883b00c6 0x49c096805b19d1 0x6541a4808707d2 0x19ea043c5090a16) (w 0x21c3a981af0f5e 0x10a43c7845f09fa 0x12402885c710ca 0x1411b87e71076)))) (q (q (q (w 0x141434d408780c6 0x143fb80870342 0x81458c423780c6 0x14c45a680eb1786) (w 0x219454083770cb2 0x21c0318049046e 0x14445b80050fee 0xdac1764087800a)) (q (w 0x7c17642379462 0x13f433d857a860b 0x22521b5c83b0352 0x7241b543c185ae) (w 0x1e3c31f82d71076 0x3d45a681c98782 0x1240028051010e 0x142024c7e700c6))) (q (q (w 0x2442028c0490c36 0x12c42aa4063863a 0xdae2fe889e810f 0x21ea214c0f51699) (w 0xd8c65e446d8396 0x120407581d88af7 0x18fe0e6856a8bfb 0x196625985b30c69)) (q (w 0xaf234dc19f1735 0xaf63e382270d66 0x1d0a34ec84f0f39 0x99236cc2ed1202) (w 0x159423846e592e2 0x1bf603d8cd48deb 0x20ca3d5c5a9164d 0x21447f47af8b46)))))))) (q (q (q (q (q (q (w 0x1f9e2d3876a8f8f 0x1d0e2378a5d0e85 0x1b92422c3b70b1d 0x23ea372c313041e) (w 0x2d1459a484f85b6 0x80443b485d9206 0x1594481420191aa 0x2266002887b91aa)) (q (w 0x170c2e08b4f0fb9 0x2102451c45f0d46 0x1c436548b18b3a 0x23160ab86e48d97) (w 0x5bc0a780950f71 0x232e56888c782d6 0x2d0a466c59b1519 0x1e1a469c22102ae))) (q (q (w 0x7ac25e48e3832a 0xdc61b8872c897b 0x2ba396c1911389 0x16943a148e788a2) (w 0x2bc14d82ce8e87 0x23b62208540859f 0x30c0a78a4f01cd 0x175413c828102da)) (q (w 0x4240a140c3834e 0x67409648ef863e 0x222a47bc06111eb 0x19fc53b48fb8dbe) (w 0xfbe2f383ee91ff 0x25e04b825706f5 0xd0428283650d25 0x24061a382e88d27)))) (q (q (q (w 0x8da487cb3712ea 0x3cc077890f0d26 0x253c64b812709a2 0x1a4e282845f0342) (w 0xdca487c0590255 0x142426b4373841e 0x1924304492b8a16 0x254615b8a76929f)) (q (w 0x186c3e4862314a5 0x1fdc0d089ea92b7 0x25c6090832d0852 0x1ee436085ef1301) (w 0xfc2360c4e909f6 0x5bc463814b0122 0x1b941088c7b02d6 0x69408487ad0626))) (q (q (w 0x231e19f891a8dcb 0x1b061bb86c10dc9 0x231c36088d50fed 0x211c0e689710ee6) (w 0x1f843e4894d0f1e 0x1b06311861b08be 0x15fa168c5e105a1 0xd04168894719de)) (q (w 0xb1464b891b068e 0x7342ac856d072a 0xd041688ba88dcb 0x132c29d82ed068e) (w 0x15642b683951116 0x2f344c0453b839a 0x215c29d86e49117 0x22dc3f087c910a2))))) (q (q (q (q (w 0x14ee30d895b0d82 0x1b061bb81091115 0x13ec22b808f0831 0x1fda2e9c5d3073e) (w 0x198c09c85c70392 0x1f8429d81c99076 0x1d0a29dc61b10ca 0x22dc22f891b067e)) (q (w 0x1b9632185350cda 0x1dc187817f015d 0x5bc0b6814b01ce 0x3ac03a8359011a) (w 0x55427a88fb10e2 0x116c2d282c508d6 0x33343c7417f835e 0x23dc3a9817f0e87))) (q (q (w 0x20ec3d68773065a 0x215c61287f70dca 0x186c3f0853b0f92 0x584140816c82ff) (w 0xf4c04f854503ca 0xef4108839300aa 0x176463d847100de 0x4240d6855d0f5a)) (q (w 0x60405782d282c3 0x31ec0b6828300de 0x145c3dc88cb012a 0x13d40d685450a42) (w 0x232c0af84c6812b 0x115422782830f72 0x25429b854f05a6 0x4240d687ad118a)))) (q (q (q (w 0x2db40f3816109ea 0x13d408481ad0aba 0x228441d845f0c7a 0x48409c8c250fee) (w 0x1f2429d86e502fe 0x1f243a1861b0fc2 0x25ba04ac61b0fc2 0x25445b413981a6)) (q (w 0x2e7c2fd40958c36 0x162c2c8820f15fe 0x319c5bb8cee82bf 0x2d2c2e685cb14d6) (w 0xb1442b81cd128e 0x177c3e4859f0fc2 0x14ec30d809510a2 0x5fe22f892a82c3))) (q (q (w 0x32d43828c6709b5 0x11c42378405165e 0x117c1a4834702fe 0xbc423f41e78bbe) (w 0x5fc238846f080a 0x72c499417f88be 0x1014267882b05da 0x215c22f847108de)) (q (w 0x21440b081e702fe 0x1f2442b86e5012a 0x25630d853b0fc2 0x2f7a0b0c057044d) (w 0x1264632417f81ae 0x28618d80a083cf 0x30fa140c3151221 0x166c4a142838636)))))) (q (q (w 0x125e24b8cdc85e3 0xbe2267c31b18f1 0x6dc29b453b8b52 0x17662ce8a188a6f) (w 0x296a31ec5a1198d 0x440a842df85be 0x54603e81e08023 0x195a0c7c017031d)) (w 0x16fc16841e18b7a 0x195e0fb893a85a3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,220453289377796),(5,8302007711856162185364),(7,119860593524869),(8,8302021209458690121872),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,10847144917140509089798),(21,7969880750134456926341),(23,4665409825786960047547857780129925),(25,70126110225840184721842312),(36,9150346227178059522133),(37,127558852092039),(38,1035923583082487951),(40,761166618121920597),(41,7342632904284024488068),(49,1121523313090568342),(51,972878684850626695),(58,828762948294164630),(67,77380439947316950446899353),(68,6789163013784072274053),(74,9334863241596990316629),(75,628935202221249512693071716484),(80,855784545856987271),(82,2150185509078721687464053985058853),(83,32039854985043497386942496),(84,15033172020),(93,490925348289396781),(95,247617327518318014771226804230),(97,344405138166019909363849501473226796212369),(99,118209647976595),(125,38552236824279618729385960291882475665),(154,574463422419562005420531441746),(156,66497856775238581711151237),(164,9371986446864738492566),(168,1135033011521355909),(171,105015642783906),(172,9371648620262064889941),(173,743153319124181090),(174,8818579617206003564698),(175,5152306513329520812618837724160160),(176,617050326775963684),(177,983092),(186,8228238735114278961292),(190,6376087637),(191,707149264137011284),(193,8523368653935823323305),(194,47831507476487),(199,76472860125343903806292115),(220,8412530502476195242009),(221,139102919516317),(222,109407246106646),(223,138553096519884),(224,105015642824869),(228,631425893743760110791472881717),(231,3837377684775725506565),(235,10773348923201055662084),(236,55617339886213689806479454),(240,4021845121114304888878),(242,549700692219197857197966205078),(243,127008694296791),(244,123707340431513),(248,981897982156128310),(252,262470492037476331143924383783),(254,10846928735012546469894),(255,10847144907794660253702),(256,10773348929249242054660),(257,10847144912193109417990),(265,8560329690579020873862),(266,1035923583082487942),(267,574473698252265855907775185030),(269,279256165937225769),(273,138553566380241),(276,69826371108919),(277,140200014823447),(278,1652879341253935148),(279,32039854985043497118474286),(282,8301863596116787011719),(283,30226281806186418341560326),(284,69825901346907),(285,391843405828792327),(292,9297848146915528572982),(297,38085074311363111413989420),(300,57180980633648),(303,391858251249393671),(305,3691372576),(306,102266259734690),(312,981897982155915292),(317,1148518521433751577),(319,6678405983748827086872),(320,1040432131384615062),(321,8560113501852780404871),(326,30239925592079),(328,990910679573176468),(331,138550747259012),(332,139654017376430),(334,139654017433777),(335,824258249356419222),(336,77077507516117049029140630),(338,84023517582450822507331602),(344,9408839390521353044118),(349,10773348928149529100292),(350,2150192940344996889738104199512070),(351,4160954385),(355,684626311486185496),(359,515036557656672795763162579080),(360,4095641104608263618604),(361,11879645328),(362,6778429485),(367,391858251249172499),(368,13503584176538181550126),(376,463926291520200745),(377,55617266207344130883035289),(379,138548733993092),(380,7181500457),(386,32988905676805),(387,16913473636),(405,3763563672035219521540),(410,1319609671501783044),(411,1148554809278136489),(413,122060287959187),(414,1148557008301703358),(418,3557007377),(422,6510329873),(424,851279847053607069),(425,122515277854998205340528858216642897821700),(426,122060556427421),(437,4021858639061556273222),(438,614088383972312335618292260984),(439,1148522920622260386),(440,140200551743650),(441,127005875363990),(450,69826236973103),(455,574469466974913635768731762820),(456,896305396087570564),(468,1026937276964839556),(480,3691421725),(485,554003234286264358),(496,5111702065834015653545581921583238),(500,1837526928123871308),(502,923326993851793540),(503,38387490427379883442651180),(504,932334193106534532),(506,70126220825214540153864254),(507,986377388634980484),(508,1035947774888738918),(509,119860593524899),(523,7969930302377627345032),(528,59380607868976),(530,9408654724793481052317),(532,53332152868889),(536,1035950524204638342),(538,454917993894920229),(540,21103644606216124948317716620903809052),(547,436899746557460497),(564,14757800630218742456338),(566,2576128480483544409433133333757958),(570,125359158239381),(583,122060287959175),(587,7933059319581075726472),(603,626464157218722869561577939092),(605,1837537925454864445),(606,1044962114592628775),(607,29139205857297),(609,995397782700515474),(610,9445746396066468855963),(615,8560113505701406646407),(619,32040076400020526574714908),(647,76170296457911783168049284),(665,238713322386726929),(667,1013431976714248337),(669,8121049129),(670,7674633752568625463432),(685,756685010740740136),(687,9297866162413751025796),(689,53332488167441),(695,3984965149812410720297),(700,8301755493232384573575),(701,572013781216305193),(707,53332622827552),(733,1135008823070081048),(738,9408875427564709216406),(739,140204712927415),(744,1639370194458083372),(745,1139536613564719249),(747,138554371768492),(748,572023680378134576),(749,127008022667411),(758,140202229817479),(762,1148539964663251119),(763,139654017630414),(764,131407076245678),(765,139654017433774),(766,455617247499208736162250940498),(793,55528894382125),(796,8264708851355110244376),(797,981897982156111924),(798,4464575966839121977352),(799,3984965149814423986217),(810,1008906931979452512),(811,468430989786751023),(812,1153058409173942425),(824,213856219611140),(825,16710443045),(826,216055242866692),(827,262473817284506097866988789783),(828,218254266122244),(829,9445746397716004733073),(830,1751958533056086060),(831,222652312633348),(832,3318039),(833,224851335888900),(834,3984965149814021595204),(835,885524789128048197636),(837,3318025),(838,66498484090646673965162644),(839,139098422280216),(841,314468810202492089237733023769),(842,9445881507343019425814),(843,16979525716),(844,7181320242),(845,53329065615377),(846,32038748067792590045683718),(847,981897982156013608),(848,3318043),(849,3911101603526941671449),(851,3219749),(852,3252517),(854,32040260898991409199751193),(855,3186983),(857,3252519),(858,1013411083510292628),(860,3350823),(861,1769972931565568044),(862,9408663718793830637609),(863,1783483730447679532),(864,9408875427564239454361),(865,1819512527466643500),(866,1842030525603495980),(867,572024779621326918),(868,1769972933713313868),(869,69823878770936525482008711),(870,3219773),(871,32038784983802034472189980),(872,6510313489),(873,8264848494286016135264),(874,53332018634781),(875,468430991464464431),(876,633901772789241148365995319332),(877,32038858757263130502414340),(878,3252549),(879,32040371574952801987854364),(880,3318085),(881,855785096552431751),(884,3252551),(885,3318087),(887,1824016129241759820),(888,224307217989731),(889,1783483732595425356),(890,472933491916029989),(891,104465954168995),(892,1837537925454839866),(893,140204444147865),(894,6789122481387425939589),(896,3318097),(898,3318109),(899,468430992672481327),(901,1013431426018943123),(902,3318111),(904,1819512527802261548),(906,80273342496875),(907,1026900988382969956),(909,954843394345042004),(910,138548264091780),(911,1143994578694602878),(913,47832917008403),(915,963850593599782998),(916,262460819782234068283491016708),(917,819735405523927094),(918,12819111996),(919,684627416702812184),(920,1008886589873487968),(921,810728206269186100),(922,657604719426961424),(925,69827176153135),(936,3837377684775725842509),(945,138548934582325),(952,6752283043033477562521),(960,32038748067792590246821892),(966,6125021676485269176348),(971,144296340689138473143709463432919091658756),(974,32038748067792590247108614),(981,125355600846953),(983,1026943868463816800),(988,1117012568181407864),(995,1044936279962443929),(1000,29140279623709),(1007,1013411082570768534),(1011,8412399911282416099352),(1018,1639370194458222636),(1022,8523422683936004055175),(1023,1035926878865449012),(1024,4161011729),(1025,1026919679208005684),(1026,1144039658134380649),(1027,1026920778719633462),(1028,138553766912105),(1029,1116972980930379896),(1030,1026937271394050132),(1031,9335128966624020021405),(1037,59380608016401),(1052,9408979015306290381007),(1058,1071984270166843558),(1063,30226281806182569916547076),(1068,2576140873485902440573578494033964),(1070,247614305129941456860542550022),(1072,15089616805076205092868),(1076,70125667413868634723508306),(1077,1035927977974374454),(1078,828761848849604741),(1079,6936804533563372576901),(1080,51682885672982),(1081,69825297276990),(1082,8523332619641111781512),(1083,4026982453),(1084,1148536666665377990),(1085,3874271166875830771765),(1086,262470492037476330044412829742),(1087,47832447057945),(1088,69827176489022),(1089,572014334193680422),(1090,69825297047574),(1091,51682885394454),(1092,34088551882774),(1094,122060287959193),(1095,6936791011218812985484),(1096,954847243776589908),(1097,123709488226454),(1098,3557179421),(1099,2039860),(1100,4464566977234536423477),(1101,1482872),(1102,495453140125351953),(1103,495453140528439366),(1105,6641219726435955310617),(1106,1580821749363753036),(1107,51682885673030),(1108,119307280056404),(1109,544996034964226096),(1110,119307280056406),(1111,30226281806182569849536518),(1112,1035953266741813348),(1113,140200082071702),(1114,7674777876553801015432),(1115,139104864895076),(1116,1044962120432017577),(1117,1040457422433869993),(1118,127558852731046),(1119,127008090284182),(1120,123709555400854),(1121,9150413823506755076216),(1124,69827176415287),(1126,486445391383175204),(1127,689132662241525788),(1128,8191061518541202309262),(1129,3732416505116073471292965654962212),(1130,3691421732),(1131,1148536666665304214),(1132,16979230772),(1133,572023680042401840),(1134,32039854985043497118449708),(1135,968375087236718727),(1136,968383332164452484),(1137,1008892084880678937),(1138,101167351906367),(1139,7637672702180257267848),(1140,391851654649405465),(1141,140202229817497),(1142,436900846203306001),(1143,9187451426842921345160),(1144,1044953874564694152),(1145,9408852906269715513494),(1146,1677860872),(1147,2751668241),(1148,119307280253014),(1150,1026904286045216792),(1151,32038784961280735921094660),(1152,3557179437),(1153,5839167556),(1154,1013428677844189334),(1155,69825498669118),(1156,5704810547),(1157,9445881507353825247385),(1158,8302034753247350726816),(1159,184665178586136583),(1160,1040432681274646678),(1161,572010484828921878),(1162,84122774044758),(1163,968375087236669593),(1164,7674552683927042113669),(1165,55529364168745),(1166,972894631258988692),(1167,14610298741271156154444),(1168,4026867744),(1169,69822679760934),(1170,454896551270432809),(1171,53328260309014),(1172,5570527285),(1174,262474420308376188456381071364),(1175,1013394038865428625),(1176,32989040255012),(1177,32040223973969267557703684),(1178,572010484829143110),(1179,69822679744544),(1180,59243416400319521383055493),(1182,34088551882790),(1183,1139514621251829917),(1184,71334740861516985945653381),(1185,3837386693623106936873),(1186,16711352344),(1187,3837377660034230853670),(1188,454892702644117542),(1189,69822679785510),(1190,53332018872349),(1191,4685941421315644186672),(1192,1819512527668027441),(1193,4161085472),(1194,120411020517526),(1195,53332622442513),(1196,6509764616),(1198,572010484829167686),(1199,140754603008175),(1200,10133700633),(1201,436899746557763616),(1202,8254881845),(1203,140202498285725),(1204,53332018757661),(1205,55528894308390),(1206,71333560125763489279221905),(1209,1121500773102297238),(1210,69825297104947),(1211,572008833883758630),(1212,3557138473),(1213,138553766780969),(1214,436900846605959197),(1215,7342659925882056720471),(1216,140203706269879),(1217,262474118076930293647676858374),(1218,77380587498732847067537556),(1219,140203706245310),(1220,30240126844950),(1221,499952891260706848),(1223,47833453846550),(1224,16711843924),(1226,8117414157133615890579),(1228,86321730322579),(1229,117108525678739),(1230,38387490413869084560539692),(1231,1121527164670107745),(1232,138548129177641),(1233,53332153114653),(1234,38085074455495893823635532),(1236,9408911456352667582502),(1237,8301863588420205617300),(1239,32988100558865),(1240,4026794001),(1241,140200082071705),(1242,140204444410009),(1243,53332488224785),(1246,52896740328292604724740232),(1247,1153058409375260825),(1248,454896551404675113),(1249,468429889603969032),(1252,1013430876867526816),(1253,139654687866964),(1254,47834460635158),(1256,486445941139071012),(1257,69825297080375),(1258,4058752127208035762198),(1260,69827176489054),(1261,66497856833787026402869393),(1262,8302007711856162185352),(1263,1013430327178879174),(1264,972895730301067411),(1265,140754602959038),(1266,495453140528439334),(1267,69521204589656107308613785),(1268,140754602877118),(1270,32039670540121858879045636),(1272,9445746396616225038496),(1274,9445746394417134698656),(1275,77379554463061318959366301),(1276,7969822190145430036613),(1277,7969822190145161576581),(1278,127558852329543),(1280,1013431976379195542),(1282,1035944471051493460),(1283,828762946817564807),(1284,1040432681274491015),(1285,8191210148874247389329),(1286,936845490254913671),(1287,131403989049519),(1288,8560329700476370092167),(1289,1148541614534877334),(1290,828762946816958503),(1291,53332018831392),(1292,572016533284118576),(1293,140202632265839),(1295,8191183131675536392342),(1296,9408668240540165488790),(1297,544992186539229222),(1298,1071978770998018193),(1299,140754602934335),(1301,9445881505701738938530),(1302,140200014946457),(1303,972895730905170070),(1304,46733808074805),(1305,69827176046639),(1306,1787959290313760772),(1307,1837526928593731665),(1308,123315119569141137683497041),(1309,495453140394049613),(1311,3173083187703512612868),(1312,257510570782376071020819980296),(1313,7181500464),(1314,53330475032593),(1315,4021840617514677665836),(1316,8301796029477522948244),(1317,69822679752751),(1318,60480119504941),(1320,34088551653395),(1321,136354743525417),(1322,53332421550148),(1323,572010485097168925),(1324,572010485097603104),(1328,140203706212542),(1329,140202162503791),(1330,3837386691973973729321),(1331,140202229817551),(1332,1117015317564457080),(1333,69825901404230),(1334,53332488609824),(1335,3837377674879047172133),(1336,127008492945623),(1338,247725470047715335),(1339,1819512527668027438),(1340,7674638256169058181253),(1341,8043748802220791185540),(1342,7181500496),(1343,122060220833942),(1344,140754602934455),(1345,58830852235300),(1346,4685941425713019543593),(1347,468430992672219143),(1349,22542136057861),(1351,32040260876468462655946756),(1353,3837386691975785865248),(1354,1837514832556367876),(1355,138553432137854),(1356,486445941273698372),(1357,8523702366),(1358,8523595835),(1360,1482836),(1361,130857454854359),(1362,468430992873545735),(1363,572024229395554336),(1364,4501496501875354517541),(1365,1004420926618452022),(1366,50583239319571),(1367,117110270566547),(1368,9408974521052444737726),(1369,3837377657284981891077),(1370,127008023158934),(1371,118210252169382),(1372,972895727079120967),(1373,1035953266741813289),(1374,972895723387936791),(1375,572024229395554366),(1376,58830852235332),(1377,69826370846779),(1378,104465886789671),(1379,123709689569415),(1380,1819512527466668073),(1381,69822209974304),(1382,981902380337037398),(1383,118761685704839),(1385,127008492937429),(1386,549710667369743584149977751590),(1387,8560329700476840444040),(1388,14942434715138039472204),(1389,14610393321811267543116),(1390,1004420928631717972),(1392,140202162454711),(1393,1044953874564259973),(1394,1040453574210543766),(1395,14497276111),(1396,8560262141533486194824),(1397,70126110225840184721735812),(1398,120411020517574),(1399,1044953874766020741),(1400,70126110225840185393381574),(1402,131407076245695),(1403,1153061707776245966),(1404,972890232742617221),(1405,1013429776952729733),(1406,6493974569610130817159),(1407,139654017458350),(1408,3837386693622704234528),(1409,3689691126247949672454),(1410,1468220762757849127),(1411,1643868844672458756),(1412,56628540227631),(1413,463901001544548359),(1414,17614360175956980570034520299795529732),(1416,32988368936977),(1417,1148538315999994054),(1418,55531511914501),(1419,53332622876701),(1421,1153045214162182304),(1422,8275537585286510760625446454632470),(1423,68010157747887788702957702),(1424,7969822201690503454853),(1425,15101255833),(1426,999917878961954969),(1428,972895730301067417),(1429,486445940870610961),(1431,69825901346878),(1432,118761685311583),(1436,6198813158030546354216),(1437,55616491367525793297211525),(1438,824251100920053800),(1440,8486358059002946240680),(1443,1035925232349929606),(1444,4685972946511357853718),(1445,59380540940324),(1446,6509764630),(1447,549493036112338997),(1448,572010484829167645),(1450,990910679572783237),(1451,702640708921819161),(1452,8302034753247350358161),(1453,819734303528853558),(1455,83018967040070),(1456,140203303690447),(1457,17114521753),(1458,1013430876867518624),(1459,3911160151423622258710),(1460,7932928706945544798356),(1462,544758906216522944908151144581),(1463,7969714099905612644485),(1464,118761685901462),(1465,972861642219094161),(1466,136904298913942),(1467,8523726907),(1468,1148557009912316094),(1469,34087612186641),(1470,1121523315238346888),(1471,1076417492459208774),(1472,69827176546359),(1473,9445881507353825247377),(1474,1121523315238158504),(1475,77379554490089514531528857),(1477,136904701575303),(1479,69822679785494),(1480,391847256133115929),(1481,53332622385169),(1482,1947346557761475209648865485570052),(1484,15101255815),(1486,1946361878),(1487,8302025743848535875744),(1488,69823015346224),(1489,8302034753247350751389),(1490,8302034751047790600349),(1491,572004985123282969),(1492,60480119504937),(1495,53329871110173),(1496,53330475188253),(1497,8302034753247149424800),(1498,100616455241791),(1499,6510067729),(1500,70126220762173494038659208),(1501,7969822190145161576583),(1503,4161241129),(1504,855784546662424726),(1505,140200014823574),(1506,468430992873914404),(1507,1040432130579177622),(1514,69825297104943),(1515,262474118076966323544475885574),(1516,2150079035656061487387155575750660),(1517,981901280825409620),(1520,1837528577726980174),(1521,727940178971584252433408524294),(1522,1153058408301519017),(1523,981897982155882520),(1524,110016271317446433922424869),(1525,9445746397716005126301),(1526,13221158997),(1527,6789122479188201341073),(1528,1040457421293019305),(1530,1837537925454880826),(1531,4058752127206894788649),(1533,1040435979876753577),(1536,122060220711095),(1537,118210789040223),(1539,123709958054038),(1540,1013431976379072662),(1541,6789163015433339715732),(1542,140203236507823),(1543,12839352759550854438940),(1544,4685909891720273322016),(1545,114905475432480),(1546,53330340872217),(1547,626464157218677832465591206033),(1548,544996034964398118),(1549,127008022667414),(1551,544992186538844167),(1552,544994935452770340),(1553,1116968032187777040),(1554,55529028624425),(1555,15053020599040051159118),(1558,55528894382085),(1559,3837386660635610390535),(1560,1148557009174143198),(1561,1153060606586691772),(1562,9445746396616224669841),(1563,33539064520742),(1564,47832447000584),(1566,423386199231766547),(1568,954862087519248519),(1571,468429893161033796),(1572,47832447107091),(1573,6494042131851214160008),(1574,810717208602132532),(1575,65289927187903518518485139),(1576,423386197419933721),(1577,88520954478620),(1579,1148557009912447198),(1580,57179973738535),(1583,21103644621071706618048893465926098950),(1584,123709555400851),(1585,2150192940044241336510272697122852),(1587,69826371084375),(1588,572017629976780822),(1589,3763487110841554223108),(1591,314468810017979606455237853228),(1592,4027015221),(1594,1148557008301703351),(1595,53332622811168),(1597,9150292209824074612856),(1598,30829305680793252013326340),(1599,1135008822264774680),(1600,1571814550109012044),(1601,117662039179350),(1602,130857387729111),(1605,8412534982434108022821),(1606,1475820599486753849348),(1607,1013431976379195575),(1608,30224768984008543076139012),(1609,262460819745340580137078677510),(1611,436899197473169440),(1612,572017632325853246),(1613,1008926177124515936),(1615,9335047910074916995096),(1617,495453140528029734),(1618,4058752127205888016406),(1619,999917878961954963),(1620,55528894382121),(1621,468430992672546863),(1623,120960574496901),(1624,8117540287063663362181),(1626,1819524075560099884),(1627,32040297760945562395926534),(1628,7969822190145161552008),(1629,9408875427564239454358),(1630,463904850171043881),(1632,454914145603985449),(1633,4685968447862754295870),(1636,65289853400915678338285701),(1637,1071984270166507591),(1638,55528894308381),(1639,34088887230481),(1640,7932928706946014584982),(1641,549493036447842323),(1643,423386199232012307),(1644,7305658333200229924999),(1645,1134991228535906436),(1647,65289927187904618030112904),(1648,4381493223491685054086858595696774),(1649,69825901084731),(1651,262472003637495232341699772420),(1652,1842020078028251140),(1654,15089914065744040411177),(1655,17614360255194815450199064448174727207),(1656,855784546662424742),(1658,9408974521053384278206),(1659,65289853400911829846261893),(1661,8117414157133615931539),(1662,14647106637931078631428),(1663,7932861148003331915924),(1664,468429893160902701),(1668,1842030525804879918),(1669,262472608211103519599451611182),(1670,101167352037529),(1671,3800484172986658979881),(1672,8560257638483614703761),(1673,262474420123940274566078980100),(1674,999917878962077879),(1675,15053020599039514263630),(1676,104465886920727),(1677,100616454529047),(1678,53330475089945),(1679,97318457409577),(1682,91813382119446),(1683,9408974521052444680382),(1686,468430991934283783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2697845 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26122cdc59b128d 0x6d407d46e589ea 0x1b7e52186de81f7 0x318a099c1330269) (w 0xfc58141359506 0xb7e23382de8e87 0x1b920c7c0c9031d 0x165c02846e58cc6)) (q (w 0x141435686929057 0x1ab66778a6a8d27 0x2144445c20b04f5 0x124349859710ca) (w 0x215c21487f70342 0x20ec30d8623108e 0xdca349c61b0ee6 0x16341d5829916be))) (q (q (w 0x2e9c3fb820b1172 0x165422f81c910ca 0x215c024859710a2 0x14d431188470c36) (w 0x1dcc04a87e10d26 0x2d4446141c98c36 0x165441d836d0f1e 0xc6c30d88570092)) (q (w 0x7a40e48109012a 0x1220e4c0950392 0x1fdc42b809510f6 0x22dc30d87e10392) (w 0x792024c6270c36 0x289204ac1571416 0x8820e4c5310bde 0x8b4170436d8b3e)))) (q (q (q (w 0xb860a78188845b 0x11d60a2847507a5 0x1a4e0cd81a10eb1 0x17d629883790be9) (w 0x239a43dc0730279 0x231604688a1813a 0x2202463c4530aa5 0xedc0e448cb8796)) (q (w 0x1f042cc87c28393 0x168441a48e79576 0x16843b648fb8f7e 0x1f9c3ae492b8eba) (w 0x24ee1bf89648fcf 0x24d44bb84bd0ca1 0x16a43e244bd8a0a 0x25962278b9e92b7))) (q (q (w 0x25be3db85a70fdd 0x12400286230f55 0x26164fe893492e3 0x1db24c6c4bb169d) (w 0x49a4c9c76b0b32 0x107433b4997833a 0x24d454d85410e86 0x14fc07784d1025a)) (q (w 0x117c0d08903024e 0x16543e346778a0a 0x21fc44588068e87 0x6840028677100a) (w 0x12400288fd12e2 0x1f1e2d188b08cef 0x19dc3d785c71009 0x222e02480050f8e))))) (q (q (q (q (w 0x10e4458c50912e9 0x22bc1a3834906fe 0x3cc077823710ba 0x11bc202884316ce) (w 0x136a11bc45f08e2 0xc4c387835b1162 0x31aa21cc0eb19d2 0x12044e6803f0a16)) (q (w 0xb6c1a484390252 0x15941cb82eb05da 0x19dc2b9888b046e 0x10144b887c70416) (w 0x1447e847108de 0x21d211bc04908be 0x4a41538aff00ae 0x171c4e683ab0b1e))) (q (q (w 0xc54140830d01d6 0x11c41c982371006 0x25c42ca845f0416 0x1f1c33b87af11fa) (w 0x228a11bc049000a 0x86411b88070c4e 0x12400288fd12e2 0x90c13b8770846f)) (q (w 0x82c04285951772 0x8dc18d87430f8e 0x10e64b88049000a 0x117c44c825f017d) (w 0xf5c07b81bc817f 0x226412f8393115e 0x142ca845f1206 0x2fc3d784af05ae)))) (q (q (q (w 0x25c404282191006 0x1421c8807046e 0x1f7a024c6270092 0x16743b640bf81d6) (w 0x1263118048837b 0x1b6211bc0eb171d 0xb6c1754439839a 0xd1c65a838a8cef)) (q (w 0xbb40ea87808db3 0x254436c474385aa 0x1dc601e82028db3 0xd1c14586bb0d62) (w 0xb1448d838b0682 0x2176229854e8fbf 0x3362445c0490d2d 0xef408c889980d6))) (q (q (w 0xc423b48a38422 0xe3410f82ec9163 0x269e075830e92e3 0xb1468e812706b6) (w 0x26e631287e8935b 0x1eea4d6c049135a 0xcb44d689bb8c4a 0x684445862f0092)) (q (w 0x27160e18310935b 0xa2c4b789470fdd 0x29dc564838b0c52 0x1fcc3db89710682) (w 0xbaa4b7c67f0f9e 0x226215ec2bd05b2 0x1d9244cc211077a 0x273e02489c78c4a)))))) (q (q (q (q (q (w 0xabc56549ad935a 0x171c53b882113af 0x2064409867f12e2 0x3bc024805f0c4a) (w 0x1244dd812d01e6 0xe244a8838a9377 0x26ea4f5ccb512a3 0x32d44a949bb935a)) (q (w 0x99c096805f0cfe 0x1ed43ee8c4d00ea 0x3bc07989c51376 0x18bc19689ad01d6) (w 0x17c4b749539116 0x3bc4a987b70fd2 0x222c09681270076 0x188c41949538092))) (q (q (w 0x26ee0f5831092df 0x27be2d482c5044a 0x27ba4f9c3650e75 0xcb407589530246) (w 0x30d24f7c88b0c5e 0x25045ed49fd894a 0x52c061809d01ce 0x5b40b780af029e)) (q (w 0x1d2061c359011a 0xb3c53c4941938a 0x464089871b0116 0x1e0c27a80c31282) (w 0x204c3a2819508b6 0x25aa061c1910092 0x3840b742cf9376 0xcac24149bb8116)))) (q (q (q (w 0xcae30b82db110e 0xcb44d686250185 0x4a4030805712a6 0x30e445862f13de) (w 0x5bc07088990ab5 0x1d44cd8359011a 0x2ba03ac4ed0f2a 0x5a40a7817915f6)) (q (w 0x4a404580e100ae 0x1dec03a80eb167a 0x6740ca84ed0e7a 0x26b406187bb0f7e) (w 0x222c317832d0092 0xbaa03ac9530322 0x17c19586291916 0x1f3c3db85730246))) (q (q (w 0x27f2061c0490fd2 0x100c5f4412389da 0x80c1c3838518b2 0x19fc39286b1196a) (w 0x8940e58ce90cea 0x16a416282bd0ff6 0x4a407781230cc6 0x25e40ce87410186)) (q (w 0x1fcc3f487ed030a 0x64403a87b70f9e 0x15cc44589ad12a6 0x2740c640758092) (w 0x2f6a091c5210187 0x2ca0c2c4e309e2 0x80e04e818d085a 0x73415ec6290ed5))))) (q (q (q (q (w 0xb3c15e432b85da 0x1241958764857b 0xb3e03a875d0ebe 0xaf63ae82bd0ebd) (w 0x9942f9820f0555 0x24c0488be705a6 0x5340bd81790116 0x3840b5816f029e)) (q (w 0xaf408c81130e5e 0x6a43b484ed0eb6 0xb3c19f83490eb2 0x1d7c3b0862f065a) (w 0x26b43b480490eca 0x94a03ac88b00ea 0xd9443e4179856e 0x119443982e9154e))) (q (q (w 0x2a7463b86170c1e 0xe22107c505130a 0xaae0ca8b9d1a36 0x83a15ec2c11969) (w 0xaaa107c5051536 0x25fc2c742ab8692 0x21cc325835b0bba 0xb3e28289850c1e)) (q (w 0x83c093822b1041 0x189446c88130342 0x83e03a820b0092 0x8ae27684f50f05) (w 0x15b42b5840718dd 0x185417289750e76 0xe4445c42d38c22 0xbac16c82d285cb)))) (q (q (q (w 0x3ec3a242d385da 0xa641b980eb132e 0xaac3c185c7053a 0x23642c688b90866) (w 0x12410786250c46 0x1d0a07dc0750416 0xd2c361420f94ee 0xaf41c642998686)) (q (w 0x16c403a429d8712 0x842b6407581f6 0xa741238a7681f7 0x1244dc424793d6) (w 0xad615a8d1c857b 0x1d64e780750579 0x31a42ee8ccb11d1 0xaf607a8d2501ea))) (q (q (w 0xbfc093837f10ed 0x2362195c0f505ae 0x1d603a832b0092 0x1ac423386990d75) (w 0x9bc19781ff18fa 0x21dc145801f0476 0x23545c883011872 0x265211dc0f505ae)) (q (w 0x114c5ed432b81a2 0xbb4134838c8687 0xd1c43b4359868e 0x114e54e8c5e885b) (w 0x12f203ac075139d 0x26c225ec50510e6 0x82c167456b833a 0x17ce0d083888adb))))))) (q (q (q (q (q (q (w 0x1a660e686290fdd 0x285243ec14b0e35 0x3cc487488781d6 0x243e07a89129133) (w 0x1e5e0e681c70f2d 0xe341c4835f1591 0x1e5e16b87969227 0x1cda4a9c4650901)) (q (w 0x119c66b497f897e 0x26560d38c16930b 0x265e1b481ed1279 0x266e16282c90e79) (w 0x244618d81031221 0x524d6c099015d 0x1b12205c40b085e 0x1c8c4c28b1d0516))) (q (q (w 0x11b423380f71892 0x21dc13782d7184a 0x3e453a446d91aa 0x50a236c2d708da) (w 0x4245e349b182c2 0x12425788129373 0x1f7c1bf82d2939f 0xd1c0e68949044e)) (q (w 0x16ac0af42d3858a 0x20543c1817f077a 0x26e43dd85a905a6 0x208417a83490456) (w 0x57e02485731032 0x2db40b5857910f9 0xcfc4e7815f0212 0x204c1a4822b0f06)))) (q (q (q (w 0x57e024881d0092 0x2052169cac51291 0xb14169887d8c46 0x1240848bc70f76) (w 0x1eec162838706b6 0x1f4c084815f178e 0x57e02480750c4a 0x2db452486cb0e35)) (q (w 0xcfc07588131152 0x63c31183490f06 0x20643dd845309fa 0x204c11583471296) (w 0x3e443b83490f06 0x15cc4108363171e 0xd0440c846d0092 0x1fa4024882110ee))) (q (q (w 0x18943e9807502be 0x204c03a81ad0092 0x3e630d80490c4a 0x57e16b81f30601) (w 0x304072418f81ea 0x114e28f883885a7 0x882236c4d50a85 0x2740c542218ee2)) (q (w 0x276430785fc89ab 0x17f60f988828a3f 0x94a365c1f31949 0xb0438848398526) (w 0x11b24a4c38d0712 0x28342ad446d888a 0x13724dcc1a714f2 0x17c67444dd9902))))) (q (q (q (q (w 0x17841d6889e939f 0x27ae6088540875b 0xe324f7ca9b10bd 0x32da1a5c34b0572) (w 0x11fe23f84810086 0x120622b84510d3d 0x1a7e27f84cd0a7d 0x150429f84cd146d)) (q (w 0x27f62ef8c66899b 0x1bbc4a482630531 0x27fe33686408533 0xa62501c0f719f9) (w 0xd241c44a0b88da 0x22d622888b4941b 0x15fa35bc6eb0d6d 0x3ea23dc61308f6))) (q (q (w 0x12f207dc12d03aa 0x15d449a4a1586c6 0x3242232c46518ce 0xd6417682db01e6) (w 0x24d61a482e9024e 0x24d4182c3050259 0x46418949358692 0x19fc5018b0a943b)) (q (w 0x28961ae87110d7e 0x2832514c2c10bb1 0xebc2424a0d832a 0x119c61e4a3d81e6) (w 0x293e0da8b5888cf 0x275249ac1951269 0x17621d7c0f3075e 0x1ac416086c90b9e)))) (q (q (q (w 0x12122e7c1fd1926 0x3d447489d50c92 0xd1c05d85d8890b 0x3cc3a140bb8582) (w 0x28341a4812706ca 0x340436748e9832a 0xaf61b182bc93ab 0x287252dc365070d)) (q (w 0x82c6784a1d8422 0x66c0d1873894bb 0x1f341b187b694bf 0x29d60888c1a94e7) (w 0x146c53cc499090d 0x168c45d88429507 0x18fc421495b92b6 0xee42d885908c7f))) (q (q (w 0x2a3630d885a9513 0x256c17c88bb0f89 0x213454688571086 0x60a3f9c7f31052) (w 0x29f421e83b90932 0x60e5608393109a 0x1d3c1dc808310e9 0x20dc53e843d0896)) (q (w 0x1f1456083930306 0x21343f9882905f2 0x2a342d188568307 0x33da0c1c1830fe6) (w 0x11a430c42f980f6 0x1ae429d81fc88d3 0x160402283b10dda 0x93c1f2859d0afe)))))) (q (q (q (q (q (w 0x2a3442b85c10b7e 0x16842bf41838306 0x93e249848683fb 0x2c92249c4a11651) (w 0x26ba376c4a10a5e 0x13f4328474f8346 0x1fce185848b06b6 0xc3a421c11d0915)) (q (w 0x24a423748bb823a 0x256e2d7858a9253 0x21724d7c1ed17b1 0xb145d7485d8a42) (w 0x2a36088831294fb 0x2362548c66315ed 0x1e0c3a282c90fa2 0x1f5254dc0490c4a))) (q (q (w 0x122c3c28747097e 0x2a6c31384c702e2 0x15440c881a9035e 0x138c1aa44bf89c6) (w 0x2a6e312881086ab 0x6440c9867b0e89 0x25c449a467b8eca 0x171c41088e90692)) (q (w 0x19ec096887f0fd2 0x20643b287d30f06 0xd542718a9b0c4a 0x12bc25f84991542) (w 0x6642994355897e 0x64e0c9812c8cf7 0x1f563e980490fa9 0x1c6a43fc88b1059)))) (q (q (q (w 0x121a445c6250092 0x23a628c8499076a 0x24d6566804917b5 0x25c628385e50ca1) (w 0xcf24b3c4e712cd 0xec547433d8a36 0x2a7e58a8127025a 0x11bc01d802113d9)) (q (w 0x2a9e093812d08e6 0x4ac01e803f0b05 0x1243f4412b983e 0x145c1aa4abb8fd6) (w 0x1b1439285d086ab 0x28ee2228a3a9583 0x904141807905c9 0xb96488831b0416))) (q (q (w 0x124488c6251025 0xee40e18590958b 0x149431d4ac98f42 0x18943ea463b8a56) (w 0x2b2e0e185928fab 0x1eb4568c61b0f61 0x245e18d89168f5b 0x30c2452c8a50a19)) (q (w 0x2a343954adf8a36 0x31a2579c35b06c6 0x5c5794afb86c6 0x2bce0e18013001a) (w 0x1c7c46bc91511ad 0x5c006872715e6 0x235c3934af38026 0x235e0098017001a))))) (q (q (q (q (w 0x4c00680171116 0x444634872a95ff 0x17ec21b848901d6 0xee45798aff0f66) (w 0x1ec444587270942 0x3400b825b0bba 0x2b2a579c7a70026 0x222c3d84acb8772)) (q (w 0x2bcc56587a115ff 0x4c00680170f4e 0x2b2e2ce80048f43 0x4c006801715fd) (w 0x2bfe31287b095e7 0x4c00b800d0e36 0x2c3e31387b09607 0x18cc4ce47998f32))) (q (q (w 0x25d454e8651120e 0xd6c3d9851d0f46 0x1c5c24488d709fa 0x12843d087b10c46) (w 0x1c9c0e18a8d0222 0x235e00b8013001a 0xddc3d985df03f9 0x156c1fe88d70756)) (q (w 0x188c38b8559122e 0x70c54687a10f62 0x4c00b800d0e4e 0x7f44aa83fa83fb) (w 0x1c9c08884a116e2 0x7f60098017001a 0x235e292852b07f5 0x122a486c4f31219)))) (q (q (q (w 0x2d8c1bd49178942 0x96c3cc81fd04c2 0x5c3d68af30e4e 0x9863ad8013001a) (w 0x18dc2bf842311b9 0x22042ef8b2f0c1a 0x1c7a1bdc7a906c6 0xd1c2fc837b14c2)) (q (w 0x15cc12d88770682 0x167458483fd07d6 0x4c006872b05ae 0x1e640fe8261002e) (w 0x1eb43d08af30e4e 0x4c00680170eb6 0x1c7c46b891684b7 0x4c006801706c6))) (q (q (w 0x4fc67f832684c3 0x7f443b872a86f7 0x5c3d68af30f32 0x17e63ad8013001a) (w 0x2d941fdc1bb07f5 0x1de246bc4f50366 0x17e43d8834907f6 0x2bcc393825b0f32)) (q (w 0xfee009800d002e 0xa940018a8f0575 0x1a0465e893d03f6 0x309c35f86a914ee) (w 0xfec20d87a90d8a 0x1e8439582d71612 0xd243bc88d70f46 0xd041a381fd0f62)))))))) (q (q (q (q (q (q (q (w 0x1c9c12d87990bf2 0x1d6c3d68af31606 0xfee009800d002e 0x96c1fd891504c1) (w 0x1c9c3cc81fd0e56 0x3400b87ad15e6 0x11ba0fec75b0026 0x13ac4f8425b88c6)) (q (w 0xd8c55b872a84c3 0x70c009800d002e 0xd9c56143fb86b6 0x1d6e31187a48bf3) (w 0xec4373817d0d91 0x28ec4f280450846 0x1e663ad87a9113e 0x1e862c08b050afd))) (q (q (w 0x1ba43d085590eb5 0x10fc50b87a90de6 0x1e640fe81a10a82 0x5c009888b0b3a) (w 0x1e6429f84cb001a 0x222c0fe81a10b3a 0x1d6e0098017001a 0xd6453b8c7105a1)) (q (w 0x1ea42f086ef0bc6 0x2a9c26586270e66 0x68450b875b0bc2 0x5c00687a903fa) (w 0x1f7c096475b8026 0x1ccc61281a112d6 0x16c42ad87a90372 0x222c56485ab0e2e)))) (q (q (q (w 0x3400b875b0f4e 0x18943cf81fd0026 0x4c00b800d1016 0x15422adcad10f62) (w 0x13842a84717881a 0x70c08e8bc28eb7 0x3400b88770e56 0xb2439a47998026)) (q (w 0xd6c0c881b50716 0x1ec43bc833d0dca 0x39c3cc833f0692 0x2c3c39981fd0242) (w 0x5c0068af30e4e 0x2bfc2ad87a30026 0x1b9601e812881cf 0x1e663bc84f51391))) (q (q (w 0x1cd41a4845b035e 0x156c3d182bf0712 0x2c3c3998af30e4e 0x4c00b800d03fa) (w 0x116c3cc479f8f62 0x1e7c39a8191032a 0x7f43d883fb057e 0x2bcc39380e70f66)) (q (w 0x34009855b0f46 0x116c4e44013802e 0x39e08e8094802f 0xfee24e810b1209) (w 0x1474009839114f1 0xe44250848c8ab7 0x6845f389150026 0xfc41fb855b1936))))) (q (q (q (q (w 0x156e23c801307da 0x12423ccc4a117cd 0x1e9648a879f8a5e 0x1232399c6270e65) (w 0x1e9e0098391092a 0x1e7c075855b024d 0x27a23d4c0130722 0xe443d246618cc2)) (q (w 0x1cba3d2c01308f2 0x24da397c7a50f52 0x262c64d47a5858a 0x124427e851d0ca2) (w 0xd8c1c5812701d6 0xfb41f8839107ee 0x1cbc38f855b0026 0x4c1c88c028f53))) (q (q (w 0x1cca3d6c7a90e56 0x1c7421f86ef048e 0x1c6c50b854114b2 0x124428e8c9b0f4e) (w 0xfdc38a87ad023a 0x4c1f683f10722 0x1cac397871f0ab6 0xfb43cc855b8f52)) (q (w 0x1c5600983f707e2 0x2f9c1c8810b0919 0xfdc1f883ed0ab6 0x17ea2adc7150026) (w 0x1c562c8858b0546 0x1bcc38dc6e90f41 0x17f62cf85fc8de7 0x156c38e86251269)))) (q (q (q (w 0x4c1fb83ed07e2 0x1cbe312871c87ef 0x123a22ec08308b9 0x144c24747338a32) (w 0x1e6633184be891f 0x1c9e081810d0e4d 0x1e9e2ac8cab1601 0x643d4c00f07ed)) (q (w 0x26b23d6c455158e 0xedc57847b380d6 0x73433b47df8b5e 0x235e3d388dc9117) (w 0xdb201ac0351161 0x1894433436d858a 0x10cc21b84889163 0x13dc273800e9317))) (q (q (w 0x22c64588820935b 0x17ea4f2c32116d1 0x5dc05a42a98552 0x9b41c640b18162) (w 0x144c245417784ea 0x27a62778bb284db 0x27c6135826905d9 0x3a530c61b116d)) (q (w 0x200a53cca7b076a 0x10bc3ef48038c46 0x1c564ad871507d6 0x239253dc1a10a81) (w 0x34c5b74ac78222 0x114420b89189593 0xddc330441780f6 0x262c0b985548cc3)))))) (q (q (q (q (q (w 0x1b2456d823882e7 0x1bca11cc6e70dd2 0x1afa379ca171526 0x14e41c5471b8e36) (w 0x14742a849198ca2 0x2b460da85569317 0x121c1da83b915ed 0x1264579c6650a36)) (q (w 0x17641348b4a95ff 0x29ac3ed4b018b9a 0x1e82581c3ab0772 0x16bc31a42398472) (w 0x18ec2454b05895a 0xf361e68476961f 0x21e20aec15d0cbd 0x128c44648798856))) (q (q (w 0x2c5604c83f6911b 0x2a9a58cc5df1985 0x1df43ee875f032a 0x2c2e5438b0a963b) (w 0x200e44b88030fc1 0x2c72593c10b16e5 0x1f523bec77d09a6 0xa8c2c84b1d823a)) (q (w 0x17dc2fd83b90b56 0x2cb668a87d48bef 0x3ac5968afb0f9d 0x1f52596c7d50912) (w 0x8bc68e4b339802 0x1f3c1b185f904c6 0x141c0d08a171666 0x1f5c3e9875f0a02)))) (q (q (q (w 0x2cb424c84950942 0x2c0c27e87d50fba 0x8be31187d90faa 0x188c3ec8b030fa9) (w 0x124e3ea84931607 0x1232119c2330659 0x2c0e3ea8b03023a 0x1b143778d010539)) (q (w 0x6842a08a37087e 0x1d4458184990fae 0x1f643ee8ab50fa6 0x183c3068365153a) (w 0x194408e864b0c6e 0x1f5411786231006 0xcb214ec4930ebe 0x1141858c930432))) (q (q (w 0x30642bf8b0103d6 0x474249829d0fb6 0x2a741ad83650c1a 0x1f7417a86510c96) (w 0x188c3ec88030faa 0xa7611788970fc2 0x8bc14e82290f9d 0x1ed41ca80a48453)) (q (w 0x7842d887d30ad2 0x18dc2c78ab5026a 0x23240f580eb0c1a 0x1f744bb8885153a) (w 0x17942f385dd0fb2 0x1f5411487ff0772 0x188c40187cf06c6 0x4d61dc8490814b))))) (q (q (q (q (w 0x13f43ea82290ffe 0xb1468e422f814a 0x12843da87d70ebe 0x163c24385b10932) (w 0x8bc075830303d6 0x1f3c1b180a509fa 0x8a43ff83b90bba 0x124458e80a58faa)) (q (w 0x8a43ff83b909fa 0x8cc2c9422f8faa 0xe2c1ad830f1546 0x1f5c0d085410c02) (w 0xee4052822f0bba 0x1f5411487ff0ebe 0x1264482422f912e 0x8a43ff83b9045e))) (q (q (w 0x1ffc0528a750faa 0x29408e87d50452 0x116c5c140a58faa 0x1cfc3eb84990cc6) (w 0x8be08587d48453 0x1f540d0819d0451 0x8bc3af81270453 0x8be05287e501d6)) (q (w 0x1f942e68a630c09 0x133412c877c8467 0x1f7436286cf02aa 0xee43cf429d942e) (w 0x1f5405287e5045e 0x1f4c27e8a7e8927 0x1b14367829d099a 0x8cc24987db0f4e)))) (q (q (q (w 0xd6c197833d0fae 0x1f643ee838b071a 0x1f94090822f0faa 0x8ce4018623014a) (w 0x7ac2ff815b047d 0x1f6c2ac8583113e 0x12441e383ab0772 0x1f64401863b161e)) (q (w 0x1f5405287e50c46 0x1ed404182ad045e 0x56e164873f058a 0x1bcc1cb85ff1531) (w 0xcc430c846113da 0x1df40aa86cf0666 0x1f742ac8a930256 0x1f4c3ec87d508f2))) (q (q (w 0x200c31181210c4a 0xadc16088970fc2 0x194c551429d8466 0x16c443a84911866) (w 0x146c54843318772 0x1f6c14e87d7078f 0xfac1fe84570662 0x1f9411787d502b6)) (q (w 0xb143da8083014a 0xcfc11982c90e7e 0x177444f87da82b7 0x124432f83ab0772) (w 0x56c1c4835b0a5e 0x1f5431187d91006 0x56e05287e5045e 0x1d7c11789170fa9))))))) (q (q (q (q (q (q (w 0x14bc3f2415b82b6 0x56e3ea815b014a 0x56c1148b630ebd 0x2963ea80a50fca) (w 0x39a0adca590de5 0xefc24640e7834e 0x8be08b83108453 0x8a2052c0a50fc5)) (q (w 0xd8c2f942338236 0xcc6135838a853b 0x17ea249c3631489 0xc943ba44cd854e) (w 0x14144f545698f96 0x4b400f88d48b27 0x17fe22b87b28bf7 0x13621ccc0210731))) (q (q (w 0x163226cc4df07be 0x47c50444cd899a 0x33c06f83f689bf 0x1d940248766819f) (w 0x2074024882c8c03 0xbe625582f88c1f 0x36e06680db07ed 0xece1d986b70049)) (q (w 0x9617f80250601 0x21fa31dcb7f0cbd 0x13b40c246b78c36 0x1bce0888726830b) (w 0x1e62393c51d191d 0x149c44645158a2a 0x4e60d881388e7f 0x5a091c1af0245)))) (q (q (q (w 0x127c45f4017835e 0xac629882b08ea3 0xeca3afc5bd1581 0x69c04a43b3808a) (w 0x1df61f587de812b 0x4aa1bdc4a106f5 0x66c505412b8b32 0x1e7e2d487ca8f33)) (q (w 0x1fe23dac59d10a5 0x1a8e02487750d46 0x1f3e024879f0009 0x26ac5248bed0265) (w 0x1f3c002859508be 0xf5c1de87b48267 0x34c48183f70726 0x142ca81330192))) (q (q (w 0x1f3c04284af0092 0x1243da80048267 0x12431587e28fa7 0x1fe40e282e48fab) (w 0x1f543b1887705da 0x12400980050b2a 0x20243e981330f9e 0x4ce0d68049000a)) (q (w 0x120c0758bc30291 0x1a8c5f8820b0756 0x1442d88090f6a 0x4cc10c804908be) (w 0x27bc23f41338f9e 0x139428b8bea8293 0xf561d283d48907 0x1f2a1b7c01306dd))))) (q (q (q (q (w 0x1ea2351c8490b4e 0x1caa3e7c14f0296 0x20521c8c3911652 0x1f5641287d38092) (w 0x1f5e27a835702dd 0x17fa3ecc5ab1179 0x13945c347db811e 0x147438b89f48fbb)) (q (w 0x12431288168e2f 0x1f863af86028fbf 0x209a3f2c17d1149 0x113c1fc47df8fbe) (w 0x13d40d4898a8fff 0x1f7a401c49b0cce 0x1ffc2a7482d8a3a 0x1f7c27a81a90376))) (q (q (w 0x146428983f88fff 0x243228cc7df0ffe 0x146628c882d0352 0x146628c84990fbd) (w 0x1ffe14582930b09 0x14a4416c1a505c1 0x1994075869490eb 0xb5c0758b8f10ce)) (q (w 0x116c2628b1e8d2b 0x145c3ad488d8446 0x23262bd88528eb7 0x24162db85af0f96) (w 0x126c28e82370915 0x245c5798866922f 0x13cc0df449b8936 0x262e43c8554922f)))) (q (q (q (w 0x6cc4d5c76305d1 0x4743fc49eb85ae 0x20aa24dc8970936 0x187442489ed90b6) (w 0x126c417861f103e 0x1994266449b8f96 0x2f9418e820b17f6 0x1a5444b44cd895a)) (q (w 0x22e41db84cc8d2b 0x214c2db86950ff2 0x2dd424dc7cb0936 0x21244f687ca899b) (w 0x20bc30f881f0c3a 0x2e3c43344cd899a 0x18c3fc8897066e 0x155c2418916866f))) (q (q (w 0x1e440d48b1b111a 0xcdc31883c11716 0x214c03187f9095a 0x225c3e5849b099a) (w 0x3d45ba882e866f 0x1f2c2b4831d0ff2 0x2dd224dc33701d6 0x20ac42944cd81d6)) (q (w 0x1dd407a87f900c6 0x126c266882f017e 0x212440f833701d6 0x1f2c42d861d0c3e) (w 0xcde42d8050817f 0x50a24dc7270ff1 0xb2449b44cd8216 0x187c40f4695833a)))))) (q (q (q (q (q (w 0x155c27989aa9057 0xb5c2588223037e 0xc7c3fc83230fc6 0x22e61e08790911b) (w 0x1fe444685170fba 0x2c6c19187e3063e 0x6fa446c1ad0962 0x1cfc38b89f50856)) (q (w 0x10ae0d684b107f6 0x21244298d0f112d 0x116c32c8b051342 0x28a38bc0bf111a) (w 0x287c0c38c410156 0xc7c310800b11de 0x1d6c38b87f90212 0xfcc28b87dd098a))) (q (q (w 0x28e0d684b10446 0x42433989a11361 0x18d42ca81ad017e 0x309442440ab8962) (w 0x1f8c05f865907e7 0x18bc44d80ab0ff2 0x20421884748157 0x2ac0338659160a)) (q (w 0x28c0438557111a 0x21e25881ad0856 0x5aa051c9fb0e39 0x113c22a80d30f9e) (w 0x1c745d0833f0ec6 0x42408381010ff2 0x2fc162866510ce 0x2ae043854b0a92)))) (q (q (q (w 0x12c418f82350145 0x5b404f80968147 0x53c416833f11a2 0x1c742bc8c4110ee) (w 0x25e3fc801105c6 0x28c04b863113f5 0x88c22a845b0022 0x15142a486650962)) (q (w 0x11ac05580870a96 0x25e085882e8023 0x1fe2008c011112d 0x219c44b8109171e) (w 0x27e04380eb0cca 0xf6406483bd0e39 0x33ea051cac9027a 0x28c037871d0e16))) (q (q (w 0x249419f87631592 0x2fc25888490efa 0xb5c04f801108d6 0x1994433890513d6) (w 0x2fc464861d010e 0x46043866510ce 0x25aa043c31f0621 0x212405f808703d6)) (q (w 0x27c00887f90c3a 0x26ba008c82b112e 0xb142d28ab31386 0xf442098af0810f) (w 0x225c33988d4813f 0x5841ed40a3817e 0x73422f84710726 0x166a055c2c50b4a))))) (q (q (q (q (w 0x216c16a81619a26 0x214c22f8471072e 0x1d5422d80ab0b5e 0x1dd416284ad11ee) (w 0x73417580bf0022 0x46415882f017e 0xc1a055c59f1431 0x2302008c8970022)) (q (w 0x12b405187f9023a 0x13bc5aa40118022 0x2fe4868a788147 0x5ae0a784e5098d) (w 0x2fd20cfc19f0ea9 0x128457242238672 0x10ae297810b0673 0x218a218c4a1164d))) (q (q (w 0x21a223ac0110266 0x842688679123e 0x11bc07780f300ae 0x240c1c98127025a) (w 0x12d42ca845f10b6 0x1423c846b0242 0x68423a883d10c6 0x15b2079c475107a)) (q (w 0x20f443180050b2a 0xdfc3ce44b188ea 0x32640a483650b26 0x25e42ee84cb09a2) (w 0xeac021858b08de 0x18ac3f1895d10e2 0x15cc25887cb0d46 0x142ca845f10b6)))) (q (q (q (w 0x20f443188670a0a 0x157c605414988ea 0xd6c0d280890142 0x15d407587911932) (w 0x14144ae887116a2 0x1f2c18d8475107a 0x1dd443180050b42 0x219c0a4885301e6)) (q (w 0x214c2bb88a68113 0x1fe41b18a1512ee 0x141400285950112 0x11d441e886310ce) (w 0x2864a687908113 0x90445781eb1891 0x235404281c504be 0x142ca845f0b46))) (q (q (w 0xb5c43180f30eea 0x1f8c06a80a08293 0x20f422f87f90292 0x526079877508ea) (w 0x12c606c80cb0e39 0xa0c26782771441 0xbd43d8871d0492 0xc417287b48507)) (q (w 0xc62ca87b10506 0x52401881031165 0x3cc3ba8863000a 0x247c4c240318112) (w 0x1a9435484d10ce2 0x159401182bb08de 0x235448182d704be 0xc463f83210fc6))))))))) (q (q (q (q (q (q (q (q (w 0x11d441e845f10b6 0x3cc3ba8863000a 0x159445740318432 0x1422f88d51206) (w 0x117c12f898505ae 0x1dd419087e310c6 0x345a044c0f318fe 0x224281885b0d06)) (q (w 0x1dd419087e304be 0x11d441e80f318fe 0x8c481414988be 0x27342bb83b284bf) (w 0x1407b8c490e46 0x140c46a825f0292 0x31fc19087e30112 0x1dd44318475107a))) (q (q (w 0x12044c21901e6 0x28207bc8631012 0x1dd422f8c0b034a 0x20f4044803101e6) (w 0x54417b408988ea 0x3cc3ba80f70112 0x218c002879f0062 0x25ec044c61d0063)) (q (w 0x22442440a18f96 0x11d42c9883c81e7 0x14fc64b84d108fe 0x141422f885b0342) (w 0xfca07bc475107a 0x5263f187cb0112 0x5220a8cb091449 0x526018862f1136)))) (q (q (q (w 0x336a0a7c14f02b9 0x584654415d80f6 0xe5c0e688cd0b9a 0x214c0b0c2c51286) (w 0xc442d88490b5e 0xc42d987cb0142 0xc212fc031112e 0x5844244283912e)) (q (w 0x1f2c050885b0112 0x22601886210fc6 0x26fc04480f70ee9 0x97c0a487f90062) (w 0x22623a86430cd6 0x20f4281843f14f5 0x222c34140a188ea 0x325c50b893307d2))) (q (q (w 0x16402f80a108e2 0x6843e5845f10b6 0x25641418475107a 0x1dd2050c475107a) (w 0x22443380a10df6 0x22601881490ff2 0x32e41f040a1866e 0x165c42987fd034a)) (q (w 0x214259861d1092 0x11d441e89a30f22 0x8642b4877505c6 0x28601880890142) (w 0x1fe4429896100c5 0x1440d084290b2e 0x11d441e885b01e6 0x225c05080890062))))) (q (q (q (q (w 0x10440df40318062 0x2b40c680b30a52 0x41438e40518406 0x2d8c4174063821e) (w 0x226316881f0062 0x18b440f8031012d 0x20bc08589e4812f 0x286316881f0062)) (q (w 0x19c41e834d0ea9 0x13f41908cd1035a 0x32c38e83bb0912 0x20bc06c80630942) (w 0x284316881f0062 0x43c2508bba80c7 0x207c018882f0143 0x2a1442940f38c5a))) (q (q (w 0x7cc45f885281ef 0x122427e814992ee 0x16ec1b184a10776 0x20bc090810f01e6) (w 0x18b440f87cb0062 0x3da079c86700c6 0x13f424483ab0772 0x20bc25080970292)) (q (w 0x18c3e5879f0062 0x219c1b1862d103e 0x444250813e80c7 0x12c403187f90b76) (w 0xc4417812101e6 0x18e044862d103e 0xc8c627815d0285 0x20bc03188630946)))) (q (q (q (w 0x42c316881f0062 0x18b440f8031105e 0x2260d5875480c7 0x1e443aa84d3136d) (w 0x6b40d281ab107a 0x18b440f80630322 0x241c4b8879880c7 0x17ec47f409786c6)) (q (w 0x3c41628c7c81e7 0x1c741df849081ef 0x274c27e80f7003a 0x1e4436780c7186e) (w 0x216c135836314a2 0x25c3f180eb10a6 0x20bc5a680f101e6 0xd8c528829d10b6))) (q (q (w 0x243c0d089371496 0x1b2450b88d881ef 0x30dc55f81ff0d62 0x241c07b86cf0666) (w 0x2d3407880f304d6 0xd8c52889371496 0x3ce04b81a1053a 0x2a6207bcb770e35)) (q (w 0x273c09641498b32 0x1264538415d824e 0x263c17f41618a36 0x80e1d38476837f) (w 0x27da12fca0f1681 0x20467042838352 0xbde24482e58776 0x19f2191c3631761)))))) (q (q (q (q (q (w 0x2ed41c5433386ca 0x162432f433781d6 0x128417b434d8922 0xe9e069887a85ef) (w 0xe2c14282890b09 0xd8433e43b38ffe 0xfa60f587d887c3 0x104629181a913d1)) (q (w 0x314205fc499017d 0x22aa22fc0f51692 0x108c2bf44758592 0x12c62d1882488ff) (w 0x12ce27184f11599 0x5225ac0ed1619 0x207a247c48f0e66 0x18943e944c589a6))) (q (q (w 0x15160758888899f 0xfda2a4c1a70fb5 0x1b1c4ec42298452 0x155e27582028a97) (w 0x207a2afc10107ed 0xfda2b2c82f0062 0xfda2b6c0e101a2 0x145c0b545759732)) (q (w 0x2d5457389ac82d7 0x195c14a457787ee 0xda414685eb03ee 0x16262fd8a348af3) (w 0x17ac0fb8a4b0529 0xfda0fbc369051a 0xa36564813d00de 0xfda14ac5250915)))) (q (q (q (w 0x13ac14845258192 0x313c05083f68523 0x3c4673458b9642 0x118c230802107fe) (w 0x25f40938543025a 0x65c269894d12d2 0x16ce5368a9e8b4b 0x279a2ddc0771271)) (q (w 0x33444fd83f70bb6 0x188608884a10142 0xf6a318c2db19a5 0x32c401383b90b72) (w 0x126422a84eb0aae 0x45c1fb45578746 0x4cc3b34657823e 0x4cc3c146598eca))) (q (q (w 0x129414846738f0a 0x209c09988168523 0x1b1e03187748d47 0x208a26ecc7709b9) (w 0x133c41246fb958a 0x2f142038398899f 0xd0463843999842 0x275c53b89128e2f)) (q (w 0x1c7624f85648e37 0x20f2170c52905c1 0x12441147338022 0x26ec19583f68e7f) (w 0x1df656c82468657 0x1fe23cfc61b0ff1 0x13d432047b18c4a 0x1f7616287d08fa7))))) (q (q (q (q (w 0x1f8e3c180490f09 0x8a23fec61b0021 0x2abc1fb42298cae 0x1ffe30f85648caf) (w 0x16bc24f83b90e29 0x1e7c08e87508e2b 0x6e60dc80a48ea3 0x1e7e16c83411249)) (q (w 0x187c415c61b0ac9 0x1f2a3a8c751105b 0x186c41e48698c36 0x139400748718ffa) (w 0xd440b7487b89e6 0x13a427d8bda9117 0xc60248030911b 0x13d4568489b9062))) (q (q (w 0x226c2358714914f 0x254a38ac9cb0c3a 0x26b410144ff89fe 0x102c1ec4203801e) (w 0x2642205c3d70b1e 0x41c2af489b8c3e 0xfbe1a383ee820f 0x12422afc6230ee9)) (q (w 0x23065c788af81d6 0x8b239fc73f1025 0x24d2464c36306c2 0x3c00a80190ab6) (w 0x28ba276c4f109da 0x12c508455b8216 0x124e249874491a3 0xde604d83790315)))) (q (q (q (w 0xf5a00ac0150f51 0x102a025c3bd0096 0x2742027c047009e 0x139400a440b8b9a) (w 0x52385c4f30e16 0x18dc45240158032 0x229631380a48f53 0x16ca254c4a90e39)) (q (w 0x520cbc19709a6 0x12a38ec4e909f6 0x1172004c0090752 0x84c4ad8af1085e) (w 0xbd430e861f0012 0x20aa004c5af0ea2 0x24575800f15da 0x187c4ad8af1085e))) (q (q (w 0x20aa004c5af0c3a 0x2630f80090772 0x18d41b186530e29 0x7ac07582310606) (w 0x22fc1dc848716fa 0x187c4cf882b1512 0x1ccc00485af0ea2 0x2e143ff40098c36)) (q (w 0x186c3a882f50012 0x12a2004c61b0022 0x182a004c0090c36 0x5ca008c56f07fe) (w 0x146c1e38adf10f2 0x182c20082d08097 0x199c25f41738c0a 0x8c60ca8b568427))))))) (q (q (q (q (q (q (w 0x214a1d4c19116b2 0xd8c59744018c36 0x17340e98b4a88bb 0xdb60f9836c890f) (w 0x24721f0c35d07c1 0x14c406144a981ae 0x134c4b18aa68187 0x1d743e2877b12d2)) (q (w 0x14c61da855a897f 0x1854309843505d5 0x28dc2258860886b 0x1f0c00487c88ab7) (w 0x16be31580a48adf 0x2922e6c62d0149 0x25cc05240d581aa 0x38e071888a8c27))) (q (q (w 0x2062315c94f0715 0x117a316c85b0c4a 0x3d42428afb0afa 0x205c2ce8049102e) (w 0x17c043445f8092 0x1145ca88150f76 0x16ac2d8850905ba 0x6fc17f83030e46)) (q (w 0xd8c5a682bd110a 0x12422f80f51032 0x324c48080a4810f 0x147c3088365062a) (w 0x16744ec8883165e 0x3d654e8219147a 0x1f7c0dfc62700e9 0x2aec024862d01ea)))) (q (q (q (w 0x11e43128601010e 0xb760248aa0857b 0x205461683530251 0x283423e86110c46) (w 0x12458c8881057e 0x2ddc28486250432 0x16742ef847b075e 0x117e20185d886a7)) (q (w 0x31bc1be837f0c56 0x160430a80bb05d2 0x2941a983650b9e 0x142c28482dd16ee) (w 0x177c2ce82bd075e 0x6fc40b82190c5a 0x18940248121010e 0x324c65182e88177))) (q (q (w 0x17620dfc3af0f3a 0xd7c2ce81bf06fa 0xb7640c8ba706ca 0x100c0df837d1155) (w 0xd941af859d18de 0x3d419641bf974e 0xb742ce81bf0a3e 0x206417181210c5e)) (q (w 0xbb207acba70fd2 0xd620dfc34704e6 0x6fc51442dd832a 0xb8c32180f9102e) (w 0x8ac00b85351022 0x117c67741bf82aa 0x2ec3dd82c51752 0x22a430686590b02))))) (q (q (q (q (w 0x167458c888116ee 0x6fc07c8817140a 0x204429a881905c6 0x11641a140bb9042) (w 0x319c07a80ba8687 0x204407c8817140a 0x6fc24c84af0cb2 0x198c3338821103a)) (q (w 0x8ac0d785350aa6 0x116c46c82e302aa 0xaf4196851e8177 0x20743e380870fd2) (w 0x22a425685d30eca 0x5440880f9102e 0x148428b851d1042 0xb8c05d84fd0a46))) (q (q (w 0x2cba043c53511b2 0x1d440b8a0501ea 0x24ba05dc2e30eca 0x2ea07ac17f02ea) (w 0x33c3eb40bb837e 0x1ecc07a80bb014a 0x217400a808f09fa 0x20440d781550456)) (q (w 0x207429188210a3a 0x145c1a188a70cce 0x8ac0438b59010e 0x2ad2043c155035e) (w 0x78c05240bb821e 0x6fe0ed80a481eb 0x2920edc86d0149 0x37405241e38632)))) (q (q (q (w 0xaf644780a481bb 0x39218cc86f0149 0x37c05240e585c6 0x3a617180e881bf) (w 0x292065c0cb0149 0xc8405240d981b2 0x77e0ef80a48643 0x29218ac3150149)) (q (w 0xb8c1964317862e 0xca61718328865b 0x292193c2e3064d 0xd5c05242ef85de) (w 0xd461a880a48687 0x2921a9ca2d0149 0x2a8405240c7818e 0xa7e14f80a486af))) (q (q (w 0x2921d7cbc10149 0xa04052427f84fe 0x109621280a48503 0x3e2179c2f30149) (w 0x297405240f985c6 0x1d6171807488b3 0xdea169c2e305a5 0x33c05242e385c6)) (q (w 0x18e03180a4819f 0x2921bdc6c70149 0x38c052445f8b16 0xe5c4848c2c814b) (w 0x11c430b82ea81c7 0x1e82010c021003e 0x521cbc5590bbe 0x1ca223dc4e709ee)))))) (q (q (q (q (q (w 0xd9c16b8301132e 0xd9e0e581c7127a 0x24da242c0ed0cfd 0x285c56c44ad856e) (w 0x11761748a7708ba 0xcf433184990095 0x12640b0804a89cf 0x198c307804b867a)) (q (w 0x14263fe88630c4a 0x1092285c44f0f59 0x2ba2bec35113b6 0x126456b458b80ee) (w 0xf4c023848c8b9f 0x125453345d98776 0x194e18b830e8c4f 0xfb232cc6b710c5))) (q (q (w 0x142a35bcb5501a2 0x1b1e24c8cb113be 0x79c38ac62510a5 0x1d4628e8a008e53) (w 0x1ca647487290029 0x3041e9804707ed 0x1c5455a83b90d8e 0x1ca422a839d0522)) (q (w 0xca401740478932 0x10642eb825504f2 0xfdc657802d0aae 0x15cc39386290182) (w 0x187c1488625008e 0x11541ce85d90b9a 0x3a016c7510932 0x28041698171098e)))) (q (q (q (w 0x1fba017c02d11d2 0x227c2c287c103e6 0x261c19485dd042e 0x218c3e386690ae6) (w 0x5c61e184c702f6 0x304449826d0031 0x1542060c02d0932 0x3c013854f02e2)) (q (w 0x1894017861f006a 0x93c1d585cd01ca 0x2e6428e88e91402 0x1c9c31484990182) (w 0x9e01680470ae6 0xb424c848f07ed 0x15d2017c0cd195e 0x9c068849916aa))) (q (q (w 0xe8c3974027805e 0xb4013848f08ee 0x31426340278932 0x9c00c85130916) (w 0x6624c802d11d2 0x13ac27088e90029 0x13c453c40198032 0x319c0fc402789c6)) (q (w 0x220c1d68a9d165e 0x2044016c597090e 0xff42a789c909fa 0x259440c80150a16) (w 0x15cc50281ad095e 0x1d1423a881c805f 0x153c29b8213087a 0x28140d684af005e))))) (q (q (q (q (w 0xffc30140358ae6 0x207401685cb0292 0x2c6c29886671022 0x28140d684af1032) (w 0xb640f85970ae6 0x61401785170069 0x2aea016c81f005a 0x27c5c785b903d2)) (q (w 0x204444f83ab08fa 0x113c58d85310cce 0x6b42578035030a 0x13f42cb8573140a) (w 0xb640f8815005a 0x20ba017c4c9002d 0xd640f883d0936 0x262a023c5f71909))) (q (q (w 0x19cc3c740c18a36 0x1284087813c818b 0x3241f640d180de 0x1f4c41740e581a6) (w 0x43e19f83490f0a 0x52614782931279 0x1fe20b8c2b30dad 0x67c3ba417b91aa)) (q (w 0x67e2288014830b 0x7a610e8d1305d5 0x153a0fcc07707ed 0x140c2c342138a16) (w 0x87631287ca842f 0x29ca127c50b0a99 0x19440f5835b156e 0x190c2ce82b39106)))) (q (q (q (w 0x177c15943ad8bbe 0x1812159c7bd0c86 0xd1c16082e704e6 0xb9e31187ca84e7) (w 0x153a022c0451925 0x146c0da845b0932 0x10661b28bd48787 0x11d604580df02dd)) (q (w 0x1ef2134c2691261 0x11de10e87bb0062 0xe22247c49d1649 0x1b9c3d043318662) (w 0x2b0c32686bb0c1a 0x28cc14283ca8937 0x45e08b8490850b 0x10649e80411111))) (q (q (w 0xf2e23983ff154d 0x295c3e287990f6d 0x8743dd897d0a0e 0x13d43e543ff8336) (w 0xfec1e289c88923 0x128459c810b027a 0xf165cc84910366 0xeb2248c10b1835)) (q (w 0x177c51d82390a0e 0x1f042ac84790f8a 0xb9c24888e70f86 0x8e63e483c50f7e) (w 0x21a411c8b630f99 0x16e431785088473 0x139453c8a71013e 0xb9c10e879509e6)))))))) (q (q (q (q (q (q (q (w 0x12645d1851b0932 0x14543e543c58a36 0xf1624c83c50a16 0x964149832f03c1) (w 0x34741c6860b0c12 0x12020f0c1a10a82 0x1f2c0f0899b0376 0x1f043d585430996)) (q (w 0xf143df81a105ce 0x8e43ae821d0f76 0x10bc57a432f887a 0x243e58b7918ae) (w 0x120419787c88903 0x16e4578432f8a5e 0xfac173821d14e2 0x2dc64643b5876a))) (q (q (w 0xab44cd82c91372 0xec265855b03c2 0x49c07d812d0b66 0xb9c3e087c5086a) (w 0x2de0d0821d0f76 0x1f2417387ab114a 0xf143df832f10d2 0x7863e582390eba)) (q (w 0x1f1405b877d1825 0x229410e87bb142e 0x7843e682e70f56 0x2de3e582390eba) (w 0x8743dd87c502b5 0xb9c3e085970ab2 0x1f2400487c30bbe 0x7843e68479016e)))) (q (q (q (w 0x2de11c875d0342 0x1f043d585970add 0x674315415b85ce 0x153c39e899b087a) (w 0xcbe0d484fd149e 0x79c1e2c50b1391 0x6a419782b30f86 0x12640ad87cb09ea)) (q (w 0x7843e680b70f7e 0x2de23c82390eba 0x2b7c19e880f0c81 0x1eea0f0c4f50cc6) (w 0x11da11cc21d0062 0xdac34240b7816e 0xf6c68883930756 0x8743dd87c30b72))) (q (q (w 0x21a421e82e70f82 0x1ef4250808102b6 0x4441ff42b38472 0xee421584890f9a) (w 0x2c5c25084fd0566 0x112c21f873d097e 0x1eec269819b0a86 0x1ef405b877b043a)) (q (w 0x108c07b421d8472 0x2c043d38a6b0bbe 0x1f043e28559075a 0x56c11c87bd05ce) (w 0xfea07bc8690f92 0x1efc07b87c30772 0x56e11c87bd043a 0x1cf41fd8027002d))))) (q (q (q (q (w 0x1ef43ca815b0332 0x1f2c10e87bf0472 0x1f0a0adc0b70ef6 0x2e7407b80eb117e) (w 0x1dec0ad875d032a 0x8743df8499016e 0xed205bc2390f7a 0x21a411c87bd085e)) (q (w 0x142c276854c81ef 0x2b7c331851501ee 0x2dc3e6851b0f96 0x1ef410e87bf0932) (w 0x145412740b78472 0x3de24c851b0cc6 0x231a0adc4e309d9 0xd9c46a421d8a42))) (q (q (w 0x93e02089828473 0x1c6a159c6831529 0x21fa173ca8b0cfe 0x16bc47e432f8216) (w 0x142e6876486d7 0x232a1b5c36b075b 0x1c2c1e143b58bbe 0x237451b841b0ed2)) (q (w 0xb2415b87370d8a 0x1dbc16886050c06 0x1cdc163889c8787 0x3b40788670858f) (w 0x4a401e802487d7 0x1a9435783eb1312 0x13143c840258402 0x208402488308403)))) (q (q (q (w 0x1fa409987ea87ff 0xb5c012442b8fda 0x1d140248746804b 0x120661782e688ef) (w 0x32d436c81c705d9 0x2ea421f86ef0716 0xb142cf84d10996 0x14fa25fc5df0342)) (q (w 0x131630484450efa 0x1172263c3b114d5 0x11760d082d7095a 0x12b607f800300c9) (w 0x2da276c09b1379 0x103c1e94245848a 0x16a4002440f882a 0x1b603680b6882b))) (q (q (w 0xfda120c241016d 0x3c464644f38bb6 0x1426093812d01da 0xe241c6835f19d9) (w 0x1ea21afc9d71a12 0x1dc411345138806 0x89a2a6c1cd128e 0xa1c3c042218442)) (q (w 0xe3401d838905ba 0x155e1a4812d024e 0xd422adcb9d0f21 0xc5437b830d040a) (w 0x15be1a9876c840b 0x1d9c2d789930759 0x15d644b877315c2 0x14bc60083ab0c75)))))) (q (q (q (q (q (w 0x1dac00285590ece 0xddc2e685af0eca 0x95404c82148b0b 0xddc29780e7031a) (w 0x2941518cf48133 0x1dc05640a589ee 0xc544958584815b 0xd4c44b87730aea)) (q (w 0x129405142558ade 0xebc04d804c8147 0x1e342918377031a 0x190c0c882f50462) (w 0x1361508255032a 0x13602683151165 0x23c00280a51025 0x326c41186fb11f6))) (q (q (w 0x30c1d780991076 0xddc5e182e10c26 0x1343c387a30e92 0x6540d0819d0322) (w 0x26c056404d84aa 0x22c08c8b47042a 0x173440940998caa 0x20ec47d80050137)) (q (w 0xddc04c830d03c6 0xc6204cc11d1046 0xddc04c8315040a 0x2663c387490caa) (w 0xc54102831907ed 0x16e404f40a586ee 0x5bc27785470b5e 0xd4421784330122)))) (q (q (q (w 0x342fa865f084a 0x64429189e301be 0x1d4c5658744801b 0xdc03b874d0e8e) (w 0xbbc28589e90742 0x3c43d809302de 0x37c05281e3001a 0x46408983f7029e)) (q (w 0x13404c8523023a 0x9540ce81a1032a 0x2602006c3770322 0x44c052800d04be) (w 0x26429183770232 0x6740d08195009a 0x312006c19104aa 0x1de451586650b9a))) (q (q (w 0x54c26a400f8a46 0x31427584e104e2 0xde201bc257112e 0x3a049c25d0986) (w 0xddc2918093006e 0xde44b80c4801f 0x3c01b84a50751 0x8c4291811d0226)) (q (w 0x6540268099001a 0x64412a819d0342 0x171c0ca8790801b 0x1d92007c5c706f6) (w 0x1dcc3b381330146 0x13bc606857c806f 0x4c29185650eaa 0x171c1bb8a1d019e))))) (q (q (q (q (w 0xfdc0078037033a 0xddc50e811d0226 0x3400481910212 0x13637d883c806f) (w 0xde01b811d0342 0x1dcc3b387e70759 0x241bb8459006e 0xd4c08e800d0b5e)) (q (w 0x1cc40cd801a806f 0x1a4c47187688037 0x21ea007c00f0127 0xfdc048816f0562) (w 0x7941a880cf0296 0x2f0c29181c30312 0x6441bb8a1d06e6 0x246007800d006e))) (q (q (w 0x1d940028d270ecd 0x15f45f38c9f09ee 0x1f9c0d187370186 0x243b9876904fe) (w 0x2660c882e102aa 0x11d407a84130b75 0x326c15e873101be 0x6843a480c3011a)) (q (w 0x10941a88099033a 0xdcc5e182e10386 0x3c0488377143a 0xdc14085af0322) (w 0x8d2006c353001a 0xfda007c3170322 0x3c35a80d90196 0x6643c3400f862e)))) (q (q (q (w 0xa7c1798a5f0e92 0x36409d80730052 0x4840fe83170322 0x1cc2014c109001e) (w 0x35409d8a071332 0xc5c5f74037862e 0x1e1c0cc87490123 0x6440848029006e)) (q (w 0x1cfc0314099801e 0x27c23c88ac813f 0x374065801b00ce 0x1e1c0cc87490132) (w 0x3c18b8191006e 0x28201bc0290212 0xc43c24099862e 0x6c06a88cf0132))) (q (q (w 0x3c0c880d50196 0x297a007c19b0052 0x3c0c8813b0102 0x6e18b8109006e) (w 0x24450389990e69 0x68c007813b0036 0x42418b8191006e 0xdac3b3400f8052)) (q (w 0xa645285648037 0x14c60440378b9a 0x2714187815703b6 0xdc08e851d018e) (w 0x1cdc0d08748806f 0x6740d1876880a7 0x266452837a8123 0x237c47383b51069))))))) (q (q (q (q (w 0x68441f873109be 0x55c0ed85af0132 0xc4418781eb06b6 0x3408e80c7138a) (w 0x1ebc002409f806e 0x68441185af0136 0x3c01b809f0036 0x6543b9403782c6)) (q (w 0x1894339409b8f1e 0x6544528790813f 0x5a01bc099006e 0x5c04f40a189e2) (w 0x138c4498270814b 0x27c08e80a1014a 0x24c0ca82310f22 0x3c01b81e30136))) (q (q (w 0x138c4498be6813f 0x1cdc08e801709e2 0x24c00d87590332 0xdc0f1809b013e) (w 0x3e04f837b001e 0x6e0c58309030d 0x2bc3d9807707e1 0x87400d814b02ca)) (q (w 0x6e22d8521013a 0x52c0c0858b07d9 0x23c3ed80cf02d2 0x6c38580150aa6) (w 0x3c0c8845b0906 0xdc0f186690026 0x22943aa800d114a 0x6840548099033a)))) (q (w 0x189455d400d8132 0x42c3cd82f6801f 0x7c40d887da8037 0xc9a01bc1bb0a5a) (w 0x1cc251834309da 0x6c459d83a70272 0x738216 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,220453289377796),(4,2040039),(5,8302007711856162185364),(6,12281348129),(7,139102583701558),(8,32644834507268216423055401),(9,163),(10,14631420108),(11,123709823836305),(12,15101255893),(13,67103315908305068416442422),(16,46732801024005),(18,30831297996714905113403396),(19,9335065932723656384674),(20,14363033652),(21,7969880750134456926341),(22,564568667813595336066816704565),(23,123709487718493),(24,712789),(25,70126110225840184721842312),(26,1134959888427548726),(27,5132001815967872023139671870595126),(32,34088551882759),(34,262464748901864310168371920935),(35,1144041314314805454),(36,16979255381),(37,1153061709319774423),(38,15034138720),(39,70126220915314025257164935),(40,5172638428141446196032343280566408),(41,1008889889078648848),(49,16912687156),(51,972878684850626695),(54,84121834545192),(57,42041298029179997322649725572933058693),(58,1139537709519003701),(67,9335065927771961303124),(68,138549270880272),(72,123155503128593),(73,123155772538913),(74,67102135271651103778979985),(75,572015433302335517),(76,426008),(77,1116978479696379937),(81,123709353599109),(83,32039854985043497386942496),(84,15033172020),(85,572016533216559145),(88,8228184702363708260488),(91,1376296),(93,1040449725718012039),(95,557140121105158535093331165341),(96,77380661308242536896782496),(97,9408771827179080302737),(99,118208037281844),(103,86321663098932),(104,968361891083747463),(109,117108257235078),(113,55531041890309),(114,7563894739682481840262),(115,67103315912816914985099409),(116,7822122130718134927413),(121,38387305941928594718916633),(123,1148557008301686999),(124,9372085527150213128245),(125,31435797993665150559920133),(131,10268893316),(135,77379960331966627763953717),(139,999917328065290387),(145,1013423728363749521),(149,36573806527539157284364295),(153,123703179010133),(154,127008492937366),(156,8117414155484079988869),(164,61026586763311),(168,2150190459931630967371980058279940),(171,105015642783906),(172,9371648620262064889941),(173,139103322218702),(174,1842020079102066713),(175,463901001746030614),(176,140203236532439),(177,983092),(181,15101288605),(184,468430991464456233),(185,267426484357400283168182239276),(186,8228238735114278961292),(187,7315234848),(188,38085074311363111414013996),(189,138550679347236),(190,6376087637),(191,707149264137011284),(193,7181353014),(194,1134990678645547041),(199,3800421122591875735577),(201,15944596463624),(203,3911164660520807800857),(207,119860794851473),(220,8412152194057900466201),(221,139102919516317),(222,1035911485299957784),(223,95119098552372),(224,105015642824869),(228,140203236384913),(231,3837377684775725506565),(235,10773348923201055662084),(236,55617339886213689806479454),(237,828757449729155124),(239,92919806599220),(240,77078356115907128467931293),(243,127008694296791),(244,262474420123908747719285481476),(248,981897982156128310),(251,572013781216280623),(252,80274080735366),(255,10847144907794660253702),(256,1135023664799686749),(257,65894427121817113412665477),(263,14905446648646713327622),(265,8302034753247485034656),(266,1035923583082487942),(267,53332153065504),(269,279256165937225769),(272,727940178934492593807220351012),(273,1837537925454880831),(276,8523368657783106977924),(277,1139534415614607388),(278,311994441502579288907440308268),(279,968375087236694163),(281,127008090284167),(283,83021651173429),(284,38387305730235222037151769),(285,3763527634444456624153),(288,8560118003803140194344),(290,8560118009300698333224),(291,1819524075560017952),(292,9297848146915528572982),(295,17614339903451804111510816558892253223),(297,38085074311363111413989420),(300,57180980633648),(301,6174711827),(304,9445746394417000456352),(305,3691372576),(306,102266259734690),(308,270246217769164845),(310,1013430327178879126),(313,495453137172578349),(317,1148518521433751577),(321,9445746394416664912029),(322,4685968447862754123823),(326,65287897924442826694885522),(328,123709353992340),(330,1148538315999994006),(331,138550747259012),(332,32039854985043496917008413),(334,572010483016982553),(338,84023517582450822507331602),(340,139654017433743),(341,824249994830913561),(344,1148531717184946326),(345,3099395315889243996164),(346,436883251869720593),(349,10773348928149529100292),(351,4160954385),(355,45944494303102277114994712),(359,70126220757660545743331415),(360,4095641104608263618604),(361,5756068781163868618805),(362,6778429485),(366,29140078272537),(367,47832447008787),(368,9408825870374608806038),(369,614083245963688405561469206581),(370,534855084076622375872529350801),(371,314468808468245914489305841670),(376,463926291520200745),(380,959367885968556165),(386,270245116848054277),(387,16913473636),(394,101717107875892),(395,101717107744820),(400,101716168220724),(401,572010483016982557),(403,1116994424628641845),(404,1116994424628510773),(405,66498779238544706290983046),(406,1116994423688986677),(407,1139547055435473016),(408,4161118240),(409,14352138904777051815980),(410,1319609671501783044),(411,824249994495393815),(412,1040453574142926998),(413,122060287959187),(414,1148557008301646014),(418,3557007377),(421,24741763350557),(422,77077544396111991228653718),(424,851275997957562420),(426,1153060607929049172),(427,688180),(428,3557138464),(431,15090008667724762652704),(435,314468808542086938928347389977),(438,56628540153892),(439,140200551833772),(440,140200551743650),(445,16911859736),(450,69826236973103),(455,574469466974913635768731762820),(456,534855082711522775972787028022),(459,98532140240017992838725710),(460,802221719300356454291347898377),(473,468430990793367584),(474,572014334193418278),(480,3691421725),(481,2843637681737389068589595998953475625590292504),(482,1013430877068910752),(483,9408979014756534509774),(485,32039928803547739469381657),(486,8117540287063730061449),(490,8560320688878397751429),(496,1751958533391704108),(500,127008962699303),(501,1751930493294796804),(503,314470321581096005162399907893),(505,1135032454114353193),(506,70126220825214540153864254),(507,9798992004),(508,1035947774888738918),(509,123709488152729),(511,1144053407936053374),(512,16711991398),(517,468429890006655012),(519,1067471872701546632),(520,1148541614333493405),(522,66526292647977),(523,65289632094028340084744325),(524,8523595823),(528,59380607868976),(532,53332152868889),(533,7896161326732369723446),(534,3691421741),(536,118207768854673),(538,55531981676597),(540,77380587498686663618895913),(547,436899746557460497),(553,1148557008704381135),(558,314468810313172552578465439769),(559,7969961814928219381812),(562,4685945929314459148375),(563,51682885181459),(564,990388907281769675807300927506),(566,53331481591837),(571,1139528367697166352),(573,121510330744989),(575,4058752127208774164559),(576,21103644626026186526166588562144960530),(577,1153045214363517085),(578,14942110411429681086468),(579,56631627259949),(583,1013431976378949785),(584,15503909017),(585,64078381673879059237888041),(587,7933059319581075726472),(589,21103725760616665366321801553984733228),(596,972894631258988697),(598,5639163528149804608873601035214854),(600,1026938370905677910),(601,9335065932723589333078),(602,17614360175956980570034520299795570692),(603,626464157218722869561577939092),(605,1837537925454864445),(606,70126220505421030774784055),(607,2576128494085509586768078576099353),(610,2576138398512776506956528384081952),(611,98532140235513292693028870),(614,7969961814928219381896),(615,139103523487844),(619,32040076400020526574714908),(620,1567305453124878364),(622,2150175606767886689423385835077660),(627,1148557008637272279),(633,1040449721691324548),(639,53332421566486),(644,2029322009687009394692),(645,15101280465),(647,76170296457911783168049284),(649,2576170585860566074028994335481934),(650,1148557008301678808),(652,1139537164662710374),(655,55617339782618253926056023),(658,707149264137011332),(664,118761685901465),(665,238713322386726929),(667,1013431976714248337),(669,8121049129),(670,7674633752568625463432),(674,83017289097269),(676,112710479126663),(677,572014334193680454),(678,5963285945833097349437124338106409),(683,3910948452000807985156),(685,138548934287382),(687,15369175064),(689,53332488167441),(690,16913187028),(692,1135044007710490648),(693,4026736657),(694,117108525670534),(699,7969961830870936600710),(700,4685941425712012869679),(701,572013781216305193),(707,53332622827552),(708,14646962521644095184919),(713,572010484829118496),(717,3800484171886811750438),(722,3911146639523215286297),(727,1876020),(738,9408875427564709216406),(739,140204712927415),(742,1744948),(743,8560329705424642769032),(744,1639370194458083372),(745,1139536613564719249),(749,127008022667411),(758,140202229817479),(761,53330475188249),(763,1144045712361316558),(764,69826370822199),(765,247727118711201797),(766,572013783833567273),(767,923325894273106055),(768,1139528367697231896),(775,1139547059529613432),(784,968375087236645017),(787,140202162692303),(789,4685941421315644063776),(790,876628),(792,549493036447866899),(793,55528894382125),(796,8264708851355110244376),(798,4464575966839121977352),(799,68912756696696125531791401),(809,855784544783220788),(811,959367336481046660),(812,16644751480),(816,1148557009912258743),(824,213856219611140),(825,8301998720048258031644),(826,216055242866692),(827,3557064723),(828,218254266122244),(829,29139809837073),(830,1751958533056086060),(831,222652312633348),(832,3318039),(833,224851335888900),(835,885524789128048197636),(837,3318025),(838,66498484090646673965162644),(839,139098422280216),(842,69822679556113),(843,16979525716),(844,7859132660222821474341),(845,53329065615377),(846,32038748067792590045683718),(847,436899197472735261),(848,3318043),(849,8486515701484524347494),(851,3219749),(852,3252517),(854,172881056756119169842808993604425834897447),(857,3252519),(859,544758907139062813325907894406),(860,3350823),(861,1769972931565568044),(862,9408663718793830637609),(863,1783483730447679532),(864,9408875427564239454361),(865,1819512527466643500),(866,1842030525603495980),(868,1769972933713313868),(869,4058752127205888040982),(870,3219773),(871,32038784983802034472189980),(872,6510313489),(873,8264848494286016135264),(874,53332018634781),(877,32038858757263130502414340),(878,3252549),(879,3837355165128858140700),(880,3318085),(881,855785096552431751),(882,21442154643463),(884,3252551),(885,3318087),(886,140202162446489),(887,1824016129241759820),(888,224307217989731),(889,824242854582845526),(890,472933491916029989),(892,1837537925454839866),(893,139103255052384),(894,6789122481387425939589),(896,3318097),(898,3318109),(899,468430992672481327),(902,3318111),(904,1819512527802261548),(907,483381),(909,14905541226987667136544),(910,139103053660317),(911,1143994578694602878),(913,47832917008403),(917,819735405523927094),(918,12819111996),(921,16913473632),(925,69827176153135),(929,3911164640177695342598),(935,53330340814865),(941,9445746396066469290144),(943,4021840609816753848364),(945,138548934582325),(958,38387305919409498479829024),(971,17614035657403322253988199937570127876),(975,55529297059881),(976,98531513050719486512644174),(978,69822679687200),(979,468430992873742368),(983,1026943868463816800),(984,14295679030),(986,138553901129833),(988,1117012568181407864),(995,126459139006569),(999,927853683961716870),(1000,29140279623709),(1002,1139536064413335652),(1004,127008962699430),(1006,29139809861661),(1007,139103657705574),(1008,272378244403802785333784199212),(1009,1139528367697264668),(1010,32040076422539074668707916),(1017,534855083523314634201018392686),(1018,1639370194458222636),(1022,2040033),(1024,4161011729),(1025,1139547610023649437),(1026,1144039658134380649),(1027,1026920778719633462),(1028,138553766912105),(1029,1116972980930379896),(1030,1026937271394050132),(1037,59380608016401),(1046,2040022),(1052,38085258972461381534007340),(1057,122060287959223),(1058,1071984270166843558),(1063,30226281806182569916547076),(1068,2576140873485902440573578494033964),(1077,1035927977974374454),(1080,2039904),(1081,69825297276990),(1082,9408825870374407446678),(1083,4026982453),(1086,139102448812116),(1089,572014334193680422),(1091,828762940978290711),(1092,34088551882774),(1094,9335047913376740253780),(1096,954847243776589908),(1097,123709488226454),(1098,3557179421),(1099,2039860),(1100,391835709717291015),(1101,2039892),(1102,495453140125351953),(1103,495453140528439366),(1104,932333093527847048),(1105,127005875118215),(1106,2072628),(1108,119307280056404),(1109,544996034964226096),(1110,119307280056406),(1111,122060220710935),(1112,17046683732),(1114,932341890627543176),(1115,139104864895076),(1116,138548934533173),(1117,118210252177591),(1118,127558852731046),(1120,8191322751507100000309),(1121,9150413823506755076216),(1122,7637731257222756966536),(1124,274854729019061315146927759404),(1125,4685968447862754230310),(1126,486445391383175204),(1127,689132662241525788),(1128,1044962121640181895),(1129,3732416505116073471292965654962212),(1130,3691421732),(1131,17614380569795091880198395902717952032),(1133,572023680042401840),(1134,32039854985043497118449708),(1136,968383332164452484),(1138,101167351906367),(1141,140202229817497),(1142,436900846203306001),(1144,1044953874564694152),(1145,9408852906269715513494),(1146,1677860872),(1147,2751668241),(1148,119307280253014),(1150,1026904286045216792),(1151,32038784961280735921094660),(1155,69825498669118),(1157,9445881507353825247385),(1158,8302034751047588905117),(1159,572010484828921881),(1160,139103254085716),(1162,84122774044758),(1164,4685968444013792444464),(1165,55529364168745),(1168,4026867744),(1169,69822679760934),(1171,53328260309014),(1172,50583239622709),(1174,262474420308376188456381071364),(1175,1013394038865428625),(1177,32040223973969267557703684),(1178,9335034403677772824780),(1179,69822679744544),(1180,59243416400319521383055493),(1181,67624193400865),(1182,34088551882790),(1183,1139514621251829917),(1184,101167352086678),(1186,16711352344),(1187,3837377660034230853670),(1188,1819512527600934944),(1189,69822679785510),(1192,1819512527735136288),(1194,120411020517526),(1195,53332622442513),(1199,140754603008175),(1202,1013430876934627488),(1203,140202431127709),(1204,53332018757661),(1205,55528894308390),(1206,71333560125763489279221905),(1207,139103254118496),(1210,69825297104947),(1212,3557138473),(1214,436900846605959197),(1215,5608458745893250899992),(1216,140203706269879),(1217,262474118076930293647676858374),(1218,51682885427219),(1220,30240126844950),(1222,1010197156836168883433177014325),(1226,76472675441733133644497041),(1227,571987392802971689),(1228,86321730322579),(1230,38387490413869084560539692),(1232,138548129177641),(1234,38085074455495893823635532),(1235,104465954168855),(1236,9408911456352667582502),(1237,138548934516786),(1238,995412629462950021),(1241,140200082071705),(1242,140204444410009),(1248,454896551404675113),(1251,139098422149144),(1252,1013430876867526816),(1257,69825297080375),(1258,2150192940044241205894887984447516),(1259,69822142816288),(1260,69827176489054),(1262,8302007711856162185352),(1264,972895730301067411),(1272,3557171245),(1273,8523825199),(1276,7969822190145430036613),(1278,69825901322327),(1279,76776124715052714621108412),(1281,1787976884513071108),(1289,1148541614534877334),(1291,53332018831392),(1293,140202632265839),(1297,544992186539229222),(1299,140754602934335),(1301,9445881505701738938530),(1304,46733808074805),(1306,1787959290313760772),(1307,1837526928593731665),(1308,123315119569141137683497041),(1311,3173083187703512612868),(1312,257510570782376071020819980296),(1313,7181500464),(1314,53330475032593),(1315,4021840617514677665836),(1317,69822679752751),(1318,60480119504941),(1319,8302034753247350333585),(1320,34088551653395),(1321,136354743525417),(1322,53332421550148),(1324,572010485097603104),(1325,69823015288879),(1327,85771571437601),(1328,16979525732),(1330,3837386691973973729321),(1332,1117015317564457080),(1333,69825901404230),(1335,3837377674879047172133),(1336,127008492945623),(1338,127008022913177),(1339,1819512527668027438),(1340,981902929958592674),(1341,53332622835737),(1342,53329871052829),(1344,140754602934455),(1345,140202833797318),(1347,468430992672219143),(1349,22542136057861),(1350,968378385771577497),(1351,32040260876468462655946756),(1353,3837386691975785865248),(1355,138553432137854),(1357,139102582915156),(1358,8523595835),(1359,32040260876468462656159769),(1362,468430992873545735),(1364,4501496501875354517541),(1365,1004420926618452022),(1366,50583239319571),(1367,117110270566547),(1368,9408974521052444737726),(1369,3837377657284981891077),(1370,127008023158934),(1371,118210252169382),(1372,972895727079120967),(1373,1139528367697477686),(1374,972895723387936791),(1379,968375087236587583),(1380,7969714102104837243013),(1381,66527366406229),(1383,118761685704839),(1385,127008492937429),(1386,549710667369743584149977751590),(1388,14942434715138039472204),(1389,14610393321811267543116),(1390,1004420928631717972),(1392,140202162454711),(1393,1044953874564259973),(1395,14497276111),(1396,8560262141533486194824),(1399,1044953874766020741),(1403,1153061707776245966),(1404,972890232742617221),(1405,69826370789398),(1406,6493974569610130817159),(1407,140204444491991),(1408,572023680042573869),(1411,1643868844672458756),(1412,56628540227631),(1413,3837386691972967055367),(1414,17614360175956980570034520299795529732),(1416,32988368936977),(1417,1148538315999994054),(1418,80274080784516),(1419,53332622876701),(1420,572014334193483838),(1421,1153045214162182304),(1425,15101255833),(1426,999917878961954969),(1428,972895730301067417),(1429,486445940870610961),(1431,69825901346878),(1432,118761685311583),(1446,6509764630),(1447,549493036112338997),(1450,990910679572783237),(1453,819734303528853558),(1456,140203303690447),(1457,17114521753),(1465,972861642219094161),(1467,8523726907),(1469,34087612186641),(1472,69827176546359),(1479,69822679785494),(1481,53332622385169),(1484,15101255815),(1486,1946361878),(1488,69823015346224),(1490,8302034751047790600349),(1491,572004985123282969),(1492,60480119504937),(1495,53329871110173),(1496,53330475188253),(1499,6510067729),(1503,4161241129),(1515,262474118076966323544475885574),(1517,981901280825409620),(1520,1837528577726980174),(1521,727940178971584252433408524294),(1531,4058752127206894788649),(1536,122060220711095),(1539,123709958054038),(1542,140203236507823),(1543,12839352759550854438940),(1545,114905475432480),(1546,53330340872217),(1551,544992186538844167),(1553,1116968032187777040),(1554,55529028624425),(1555,15053020599040051159118),(1558,55528894382085),(1559,3837386660635610390535),(1560,1148557009174143198),(1563,33539064520742),(1571,468429893161033796),(1573,6494042131851214160008),(1577,88520954478620),(1584,123709555400851),(1592,4027015221),(1594,1148557008301703351),(1595,53332622811168),(1597,9150292209824074612856),(1601,117662039179350),(1602,130857387729111),(1606,1475820599486753849348),(1619,999917878961954963),(1620,55528894382121),(1623,120960574496901),(1626,1819524075560099884),(1628,7969822190145161552008),(1629,9408875427564239454358),(1630,463904850171043881),(1632,454914145603985449),(1636,65289853400915678338285701),(1638,55528894308381),(1639,34088887230481),(1644,7305658333200229924999),(1647,65289927187904618030112904),(1649,69825901084731),(1668,1842030525804879918),(1669,262472608211103519599451611182),(1670,101167352037529),(1676,104465886920727),(1678,53330475089945),(1679,97318457409577),(1686,468430991934283783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2697845 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a4039814b0e55 0x1e6c01b80e5132a 0x14b40f8808f0362 0x6e007801b0376) (w 0x6c27d84e903e1 0xde27c888c8037 0x88a039c0310c59 0x1284298409f8c8e)) (q (w 0x14e04880528143 0x80a048c1131331 0x129413040a581c2 0x3162958a70815b) (w 0x8b2065c4a108bd 0x167c0b840d58b7e 0x3760048ab081b3 0xcaa06fc4a105c9))) (q (q (w 0x16fc46440e1834e 0x44e144828481eb 0x147a08cc1cb0f2d 0x172c008414b8b3a) (w 0x53e2cb83968023 0x2da095c5590255 0x55631a8153864a 0x2da0b2c2cd016d)) (q (w 0x16dc05b4169837e 0x5c62d680b682df 0x2da0c0c5b5016d 0xc7405b41878b62) (w 0x70e16580b6837f 0x2da03fc07f016d 0x21405b40838106 0x1e603c80b6810b)))) (q (q (q (w 0x2da034c069016d 0x77c05b407180e2 0x78e18d80b683bf 0x2da0f2c315016d) (w 0x83405b41f1840e 0x80e10580b683fb 0x2da0eec1dd016d 0x82405b407d80fa)) (q (w 0x81e19080b6840b 0x2da104c23d016d 0x8fc05b420b8486 0x83610c8214816f) (w 0xcb210ac2190b71 0x864193421d8432 0x88e10185908433 0x8b6250808507ad))) (q (q (w 0xbaa118c89905cd 0x213a11ac129003e 0x10141cd423d8c2e 0x18a42b2423f88e2) (w 0xbe2121c7b50fb2 0x90212ac1e30212 0x4b212bc1e3010a 0x90c404425d80a6)) (q (w 0x97e45e85648487 0x235a130cc1f0dc9 0xb6c15d42719526 0x155a13fc6a70cea) (w 0xfda140c349060a 0x6541404285840a 0x300214fc85b0513 0x96c33f42a18772))))) (q (q (q (q (w 0x42c47c84888547 0x1a9400181d6857b 0xd1c340867d01fa 0xba41758a770682) (w 0xb5c17e82ff03f6 0x31ec1dd8b2881fb 0x21425081110282 0x86404241fb83c6)) (q (w 0x23aa165c13f027a 0x11ac018860f11f2 0x10c36d42cd90c6 0x492172c301127a) (w 0x147440842ef950e 0x50c08683f685e7 0x271c3ba410d9972 0x11e403a87de85ef))) (q (q (w 0xbfe03f814285fb 0x10bc4688aef07ed 0xee464285ab0bee 0x169c55982b28603) (w 0xfc02181288567 0x10e4d68b54807f 0x8bc18783750419 0x21403783f70bb6)) (q (w 0x836088814100f6 0x8be41986231079 0x8340f181eb12d6 0xe2c1ad8a8c860b) (w 0x644048828c8613 0xb14184428d8222 0xc14146820d03c6 0x4843218638851b)))) (q (q (q (w 0xc263ee8786860b 0xc560c8852f0d81 0xc163f683050612 0x29942ee86151351) (w 0x163a184c1f317ee 0xe2218cc3bd03fa 0x7ac56a431b91ca 0x177c0ec87f309fa)) (q (w 0xc864708b28863b 0xc965978ab91631 0x234a086ccc90219 0x99e13381c70572) (w 0x80c15cc1e31a19 0xcae0f189b2864f 0x382196c02311a9 0x5c42c840e188f6))) (q (q (w 0x11e402643438406 0xdae0348afc86a7 0x18f20c9c0610325 0x148400a43738586) (w 0x138428543758eb6 0xde625285550aa2 0x1b6036807907ed 0x1e613c827d0489)) (q (w 0xc4213cc52f1975 0x47e0f28205023e 0x9f63f480050fd5 0x2b821cbc52f1501) (w 0x108c44f43a783ca 0x10243af88dd0753 0x197c2ee8603149a 0x13f41ad835d06c2)))))) (q (q (q (q (q (w 0x6c3a043ad8972 0xb8400a401b8efe 0xd6425a43af8562 0xe9e1d387f887db) (w 0xfc628d848f0ff1 0x1e42204c1e319bd 0x1e2a14fc775053e 0x992209c8530a32)) (q (w 0x1cb406044258386 0x30633183c7067a 0xc821e3c5c70fd1 0x78c10680c901a6) (w 0x2384246420d8942 0x4c09780c901a6 0x39400a412f8942 0x17b408582cb052a))) (q (q (w 0xc8625080130142 0xecc304841d1265 0xece129837d0f4e 0xadc0d38b5b0c11) (w 0xd6407582530b8a 0x1d840d08717024e 0x227220ec35b0c86 0x1e9c13f44338592)) (q (w 0xec03282530d12 0x49c09683590042 0x69c21987370e2e 0x107408e82790322) (w 0x190c1ad865f0bba 0x9fe29784790306 0x116608e81a704f1 0x19222fc7610e6e)))) (q (q (q (w 0x4b434580210076 0x117c0d0812712a2 0x117e23c8183176e 0x10cc13c81a70e99) (w 0x197c3f885dd023a 0x14bc22f835b04fe 0x19bc1cb87f884ff 0x1a2c1d9895088bf)) (q (w 0x19417484710996 0x10cc16d846304b6 0x8401d85dd147e 0xd6438b8981142e) (w 0x2d34049878b025a 0x14bc13f87590efe 0x11e40c186430daa 0x1e9c4b7409396c6))) (q (q (w 0x69c3a482bf04a6 0x6441ac82810f0e 0xe5c08e866f04f2 0x20d43b487ed0e2e) (w 0x60c321862f0126 0xaea049cb6308f2 0x11c42688023066a 0x188c3da427f88de)) (q (w 0x2a3a049c0930f8e 0x15645858a93184e 0xf0a19ac2d70576 0xcb40718a550ebe) (w 0x342435f86a9066a 0x1d6443b83590682 0xb5c584876f0782 0x263412d4397942e))))) (q (q (q (q (w 0x3f4152855908c6 0x34241bf86810767 0x2c2443b839714ee 0x11e4321876f0eda) (w 0x98c35f439785ae 0x206a237c3590787 0x142451a846f0b7a 0x6842fd8717024e)) (q (w 0x11be0de8397872e 0x16641c5884d0e21 0x19fc12282bb055a 0x3c407680570d4a) (w 0xd6409683eb038a 0x6842fd88d5024e 0xb5c1cb859508de 0xe5e31782f50652))) (q (q (w 0x309c21383a903ad 0x1a0c2b18b930d4a 0xec076850907d6 0x9bc09681270bf6) (w 0x8220ebc87711aa 0xdc449e816503d6 0x1712104c01306b6 0x162409343a981d6)) (q (w 0x222410483a887d7 0x644029837f0106 0x71429786bf07d6 0x21dc46a8717068e) (w 0x20dc41a87691612 0xbd416b8329072e 0x14e3178b630126 0xfc4025c6630095)))) (q (q (q (w 0x1e440d983208127 0xf0402582f50c5e 0xeba049c0530126 0x6a41bb811d121a) (w 0xa7c24c851b0ff2 0x139c3ba420989ce 0x23cc1bf8544872f 0x5ac35f80bf07d6)) (q (w 0x214c1a38b090352 0xe5c43b87170f22 0x82442d82d70782 0x126428d801309ce) (w 0x2ec2029c0530126 0x8343c1834911ca 0x24e00981e30222 0xb2a106c1a505c5))) (q (q (w 0x12843178143025e 0x42c1e08783034a 0x204c04280930fd2 0x4be08e85c48127) (w 0x1fa43218add06ee 0xea62ee8432872f 0x2b740d389810e8a 0x16741cb83af8c86)) (q (w 0x68440b82810f06 0x24c3b287e91032 0x1afa140c0531026 0xd1c1a0839787d6) (w 0x684140826310ee 0x204c40c80930eca 0x30440f409380a6 0x30602980930932))))))) (q (q (q (q (q (q (w 0xd2440f822b01ed 0x14e04980530182 0x1443b832b0fd5 0x21dc1ac81788127) (w 0x68438b85f3182a 0x20a432180930ece 0x3241424093800a 0x42409d830b0dfa)) (q (w 0x69404281e306ee 0x29540b984728183 0xcd40ea832d0ebe 0x2c2435f86a911aa) (w 0x3f207bca1705ae 0xcd407b81d506fa 0x1aa4684800511aa 0xd1c16b8b090d7e))) (q (q (w 0xdfc1d940f78682 0x29dc684868101ee 0x30413e82d71612 0x1b543c286430242) (w 0x30604980051052 0x9fc265855904e1 0xb6c33b846304b6 0x75c010803b147e)) (q (w 0x684093812d142e 0xd1c1a080c10ece 0x208c41388290126 0x1f7c4294093800a) (w 0x14c049859d0183 0x3de31185648127 0x7560998179904a 0x75e28a850b1215)))) (q (q (q (w 0x2d3a138c663095e 0x2c3415184bb08c6 0x2c2c383820f1a12 0x171c13e82d710ee) (w 0x9c43b3871705aa 0x75407185590aca 0x4cc41486a30c86 0x14c04986a30b3a)) (q (w 0x21d406180148127 0x21f440f41d58356 0xc2c102817e841f 0x4241bb81a50276) (w 0x9c63f4808503c6 0x1e9c1608c7104a5 0x66c1a48bb1071a 0x206432182710f06))) (q (q (w 0x2f842a142719026 0x68c225881b0a82 0xb7c27f81468503 0xb5c616867f1406) (w 0xd0453b86bf0d42 0x34b4584881910ee 0xb5c44a82d70c66 0x205c107881304e2)) (q (w 0x14e04980531022 0x68409587a70e85 0xa04032812c828f 0x51c53b8d090d16) (w 0x2a4c07d812b0f4e 0x205c43e81a10ab2 0x14c3b2881f1032 0x154a029c0931026))))) (q (q (q (q (w 0xd540d480fb8a16 0xf043c1822b0a46 0x207c33185c70fd2 0x205c2ce80530126) (w 0xec45f140538126 0x2292049c5590256 0x14c1d3812b80a6 0x83e4528852828f)) (q (w 0x17ca138c5d50029 0x144417d8b17069e 0x1ba43668713024e 0x16043d081a10dce) (w 0xf9c2df85c10ede 0x141f282510496 0x9d42658a4684a3 0x206c2b1856b0bc2))) (q (q (w 0x23141b842818866 0x69c009865b15ee 0xa04142c7550106 0xd744ea428186f6) (w 0x1564142856b057e 0x285c54b87910502 0x19bc0d085a504c6 0x18bc128812b06f6)) (q (w 0x2d8c0a380530c86 0x14c10780530152 0x51e1ca8c468153 0x2a605480530051) (w 0x6d41ec84e5017d 0x4c22d8083149e 0xd6c50d41b58932 0x2a4273837a841f)))) (q (q (q (w 0x3ac509425180a6 0x2fc54142818ab6 0x146c140816b0352 0x139c12884990026) (w 0x2a602980290152 0x14c05485af0f8d 0x1fe42d2879080a7 0x207a054c83d10b6)) (q (w 0x1a7a029c0530256 0x21ac13e40bf8336 0x9464d381268257 0x61c11683a509e5) (w 0xa163ec81fd0772 0x940d0801f0259 0x188c3fc883d02f6 0x15cc2ae82850abe))) (q (q (w 0x5ee4788014803f 0x2142508b13018a 0xd32062c3b9030e 0x24f44c4835b01d6) (w 0xb06297859103d6 0x3141dc81870ec2 0x2aac457812685bf 0xbee1dc87ed0342)) (q (w 0x97602b808304b9 0xdfc1f58a430d7d 0x7ac156893d06c2 0x71412e8241048a) (w 0xbec43b88d504de 0x92122c1870e2e 0x68409680210b46 0xb7c12288070f5e)))))) (q (q (q (q (q (w 0x190c317801f0652 0x9fa00fc0c50ae6 0x88c00f40258dea 0x7e02983b9030e) (w 0x14944ca40f781ee 0x10cc49f87470272 0x1c741de85dd0be2 0x61c5b085910b1a)) (q (w 0x39434684b6848b 0xd6c07582e1002a 0x7c449e8989127e 0x91438e81eb03fa) (w 0x1e142b281a516c2 0x61c009800504fa 0x2092122c6d500a6 0x1d9a12ec5a30062))) (q (q (w 0xe5a122c005048a 0x68438b863304c6 0x20a4122882505ae 0x3dc12e800504fa) (w 0xc32122c01f009a 0x95c105827706de 0x80c0c3808503c6 0x1407b88fc84af)) (q (w 0x91412b801f0ece 0x68413d426f80a6 0x14c10180051046 0x91413780f704ba) (w 0x5ac07d401f803e 0xf0433985230352 0x114c0ad85c70856 0x58429a85650cc6)))) (q (q (q (w 0x1b200fc01f00a6 0x229207bc1450202 0x80c12f40fb803e 0x14c0c380fb0ff2) (w 0x1c403e83f68203 0x2340b280b480e3 0x17244b64245834e 0xab416486030eaa)) (q (w 0x132c4d28259084e 0x285c42d85430a82 0x112c122875484bb 0x16bc404825d087a) (w 0xd44515807102d2 0x68454b8c0d018e 0x19bc1bd883d0152 0x4c321862f01f6))) (q (q (w 0xbd423c801f00a6 0x7c01440a98202 0x3362054c0a90053 0xefc0fe80690236) (w 0x2a40b0805280d3 0x188c40f40298052 0x5fc44a87828153 0xee40c3822281f7)) (q (w 0x1fa208dc0530203 0x61c1dc811b0582 0x14a08dc02900a6 0xdc09c416984ae) (w 0x62449f809d1122 0x6ac0098c0d0316 0x19c07d81448273 0x9940a6813880cf))))) (q (q (q (q (w 0x4e6606801306e2 0x9641ae817701e9 0x2edc40d84330a82 0x3d60d182c90896) (w 0x594046836b02fd 0x4c6068139132a 0x70c25b4139834a 0x17fc12280b501f6)) (q (w 0x14a400a8457011e 0x4c0d280370272 0x1fa40e4808505ae 0x20442b982fd02d2) (w 0x3ee02980290236 0x2fc23682170531 0x2f8430340bf8336 0xd1c684850301aa))) (q (q (w 0xe342a0854306ba 0xb242258bb704c6 0x1e0c07d87450346 0xbf40b487e9017e) (w 0x206402985730c86 0xa4409811b1022 0x171c06ac11b0aca 0x75a07dc029103e)) (q (w 0x46e33185351152 0x28aa09cc02901aa 0x7840dd895f04e2 0xf04408878305e6) (w 0x198c229813905fa 0x35402985730026 0x207c01480fb0fd2 0xa440f88a50052)))) (q (q (q (w 0x3560d283208053 0x1e9c52340fb8efe 0x132c21f825302e6 0x14fc2a083470682) (w 0x1240c189210716 0x3ea09cc5a9058a 0x3ee31786d50dda 0x347412985e30839)) (q (w 0x2aac3bf89790e2e 0x60c32187f10ec2 0x87457082c50092 0x18bc2d486d501f6) (w 0x17b436940fb8052 0x1fb42508305051a 0x59610e8ae0828b 0x18bc07d87ed028a))) (q (q (w 0xa6c4ca40fb8052 0x23c07280b1015e 0x1d1c040854908ae 0x1c741fe81390346) (w 0x171415884fd002a 0x190c08481a510ea 0xddc36a87850026 0x12401488270256)) (q (w 0x69c27e85c4815f 0x285c3a380eb0272 0x18040d0869b024e 0xddc36a8785015e) (w 0x3ec09588271046 0x12601486430092 0x1242b2862f08bd 0x132c3fa81728093)))))))) (q (q (q (q (q (q (q (w 0xb941f0825b0e42 0xc241ae81c70396 0x7cc6128cbd06da 0x2be2d482c505ae) (w 0x2a2c51a89790785 0x2c638b81a1024e 0x2bc3c580d50ed9 0xf0417a862f0a5e)) (q (w 0xa4024853b0162 0x309431187d4815f 0x2be0148049015e 0x28d42e281a50ed1) (w 0x71c0e586bf0a5e 0xdb41ad835d01d6 0x1e1c5848cbd02be 0xb5c05788350df6))) (q (q (w 0xa4024853b0782 0x214c5138cbc815f 0x2bc33780490a5e 0x2bc2b280290c5e) (w 0x2be10a83da8093 0xfdc08b83c9194d 0x9e203bc07700d6 0x1fe40d680fb823a)) (q (w 0x31d2025c0490096 0x82402441398a36 0x3ac603404b8096 0x12428d804b02be) (w 0xf04209404b8052 0x4e402441458fe2 0x12c0a2804b10a6 0x1724087404b8092)))) (q (q (q (w 0x17741ad8605177e 0x198c1628c310cb6 0x4ac2e38564821f 0x5e2095c04b0092) (w 0x4cc025812b184a 0xc4a024c0290092 0x3944ca404b869a 0x12a095c71d03aa)) (q (w 0xce4024413986ee 0x1d820a2c52f0216 0x4d4075811d169a 0x5a60a280490a5e) (w 0x1fb4014862f02c9 0x1a3a0b2c14502d2 0xa429d80b1184a 0x2c20b4c165028a))) (q (q (w 0x5940b4877510b6 0x520b4c029028a 0x1d240dd81c90ba6 0x20cc1e088f70f0e) (w 0x5a43b4883d184a 0x124014814502ca 0x5140b08048828b 0x188c35e88248093)) (q (w 0x12401484150212 0x5963118824828b 0x1240a2800f184a 0x1242b28029082a) (w 0xa2c4b58164828b 0x1c5c4bc8d1d04a6 0x20a432182c50162 0x1240a287671046))))) (q (q (q (q (w 0x1242b28029082a 0x16a4291810e8163 0x2c42b28029082a 0x229403140498092) (w 0x83c36540638092 0x2292058c1f30606 0x1084226410f8092 0x17445838a54828b)) (q (w 0x181421f8275148e 0x2a5c32e41699156 0x285c1ad81690bba 0x305468e8a8b0aba) (w 0x214c33781b90342 0xb14087883d0eea 0x11e402486430c5e 0x5a603180290b52))) (q (q (w 0x34741ad8a9701b9 0x20f40b48643058a 0xa4031810f0eea 0x3ac28d80b080c7) (w 0x1fe2058c51b0916 0x58403184e701f6 0x2c442940dd80c6 0x16a406e849909ce)) (q (w 0x18c0b0802900c6 0x126024809881bb 0xe2c1ad833d0501 0x6a424c8191058a) (w 0xa403180dd0092 0x12408785648093 0x2b7402585c48093 0x24845df819106b6)))) (q (q (q (w 0x12e01480490c86 0xd6c56e83af0b89 0x44401485a90c86 0x18e02483490f06) (w 0xb1403183150715 0x2b7409c40638052 0x190c088804b00c6 0x4ba025c0491026)) (q (w 0xd6c3218add075e 0x30541a487831a3a 0x12401485a9058a 0x18c56e82a080c7) (w 0x1fa4321804b0eca 0x1241ab80491026 0x12c2e3881e8097 0x1e0a025c0490fd2))) (q (q (w 0x18bc3e8806381aa 0x12c01482c505ea 0x66c03140998092 0x12c17a862f0132) (w 0x12440983570092 0x1afc51a812680c7 0x17c2ee860504ea 0xd741b08a410cbe)) (q (w 0x30541c58add06b6 0x190c03187650342 0x204c02585a91032 0x18e0148049058a) (w 0x12640588161102d 0xa402585a900c6 0xd0441c404b8092 0x10cc3a78a4502ee)))))) (q (q (q (q (q (w 0x18e2d481a31036 0x23c22b853d0255 0x30c04081d50a92 0x2ebc3c140998356) (w 0xb1403187450132 0xa440c80130c86 0x1fa408483771026 0x1742031c049103e)) (q (w 0x1e9c06c8605088a 0x1c9412982fd0526 0x5741a38341103e 0xb1468e81a1182a) (w 0x18c3b285a91032 0x204401488130c86 0x1502031c04b0092 0x3d452286d1075a))) (q (q (w 0x2c62d481a30896 0x23540f683410231 0xd6c391893d0436 0x2fc3c180130132) (w 0xa402588111032 0x26602480631026 0xdc4ca81751819 0x57c04588171142)) (q (w 0x26407588910262 0x2c43a2808100ce 0x2fc10c8783034a 0x204c40c80130c5e) (w 0xbd402588110052 0x12440f806305ae 0x63c17e881e806f 0xa403180370eca)))) (q (q (q (w 0xd5c02580491022 0x12408d80378092 0xbf40c783c680c7 0xa401b804b1022) (w 0xd5c02480630eca 0x11c2014c049103e 0x44432940378736 0x12e1bb87f88093)) (q (w 0xb5c58483ed1699 0x14bc57b40638342 0x189c31786250cde 0x125c47040678052) (w 0x44404282f9091a 0x18a04cc49503c6 0x6842fd88770682 0xa400c806680c7))) (q (q (w 0x52033c02915a6 0x28d44c440b18836 0x36631280288187 0x1dd2033c52f00cd) (w 0x1adc16940dd8c4a 0x13c03e840d079a 0xee455a83d707a2 0x13e009839d092a)) (q (w 0x1c7a07ac1591041 0x60a07dc0c901a6 0x43e2e185bf1702 0x4661b481490ca1) (w 0x1a44239832d0ce9 0x96c16b8041054a 0x192c49d86508237 0x14e41af8c268257))))) (q (q (q (q (w 0x10447f412f8a0e 0x4c64cb83630436 0x1fe4433804b1175 0x88a0acc1bf0273) (w 0x4042e241618772 0xddc08e852f034e 0x5a45db875282d3 0x1d4a0b9c61b10ca)) (q (w 0x14bc0b4865f0752 0x5cc1ad861b10ca 0xe241f7865082d3 0x5d63be81738e2e) (w 0x60c21f86ef048d 0x29ea0bbc47905ea 0x134426581770efa 0x5a423c82f50306))) (q (q (w 0x7ec3b941698342 0x13320b4c1690c36 0x186c3fb4179834a 0x2d40a6842482ff) (w 0x115c047824502da 0x2edc6118753034e 0x23e009841b0f72 0x68426884cb014d)) (q (w 0x29c0dd808e814f 0xb5c26482e9067e 0xdf4304408f90ae 0x25220a6c877016b) (w 0x28dc0b6c6ef1a12 0x197c2ee814d087e 0x23c1ad83610a5e 0x68430d886510ae)))) (q (q (q (w 0x23e0bf84d10996 0x186c43280d50ee5 0x5d2047c169011e 0x5ca06ac4d10996) (w 0x134426580a70a0e 0x1fdc053c3630342 0x5e20a6c61b10ae 0xd8c06a407f80fe)) (q (w 0x152463d40d590ae 0x6ec05084310f72 0x1dcc06a81a30ea6 0x23c0a6861b0fee) (w 0x165c530408f82d2 0x22bc5a6414d811e 0xee43b9852f02d3 0x3160a68851018a))) (q (q (w 0x1344265816d184d 0x165c0b08850829b 0x219406a87f7116e 0x3160478595018a) (w 0x12840dd80a102f5 0x1d4c3b9832f01be 0x3140d181a11846 0x186c009808f0b2a)) (q (w 0x2ba400a408f8d2e 0x1a5a062c01314f2 0x186c047878f09a6 0x252206ac863011f) (w 0x1fe206fc127090a 0x3c406f415982b2 0x10fc0a640df824e 0x31205ac361016a))))))) (q (q (q (q (q (q (w 0x3ac3aa829515c6 0x37c05a8127176e 0xc1a05ac85b003a 0xd0416880b50b2e) (w 0x7403e80df068e 0x2a5c2f6833b07ee 0x219c24f816f10b6 0x207c26584d102b2)) (q (w 0x1f600488530c3e 0x15a43ba808502f1 0x127c30f820100fa 0x15a403f877480fb) (w 0x127c0d181a10eaa 0x6fc22e87f880ff 0x19ac0aa86350eea 0x127c03f807d0c86))) (q (q (w 0x207c42d885302de 0x23c29a861f0402 0x218a03ec0d50012 0x5dc3fb407f8c4a) (w 0x215c43280a714f6 0x207426884cb0342 0x23e27e852f00fe 0x23c42883b902d1)) (q (w 0x1fdc22c8752811f 0x29842b98c2511ee 0x219443184d30f1e 0x1fc047881d097e) (w 0x218a047c85700fa 0x12443b940a78d2e 0x22da05ac851011e 0x167c166866d0872)))) (q (q (q (w 0x218c03e85350992 0x2d4053808f0ee6 0x29e2e980b0811f 0x23c058c0090801) (w 0x121c496859a816b 0x23a062c2c50f3e 0x11643aa40d59136 0x1fe443388f701bf)) (q (w 0xc7c09c414d984a 0x243fc814d0eea 0x186c183861b184a 0x1b1451b8ba88273) (w 0x1e7c243859b03de 0x53616285df0b3e 0x11e42bd8183060e 0x4e609c861b0996))) (q (q (w 0x11ac09c861b0401 0x2d4047807d01aa 0x23e28c883480fb 0x21c205ac9550425) (w 0x8dc19240d580fa 0x6ec109413986c6 0xf120aac51d0352 0x20ec264816b0352)) (q (w 0x2d20b0c07d01aa 0x1fda05ac51d0216 0x1e3c1a488771086 0x20ec0b081698a3a) (w 0x20ec24c80d500fa 0xbfa03ec0d500fa 0x70c62540d5836e 0x127c0b7863482c3))))) (q (q (q (q (w 0x5be13683c482db 0x214407584fd0269 0x1f422e81270a7e 0x269209ac1a110ae) (w 0x14fc2a1843f02fa 0x215c23c81a1142e 0x1fc40e813500fa 0x207209ac83b0ee6)) (q (w 0x1f41a4807f1252 0x1a0455680fe82e7 0x4b409382470076 0x91404a41758342) (w 0x158c2a18753087a 0x474297812d00ae 0x4c43287f700fa 0x1e3c03f881d02ea))) (q (q (w 0x1f423c813502e6 0x20ec3b981a110ae 0x2341538d1e812b 0x10ec450818d0166) (w 0x29a453c809d08a2 0x23600981a70f72 0x2762e98cc1108d 0x15c04e81bb0119)) (q (w 0x218c093812d01d6 0x1f743c7869b0ea6 0x25403e883b0342 0x1fe3b9807f103a) (w 0x12545578acf0aed 0x2564aa8014811b 0x1264449826d0029 0x2ce0098350813b)))) (q (q (q (w 0x55a09ac013071d 0x4c4ca41578026 0x39e00980e682e7 0x9a0bbc0130721) (w 0x4c07240278026 0x5ee00988e081cb 0x2620bfc01304cd 0x5ac00a40138026)) (q (w 0x5a624c81688133 0x13d40aa416b80fe 0x5ac03f81558932 0x334036407f90c6) (w 0x626085807e82d7 0x1e603c81dd0ae1 0x165c423839f1282 0x25543dc831d0b2a))) (q (q (w 0x21408884a10142 0x78c461807f03c6 0xf043fb811110a2 0x66c490807f0f1e) (w 0x62e41d878f0692 0x61c4788a690579 0x1fc2508479010a 0x20ec0c58a7d0772)) (q (w 0x25d20b4c1690f1e 0x324036418b91ca 0x12320c6c143027e 0x4f456480c902f6) (w 0x6de25081a50216 0x70e0b4807f010a 0x1bc09b80911015 0x6945648621036e)))))) (q (q (q (q (q (w 0x70c2bd81890fee 0x1fc250816910ca 0x4de03f885116c6 0x1fe09b849100fd) (w 0xb5c52887171619 0x5a62808a46826f 0x6260d082c50989 0x1f720dbc1f30471)) (q (w 0x25a43c941c3832a 0x7561a48322838f 0x1fa0ebc10f08b9 0x75c40f41dd8c36) (w 0x2442988670eea 0x11e40ee861f0e66 0x5d43f441d780fe 0x6fc3b087fb0fda))) (q (q (w 0x77430f866b02da 0x1fc23c81d70306 0x5d603f87fd00fa 0x3c4076801d1919) (w 0xcec093812d07ee 0x190c2b18a970bda 0x20f424f861b0342 0x186c3ba861b15fe)) (q (w 0x6fe03f817500fa 0x6fc30d864302b1 0x1db20acc07f02ea 0xd8c162857b1a3a) (w 0x6fe612884a82eb 0x1ff441a417582ea 0x6fc0ba80090af6 0x6220bac0090c3a)))) (q (q (q (w 0x205a0c4c5df0b3e 0x24420861f1982 0x776046879083af 0x1b9c0a683e3098d) (w 0x166c0f781f50d76 0x1dac0a6c79f090e 0xb1430e81d70312 0x1f40ba84790306)) (q (w 0x20820c4c07f02b2 0x1874425861f1982 0x1fc0ac807d0312 0x1464666878a8313) (w 0x1e220ebc8351082 0x1fc41981c31006 0x17c07f812883c3 0x1aec3488677018a))) (q (q (w 0x121c2cd81ef03ea 0x75c0f081cd0f3e 0x11e40ba81830012 0x5640c4861d058a) (w 0x62403f873300fe 0x1874660876a80bf 0x17c3b480190eca 0x62403f815900fa)) (q (w 0x1f61f987f880bf 0x70c34d80df0f21 0x187430d807c818b 0x1f4062866100fb) (w 0x17c4a288710012 0x19aa004c07f02b2 0x54c30d816d1646 0x1fa02fc49f11d6))))) (q (q (q (q (w 0x15ec0df407d8c3a 0x1fec0a687ee818b 0x31423c8183058a 0x42c18e8792818b) (w 0x6443e880df834a 0x127c062831f0c42 0x17c058859f058a 0x1fc004807d10e2)) (q (w 0x34c56783f680bf 0x244da805e80fb 0x33343ac400980fe 0x1fe004865880bf) (w 0x2c60e488a301c1 0x3164b3850b0821 0x38610181710b19 0x195a0a6c05b0cfd))) (q (q (w 0x2c4465a41538146 0x1b409d41598712 0x78c08481a5155e 0x13e40b9416d81ae) (w 0x5ce2f7884482e3 0x6b4005816b0219 0x1b2005c4a703c6 0x60403c406d8206)) (q (w 0x5d604289dc80f3 0x18a44244181895e 0x24416807e8313 0x1fe31b86ee8013) (w 0x3de0d280f70319 0x520dfc4dd0a7d 0x260c06141c39636 0x292c12740c38d7e)))) (q (q (q (w 0xd8c4a5810f126e 0x1e420e4c1a1174e 0x21c3a241d78c4a 0x1b7c43940878f06) (w 0x11c4239837f0706 0x217a0f0c1951462 0x170c2df81831702 0x2e3c076813083db)) (q (w 0x15fc02285808263 0x7d610886e283e7 0x7ee42a8067104d 0x7f63f580670ff5) (w 0x8264338067105d 0x1fe4107c203059d 0x84e23c80c10476 0x8562de85c10c7d))) (q (q (w 0x85e4118067107d 0x86e08983651a39 0x12d201ac0870069 0x217a11bc2d71612) (w 0x1fe211cc82900ce 0x9a45d0400f801e 0x32143f74257868e 0x1d2a12ec7f10fd6)) (q (w 0x9963a3874d190a 0x5163af81450c15 0x23e429808f0f15 0xbaa133c03b0259) (w 0x99c09342699552 0x255c225862a84cf 0x99c256426d8592 0x180a137c127025a))))))))) (q (q (q (q (q (q (q (q (w 0x1b143af877d1472 0x5c43f4427196ee 0x7c43fc877f0e82 0x189441741718406) (w 0x9ba13ac81103e3 0x91c345868104da 0x252a13bc1a101e6 0x173a13cc363049e)) (q (w 0x61c0f3827b8a16 0x97407088251066 0x112426086ee81c3 0x9a421a860b09b2) (w 0x2e432486450c32 0xb2415f82db017a 0x1a2c144826f01fe 0x99c09385e50d02))) (q (q (w 0x23c096805701c2 0x99205cc5dd0512 0x1fa2070c0e10106 0x80c0b8877f0ada) (w 0x61c1dc83190b1e 0x1d1c451815282e3 0x9763f587851046 0xbb20b8c1711022)) (q (w 0x193c1bf838114de 0x1bbc22687e50c6e 0x5c40f08435028e 0x179405c819d01c2) (w 0x2e6144808f0bba 0x172c134844300fd 0x2f430286090576 0x3fc164805b05b6)))) (q (q (q (w 0x49c340868b04de 0x1fe3548267025a 0x320a01ac0351025 0x1f820b8c03515a6) (w 0x5f428683dd083e 0x9720b8c4fd02e2 0x24a20f0c03515a6 0x1bbc26d82590706)) (q (w 0x78421a814702fa 0x67409584fd02e2 0x1c6413c80b900fe 0x1b0c35f87030e1e) (w 0x9dc04787170d8a 0x189401a407f8512 0x51e38b83968173 0x51c1bf824f1279))) (q (q (w 0x9ba0b8c71710ee 0x1a043458253176e 0x20920f0c1a10d86 0x782127c84b00ce) (w 0x200413741e18e2e 0x1b0c340868b04a6 0x9960b8871704bb 0x80c15580b90411)) (q (w 0x9a6004819d03fa 0x20fc0dd84f50789 0x11ac00f83ff0f26 0x9940c8826904ef) (w 0x7ec10182ab03c2 0x1fc104817103fa 0x3474289407f8012 0xd9430482590e76))))) (q (q (q (q (w 0xadc1c285e70832 0x3ac101831282e3 0x98c093835b03fa 0xadc00481a11a3a) (w 0xf8c37c846883c3 0x1a0c00386ff089a 0xb5c6168561146a 0x118426d40078806)) (q (w 0x28d423884730e12 0x93c6168567000e 0x181430484030c46 0x10452888d5057e) (w 0xf041b081491112 0x78415b824d05ae 0x49a003c0090412 0x10610182b7066e))) (q (q (w 0x6440ce82770171 0xaac10481e10082 0x2400381fd0406 0x2403f817103f6) (w 0x237456c88ec800f 0x3184038404194ee 0x12640f3850b0b9e 0x2e0411c407f830e)) (q (w 0x1c2e185bf0306 0x1df42c340078012 0x2e652c8a170dde 0x91c3e38629102e) (w 0x2f401241498012 0x8451f82db0cee 0x6840a440258076 0x5260038289011e)))) (q (q (q (w 0x520f0c3430fd1 0x2b4c2968527009e 0x7241a08876809f 0x7860f088148393) (w 0x242d182470172 0x49c012812c8173 0x13c05c40258342 0x16540d081c90772)) (q (w 0xc0205cc149000e 0x1fb43d781c993c2 0xee40338019092a 0x7ac27e83f4849b) (w 0x9661b1894b1182 0xb2435283330715 0x84032823d0576 0x49c096868b0076))) (q (q (w 0x1d02032c717048e 0x30043f6877f036a 0x3842ee812b09fa 0x9340f08065033a) (w 0xee412c82890b46 0x52405c85950012 0x2403381ed000e 0xd8415a8c8c80cb)) (q (w 0x3c407680c3025a 0x8e409385fb0e2e 0x201205cc1a10012 0x1c05c81fd0686) (w 0x1940fd80670772 0x23d43ab40b98012 0x142c2e780570106 0x7ec05c883f03ce)))))) (q (q (q (q (q (w 0x1654004806700ca 0x188c2584065800e 0x19441780070012 0x196311824e800f) (w 0xef418c82a900a9 0x259414b807100ab 0x28c55781530352 0x3c0eb820309de)) (q (w 0xd4c2528ba70512 0x159403986430426 0x28e23c80c1030e 0x80c093804b1a31) (w 0x2e60d08479001e 0x2e4061c0c506a5 0x219c14481d70476 0xbf406085650146))) (q (q (w 0x1e003847900e6 0xd1c16e8c15011d 0x67404340a393e2 0x3b621680068173) (w 0x1c22027c187009d 0xe6c0be84db0dba 0x28c42ee864b080a 0x38430881d11252)) (q (w 0xba417681a103c2 0xa24051835905aa 0xd1c588824b08f2 0x1c05183b9009e) (w 0x88c0fe404f81da 0x61c1dc80ed009e 0x1c051800908f2 0x1d416a8164809f)))) (q (q (q (w 0x28e02780c1000e 0x18ca070c23b105d 0x18a442481d30816 0x38400782030486) (w 0x13c06080a30aca 0x4c2003c009000e 0x7ec027c8d50396 0x28e0048479109a)) (q (w 0x13c2ca85ab0429 0x1c05183b904b2 0x28c61280648147 0x1960048479000e) (w 0x303a051c457033d 0x150463b853f006e 0x347430c86370c8e 0x2f4654821f0de2))) (q (q (w 0xec17382db0cee 0x2a2c1448127025a 0x1c6c38286e106be 0x11e40c180e18342) (w 0xd2076c065000e 0x47404e403588f2 0x27841148af90257 0xdfc13341318932)) (q (w 0x118c43982e90cf2 0xf7c28684d70c2e 0x8840a281cb07ba 0x1c0438686b30a9a) (w 0xb140b886c30d7e 0x23dc0c182890b52 0xd40a4c0090e2e 0x11e40c1828911ee))))) (q (q (q (q (w 0x19400380ed0c4a 0xa2c4b5824e806b 0xe2c1a0862304a6 0x60c0d082c51242) (w 0x20fa076c00908f2 0x23dc3ab80ed0262 0xd40fd81fd0772 0x11e40048067000e)) (q (w 0x25e4003403580ca 0x249c3c84035806a 0x20f429383f7014a 0x8cc57380eb022a) (w 0x2ad400c8ad3092a 0xd9c1f4884880cb 0x82442d88d5184a 0x522052c00908f2))) (q (q (w 0x207c07080ed92f2 0x214c10480a500ca 0x2423c803510b6 0x13c0034035800e) (w 0xd406080751052 0x19641480e0809f 0x19431280ed1021 0x30403a8007009e)) (q (w 0x364418404f806a 0x304027800900ea 0x119c118404f806a 0x2dea032c5050342) (w 0x7d43aa835b033a 0x1941a981531146 0xa2410e800f03ae 0x304003862f174e)))) (q (q (q (w 0x13c417856510b6 0x62203ac009006a 0x140c5f040a59382 0x2e4c2b18b2b02ba) (w 0x20bc3aa81851342 0x242d48035009e 0xcfc05840d9800e 0x1d443380d91242)) (q (w 0x68442d828903ae 0x20bc2b28429001e 0xd400380c1009e 0x219c14481d70186) (w 0x216c417856500ea 0x24a003c035009e 0x309c36486b90dce 0x29645498a9f09a2))) (q (q (w 0x60a01ac5590306 0xd0411b404f80e6 0xd8c5c782570712 0x8e40314075821e) (w 0x11e40d085fb00ea 0x2a4c04940b18012 0x16c16d82bb0ab2 0x1aa4359826f01fe)) (q (w 0x1afc34586810dd6 0x49c09682670d86 0x684004871706b2 0x1674049c17100b7) (w 0x30e00480b108f2 0x30a06cca7702b1 0x30e00380b1009e 0x2f433b87a704fd))))))) (q (q (q (q (q (q (w 0x9451f805b05b6 0x49c09680210076 0x13c06186251042 0x1c23c80670162) (w 0x1d2061c1a10012 0x1d60d0890f0bf6 0x3862c989fd037d 0x86c02d80310a0a)) (q (w 0x16e03a82890342 0x6fa076c0251021 0xc4282859308ca 0x1894144805b01da) (w 0x30c00380750342 0x16e0038075009e 0xffa039c0731051 0x3b631280758052))) (q (q (w 0x16e00480c300b6 0x111421f814f04e1 0x177c49088ab068e 0x1c6c37585a1058a) (w 0x19dc24040c38012 0x30a08ac0090b42 0x13c0d089d700ca 0x19602d80070af6)) (q (w 0x132c12780a71265 0x6ec654847109a2 0x1d5c16d80bd04b6 0x49c47b8267147e) (w 0xa243c986251042 0x11e403380b10472 0x3b400481a11516 0x1c02d80650012)))) (q (q (q (w 0x19611e82ba80b7 0x1b8415180bd047d 0x19435286ab0ce2 0xfc1308a2280cb) (w 0xd9446540a78012 0x2c62d085eb03de 0x126c328860d08fd 0x30e1b1810f1702)) (q (w 0x4c612b85790bbe 0x53e23c814985ae 0x7cc5f185e90761 0x3fc11a861502a7) (w 0x1bac34080030002 0x1c5c35d86b10d86 0x1b942c14001821e 0x19fc001c03f150e))) (q (q (w 0x415d861505b6 0x43c361867d0d4a 0x323409440018e2e 0xb6c0e88003147e) (w 0x67417482ed0c2a 0x60008359068e 0x1ac436186eb02a5 0x53c00040038d76)) (q (w 0x6a40b740ff88f2 0x288a0a9c499023a 0x2a9401f8129007a 0x43c38b82d50006) (w 0x3fc2ac800908f2 0x1c4a01fc007029e 0x108c3d0850d0dd2 0x194430686370afe))))) (q (q (q (q (w 0x3fe2f583650c9a 0x11c4230850d10e5 0x1b0c01185e90e1a 0x95c46a81370186) (w 0x1c5c07f810f06c6 0xe16a80028047 0x16c23c80ff007d 0x1c5c001403f800e)) (q (w 0x3bc0a640038ab2 0x364093812d04ce 0x189414480870172 0x21e37d80731536) (w 0xe2c31283490171 0x21c0898365070e 0x29c00140878df6 0x601180ff0002))) (q (q (w 0x1cc37d80870266 0x1c02d8009007e 0x8401d80648007 0xa010c127025a) (w 0xe00380090b3a 0x1a7430a805905dd 0x16841a48195112a 0x6ec1e240238012)) (q (w 0x643c181a90077 0x13c01189110456 0x8e00480b10af6 0x2ac45584030289) (w 0xfe2d082c50bbe 0x1c5c4bc86c30e02 0x15ec058804f11ee 0x19dc33f40598012)))) (q (q (q (w 0x7342ac81cf014e 0x25e4361805900cb 0x13c05880230e2e 0x8e00485a10af6) (w 0x49411288870715 0xfc030819d0586 0x25e438b86c30e02 0x8c00780b1009e)) (q (w 0x8e00485a10af6 0x233420382c50565 0x7341788c2f0cee 0x8e00485a10046) (w 0x1b0c3808065007d 0x8c38b897911ee 0x8742bd80b1009e 0x16c31780030b42))) (q (q (w 0x2082001c009000e 0x3b4033883f0032 0x64401d40238012 0x51c12e403b89ea) (w 0x841ac85990f4e 0xffc41f87930076 0x8e4144846b003e 0x8c00487170062)) (q (w 0x13d400b8756803f 0xffc3c988f7107e 0x8e4144801f0052 0xc011846b0062) (w 0xe004800700b6 0x18c14481dd0ff1 0xc40f800710b6 0x68414480e0803f)))))) (q (q (q (q (q (w 0x7c417850510b6 0x24a00fc0070006 0xc42d8063004a 0x8e003801f0062) (w 0x73426880bd006d 0x99c37082a30cfe 0x49c545871b022a 0x1c00f80230342)) (q (w 0xdd200fc00310b6 0x8e2528379015a 0x1e440d480258cd2 0x190c42d862f0512) (w 0x7c40f8009107a 0x14740da40378006 0x1664010819d0eaa 0xa243c880010b2a))) (q (q (w 0x1594018883d10b6 0x272000c00908d6 0x116c28e811d174a 0x1fe447b829f0eaa) (w 0x159424c8001036e 0x7c41e803708d6 0x6001885b000e 0x740d38b1500a1)) (q (w 0xafc33f82ad0eaa 0x12c12986c31a3a 0x219c01487f9155e 0x1c5c42d82890f22) (w 0x3bc075826706b2 0x2410481a1024e 0x7c3d38188803f 0x1c40d085730f6a)))) (q (q (q (w 0xa403187f9155e 0x216c144879110ce 0x1c00180010012 0xa240628790803f) (w 0xa442d801f107a 0x24001800110ce 0x862a483f6803f 0x12c0d0821d04a1)) (q (w 0x63c3fc88670c5e 0x41048007003e 0xa7a003c0030012 0xa4003883d018a) (w 0x24001800110ce 0x1e4c03387848003 0x1e01488208007 0x7e5b089670029))) (q (q (w 0x26201bcc610601 0x13bc252829112ca 0x1fac00c87e88077 0xee0d4803a8033) (w 0x24a201fc3b90391 0x25fa025c76509a6 0x11544e480170322 0x408e809d09e2)) (q (w 0x6f401b88fc809f 0x1dd2028c49900ce 0x1d6443b8761009e 0x12c3ac404f8002) (w 0x13c3b480dd0002 0x1d641a480010ece 0x14409c404b8002 0x6a4486812b0ec2))))) (q (q (q (q (w 0x1db428e84990096 0x1d9c033877700fe 0x112027c0010012 0x276420c861104e6) (w 0x39c27e88830a96 0x1cdc04180a3048a 0x6f42ef843316ee 0x1dd40dd81010eda)) (q (w 0x19c3bb876f05ea 0x1da402580090ece 0x962022c001009e 0x1d84025c1870772) (w 0x1d9c0338777008a 0x30a027c0010012 0x6f4098405184ae 0x1d8416b804f0eda))) (q (q (w 0x1d9c0338777008a 0xbda022c0090002 0x4022804f8062 0x17c27a8152808b) (w 0x1660008775008a 0xfc3b6811d0639 0x16a410e80590ed6 0x1da424c80450c5e)) (q (w 0x2400080670eee 0x1666128044807f 0x2fda01bc499006d 0x177c2fe815f157a) (w 0x1643b580370eda 0x1ddc01f87610b52 0x2402280670932 0x1d9a01bc0010ed2)))) (q (q (q (w 0xde0008037009e 0x32a4660812f0315 0x11401b80010ede 0x1dc1ea83f6807f) (w 0x84421b82c7022e 0x1f6402385dd085e 0xdc1dc85ab190a 0x242d4800100ce)) (q (w 0x47401f4047808a 0x1ddc3b2862f043a 0x114004800100ce 0x1dac00087750c4a) (w 0x5fc0b4403f8002 0x2ac222843f03b2 0x18bc1628ba9043a 0x157402285a9006e))) (q (q (w 0xfc023876d0bbe 0x47400480670eee 0xde00087670002 0x11401b8c250ec1) (w 0x16ac12c403f8002 0x1ddc1dc803f0ed6 0x1d84004876700ce 0x1db201fc001006e)) (q (w 0xdc3b0803f0af6 0x43b380670eee 0x13a01bc0450012 0x1bca000c0370002) (w 0x80c0f1831104aa 0xedc22783d8806f 0x32402a83f6807f 0x7ac0758ac90596)))))))) (q (q (q (q (q (q (w 0x24317894b171e 0x20ba022c001010a 0x61c13d40478c46 0xd24667404f810a) (w 0x3543a68ac7011e 0x424e81e30222 0x1fc41e0808e80ab 0xae4000405580aa)) (q (w 0xfc02240598406 0x1e1404281870366 0x1643f583c1115a 0xfe000804d0c86) (w 0xfc41881f10051 0x13a01fc8270012 0xfc000805503ce 0x13e53a8000808b))) (q (q (w 0xfc027804b0fd9 0x240228217106a 0x190c3178024807f 0x189400081ad0012) (w 0x1592012c03f06a6 0xfc321847901f2 0x11e40074025804a 0x4cc0058006808b)) (q (w 0x22e2005c0090002 0x18bc0118669018a 0x8e00081ad0012 0x13e00080d71171) (w 0x189400580230089 0xd4c0998025000e 0x50a003c009007e 0x2e000813f02d6)))) (q (q (q (w 0x1c01f84790181 0x401b87ea800f 0x8b41d184f28047 0x960c383b90176) (w 0x114011c0010046 0xe344d68762806f 0x22c41568caf02e6 0xc441058191026a)) (q (w 0xdc0f18203021a 0x214255862508d6 0x3a01bc1870002 0x11e40c38037041e) (w 0x8e2b980070046 0x96000802503e1 0x15cc003885b017d 0xde01286250046))) (q (q (w 0xdc3c884a9003d 0x4255862510ce 0x12f4012401f830e 0x8c0c3801f06c6) (w 0x246200fc573000e 0x2dc13c82ad051e 0x235408d81c50e2e 0x248c25e81eb1022)) (q (w 0x1cc1ff836304ae 0x48404281870aca 0xa42b980070002 0x8e00482d7003e) (w 0x20840e3810b0419 0xcc17a80290c5e 0xe4c2508285010a 0x61c00083b9045a))))) (q (q (q (q (w 0x15cc003801f0046 0x12c01140078012 0x34c48a4007800e 0x8e000818d01ee) (w 0x2aea012c01f0ac9 0x1c0008025064e 0x28404a4007803e 0x23c400fc4a10216)) (q (w 0x128404281870772 0x214c003c001000e 0x261404f8630804b 0x741ae81510d8a) (w 0x407581071112 0x26aa00ec2d71612 0x18bc00e82cb034a 0x18cc2ac82f50002))) (q (q (w 0x624027800905ae 0x4255802500e6 0x2a00ec1f10c4a 0x2e000810d00da) (w 0x222012c16d0001 0x943c887d10592 0x2c31281910002 0x4255800f03c6)) (q (w 0x2b2c42a400b803a 0x1c00580531042 0x11f458c401d8012 0x16741b18b8f165e) (w 0x2400380c1001e 0x7041054025803a 0x52a019c30b0482 0x401281e30a0a)))) (q (q (q (w 0x2400380c1003a 0x740c086fa803b 0x940f1800b0aca 0x524413401d8002) (w 0x2400380531062 0x3f2012c00b003a 0x4840fb80250b32 0xb5c41388290002)) (q (w 0x14c00e883106c6 0x9600480070016 0xf3c1228bb708ed 0xc2c019835b02ae) (w 0x4ec06483f7040a 0x69401180850dfa 0x204436a87e30212 0x78c0058565003a))) (q (q (w 0x2e0008025001e 0x2c41188ad02e9 0x9400781e3003a 0x1894104400b8002) (w 0x24005801d88f2 0x13c10687908047 0x3ac1e080010c5e 0x8c004800b171e)) (q (w 0x2162011c7b10c4a 0x46c0fb80510e2e 0x4090881f10a6 0x241c12b82d708f2) (w 0x96003800b06c6 0x2845ed83fd1339 0x1e0c17481bb0682 0x342c43b40338002)))))) (q (q (q (w 0x1442f480330236 0x43c000812103ee 0x95c23c83c105ae 0xce0058363120e) (w 0x9e40728b310231 0x6ec38b82e307f2 0xcc3c581a50142 0x95c5c780eb004a)) (q (w 0x8c250862f0782 0x11e4003810f0002 0x9b2012c0090016 0x1b54050801b0346) (w 0x2c01287e90ff2 0x27fa00dc0010046 0x21dc1dd833f081e 0xb8c00a80fb09f6))) (q (q (w 0x42c0d280a10376 0x7f410483c10006 0x19c23c862f0036 0x2c04284a10a6a) (w 0x4e200ac0010012 0x11e400a803f0942 0x236a00dc0010016 0x153c3a0843d0592)) (q (w 0x6b428e80270a6e 0x11e401f800907f6 0x400587ed093a 0x6e00a801b0ff2) (w 0xc27a81b30169 0x82410b83c1093a 0x24000801b03fa 0x560058479002a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,702630819223224348),(2,66527433515093),(3,15502581800),(4,983093),(5,14361731112),(6,12281348129),(7,14362787894),(8,3837377673228705988649),(9,968391030155190312),(10,100062537883688),(11,123709823836305),(12,1013409977488539702),(14,118211795206265),(15,14430077081),(16,923324245072814212),(20,17114497145),(21,7969880750134456926341),(22,564568667813595336066816704565),(23,123709487718493),(24,712789),(26,1416262034054337587190124413421612904948695065),(29,123709353599124),(31,459419944321720360),(32,1416241615948984101337784420631491385726599185),(33,972894631326097541),(35,15369683030),(36,968378385771470900),(38,15034138720),(39,1135024214085394485),(51,17114521721),(52,1040449721154461736),(58,1139528367697019001),(60,8449491592452619960360),(62,65289927183386724281786514),(63,127008694263848),(66,10268778536),(70,118211795673245),(71,126450683084828),(72,100615851245715),(75,572015433302335517),(77,1116978479696379937),(80,14430101657),(82,9298118312859284185129),(84,15369666644),(87,614087781132864647020942524457),(89,103915527053364),(99,118208037281844),(101,968375085693083700),(103,86321663098932),(104,968361891083747463),(106,68010047175509187746734120),(109,117108257235078),(111,42207370399015301958156732556160851996),(113,55531041890309),(116,7822122130718134927413),(121,38387305941928594718916633),(122,9371900838335818244189),(125,9371653138708589232254),(135,8523702358),(143,968374534258720808),(145,1013423728363749521),(149,123709488201911),(153,123703179010133),(162,55829685441182271316597127499531780112),(170,139103322169501),(171,12819292332),(173,139103322218702),(176,6457081081462711713832),(177,983092),(187,65289927048272686871511094),(188,7969961814928018055304),(189,118210855846020),(193,7181353014),(195,15638257704),(196,16913178724),(201,22541934731281),(203,3911164660520807800857),(220,8412152194057900466201),(221,139102919516317),(225,9445746395516713402528),(234,572010482681421853),(235,14295466012),(237,828757449729155124),(239,90718635196456),(241,101717107744808),(242,101717106917416),(244,262474420123908747719285481476),(248,14363041878),(249,18279035134983241956529536283118501928),(252,80274080735366),(254,819724409534857270),(255,10847144907794660253702),(256,1135023664799686749),(257,127005875298344),(259,101715093651496),(267,1008875593884500054),(268,1116994424627699753),(279,15033204832),(292,9297848146915528572982),(303,1135034664950071462),(305,3691372576),(307,2147688455),(310,572014333790519313),(314,14362001492),(318,7896161326732369788982),(321,9445746394416664912029),(334,572010483016982553),(337,1824008432324231172),(351,4160954385),(369,614083245963688405561469206581),(395,101717107744820),(397,828762946816933920),(398,534855083523314625403381678183),(402,65289927034751440615432254),(408,4161118240),(412,1040453574142926998),(413,122060287959187),(418,3557007377),(421,24741763350557),(427,688180),(441,4464575966838652018696),(445,16911859736),(460,802221719300356454291347898377),(474,572014334193418278),(485,32039928803547739469381657),(507,9798992004),(508,1035947774888738918),(516,65289927183388373549121576),(523,65289632094028340084744325),(524,8523595823),(536,118207768854673),(547,436899746557460497),(571,1139528367697166352),(577,1153045214363517085),(585,64078381673879059237888041),(601,9335065932723589333078),(615,139103523487844),(647,76170296457911783168049284),(665,238713322386726929),(667,1013431976714248337),(677,572014334193680454),(690,16913187028),(701,572013781216305193),(722,3911146639523215286297),(727,1876020),(742,1744948),(749,127008022667411),(764,69826370822199),(775,1139547059529613432),(827,3557064723),(829,29139809837073),(835,885524789128048197636),(842,69822679556113),(844,7859132660222821474341),(846,32038748067792590045683718),(854,172881056756119169842808993604425834897447),(857,3252519),(863,1783483730447679532),(871,32038784983802034472189980),(873,8264848494286016135264),(874,53332018634781),(878,3252549),(887,1824016129241759820),(896,3318097),(909,14905541226987667136544),(921,16913473632),(935,53330340814865),(945,138548934582325),(975,55529297059881),(978,69822679687200),(979,468430992873742368),(995,126459139006569),(999,927853683961716870),(1004,127008962699430),(1009,1139528367697264668),(1027,1026920778719633462),(1028,138553766912105),(1030,1026937271394050132),(1077,1035927977974374454),(1083,4026982453),(1097,123709488226454),(1098,3557179421),(1099,2039860),(1104,932333093527847048),(1106,2072628),(1114,932341890627543176),(1127,689132662241525788),(1144,1044953874564694152),(1165,55529364168745),(1172,50583239622709),(1175,1013394038865428625),(1178,9335034403677772824780),(1179,69822679744544),(1180,59243416400319521383055493),(1184,101167352086678),(1187,3837377660034230853670),(1189,69822679785510),(1202,1013430876934627488),(1205,55528894308390),(1212,3557138473),(1214,436900846605959197),(1257,69825297080375),(1259,69822142816288),(1273,8523825199),(1276,7969822190145430036613),(1278,69825901322327),(1314,53330475032593),(1317,69822679752751),(1321,136354743525417),(1324,572010485097603104),(1325,69823015288879),(1327,85771571437601),(1333,69825901404230),(1338,127008022913177),(1358,8523595835),(1369,3837377657284981891077),(1370,127008023158934),(1371,118210252169382),(1380,7969714102104837243013),(1383,118761685704839),(1388,14942434715138039472204),(1389,14610393321811267543116),(1405,69826370789398),(1408,572023680042573869),(1425,15101255833),(1426,999917878961954969),(1465,972861642219094161),(1467,8523726907),(1484,15101255815),(1486,1946361878),(1496,53330475188253),(1499,6510067729),(1503,4161241129),(1515,262474118076966323544475885574),(1545,114905475432480),(1553,1116968032187777040),(1554,55529028624425),(1563,33539064520742),(1577,88520954478620),(1620,55528894382121),(1626,1819524075560099884),(1638,55528894308381),(1649,69825901084731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2697845 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x23c200dc59d0011 0xb8c1fc80c902f6 0x128404280a11592 0x1e2c08581a50376) (w 0x40ea801b10a6 0x2400580070c5e 0xfa00dc0150b2a 0x11e400480150b3a)) (q (w 0x56c00b40238016 0x21ac00d8022804b 0x6e00a80070012 0x2431782e30001) (w 0x6c2ce88548047 0x2c0338007002a 0x37c3c540158012 0x78c0048067000e))) (q (q (w 0x425080850812 0x205a00dc00b002a 0x4440f18007063a 0x2c00a80130942) (w 0x13f459240138002 0x64400d801312fa 0x5425080850812 0x1f2009c0010016)) (q (w 0x2140a0801b8192 0x9e08881e30942 0x4c62983490635 0x2142048191004e) (w 0x5408881e30942 0x2009c00b0002 0x9e00a800b004e 0x85c3ab849d01a9)))) (q (q (q (w 0xd6c1c48bb10332 0x9c0018349061e 0x2403384790026 0x400a811103c6) (w 0xe7c03c40138016 0x2143e38941003e 0x4440f180070012 0x4c0058001002a)) (q (w 0x1dfc2bd878a800f 0x1a64176400b800e 0x35c005834910ee 0x1fa2009c0070002) (w 0x5e400040158926 0x1c004862f0432 0x1b540ea87e8804f 0x50400980270016))) (q (q (w 0x1c004862f0432 0x69400140138002 0x4c0fe82d7112a 0x18bc10c814308f2) (w 0x4e00080070012 0x3a40158c1307a5 0x50c0c88141004e 0x1c004862f0432)) (q (w 0x13f41dc85db156a 0x42c00980010672 0x69401140138002 0x408280cd0047) (w 0xd243a78740804f 0x9c005800703aa 0x8a013c0010bb6 0x8e00081050192))))) (q (q (q (q (w 0x5401186d50015 0x176c0408007004e 0x4c03d806f07ee 0xdcc3ab400b8002) (w 0x176c005885503fa 0x20403d806f07ee 0x11e4000801300ae 0x2e004800700ce)) (q (w 0x20d43ec8c251065 0x85c4a5857b03d6 0x1c23c800b0fda 0x2e00084a10012) (w 0x10c43b1874f0ea9 0x2b3c06d8625011a 0x4e0058001000e 0x5da00ac3470081))) (q (q (w 0x69456480d10122 0x1e0a011c11105ea 0x9e00387450a66 0x150437784410e71) (w 0x2b6401386d514b2 0x2dcc0118a5f0e36 0x11e417a81830222 0x400f83fd000e)) (q (w 0x6e00d8000803f 0x1e2a013c54b102d 0xeac01386d50a96 0x444592848d09fa) (w 0x2c00f801b0002 0x40058a750026 0x1d2433d87868027 0x4440038b730046)))) (q (q (q (w 0x2b3c369401b8002 0x3334117401f8002 0x2c00d801f0f0e 0x296a009c013000e) (w 0x24a200dc007055e 0x200fc82101ea 0x22011c00b0046 0xc1a4801f003a)) (q (w 0x11e4033883f0046 0x3ea00ec0130012 0x40048067159e 0xe34143869c8047) (w 0x1c06d80390712 0x11e417a81830002 0x66c1a4801f0692 0x20fc00e80230006))) (q (q (w 0x2403384790026 0x2c8c00084a10016 0x1c00485a90002 0x143a005c1f10007) (w 0x13c3b181a513f2 0x42558625014a 0x1c3178219000e 0x3e0048003001e)) (q (w 0x15946128623099d 0x1c001800f04fa 0x2c408400f8012 0x1344223400b8006) (w 0x29644eb8341002a 0x13400381a30e9e 0xc02340138006 0xf433b8686802b)))))) (q (q (q (q (q (w 0x734071896b044e 0xb140098015099e 0x1d441480010242 0x2c2358007105e) (w 0x2f5a009c0030012 0x32a40f4861113e6 0x1e7c17a805d12f2 0x734113803d00ea)) (q (w 0x133c003896b058a 0x11ac4148009002a 0x3c001882f0016 0x3240108934802b) (w 0x24bc4b28ac90a2e 0x6cc00184af0a6e 0x5423b84f50002 0x3c00087e30212))) (q (q (w 0x2c2358003105e 0xff449a40158026 0x429b81450a2e 0x12cc00184770a6a) (w 0x32d408481230e02 0x2efc00d847706b6 0xd1416c8ccd12f2 0xb1400a88950692)) (q (w 0x2c23580750026 0x240038001105e 0x2e0018829001e 0x4e1d184170085) (w 0x1afc5eb86dd0731 0xd1c1a0828b007a 0x1d3c5228947044e 0x1400782f50586)))) (q (q (q (w 0x734004800b10b6 0x4c1244015800e 0x12ac040813d0206 0x1d540d880d705ea) (w 0x1343148849002a 0xc0eb8625001e 0x35c01d40138002 0x4e0eb80130002)) (q (w 0x1c1a4891b0311 0x1ab2009c0130c4a 0x246c1a38bd713fa 0x25ac0088227007a) (w 0x2a743118815039a 0xc02685050832 0xa4410800f05ea 0x14009881f1032))) (q (q (w 0x1c16280090016 0x1400980a88007 0x32a2008c0090016 0xb45eb89f30c22) (w 0x1c00782f50002 0x205440c80291042 0x4c004800b000a 0xf43cf891b068e)) (q (w 0x25ac16281cd044e 0x4c0038011102a 0xc004800b000a 0x600380090b52) (w 0xa740798ce30d9d 0xe0008363012e 0x1732002c0010b5d 0x3ac19240078002))))) (q (q (q (q (w 0x262ef836315f6 0x225a005c0011149 0x177c0ff400f8002 0x17e461b8adb0d66) (w 0x9ac26886cf13a6 0x141c1e540118002 0x44009c53f0a86 0xe242d28a4b01e2)) (q (w 0xd8c0878937024e 0x1ac0fc40118342 0x6e00081da802b 0x58a00ec001119d) (w 0x4059401f8002 0x8e00080c68043 0x6e2013c00106ad 0x41bd402b8002))) (q (q (w 0xce00080ca805b 0x33a01bc001062d 0x410340398002 0xf600081de8077) (w 0x792006c0010019 0x408f403f8002 0x600080488083 0x10e0d484830385)) (q (w 0x1d32004c59d0011 0x3ac1648893004a 0x23c0ca81270716 0x12641b1800910a6) (w 0x6bc45a815a8013 0x308c3a982ad002e 0x55404d8695126e 0x1ccc43140178242)))) (q (q (q (w 0x860108166804b 0x1e92021c2830085 0xcc00e803b0336 0x2edc3a281ab0862) (w 0xa00ec7e906c6 0xac0d0833104c6 0x1fa41b1801d0eca 0x9d400280071032)) (q (w 0xc00388128007 0xed453a88168007 0x7ac000835b101a 0x1401b81110622) (w 0x80c1da88168003 0xc3c188835b03d6 0x1d94015803f023a 0x2074409880d0002))) (q (q (w 0x9d40028003000e 0xe005802c8003 0x76002802b0069 0x5841d087cf0041) (w 0xf404589391142 0x69c03483f70072 0x1d043f88023002a 0x65c136801d0efe)) (q (w 0x68400887ef100e 0x46002810f0056 0x4400ac00b1079 0x218a008c0010006) (w 0x55a008c0110016 0x8c18783f70036 0x6e020803f023a 0x6c00582010025))))))) (q (q (q (q (w 0x60c23580030056 0x44006800105ea 0x1592008c015000a 0x423580110016) (w 0xc40134001801e 0x1fc00440018002 0x1fbc004c0010a6a 0x240014011800a)) (q (w 0x1dfc0758b9c8013 0xeac28e81550912 0xc000849914d6 0x4c03f87f08027) (w 0x4400487f90002 0x116c02140098006 0xe2c0ca87910932 0x190c33482bf0eaa))) (q (q (w 0x2416280030002 0xa8a008c00b06c6 0xe2c65a8741005e 0x6541a5819304ce) (w 0x400c81550efe 0xb143f78ab30306 0x443fc80050006 0x26002800914a6)) (q (w 0x14d401280170005 0x4600487f70002 0x449b81550135 0x443fb82c50242) (w 0x429a8009004a 0x61c12f40038006 0x2ddc0f940098406 0x177c2ac87a71602)))) (q (q (q (w 0x4400488528023 0x1c00588491012 0x1417a8183001a 0xee41d080ae8013) (w 0xcec244845507ee 0x147424c812b1732 0x15c002811d0002 0xd6c55b81eb044a)) (q (w 0x2452982c50716 0x7c0028003001a 0x2c4174003801e 0x4cc01340038006) (w 0x92002c0030002 0x11e400085350c1e 0x3c00380050006 0xa400588668003))) (q (w 0xf8001000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h28 h32 h33 h44 h56 h58 h59 h62 h64 h79 h100 h120 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2697845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4086,(R u1 Z3 1),(R u1 Z3 1)⟩,Z960,(R u37 Z1907 37),(R u56 Z2869 56)⟩,⟨(R u100 Z185 100),(R u85 Z1112 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u79 Z539 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2385,Z3694⟩,⟨(R u79 Z765 79),(R u32 Z1614 32),(R (R Z2616 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u79 Z346 79),(R u85 Z1167 85),(R u100 Z2258 100),Z3447⟩,⟨Z565,Z1434,(R u79 Z2417 79),Z3810⟩,⟨(R u32 Z796 32),(R u100 Z1751 100),Z2656,Z3998⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,Z2020,(R Z3208 u125 125)⟩,⟨(R u65 Z434 65),(R u56 (R u32 Z1197 32) 56),(R Z2299 u173 173),Z3522⟩,⟨Z615,(R u32 Z1501 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R u37 (R u21 Z2719 21) 37),Z4026⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,(R u85 Z1069 85),(R u57 Z2070 57),Z3291⟩,⟨Z503,Z1256,Z2356,Z3639⟩,⟨Z704,(R u32 Z1558 32),Z2548,Z3924⟩,⟨Z925,(R u37 Z1876 37),(R u56 Z2812 56),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z1913 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R Z270 u5 5),(R u21 Z1133 21),(R Z2218 u105 105),Z3352⟩,⟨(R u79 Z544 79),Z1373,Z2394,Z3745⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2639,Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4127,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,(R u37 Z1973 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z370,(R u85 Z1171 85),(R u100 Z2263 100),Z3491⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1443 u96 96),(R u79 Z2424 79),Z3825⟩,⟨(R u79 Z807 79),Z1763,(R u56 Z2665 56),Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4146 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u56 Z2027 56),Z3231⟩,⟨Z486,(R u56 (R u32 Z1202 32) 56),Z2329,Z3559⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1512 32),Z2475,Z3909⟩,⟨Z896,(R u100 Z1853 100),Z2753,Z4031⟩⟩,⟨⟨Z173,(R u21 Z1077 21),(R Z2086 u33 33),(R (R Z3312 u96 96) u120 120)⟩,⟨Z510,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2365,Z3645⟩,⟨Z719,Z1571,(R (R Z2562 u58 58) u178 178),Z3931⟩,⟨Z934,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2823,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨Z290,(R u21 Z1143 21),(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨Z548,(R (R Z1391 u89 89) u123 123),(R Z2408 u15 15),Z3752⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R (R Z2644 u113 113) u123 123),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 Z1995 101),(R u122 Z3091 122)⟩,⟨Z402,Z1188,Z2268,Z3500⟩,⟨Z595,(R u21 Z1452 21),(R u79 Z2428 79),Z3870⟩,⟨Z814,(R (R Z1787 u33 33) u36 36),(R u100 Z2683 100),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),(R u100 Z2044 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z492,(R (R Z1232 u96 96) u120 120),Z2340,Z3603⟩,⟨(R u79 Z657 79),Z1532,Z2484,Z3913⟩,⟨Z900,(R u100 Z1865 100),(R Z2778 u62 62),Z4037⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1082 21),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3317⟩,⟨Z520,(R u122 Z1330 122),Z2369,Z3663⟩,⟨(R u79 Z751 79),(R u79 Z1595 79),(R Z2590 u113 113),Z3935⟩,⟨Z944,(R u101 Z1894 101),Z2850,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z331 79),(R u85 Z1157 85),(R u100 Z2254 100),Z3430⟩,⟨(R u79 Z555 79),Z1424,Z2413,Z3757⟩,⟨(R u32 Z791 32),(R (R Z1734 u33 33) u36 36),Z2649,Z3984⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,Z1033,(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨(R u1 Z417 1),(R u32 Z1193 32),(R u37 Z2278 37),Z3506⟩,⟨Z607,(R u21 Z1462 21),Z2439,Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1799 100),(R Z2695 u120 120),Z4021⟩⟩,⟨⟨⟨Z149,Z4157,Z149,Z149⟩,(R u85 Z1064 85),Z2052,(R (R Z3259 u123 123) u125 125)⟩,⟨Z499,(R u57 Z1242 57),(R Z2352 u62 62),Z3613⟩,⟨Z687,Z1546,(R u57 Z2490 57),Z3918⟩,⟨Z908,(R u100 Z1869 100),(R Z2802 u120 120),Z4042⟩⟩,⟨⟨Z181,(R u85 Z1106 85),Z2170,Z3321⟩,⟨Z532,Z1353,Z2374,Z3670⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),Z2606,Z3942⟩,⟨Z955,(R u101 Z1901 101),(R Z2855 u120 120),(R Z4063 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,Z962,(R u37 Z1908 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u100 Z186 100),Z1128,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨Z541,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2387,Z3696⟩,⟨(R u79 Z769 79),(R u32 Z1620 32),(R (R Z2618 u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z349 u69 69),(R u85 Z1168 85),Z2259,Z3449⟩,⟨Z570,Z1436,(R u79 Z2418 79),Z3816⟩,⟨(R u32 Z797 32),(R u100 Z1753 100),(R u56 Z2658 56),Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1040,(R u56 Z2021 56),Z3211⟩,⟨(R u65 Z437 65),(R u32 Z1199 32),(R u101 Z2311 101),Z3524⟩,⟨Z616,(R u32 Z1503 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1850 100),(R u37 (R u21 Z2720 21) 37),Z4027⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4165 u62 62),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1073 85),(R u57 Z2074 57),Z3293⟩,⟨Z504,Z1288,Z2358,Z3641⟩,⟨Z705,(R u32 Z1560 32),Z2551,Z3927⟩,⟨Z926,(R u37 Z1879 37),(R u56 Z2813 56),(R Z4048 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u101 Z1932 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z284,(R u21 Z1140 21),(R (R Z2219 u105 105) u123 123),Z3357⟩,⟨(R u79 Z545 79),(R Z1388 u89 89),Z2399,Z3746⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4128,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R u101 Z1985 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z386,Z1180,(R u100 Z2264 100),Z3495⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1445 u96 96),Z2425,Z3854⟩,⟨(R u79 Z808 79),Z1765,(R u100 Z2676 100),Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1048 21),(R u56 Z2031 56),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z488,Z1214,Z2330,Z3560⟩,⟨(R u79 Z645 79),(R u32 Z1514 32),Z2481,Z3910⟩,⟨Z897,(R u100 Z1855 100),(R u56 Z2765 56),(R Z4032 u62 62)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1078 21),Z2117,(R (R Z3314 u96 96) u120 120)⟩,⟨Z512,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2366,Z3649⟩,⟨Z720,(R Z1579 u15 15),(R (R Z2563 u58 58) u178 178),Z3932⟩,⟨Z936,(R u101 Z1889 101),Z2824,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨Z291,(R u21 Z1144 21),Z2250,Z3425⟩,⟨(R u79 Z550 79),(R (R Z1393 u89 89) u123 123),Z2409,Z3753⟩,⟨Z788,Z1712,(R (R Z2646 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1024,(R u101 Z1996 101),Z3095⟩,⟨Z404,(R u56 Z1189 56),(R u100 Z2269 100),Z3501⟩,⟨Z599,(R u21 Z1456 21),Z2429,Z3871⟩,⟨Z816,(R (R Z1788 u33 33) u36 36),(R u100 Z2687 100),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z3245⟩,⟨Z496,(R (R Z1233 u96 96) u120 120),Z2342,Z3604⟩,⟨(R Z669 u69 69),Z1536,Z2485,Z3915⟩,⟨Z901,(R u100 Z1866 100),Z2796,Z4039⟩⟩,⟨⟨Z178,(R u21 Z1083 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3318⟩,⟨Z521,(R Z1335 u89 89),Z2370,Z3665⟩,⟨(R u79 Z756 79),(R u79 Z1596 79),Z2594,Z3937⟩,⟨Z945,(R u101 Z1895 101),Z2851,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,Z1958,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u79 Z334 79),(R u85 Z1158 85),Z2255,Z3441⟩,⟨(R u79 Z556 79),Z1428,Z2414,Z3765⟩,⟨(R u32 Z793 32),(R (R Z1735 u33 33) u36 36),Z2651,Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1034,Z2009,(R Z3129 u62 62)⟩,⟨(R u1 Z420 1),Z1194,(R u37 Z2284 37),Z3517⟩,⟨Z612,(R u85 Z1475 85),Z2450,Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1800 100),Z2700,Z4023⟩⟩,⟨⟨⟨Z152,(R Z4158 u62 62),Z152,Z152⟩,(R u85 Z1065 85),(R u100 Z2055 100),(R (R Z3260 u123 123) u125 125)⟩,⟨Z500,(R u57 Z1245 57),(R Z2353 u62 62),Z3632⟩,⟨(R (R Z692 u10 10) u142 142),Z1553,(R Z2511 u33 33),Z3921⟩,⟨Z920,(R u100 Z1870 100),(R Z2803 u120 120),Z4043⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1108 85),Z2181,Z3322⟩,⟨(R Z533 u15 15),Z1358,Z2375,Z3689⟩,⟨(R u79 Z762 79),(R Z1601 u96 96),Z2610,Z3943⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4090,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u37 Z1910 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u100 Z187 100),(R u21 Z1130 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨Z542,(R (R Z1367 u59 59) u155 155),Z2388,Z3703⟩,⟨(R u79 Z771 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2619 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4125,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z353,(R u85 Z1169 85),(R u100 Z2260 100),Z3488⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1440,Z2420,Z3817⟩,⟨(R u79 Z804 79),(R u100 Z1754 100),(R u56 Z2660 56),Z4002⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,(R u56 Z2025 56),Z3226⟩,⟨(R u65 Z443 65),(R u56 (R u32 Z1200 32) 56),(R u101 Z2317 101),Z3525⟩,⟨Z617,Z1506,Z2469,Z3907⟩,⟨Z883,(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101),Z4028⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4166,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),Z3296⟩,⟨Z506,Z1293,Z2359,Z3642⟩,⟨Z706,(R u32 Z1562 32),Z2557,Z3929⟩,⟨Z931,(R u37 Z1880 37),(R u56 Z2814 56),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨Z287,(R u21 Z1141 21),(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨Z546,(R (R Z1389 u89 89) u123 123),(R Z2404 u15 15),Z3747⟩,⟨(R u79 Z775 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R u101 Z1986 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z400,Z1182,(R u100 Z2266 100),Z3496⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1446 u96 96),(R u79 Z2426 79),Z3866⟩,⟨(R u79 Z810 79),Z1782,Z2677,Z4012⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1050 21),(R Z2033 u36 36),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z489,Z1220,Z2333,Z3599⟩,⟨(R u79 Z647 79),Z1517,Z2482,Z3911⟩,⟨Z898,(R u100 Z1857 100),(R u56 Z2766 56),Z4033⟩⟩,⟨⟨Z175,(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3315 u96 96) u120 120)⟩,⟨Z515,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2367,Z3651⟩,⟨Z721,(R u79 Z1591 79),(R (R Z2565 u58 58) u178 178),Z3933⟩,⟨Z941,(R u101 Z1890 101),Z2832,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨Z293,(R Z1154 u151 151),(R u100 Z2251 100),Z3427⟩,⟨(R u79 Z551 79),Z1422,Z2411,Z3755⟩,⟨(R u32 Z789 32),Z1729,Z2647,Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,(R u101 Z1997 101),(R Z3103 u123 123)⟩,⟨Z405,(R u32 Z1190 32),Z2272,Z3503⟩,⟨Z601,(R u21 Z1458 21),Z2435,Z3872⟩,⟨Z818,(R u100 Z1796 100),(R u100 Z2689 100),Z4017⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R u85 Z1060 85),(R u100 Z2048 100),Z3247⟩,⟨Z497,(R (R Z1234 u96 96) u120 120),Z2344,Z3610⟩,⟨Z671,Z1543,Z2486,(R Z3916 u62 62)⟩,⟨Z903,(R u100 Z1867 100),Z2799,Z4040⟩⟩,⟨⟨Z179,(R u21 Z1085 21),Z2161,Z3319⟩,⟨Z522,Z1341,Z2371,Z3666⟩,⟨(R u79 Z757 79),Z1597,Z2600,(R Z3938 u62 62)⟩,⟨Z946,(R u101 Z1896 101),Z2852,Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4121,Z35,Z35⟩,Z992,(R u37 Z1959 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u79 Z335 79),(R u85 Z1159 85),Z2256,Z3443⟩,⟨(R u79 Z557 79),Z1429,(R u79 Z2415 79),Z3773⟩,⟨(R u32 Z794 32),(R u100 Z1749 100),(R u56 Z2652 56),Z3992⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4139 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,Z2011,(R u122 Z3197 122)⟩,⟨(R u1 Z421 1),(R u56 Z1195 56),(R u37 Z2287 37),Z3519⟩,⟨Z613,(R (R Z1496 u89 89) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37),Z4024⟩⟩,⟨⟨⟨Z153,(R Z4159 u62 62),Z153,Z153⟩,(R u85 Z1066 85),(R Z2061 u120 120),(R Z3261 u125 125)⟩,⟨Z501,(R u57 Z1248 57),(R Z2354 u62 62),Z3635⟩,⟨(R (R Z697 u10 10) u142 142),(R u32 Z1554 32),Z2541,Z3922⟩,⟨Z922,(R u37 Z1873 37),Z2806,Z4044⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1109 85),Z2188,Z3323⟩,⟨(R Z534 u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3690⟩,⟨(R u79 Z763 79),(R u32 Z1608 32),Z2613,Z3944⟩,⟨Z957,Z1905,(R u56 Z2862 56),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4093,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z969,(R u37 Z1911 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z262,(R u21 Z1131 21),(R (R Z2217 u105 105) u123 123),Z3351⟩,⟨(R u79 Z543 79),Z1372,Z2390,Z3742⟩,⟨(R u79 Z772 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2627,Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1972 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z365,(R u85 Z1170 85),Z2262,Z3489⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1442 u96 96),(R u79 Z2421 79),Z3823⟩,⟨(R u79 Z805 79),Z1756,Z2662,Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),Z2026,Z3227⟩,⟨(R (R Z455 u89 89) u105 105),(R u56 Z1201 56),(R (R Z2325 u105 105) u125 125),Z3557⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1511 32),Z2473,Z3908⟩,⟨Z894,(R u100 Z1852 100),(R u101 (R u85 Z2742 85) 101),Z4029⟩⟩,⟨⟨⟨Z172,(R Z4167 u62 62),Z172,Z172⟩,Z1076,(R u57 Z2080 57),Z3302⟩,⟨Z509,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2362,Z3644⟩,⟨Z718,Z1566,Z2560,Z3930⟩,⟨Z933,(R u37 Z1885 37),(R u56 Z2815 56),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨Z288,(R u21 Z1142 21),(R Z2221 u123 123),Z3375⟩,⟨Z547,(R (R Z1390 u89 89) u123 123),(R Z2406 u15 15),Z3749⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1692 65) 101),(R Z2643 u113 113),Z3958⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4131 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u101 Z1987 101),Z3052⟩,⟨Z401,(R u32 Z1187 32),(R u100 Z2267 100),Z3498⟩,⟨Z594,(R u21 Z1449 21),(R u79 Z2427 79),Z3868⟩,⟨(R u79 Z812 79),Z1785,(R u100 Z2681 100),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1052 21),(R u100 Z2042 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z491,(R (R Z1230 u96 96) u120 120),Z2336,Z3602⟩,⟨(R u79 Z648 79),(R Z1525 u62 62),Z2483,Z3912⟩,⟨Z899,(R u100 Z1861 100),(R u56 Z2769 56),Z4034⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1081 21),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3316 u96 96) u120 120)⟩,⟨Z516,Z1325,Z2368,Z3661⟩,⟨Z723,Z1592,(R (R Z2567 u58 58) u178 178),Z3934⟩,⟨Z943,(R u101 Z1892 101),Z2849,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨(R Z296 u69 69),(R u85 Z1156 85),Z2253,Z3428⟩,⟨Z554,Z1423,(R u79 Z2412 79),Z3756⟩,⟨Z790,Z1732,(R u56 Z2648 56),Z3983⟩⟩,⟨⟨⟨Z87,Z4135,Z87,Z87⟩,Z1028,(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨Z406,(R u56 (R u32 Z1191 32) 56),Z2276,Z3505⟩,⟨Z605,(R u21 Z1461 21),Z2437,Z3895⟩,⟨Z821,(R u100 Z1797 100),(R u100 Z2693 100),Z4018⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R u85 Z1062 85),(R u100 Z2050 100),(R (R Z3258 u123 123) u125 125)⟩,⟨Z498,(R u57 Z1239 57),Z2347,Z3612⟩,⟨Z681,Z1545,Z2487,Z3917⟩,⟨Z906,(R u100 Z1868 100),(R Z2801 u120 120),Z4041⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1103 85),(R Z2165 u105 105),Z3320⟩,⟨Z528,Z1352,Z2373,Z3668⟩,⟨(R u79 Z759 79),(R u79 Z1598 79),Z2604,Z3939⟩,⟨Z954,(R u101 Z1898 101),(R Z2853 u120 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4122 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R u37 Z1960 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u79 Z343 79),(R u85 Z1166 85),(R u100 Z2257 100),Z3445⟩,⟨Z558,Z1430,Z2416,Z3774⟩,⟨Z795,(R u100 Z1750 100),(R u56 Z2654 56),Z3996⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u56 Z2019 56),Z3200⟩,⟨(R (R Z429 u10 10) u137 137),(R u32 Z1196 32),(R u37 Z2290 37),Z3521⟩,⟨Z614,Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,(R u37 (R u21 Z2716 21) 37),Z4025⟩⟩,⟨⟨⟨Z155,Z4160,Z155,Z155⟩,(R u85 Z1068 85),(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125)⟩,⟨Z502,(R u57 Z1251 57),(R Z2355 u62 62),Z3637⟩,⟨Z702,(R u32 Z1557 32),Z2547,Z3923⟩,⟨Z923,(R u37 Z1875 37),(R u56 Z2811 56),Z4045⟩⟩,⟨⟨Z184,(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z538 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2383,Z3691⟩,⟨(R u79 Z764 79),(R u32 Z1609 32),(R (R Z2615 u59 59) u179 179),Z3945⟩,⟨Z959,(R u37 Z1906 37),(R u56 Z2863 56),Z4084⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
