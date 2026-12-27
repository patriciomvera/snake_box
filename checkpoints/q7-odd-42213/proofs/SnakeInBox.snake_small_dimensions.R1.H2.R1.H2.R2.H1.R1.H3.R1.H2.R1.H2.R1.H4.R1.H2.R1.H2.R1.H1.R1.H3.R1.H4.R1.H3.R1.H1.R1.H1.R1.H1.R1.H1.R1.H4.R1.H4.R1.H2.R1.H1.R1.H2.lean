import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2751182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 647235) (lf 69826438291535)) (node (node (lf 9731907717) (lf 14227955796) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 14027432081) (lf 141304359002361)) (node (lf 117108525670547) (lf 101716973625493) (lf 53332555817045) (lf 3309875)) (node (lf 12819112087) (lf 12819325111) (lf 123710025113761) (lf 85771570872336))) (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 5436448837) (lf 140753462198448)) (node (node (lf 9731956871) (lf 15772418144) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 51132995624981) (lf 3293443)) (node (lf 10256777044238822162438) (lf 12282290327) (lf 139103053766813) (lf 3293511)) (node (lf 6509830173) (lf 565315) (lf 486445941139456036) (lf 16912613392))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 1695823) (lf 2089191)) (node (node (lf 6493974569610265067656) (lf 16644923512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 1761367) (lf 3277077)) (node (lf 1270046982634954770) (lf 4228341787) (lf 53332690001999) (lf 3342675)) (node (lf 417827) (lf 15369543813) (lf 495453140528414790) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 16040845519) (lf 139104127525053)) (node (lf 1220629) (lf 3691421747) (lf 16711885013) (lf 3309863)) (node (lf 3394471143134332092428) (lf 139100906021045) (lf 17114603743) (lf 3178861)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 1958123) (lf 14362632278)))) (node (node (node (node (lf 155655) (lf 13087604776) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 876635) (lf 17114718439)) (node (node (lf 1155085) (lf 139652204838996) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 1843409) (lf 17249067233)) (node (lf 117110136348821) (lf 101167217803412) (lf 53332555767837) (lf 3309885)) (node (lf 12819062927) (lf 17114325167) (lf 8302034753247350751392) (lf 98965710602256))) (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 6241755205) (lf 140753327751344)) (node (node (lf 13892706439) (lf 126459138850916) (lf 13892706439) (lf 13892706439)) (lf 3154436111) (lf 414377900465750036) (lf 3178761)) (node (lf 14429642887) (lf 136901614297257) (lf 139103322218701) (lf 3244363)) (node (lf 270353) (lf 1614019) (lf 15839568068) (lf 92369446043676))) (node (node (node (lf 13221666949) (lf 15772074038) (lf 13221666949) (lf 13221666949)) (lf 101716168319113) (lf 6375989319) (lf 1892535)) (node (node (lf 7674638256168252833928) (lf 17047576702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 51682885648454) (lf 3244315)) (node (lf 10537361555) (lf 12685107355) (lf 69825364418639) (lf 3277149)) (node (lf 1351717) (lf 1630279) (lf 130857387475110) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 1597547) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 53331750412305) (lf 139104060407996)) (node (lf 46732801122323) (lf 3691405331) (lf 6376104027) (lf 3244331)) (node (lf 103914654638229) (lf 139100905971869) (lf 17114587351) (lf 3342701)) (node (lf 125906229469349) (lf 14564335813) (lf 1639370194860933164) (lf 15302156388)))) (node (node (node (node (lf 548883) (lf 125355600674856) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 1925325) (lf 17114718383)) (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 5839167571) (lf 17249018081)) (node (lf 1237015) (lf 34638307581975) (lf 12839366271999406604316) (lf 3350935)) (node (lf 999887088542466190) (lf 4228259873) (lf 9445746396616225063072) (lf 116557896908816))) (node (node (node (lf 2483134469) (lf 15772057652) (lf 2483134469) (lf 2483134469)) (lf 26940786663433) (lf 3984911095072614285324) (lf 811091)) (node (node (lf 44533509398537) (lf 16913301604) (lf 44533509398537) (lf 44533509398537)) (lf 4058562945784431820814) (lf 50583239688212) (lf 3293449)) (node (lf 1543675913) (lf 136351858475176) (lf 121510330736797) (lf 3178833)) (node (lf 10805813393) (lf 55531042021381) (lf 129757741613220) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 14227767363) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 6375989263) (lf 16711884985)) (node (lf 5570207763) (lf 11215841098488869093392) (lf 423386199232135190) (lf 3227941)) (node (lf 14698373275) (lf 4094124061) (lf 123710025195735) (lf 3211615)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 66527500738601) (lf 12215148598))) (node (node (node (lf 1140924423) (lf 2064451) (lf 1140924423) (lf 1140924423)) (lf 1532079) (lf 15101206735) (lf 69827243663423)) (node (lf 3556941829) (lf 29140480991253) (lf 8255168603) (lf 3178801)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 53332690051153) (lf 3309935)) (node (lf 125906229436549) (lf 114362498449544) (lf 15906676909) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 136350717116456) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 1794243) (lf 17248919761)) (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 5839151123) (lf 3195139)) (node (lf 5838659591) (lf 34088551759894) (lf 139103322218715) (lf 3293509)) (node (lf 999903581216882830) (lf 34088887386144) (lf 55531981545509) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (lf 468400752277372936) (lf 15906480325) (lf 2089209)) (node (node (lf 2951695242168969052168) (lf 136354877866086) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12819226791) (lf 120960776315028) (lf 3244301)) (node (lf 2147663892) (lf 4094124083) (lf 9298167940976811278492) (lf 3293521)) (node (lf 123156108116112) (lf 15369609413) (lf 61029808365639) (lf 125354795368476))) (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 16040730831) (lf 13946306040904549089338)) (node (lf 3025491222364862709779) (lf 11879686313) (lf 15101272279) (lf 3162407)) (node (lf 51129505521685) (lf 4094009373) (lf 140202833862871) (lf 3342687)) (node (lf 55528357404677) (lf 15503909063) (lf 909419) (lf 1597603))) (node (node (node (lf 2751602697) (lf 117661971955796) (lf 2751602697) (lf 2751602697)) (lf 1053944579064430754) (lf 123709085573265) (lf 69827176546366)) (node (lf 46732801187861) (lf 29140413874196) (lf 14832853147) (lf 3162419)) (node (lf 8117414157133615890572) (lf 8523341871) (lf 53332622934048) (lf 3219847)) (node (lf 8412526040113556504708) (lf 647245) (lf 139104127590605) (lf 16644333688))))) (node (node (node (node (node (lf 155653) (lf 98967321215016) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 745551) (lf 69826438291503)) (node (node (lf 11342520453) (lf 15772319828) (lf 11342520453) (lf 11342520453)) (lf 4094009381) (lf 15101206733) (lf 17249067261)) (node (lf 117110136283283) (lf 103915996881045) (lf 53332555816989) (lf 3178813)) (node (lf 12819112079) (lf 17114325179) (lf 123709890961569) (lf 9663963152))) (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 6241787981) (lf 130857723101360)) (node (node (lf 11745239183) (lf 136354475212896) (lf 11745239183) (lf 11745239183)) (lf 4228259887) (lf 46734814781461) (lf 3318163)) (node (lf 12282159251) (lf 855785096552431766) (lf 123709890928845) (lf 3342663)) (node (lf 2214830097) (lf 581699) (lf 468429893160960036) (lf 139647641436176))) (node (node (node (lf 11074117765) (lf 125356540198966) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 5436465223) (lf 2089175)) (node (node (lf 7674566190327676371080) (lf 2064491) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 52232641470535) (lf 3162391)) (node (lf 1270064574820999186) (lf 8254906427) (lf 69825498701911) (lf 3178845)) (node (lf 811043) (lf 125908377247941) (lf 495453140528414758) (lf 16912711708))) (node (node (node (lf 13355786375) (lf 15436636262) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 14966972559) (lf 140754468831452)) (node (lf 1946329107) (lf 3959857203) (lf 16711950553) (lf 3326247)) (node (lf 86322065875085) (lf 139100906021021) (lf 14967070935) (lf 3195245)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 1941613) (lf 15033172003)))) (node (node (node (node (lf 286727) (lf 116559507521576) (lf 286727) (lf 286727)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 15101206673) (lf 17249050873)) (node (lf 117110136283269) (lf 103366241058964) (lf 53332555702301) (lf 3326269)) (node (lf 14966546575) (lf 1144019321196298414) (lf 9445746397716005191840) (lf 100065222246416))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 7315497029) (lf 1007715)) (node (node (lf 13892968591) (lf 15301697636) (lf 13892968591) (lf 13892968591)) (lf 7449468967) (lf 50583239802900) (lf 3211529)) (node (lf 14429905047) (lf 136901614280873) (lf 123709890863261) (lf 3260747)) (node (lf 6509830161) (lf 1630403) (lf 15839568036) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 136351656640566) (lf 13221798021) (lf 13221798021)) (lf 101716705222793) (lf 7449731143) (lf 1761463)) (node (node (lf 1204243) (lf 16913465464) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 51682885648406) (lf 3277083)) (node (lf 12550643867) (lf 104466222637210) (lf 12913153249393756520526) (lf 3293533)) (node (lf 29140078370853) (lf 56630687948871) (lf 66527500755045) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 53331750395921) (lf 1153060608667254972)) (node (lf 1946329093) (lf 92484965266054652776169490) (lf 6241869907) (lf 3260715)) (node (lf 121508719763613) (lf 139100905906333) (lf 17114587343) (lf 3211631)) (node (lf 125905424130181) (lf 14564237449) (lf 1639370194860736556) (lf 15435874339)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 1695939) (lf 16040714415)) (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 6107603027) (lf 1157564759124410592)) (node (lf 3691175955) (lf 34088551858214) (lf 12839352759550854397980) (lf 3178821)) (node (lf 999903581619568790) (lf 4094042145) (lf 6913040483) (lf 117657408552976))) (node (node (node (lf 4630618117) (lf 136351522422836) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 14027432133) (lf 811059)) (node (node (lf 1771031555610981269512) (lf 139653278580836) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702695) (lf 121510599237829) (lf 3326217)) (node (lf 2214780937) (lf 136351858458792) (lf 139103053717661) (lf 3211601)) (node (lf 15100813469) (lf 11953868503918561476612) (lf 1892455) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (lf 828755251310133384) (lf 7449731087) (lf 140754200232120)) (node (lf 1812127763) (lf 97318524493969) (lf 999917878962077846) (lf 3260709)) (node (lf 981886983818403986) (lf 33539064504349) (lf 140202833862875) (lf 3244383)) (node (lf 55528088969221) (lf 14430101703) (lf 1621361843598311464) (lf 548899))) (node (node (node (lf 2751537159) (lf 2064579) (lf 2751537159) (lf 2751537159)) (lf 1925295) (lf 1712335) (lf 69827243532351)) (node (lf 5704425477) (lf 33538661720085) (lf 6376087579) (lf 3211569)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 53332690051105) (lf 3342703)) (node (lf 6641602578041397330052) (lf 118760544960648) (lf 16980484301) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 16912810024) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1925339) (lf 17248919729)) (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 102157552558725185994768402) (lf 3227907)) (node (lf 5838921751) (lf 105015777091751) (lf 123709890977949) (lf 3342661)) (node (lf 1318945) (lf 4161142816) (lf 57731139018789) (lf 9664552976))) (node (node (node (lf 9463472261) (lf 13087719478) (lf 9463472261) (lf 9463472261)) (lf 468400752277356552) (lf 13758931085) (lf 2040039)) (node (node (lf 2951695242168969035784) (lf 16913317990) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11745419407) (lf 118761551593620) (lf 3326221)) (node (lf 1476558856) (lf 4094124059) (lf 1826911) (lf 3342673)) (node (lf 1335331) (lf 13758931077) (lf 61029808365607) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 14966972615) (lf 141304224653533)) (node (lf 10134659219) (lf 11879686289) (lf 16711885015) (lf 3211559)) (node (lf 51131384569877) (lf 33538661785629) (lf 15101321431) (lf 3309923)) (node (lf 55528894275589) (lf 14430036103) (lf 876643) (lf 14227767331))) (node (node (node (lf 9740061023700435124228) (lf 123159530176596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417261) (lf 14027448465) (lf 69827176415294)) (node (lf 46732801122309) (lf 32988905898004) (lf 14967070875) (lf 3195187)) (node (lf 10805797015) (lf 69823216705591) (lf 53332622835744) (lf 3277179)) (node (lf 1368103) (lf 630851) (lf 139104127590573) (lf 2064419))))) (node (node (node (node (node (lf 286725) (lf 100066832859176) (lf 286725) (lf 286725)) (lf 56627600613383) (lf 876623) (lf 13503516619794991923246)) (node (node (lf 11342585993) (lf 136353669906516) (lf 11342585993) (lf 11342585993)) (lf 3020201997) (lf 123709085556881) (lf 141304359002337)) (node (lf 99516339626117) (lf 103366442524836) (lf 51133398294557) (lf 3195197)) (node (lf 14966595727) (lf 12819292335) (lf 141302345474209) (lf 10939924496))) (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707362447522) (lf 7315529805) (lf 1153052362329948336)) (node (node (lf 13892722831) (lf 16913268832) (lf 13892722831) (lf 13892722831)) (lf 7449485359) (lf 51132995510293) (lf 3326211)) (node (lf 14429642899) (lf 101717107974313) (lf 139103322218709) (lf 3162443)) (node (lf 53328528777233) (lf 680003) (lf 486444291670442020) (lf 10469269532))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 101716705222821) (lf 6376005711) (lf 2089143)) (node (node (lf 7674638256168252850316) (lf 2064619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 47834326425623) (lf 3277079)) (node (lf 1270064576834273307) (lf 4501284810151336230938) (lf 69825498701903) (lf 3195229)) (node (lf 1351843) (lf 125908377182341) (lf 468430992672604198) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 876611) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 8781650092566125265038) (lf 140754468831420)) (node (lf 3556941843) (lf 3557187603) (lf 1117015867454570708) (lf 3162411)) (node (lf 103914386186389) (lf 103915996946589) (lf 17114587355) (lf 3244397)) (node (lf 125905692598437) (lf 14564253893) (lf 59930162339885) (lf 15033720928)))) (node (node (node (node (lf 548871) (lf 117659019165736) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 1695949) (lf 16040911023)) (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3984766962290204639244) (lf 1712273) (lf 141304224751841)) (node (lf 810733704834072708) (lf 846777897163456660) (lf 51132995575837) (lf 3211583)) (node (lf 14966841499) (lf 4228358193) (lf 9445746397716005126304) (lf 9664225296))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 7315628109) (lf 1007699)) (node (node (lf 927837190414786694) (lf 15772450916) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 46734747664404) (lf 3227913)) (node (lf 963870385950048390) (lf 101717040857256) (lf 139103322218653) (lf 3293515)) (node (lf 794657) (lf 1613893) (lf 15369535652) (lf 100066027552796))) (node (node (node (lf 1105927) (lf 16912924726) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 5302181903) (lf 2039929)) (node (node (lf 1543675923) (lf 139654620758136) (lf 1543675923) (lf 1543675923)) (lf 3288702993) (lf 47834259308566) (lf 3326235)) (node (lf 14698127515) (lf 1548349) (lf 12913288357932669026382) (lf 3342685)) (node (lf 55528357437477) (lf 56630687883271) (lf 57731273498665) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 1513254010252525584) (lf 2089087)) (node (lf 3557007381) (lf 1482805) (lf 8255152219) (lf 3309867)) (node (lf 121508719730829) (lf 851282596235411612) (lf 9371954918371161194702) (lf 3244399)) (node (lf 99517413499013) (lf 118761216065732) (lf 16980484325) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 11275165736) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 95118293049477) (lf 136353804124246) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 5704933395) (lf 3162371)) (node (lf 5838659603) (lf 34088551858198) (lf 12839366271999003951132) (lf 3195205)) (node (lf 999903581619568782) (lf 4161241136) (lf 106993846205060452603936802) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 16912908340) (lf 2483200005) (lf 2483200005)) (lf 468400752277372964) (lf 14832771277) (lf 679987)) (node (node (lf 2951623176328392572936) (lf 15435915366) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819243183) (lf 121510330671253) (lf 3178765)) (node (lf 2214764553) (lf 1531963) (lf 139103053652125) (lf 3244369)) (node (lf 15100813457) (lf 11953940561512599404548) (lf 61029942616135) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 828759099802173576) (lf 14027448519) (lf 8523833435)) (node (lf 3422740499) (lf 11879702697) (lf 123709622509781) (lf 3309861)) (node (lf 1286173) (lf 4094074925) (lf 15101321435) (lf 3293535)) (node (lf 29140078338053) (lf 15503843527) (lf 1925227) (lf 1597475))) (node (node (node (lf 1140924421) (lf 17046683715) (lf 1140924421) (lf 1140924421)) (lf 1532067) (lf 14027448465) (lf 69826438225983)) (node (lf 5704687637) (lf 32988906012708) (lf 4501428942933745877018) (lf 3244337)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 53332689952801) (lf 3252619)) (node (lf 8412490009117514285188) (lf 118761216065672) (lf 16980484269) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 1053962173398220994) (lf 17248690353)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 1744981) (lf 3252619)) (node (lf 47832446984211) (lf 12416639127) (lf 139103053766869) (lf 3211591)) (node (lf 2214830097) (lf 4026925088) (lf 59930162274341) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 15906611405) (lf 2040023)) (node (node (lf 97316511015049) (lf 139653412798566) (lf 97316511015049) (lf 97316511015049)) (lf 16040452263) (lf 120960574849172) (lf 3326223)) (node (lf 2147663880) (lf 8254890043) (lf 53332690034775) (lf 3162451)) (node (lf 303139) (lf 15369674949) (lf 56631493189671) (lf 10469859356))) (node (node (node (lf 4765048839) (lf 15301640259) (lf 4765048839) (lf 4765048839)) (lf 876589) (lf 16040714439) (lf 141304224653501)) (node (lf 10403094675) (lf 11879653521) (lf 15101272277) (lf 3227943)) (node (lf 2213753419977885646860) (lf 11658617006051033448476) (lf 140202833862863) (lf 3342691)) (node (lf 88253503491431971867082756) (lf 15503777927) (lf 1007723) (lf 14228414548))) (node (node (node (lf 9731907719) (lf 125358553464916) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 15101206733) (lf 69826371108926)) (node (lf 83418980840616371454885892) (lf 103916265447589) (lf 122060556427418) (lf 3227955)) (node (lf 10805797007) (lf 69823216672815) (lf 53332488618016) (lf 3309947)) (node (lf 30239724216359) (lf 745549) (lf 9298226494919463764140) (lf 2064547))))) (node (node (node (node (node (lf 548869) (lf 11274838056) (lf 548869) (lf 548869)) (lf 56628540203047) (lf 745539) (lf 13503584176538449985582)) (node (node (lf 756683911430455428) (lf 16913170516) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 14027432081) (lf 17249067257)) (node (lf 117108525670533) (lf 103366442524820) (lf 53332555767885) (lf 3277117)) (node (lf 10403111055) (lf 17114325175) (lf 9445746397716005191888) (lf 92368640737296))) (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 5436448781) (lf 140753461969072)) (node (node (lf 11745222791) (lf 139653010145376) (lf 11745222791) (lf 11745222791)) (lf 4228243495) (lf 50583239802948) (lf 3350935)) (node (lf 12282159239) (lf 136901614297269) (lf 123709890928797) (lf 3195211)) (node (lf 6509830173) (lf 811075) (lf 486445941139210276) (lf 10940022812))) (node (node (node (lf 11074183301) (lf 12214689846) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 7449747535) (lf 1892567)) (node (node (lf 7674638256168252850312) (lf 17046683755) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 52232641372183) (lf 3293463)) (node (lf 1270064576834265106) (lf 12819341499) (lf 69825364451415) (lf 3244381)) (node (lf 1368227) (lf 8412670172895966150788) (lf 495453140528185382) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 1925187) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 1712209) (lf 140754468700348)) (node (lf 5704425491) (lf 3959873587) (lf 1794139) (lf 3195179)) (node (lf 103914386186381) (lf 139100905971885) (lf 14967038159) (lf 3309933)) (node (lf 99517145063557) (lf 14027382921) (lf 1639370194860933196) (lf 15301640227)))) (node (node (node (node (lf 286739) (lf 123156577386536) (lf 286739) (lf 286739)) (lf 88859811120682653817520134) (lf 1679555) (lf 17114718415)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 15101206673) (lf 17249050849)) (node (lf 954848892909928580) (lf 1499191) (lf 12839366271999406669852) (lf 3277119)) (node (lf 855771900466610318) (lf 4228358177) (lf 9445746397715736690848) (lf 13087408144))) (node (node (node (lf 1409392645) (lf 12080472116) (lf 1409392645) (lf 1409392645)) (lf 22542605918217) (lf 6241755149) (lf 1007667)) (node (node (lf 1187857) (lf 136354743648356) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 414377900465750036) (lf 3260681)) (node (lf 2214780949) (lf 136351858475188) (lf 139103053717709) (lf 3342667)) (node (lf 6509830161) (lf 55531042086981) (lf 129757741613220) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 139650191573046) (lf 1543577607) (lf 1543577607)) (lf 828759099802173604) (lf 7449862223) (lf 17249018041)) (node (node (lf 3422724115) (lf 17047715966) (lf 3422724115) (lf 3422724115)) (lf 3288670225) (lf 51682885550102) (lf 3178789)) (node (lf 12550627475) (lf 4094124085) (lf 12913288357382577635406) (lf 3162463)) (node (lf 29139809902597) (lf 12027664488512300269574) (lf 66527500754985) (lf 12214255651))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 1513262256791076880) (lf 69827243663455)) (node (lf 5704491029) (lf 33538661834789) (lf 6376087635) (lf 3326251)) (node (lf 6936696433977169445004) (lf 1564735) (lf 1843297) (lf 3285391)) (node (lf 125906229502117) (lf 972891882010476680) (lf 15906676941) (lf 876579)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 1925327) (lf 17248936113)) (node (node (lf 112710479093893) (lf 16913186902) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 6107619411) (lf 3187075)) (node (lf 3691175943) (lf 30239925518358) (lf 123709890978005) (lf 3227973)) (node (lf 999903581619536014) (lf 4161241120) (lf 1876069) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 468396903785332744) (lf 14832738501) (lf 67076786634802)) (node (node (lf 2951695242168969052172) (lf 15772467302) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 16040468655) (lf 120960776315076) (lf 3195149)) (node (lf 17593662603272) (lf 4228358203) (lf 8265136760400524181660) (lf 3260753)) (node (lf 123705863938193) (lf 14295867589) (lf 57731273252903) (lf 123155772080156))) (node (node (node (lf 2617368583) (lf 14362894422) (lf 2617368583) (lf 2617368583)) (lf 828759099802157192) (lf 14966989007) (lf 8523833403)) (node (lf 5570224147) (lf 11879702673) (lf 14564384981) (lf 3326245)) (node (lf 51131384569883) (lf 4094074909) (lf 123710025162959) (lf 3318163)) (node (lf 55528894341157) (lf 13893165191) (lf 893035) (lf 1335363))) (node (node (node (lf 2751537157) (lf 17047249022) (lf 2751537157) (lf 2751537157)) (lf 1925307) (lf 15101206735) (lf 69827176546398)) (node (lf 46731190509573) (lf 32988906012692) (lf 14967087323) (lf 3309873)) (node (lf 8117414155484147122316) (lf 8523341879) (lf 53332622934096) (lf 3187075)) (node (lf 8412526037914533249156) (lf 118761216049288) (lf 15906480301) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 100067638165556) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 1679437) (lf 140753462198480)) (node (node (lf 1216014783430647814) (lf 15033262176) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1433647) (lf 51132995625029) (lf 3260675)) (node (lf 47832446984199) (lf 12819292327) (lf 121510733455517) (lf 3227975)) (node (lf 270365) (lf 1597507) (lf 486445941139456068) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 8707854109071898083468) (lf 2039991)) (node (node (lf 97317584773257) (lf 16643981419) (lf 97317584773257) (lf 97317584773257)) (lf 12819226767) (lf 990910679573102740) (lf 3195157)) (node (lf 2147647496) (lf 4228341811) (lf 69825498701915) (lf 3277139)) (node (lf 319523) (lf 14295801989) (lf 61029808136231) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 15302418532) (lf 10134560903) (lf 10134560903)) (lf 385059) (lf 13893165199) (lf 141304224522429)) (node (lf 84672462880915) (lf 797232803100295312) (lf 136904298930389) (lf 3260711)) (node (lf 3394345040695296950284) (lf 103916399665309) (lf 15101321423) (lf 3342697)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 1941739) (lf 14362001443))) (node (node (node (lf 11342520455) (lf 126458065109076) (lf 11342520455) (lf 11342520455)) (lf 4094042157) (lf 1712333) (lf 1153061708313116862)) (node (lf 99516339626131) (lf 103916265447573) (lf 1810525) (lf 3277107)) (node (lf 12819112091) (lf 11732696719070832541742) (lf 123710025212065) (lf 3342715)) (node (lf 56628003282983) (lf 876621) (lf 1957999) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132232cc5dd0cb1 0xc32468c3cb0a82 0x7b608281ed06ca 0x234e08281e70619) (w 0x19ea46ac4910995 0x3d417b48d78c5a 0x4e246dc2e111b3 0x1dc00948dd81ea)) (q (w 0x7f418948df80e6 0x1ba40ef826706fa 0x1a6c34b869d0d9e 0x4e2470c0130d2a) (w 0x18bc18a48e38236 0x1072473c67b11cb 0x132a474c55f0aaa 0xb8418a48eb8c6a))) (q (q (w 0x23be24884aa91db 0x23c61858249060d 0x23ce2ab83d309a5 0x42c47ac3bf0975) (w 0xd5c07682f691ef 0x8a247dc63511f3 0x1b7a15cc2b90636 0x1a04331431b8ede)) (q (w 0x20d42f6882a8dbf 0x221c2f6887c91fb 0x24062c985c091ff 0x240e41984e11049) (w 0x1c9a482c4910991 0xf6c03649078ef2 0x242e1c383229213 0xef4486c5ed0b51)))) (q (q (q (w 0x24463168676921f 0xedc25b49138992 0x12a624884a8922b 0x78c0f488ad04f1) (w 0xf6c2694917838a 0x246e1bb867a9233 0x199a48ec32b0ca5 0x172c44d491f8d0a)) (q (w 0xab415483129243 0x248e1db84be8553 0x2262492c2e105f1 0x24a631c89278c7a) (w 0x1b1a495c5ed0cd5 0x1d5c39646a38d46 0x1b1e133840b0dda 0x244a496c103060d))) (q (q (w 0x92226c44d08a6 0x14240af445387b6 0x99c35386ee9227 0x24be31985a28ddf) (w 0x12e2498c3690ccd 0x10cc1fa49338a66 0xa3c13c493587e6 0x1fe44378024926f)) (q (w 0x24e62f9866a90df 0x150c2bd493b8a6a 0x24fe1b48306927b 0xc2a4a0c2130645) (w 0xeac229494383d2 0x7140e3825288a7 0x251e2f1866a928b 0x19ea4a4c4910959))))) (q (q (q (q (w 0x17b430f494b8caa 0x253e2948586929b 0x99a4a8c6350959 0x14b449846ed8dda) (w 0x255622e861492a7 0x10724abc4390c3d 0x164422d84f7086e 0xb6431449598b1e)) (q (w 0x235c265495b8bea 0x257e17082f692bb 0x248a4b0c1d105f5 0x1bc1fb49638a62) (w 0xddc189496588ce 0x25a627d856c92cf 0xfda4b5c3bd0b59 0x25be1db896d88fe))) (q (q (w 0x1daa4b8c63505ed 0x25ce302840b120e 0x246a4bac1c90469 0x25de2a189670c5e) (w 0x1ba44bcc7750d35 0xd9c13c497b8026 0x25fe27f84bc92fb 0x1ca24bec36112f9)) (q (w 0x25e6205801312f2 0x1ca24c0c2e105e9 0x150c26449838eea 0x261e0d7857c930b) (w 0x13f24c4c3770735 0x16a24c5c14d0a42 0x18cc189498d8bf2 0x26461708312931f)))) (q (q (q (w 0x9e24c9c0930185 0x168a4cac36306d6 0x1a9c352499783a2 0x129c318859e8d4b) (w 0x26661d685a88d4f 0x3fc183499b894e 0x267e0e88234933b 0x26424d0c105127d)) (q (w 0x18c425649a386ee 0x269e0d68578934b 0x187a4d4c0f50955 0x17f44d5c6270526) (w 0x46c26749ad8c3e 0x3bc3d549af8a86 0x26ce233857c9363 0x26d634e869b0025))) (q (q (w 0x26de17c86350955 0x64a4dcc1ad027d 0x12444c249bb8296 0x26fe03c813c937b) (w 0x4e24e0c6ef0ee5 0x85c13c49c38222 0x271e07a8924938b 0xc124bdc97b04cd)) (q (w 0x18bc17b49c983de 0x1ba637482669397 0x9e2394c7290815 0x233a4e6c36506be) (w 0x13f2343c6870d16 0x27462b289cf829a 0x3224e9c5090961 0xa5418349d58362)))))) (q (q (q (q (q (w 0x276607a82f893af 0x15ea4d8c0f51361 0x52c1a549db835a 0x1a7434d88de93bb) (w 0x1a762fd85aa8d37 0x259c46fc62f0cf5 0x278628384a693bf 0x1a5634b86950025)) (q (w 0x133234bc1ad0279 0x142425549e38236 0x279e284857893cb 0x12aa4f4c49113c5) (w 0x7044ec49eb81de 0x14ec2bc49ed837a 0x27c61d684a693df 0x4e24f9c1170279))) (q (q (w 0x124426649f581c2 0x27e628487ac93ef 0x27ee1a4829d06d9 0xabc30283731381) (w 0xc5a4e0c6770cf6 0x1bc09e49fd85c2 0x133431a831693ff 0x280e2a185789403)) (q (w 0x2802502c0f1027d 0x18d44c24a078236 0x282e16d80c49413 0x283640685431039) (w 0x283e080814901bd 0x5ca508c68b0c4d 0x3740c84a13829a 0x102c4838750942b)))) (q (q (q (w 0xe7250bc54f120f 0x3d417d4a19859e 0x156c2c44a1b83a2 0x287e1d684be943b) (w 0x3bc510c19f11c5 0x289631985a09447 0x18c42e04a2785f2 0x3bc3d64a29899a)) (q (w 0xa4e14986649457 0xfba516c0a3018d 0x1c52517c4d90912 0x28c639987158ef2) (w 0x9ae13581f50609 0x21ba519c1c90619 0xc1c18280db008e 0x180430186c6946b))) (q (q (w 0x28e631885c4946f 0x14a451dc47d0b21 0x208c41888e8947b 0x28fe23b858e91d3) (w 0x163a520c55b0b1d 0x1332521c4770aae 0xf242e24a399472 0x291e1d685a2948b)) (q (w 0x292601e803f0619 0x1992519c0e11465 0x19944624a4b8bda 0x24de15a8936949b) (w 0x4a527c4890c4d 0x28c0cb46a58d4a 0x294e05080c694a3 0xc2252ac4890c51))))) (q (q (q (q (w 0x164c2e14a5783e2 0x275e4eb830894b3 0x296e0fd836f0645 0xe1419182bb032d) (w 0x297e021817894bb 0x1192530c5930b89 0xef40fa4a63814a 0xfd2532c3090976)) (q (w 0x149425c4a678912 0x17bc1dc85a894d3 0x29b6271865294d7 0x1072537c3dd14cd) (w 0x260c38b4a7190c6 0x7d24c1c3b50816 0x10e0e28043052e 0x1852112c1c70449))) (q (q (w 0xeac1f142978bc2 0xf1e1d483c687c7 0x88a30ac4d911e5 0x71c1144223838e) (w 0x89e0e382268453 0x7d22fec5df0bf9 0x7140f941f5838a 0x7de0e281f683e7)) (q (w 0xae20fcc1c503f1 0x17844aa42b9838e 0x24de0e2893691e7 0x179a4aac69114d9) (w 0x175c2f545e78bae 0x17a62eb85e88bd7 0x82a107c1bf041d 0x6fc108420b837e)))) (q (q (q (w 0x8360df820c8423 0x126a175c1c105d5 0xe841da449b874a 0xf3e1d183ce876b) (w 0x7721e8c3a307a1 0x176430341dd837a 0xece1d083b28c0f 0x1652302c5d90c09)) (q (w 0x6f40ef45958bb6 0x7860de81e083bf 0x2562149c3670525 0x9d413549598752) (w 0x9d62a4844c84d7 0x2382226c5d9146d 0x1a8400948e1837a 0x1a6634c80128d43))) (q (q (w 0x99a009c69f0025 0x1b9c133469f8dca 0x99e37582668dcb 0xbaa373c6fd05d5) (w 0x1bec17546eb8dfe 0x1bf638082ea8df7 0x102a175c6f905d5 0x1c9c20546f98e4a)) (q (w 0x1c06395840a8dff 0x102a392c72d0815 0x1cfc24d440b8e5e 0x1cae3a0849a8e4f) (w 0x165224dc73d0935 0x1d6c2ca472d8eba 0x1cbe3bd86588b2b 0x196239ec77f0cb1))))))) (q (q (q (q (q (q (w 0x1ddc36146598efa 0x1b663bb86d88d87 0x1a7a39fc7770e9d 0x1ddc175469f8eee) (w 0x1be63bb86f885d7 0x1ada24dc7770935 0x1de435f46b78ef2 0x1c163bc87048d7f)) (q (w 0x1d8a3a0c7790e89 0x1de434c47458ef2 0x1b963bc86e48d33 0x1bfa37dc7790df5) (w 0x1dd435646ff8ef2 0x1b463ba86d08d5b 0x1c5a36ec7750db9 0x1dd438f47178eea))) (q (q (w 0x1b9e3ba86e68e3f 0x1aba369c76f0da5 0x1dbc39b46af8ede 0x4e3b780128e6f) (w 0x1c02133c76f04cd 0x1d5c35847018ede 0x1c663ab87188d63 0x1ce2390c7570e41)) (q (w 0x1d5c3a547398eae 0x1d3e3ab87548e97 0x1c92350c7570d41 0x1c4435e47258eae) (w 0x1b5e38886d68d7b 0x1b8a366c7110d99 0x1c4435946e38e22 0x1c2e388870a8d67)))) (q (q (q (w 0x9235dc7110d75 0x104c012471190d6 0xea61d480248827 0x923aac7d50049) (w 0xe7c012475790d2 0xeae1d58024873f 0x92207c40f0049 0x202401244198832)) (q (w 0x1d7642f80248eb7 0x923b1c8530049 0x21dc012476f90e6 0x1dde42b80248eeb) (w 0x923bcc83b0049 0x216c012477b90c6 0x1dfe41180248efb 0x923c7c78f0049))) (q (q (w 0x8c20e40258f62 0x1ec63ec841c8047 0x107200cc0190839 0x1fd43d8401f803e) (w 0x1c463fa8710883b 0x1d5a3aac1bb0ea9 0x1f5c1cf47578fe6 0x1cb60e1872c873f)) (q (w 0x1d6a2cac1c30b29 0x1fa43ae475b8f92 0x1d8e3ee87628ebb 0x1dd23b7c7fd0edd) (w 0x1f843bb47759002 0x1de63e887788eef 0x1df23bdc7ed0ef5 0x1f343bf477d8fca))))) (q (q (q (q (w 0x1e163c2878e8eff 0xbe2012c7a70049 0x744513478f8c66 0x1f560e885a68f63) (w 0x1f660e8892f05e9 0x1fd617282e312f5 0x202617d82f7039e 0x208e24483bd07ed)) (q (w 0xc244eb803f03e9 0x7c011886e9077 0xfda429c8c10032 0xc2242bc4890782) (w 0xd5c1ce485b83d2 0xa0421586c690bf 0x218e2d085a30bae 0x161a434c1e70611))) (q (q (w 0x13fc2bc486b88ee 0x21de1d684bc90e7 0x12ea497c6571235 0x11c1824a2789ae) (w 0xeca135c26b146f 0x10c0bc4a738e26 0x1254249897894eb 0x29e6077813e94ef)) (q (w 0xbda53dc07314ed 0x8144bd4a7d92a2 0x7ec11a4a7f83fe 0x9ac1834a818392) (w 0x2a0e08989b484d7 0x1d8a4a5c53f1295 0x3ac09f4a8581fe 0x2a261018a58950f)))) (q (q (q (w 0x1b1600986c50241 0x2a2e09e83110471 0x8d2546c2e712f5 0x262a547c1bf037a) (w 0x49406f498b8ac6 0x2a4e07f81491523 0x3cc07380590d89 0x2a3c09f813d0472)) (q (w 0x12ac03b8a7a952b 0x29ee28480ef027e 0x3cc07381170d49 0x4e254bc13f027a) (w 0x1a9254cc11301ce 0x2a6454b807700e6 0x2a6e1748314952f 0x66c4e14a9d8226))) (q (q (w 0x2a8628084a6953f 0x1404551c53f0af1 0x2a9e27f8946954b 0x168a554c6350629) (w 0xe9c42e84ad1466 0xc2a519c3a50742 0x2ab60708aab8392 0xe9c42e84ad0b46)) (q (w 0x1c1a557c3a50742 0x1b02558c35d04ce 0x140c5514ab38026 0x16840e983b29547) (w 0x2ade3158ab58b3e 0x42455cc4d70971 0x4e255ec5331577 0x1ba255fc11301c6)))))) (q (q (q (q (q (w 0xdc41ba8a8b0d36 0x2a3c1ce83590736 0xa2c558469b957e 0x2b0610185c4957f) (w 0x2b0e081810b073d 0x199a562c1090971 0x14bc48a4ac7887a 0x159c2b188529593)) (q (w 0x2b3607186a09597 0xc5a567c62f0625 0x7c3ba4ad18402 0x322569c8c90032) (w 0x294a56ac08f0102 0x13fc2554a5380fa 0x70c2d087e695af 0x45c5414ad9837a))) (q (q (w 0x2b6e09489189507 0xefc0818add90de 0x2b7e26b84b70972 0xf241ec89011175) (w 0x169c03b83b295c3 0xabc1cd4ae38476 0x2b9e173863695cb 0x2ba656a8a5310dd)) (q (w 0x2bae092812910dd 0x2bb615182a50cf1 0x2bbe1d283a1094d 0x2bc615182a50cf9) (w 0x8dc0df80590d29 0x3cc073859d027a 0x11b425584a700f2 0x1d9c37c87390926)))) (q (q (q (w 0x109422285eb0ec2 0x175c577857d0af2 0x2b54529876e8b3b 0x1672579ca93091a) (w 0x19e22cec281035a 0x4fa57ac5dd0bb2 0x8cc1858af781c2 0x98c2ed88630392)) (q (w 0x2be639986ff04ca 0x2be457dc2cf08d9 0x4f402c823695f3 0x1cec57d4afd80e6) (w 0xc2c0e48afd0d4a 0x124c25580e101ce 0x2b64577836915f2 0x167435383b1075e))) (q (q (w 0x6b42be8579088a 0x234077816095f7 0x1adc37f825d0f7a 0x2be41a6846d0e66) (w 0x1f1235bc2cf15de 0x10245528a7b0c86 0x15e42228afb0d6e 0x2b6457781ad0afa)) (q (w 0x167435383b1075e 0x1f0c57987a08d6f 0x29ee0cd81a10356 0x2a5c579c64b1099) (w 0x1114167846d0e76 0x1adc53d857d0af2 0x167456c86a7075e 0x17aa2cecaef058a))))) (q (q (q (q (w 0x109435bc6f90ec2 0x8da53dc5d70502 0x175c35b4af980ee 0x2bb257dc2810d6f) (w 0x2b3e15182a1159e 0x18ac2c986050ced 0x2c0634f86f095ff 0x1cc2581c0370b4d)) (q (w 0xc4a582c46d0df2 0xe9c55a4b0786f6 0x11b439987150dfe 0x18cc11683129613) (w 0x17aa585c59f0b4e 0x8c1d44b0d8502 0x134c28e83db07a6 0x23dc56484b90976))) (q (q (w 0x20f442487d109ae 0x8b41738b06961f 0xe9c3b085a30d3e 0x1adc2f587d30742) (w 0x1a9438d4b078bae 0xe8401b8b118766 0x2c242ed8ab49627 0x1ccc38a8745161a)) (q (w 0x259c5874b0988da 0x4f407081110c96 0x18cc119822d027e 0x1084212859f0b4e) (w 0x14ec29f82cf1612 0x191c4224b0f888a 0x2c5e2c98b158c96 0x1c543a28b0d156a)))) (q (q (q (w 0x2c66222846d0e66 0x10842128b170b3d 0x8c418b4b179632 0xdc09f4b19827a) (w 0x74c03b85a71637 0x2c6408981170d32 0x2c3456c8ab50c66 0x1ccc20387150e8a)) (q (w 0x153a58ec46d1612 0x44c08b86990ea2 0x2b6431981d31632 0x1084212859f0b4e) (w 0x2c5c58e83fb07fa 0x167458782cf088a 0x2c3e0d685790afa 0xe5c20583730ddd))) (q (q (w 0x168258bc847058e 0x1b9c3744b1f8bb6 0x19e2591c33f1643 0x108458e4b258c0a) (w 0xb3c57983771616 0x21c4222853f14f6 0x2c9e31985c49617 0x2c3c5858643119d)) (q (w 0x16740d6857d0af2 0xa8c15083188b3b 0x2c3e39c846c9617 0x3f2518ca3108d9) (w 0x16c2e24ab39566 0xa941508a589653 0x1dc079813e9657 0x2cbe2c985a0965b)))))))) (q (q (q (q (q (q (q (w 0x12ac25883af14ed 0x113c2e04b3195de 0xeca59ac4491667 0x1dc58d4b378e36) (w 0x4f406686a49637 0x2ce611981d3027e 0x1bd2594c0591651 0x10841d946f5936a)) (q (w 0x2cf630486269677 0x2c0a59fc5930b3d 0x2ce457c4b0383a6 0x2be63b087690d2a) (w 0x2ce620183fd08d9 0x168412d842d0d6d 0x10b42d34b4190c6 0x38c2894b438852))) (q (q (w 0x26d43a48b4581ce 0x167a5a3c7290e02 0x2bea55acab5094a 0x192c58b4b49885a) (w 0x1b0407e4b178852 0x1b1c13385070a16 0xdcc58b859f0bb6 0x334185834d072e)) (q (w 0x74c09e813f01c2 0x6b417681c90466 0x151427482cb058e 0xdcc3b58b24962f) (w 0x18ac2ed86c70dfe 0x2c965a185a1165e 0xc3c07083310611 0x7241198b17027e)))) (q (q (q (w 0x15145a48ad9164a 0x6b42ce822b09d2 0x1da258bc2cb058e 0x175c5868b4b8dde) (w 0x17742ec8676969b 0x140428180fc969f 0x2ad4315867681fb 0x1c6c07e86c7088e)) (q (w 0x2d3413386ef0d82 0xc2c1a6839706e6 0x4f409f80e1019a 0x7240de823303a6) (w 0x108c16582c705da 0x1b065a781ad0af6 0x2d345a483731295 0x2cbc31589c096a3))) (q (q (w 0x2d465a78b510b42 0xdcc3158b4d0b41 0x2d44223867d0cee 0x259c0904b518846) (w 0x1c641d984a50272 0x2c343b087670d86 0x3c0e18ad90b46 0x2d440df81c1000a)) (q (w 0x15ec21186c115fa 0xb1c0d6859d162e 0x164c55a40058596 0xdcc32b86790c0a) (w 0x1ca4363876b0e2e 0x195c33d400f8dfe 0x1b045a84b1786e6 0x1b0c09046c18af6))))) (q (q (q (q (w 0x2c34583813d0ec2 0x101c2d1859f0466 0x441d083a707f6 0xb2c0028401001a) (w 0x285a002c1ad058e 0x129458946c389d2 0x2c1e216859e942f 0x38c38b87470a25)) (q (w 0x1c5e2528a170766 0x2ad250bc5931651 0x3f458686ff0bb6 0x1ccc35f87150e8a) (w 0x285c58a40fd88da 0x4fc06681d30d8a 0x1afe0d68233027a 0x13a436185db1681))) (q (q (w 0x2c342d346c39686 0x1ccc38a87450766 0x15ec07e846d01ce 0x1dc09c8b430d86) (w 0x1d2c5a240fd827a 0x169c586876715f2 0x8c407e84030e2e 0x2bf409e813900ee)) (q (w 0x140437f40fd9686 0x169c2d08b3b0bb6 0x1ccc38a8745161a 0x8423a2cb4308da) (w 0x1b6c5868ab5965e 0x33435286990ed2 0x15ea57cc237027e 0xfc2361c6c30e8a)))) (q (q (q (w 0x1e8c1ec8745891a 0xd341cb4b41917a 0x2d465308b14968b 0x110c5a84b538892) (w 0x8c43618b530af6 0x3f45a18afd15f2 0xbb40d682cf058e 0x1d8436c82108d87)) (q (w 0x169c2d18b0d0b26 0x1b0c03b8b1b046e 0x167435f8afd1686 0x1afe16381ad000a) (w 0x1ba4361c643118d 0xc341a6839706e2 0x44c08b80e1136a 0x8cc0e9813d027e))) (q (q (w 0x2be616582c70392 0x8c458884a5027d 0x176c37683710626 0x2c342d385a10c66) (w 0xb1c35286a10ed2 0x15ea588cb430596 0x144c20184e9163a 0x3ac58687670e96)) (q (w 0x2cb458d813f0b4e 0x3f40898b1100ee 0xcc457c8afd1686 0x8ac17686bf061e) (w 0xb3c0d680050b3a 0x178c33140fd858e 0x1ffc56c86bf8d06 0x1afc2cf47678ff6)))))) (q (q (q (q (q (w 0xe841d3887110ea 0x13fc002876701fa 0x111c33b40058b3a 0x2c7a07ec5450af6) (w 0x2aec3d7459d8bae 0x11b42bd46bf90a2 0x12c1d447678a9e 0x2be6081875c9577)) (q (w 0x2ae2588c64b1085 0x7d258dc13901c2 0xd443764b1d8bea 0xddc03b83970d42) (w 0x190c07088b3027e 0x1f9c45584d70972 0x2c6c08b811310ba 0xb1c1658abd0f72))) (q (q (w 0x1d7258dcb1109fe 0x6c456a80c70142 0x32c073813f00de 0x2bf4556813e963f) (w 0x123458f4b5180e6 0x2cb442e87e70d8a 0x123402189d4963f 0x4e403780e10616)) (q (w 0x1e5c5a88b1f027a 0xda4162822b059e 0x275645885090f72 0x4fc2ca84a10c6d) (w 0xc4c19e82310406 0x1bb41b882e7072e 0x27ca250c2cb058e 0x1a84250459580e6)))) (q (q (q (w 0x27545968a990b2a 0x1f9c4558b1b10fa 0x140d688b110ba 0x275601a82368943) (w 0x1dc454813f0406 0x1f9c08986a10c8e 0x1a824f9c59510ba 0x2c6409e82e900ee)) (q (w 0x1f9c45586ed13e6 0x1ee24f9c59510ba 0xe5c1a888b1157a 0x192c42189f306e2) (w 0xb2c16381ad10fa 0x39c06b84aa93e7 0x1b440f08afc957b 0x2c6637686e90d42))) (q (q (w 0x4fc1b480ef0f71 0x22c4362807316a2 0x2cb442e87e7157a 0x12c1e34b1b835a) (w 0x171445483d907e2 0xda4253830b0c62 0xf3c458841f0842 0x1ee439a872308da)) (q (w 0x39c07789b50d4a 0x1bc039823101c2 0x1f9c58d813d0272 0x111423382cf10ba) (w 0x2c6e0d68b2d093a 0x18dc33c84930a9d 0xcf4101872d0c0a 0xdc417383970626))))) (q (q (q (q (w 0x2a5c58c87590ee6 0x27cc5968b1b1532 0xb2c2bc857d088a 0x22ac17681ad058e) (w 0x1d72396c85d0fce 0x27ce00c8023003e 0x1cb258cc421094d 0xdfa002c0050942)) (q (w 0x2bf455a44a181fa 0xc6c0e6828b046a 0x2a3c386870f0dca 0x17ac55b80fc8e5b) (w 0xd74281850b0e4a 0x1bb438187130ec2 0x1cb41bf8a8f0d3e 0x2ad61cd839d066e))) (q (q (w 0x2b8c10886e30e35 0x8d45a18afd165e 0xe7455a81cd0516 0x74c03b823a956b) (w 0xeb426b84b6956f 0x175c2ed88810b3e 0x13a459c857a9637 0x108c2a7857a963f)) (q (w 0x1d2c58f851307f2 0x1c1c384873f0e6e 0x2c525a9c35d0e06 0xe6c15782a714b2) (w 0xd645a585ea96ab 0xe9c1fd86bf0b3e 0x2c6c5aa8ab50742 0xcdc54784ff05da)))) (q (q (q (w 0x1c5a35fc39d0736 0x1c5409c8733163e 0x169c5a18ae30622 0x2a3c0e6828b046a) (w 0x1d9a38ac595156e 0x142c39887590802 0x1a7c37785030d36 0x1e458d871516a6)) (q (w 0x1afc545837506ee 0xcdc54784ff05da 0x1bfa200c39d0736 0x2bf410886db0942) (w 0x8d459785a10c56 0x1cb455881cd0516 0x14242838337151e 0x35431b44a18a02))) (q (q (w 0x127c5a886950272 0xd742cf8703094a 0x175c2ee825d0bb6 0xd3454782ed0942) (w 0x12862848ab7066e 0x1afe3d08ae10e89 0x1afc38ac6830ccd 0x125425683ad1682)) (q (w 0x1cc03c869501ce 0x2a5452c870300de 0xabc1bc82a706ba 0xbb455784a104b2) (w 0xcdc1a68a8f09fe 0x142455b839d0736 0x4e235fc0050802 0x8d42d38311094a))))))) (q (q (q (q (q (q (w 0x1c1c1ae81cd0516 0x16541988a330026 0x142435f830f1532 0xd3419b8ab70802) (w 0xbb41ce839b151e 0x1dba200c0050456 0x10ec1e346bf8216 0x2ab411d471787e2)) (q (w 0x6b4200472d827e 0x1d9e53a830a8803 0xe72519c1c51575 0x14ec2694a75869a) (w 0x7242d34a8b8222 0x39c4da8734952b 0x1cc03c8b3108da 0x10943534a9995de))) (q (q (w 0x1c141ae46a78842 0x99412e8733073a 0x1c1603c8a9908da 0xbb43828a750e59) (w 0x1cd42364705965a 0x12540398079136a 0x1c1407784ab027e 0x15f42bc84450d4e)) (q (w 0x1c165478b2d15de 0x28c2399c5450cf5 0x2afa518cb3b0842 0x8d42ce85a7054e) (w 0x2ac253ac337151e 0x11b42a783ff06f2 0x1c1c39f87371672 0x29d40e6835d0e06)))) (q (q (q (w 0x153e19b8445151e 0x164c36e869b0421 0x168c15386e9074e 0xe6c54782350b3a) (w 0x11b435d873a8e0f 0x11b235dc427011a 0x1b2c39b801307f6 0x57c06984f3028e)) (q (w 0xc2c07081390d76 0x153c1ac87070392 0x1cb403980791462 0xe741cd834d066e) (w 0x111455b8a8f05da 0x140afc57d0af2 0x195c33c44f38802 0x1aee2fa86648a9f))) (q (q (w 0x1438246cb86ce 0x312200c4f30802 0x1192279c0a508f6 0x29423d860b07be) (w 0x14cc3d043df8ace 0x6b420047078f02 0x1cb601183aa8803 0x190c45983771621)) (q (w 0x100400281ad0736 0x10063b98604800b 0x123456a8a530eb9 0x191c45447378362) (w 0x1600285d10b9e 0x1db430382c715c9 0x298422583cf0e3e 0x20fc2ca82031512))))) (q (q (q (q (w 0x17443208645111e 0xb2c376473b8cda 0x1744360473f858e 0x4fa360c2cb058e) (w 0x2bec5928233001e 0x3e16582c70ba2 0x424518c3690615 0x2d0c3da81c914eb)) (q (w 0x15140074a998a16 0x2ad2007c6c109d2 0x3c1cd837706f2 0x1f7c17688971532) (w 0x12742e8889110aa 0x2a661bc839a8d83 0x223c556c649107d 0x8b4319859312ce))) (q (q (w 0x2c2421085a70b3e 0x14fc0af82cf14f6 0x1b042bc857d088a 0x215424e873b1132) (w 0x57e002888d0ba2 0x2232360c3690e29 0x128239dc0050e76 0xe741cd837706f2)) (q (w 0x21543ef8507001e 0x2c12007c5d11122 0x15f435382cf088a 0x2a9400787050af2) (w 0x57c43c873b1132 0x22342e8889110aa 0x1a0c3654005800a 0x6400f8776801f)))) (q (q (q (w 0x120afc8930046 0x6c45744005835a 0x1234365ca930943 0x1c16167879f058a) (w 0x8e2387c70f06fd 0x1c143e0473b80f2 0x40c4eb8a648e0b 0x192c1988add11ee)) (q (w 0x299647b87f90a76 0x129a53dcb170d8d 0x192c44a4aaf8926 0x17cc3344ab59096) (w 0x14d429088529577 0x2b76325884a957f 0x2ca55ac0051569 0x2ce144805580aa))) (q (q (w 0x102a532c4d714c9 0x22fc3fb8507152e 0x1cc5984a9790da 0x2b8653c80ef00ee) (w 0x1e7c24686cb0f82 0x22fc3fb82c5059e 0x2994442839b152e 0xddc11585450a7e)) (q (w 0x13fc5658ade8d97 0x299626b8ac90af2 0x299444285090e09 0x15e41bb839b1196) (w 0x23344578ab50d96 0x1600288950c86 0x1b2e5758acb09a5 0x1812382c5930b45)))))) (q (q (q (q (q (w 0x112c2e24a658ee2 0x80c2c985cd1512 0x4441e484d2952f 0x2b7e1ec83f4956b) (w 0x2b8e239847f10a5 0x15e2002c1ad0009 0x25f435d4ae5888a 0xb1450846bb84f2)) (q (w 0x7c5194ae98bfe 0x151429f872495fb 0x151429f87289613 0x2a862498aa09637) (w 0x2b4e464802315a5 0x2c7e34583691275 0x2c96283846b0af9 0x2d06084810b0049))) (q (q (w 0x1cb61e983db0e59 0xfca5a5c2d70189 0x2d025a8c935078e 0xddc4734b418206) (w 0x1f424683f491cf 0xfd402083ec96a7 0x2d561e383ec8083 0xc1a5abc1030975)) (q (w 0x24c43d64a37946e 0x125acc4ff0a12 0x183c4d64b5b8c7a 0x17cc297866296bb) (w 0xb5c05180c496bf 0x4244e6830696c3 0x2d965ad889696c7 0x2d6c5b3c63f107d)))) (q (q (q (w 0xbfc25c4b69800a 0x2dae27086530cce 0x21e428489310f69 0x2db634584ff16d6) (w 0x7d41f684b50615 0x28442fa866108ba 0x1a2c47b8b6b0c52 0x1a6a508c47309c2)) (q (w 0x223c2e68a11058a 0x14cc31d815f0f6a 0x8ac5b5852f0a3a 0x1a2c446889110aa) (w 0x3fc52987768d37 0x6c456a81f51462 0x2b82508c5f5091a 0x28443da89e70a8a))) (q (q (w 0xb3c3c9848d0c52 0x22443ef822b058a 0x1a6c43c888d0d16 0x2d945b686391132) (w 0x2d6c0d68b69000a 0x18e444c83770736 0x2da45ad81ad000a 0x28dc58e8304800b)) (q (w 0xc94421469b8cca 0x2cac1cd4a119022 0x2c76577885095c3 0x15ea5adc4ef0c6d) (w 0x1741e74b35966a 0x2b96572857c96cb 0xc4a580cb0105a1 0xc5a5b4c375040e))))) (q (q (q (q (w 0x1ba43508a830412 0x110c2e04b6b8dda 0x2cd659a8b6d888e 0x3125b7c76b0c0d) (w 0xe725b8c0c70076 0xa1c0ee4b73859a 0xec407984b096eb 0x2de61de81f496ef)) (q (w 0x2725bdc4e10ca5 0xee06280c70076 0x28fa04ec1a713cd 0xafc0564a3f8abe) (w 0xf8a056c1930322 0x1a3c3314b7d88b6 0x2e0629d84c896ff 0x7d25c1c5ed0cc5))) (q (q (w 0x643ad4b858096 0x164c2f1859e970f 0x2e2e03583229713 0x2e1a5c6c21d0645) (w 0x2de25c3c023003e 0x1c4c1da4b79877e 0x17ec3344b8f8d2a 0x48c093875a9723)) (q (w 0x2e5607f875a9727 0x1d6a5cbcb79097d 0x12da5ccc10b0206 0x2e7626e8b9b877a) (w 0x2e5e18484dd172d 0x2e524e4c3651391 0x81c5464b95820a 0x2a3618c8315153a)))) (q (q (q (w 0x13642c7c4890b1d 0x13a427784aa973f 0xe941d189e29743 0x252409884cc9747) (w 0x2e961d083a50746 0xe945d3c0f50959 0xddc43a4ba98742 0x2eb60cf81389757)) (q (w 0x2ebe25b80490971 0x1eba5d8c203062d 0x68453c4bb3829a 0x3bc0d0813894f3) (w 0x2ede0768138976b 0x6b409c4bb98342 0x274e07789d29777 0x2eca5decba310a9))) (q (q (w 0x18f45de4bb38a12 0x150c04e4bbf9072 0x2f0e308867e9783 0x2f1624484d90b0d) (w 0x12dc06e80490219 0x21525e3c4f90972 0xefc25f4bc993c6 0x2ecc58e4bcb820e)) (q (w 0x135c5e44bb390a2 0x12e45e4c3a50746 0x41c5e48bc6979b 0x2f3406e8ac3073e) (w 0x1eba5d9c4f91766 0x41c17082f706ae 0x374561839f1042 0x99c3974bc781c2))))))))) (q (q (q (q (q (q (q (q (w 0xdd41bb837104fa 0x69c1cb82f5073a 0x101c43287d306ae 0x2eac1cb440785c2) (w 0x19a4331834d0d06 0x2f1e5e38bcc9757 0x172c43a864110c1 0xe841cb859f06ee)) (q (w 0x178c2f6885d074e 0x1a3c3338663069a 0x21c45d9885909f2 0x2f3e24585889767) (w 0x2f460a6819f0f5d 0x1a3c5e9c48f0b19 0x2ece5e88bb297ab 0x2f464288ba91041))) (q (q (w 0x2efc4368bb31071 0x2f5e2e885a29767 0x2f661d283a31309 0xe94573c33d15cd) (w 0xb8431b4bdb874e 0x2f7e1d383a517bb 0x2f861d283a30999 0x2f8e307855d0cfd)) (q (w 0x2f960118019073d 0x3e45f3c35705ed 0x2bba5f5c2e117d3 0x12ea5f6c85109fe) (w 0x7445eb4bef877a 0x2b025ebc3a70742 0x12ea5f8c3a70746 0x158433f4bf396f2)))) (q (q (q (w 0x183c2b5867e97eb 0x2fe6299866897ef 0x17cc5aac04116a9 0x2fee52a848909b2) (w 0x21525fec4890b11 0x9fc5a64bff89b2 0xe6c1cb85a517b6 0xfec1d383a10fa6)) (q (w 0x7a413c885d053e 0xc2c19881c903c6 0x1f5c1cb834d060e 0xfee41c864d10ce) (w 0xfec1bb864310e9 0x67c41c8ba310aa 0x5243d7814f07f7 0x23e43d7414f81ba))) (q (q (w 0x53c41082e10292 0x13745d7414f9072 0xcc2600c39f0a4a 0x300e183830b03ce) (w 0x38407787af06d2 0xe945d48821095a 0x3004428864d0742 0x30060a7839f10e2)) (q (w 0x127458e84ff0e29 0xe844e987af06d2 0x2ac2602cba91042 0xe5c5678bdb04fe) (w 0x21d41bb8bdb8736 0x2ea44e98c05180f 0x6b41d088650fa6 0x300e5618c02980b))))) (q (q (q (q (w 0x208447cc2e111f1 0x5540a983491806 0x3014428864d1766 0x53c1cf8c0110b2) (w 0x2f1a0a7c8711072 0x21440a787af0a66 0x21c46008859180a 0x3845dd414f9072)) (q (w 0x2f1e5d180049767 0xe52600cba910a1 0x1a344a94c0386ee 0x302607a88e2980b) (w 0x13fc29489a710b1 0x303607788e29817 0x1eba607c377072d 0x137c5344c119446))) (q (q (w 0x53c5df886c9827 0x12e421b84ba829f 0x305e3068622982b 0xe6a60cc1ad0af9) (w 0x1a443294c1b859e 0x307e1bb8678983b 0xe941d1811b09a1 0x30862ad885489a3)) (q (w 0x16aa611c3e109a5 0x6cc2c54c258bda 0xc52614c53b184f 0x30b61708c2b86ee) (w 0x194c33382ff14d1 0xbf42d54c2f8a4a 0x301460842fd8cca 0x30c629d85869823)))) (q (q (q (w 0x2142619c55f0b0d 0xc52608cc11185e 0xef42d44c2f8236 0x25de1018976986b) (w 0x2f9a61bc3770cf9 0x1a0c4384c3985c2 0x30f65d188389877 0x2b2261fc567003d)) (q (w 0x7c4388c4189ae 0x135c56d84fb0ace 0x30ec6034c4390ce 0x21943e98ba913a6) (w 0x301e41c81ad0742 0x21546038c4310a1 0x30fa603c14f187a 0xf6c62084d309f6))) (q (q (w 0x30fe1b78bc29877 0x7a621c56715b5 0x21442b384bd0872 0x198c41081651752) (w 0x219c43989310cce 0x199a622c4fb0a76 0x159c1a4801f1816 0x14ec27d8c4502a6)) (q (w 0x13ee0d6801b10ce 0x4a41f084d709a5 0x13e421e8537003e 0x15bc43386670cca) (w 0x10f626b8c3a87c3 0xdb421e810f07f5 0x13e40948663053a 0x1ebc1f0834902a6)))))) (q (q (q (q (q (w 0x13ec00a801b10ce 0x2efc4368c0710e2 0x2fb449843e1829e 0xfee4288ba91042) (w 0x14cc33381651799 0x20e460383e107f6 0x59641c8bbd10e2 0x2f6a1f0cc3d17fd)) (q (w 0xfee1bb88650fa6 0x246221ec68f10b1 0x67c1cb44fb8ab6 0x156c26c8ada9233) (w 0x21645d18855179b 0x53e41c814f02ca 0x16320b2c4830b11 0xadc30f4bdb8912))) (q (q (w 0x2ffe03c813e97db 0x1ebc3c68c0781de 0x302e0cd81b3036a 0x12e261dcb9d10a2) (w 0x17b44384af795ee 0x30ec40381e90b56 0x164434788709877 0x12fa622c489187b)) (q (w 0x30ec6224c47877a 0x6cc3d74c3b87c2 0xe841d284ad01de 0x1a7c19a8278988b) (w 0x188c36782d905aa 0xa1c2ff82ab03ba 0x167c2e085c50bc6 0x172c5f888070b46)))) (q (q (q (w 0x2e8c42a8adf10c2 0x1f4c43387d70746 0xe9c1d0800710ca 0x12e219ac48905da) (w 0x311442847d79586 0x122461e807f0fae 0xf8461d885d066a 0x191c42a43359072)) (q (w 0x2fc443089e30faf 0xe8c19a88070ba2 0x20e461d885d074a 0x2b7e2928870866b) (w 0x21825f8c4ff163a 0x2fc419a4c3b8c8e 0x219c00f8be4866b 0x2fc62af858897cb))) (q (q (w 0x162a5e8c33517a1 0x278c42a855b087a 0x149c2b783a50746 0x21c441c83e117a2) (w 0x116433f43e18366 0x15545f2443d88ae 0x23e43d74bd18abe 0x20e419a882107c2)) (q (w 0xf861ea83ec866b 0x308261ec433096d 0x1622268c53b09a2 0x21b2610c52b0366) (w 0x12ba622c3350d22 0x14ac42887af01de 0x31142c384ff0a46 0x20e41d083a509a2))))) (q (q (q (q (w 0x311608d8c2c89a3 0x18f442a8c1110e1 0x214407a84ae9823 0x13fc1d083a515be) (w 0x2f442c38c111042 0x20e419a886d09a2 0x122419a886d0d22 0xcd619a886d09c6)) (q (w 0xc1a257c1ad1811 0x24c06444d18ca2 0xda44954651890e 0x2f461b48a4a95bf) (w 0x13fc1b4871510e9 0x274c58e87af07f6 0x21c424e83a1035a 0x208419a88591072))) (q (q (w 0x11cc31343fb9752 0x20e45e488f6963b 0x21943e98b009823 0xfec60888509603) (w 0x3044548839e9823 0xfec428814f1586 0x2b0e2e58c3a9523 0x30460f4885d0b46)) (q (w 0x2efc43683a70742 0x2f245f74c3b8392 0x20e461d8807178e 0xfec428833510b2) (w 0x2f241ed83f29877 0x201c5e381ef16f2 0x21641fd88511072 0x1bc6088a91066a)))) (q (q (q (w 0x72461d80e1027e 0x2efc43683a70742 0x304619a8859035a 0x2f9427f853b09f9) (w 0x119c239857d0af6 0xf6c03f893507ea 0xcd442c814f1792 0x6b41fd88511072)) (q (w 0x53e548833510b2 0x53c403896b178d 0xcd442c88391822 0x20e45de83fb10a2) (w 0x2eac29987ae829f 0x216441c85ed080e 0xfec4288871066a 0xcd442c8bdf035a))) (q (q (w 0x24d641c814f1042 0x2eac2f18ac30b3d 0x21c420387af0a66 0xe9c1d0893510ba) (w 0x2f7c0d683fb10a2 0xcd442c8ba310aa 0x2efc436814f1042 0x25942be414f9072)) (q (w 0xef41f64335827e 0x18821fdc3d308e6 0x69c1cb44078c26 0x189249ac36f1073) (w 0x172c2cf443d887a 0xfda4b2c3a70742 0xd5c1cb4a918912 0x132432588549587))))))) (q (q (q (q (q (q (w 0x53c1d283a30cea 0x17b434186629757 0x2efe1558606977b 0x26145e3c64510e9) (w 0x2f260a783a50746 0x16225efc525096d 0x13fc3344be58a76 0x30ee5e488549823)) (q (w 0x30ec624c4dd10b1 0x53a61dcba910a2 0x19bc5e34c4b8c92 0xce45904bc7829e) (w 0x21943e98b23072e 0x2c860a7830f0022 0xb2c1cd8bab06fd 0x1bec18d870d0416))) (q (q (w 0x34590825b0dd6 0xaac0a7830f0022 0x12b426e8850801b 0x340d6812f10b2) (w 0x17042e28bc70c6e 0xe9c1d083a50746 0x150c6248850801b 0x19140708875095a)) (q (w 0x217419281e90612 0x342e785cb100e 0xe941d184cd0992 0x30ec41088550742) (w 0x1924430400d829e 0x360a7800d1643 0x216a5d5c325060d 0x192c0064bc7864a)))) (q (q (q (w 0x2041f7400d829e 0x10421c83c69877 0x11dc5ae4c4987da 0xc5a5aec689081a) (w 0x8c3b14c4d91d6 0x313e441801f0032 0x2734628c38313b9 0x314e16d82d704f2)) (q (w 0xc5c1b880cd12f5 0xc1262ac31316d2 0xf2c4de4c5783d2 0x183416a862098b3) (w 0xf8a62dc66b132a 0xfb41fb845d00c6 0x12425a83c698bb 0x10b4274840a98bf))) (q (q (w 0xdec1be86c698c3 0x319602581f298c7 0x319e2d585a9052a 0x82a634c68b1705) (w 0x31ae2e085c50556 0x298a636c3290ca5 0x4cc2bd4a6388ea 0x3a407d86a48267)) (q (w 0x31c608180de98df 0x9e250ac0db1429 0xe141c0897d1722 0x11c423e801e9723) (w 0x31d6475831498e7 0xd1c13c4c778236 0xa763338663053a 0x24523fac7f505ed))))) (q (q (q (q (w 0x13c439e49158a46 0xc5c02e84cc98f3 0x110c1e84c7b823e 0xddc2a1895c98fb) (w 0x320608d831698ff 0x1f9a641c54311a9 0x173c2e587c7178e 0x321e0938754990b)) (q (w 0x21a2126c2910499 0x135c47b4c898216 0x79c01e82529917 0xc9406d8321190e) (w 0xb1403782568643 0x1e940cf839d027e 0x3843f881bb139a 0x32361928305069a))) (q (q (w 0x84c19182b5049d 0x32361908325191a 0x84c647c3850645 0x86406e87549923) (w 0x9e41c083230696 0x11c18181e31922 0x1fc40dd8321191a 0x25f43fd4321864a)) (q (w 0x321a646c7f10376 0x84c1c283230246 0xc1c18481e7191a 0xfda190c321064a) (w 0xf240364c87891a 0x1e0a646c5c500de 0x1d161d683c90e8a 0x4440538c8d027d)))) (q (q (q (w 0x8740e181bf0272 0x40c3d28755033e 0x173c070810b0212 0xc843e3863f0fee) (w 0xb3c0378744843b 0x2a3c11b84ad0b8a 0x173c10e87db0922 0x1f1c0e181bd037e)) (q (w 0x18fc3fb80e10642 0x1d162f185a0843b 0x8743aac6490fd5 0xf3c38f876c843b) (w 0x17142e1844b0c0e 0x70c00581bf0cda 0x18fc3fb85cf04be 0xf1a005c3210f8e))) (q (q (w 0x12421c86930bda 0xfd41f884d709b2 0x1e0c24686230c4e 0xb3c03783c90bfe) (w 0x8dc2e285c3058a 0x70c0de81bf151e 0x18fc00587f70b9e 0x1fac3ef83210f8e)) (q (w 0x1fea005c21d0c92 0x2cbc3f3821d8bda 0x1e0c24686230bc6 0x170c16282cf0bfe) (w 0x70c0de81bf151e 0xc843e38c8504bf 0x1d5431f87f70016 0x1d562e787548017)))))) (q (q (q (q (q (w 0x12443f3cc11094d 0xc843aa87c6990b 0x132a3aac63f0fee 0x30442bc47f79222) (w 0x1a4c2a181ad12fa 0x2c3f881bb0fc6 0x188c30487ff0c52 0x8dc03c8783091a)) (q (w 0x2a3c16281bd037e 0x1f1c3aa825f0fd6 0x1fea005c63f0642 0x1234314800b0d1e) (w 0x1e43c18a8f058a 0x1d540de81bf046e 0x2b62005c3210f8e 0x1dc20ddc5e3043a))) (q (q (w 0x3f4302846d0e72 0x15ec2bc84230cee 0x2a10ec543035a 0xfda005c7550376) (w 0x192c3ef41bb89b2 0x6fc4b3400b8016 0x97e00587cf0382 0x1a72190c11b11a9)) (q (w 0x8ac198469d83de 0x1e0e26b8bee8eab 0x1f7c12f86430ffd 0x6fc00587cf1902) (w 0xd34334400b8382 0x97e29d867e837f 0x4fa3e3c4d909a5 0xef425e47cf833a)))) (q (q (q (w 0x1fc63078b1c8fd7 0x244600589ed0f95 0x19a24a3c34d128d 0x10ec1e38a8f8bda) (w 0x129c27f8179008a 0xbe2022c49d075a 0x2c3e581bd0382 0x2c76296866695b3)) (q (w 0xd5c33385330f49 0x38450f4c81869a 0x2c64087ca943f 0x32361698a2c9903) (w 0x18da649c4570b21 0x70424b8c958caa 0x108c28941c38386 0x32662a189a6992f))) (q (q (w 0x320264dc4dd14d1 0x1fec48887db0d1e 0x1f2c0e081bd05ea 0xe140cb4c818016) (w 0x1f8e64087e2993b 0x13742c84c819932 0x18b44c24c9f8912 0x1be4650c0fd0886)) (q (w 0x15ec64b84230e86 0x2b6407681c3035a 0x24443f787d30a86 0x1f8c640800b0f96) (w 0x1f4e233857a8387 0xd343d285330e29 0x1ffc17c82f501da 0x1f6c0de81c10386))))) (q (q (q (q (w 0x2c3e587fb1222 0x7060d6839c837b 0x18843148459052d 0x11664f687da8387) (w 0x1f8e2f984830c51 0x11623f7c5331571 0x1f2c0de87df09ae 0x24cc3fd41bd8016)) (q (w 0x2b6407080ed0f4a 0x1f6c00587cb037a 0x10dc62f400b9222 0x116626b8b9a837b) (w 0x21a23d2c4dd1045 0x172c53047cb864a 0x1f7e2e58a588fb7 0x30f23fdc5cb142d))) (q (q (w 0x1a0c5e847ff886a 0xfee26b83fa9047 0x2cba488c5d718c1 0x105c5ae49ed8b96) (w 0x29860d48c1a942f 0x1c12544c5cd1511 0x275c5cb4ad98b9a 0x2e5e3478bfa96bb)) (q (w 0x2d42353c4230d4d 0x22a25a8c3f30092 0x1e7a5e8c5cf0ba2 0x1e1a5fdc819010a) (w 0x1e6261ecb9500fa 0x21ba62fc7970b96 0x2492630c81900fe 0x141c2054c8183a2)))) (q (q (q (w 0x164c4cb4ca38a02 0x2c0758acc932f 0x2b7e2968ade959b 0xda4652c5330ccd) (w 0x2bf60118afc994f 0x25ea654c5cb132d 0xa8c19b80cd1652 0xc5c11a82f905ea)) (q (w 0x2c10182e11322 0x8d413f82f492f7 0x25ee10182e112f6 0xb844bd802905f1) (w 0x181a4bdc30f029e 0x76c17c4cab8eda 0x8140398236995b 0x2e3e0058b8e995f))) (q (q (w 0x32c62fa82db0c51 0x5e2659cad70cc5 0x24c265ac0430366 0x122c2c84cb78a42) (w 0x126408a84cc9973 0xb4458086f49977 0xce418946f58016 0x263c2e14b01866e)) (q (w 0x4ea4c7c2a50546 0x22b44f94cbd8236 0x17d41b3866a93e7 0x122426e8586997f) (w 0x4f40668b129983 0x132a661c00b027e 0x174440e4cc5822a 0x4541e58978998f)))))))) (q (q (q (q (q (q (q (w 0x25e600588d50992 0x332637f87510a99 0x332e08e82e9062d 0x782666c27d03c1) (w 0x46c6264ccf8d9e 0x167c14385ea99a3 0x33563188cd38b46 0x7c00c80230f09)) (q (w 0x324c2c54cd78f3a 0x336629686689927 0x336e241852b0b19 0x1ec266ec4d517bd) (w 0x13bc3934cdf81ea 0x1c9e0d48b7289df 0x2dce02f806309a5 0x19da61dc3bf1875))) (q (q (w 0x19e2670c6550a8e 0x1c8c1e848e591ca 0x151c2a486c699c7 0xb8c46c4ce58016) (w 0x121423c801899cf 0x15ec211857899d3 0x270600589c08847 0x2022226c00b0899)) (q (w 0x2c53f48098016 0x218e005886294ff 0x4a34ac00b0d29 0x2c34c40138016) (w 0x29de0058a768d33 0x26d2352c00b0d49 0x2c35049b58016 0x1bb600586ec8d43)))) (q (q (q (w 0x1ba2377c00b0ddd 0x2c34f46e98016 0x1b9600586e48d3f 0x2cc2133c00b04cd) (w 0x2c3624b318016 0x29ee0058a7a8d8b 0x2c8a363c00b0d8d 0x2c39f4b238016)) (q (w 0x2ac60058ab08e7f 0x2aca5a3c00b168d 0x2c5894ab38016 0x2d360058b4c9627) (w 0x2daa541c00b1505 0x2c5464b6b8016 0x31560058c54951b 0x1fd2631c00b18c5))) (q (q (w 0x2c63747f58016 0x31be00f875a8017 0x33ae35086e10419 0x33b642185cb1089) (w 0x325c677c7010e91 0x33ce4b5888c99e3 0x1b1a67ac6a10dd9 0x203267bcb05059a)) (q (w 0x188a67cc88d03a2 0x10ac2f54cfb852e 0x7442c989970b42 0xa64147862299fb) (w 0x1ec34a86a899ff 0x77c35086d48d53 0x340e31c884e9a03 0x1b741054d058c7e))))) (q (q (q (q (w 0x152433e4d078dd2 0x14f428085789a13 0x18e431d88bc9a17 0x6400f877c9a1b) (w 0x187a687c8a10046 0x102a688c5f308fe 0xdc439f4d138d4a 0x170a68ac397073a)) (q (w 0x18a268bc3170c66 0xfc1274d198bda 0x71c4e24d1b84aa 0xd468049c58b92) (w 0xdb268ec2f505ee 0x1c3a68fc26904e2 0xc94182470f84ce 0x150429e87289a43))) (q (q (w 0x349615286049a47 0xefc25f803d07dd 0x32261928c889a4f 0x30ba694c10b0979) (w 0x19ac4624c2f85c2 0x30d2695c5df09fe 0x1c7c1e84d2d8bbe 0x80c4c84d2f8e52)) (q (w 0x26de0e889b69a63 0x3342699c0f50275 0x80c11c4d358406 0x34e633a83189a6f) (w 0x338a69dc3c90b91 0x2fe43df4ce38d4a 0x31942d44d3d918a 0x177c1368c658b56)))) (q (q (q (w 0x350608e84ca9a7f 0x23126a1c4ff0af9 0x3516247861f0d1e 0x9b416f85df0bc2) (w 0xde410e4d4784e6 0x150c4c2862d11ae 0x23241ec83c91126 0x351c45080af0b66)) (q (w 0x2be139826d05be 0x65c0cc81b102a5 0x6c033806502a7 0x191c1c582230ada) (w 0x17842e486410c92 0x351c20d841704ee 0xe2e139826d05be 0x12602480dd0755))) (q (q (w 0xe2a6a3c1ad1311 0x344a057c641015e 0x245c2d5438b888a 0x177c13b8273115a) (w 0x35260d6839a922f 0x23243248d471091 0x351e32088a1058a 0x2324601834d0609)) (q (w 0xb14120823d0c82 0x2aa44f140af815e 0x224c1bb8aa98236 0x190432383c91192) (w 0x2be2f080af0b92 0x352e4628cd90f7d 0x177c1ca834d06ae 0x19044644d4d858a)))))) (q (q (q (q (q (w 0x35344184d4f86ee 0x2be6a78d47015e 0x2be05786491091 0x6bc6a3c2dd0f39) (w 0xb740d4879c9a9b 0xddc6a8c39b1a9f 0x6a41cd4d53858a 0xe726a3cd47058a)) (q (w 0x35561628d4f9a9e 0x19a445084ff1931 0xd5c3df88c519b2 0x270a66cc34d0bbe) (w 0xc94183832301c2 0xd341c78cd91062 0x224c6a3836f1aaa 0x270e6a988490c96))) (q (q (w 0x38418382450615 0xd341c7811b0272 0x291e52384bc848b 0x224c16282451a9d) (w 0x232432288490c86 0x9161628d511386 0x177c1a683571a79 0x18dc278872e99b3)) (q (w 0x8244da84990996 0x1ba42c98867062e 0x315269ec5d504ce 0x76c69e811f0622) (w 0xbd417b837103ae 0xb1443385d5072a 0x2bc45b82e116d2 0xdc07489b48623)))) (q (q (q (w 0x13fc63d88ef094e 0x231444186690922 0xd541a78cd90dd2 0x177c2ea8311069a) (w 0x22dc1708b6910ce 0x32144414311815e 0xbd41a68cd9118a 0x16ac2d481c9075a)) (q (w 0x20c41708311115a 0x19144498849048a 0x177c4e188c90c86 0x22dc0d68b34848b) (w 0x219c35b4311815e 0x1a3c45049c38926 0x10b433589c30622 0xbcc25684b109fe))) (q (q (w 0x172c2ef85a30b3e 0xd3405788b70b26 0x336444188c506aa 0x1e7423389868623) (w 0x177c2f082dd0c3e 0x321626383189387 0xa2c2d04d3d8fb6 0x190c4644d478506)) (q (w 0xd34690884906ee 0x353e162839d0736 0x35462e58d2d1159 0x1b1a6a9c1ad11b9) (w 0xd543774d55855e 0xb141cd4d57869e 0x356e34588c49ab3 0x187a6aec68b0ca5))))) (q (q (q (q (w 0x177c2f0848d1ab6 0x914139826d05be 0x80c59389669abf 0x35863528722964f) (w 0x177c20885ab078d 0x17846a288a09ac7 0x9cc13682df0bbe 0x126453f4d45848a)) (q (w 0x219c2ea89850fb6 0x49c63f88489acb 0x1f4050806d0222 0x296430186e89acf) (w 0x1c440658a7f136a 0x35941e48d67079a 0x164c2d181cd03a6 0x175469683bf115a))) (q (q (w 0x9cc13682df10ce 0x205c2e78543162e 0x230412280af116e 0x35961d68d451abe) (w 0x2c02283691061 0x1efc0708ca30362 0x2f044a484a7079a 0x220c24889bd18b2)) (q (w 0x219c2ea83ad1aca 0xb7c246861f0d26 0x17842ef827304da 0x2bc45b866d0ade) (w 0x1166a28d5f048a 0x1c4464c8a1512fd 0x2f405f808109ca 0x12341f88d6707da)))) (q (q (q (w 0x15b4139826d05be 0x15bc20d84170cda 0x1146a28d5f048a 0xdbc0a940459126) (w 0x6c05088d7017b 0xf241f18069130a 0x224c2b68543008a 0xb7c20d841704ee)) (q (w 0x914336827304da 0x1166a2856f015e 0xddc034c64b1091 0xb1402281ad0736) (w 0x47c51c40459a8a 0xa0c1ce40bf879a 0x187c34188c482a7 0x23242ef85e1091a))) (q (q (w 0x9b412282df008a 0x1b44374404584e6 0x34f469a424583ba 0xddc6ac47118406) (w 0x25fe29d89de8f7f 0x22824dec2030631 0x293250ac4d9035a 0x277a51cc5df069a)) (q (w 0x80c1bb8b27190a 0x1841218226949b 0x316632582248487 0x1142ef823d0b55) (w 0x123412183f4990b 0x89c035826d05be 0x3516057804504e6 0x15b40d680bd0735))))))) (q (q (q (q (q (q (w 0x19b46a284dd1142 0xb1420d841704ee 0x19c00d826d05be 0x11462c822700ca) (w 0x2322032c0af04e6 0x11411280650c8a 0x20c2032c273015e 0xd3466c8067860a)) (q (w 0x90416281ad073a 0x2f60228065047a 0x2284112c4dd14cd 0x22b43ed83c9017a) (w 0x90c0fd8065190a 0x2bc45b8273008a 0x2f611e85b080cb 0x8f405e83c11ac5))) (q (q (w 0x173c2e58817115a 0x11405788b70bbe 0xd346a540bd80ca 0xb142ef839d10be) (w 0x9dc1a6806684ef 0x8f412082c5073a 0x11416e879d0352 0x165c1e383f080cf)) (q (w 0x90c247806b00ca 0x54136841105be 0x1141398067044e 0x358c2d8406b815e) (w 0x1942ef806b115a 0x2bc1398227002a 0x7ec40b82350392 0x2f403382c5008a)))) (q (q (q (w 0x25d42d540679142 0xb142ef8917102e 0x1ae2cb804503f6 0x1ae0358c851a7d) (w 0x1ac2e78c85102d 0x22b2035c0af116e 0x270a05ec06b0622 0xfc4033861d1a56)) (q (w 0xd3405e826d875a 0x1f6c1e482730486 0x7ec05788b7115a 0xe7205ec06b008a) (w 0x19c16280bd1a9a 0x7ec162899f102e 0x1ac45685cb008a 0x19a05ec0af116e))) (q (q (w 0x90c1364277835a 0x22b43ed83c904e6 0x7ec05788b700d6 0x28546a7426d808a) (w 0x2d4413689491126 0x19444182730486 0x1ac45687db0792 0x3840fd80af116e)) (q (w 0x8f405e8831061a 0xe7205ec0450482 0xb1405e834d04ee 0x181c33a8578817b) (w 0xcdc37787731946 0x6b41ce839b055e 0x2f440b8235039a 0x220c16288670baa))))) (q (q (q (q (w 0x1f6c52c844b00ca 0x1ac45680670b96 0x1140fd80af116e 0x18e460188c8808b) (w 0xb1431f8a391092 0x2302032c0451182 0x11603280451ab6 0x1962ef85e10c42)) (q (w 0xbd2033c8c50d16 0x150c2bb406b83a2 0x3c40728b6a815f 0x8f654186e8817b) (w 0x9062d18b750b3d 0x1622121c2e70625 0x9b6293855b09aa 0x8ea139c6a10e7d))) (q (q (w 0x31aa13bc1cd0596 0x164c3fd84c70236 0xc460918a0e861b 0x104608a80e70275) (w 0x74e0e983b10b45 0x105e10283cd0fb5 0x188a20dc5490815 0x15b602285df0bc2)) (q (w 0x15c017842f168d 0x2e405d8239027e 0x13a42a282cf00f2 0x12342be857b0f3a) (w 0x219c2ea856d08ce 0x6b434188c9102e 0x15e462868f1142 0x119c323893d1125)))) (q (q (q (w 0x15c2e78623116e 0x205c02285df0bc2 0x22840d686831192 0x19c46088c50d1e) (w 0x1fec48b405780ca 0x3d40798831168e 0x19c46088670baa 0x38455c88830a0e)) (q (w 0x22dc27f813d027e 0x44c03440658c8e 0x2c6c5a389b50272 0x151427488670baa) (w 0x22b2034c5431126 0x10b44418d2d167e 0x1c403485070852 0x191c45b806500ea))) (q (q (w 0x13a42a285431126 0x12342be857b0f3a 0x177c2f0862308ce 0x6b434188c9008a) (w 0x1a6462868f1142 0x29dc00589830959 0x220c41885071946 0x22dc2e58d51122e)) (q (w 0x191c3ce807500e2 0x219c2ea848d00ca 0x11431180671182 0x150c44985df0bc2) (w 0x15f42bd84e90a8a 0x6b4034862308ce 0x1a0c34788c91142 0x231402285df0bc2)))))) (q (q (q (q (q (w 0x177c2f080570c42 0xdcc2a74045808a 0x19626c8a1c80af 0x4fc033c0770d41) (w 0x2e626e8bce80d3 0x10be37482011369 0x15b646a812f11dd 0x175608a81190d49)) (q (w 0x1a922efc36f0cfd 0x4fc08a8119005a 0x187626e85888bc3 0x46c02980511401) (w 0x5161a081448f3b 0x1ea40bc6e50db5 0x205c10648318e4e 0xde41b986ec902f))) (q (q (w 0x219e3fd89f69093 0x82a441c44b0815 0x7ec18c48938dc6 0x22b613e82f49143) (w 0x18ac2e148b79a3a 0x97e1b7825e9183 0x170a05fc209017d 0xbd2462c2a7055e)) (q (w 0xb841ca8991045a 0x245e23383ee9193 0x7442c9897b046d 0x25d60d78c1a927b) (w 0x4ea4bdc1f904a1 0x8e24e1c0730232 0xf44500c05300ba 0x28761ac8848942b)))) (q (q (q (w 0xe041a54a39873a 0x1d6c4e682790292 0x1143e480a10146 0x2dd66b08c7c96a3) (w 0xa9c19b82830dd9 0xe7411c823b0d42 0x4bc09881190736 0x4d40a981e098b3)) (q (w 0x13320a9c239046a 0x32162ea86a5079a 0x102c1da84e9155d 0x13c4fb4aaf8e36) (w 0x81610283cd0472 0x1bf419f83390729 0x129c488859e99b3 0x11242788729075e))) (q (q (w 0x124462c88d5099a 0x18dc2ee80e701e6 0x321435089b519b2 0x81407380f30922) (w 0xcdc55842058b26 0x9dc0ff839b073a 0x2f845d287db025e 0x3bc10283a310ca)) (q (w 0x2e963478952840b 0xcdc6a3870906b9 0x1fec1cd839d0d42 0x22ea695c593025e) (w 0x34b644e87bb12a6 0x2c1e1d78b07094d 0x1eb469fc6450f89 0x352e32288a69a8b))))) (q (q (q (q (w 0x177413286eb0c6d 0x210c32288b284cb 0x1f6c22586068dd7 0x2c344f6822d14b2) (w 0x353659587690ee6 0x13fc2f183690cd5 0x2bbc4b287af10e2 0x102c2a38b1692cb)) (q (w 0x29642ec86010dda 0x353458689ed045a 0xb2c64286a10ed2 0x2592586c417058e) (w 0x2c3442c88710d1e 0x2c1c07380f301de 0x170a4b2c4910b26 0xc5c1bb86330c0e))) (q (q (w 0x321410187730632 0x13b431b4d4d8236 0x1d3466c85111a9f 0x29626a8cc850d42) (w 0x35662ec859d045e 0x112428887430df2 0x104446a84cd1742 0xe841768d51022a)) (q (w 0x12b41d884ab0852 0x354620b85930922 0x2cce4bc83cb1665 0x175400982650816) (w 0x67c2828139022a 0xbb42c984171aa2 0xec425584290742 0x29c26a8c491095a)))) (q (q (w 0x32dc5ed893b0abe 0x1140d9868f06d2 0x2e1a538c4ff1176 0x32dc5ed893b0abe) (w 0x1140d9868f06d2 0x219e1e68866970f 0x206a6adc1a900f5 0x12ac6afc4ff170e)) (q (w 0x2bec4f64d618922 0x13341198ba10892 0x2c3408a841111aa 0xec425584290742) (w 0x208c491095a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(5,15089819494550180372486),(6,14563614787),(7,140204712566957),(9,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(29,515044718053547161499015979150),(32,118761216065669),(33,125355601207437),(34,235),(36,7342691439533838475398),(42,14508290530588405591506951),(43,8523726907),(50,1013430876867526816),(51,14942159959821339664390),(52,122406174390864111850373126),(53,454896551270432809),(78,53332622876701),(86,67102983767830900373586054),(87,572010485164728400),(89,151043193563002863555249766407),(92,8302034753247149031569),(94,17614360195764928077464284904494039061),(95,468430991934283783),(126,572024229395554336),(153,436900846270341129),(162,1270064577169817627),(167,1491011),(169,5922721126019523290834496206839812),(175,981902380337037398),(178,8302034753247350726816),(221,1013428127618597000),(222,125359158239381),(223,139104060407869),(224,6510051376),(225,9445877009802451091630),(233,3837377684775725506565),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599370608644),(246,828761848849604741),(249,810742502202318980),(250,1026915284316102788),(251,1026919682362613892),(252,1026919682631049348),(258,164713947643017699583951526304541539901461),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144912192706764806),(264,10847144912193109417990),(270,38387896237738955572101136),(273,819750800968704134),(274,123709353934984),(275,1035923583082487942),(276,1035927981531652230),(286,262463237744594295481530769412),(288,722988418740655753939327975428),(289,34088820334630),(290,262460819671553603842240454660),(294,57128534157826009028919432),(303,1153061708312076351),(306,120896530006092538398015506),(307,1806001728584532012),(309,8412562077158187901096),(310,8302003224201131196573),(313,262463237744567271133242507268),(314,69824827482127),(315,468429889603969032),(329,1153060604975915181),(331,1144045712428351662),(334,77380587561800836117282978),(340,30239925592079),(348,1035932930072174726),(373,14351828127814722674706),(382,9445872506202756686005),(390,5963328036398969960842355181682711),(392,117110270566547),(397,3285287),(400,51682885673015),(410,7969876198701979140116),(453,2150170653798360943369593620054020),(463,80273342496835),(468,887298196832829572),(469,896305396087570564),(473,1459212463857246212),(474,1459221259950268420),(483,1026937276964839556),(487,1468220762757849094),(488,1468229558850871302),(495,127008023109777),(496,1040450275138724036),(497,1035945575865442438),(509,125908511531215),(512,1837529677708247086),(515,1153051260871901359),(517,15053020595190753755202),(519,923326993851793540),(520,2454429084703589969634287115640852),(521,932334193106534532),(523,4464575992130506661895),(524,986377388634980484),(525,1010197459362780703868869771330),(526,119860593524899),(529,53332622811168),(535,17613609726801645310645872814238875652),(542,77380661366800326631866544),(550,314470321470415540720478142508),(553,968383332164452484),(556,125908847091925),(589,14351972260597132320786),(592,74961075454361527884324984),(596,414379000178704404),(599,436896998315450421),(616,1121515616844816532),(631,14757823148216879308818),(633,932341890627543180),(637,1013428677843796103),(679,69826370846779),(694,423388948346871841),(711,1153045214564909216),(714,30239321489415),(718,58830852235300),(746,1842020080779714564),(751,1153061708313116735),(752,123615875099849318895640596),(755,200118431940684),(756,200118431940652),(757,200118431744044),(766,1135037413527748780),(770,1648378493358686254),(771,1648386740299874350),(778,123709488226454),(782,8302034753247149424800),(808,7563957791726800871560),(812,1819523526945357882),(835,17249017982),(842,1751936540138848260),(843,6509740040),(844,1769950938648330244),(845,77380587534761645697310888),(846,139103590326445),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,468429892288651341),(852,19948751844240868136501252),(854,3252489),(855,3285257),(856,3318025),(857,3350793),(859,4021795574921199894572),(861,77380587561782143748522146),(862,3350799),(863,9298118379386046660742),(864,1148557007965823133),(865,14429438059),(866,25994340335139282386731012),(867,262470492037476332793191841836),(869,74961370777932934717407352),(870,3350811),(872,3252517),(873,3285285),(875,3350821),(876,3186983),(878,3252519),(879,1148557009912430812),(881,3350823),(882,1769972931565568044),(883,14646976032994075500562),(884,1783483730447679532),(885,125352782102582),(886,1819512527466643500),(887,1842030525603495980),(890,1176501089039917271056484411686916),(892,14352044320389790793794),(893,14499402080404399087634),(894,14905230450026009223186),(895,14499618272979467206722),(896,14794766178158820032578),(898,468430992873914404),(899,995412625301143568),(901,3350845),(903,38085074311363111413989420),(904,36573806527533111983923241),(906,140204712886460),(907,68916594074378699415814276),(908,3318085),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(918,70730204196258027511496836),(919,1801509128435875898),(921,572024229395554366),(923,8412508017467434606692),(924,3318097),(925,468400752277372945),(926,1837537925454839866),(927,1819512527466668073),(928,3219805),(930,1067410293070250020),(933,3318109),(935,3318111),(938,136351858475049),(939,80273342496875),(941,756685010740740136),(942,1026900988382969956),(945,954843394345042004),(947,564567155771003225575670390932),(951,138548264091780),(954,1143994578694602878),(955,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,1008886589873487968),(959,810728206269186100),(961,125908511531156),(962,657604719426961424),(967,54429382639636),(974,47832446869511),(978,125909182619784),(984,3984965149811403989012),(991,97315302334496),(995,1013431976379072662),(997,824258248953725061),(999,15944260919304),(1001,114905475432480),(1002,3984965149812410720297),(1003,15502852163),(1004,3837377668281373466665),(1005,544992186539229222),(1007,544996034964398118),(1009,1153060607928934576),(1011,9335115454168890490948),(1013,125908847075476),(1015,1139528917520195732),(1016,140754602811568),(1018,2150098844208105591415719610859524),(1019,572017632124526614),(1021,544992186538844167),(1023,118761551700173),(1028,2150098844208105591415721020260358),(1035,262474118076930293647676858374),(1041,1148557008569802909),(1048,79791317906538344745058308),(1052,53330475188253),(1053,8412544059460069523593),(1060,1819524075560099884),(1065,1117012568181407864),(1067,1031448024222597253),(1069,1031425481885687956),(1071,29140279623709),(1073,17282012711237326575327518455906025508),(1075,4464575992130507022343),(1076,828761848581095557),(1077,9445746397716005191887),(1079,1116972980930379896),(1081,121502545199136),(1083,120960574455877),(1089,123314529255307582965866562),(1097,15089679871965743341574),(1104,91813382119446),(1110,270245118056210477),(1115,2028404386586195586889184733970438),(1120,554003234286264358),(1122,468430992672546863),(1124,279256165937225769),(1128,463924093772251215),(1129,6936804533563372576901),(1130,51682885672982),(1131,69825297276990),(1132,46733271146546),(1133,46733271162933),(1134,46732801212438),(1135,69825297104947),(1136,1416241616446957777358985134688689933623803908),(1137,47832447057940),(1138,572017629976780822),(1139,69825297047574),(1140,1013432525396541492),(1141,51682885394454),(1142,34088551882774),(1143,50583374045204),(1144,846776247090577545),(1145,1144045712428294318),(1146,118761551200389),(1147,118761551470725),(1148,3691421725),(1149,5570469917),(1150,130304208306228),(1151,130306355789908),(1152,495453140528439366),(1153,977380083239649332),(1154,51682885673030),(1155,12950091770787864870978),(1156,7932847631706153353351),(1157,1148519072331514006),(1158,16980418756),(1159,16980418773),(1160,15053034108739421585474),(1161,29319587216278420849852428),(1162,123709555384525),(1163,972886384317628497),(1164,4161241117),(1165,69827176415287),(1166,1153058408301502633),(1167,1148557008301686972),(1168,8412724170455587283040),(1169,990910679573176468),(1170,30240126828564),(1171,139654687866966),(1172,16711139414),(1173,1153060608197492924),(1174,959370087072440467),(1175,69825297080375),(1176,1153060607593193629),(1177,1139529467276009620),(1178,105009870503965),(1179,1053947328648847525),(1180,1153060607593390268),(1181,1153060606586618013),(1182,262474724200294771623815618598),(1183,1139511872942481556),(1184,7010591510958125162646),(1185,1031427680908943508),(1186,101166412488840),(1187,1153060607592603709),(1188,47834460618772),(1189,69825498669118),(1190,1153060608801546448),(1191,77380587521269540660576461),(1192,46733808001044),(1193,1153060607928737949),(1194,16711950520),(1195,1153052360450875589),(1196,633896030576569881606447734944),(1197,1153060606787821737),(1198,572008835561537558),(1199,32989040254996),(1200,454896551270359060),(1201,972894631258988692),(1202,246384540333821339356846510280969287966741),(1203,69822679760934),(1204,9371954918370892693659),(1205,15369674916),(1206,118761014722696),(1207,118761551667336),(1208,45633759518740),(1209,274854729019115366590001463342),(1210,53330475032593),(1211,4685936918815998140457),(1212,144296839291692997547935750815164783443972),(1213,564555066070044689668406050948),(1214,9335106447525834768546),(1215,1004372540053184550),(1216,32989040255012),(1217,262473514794756239832709087236),(1218,572010484829143110),(1219,53332488618001),(1220,69822679744544),(1221,139102919516317),(1222,139103590523076),(1223,3837386668333064380454),(1224,34088551882790),(1225,62871706505693199774892168),(1226,9335106447525364908189),(1227,3837386693623106936873),(1228,15839567941),(1229,1062975412315529298),(1230,846777897163399315),(1231,3837377660034230853670),(1232,1139511872942481541),(1233,69822679785510),(1234,54431530385428),(1235,6510329948),(1236,50583239802933),(1237,140753461969069),(1238,77380550686334786272362700),(1239,572010484829044791),(1240,98966516178965),(1241,114905475416096),(1242,1787965337157812228),(1243,3726656680787848798228),(1244,6509723656),(1245,8191210155471317213334),(1246,463904850170945558),(1247,22542136033297),(1248,38387896255756103330676780),(1249,47831507435527),(1250,71939720383737310022566057),(1251,46732935602212),(1252,1031425481885720733),(1253,67623992074260),(1254,8633927506343123763357),(1255,122060556427421),(1256,140202498285725),(1257,53332018757661),(1258,3837107435808439205893),(1259,101167217877140),(1260,46732801359908),(1261,6510329936),(1262,104466222637213),(1263,572008833883758630),(1264,436895898602676292),(1265,47834259308599),(1266,436895898602283028),(1267,436900846605959197),(1268,47834460635191),(1269,50583239802909),(1270,544994935452770340),(1271,122602056810528),(1272,108308070047826),(1273,1026940575633997924),(1274,9999482902),(1275,47834460635158),(1276,6715317457704702353462),(1277,1067457027616506011),(1278,30240126844950),(1279,9194176534),(1280,468413397130878983),(1281,572010485164728352),(1282,29139205685253),(1283,47833453879334),(1284,572010484829044787),(1285,7674624745369370738828),(1286,9371909852130196578344),(1287,117108525678739),(1288,8412548563055132721192),(1289,8117553784115428565140),(1290,98531291680769657035685929),(1291,1148556458747240655),(1292,32988100558865),(1293,454910295635566633),(1294,14905541226988338389021),(1295,990910679572062229),(1296,47832447033364),(1297,47834460512285),(1298,486445941139071012),(1299,118211795779732),(1300,4058752127208035762198),(1301,819740899793092629),(1302,7674638264415596716168),(1303,1013428126947508360),(1304,1139510222534189204),(1305,108312969494662),(1306,74960337620640570996211832),(1307,103366442524805),(1308,122106193731488467210469405),(1309,9445746396616225038496),(1310,9445872500154570481824),(1311,1153045214162182304),(1312,9445746394417134698656),(1313,9445746394417134690464),(1314,896273507364388902),(1315,66498779058369931112103972),(1316,846777897163235461),(1317,140754468774076),(1318,4685941425714160394281),(1319,140753462108336),(1320,8191210148874247389329),(1321,936845490254913671),(1322,140753327890608),(1323,1031425481885515909),(1324,495453140528439334),(1325,828762946816958503),(1326,8191183131675536392342),(1327,66497856797758229383905413),(1328,4161085457),(1329,1071978770998018193),(1330,1819515279198765102),(1331,123709555261576),(1332,1139534415280119956),(1333,1876173),(1334,140754200305848),(1335,1040455223477338247),(1336,8486515683338891346013),(1337,1747442840008957956),(1338,1139527815861141661),(1339,262468981064678267941168398340),(1340,53332018438152),(1341,2576128491365168170659189658861612),(1342,382843355748802580),(1343,2150190453584585897409895756611588),(1344,752191854459879465),(1345,1787965339640979460),(1346,64079746868077093224218708),(1347,17594132267013),(1348,495452590638030889),(1349,972895730300346391),(1350,2150190453584733520903729460592644),(1351,139103590645948),(1352,123709555245192),(1353,118209647976595),(1354,743153319124181060),(1355,463926292258414633),(1356,69822209974304),(1357,34088551628819),(1358,4161200147),(1359,10805764116),(1360,53332421550148),(1361,572010485097168925),(1362,572010485097603104),(1363,1153060605445120093),(1364,47833453936695),(1365,103366240927781),(1366,127007955009590),(1367,8275485591804860788177345702281220),(1368,32038784983802034472189980),(1369,207993875794555023565875363844),(1370,999917878961037335),(1371,468429889805295621),(1372,120960709206164),(1373,139102986543292),(1374,50583239319571),(1375,9335169515514481582200),(1376,3837386691973973729321),(1377,34088417493021),(1378,990910679572979869),(1379,1153060608734240956),(1380,139102718173389),(1381,1117015317564457080),(1382,1823994134915096582),(1383,69822679752751),(1384,247725470047715335),(1385,1144034165945630846),(1386,7674638256169058181253),(1387,121501739794452),(1388,463926291520102436),(1389,122060287959175),(1390,136353871233078),(1391,9445872502354197520541),(1392,3837386693622704234528),(1393,136354073288824),(1394,53332488609824),(1395,441397847553171511),(1396,1139547608881946673),(1397,1117010915222388856),(1398,69827176046639),(1399,6174711875),(1400,69825296998447),(1401,16913195062),(1402,8523702334),(1403,990910679571759112),(1404,68916630846242718391238756),(1405,4021795574921199894577),(1406,8634058124478226407589),(1407,110621398422651286210592814),(1408,33539064520742),(1409,3984965149810598518789),(1410,32039854998555396720312336),(1411,3837377684775725842509),(1412,122408425186410819356295234),(1413,30239858483222),(1414,1349336659091600994990825020841883510750986244),(1415,1824002384541089808),(1416,125358754791478),(1417,3099395315889445421062),(1418,14429241398),(1419,8523595835),(1420,414377900465856589),(1421,119688342092277903713206338),(1422,1153060607928795293),(1423,1139547608681193629),(1424,12281757763),(1425,262462330902642123870004674578),(1426,436895898266763281),(1427,4685941425713019543593),(1428,468430992672219143),(1429,468430992873758767),(1430,46731995906053),(1431,486445941273698340),(1432,262473817100029646078455365636),(1433,9683608126280175465510075628634245606595627106308),(1434,3837386691975785865248),(1435,1837514832556367876),(1436,184724061036560),(1437,1459212464192790532),(1438,1153061707843240112),(1439,486445941273698372),(1440,959366236432547868),(1441,468429892825489444),(1442,12684083232),(1443,2150165702038093121384051967574020),(1444,4021809092317285990449),(1445,7674633752568625479820),(1446,4021732513529488326700),(1447,8523702366),(1448,3712129143752486051824547077849128),(1449,118760544542855),(1450,8412688191693260423366),(1451,972894630655205523),(1452,633901771387635373739038384182),(1453,549493036985049138),(1454,68010194880083211127685268),(1455,140754468643021),(1456,936844940499099788),(1457,70730019589193055906054301),(1458,1468220762757849127),(1459,136903559659574),(1460,56628540227631),(1461,17614360195764928077450771906454241284),(1462,468430992672694351),(1463,1765480330611507246),(1464,7674638256168252850309),(1465,999917878961578119),(1466,30830597092504843537399812),(1467,55531511914501),(1468,959375034069352613),(1469,140754200207544),(1470,1035950524204638342),(1471,139104060448988),(1472,122601385640006),(1473,140754468774108),(1474,1026929028479910053),(1475,76472860116349899697791016),(1476,1067410293204492356),(1477,7342659926432953843847),(1478,7010591510958125006983),(1479,30225949706249592599789572),(1480,626468390488449557598316175522),(1481,824251100920053800),(1482,6678478045741919027240),(1483,76472970819351034742751408),(1484,7859128219301800099880),(1485,125908847100117),(1486,125909182677205),(1487,1153045214564901024),(1488,52232909922324),(1489,5839020087),(1490,139103321890973),(1491,46734747664437),(1492,5704802357),(1493,846777347407683732),(1494,1946337300),(1495,120960776315013),(1496,463901001544704022),(1497,10000015382),(1498,53332018438166),(1499,29139205857302),(1500,53329870954518),(1501,6509740052),(1502,140204712960220),(1503,1648386740299874343),(1504,572010484829167645),(1505,1153061707239112879),(1506,1153045214564942039),(1507,1031424932129874068),(1508,6510272579),(1509,990910679572783237),(1510,15101255815),(1511,8302034753247350358161),(1512,1035953266741813289),(1513,9445746397716004733073),(1514,9335065933273747423377),(1515,544991084745760809),(1516,69825498636355),(1517,1153045214564941984),(1518,549493036112338997),(1519,1139534415280120004),(1520,5839020054),(1521,1153061707440578750),(1522,8302025743848535490655),(1523,29140413816852),(1524,46732801359901),(1525,46732935602205),(1526,1153051260939018415),(1527,125908578640020),(1528,8302025743848535875744),(1529,7969952801132431843476),(1530,1153061708313141438),(1531,140754602811582),(1532,1139540462392541341),(1533,1116968032187777040),(1534,1013431976714764448),(1535,22542136016913),(1536,14227628085),(1537,69823015346224),(1538,1139547610023370909),(1539,382828510462582801),(1540,391859900516835360),(1541,1013398432549199913),(1542,391859900516663325),(1543,69823015346208),(1544,139104060145757),(1545,1139547610023633044),(1546,118761551667348),(1547,1062976519612530863),(1548,6510313552),(1549,34087612186641),(1550,136904298922168),(1551,69827176546359),(1552,8302034751047790600349),(1553,8191327264457945694343),(1554,16980418724),(1555,9445746397716005191837),(1556,9445746396616224645215),(1557,69822679760918),(1558,69822679785494),(1559,47832917008437),(1560,9445746396616225063007),(1561,9445746396616225063119),(1562,15839568085),(1563,69826371108919),(1564,30240126771220),(1565,7969952820925654245509),(1566,54710092150717800872476688),(1567,1153061707238989887),(1568,139102651064525),(1569,118761685901447),(1570,69824827285557),(1571,1031445275444158612),(1572,8744783630414852522182),(1573,1892419),(1574,423386197419933718),(1575,981901280825409620),(1576,140200350539933),(1577,77077654891907956163715217),(1578,17614360195764021198591594200123359236),(1579,1031427681110368425),(1580,17614380530170430972451434583310876676),(1581,5192923327529963504891684208263325),(1582,8818579613909079687364),(1583,8486529173794392449040),(1584,9150242661430939549736),(1585,2576128490155799620174094440783916),(1586,1062975418221822120),(1587,1062975418825867432),(1588,139104932896988),(1589,727940178971584252433408524294),(1590,1153058408301519017),(1591,579421832443704351003906179112),(1592,959366236768223379),(1593,1053966022494265479),(1594,423386197889835030),(1595,51682885484599),(1596,1837537925454880826),(1597,391858251249369095),(1598,1468229559052197894),(1599,572010484828921878),(1600,454893802491289620),(1601,572010484829167638),(1602,123616465476733269268643844),(1603,118760410325128),(1604,959367338091946117),(1605,118211795656837),(1606,7674633757517434462344),(1607,828762948495523990),(1608,828762948495548566),(1609,9445746396616225054880),(1610,572011034853392434),(1611,12839352759550854438940),(1612,69825498677335),(1613,139103322153108),(1614,8191178623676855795854),(1615,1153045214430666912),(1616,4685909891720273322016),(1617,123314344747336099095494722),(1618,1153060607123488925),(1619,1153060607123431581),(1620,4464575992129231691817),(1621,1783494729120989230),(1622,454892702778163205),(1623,468430988847120391),(1624,1153060606787821713),(1625,9445872506193092165652),(1626,564568668108900889777277214868),(1627,1153060607526084765),(1628,9445746396616224669841),(1629,5839044627),(1630,47832446959624),(1631,1153060607593193645),(1632,1153045214564942037),(1633,3099395315890183536646),(1634,51682885648403),(1635,9371702663459204046949),(1636,311992929976338370547801489474),(1637,47832447107091),(1638,10773348927599706152964),(1639,14315123789751604518916),(1640,51682885427238),(1641,13429698115553714602052),(1642,13429698115552707969092),(1643,981897982155816976),(1644,14905212434527920979986),(1645,9445746397714998100125),(1646,1139534415213011140),(1647,3984965149813551570985),(1648,69826371084375),(1649,30830486412040401280090116),(1650,2576128491667288936085707345477676),(1651,46733271195701),(1652,8634089656273022886021),(1653,252559716987521837668862312452),(1654,8486529194685113376822),(1655,12876304794493026664514),(1656,2150165702038314504837535380291612),(1657,963887429252317270),(1658,262463237744553761983627837444),(1659,2150158271677774314969489413120046),(1660,8412679160296561352741),(1661,76775497444674020832575662),(1662,110016086971624876998492201),(1663,130855843766437),(1664,247607956756593339174915981316),(1665,136901412503606),(1666,16711139382),(1667,262460819745340580137078677510),(1668,572017631654699070),(1669,436899197473169440),(1670,16711139430),(1671,1008926177124515936),(1672,140754468847821),(1673,262470492037476332790507159556),(1674,14905446626106859135008),(1675,4058752127205888016406),(1676,1153060608197394608),(1677,828759099802173573),(1678,2028404386586195586886435954900998),(1679,103915929854108),(1680,846777347407683748),(1681,119687567288493311217205314),(1682,1648378493358686257),(1683,8117540287063663362181),(1684,990909029164687493),(1685,1349336659091600942988275394019983037609164804),(1686,9445768893166233845788),(1687,262474119257666047147430658054),(1688,463904850171043881),(1689,46732801130504),(1690,463922444504588329),(1691,3837386668332997222408),(1692,4685972946511357853718),(1693,130857387212871),(1694,299612623073587295913683378214),(1695,100615783956508),(1696,423386199232012307),(1697,121502545084448),(1698,85770363125788),(1699,468429893160902701),(1700,6510067760),(1701,123157584265312),(1702,141574580214328812853254302882280595668996),(1703,441403896880578610),(1704,2018382154414664412011286612221703156272537620),(1705,53332018634774),(1706,2251609936497372893390938420232236),(1707,1842030525804879918),(1708,3948071662766717739017),(1709,9740061033046283960324),(1710,139104932790456),(1711,8301850077071365873704),(1712,557127727770571807417128255508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751182,get4 s2751182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d41328b330e51 0x1442599c4910026 0x2f523a4c7010e92 0x1e641e481b51702) (w 0x22ec037807907e2 0x29c43dd819f027e 0x12b41d684ff0912 0x354444e84910956)) (q (w 0x46458b827294e3 0x158446a88bd022a 0xf8a139c8b50a76 0xfc4063845f0142) (w 0x9cc5ea88ba9703 0x10443cc889d036a 0xe8427f8a71059e 0x124425683b10956))) (q (q (w 0x2e843a6851084e7 0xe8426684c90baa 0x124425584ad0852 0xfc424484e494e3) (w 0x21244674d5187e6 0x358e34786891186 0x1e6c42486410f45 0xd646b18bdb036a)) (q (w 0x1e526b1c39b073a 0x1e46b184e5190e 0x14ec0cf86a1027e 0x132453881150232) (w 0x19346a883c9099a 0x12ac27f84c1093a 0x124425683a1075a 0x358e2018510990f)))) (q (q (q (w 0x1c8c3a68a71142a 0x4ec09f85d5033e 0x10a41d08c8700de 0x16cc24884ab095a) (w 0x321e24884ad0762 0xf426b2cd4b1081 0x1d346b3c5110806 0x4642ea819f0e46)) (q (w 0x3544037813b027e 0x5726b4c4c10792 0x1bb41a883970682 0x1ad4119808d0b3a) (w 0x67c3508695027e 0x133453881150232 0xeb424e864d1ad2 0xec425584290742))) (q (q (w 0xb3c2d98491095a 0x29c21a0c2c70596 0x67c391874d1ace 0x4ec09f81190baa) (w 0x12ac25684290742 0xd0464346b58922 0x6d42c8427384e6 0x18ac2c9821c8683)) (q (w 0xd7412c8d4706fe 0x6b46a4839d066e 0xdfe63e84c8843b 0x16746918c878af6) (w 0x10a410e84110466 0x4fc03c84ab0a12 0x1c342ea8723136a 0x45435087090d32))))) (q (q (q (q (w 0x6b409c81190742 0x87624884ad0762 0x2cca139c2ed04e6 0x141409c81150232) (w 0x12b421483a1033e 0x1ea208c4910956 0x1ea2386c40b0d66 0xec42c984111ac2)) (q (w 0x9cc1768491095a 0x20726b0c273101e 0x359e20586450a92 0x133426485d51742) (w 0xe841d6849d1ad2 0x124425584ad0852 0xec46b0864d102a 0x9cc4028491095a))) (q (q (w 0x348c4688c869ac3 0x17544da87230816 0x140409c81150232 0x9cc40a8d61035a) (w 0x12b41d084290762 0x814139c4910956 0x2596139896505da 0x17543528a010999)) (q (w 0x133422483d09403 0x13342248a14990f 0x31626b0c49111aa 0x1a6436d821104c6) (w 0x358409881190472 0x3cc2488a010e46 0x342c44d6181ce 0x122429d8c0b1ad7)))) (q (q (q (w 0x2bbc42c84c909fe 0x35b66b084910746 0x35be3dd8a311175 0x15841c386890cfd) (w 0xe1e42688cf0c12 0x28c46b8c6410f89 0x22721c3cd6f070e 0xe1c4538d6f8c82)) (q (w 0x7243748b17070f 0x4c41e88237080a 0x38424888d50992 0x34942a74d7381de) (w 0x35de42485491aeb 0x176c1324d798dd2 0x8dc0e4838684cb 0x35e464380e10262))) (q (q (w 0x1b6c1088d7304ca 0x1a8400987230ee6 0x124435289b50d32 0x39c07980ef05da) (w 0x1ba2643c2c70596 0x19e26b9c76d1aea 0x102c6928b070c56 0x2c1c37f4d758ee6)) (q (w 0x18141a2876b0c66 0x1bbc0a1854f0cae 0x151c57a8d750d9a 0xe4c11b81c9070e) (w 0x4f4224805d0722 0x46403988d5099a 0x3bc0708491190e 0x35b416382cb01ce)))))) (q (q (q (q (q (w 0x6dc29d8d6a8287 0x1e3426484ff0912 0xe8c57788590f5e 0x12446b682cf0286) (w 0xda4555414381de 0x9cc4b28142868b 0x8145838b0c8287 0x3cc2488bc90b26)) (q (w 0x1404394420581ce 0x132421185790886 0x15f21c3c4910af6 0x348c651878d8d4e) (w 0x4c13283870a82 0x124408c85d5136a 0x1cc6714965835a 0x2354266813d0a82))) (q (q (w 0x2c360d6849112ca 0x1ebc2d1834510e1 0x81458683a1074e 0x3bc07082ed0286) (w 0x50e13980e701e6 0x206c1b4852d0ecd 0x165c102c80f0366 0x9cc07787a901c2)) (q (w 0xebc25343458286 0x14f43528ca30816 0x235426680530a82 0xd140d68965027a) (w 0x39c0a18807102a 0xbb4248827301e6 0x332c2ec8d128287 0x1bfa139c2031512)))) (q (q (q (w 0x332c38e822f0b3a 0x1e741398ce307a2 0x32f45d084290762 0x11245d184ab095a) (w 0x46c46a849113c6 0xdd41bb8caa84e7 0x105c3888a89136a 0x3cc2248ce2868b)) (q (w 0xe4411c43a781ce 0x165410080730632 0x3cc0738345074e 0x278c2248ba304e6) (w 0xd1608d88d50922 0xec40d4879d0e19 0x238c65e8ba10852 0x11245d184ab095a))) (q (q (w 0x46c46a849113c6 0x1c461ba8a8c8e1b 0x2c1c4da8d230409 0x2e8c2cb8593079a) (w 0x46c46a849113c6 0x1ea407380f301c2 0xd1440a870d01de 0x2e8c67142058286)) (q (w 0x235424889e30892 0x1c3407380f30236 0x8140a18345102a 0x2a36320881c8e1b) (w 0x174586c31906ee 0xd1410288130e1a 0x12440a1811b13c6 0x8ec15082108287))))) (q (q (q (q (w 0x1e411d4205846e 0x1d0c22486f88e1b 0x10a45d0851114e2 0x29c624884ab095a) (w 0x4e4643c5d51945 0x124425585730a82 0x35ae039813a9957 0xf426b6c5d50d4a)) (q (w 0x35b438e84cd0012 0x35d620586ff0baa 0x1cc266805d046d 0x51406c4d798232) (w 0x1ec54e82e9033a 0x102c36686b30d4a 0x2e8421483b10f3a 0x12ac25688e3197a))) (q (q (w 0x235424889e30892 0x4545c74d7b8236 0x35fe1d181191afb 0x2b7a6c0c4290992) (w 0x22cc4538adf8d1e 0x36166a286451b07 0x210c3d68823109d 0xe4433e8d859b0a)) (q (w 0x8ec0d6819f0b7e 0xb401c8b2d046e 0x1ba26c3c3a3171e 0x8ec15086dd0596) (w 0xb401c8237040a 0x46c5a78b171b02 0x67c2884d898232 0x1c841e884031b17)))) (q (q (q (w 0x6b436d86e10e82 0xb401c8b2d040a 0x13246c387419b02 0x46408a811b0922) (w 0x19144674d878852 0x19f46c7c84d1b1b 0x8dc11d85bf0722 0x2e3c0168039165a)) (q (w 0x361c3a084290746 0x132425584ad0852 0x46408a811b0922 0x964108474191aa) (w 0x81466681e10472 0x2c5c39f8c589b0f 0x364608a81190d42 0xe1c6c88d851b1d))) (q (q (w 0x4bc00989b504ca 0xbb43a080ef01e6 0x46408a811b0286 0x124426483a311aa) (w 0x364e1d08b8e8e83 0x2bd437c4d95822a 0x1d0c1c88d850a92 0x18da57ac5730a22)) (q (w 0x361619c854f0b76 0x230c3a485491b1d 0xe840cf857315ea 0xb401c823b0236) (w 0x270c2148d95165a 0x12ac0a184ad1742 0xfc257ac7410922 0x260c44f879b0916))))))) (q (q (q (q (q (q (w 0x1bc03b80790ae6 0x4ec09c83c90892 0xe842148af5099a 0x12ac2568ba1075a) (w 0x1e6e3a081430922 0x26d40778d230a21 0x4c13286950e86 0x46407980e70922)) (q (w 0x2bd627482ed0236 0xdcc32b8d85072d 0x3164666873f046e 0xfe42838d858a9a) (w 0x4bc3a084e915ea 0x124400982650ea2 0x1b6c35086d51b0e 0x3cc09880e70d32))) (q (q (w 0x50c08d81190f36 0x4646ca4af585da 0x1d440978d849b2f 0x1b546c3801304ca) (w 0x4c434c86db0d42 0x15f4176811b0232 0x365c1fc83fd0842 0x50c2488af5094e)) (q (w 0x4bc07380f30e82 0x345fe4af58f36 0x2ff629d88591816 0x150c43a882310e1) (w 0x21743d784ff17fa 0x1d040a18af515de 0x35e257ac79b01de 0x1b5c50086a5199a)))) (q (q (q (w 0x4c0f08d788daf 0x4e12e82650da6 0x8dc32b85bf0cf1 0x1b54666873f0722) (w 0xa0c33983948da7 0x33642de81e10c6e 0x1b5436982390476 0x78622486a119c6)) (q (w 0x33341c886d11ae5 0x35e450a827d058e 0x112409e81e1079a 0x4c36b8723099a) (w 0x16e419c863683c3 0x212432b854f072e 0x18da369c2cb0e7e 0x33643398a158b7a))) (q (q (w 0x1b54369839b02a6 0x1cc09a86a119c6 0x1d642a6813583c2 0x39c5f086d70026) (w 0x1124176814301e6 0x13a42488af5099a 0x4c651879b0e82 0x1b5c3a084cd0892)) (q (w 0x3cc0738af517c2 0x124417681430f36 0xc641008ce282a7 0x54c369c377149a) (w 0x133422484e90a9a 0x2f8436b87590e82 0x1e6c07980e715ea 0x2ff624882ed0286))))) (q (q (q (q (w 0x16541318d4d19c5 0x54c5fe85731946 0x1e6c07980e70dae 0x11245f082ed0286) (w 0x1d042488af5099a 0x2abe1fe8aae82a7 0x112409a4bfd8a9a 0x39c5f08013099a)) (q (w 0x4c5fe849101e6 0x1b5c3ac84cd0892 0x124407980e717c2 0x11245f086d28027) (w 0x2aba09ac491099a 0x4c09a854d0812 0x1d643a084cd0892 0x39c57a8be10dae))) (q (q (w 0xbb40a1879b01e6 0x10841da40138922 0x1c6c00981ad0afa 0x39c57a8be10dae) (w 0xbb40a1879b01e6 0x4e2488153094e 0x5242c68c730ef1 0x8e209ac04502e6)) (q (w 0x2e3a0a9c237199a 0x46408a86d38852 0x2844c9801e8e83 0x1143c38b95187a) (w 0x5240498c6e8f37 0x157c3cd817302f2 0x1e1c24581b30aaa 0x58c061479b808a)))) (q (q (q (w 0x2e5461e80a10322 0x2d4464e49938f0e 0x5cc0f7814b04f2 0x1e6c4c98aaf8616) (w 0x4fc0d487870916 0xda43a08027005a 0x20443e488071036 0x46c402811109fe)) (q (w 0x11440787a90366 0x124425584ad0286 0x2e3a3a0c01311aa 0x67c3a0479b805a) (w 0x4643cd813f035a 0x201c0a188d5022a 0x124425584ad0852 0x50c5c747418026))) (q (q (w 0x12ac2568429100e 0x4c08c81150922 0x1143e48aae95eb 0x27341c28a50955f) (w 0x1e1c2458993155e 0x9c016813f0352 0x44408d880515ea 0x12b40a188110f92)) (q (w 0x14ec24884ab09fe 0x11400981b30e82 0x112401689829327 0x4fa57ac4cd0276) (w 0x32ac2b98b51805a 0x2e5624884ad0956 0x19142ea841b1039 0x1ea40cf813f005a)))))) (q (q (q (q (q (w 0x20145ca880f1326 0x1d045d08af50236 0x10a440a88070286 0x4c24884ab095a) (w 0x23545d08af48e83 0x124425584ad0852 0x206c2968b869327 0x26a5c3c7a9101e)) (q (w 0x5e40f881ef155e 0x206c29683690616 0x14ec40781b3083e 0x328c58c857c8137) (w 0xe1c2a08d23155f 0x4bc2ea89b5170e 0x205440384910232 0x1d0407780e701e6))) (q (q (w 0x19244094b198026 0x151c5468812970f 0x201c5c78983079a 0x206a546c449102a) (w 0x26c5c981f11462 0x23942df83188137 0x1d442a683771727 0x1d46224869919c6)) (q (w 0xf3402e8b0d1025 0xff404d88050ea2 0x23544088807151a 0x3840a18491099a) (w 0x3bc3d480e701e6 0x26e0098b190e82 0x203c04d8d5f094d 0x12443a080ef0f52)))) (q (q (q (w 0x10842be409b8026 0x2a36557840a8287 0x14f409e80530d4a 0x2054403809b035a) (w 0x11243a080e701e6 0x2c6446a8491099a 0x16fc4cf40138026 0x1cfc37e8ce10137)) (q (w 0x33f23a0c409162e 0x2abe0e882fb06aa 0x207c586c645106d 0x18dc3a08aaf1633) (w 0x100c2768ce30b26 0x1d061d186a10a22 0xe8c6718d590815 0x1cfc51c839a955f))) (q (q (w 0xbea5f0cb171473 0x2c64605c1d106ae 0x4fc557840517c2 0x46c3a08505033e) (w 0x46435084ab0852 0xe8c6b687690e9a 0x12b446a81150992 0x12b446a8d810922)) (q (w 0x19f2202c4910956 0xbec58c8d890b7e 0x46c26483910726 0x124425684ab11aa) (w 0xe459682370476 0x12b420283b1005a 0x364458644058922 0x3d4079882f103e))))) (q (q (q (q (w 0xe8c46a811b080a 0x101600984910992 0x1042204c4090a21 0x29c42a48d750b26) (w 0xe845d0882f1632 0x124425684ab0852 0xd5c538427384e6 0x337c0e882fb0bae)) (q (w 0x9cc24884ad0742 0x20bc6ca8af484e7 0x35f2208c3a11386 0x12b421483a11386) (w 0x18da3a0c4910956 0x1e6c2ee85db05ca 0x10443a0813b1326 0xe845d089c304e6))) (q (q (w 0x124425584ad0852 0x2c62139c013080a 0x104641785d50836 0x2c1c16385931ae5) (w 0x1524424841118b2 0x26d458c82770a8e 0x124408c81310d42 0x3d4417882101ce)) (q (w 0x151c58c4741868a 0x1cfc6bb8b18955f 0x3214500876b0596 0x208420586ff0e4a) (w 0x2f52500caaf105e 0xb3c09e87890336 0x164c1d38d6100e6 0x13342248a01160e)))) (q (q (q (w 0x124441a852d0e82 0x208407389b10a76 0xd161a280f51052 0x1e221d3c6a10df9) (w 0x316416786fd97aa 0x14b441788210366 0x1bf23a0c829106a 0x2c640d981e100f2)) (q (w 0x20d42968821068a 0x14ec4d887411052 0x78624880f501ce 0x293418c820107a1) (w 0x112408d872306ee 0x2ff2100c49113c6 0x8043ac882f1042 0x1b5c0f089e30892))) (q (q (w 0x39c07a8821068a 0x9cc00984050922 0x20dc2a4874883c3 0x20bc199890b033e) (w 0x32f45d08007103e 0x12ac2148405165a 0x8dc0fd813b0222 0x124407984ad0072)) (q (w 0x78403b864d0026 0x1c1c982fa800f 0x2cb425680390476 0x12440f080f300ee) (w 0x46c10e8d80800f 0x124425584ad11aa 0x7840d68b2c83c3 0x8061d789e083c3)))))))) (q (q (q (q (q (q (q (w 0x26d4417812f070d 0x45408c81e101e6 0x124426483a311aa 0x110c099820483c3) (w 0x175c65186db12f2 0x337c0e885d50d32 0x46408a811b0762 0x12b426483a311aa)) (q (w 0x3d425585070a02 0x1e6c4dc41338922 0x12b42838133040b 0xe8c0f080f50956) (w 0x235426481150232 0x1cc34b41338922 0x348c20589b50baa 0x39c079853d0a82))) (q (q (w 0x2084099882f172a 0x30620f0c4910402 0x328c25382018842 0x39c0f086d70816) (w 0x20844178b9501e6 0x4cc29e85410922 0x211a0f0c0070026 0x231c604821d8c8a)) (q (w 0x3d42558b950ae6 0x4cc2a181e11752 0x1e0098491000e 0x4ce1aa81d705f5) (w 0x19ec33e84ed1105 0x17540f0c6a11092 0x10a407a83b10266 0x35fa139c119022a)))) (q (q (q (w 0xe3c46f43458852 0xd1401c89d905f6 0x2074139879b027e 0x10a440a88070c8a) (w 0x200c07a84ab095a 0x46408a84910992 0x4c46a811b100a 0x14c6ad4345800e)) (q (w 0x1754266813b0272 0x20146b383878d66 0x205440383b11af6 0x124425584ad0852) (w 0x200c07a83451742 0x2812202c0070026 0x17543a1802d1b16 0x20742a4840b0df2))) (q (q (w 0x264c08d88050c8a 0x10a440a8807080a 0x2e8424884ab095a 0x1c40180f5068a) (w 0x101410243458026 0x2e5446a81150232 0x12ac2568429068a 0x200c403881501ea)) (q (w 0x4e2488013000e 0x2f6a102c68512a5 0x12241f643458d12 0xf442dc8636880b) (w 0x100e20184ed19c2 0x1ee20f0c6a503c1 0x1ace3418b831262 0x19ac18585e31529))))) (q (q (q (q (w 0x1bf601489d48daf 0x1d0601480350475 0x220e42082050f59 0x360c1b4868f0dad) (w 0x18da485c8a70f8a 0xbea4eac5dd0bb6 0x102a4f0c1cb06aa 0x19f433d844b0caa)) (q (w 0x195422587489403 0x238254ac67b0cfa 0x23860e882e10396 0x15ea557c0a100d9) (w 0x17b42d74b0d8886 0xffe1ff84088b5f 0x102644d852d0f71 0x12b25f0c3f91ac5))) (q (q (w 0x1cf2369c4ab0da6 0x27a5fec4ed067a 0xd0c31b42ad855a 0x107262cc313187b) (w 0x2ef441a4c6f8aca 0x22ea64ec8371056 0xb8c39f4cab8c82 0x337e2f68b7e99b3)) (q (w 0x2f6a6a6c6451081 0x26d43b24d598366 0x72c1ad82fa8ecb 0x36608e80d89ab7) (w 0x231a20dc5470835 0x1a3c4534d5f8c8a 0x1a3c4144d618d06 0x359e424854e9ac7)))) (q (q (q (w 0x35b61da87190da9 0x207a6b9c68f1081 0x47454d4d758c8a 0xe401682369537) (w 0x7ca6bbcccb0d4a 0x5641cb4d7d8bf6 0x23f42d4415982b6 0x11413c4d7f9056)) (q (w 0x2566022895884f3 0x27324cac0451329 0x1144d649cd808a 0x24de0228936935b) (w 0x624bec04512f9 0x11400f4019808a 0x8e0228022803f 0x2d8a35dc0450d75))) (q (q (w 0x1143964b63808a 0x2e460228b908e5b 0x316a14ec0450539 0x1146294c5b808a) (w 0x31ce0228c7298a7 0x2bf2674c04519d1 0x1144e24afd808a 0x27161738c58808b)) (q (w 0xc8a62cc0190efd 0x11246644d81824e 0x36161ba86ec9b07 0xe726c3c2031955) (w 0x12242c341bf837e 0x6401187789b13 0x36462fa86689b17 0x1dba6caca310f59)))))) (q (q (q (q (q (w 0x31cc00c8d978046 0x2b4a639c47d08e2 0x1dea23ec47d08e2 0x366600c8023003e) (w 0x80c2ff85df1a79 0x8ac00345df9512 0xebc642840a800f 0x12ac2538aef01ce)) (q (w 0x20da6cdc49116ee 0xb8463d4d9d9352 0x16b26cfc00b18f7 0x7c62c4da183d2) (w 0x17c42d84c598046 0x8c3ad41e583ca 0xe245e14da38032 0x9e26d3c97d1b4b))) (q (q (w 0x3d440f4da98712 0x367e2488d9e9b57 0x13326d6cb2918d5 0x175409e86a500a6) (w 0x36be24881ad01ce 0x2bbc29e85410816 0x80424884a7006e 0x8064778491094e)) (q (w 0x3322577c3250025 0x31cc1f84db1829e 0x46c1d6813d00de 0x1ba26d9c9e30792) (w 0x2141f847118e22 0xf241d68c731b6b 0x36cc0d487a113c6 0x139c24884a7114a)))) (q (q (q (w 0x278c22482011b62 0x124442680071036 0xebc6d088b098e7 0x129c1d6881b18e6) (w 0x365a639c0070922 0x1bb26cbc019003e 0x20d26d8c34f06aa 0x31cc2558db381ea)) (q (w 0x3d44144c738922 0x31ce6c68c729b6f 0xfca6dcc29f12f9 0x1edc1b483c911e2) (w 0x1934260849d09ca 0x19043dd48f18026 0x351c39387809b77 0xb9c6a88711010a))) (q (q (w 0x164c4338637136a 0x23c434289531b76 0xf242248cc909e2 0x127444189e30236) (w 0x4c639864d0982 0x3bc0708b77029e 0xebc1d684ab01ce 0x1c461008491094e)) (q (w 0x11f40d9868f0b19 0x14b42248cc909ce 0x213c45387c513c6 0x53c639853b0e22) (w 0x129c1d784ab01de 0x1e02388c2010922 0x7a451848678352 0x35466428dba91e3))))) (q (q (q (q (w 0x31cc359890d0811 0xeb425580ef0402 0x1f12359c491094e 0x3bc35988b311e2) (w 0x124438884ab01c2 0x34fa359c01318e6 0x12ac07080ef127e 0x31cc24886b315de)) (q (w 0x1c461c4867e8d67 0x3562478c1b30b19 0x26c429686850a76 0x3d44154d3f9b6e) (w 0x36741008d3e9b77 0x31cc24886b30956 0x8400b87788403 0x9e404a87788d67))) (q (q (w 0x5e40b9814b0292 0x1e745a340958d66 0x36ba359c0f3027a 0x53c6518c7381e6) (w 0x2e5269fc2010a82 0x369c38a4d9d829e 0x34fc6ce4da78d06 0x7c3bc4d3f8c8a)) (q (w 0x2d43c5808f0126 0x5e40a4814d0112 0x25c6c5408982e6 0x6cc1a24d9d8ef2) (w 0x1f0c45284ff0a76 0x360c4f44daf8402 0x36bc286884d1b07 0x36be0a7820109d2)))) (q (q (q (w 0x36bc29d87d11b4d 0x1b026dec20109fe 0x3542360c20109fe 0x1d6425680f301ce) (w 0x11243a4854d0852 0x804274849113d2 0x35442868d829aa3 0x8042748dbd0d82)) (q (w 0x1b0669f8daf029e 0x1b026a8c2dd04a9 0x1acc5ca46c18c8a 0x46c27485730a0e) (w 0x26c2359c9e90892 0x20a40cd88e30366 0xd1410088210d66 0x13fc29d86b31052))) (q (q (w 0xd1636088210402 0x3322060c0a30181 0x31cc5ca4d8389d2 0x1b041a28d74972b) (w 0x1b06038813c868b 0x9e26c1cd830401 0x9446d7c2d505b2 0x2a6c0a280d89b7b)) (q (w 0xbe42568039136a 0x124463d82e11b3e 0x46c4c941458d9a 0x36dc6b286cd9af6) (w 0xbb40038d3f10b2 0x265404a4d3f868a 0x52c13c40958fa2 0x26540bc81730122))))))) (q (q (q (q (q (q (w 0x1d6400584ac9acb 0x13a4664854d0852 0x1d340a287468a9b 0x31ec274854d17c2) (w 0x83c15841458922 0xe3c1aa86d90d3e 0x1d0c17185c10726 0xbec2248451089e)) (q (w 0x144409f82f90f1e 0xb401c80010e92 0x2ea42568a710852 0x13a4003849101ea) (w 0x34fc2b783450402 0x1146164885e841f 0x57414287f5011a 0x26d435c86c9028e))) (q (q (w 0x67c67382fb0072 0x133408c811506ae 0x2ea42568cc90892 0x34fc2b784e90922) (w 0x83c286834501f2 0x514100408d8402 0xc3c0a78d3f0ade 0x77a0a2c345011a)) (q (w 0x1cf436786370b32 0xd6c06c86a50d2a 0x12b401c835302ae 0x51407c892505ee) (w 0xc3c63d82e1029e 0x1c2488345011a 0x3482046c20109d2 0xe0413c414583d2)))) (q (q (q (w 0xc8c4e4815d870a 0x171c48081fb1166 0x13340888649117a 0x83e4008449089e) (w 0xa162a08b951945 0x1d241a2c4290959 0x55449f820f01c2 0x21d410084e90922)) (q (w 0x83e577808d119e 0x22cc1058db90289 0x22f436d830d0b8e 0x45401686490d32) (w 0x4fc224844f0232 0x67c6c184ad0272 0x83c3e2850d01de 0x2004003881d0922))) (q (q (w 0x21d4142884f119e 0x22ca107c201011a 0x13fc53883b119be 0x21d414288a7119e) (w 0x3d4256808d0402 0x192445e435b8922 0x2fa431985c109d3 0x360c224844f06b6)) (q (w 0x20dc07a84ad0852 0x8042488285041e 0x83e046884f10ea 0x3bc07a890b106d) (w 0x1acc36680e1094a 0x21d410084ff000e 0x236107808d119e 0x15e2100c6451099))))) (q (q (q (q (w 0x2d44256420f8ada 0xa162488c730baa 0xa142bd84431945 0x235426483a3035a) (w 0x83e0468491041e 0x245a1adc03912f1 0x113e09f857b00de 0x18da2a6c5f50cc5)) (q (w 0x15b6352859917fa 0x199431482b712f9 0x16662f9847f1a22 0x25f46d786110c49) (w 0x198c332843506c2 0x32b42b645c78be6 0x15b625682f905ee 0x92359c1e31a41))) (q (q (w 0x1ae600c8023003e 0x171c6d385650ad6 0x265236cc7a70d06 0x24c064817905a6) (w 0xf1c5c047478902 0x25f4333475995aa 0x80432288829217 0xe6248bc8ef01de)) (q (w 0x83c48b43999656 0x27262b08d58922f 0x2112538c6890f5a 0x4fc016864112f2) (w 0x1414077819f095a 0xe8c42688830a1a 0x191424884c900b6 0x83c046891711aa)))) (q (q (q (w 0x122c6da48839632 0x2341908882922f 0x2e5603f83f09107 0x1b4a5fec5611b4d) (w 0xbe42b68c738072 0x4fc0d487948adb 0xeb41f9806f010a 0x36dc26483c9095a)) (q (w 0x1244260849d09ca 0x220c176808d0c9a 0x83e1078007101e 0x15b6256856d0955) (w 0x33261aa81d705e9 0x1ea69fc0f51105 0x4cc35586ed08a2 0xe43cd86990d42))) (q (q (w 0x67c17182fb027e 0x1c5388be906ae 0x13fc264805b1752 0x124425684ab0852) (w 0x34fc32288d5022a 0xc840468883041e 0x7c6d1420f811a 0x220e00f8d8a88a3)) (q (w 0x29c601c83551a01 0x6b42bc82851945 0x34060168978850b 0x384077893f0f89) (w 0x27b42f186689a7f 0x51418288b30392 0x35ee32488bd06d2 0x67c2828d01027d)))))) (q (q (q (q (q (w 0x13fc2148d7b0f8a 0x233c69f84ad0956 0x20dc5778649117a 0x21d4003881d0922) (w 0x4641078321109e 0x113a680c08d11aa 0x127445384e5035a 0x13241e4864d0982)) (q (w 0x124407a84ad075a 0xbbc2f589ec9af7 0x1bb459588c5072a 0x1b4c35087690266) (w 0x26a425684290baa 0x3d42b682e30c66 0x21d446a8119022a 0x234248820f1a02))) (q (q (w 0x6a46da87a28adb 0x15b41d6802d027e 0xf243a484e708fa 0x2074256856f0852) (w 0x13241e580f5000e 0x12444d488751af6 0x15b6046820f1a02 0xd5c282835b05f5)) (q (w 0x235408c88750ada 0x12b44d48429011a 0x83c2488d0101ea 0x234190884f09d2) (w 0xa9c106408d841e 0x102a107cccb1536 0x2a9421185d50886 0x150c09780f30af6)))) (q (q (q (w 0x7243a2435b8746 0x1d1600386cc8adb 0x9e2680c2191b01 0x5744a04d7b8696) (w 0x362e1b38d8392fa 0x8326d1c8fd0c41 0x239418c85bf0556 0x1c841e84db586ee)) (q (w 0x36fe1068db98dc2 0xc642df82ab00ba 0x152424884cd11ca 0x3706003808d06ee) (w 0x112c2df82ab1b7d 0x1c1bb867d13be 0x235424884c900b6 0x49c3be4dbf811a))) (q (q (w 0xec41c34dc38246 0x37160038491094a 0x2eac4eb8dc31b05 0x2bbc45287e50f96) (w 0x371e04685430026 0x17434c86db1b69 0x27a454e831901e6 0x21041bb811b0e8a)) (q (w 0x150c00388591b8e 0x3cc3524745811a 0x371457a49e981ce 0xebc4a1884295eb) (w 0x546b981349b6b 0x6cc2968173029a 0x11941608196826b 0x367409680ab08e2))))) (q (q (q (q (w 0x5340a48135012a 0x14b41b4817302f2 0x14ec2608a2b0366 0x25604683c90a86) (w 0x264c2148dc50815 0x151c04a88ef095a 0x23426683a30a92 0x1eea04ac84d0922)) (q (w 0x1924096c8bb127e 0x39c2488c85026b 0x24fc3dc42c181de 0x164c09a4d9d9162) (w 0x3cc160840b160e 0x151c24880ef1b3a 0x2bbc1d1808d0a92 0x2bd420542c1978e))) (q (q (w 0x151c25688ef0852 0x23426683a30a92 0xb040094af58922 0x1244266809515ea) (w 0x35cc36b40958e8a 0x7a46ca42c1909a 0x213416086d79086 0x14b41b4840b1b6a)) (q (w 0x53c51580ef13d2 0x67c5a842c1909a 0x102c3a483871b2b 0x23bc2568dc58852) (w 0x12440a781190582 0x151c2a18013000e 0x2543a2808d0a92 0xe5c19c86fa8583)))) (q (q (q (w 0x1b6c33a866f0c6e 0x4b418689010b26 0x124409780ef1b3a 0x45457784c7000e) (w 0x12b41d08dc4861b 0x2f1c324830d11de 0x1c24880950582 0x15242a385430026)) (q (w 0x46c6e04095811a 0x36f204ac0950583 0x28dc1b0897d0426 0x4e2186c1e7007a) (w 0x150c3a4819f0bc2 0x151c47784290816 0x38425683a10a92 0x25604a808d0922))) (q (q (w 0x1fb445d897d0289 0x78c0ae43399152 0x29622f0c97d1a42 0x19be1bc86710416) (w 0x164c2018b490b3d 0x367439183cb1a56 0x3bc4f4812d074e 0x2c5c5e3864901e6)) (q (w 0x129c264805b0746 0x124425680cd01c2 0x164c58346fb91aa 0x2f842888ce30dae) (w 0xe9c391874d0806 0x213407980ef13d2 0x1b5e07083a30922 0x4c36b8aef0df5))))))))) (q (q (q (q (q (q (q (q (w 0x129c264805b162e 0x235424884ad019a 0x12b41ad8095011a 0x124404a84c911aa) (w 0x32546cd46d7811a 0x4d46ce83cb0b26 0x28aa09ac491178e 0x4d442686fb927e)) (q (w 0x22209ac0e101de 0xf4463e844104ea 0x9d633784f48113 0x2e3c500808912f2) (w 0x6cc1b4852d1b6a 0x2bbc420884d1456 0x12940708007026a 0x1a6436d86a50e46))) (q (q (w 0x3bc0a08131025e 0xe8c01b89b50d92 0x33424884c900b6 0x32640468b1711aa) (w 0x33401b84a5074e 0x16c1d18b170026 0x23446a84910992 0x2502044c0950dae)) (q (w 0x22ec3f683391722 0xa3209ac6491152 0xbac59187610bce 0x195467085b90c6e) (w 0x1d241bc838f0722 0xf2c09f819f152a 0xec401c8033026a 0xe8c58b8491005a)))) (q (q (q (w 0x1ad2019c42909fe 0x14444bc83591062 0x1c8c3a686ab0806 0x1a9434c83a703c2) (w 0x132402d83a3162e 0x368442141358922 0x124426480130066 0x4d41d883ad0222)) (q (w 0x235404488ef0852 0x1b5c003808d012a 0x7a42d7884c8067 0xec40198a1115de) (w 0x23540098007026a 0x23bc2148095075a 0x45436b808d0112 0x1b4a009c09511aa))) (q (q (w 0x26e2019c49112ca 0x4c08a8033005a 0x16c1d186d70112 0x25446a84910992) (w 0x2f6a009c0951b7e 0x20d4019c8291ac6 0x129c27f89b10366 0x20a429d8491095a)) (q (w 0x226009808d0a86 0xca04ac9170f11 0x14ec4d8852d0366 0x20d404685431052) (w 0x365420841e18026 0x23bc57a84290e92 0x151c2a4808903c2 0x4c410808d0a86))))) (q (q (q (q (w 0x107c47480328113 0x338c20189790067 0x1c8c3a681b317c2 0x3bc4f48829074e) (w 0x20d44d8835b01e6 0x12b425380cd09fe 0x16c58b80131042 0x22446a84910992)) (q (w 0x6a404a41e1811a 0x20a409a802d027e 0x124426483ad0792 0x10a425281151006) (w 0xa140d68b0c812b 0x102a09ac4910992 0x1a6436d8ce304ea 0xf2c324882c84eb))) (q (q (w 0x27a41d78a0104ea 0xdc4da86c90282 0x25425580ef00b6 0x207c2648821026a) (w 0x454248800703c2 0x22458b88d50026 0xcc1da4141811a 0x14b40d9871b0282)) (q (w 0x12ac01b89b113d2 0x20d409a8829012a 0x2354264805b03c2 0x208404684910112) (w 0x36fa009c0070026 0x2e9a009c0130582 0x22600980338922 0x25634784770b19)))) (q (q (q (w 0x5060ae89bb04f1 0x21246728aed0729 0xb8c01c83b50266 0xd5c5f482fb0c5e) (w 0x1c4c39284a50026 0x151c2a484290df2 0x10a43a483a1011a 0x2342a485470a86)) (q (w 0x12444d480890742 0xe3c17d41e18026 0x1e6c369813f0072 0xe842488273022a) (w 0x9ce02d8429094a 0x9d621483a1152a 0x9ce5f4827311bd 0x26543f182b71a21))) (q (q (w 0xa361c08936850b 0xe84139813504e9 0x4c46a84910992 0x22604681e10112) (w 0x4c04484911351 0xbdc14181de8027 0x177460f408985f2 0x22d2046c0130bb2)) (q (w 0x82c2e181358c92 0x176413182650636 0x21a20f0c8470bb6 0x4e40cf87bd020a) (w 0x32c08a80e70eae 0x13341e6813484cb 0x99442381e10232 0x124433c836f1a02)))))) (q (q (q (q (q (w 0x1c40a85d90bba 0x20bc046884715de 0x211c6af808d8026 0x1fcc6d341e18026) (w 0x23bc27f853b118e 0x7a42ce88aa84cb 0xda43de42738392 0x99407080ef0616)) (q (w 0x20bc139808d1186 0xc840098007102a 0x1d341ff408d83c2 0x4e4016819f070e) (w 0x4d20f0c8650276 0x17640f084c70b82 0x211c07a84ad1352 0x176c248863705c2))) (q (q (w 0x4c2ee808d000e 0x1c2a18d5e800f 0x177431b82e1108e 0x4c04685db0922) (w 0x1c33b8d5e800f 0x124431b82e1108e 0x4c2ed85d90bba 0x48c4374007811a)) (q (w 0x25544194013824e 0x3bc3e0408d800e 0x78607787b6826b 0x232a132c0ef0f89) (w 0x4643504273927e 0x23541ad84c884eb 0x18fc41942c18922 0x9ce003827285d7)))) (q (q (q (w 0x1aca18dc4290e91 0xc8c1c2815d139a 0x41443782190026 0x1c3fc827301fe) (w 0xc1c4eb8d8284e7 0x1f2c3fc80131196 0x9341824339800e 0x582126c15d03c6)) (q (w 0x4a045c50d0116 0x1c46587f9061a 0x5744a08d7a82c3 0x348408781e301ba) (w 0x12740b08d8b146e 0xce400388cb0ff2 0x2c720b0c63f04e6 0x1c17542738d1a))) (q (q (w 0xc94419416182c2 0x58600381610652 0x4f2175c0851aa1 0x146c429430d8352) (w 0xd6e08d8c828673 0xe0623c848510a5 0x278a1c3cc5104f1 0x85412a43918792)) (q (w 0x2e9446543ff85aa 0x1f02208c0070807 0x228c2088479833e 0x157c4294411800e) (w 0x144620188a289eb 0x1f022f3c55f0129 0x1c2088511181a 0x1892208c0071096))))) (q (q (q (q (w 0x25f433082d50c26 0x19be09a84aa8a23 0x19fa359c56510a5 0x24c43e046b58aca) (w 0x369236bc4ff0a12 0x15e41b483870a76 0x1a0c00786d70cde 0x1b5e0d687f90922)) (q (w 0x104408d8c83119a 0x58400388cb1096 0xacc4be8c568823 0x2eb2389c25304ae) (w 0x1d161b487c1026a 0x1c4a1c3c9cd070d 0x102a389c1e9128a 0x255420847bd93d2))) (q (q (w 0xf5c2398b949063 0x245e1d884ac90d3 0x213408d8c831149 0x328a49bc83102c2) (w 0x3cc0738491190a 0x24dc31c88ce928b 0x24fc0f049378822 0x38437d496581c2)) (q (w 0x12b24b2c96506b6 0x28843a449bb875e 0x12ac44d84911376 0x46c46a85490a8e) (w 0x1d260a784911082 0x141c48bc91712f1 0x6b42488d0b0a86 0x18ec422857912f3)))) (q (q (q (w 0x234c4ce8779009a 0x210c5e087ad06d2 0x238c0d68543029e 0x1d264b28749035a) (w 0x6b447186391a7d 0x18e43a4884f114e 0x10440b08831126e 0x20c63468a6c8e93)) (q (w 0x38407f8bad0f6d 0x21043be811b10b6 0x1de407f87ac92cb 0x1dd407f87c49377) (w 0x26ee4dd811b1906 0x26ec4718bc1109d 0x259442d80e1035a 0x18e403f80831062))) (q (q (w 0x5843a489370e26 0x23604684118822 0x20dc389c35b103d 0x20a400388330c72) (w 0x2360b08411011a 0x19ba208c68f0ccd 0x10443a4c4ff0a5a 0x46c24888cb0e8a)) (q (w 0x1c0b0884b0823 0xcac451808d0656 0x232a3a2c007011a 0x1d1464188cd0dae) (w 0x234195884b0236 0x238a046c161000e 0x14435046d78352 0x14ec2718d888e8b))))))) (q (q (q (q (q (q (w 0x1a340b0881f0642 0x2344198829106a 0x235242dc4ff000e 0x26c429684e31852) (w 0x1c419868d0236 0x124441a885b0956 0x2344148161103e 0x24de2968c2690b7)) (q (w 0x320c4b2c639106d 0x58440f811b10b6 0x23604680071066 0x5861e585490991) (w 0x228a288c4770a21 0x14ac19c44118822 0x184416a8a4e8673 0x17bc1dc85b090b7))) (q (q (w 0x1ace2b586b28bdf 0x368a4ddc3831b5d 0xd8c4ca8daf0c22 0x14a462c4a118f9a) (w 0xf242644a958a32 0x11541f14aef87e6 0x172222ac3f307ee 0x17542054af58bfe)) (q (w 0x7ac1e085b0960f 0x2c360a4886e83d7 0x1a4458ec0071195 0x4e408c89789723) (w 0x15e40d6808d01ea 0x2e5631f8b1c92f3 0x2345ca8c091099 0x2e445cac8a5035a)))) (q (q (q (w 0x2e9e15982289723 0x302609181270edd 0x15da606c1ad11c5 0xca4536437f86fe) (w 0x30a6271858e984f 0x309c628cc451099 0x23458e8b91119e 0x315e0cd8138984f)) (q (w 0x18fc426811b1852 0x23461380f50ac2 0x235258ecb1d1722 0x150c4bc4b918a76) (w 0x2c745ca4979835a 0x2e560eb86c6963b 0x344a613ca6d1081 0x33d264ac3cd0796))) (q (q (w 0xf2457a4d138412 0x1b4c01c84ac95eb 0x141c4c14d2185f2 0x12b425580031a57) (w 0x1a3c4514d3f9a42 0x34aa6a8c007163a 0xc6c2554d2b8002 0x1a84424431b895a)) (q (w 0xbdc53889d89abf 0xec46434a7181ea 0x321e24884ad0956 0x113a6bdc2c90735) (w 0x192445c4d838792 0x23344bcc9791b2b 0x212c4368b1d0d06 0x3d46a881ad11c6))))) (q (q (q (q (w 0x1e6a6cdc007011a 0x21b409f8119022a 0x6b425684ab0852 0x354e6a9849101ea) (w 0x1c0468d511b36 0x366e5f487c09aa3 0x36123a3c5350e8d 0x14b46cd4d8586e2)) (q (w 0x26546d784069b37 0x17b4525836386c6 0x214c142893a880f 0x1fe42f38bdb0aaa) (w 0x2c74142c1b30a5a 0x368600388a31aa2 0x4e409f80750ba9 0xd5c07a808b0816))) (q (q (w 0x368e2a38549033e 0x6d45e984ff0cdd 0x124429d8da30f3e 0xa5a337c7c110da) (w 0x347c6888da38c92 0x155442985f30cd6 0x2b5c3228bdb0bce 0x1d45024daf8922)) (q (w 0x22c20585d51b6b 0x22e07a819f06ae 0x199c1b6834909f9 0x1f8c16a8da29b7f) (w 0x15546df4d119a22 0x256c3228d1110a6 0x11040454d118912 0x26a427f85051a22)))) (q (q (q (w 0x4e46d781b50f3e 0x21b458e82ed0922 0x23445180f51aa2 0x1c6d087c1033e) (w 0x344443689789a23 0x23324bcc0071096 0x212c4bc8d118c8a 0x31cc17d4979800e)) (q (w 0x337c4574c7394fa 0x1c4bc88a3163a 0x23407a849115ae 0x368e01582fa9b43) (w 0x1c4bc8d531b41 0x1b5c3cf4979811a 0x228c0d9853b17a6 0xb8407a88a31b36))) (q (q (w 0x1b5e5f587c10642 0x2c744bc811b1776 0x23407a8d51000e 0x25e631f8844811b) (w 0x92c61287e3078d 0x299c02083ed0492 0x2b5c2c34b1d8912 0x138c24484910a76)) (q (w 0x138c58e83c90992 0x124424e8841184e 0x15ac4414d518c7e 0x26543334d9b8aca) (w 0x14ec27189369b43 0x229c5f587c50642 0x7146124dbf895e 0x371631c87c49b83)))))) (q (q (q (q (q (w 0x1f52470c1cf11c1 0x34c23eac66b0bc6 0x7442d04dc786ee 0x26fa6e5c5931b93) (w 0x6ac5ff49bf8356 0x373e2aa88829b9b 0x18e445981d1138d 0x20266ad88089ba3)) (q (w 0x1ec26adc11b13f9 0x17224a3c2fb128e 0x166c2564dd38c16 0x32360428c8c9bab) (w 0x20a26ebc4e31081 0x182c3134dd992aa 0x3776305861e9bb7 0x28026efc11f0995))) (q (q (w 0x3ec0058ce307f2 0x16a46be85ac87f3 0xf040f885ac9403 0xdfc00587229afb) (w 0x203a1bfc4910956 0x10242e887a90a5a 0x203c2e8889a9bc3 0x174461287e89bc7)) (q (w 0x22ca6f2c1c50f92 0x17444014cc7998e 0x16c5ba4de79056 0x23542bb80cd01ee) (w 0x150c24884ab130a 0x55c06c40f78a12 0x3e42558d2105ee 0x1ec206cc2e10922)))) (q (q (q (w 0x356a0abc4ab154e 0x122468c4aa78406 0x2ea417286d296eb 0x24161d189048da7) (w 0x2e3e4a48b51171d 0x12445c7850d0955 0x24942cd89489a43 0x2f74417459b800e)) (q (w 0x2e8c36685dd0bb6 0x4546904bdd8922 0x25241d081390232 0x21143068a4e9a43) (w 0x13fc5c14d5b9082 0x374e1ea8dd29bd3 0x376a4c6c3b91319 0xb543114ddb88e6))) (q (q (w 0x37b632088cc9bd7 0x6b42bc84ff0ccd 0x1d243334def8a86 0x124431d8def1146) (w 0x18243058ad28e93 0x1d2431d8dec9bdf 0x37b61c182788e93 0xddc25583f91309)) (q (w 0x47424885431bbe 0x150c160411d9906 0x28b616b8a2c87f3 0xd3431d8a1b1065) (w 0x377c31d88ae9bbf 0x21241cd47498e92 0x12b41d886a10e7e 0xd541a78119022a))))) (q (q (q (q (w 0x3d450d81ad0272 0x233443688bf0922 0x1a0c41988af1146 0x1d263a4868b0d1e) (w 0x22f407a85cd02ad 0x9e26efc4911166 0x18e46ef4df193ba 0x138c4534ddf8d16)) (q (w 0x37d656b86669be7 0x25964b287491bbd 0x2cba6efc4ff134d 0x4744224b2f8b9a) (w 0x744597814f116a 0x22a44bb8842823b 0x199c2f184ff023a 0x1eea08ec68b0cca))) (q (q (w 0x372a139c89d04e6 0x3e41398dcb8b9a 0x199c2f184ff0956 0x1022139c68b0cca) (w 0x199c139884317d6 0x1d24248863f023a 0x316208ec9650d16 0x25dc40f427388e6)) (q (w 0xcb46ec49778c7e 0x20b431f89771bb3 0x4763a48965023a 0x187a4b2c11518e5) (w 0xd344b049778c26 0x37466e88d0292c3 0x286c4548dc71085 0xd343a4863f1ba2)))) (q (q (q (w 0x74c599411d823a 0x15e408c81150a0e 0x164c2e681391a16 0x20dc3898dd89667) (w 0x47608e863f0c72 0x173424880f502ad 0x1c4e17282f882af 0x29fc350873f133d)) (q (w 0xd541a78119022a 0xec40d68a1b0272 0x17342c981d10b46 0x29fe28086b69437) (w 0x1a3c45180f51435 0x55a50dc86d117e 0x1d2445c8a1b12c2 0x3d408e8833115e))) (q (q (w 0x292a08ec11d1066 0x55e34585ed18ce 0x4723a4c19f0f6d 0x1244659415782ae) (w 0xdac63249618bda 0x319414785aa9437 0x20cc07a89609967 0x19a24b0c11d02ae)) (q (w 0x377c4514dd18a42 0x286c2f686690d1e 0x2f043e085430bda 0x1a3c4518683119a) (w 0x2bd60fd8af49437 0x4740ab8a1b12c1 0x18fc2578804823b 0x18fc19641579006)))))))) (q (q (q (q (q (q (w 0x55c407496192aa 0x47608e881912c2 0x17220abc3831b51 0x5740cb496183f6) (w 0x36a60d985909437 0x28f4649855508a1 0x376629681b3126e 0x15ea619c4711865)) (q (w 0x6a409f4ddf88d2 0x36c26fcc0791bef 0x5746f84dfb8d42 0x12b22fdc6690bf6) (w 0x34ae69f84ab1a56 0x235269fc56508a1 0x1cc09e4df18232 0x162c51e88e89bfb))) (q (q (w 0x366251fca3f152a 0xb8c3634dff8aca 0x380e2968da09c03 0x14d42408093087d) (w 0x212a2fcc5f90772 0x228c34286450dae 0x265e2e689969c0b 0x9b23f1c68f0fc5)) (q (w 0x1a44614426d8366 0x2dd63478b749853 0x2d3253bc3a514ed 0x173c69b4b4d8502) (w 0x338e1d18ce29a6f 0x171a3cdc3a30f35 0x1a2442d45c78d06 0x260e1d0898290b7)))) (q (q (q (w 0x3252697c3a31a5d 0x2dd45cb4c958746 0x263e103898e972f 0x83a67ec5cd19f9) (w 0x2143a3420f8012 0x28463418a108e8f 0x2702288c68f0a21 0x1a3c58e49c1969e)) (q (w 0x1d461d18750963b 0xc1a703c3691339 0x2dea704c3690212 0x14c3cd4e0b8d1a) (w 0x28461b48a108f37 0xfb22fdc9950bf5 0x238a706c3ad0792 0x11f42c88e0f8336))) (q (q (w 0x1f1223ec52d196e 0x37cc346847d1442 0x18e44278c0d114e 0x1aea23ec11d0c7e) (w 0x1fa41c48df38706 0x1a2c439892a9c23 0x6b4599884306d2 0x24ae1768543029e)) (q (w 0x6b449589e70f59 0x24ae2a1863b108a 0x161a6fac4911be9 0x220a6e7cc331b9e) (w 0x373c28c866112ee 0x12242cc8df512fa 0xbf26fac68d0fa2 0x37d217eca6d0bda))))) (q (q (q (q (w 0x24ae49588411bae 0xddc536c9bd1139 0x1eea6fac11b1906 0x2e4449b4e139446) (w 0x26f47094b918236 0x37d4271868d1722 0x24ac31d811b06ee 0x155428c85869257)) (q (w 0x11f431f892a9723 0x288c3d4492b823a 0x320c40784e31bb2 0x1a2c31f88050236) (w 0x25f223ec47d1256 0x36fc41b492b838e 0x303431c88a69b7f 0x18e46df4c0d9a0a))) (q (q (w 0x3414606868d1b7f 0x11cc3098626981b 0x141c68589169bb3 0x4e408c8491134e) (w 0x210a685c543035a 0x18ec4bc8d0b1706 0x150c4d384ff0d16 0x35424bcc847029e)) (q (w 0xca44bc88410d1a 0x25e631f8978934f 0x25e46a8c63f1081 0x1a3431f8c2692f3) (w 0x269c4bc8c278ade 0x28fa4bccc0d08fa 0x20a434684e31c1e 0x25e408d8c83188a)))) (q (q (q (w 0x2d642bc4979981a 0x6b42a1868b0c7e 0xcac6138d051aa2 0x24c24d3c47d12f2) (w 0x27942558dc509fe 0xcac41888a70d0e 0x11f44bc84910c72 0x1df44348d0e96b3)) (q (w 0x381c4698cb7078e 0x288c3db4c0d86d2 0x1f942cc849d181a 0x46c641832b1062) (w 0x7a46124a238d16 0x269c5ac8a23181b 0x187a23ec47d12f2 0x1914425497998ba))) (q (q (w 0x174a4d3c47d095e 0xec42ea875f1a16 0x233409c84ad1aa6 0x8ac4368491134e) (w 0x6b423e88bf011a 0x2eb2046c47d1146 0x192442545d38222 0x15bc34786d70ebf)) (q (w 0x22a4d3c47d011a 0x6d43cf89a90a0a 0x4e426483cb1b5e 0x212c43684910cde) (w 0x22e42b788bf0dae 0x1a3c14287c1033e 0x474046847d1066 0x2332045c47d1066)))))) (q (q (q (q (w 0x15bc4d3808b1c0a 0x11f4419811d011a 0x2362aa84f48117 0x183c3f889bb0cfd) (w 0x13d66d28da0850b 0xbb44368b331b29 0x6b42a1808b1096 0x38344c2466f88fa)) (q (w 0x2b8c60884910952 0x22c23e83691ba2 0x2f043e044a98bda 0x11f433788af0952) (w 0x228c24e84c109ca 0x3682254c47d119a 0xffc33482550c36 0x2674630886f0432))) (q (q (w 0x1f0427f836911a6 0x150c3fc8bc10af2 0x11f440c808b064a 0x233445184a9035a) (w 0xb7a1ffc47d1096 0x376c4d582df94c6 0x141448b44a987aa 0x192445c88ef0a1a)) (q (w 0x212c43688bf0922 0xffc20187c11be2 0x1e7a282c47d0116 0x1f02286c1b517fe) (w 0x1632337c19f0806 0x12ac40c84ff0a1a 0x14ec244868f0922 0x22c1ff866f0a0a)))) (q (q (q (w 0x346c009450588fa 0x25f46c5821305aa 0x1aea286c3250ff2 0x43c4a080dd0696) (w 0x14345d58a37146a 0xc944ad815d1a02 0x1fe424e84030a0a 0x1a3c045847d1096)) (q (w 0x292a282c3ff0912 0x143630f82b712fa 0x14144578b750bda 0x22c23e87f90912) (w 0x5021ffc3ff0d1e 0x22a0a0c15d14a2 0xffc08d8c830822 0x212a1ffc47d119a))) (q (q (w 0x11f41ff86450642 0x1fe456b8da68823 0xffc24884110a76 0x1992045c47d0116) (w 0x73c17c43ff958e 0x376c15982228823 0x14345ba42239ba6 0x54111801888fb)) (q (w 0x2b4c1ad88828a0b 0x88c03083f08a1b 0x14141e383d51ba6 0x328c501450588e6) (w 0x46c2ea884f108e 0x19be0d680f3029e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(5,15089819494550180372486),(6,14563614787),(7,140204712566957),(9,1116993323036344440),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(25,47834460618805),(29,515044718053547161499015979150),(32,118761216065669),(33,125355601207437),(34,8781690619463803961513),(36,7342691439533838475398),(42,14508290530588405591506951),(43,8523726907),(50,1013430876867526816),(51,14942159959821339664390),(52,122406174390864111850373126),(53,454896551270432809),(68,88255274419400942389723140),(69,1139476682261569556),(70,1117016417612955768),(74,9335065933273747808416),(77,274854124593148583168899940393),(78,53332622876701),(86,67102983767830900373586054),(87,572010485164728400),(89,151043193563002863555249766407),(92,8302034753247149031569),(94,17614360195764928077464284904494039061),(95,468430991934283783),(96,6494042131851214160008),(108,247614305129896433510531702790),(123,38387158345452511360991261),(126,572024229395554336),(142,9334863241596990316629),(150,8486331035753565175836),(153,55528894341140),(154,1116978477548609557),(160,549700692145365843807141281937),(161,436899746557763616),(162,1031427681043259561),(167,1491011),(169,722988418703555085364703068164),(171,140200551743650),(172,51131451678741),(174,105015642783906),(175,981902380337037398),(176,572013783364026447),(178,8302034753247350726816),(221,1013428127618597000),(222,125359158239381),(223,1139540462861156384),(224,6510051376),(225,9445877009802451091630),(233,3837377684775725506565),(238,10773132750418941878276),(239,10773348923201055662084),(240,1008892084881104917),(242,125907236135081),(245,129757741392005),(246,828761848849604741),(249,810742502202318980),(250,1026915284316102788),(251,1026919682362613892),(252,1026919682631049348),(256,17114824758),(258,1148557008301367453),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144930335655264275),(264,10847144912193109417990),(270,17113636918),(273,9445773411064881676422),(274,123709353934984),(275,1035923583082487942),(276,1035927981531652230),(286,262463237744594295481530769412),(288,722988418740655753939327975428),(289,34088820334630),(290,262460819671553603842240454660),(294,472948712347041113383625834632),(303,1153061708312076351),(306,1144000075715485717),(307,1806001728584532012),(309,8412562077158187901096),(310,1013428127954239645),(313,981899631423553588),(314,14942254549157745410052),(315,468429889603969032),(316,102266259734690),(322,9445881505703953506466),(326,105015642824869),(329,1153060604975915181),(331,1144045712428351662),(334,9445872497404113436834),(340,30239925592079),(342,1216014784571498502),(348,1035932930072174726),(352,38387305919408949462474773),(367,589326561720673479331610460328),(373,101166412513425),(382,9445872513349582594229),(390,1476534280),(392,117110270566547),(397,2150173129678587115110931150110740),(400,51682885673015),(410,7969876198701979140116),(412,9150598491985956544632),(416,9445746396616225063057),(418,418881500093194260),(429,572010484829167671),(433,633901773380000877872617373853),(447,2069045968353243100729199479398406),(448,9150598490336890331256),(451,9408654724793481052317),(453,2150170653798360943369593620054020),(456,109407246106679),(460,31435871794157193961791520),(463,80273342496835),(467,163425616602537183589726994436),(468,887298196832829572),(469,896305396087570564),(473,1459212463857246212),(474,1459221259950268420),(483,1026937276964839556),(487,1468220762757849094),(488,1468229558850871302),(495,127008023109777),(496,1040450275138724036),(497,1035945575865442438),(508,4685950429614880497685),(509,125908511531215),(511,140754468577468),(512,1837529677708247086),(513,1117016414793998456),(514,123709555261636),(515,77380587539275689678356637),(516,9335079443514820132892),(517,15053020595190753755202),(519,923326993851793540),(520,238718270792957957),(521,932334193106534532),(523,4464575992130506661895),(524,986377388634980484),(525,123315119551120691188826178),(526,119860593524899),(529,53332622811168),(535,17613609726801645310645872814238875652),(542,77380661366800326631866544),(550,314470321470415540720478142508),(551,65289300052602024003633172),(552,981897982156013608),(553,968383332164452484),(554,8486475169086804394118),(556,125908847091925),(572,136349911810081),(574,633901773380099976858246226082),(589,14351972260597132320786),(592,74961075454361527884324984),(596,633897239723777446718437965992),(599,436896998315450421),(616,1121515616844816532),(628,139650258681958),(631,14757823148216879308818),(633,932341890627543180),(634,77380661434346625333215389),(637,1013428677843796103),(642,5192868855749792927544434195087528),(646,628939434015119569693163839573),(648,626465670110148971608518500514),(678,140754468700333),(679,69826370846779),(694,1067443828376248418),(711,1153045214564909216),(714,30239321489415),(716,1153060606586560674),(717,36573732677505322381123604),(718,58830852235300),(727,139103590449316),(739,9408979001009685995682),(745,10133676052),(746,1842020080779714564),(751,42540468429248190358116312044968271913),(752,76471605571119701638324386),(755,1139534415548506272),(756,200118431940652),(757,200118431744044),(759,15369609380),(764,1139536613564719249),(765,76473007690303589288525981),(766,1135037413527748780),(770,1648378493358686254),(771,1648386740299874350),(778,123709488226454),(782,8302034753247149424800),(808,7563957791726800871560),(812,1819523526945357882),(823,628928549660825855477917343765),(835,17249017982),(842,1751936540138848260),(843,6509740040),(844,1769950938648330244),(845,77380587534761645697310888),(846,139103590326445),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,468429892288651341),(852,19948751844240868136501252),(854,3252489),(855,3285257),(856,3318025),(857,1148554259388268664),(858,1153061708313092286),(859,4021795574921199894572),(860,981897982155915292),(861,9445872478711744676002),(862,3350799),(863,9298118379386046660742),(864,17593662578695),(865,14429438059),(866,25994340335139282386731012),(867,262470492037476332793191841836),(869,74961370777932934717407352),(870,32039744336098754493218836),(872,3252517),(873,247613700556247612757293187076),(876,77078356043825342087135260),(878,3252519),(879,1148557009912430812),(881,3350823),(882,1769972931565568044),(883,14646976032994075500562),(884,1783483730447679532),(885,125352782102582),(886,1819512527466643500),(887,1842030525603495980),(890,1176501089039917271056484411686916),(892,14352044320389790793794),(893,626453277181534767773389340693),(894,468396903785209861),(895,14499618272979467206722),(896,14794766178158820032578),(898,468430992873914404),(899,995412625301143568),(901,3350845),(902,468400752277356561),(903,38085074311363111413989420),(904,1153061708313116847),(905,29139474219027),(906,140204712886460),(907,68916594074378699415814276),(908,3318085),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(918,8043748802220791185540),(919,1801509128435875898),(921,572024229395554366),(923,8412508017467434606692),(924,3318097),(925,468400752277372945),(926,1837537925454839866),(927,1819512527466668073),(928,468400752277233669),(930,14942159958721828036612),(931,626459623562386836869090541713),(932,123155772080161),(933,3318109),(935,3318111),(936,1947346557761475209648865485570052),(938,136351858475049),(939,80273342496875),(940,313097664906103861118466553564010214727816),(941,756685010740740136),(942,1026900988382969956),(943,136354944974902),(945,954843394345042004),(946,1643850149081956356),(947,564567155771003225575670390932),(951,138548264091780),(954,1143994578694602878),(955,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,1008886589873487968),(959,810728206269186100),(961,125908511531156),(962,657604719426961424),(966,31435797989182994966487072),(967,54429382639636),(973,3689691127350883926025),(974,47832446869511),(978,125909182619784),(984,3984965149811403989012),(990,262470492295739762522475110406),(991,97315302334496),(995,1013431976379072662),(997,824258248953725061),(999,15944260919304),(1001,114905475432480),(1002,5192923322692562553955805833895977),(1003,15502852163),(1004,3837377668281373466665),(1005,544992186539229222),(1007,544996034964398118),(1009,139103322087600),(1011,9335115454168890490948),(1013,125908847075476),(1015,1139528917520195732),(1018,2150098844208105591415719610859524),(1019,572017632124526614),(1021,544992186538844167),(1023,118761551700173),(1028,2150098844208105591414070947512326),(1035,262474118076930293647676858374),(1041,1148557008569802909),(1048,139104932864184),(1052,53330475188253),(1053,8412544059460069523593),(1060,1819524075560099884),(1065,1117012568181407864),(1067,1031448024222597253),(1069,140202833469609),(1071,29140279623709),(1073,17282012711237326575327518455906025508),(1075,85771570913308),(1076,113812608196743),(1077,9445746397716005191887),(1079,1116972980930379896),(1081,121502545199136),(1083,120960574455877),(1089,981897982156128310),(1097,15089679871965743341574),(1104,91813382119446),(1110,270245118056210477),(1115,2028404386586195586889184733970438),(1120,554003234286264358),(1122,468430992672546863),(1124,279256165937225769),(1128,463924093772251215),(1129,6936804533563372576901),(1130,51682885672982),(1131,69825297276990),(1132,46733271146546),(1133,46733271162933),(1134,46732801212438),(1135,69825297104947),(1136,21103644531929143198848045331077283846),(1137,47832447057940),(1138,572017629976780822),(1139,69825297047574),(1140,1013432525396541492),(1141,51682885394454),(1142,34088551882774),(1144,9445746397716005126301),(1145,1144045712428294318),(1146,118761551200389),(1147,118761551470725),(1148,3691421725),(1149,5570469917),(1150,130304208306228),(1151,130306355789908),(1152,495453140528439366),(1153,977380083239649332),(1154,51682885673027),(1155,12950091770787864870978),(1156,7932847631706153353351),(1157,9445872497403442348194),(1158,16980418756),(1159,16980418773),(1160,15053034108739421585474),(1161,29319587216278420849852428),(1162,123709555384525),(1164,4161241117),(1165,69827176415287),(1166,1153058408301502633),(1167,1148557008301686972),(1168,8412724170455587283040),(1169,990910679573176468),(1170,30240126828564),(1171,139654687866966),(1172,16711139414),(1173,1139514621721690279),(1174,959370087072440467),(1175,69825297080375),(1176,1153060607593193629),(1177,1139529467276009620),(1178,105009870503965),(1179,9445872500154973225117),(1180,1153060607593390268),(1181,1153060606586618013),(1182,262474724200294771623815618598),(1183,1139511872942481556),(1184,7010591510958125162646),(1185,1031427680908943508),(1186,2150190462955052465187407379578901),(1187,5192923322689463487414233655967764),(1188,47834460618772),(1189,69825498669118),(1190,1153060608801546448),(1191,77380587521269540660576461),(1192,46733808001044),(1193,1153060607928737949),(1194,16711950520),(1195,1153052360450875589),(1196,77379554463061318557016224),(1198,572008835561537558),(1199,32989040254996),(1200,130857387474983),(1201,972894631258988692),(1202,16617114727421558199681681141203632134),(1203,69822679760934),(1204,9371954918370892693659),(1205,15369674916),(1206,118761014722696),(1207,118761551667336),(1208,45633759518740),(1209,274854729019115366590001463342),(1210,53330475032593),(1211,1153051260939264175),(1212,77379960354485734003572932),(1213,564555066070044689668406050948),(1214,1139514621721690274),(1215,1004372540053184550),(1216,32989040255012),(1217,32040223973969267557703684),(1218,572010484829143110),(1219,53332488618001),(1220,69822679744544),(1221,139102919516317),(1222,16980418765),(1223,468430989786751023),(1224,34088551882790),(1225,32040223960462316294815764),(1226,1139514621251829917),(1227,463926291520200745),(1228,15839567941),(1229,1062975412315529298),(1230,846777897163399315),(1231,3837377660034230853670),(1232,1139511872942481541),(1233,69822679785510),(1234,54431530385428),(1237,140753461969069),(1238,9445868003702574022860),(1239,572010484829044791),(1240,98966516178965),(1241,114905475416096),(1242,1787965337157812228),(1243,3726656680787848798228),(1244,6509723656),(1246,463904850170945558),(1247,53329065590801),(1248,4686022489958167199788),(1249,47831507435527),(1250,441397847418920998),(1251,46732935602212),(1252,1153061707440685213),(1253,67623992074260),(1254,851279847053607069),(1255,122060556427421),(1256,140202498285725),(1257,53332018757661),(1258,7181320242),(1259,101167217877140),(1260,46732801359908),(1261,6510329936),(1262,104466222637213),(1263,572008833883758630),(1264,29140078370836),(1265,47834259308599),(1266,436895898602283028),(1267,436900846605959197),(1268,1842018981268070406),(1269,50583239802909),(1270,544994935452770340),(1271,122602056810528),(1272,108308070047826),(1273,1026940575633997924),(1274,9999482902),(1275,47834460635158),(1276,6715317457704702353462),(1277,1067457027616506011),(1278,30240126844950),(1279,9194176534),(1280,9335083933375921455236),(1281,572010485164728352),(1282,29139205685253),(1283,47833453879334),(1284,572010484829044787),(1285,7674624745369370738828),(1286,9371909852130196578344),(1287,117108525678739),(1288,77078355904207155763118132),(1289,8117553784115428565140),(1290,4501469469831491633191),(1291,1148556458747240655),(1292,32988100558865),(1293,67102135271651103980306574),(1294,14905541226988338389021),(1295,990910679572062229),(1296,47832447033364),(1298,486445941139071012),(1299,118211795779732),(1300,4058752127208035762198),(1301,819740899793092629),(1302,936844940499099784),(1303,1013428126947508360),(1304,1139510222534189204),(1305,108312969494662),(1307,103366442524805),(1308,122106193731485717961637917),(1309,9445746396616225038496),(1310,9445872500154570481824),(1311,77380587521266239709380660),(1312,9445746394417134698656),(1313,9445746394417134690464),(1314,896273507364388902),(1315,66498779058369931112103972),(1316,846777897163235461),(1317,140754468774076),(1318,4685941425714160394281),(1319,140753462108336),(1321,936845490254913671),(1322,140753327890608),(1323,1031425481885515909),(1324,495453140528439334),(1325,828762946816958503),(1326,8191183131675536392342),(1327,66497856797758229383905413),(1328,4161085457),(1329,1071978770998018193),(1330,1819515279198765102),(1331,123709555261576),(1332,1139534415280119956),(1333,1876173),(1334,69521499201565852204081174),(1335,1040455223477338247),(1336,2028451431028251154329811630047238),(1337,1747442840008957956),(1338,1139527815861141661),(1339,32039670540121858879045636),(1340,53332018438152),(1341,2576128491365168170659189658861612),(1342,382843355748802580),(1343,269900248446815801249853095980),(1344,752191854459879465),(1345,1787965339640979460),(1346,64079746868077093224218708),(1347,17594132267013),(1348,495452590638030889),(1349,972895730300346391),(1350,8275485590897981956027835883208736),(1351,139103590645948),(1352,123709555245192),(1353,118209647976595),(1354,9335065932723052249140),(1355,463926292258414633),(1356,69822209974304),(1357,47832917008403),(1358,4161200147),(1359,10805764116),(1360,53332421550148),(1361,572010485097168925),(1362,572010485097603104),(1363,463918594066391081),(1364,47833453936695),(1365,103366240927781),(1366,127007955009590),(1367,7305658333200229924999),(1368,32038784983802034472189980),(1369,207993875794555023565875363844),(1370,999917878961037335),(1371,468429889805295621),(1372,120960709206164),(1373,139102986543292),(1374,50583239319571),(1375,9335169515514481582200),(1376,3837386691973973729321),(1377,34088417493021),(1378,990910679572979869),(1380,139102718173389),(1381,1117015317564457080),(1382,1823994134915096582),(1383,69822679752751),(1384,247725470047715335),(1385,1144034165945630846),(1386,7674638256169058181253),(1388,463926291520102436),(1389,122060287959175),(1390,136353871233078),(1391,1139536614907093149),(1392,3837386693622704234528),(1393,136354073288824),(1394,53332488609824),(1395,441397847553171511),(1396,1139547608881946673),(1397,1117010915222388856),(1398,69827176046639),(1399,7969876220142590550098),(1400,69825296998447),(1401,16913195062),(1402,127001042673703),(1403,990910679571759112),(1404,68916630846242718391238756),(1405,4021795574921199894577),(1406,981897982156251301),(1407,110621398422651286210592814),(1408,33539064520742),(1409,3984965149810598518789),(1410,32039854998555396720312336),(1411,262470492369526738817313333252),(1412,122408425186410819356295234),(1413,30239858483222),(1414,9150292210922579591288),(1415,1824002384541089808),(1416,125358754791478),(1417,3099395315889445421062),(1418,14429241398),(1419,8523595835),(1420,98964502659124),(1421,119688342092277903713206338),(1422,76472860098352545632034985),(1423,1139547608681193629),(1424,12281757763),(1425,262462330902642123870004674578),(1426,436895898266763281),(1427,4685941425713019543593),(1428,468430992672219143),(1429,468430992873758767),(1430,46731995906053),(1431,486445391383175204),(1432,262473817100029646078455365636),(1434,3837386691975785865248),(1435,1837514832556367876),(1436,184724061036560),(1437,1459212464192790532),(1438,1153061707843240112),(1439,486445941273698372),(1440,959366236432547868),(1441,468429892825489444),(1442,12684083232),(1443,2150165702038093121384051967574020),(1444,4021809092317285990449),(1445,7674633752568625479820),(1446,490934144717955118),(1447,8523702366),(1448,37935298805765),(1449,118760544542855),(1450,8412688191693260423366),(1451,972894630655205523),(1453,549493036985049138),(1454,68010194880083211127685268),(1455,140754468643021),(1456,936844940499099788),(1457,7859141737249185743005),(1458,1468220762757849127),(1459,136903559659574),(1460,56628540227631),(1461,17614360195764928077450771906454241284),(1462,468430992672694351),(1463,1765480330611507246),(1464,7674638256168252850309),(1465,999917878961578119),(1466,139103590686896),(1467,55531511914501),(1468,959375034069352613),(1469,140754200207544),(1470,1035950524204638342),(1471,139104060448988),(1472,569517103277352646072343863432),(1473,140754468774108),(1474,1026929028479910053),(1475,100616589066280),(1476,1067410293204492356),(1477,7342659926432953843847),(1478,7010591510958125006983),(1479,2028456387624480567727800325390342),(1480,9445872500154771898576),(1481,4685936904520669257750),(1482,17614319690372888063741565640496234533),(1483,9335065929424920166576),(1484,7859128219301800099880),(1485,125908847100117),(1486,125909182677205),(1487,1153045214564901024),(1488,52232909922324),(1489,5839020087),(1490,139103321890973),(1491,1035927981732978822),(1492,5704802357),(1493,846777347407683732),(1494,1946337300),(1495,120960776315013),(1496,463901001544704022),(1497,10000015382),(1498,53332018438166),(1499,29139205857302),(1500,53329870954518),(1501,6509740052),(1502,140204712960220),(1503,1648386740299874343),(1504,572010484829167645),(1505,1153061707239112879),(1506,1153045214564942039),(1507,1031424932129874068),(1508,6510272579),(1509,990910679572783237),(1510,15101255815),(1511,8302034753247350358161),(1512,1035953266741813289),(1513,9445746397716004733073),(1514,9335065933273747423377),(1515,544991084745760809),(1516,69825498636355),(1517,1153045214564941984),(1518,6641219726435955310612),(1519,1139534415280120004),(1520,1567305453124837404),(1521,1153061707440578750),(1522,8302025743848535490655),(1523,29140413816852),(1524,46732801359901),(1525,46732935602205),(1526,1153051260939018415),(1527,125908578640020),(1528,8302025743848535875744),(1529,7969952801132431843476),(1530,1153061708313141438),(1531,140754602811582),(1532,1139540462392541341),(1533,1116968032187777040),(1534,9408979012007419617442),(1535,22542136016913),(1536,14227628085),(1537,69823015346224),(1538,1139547610023370909),(1539,382828510462582801),(1540,138550747259012),(1541,454892702174257172),(1542,139103590326441),(1543,69823015346208),(1544,139104060145757),(1545,1139547610023633044),(1546,118761551667348),(1547,1062976519612530863),(1548,6510313552),(1549,34087612186641),(1550,136904298922168),(1551,69827176546359),(1552,8302034751047790600349),(1553,8191327264457945694343),(1554,16980418724),(1556,136904298971296),(1557,69822679760918),(1558,69822679785494),(1559,47832917008437),(1560,9445746396616225063007),(1561,1153045214430691535),(1562,15839568085),(1563,69826371108919),(1564,30240126771220),(1565,7969952820925654245509),(1566,441397847687389234),(1567,1153061707238989887),(1568,139102651064525),(1569,118761685901447),(1570,69824827285557),(1571,1031445275444158612),(1572,8744783630414852522182),(1573,1892419),(1574,423386197419933718),(1575,981901280825409620),(1576,1135007170179031093),(1577,9408654726442077364369),(1578,17614360195764021198591594200123359236),(1579,10804707348),(1580,981897982156111924),(1581,633901773380108981306104496285),(1583,8486529173794392449040),(1584,9150242661430939549736),(1585,2576128490155799620174094440783916),(1586,1062975418221822120),(1587,1062975418825867432),(1588,139104932896988),(1589,727940178971584252433408524294),(1590,1153058408301519017),(1591,1148540514352070819),(1592,959366236768223379),(1593,2028451434957260099604201764700166),(1594,423386197889835030),(1595,51682885484599),(1596,1837537925454880826),(1597,391858251249393671),(1598,1468229559052197894),(1599,572010484828921878),(1600,454893802491289620),(1601,572010484829167638),(1602,123616465476733269268643844),(1603,2150185511194673953726374917365780),(1604,959367338091946117),(1605,118211795656837),(1606,936844941103202449),(1607,828762948495523990),(1608,828762948495548566),(1609,9445746396616225054880),(1610,262474421489161483201370275844),(1611,12839352759550854438940),(1612,69825498677335),(1613,139103322153108),(1614,990890882524545076),(1615,1153045214430666912),(1616,4685909891720273322016),(1617,123314344747336099095494722),(1618,1153060607123488925),(1619,1153060607123431581),(1620,4464575992129231691817),(1621,17114824806),(1622,454892702778163205),(1623,468430988847120391),(1624,1153060606787821713),(1625,1062975418221863080),(1626,564568668108900889777277214868),(1627,1153060607526084765),(1628,9445746396616224669841),(1629,5839044627),(1630,47832446959624),(1631,1153060607593193645),(1632,1153045214564942037),(1633,3099395315890183536646),(1634,51682885648403),(1635,9371972902526926135401),(1636,55528894382125),(1637,47832447107091),(1638,10773348927599706152964),(1639,14315123789751604518916),(1640,51682885427238),(1641,13429698115553714602052),(1642,13429698115552707969092),(1643,981897982155816976),(1644,14905446622258300067881),(1645,9445746397714998100125),(1646,1139534415213011140),(1647,139103590686940),(1648,69826371084375),(1649,3763487110841554223108),(1650,2576128491667288936085707345477676),(1651,46733271195701),(1652,1013429776952729733),(1653,252559716987521837668862312452),(1654,8486529194685113376822),(1655,12876304794493026664514),(1656,2150165702038314504837535380291612),(1657,963887429252317270),(1658,262463237744553761983627837444),(1659,2150158271677774314969489413120046),(1660,8412679160296561352741),(1661,76775497444674020832575662),(1662,13429693611951067070505),(1663,130855843766437),(1664,855785096552456327),(1665,136901412503606),(1667,262460819745340580137078677510),(1668,572017631654699070),(1670,16711139430),(1671,1008926177124515936),(1672,136351723798648),(1673,17614360195764928077432756408097587204),(1674,14905446626106859135008),(1675,4058752127205888016406),(1676,1153060608197394608),(1677,828759099802173573),(1678,2028404386586195586886435954900998),(1679,103915929854108),(1680,3689740674640883458068),(1681,119687567288493311217205314),(1682,1648378493358686257),(1683,8117540287063663362181),(1684,990909029164687493),(1685,144296340892041806410864814867705147834388),(1686,9445768893166233845788),(1687,32040297760945562395926534),(1688,463904850171043881),(1689,46732801130504),(1690,463922444504588329),(1691,4464575966839121977352),(1692,4685972946511357853718),(1693,130857387212871),(1694,299612623073587295913683378214),(1695,9408843893572164190248),(1696,423386199232012307),(1697,121502545084448),(1698,85770363125788),(1699,468429893160902701),(1700,6510067760),(1701,123157584265312),(1702,140202765713462),(1703,441403896880578610),(1706,2251609936497372893390938420232236),(1707,1842030525804879918),(1708,1153045214564941981),(1709,77377967862908845988511798),(1710,139104932790456),(1711,314468808947960346194156240900),(1712,141304223744096),(1713,1157564204535513140),(1714,626464157218677832465591206033),(1715,14905541229190247309356),(1716,2765580996633101165590055642176848905862545412),(1717,22541464928263),(1718,1319609671501783044),(1719,140202765762656),(1720,127004063023132),(1721,1157564204669730870),(1722,140199812579380),(1723,8295763045718387087059775989792774),(1724,3837314625581896466439),(1725,34088014839825),(1726,15369412741),(1727,107764219936820),(1728,855785096552431751),(1729,65289225819767715244802068),(1730,1819512527802261548),(1731,1148556447135899687),(1732,1153045214564942040),(1734,16912932990),(1735,16912465974),(1736,139102986404013),(1737,3689691126247949647876),(1739,138553096519884),(1740,1035947774888738918),(1741,1148540514217672758),(1742,8412544059458726952988),(1743,123615875171906914477318165),(1744,9445872497402972487837),(1745,270245116042616837),(1746,140754602934447),(1747,9408979010358152175778),(1748,9445746396616225063069),(1749,819754093932625941),(1750,727940178971584252433408524311),(1752,1819512527668027438),(1753,138550545391637),(1754,29139205758981),(1755,1008905279020638229),(1756,1328617970402385926),(1757,1026919677798555669),(1758,6862949995027451101320),(1759,633901773859494591959006879799),(1760,16980418723),(1761,1008906931979452512),(1763,572013781216305193),(1764,3984965149814423986217),(1765,486445391383273513),(1766,53329065574417),(1767,633893310309008307954044551222),(1768,1139540462795194525),(1769,15503843494),(1770,3874271165776117669908),(1771,1121515616441466934),(1772,140751381332143),(1773,140752992198832),(1774,1153051262482776271),(1775,436900846203306001),(1776,626466576804338004806435864604),(1777,8412724196295184293984),(1778,1139503075641204841),(1779,8412526037911579992116),(1780,140754468773981),(1781,1071986467646333097),(1782,1148522920018280610),(1783,1076487319165960318),(1785,77380661434329580285837474),(1787,1342316552),(1788,2751627281),(1789,262463237855265752722788368388),(1790,22542136033287),(1791,9408875428115539132518),(1792,2150158270771006118239079124811820),(1793,9445872500151751557277),(1795,1139511872942481555),(1796,1139527816062607517),(1797,1139547610023633080),(1800,77380661434349921922097252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5e427884707f1 0xf244f889ff07e1 0x231c45e894513c6 0x141433786d71906) (w 0x32dc286844108e6 0x53c248849d163e 0x1f12282c1ad0d16 0x19be07787ad06b6)) (q (w 0x19bc1b48a4b0a09 0x18ec53645058d16 0x229c08d86d786ee 0x14162828dd7101e) (w 0x7823f8c1a7181d 0x78626883690cde 0x22c08e863f0a09 0xfc02583f689a3))) (q (q (w 0x199418585f503ea 0x32dc28684731496 0xda4070868b163e 0x1b5c42045058cde) (w 0xc3603c830c8a1b 0x229c420811b0a19 0x47431f8505101e 0x22a268c08b09a2)) (q (w 0x23342a188bf0582 0x1e9a268c4d11146 0x18e4268450581de 0x9ae1b0826a8a1b) (w 0x19140fa8331146d 0x4d41b4830b001e 0x134404580e1023a 0x22c09a88230a1a)))) (q (q (q (w 0x134628684d1023a 0x1fe41c386b30e21 0x19fa286cabf0c1e 0x188429b82b509ee) (w 0x208c5c185ed0b32 0x1a0c525897d0c22 0xda465a830a8b33 0x18fc51546218a5a)) (q (w 0x384268811d0c42 0x3bc3d4466f8116 0x46c4de87ba8daf 0xddc36b863b01de) (w 0x384310866f04ca 0x188608e84d10116 0x474268868d05f9 0x1eea08ec6390c42))) (q (q (w 0x163217ec82d01f2 0x20ca310c1b3011a 0x4d407a852d1262 0x1a3c08e84d10116) (w 0x174671411d89a2 0x3cc08d89e30632 0x36aa268ca9b0922 0x19be045863f1b7e)) (q (w 0x1a04388c0f5106d 0x3232337c08b0cde 0x1d1c3ac4681891a 0x1d1e24681b1010a) (w 0x18fc045835b1b55 0x19be0458db70cde 0x26c427181b3147d 0x19bc346808b01ea))))) (q (q (q (q (w 0x38431f86fa8cdf 0x474337808b0656 0xcac0f08d5c8df7 0x19bc31c808b01c2) (w 0x78637d830f023a 0x78237dc0ef0f75 0x474337832b1062 0x20cc07a808a83c3)) (q (w 0x171c286466f83c2 0x233438a800f0d06 0x4d4425835b06d2 0x4743fc808b064a) (w 0x47633781e11146 0x22c070893f0269 0x476337811d03c2 0x472286c97d060d))) (q (q (w 0x22c33781350806 0x173c274408b83c2 0x19341988007103a 0x172c409411d8116) (w 0x12aa0f0cbd11022 0x2272201c4911822 0xb022e3c80f0b9e 0x171c160c543169e)) (q (w 0x19240f085ed0806 0x19be045800706d2 0x150c4c281ad1b05 0x1ea42e787ba8eb3) (w 0x19bc32485c71782 0x1c32683310666 0x16640f0466f8116 0x472418cde50c82)))) (q (q (q (w 0xccc00388310cde 0x47624e808b0c9a 0x15bc27f89eb1bc1 0x1c32481e08cdf) (w 0x122423e48318116 0x379434788310bda 0x19341988333000e 0x272a08ec11d0116)) (q (w 0x19dc33e80f5071e 0x2614221844b0af6 0x34ba23ec4910a86 0x16c1bf85070a02) (w 0x261423e84910996 0x19f21bfc4910a86 0x150c4c289df15ea 0x245e5c889f291df))) (q (q (w 0x34aa3f3c5ed0fcd 0x338433b862f01ea 0x150c4c2847d0b6a 0x187a23ec0070922) (w 0x292c244897d0c22 0x25162f686830b32 0x256e2a18b4f06fd 0x196e27f865b1335)) (q (w 0x7824cdc47117e1 0x269e04580070c82 0x26a640285d11085 0x26a2477c37711dd) (w 0x12446f188ef0c92 0x26ee045800703c2 0x331c4188c451351 0x26f60458007134e)))))) (q (q (q (q (q (w 0xc641e4860d12c1 0x32fc08d8aa904f2 0x7846f284910cde 0x26a41bb89bb0d1e) (w 0x9ac4d38cc71062 0x22c00389bd1bce 0xa543f3426b823a 0x16ac2488c650cdf)) (q (w 0x9ac2f685a9075a 0xeb46f484a69063 0x229a4b0c5ed0b52 0x1f9a2cccde50b32) (w 0x142434187c506d2 0x20c42cc84a712c2 0x124424e85a9075a 0x9ac2f6808b000e))) (q (q (w 0xeb433785aa8b33 0x124413585ed0b52 0x1eb41b486688cdf 0x13fc2d988ef01ee) (w 0x3de0a78491094e 0xddc0ac893f0f6d 0x129c08e80f71082 0x16a41d6894901c2)) (q (w 0x19bc63286490b32 0x3de248826b0bda 0x1ea20acc90d04d5 0x3841b4812d0b9e) (w 0x5641d689490fce 0x171c5e0826b023a 0x12442cc800701ee 0x319a07bc8310116)))) (q (q (q (w 0x2fb45ba411d8bda 0x292c08e897d0912 0x9ac2f680f70d1e 0x3de04580071bca) (w 0x1342096cba912b5 0x192442741598a92 0x22cc41b87110b36 0x22f2135c6410116)) (q (w 0x20b2268c8b30b96 0x1d1a2ccc82b0b96 0xe6c0d78c5f05ba 0x36144c88ceb0542) (w 0x3a407d8cc90d42 0x31ec17080e105fa 0x22d4422889d0b36 0x127426085cb0fda))) (q (q (w 0x2ea407b822b0922 0x3a604580070b32 0x3a444d84af1085 0x9ac2cc84d10c8a) (w 0x2272074c08b000e 0x3d42cd42fd9242 0x22c00385cb108a 0x102447887b8895f)) (q (w 0x1bac63d80d90912 0x12443228561095e 0x3a42b784d10d06 0x1c13585991752) (w 0x175420d40d98116 0xec46b489f70992 0x252425583ad0852 0x1934248849d01ea))))) (q (q (q (q (w 0x24442d240e99752 0x102c31583af094e 0x19f4684867905e6 0x2b3c1558c0319c2) (w 0x2a6c07d800b19d6 0xddc4d1859b18f6 0x1244096889f1082 0x20a2005c14f0b66)) (q (w 0x210a096c81f11de 0x4b4005889b11de 0x3dc11586490922 0x3a2005c08b01b2) (w 0x15bc0458c45108e 0x364324800b0b66 0x31dc0ac8bdc8017 0x1924005881f06ee))) (q (q (w 0x16cc06c80f70456 0x192462288428017 0x2e06c800b1056 0x172c45a837f1139) (w 0x1c00585991752 0x226a135c08b01b2 0x2ea445488ab08fa 0x1c005859904d6)) (q (w 0x3a2135c08b01b2 0x166406c85cb116a 0x15bc04580070016 0x14ec46f40e984d6) (w 0x31cc0cd838f17b6 0x46408a8b8f14e2 0x12ac4c9842909fe 0x3a44558dbb1292)))) (q (q (q (w 0x2ea407b822b0922 0x364003800b0b32 0x2e135868f0116 0x17b42d483ad0065) (w 0x20dc324812c8067 0x2c24886410066 0x2bf42448ddc81b3 0x1a3c66f85190a52)) (q (w 0x17b42d585a901b2 0x13c4b240d98016 0x100c09f8139069a 0x165c24880f5035a) (w 0x352c2f680e99752 0x367c651412d8016 0x231c45e884f11a2 0x252425384ff177a))) (q (q (w 0x53c06c800b0922 0x36600585ed1332 0xd3461281c905e9 0x2104341866505c2) (w 0x17b409680d9114e 0x26c469040d98016 0x26cc314412d8f56 0x69c135c39d058a)) (q (w 0x284427f834d0f56 0x327441486830cca 0x17b42cb80d9106e 0x31ca06cc0f70016) (w 0x100c08c8115069a 0x165c24880f51326 0x16d426442f39752 0x3a444f82f286ff))))))) (q (q (q (q (q (q (w 0x2e3a074c00b0bda 0x6b416081150846 0x150c265898500b6 0x165c41488210922) (w 0x36600580e901b2 0x2a074c1270ee9 0x68c09640338066 0xb543c48e030f56)) (q (w 0x1a3c0198b7505ba 0x2c2cb8dc101b2 0x1914268400b81ee 0x1b3442740338c92) (w 0x19040a7822b118e 0x22c00380f70066 0x15043ce8ce281b3 0xc8408d89e3027a))) (q (q (w 0x124407380f3035a 0xcc453884f025b 0x3642d9808b000e 0x24c436c40d98c82) (w 0xbce34184ff0a12 0x4b421085cb1b25 0x278c09e857d00a6 0x1c07381ad0236)) (q (w 0x124425584a7006e 0x134417e8ced05e6 0x22c003803301b2 0x1d62019c00b01ee) (w 0x13042728949075a 0x3663268491093a 0x36444f86cd1081 0x22c01980f70456)))) (q (q (q (w 0xc8206cc649029e 0x5661bb812d82b2 0x192406c82c11082 0x321a06cc0330b66) (w 0x2d3c2bd879b0886 0x454283813f130a 0x6b44a481390af2 0xb062a189050922)) (q (w 0xbf2179c5cb0f71 0xc8604580070582 0x1bec07785cb1b39 0x100e070893f01c2) (w 0x2c07b83250642 0x22c00380d90066 0xc841ad8cec8643 0x1c01980d905fa))) (q (q (w 0x2c07b8c0d0116 0xafc4a9803a8067 0x44462f8323091e 0x4fc09d819b0352) (w 0xb543f1825500de 0x32fc192890b0426 0x172c3f640d98d1e 0x13fc06c42bf8fd2)) (q (w 0x192420182bf0956 0xc9401980070922 0x36604580f70016 0x183402283911ab5) (w 0x1162d9827105aa 0x242c3f986cd0fa1 0x15bc07b822b008a 0x13fc65f80d9029e))))) (q (q (q (q (w 0x1a3c00584910956 0x2e9413243218066 0x56451543918c82 0x28c428241598a5a) (w 0x242a201c0e1038a 0x12440ac8cbf008a 0xe442d9868f0ade 0xc8420180d901ee)) (q (w 0x34b2022c00b0066 0x254c510815985e6 0xcc347856f0016 0x1c02280d919da) (w 0x8140ac42f38116 0x566347856f09a2 0x4b42a383cd0ea1 0x5641bb88d513ee))) (q (q (w 0xbcc07780e701e6 0x1c0228ced0236 0xcc2b7800b0116 0x3dc0058c0d01b2) (w 0x96c1a78d1c8017 0x1161a78b4c8067 0x212a045c1d1128d 0x270206cc6490c76)) (q (w 0x4e207bc62f01fa 0x46409c412d822a 0xbec0ed87f482b3 0x13ac26442058266) (w 0x96e390872518fa 0x96c27581190995 0x14410842f38e4a 0x147429784508423)))) (q (q (q (w 0xe4608089328643 0x49c201c07d155d 0x189a20dc22107ba 0x11c52f447d8c1a) (w 0x14cc1de896b1402 0x166e02384be895f 0xbea337c6411111 0x2612375c39d0466)) (q (w 0x14cc3b146fb892e 0x8400b801d0f4e 0x1d1e2fa8bf88e23 0x210a3a8c34f0e7d) (w 0x12bc15389a9133e 0x1eb439f81b10736 0xd341ab834f1b62 0x207c42388050dd6))) (q (q (w 0x1dc08a84af8d42 0x270c09f81390f16 0x53c402883d1b9a 0x1bae06c800b0c92) (w 0x100e11083dd0805 0x3552375c1ad0dd5 0x1fdc24b88d70896 0x2c5c21184cb099e)) (q (w 0xb1c54c47598a86 0x137424583408f37 0xd0645387a30a4a 0x1e2a05cc1b30171) (w 0x20f403c8077095e 0x454324814f100a 0x36409f8139009e 0x17443d840d98016)))))) (q (q (q (q (q (w 0x1ec626e8cb8895f 0x1f9e1df81070979 0x5340c38ce90185 0x35cc29287b0830f) (w 0x20f442081a90f16 0x1bac06c819b0c92 0x2940cb40d98016 0x115c06346eb8abe)) (q (w 0x7e222bc0a5032e 0x1ec61278d1b0532 0x1fce28e852f10a5 0x1ae2418c2b504f1) (w 0x14cc468c51d0a5e 0x1edc64c87c491df 0x1eca482c4ff0a66 0x3392488c5250a5a))) (q (q (w 0x14c67149218856 0x23c0d981869263 0x251e6d88204830f 0x256e1a883590dd9) (w 0x373a4b0c02d0b45 0x1a3c4b2c4891592 0x2c41e852509ba 0x26661648d489327)) (q (w 0x1aac4a3884900f6 0x269e09986990d42 0x4cc4d380f71959 0x243c42140f7835a) (w 0x53c2d9854301ee 0x4fc005883d108e 0x6b409c8119022a 0x269e320884e81ef)))) (q (q (q (w 0x8ac4c9884101ee 0x36606c8649103e 0x2aa207bc2e305ed 0x46c47285ff1a76) (w 0x257a450c11b1142 0xb8418a8139071e 0x190441b438f8236 0x22821c7c38f1327)) (q (w 0x3641c788a186ee 0xe3e24c8cea81b3 0x1b6c24c89d50dc9 0xa0c19b820d19d6) (w 0x257c153802b0f3a 0x24946178317197a 0x46c187814f05c2 0x313457a87f69377))) (q (q (w 0x2f9447349bd935e 0xdf41c748e78916 0x53c63b8c4d0996 0xe721c7c11b061e) (w 0x27061aa82fb04fa 0x26f62a1811b1379 0xc5c4e5c05d099d 0x14cc6d049eb823e)) (q (w 0x85c6d087ac93e3 0x311a10bc1c70436 0x1494660421b89ba 0x2806324884093ef) (w 0x284629281b3193d 0xea2511c1b717a9 0xf0c20e801f0046 0x38464d43c3878a))))) (q (q (q (q (w 0x20f21e2ca0101b2 0x2c1e28a018c92 0x17b416a87b0878b 0x14cc62d8da1042e) (w 0x19243e887ad065e 0x1d6210bc0d901da 0xe74165873f04ea 0x241458b8667069a)) (q (w 0x19b43d481ad0f5e 0x9d62a18b4f0ade 0xd343acc1ad072d 0x1e2c0e8870c8f5f) (w 0xb1416b88431352 0x119c30f86270bda 0x36840d6857b0c1a 0x14cc32487d1100a))) (q (q (w 0x85c3af854304ea 0x36407280f101da 0x85e0058a01078a 0x9d61d183a50991) (w 0x85e10b86491ae5 0x133c3fb844b1261 0x150c07280f10262 0x31f437d8c968747)) (q (w 0x4642ea87230e9a 0x15ec64c83a3027a 0x2c324814f035a 0x150c07880ed0b66) (w 0x4f40398ce28747 0xe9626787f70896 0x85e06c83a3042d 0x207a1d1c11114b5)))) (q (q (q (w 0x37f210bc2170c92 0x183656683c58232 0x31fa37dc533139d 0x228410b474d8236) (w 0x31344e5838e842f 0x18ec10b438f8236 0x1d7e16b8626842f 0xe5c3d8c3730e7d)) (q (w 0x191440049a9873a 0x273e6d88d149397 0x2844500c641114d 0x358406c80ed1ae2) (w 0x85c005866f042e 0x28463ce8cea8cdf 0x132c26685411261 0x1a5e3ce86969263))) (q (q (w 0x1a5a51ac443168d 0x6b44e746978236 0xa9c34b86a119d6 0x46c1708c2f062e) (w 0x85c2d988c7109e 0x19bc06c80e501e2 0x3663208649029e 0x3162337c6391111)) (q (w 0x85c4c946978a5e 0x147434b499381b2 0x273e24b84ca8d2f 0x12646a04a3f8a8e) (w 0x296e0d88d6494a3 0x29b61be81fd1321 0x812538c0a10185 0x47c5684a9986ae)))))))) (q (q (q (q (q (q (q (w 0x2a6e1a687d8823f 0x1aa21dc43b0979 0x38443b4a25944a 0x226a43bc08b0fb2) (w 0x2b1e2f185ed1b92 0x7443ec8a1f05f5 0x10063778400943f 0x2c4a568c2e100d5)) (q (w 0x12da56bc2fb05ca 0x370415f4af58a3a 0x2cce1708bb0963f 0x20225acc11b1771) (w 0x3b409c80ed0232 0x2ec60d088e2971f 0x2f063038d770ee5 0x65a523c631148d))) (q (q (w 0x28c22b818f12d2 0x25a61f4862688af 0x2fda5eec11b137d 0x25a425c43838706) (w 0xe2414e4969897a 0xe263208844853b 0x199a5f2c0230219 0x2fc643b8bed869a)) (q (w 0x14945f6852510ed 0x2f9600c8be490ef 0x27cc22885d110ed 0x1e43af87949823) (w 0x12e425e813d07d2 0x67c08d813901c2 0x19144208ca70f6e 0xfa63f2897d0c22)))) (q (q (q (w 0x11cc31282b517ed 0xfa428e86611a1e 0x2d7c3f2897d0c22 0x1914198869a856b) (w 0x369215ac80f056a 0x11ec3ca43e98ad6 0x1a6e16282cf0c4a 0x327c534819b13e9)) (q (w 0x2ff23afc52509ba 0x2eb43d34c278a4a 0x329c64d80e1184e 0x4e40708b5c984f) (w 0xcc461387c5033e 0x1494653830f0236 0x19143e88bfc96bb 0xd025fecb5d0a4a))) (q (q (w 0x326c070813f00f2 0x2ff440e87c5033e 0xefc4bd4341994e 0x12f44b483eb057a) (w 0x368416a82690972 0xbdc07080ed0f6e 0xb84333834d0fca 0xaf632288411052)) (q (w 0x46c09c80e112d1 0x18440cf86451082 0x329c48587b705aa 0x210215ec7e5057a) (w 0x20a432280ed11c6 0x27b46b74969833e 0x19942f1830b0392 0x4e407083e912fa))))) (q (q (q (q (w 0x1914420811b033e 0x14bc687497b8fca 0x1e743504bfd8a3a 0x2f92613c0e501e2) (w 0x247c534855302d2 0x2b4a48fc52516be 0x1f8c3088be59722 0xb5426e8489149e)) (q (w 0x1bb2623c5251216 0x4f41ba8371184e 0x46c6178cc90272 0x13746194c2785c2) (w 0x17d41b64c4d8a4a 0x13f45bf86670692 0x80c50343498a4a 0x257c07084bc86db))) (q (q (w 0x317606d810c98b7 0x119249ec2031279 0x88c1ea8c5f8152 0xad615a88288447) (w 0x319e5fb83e91bd9 0x19941a68ad700d5 0x32a44f6842b0bc6 0x31ce00581d1082e)) (q (w 0x1eea63bc56513e5 0xd341ab86670a66 0x31ee320881300d6 0xb8463d86411151) (w 0x1cfc6bc86a09153 0x18d417182e5006e 0x167403587d905f6 0x37ca63dc5d103a2)))) (q (q (q (w 0x37fa63ec67f1b4a 0xe0c6cc4c838ad6 0x369c6d2851d0d76 0x2d7c3f6882d1906) (w 0x320e2b28da68707 0x38445fb89f30a3a 0x31f2646c82b190f 0x24f263ec6451b36)) (q (w 0x1f122cec1d10b3a 0x1ac1a68357194a 0x341a64ec2e1103a 0x32d631a8ca59992) (w 0x69c1ab8c7b10bd 0x9a416b803a98f7 0x32f64ad8d149973 0xe6a65fc50b0af9))) (q (q (w 0x32f41ba8cc7858e 0x2a8c3928a3899cb 0x33a64ad839c9473 0x102c58280750d49) (w 0x3b409f812d02b2 0x150c2bd84231546 0x2c4c27f87d482b3 0x1f5600584230af2)) (q (w 0x198c1a685e31449 0x2a6a512c1d10cce 0x35e406687d51626 0x22c0708a470996) (w 0x2c211857909fe 0x24d2045c1d10ba2 0xc843d48bf706ae 0xeb462d47d58a66)))))) (q (q (q (q (q (w 0x199c2f1834d0b3e 0x164c2ce87d50cc6 0x167664e88a90b96 0x1f5640e86451009) (w 0x17446a285331449 0x22e0d6808a926b 0x1f545eb8c7b1269 0xfa46f9459d8b3a)) (q (w 0xc8464143e997ee 0x200c5af83e908a2 0x181a190c7c9103a 0x24d63b58a89152e) (w 0x2a2462c85ff0d69 0x190414e882d17ee 0xa7641b87cd16be 0x2a2454b8bc10b3d))) (q (q (w 0xe0c2c984170406 0x17445d183750c82 0x1c542f1834d0eb2 0x2b345dd46b58cc6) (w 0xa7c65e811b0b2a 0x20043e2890b034e 0xa7465386b5118e 0x34f214ec3211746)) (q (w 0x20b42bc836f0406 0x316432081a717ee 0xe0a35ac8370f56 0x177e29d86410bbe) (w 0x1e9c512c3e911a1 0x13fc2ef8579034e 0x1c9465e45df8a66 0xc643d1837508d6)))) (q (q (q (w 0x17fc1e484c714c6 0x2e8c1018a890fb6 0x14ec22081a7118e 0x37bc11147a78a7a) (w 0x15f429d87a7117a 0x2b4c0d384730af2 0x14bc35a85df0f8a 0xa7427f85330a3a)) (q (w 0x19fa111c30f0642 0x29642ff8c7d18de 0x2fdc1c18b2f045a 0xe5c1ce836f0c82) (w 0xd3433185e30ba2 0x6b45af86671aea 0x207c1f48882853b 0xa7428e86450fa2))) (q (q (w 0x2404274429d96be 0x2862190c4470886 0xc843928b0512b6 0x15ec2bc84230a06) (w 0x69c43a88c70ba2 0x8b43ef4321853e 0x22f22efcb2f045b 0x1e8c24685df08fa)) (q (w 0xe7416282cf15f6 0x1c943b5895b0c0e 0xa7c43a88c70dfe 0x167c2c984e88bbf) (w 0x142c2be8421084a 0xc842a0853d0bbe 0x256a190c1a70ba2 0xb3c4ba839d118a))))) (q (q (q (q (w 0x177e0d38725160a 0x177c21084250b3d 0x12a22efc5d10b26 0x119c2ef88bd1bde) (w 0x2b4c29d85410a7a 0x147429785790afa 0x69c190890b09fe 0x213c41b8ca70f8a)) (q (w 0xa7446388751002 0x88e2ce82230faa 0x164c4f68b351729 0x2d344c981e11026) (w 0x2a8c1cb839d06f2 0x2c5c5a78bd906ae 0xa762a1842305da 0x8145a682f113d9))) (q (q (w 0x178c4f642f1873a 0xbc41a682ef0cd6 0x2614265863700b6 0x2cd467884970caa) (w 0x2d3c5ec800b0b26 0x108c2bc857b162e 0x19240f088130a86 0xa743d48da1053e)) (q (w 0x6b43a688050f92 0x15e40d387a8853b 0x150c14e84ff0a66 0x1c9a045c5430116) (w 0x2c14363829d86b2 0x242c14f82ef9942 0x15ec2bc842309fe 0x329c3d481a71546)))) (q (q (q (w 0x2d3c5ec87c91006 0x9da190c543162e 0x2c8c1d384a980ee 0x4542c986370b3b) (w 0x1ad63d686490f76 0xe9c0e6896104ed 0x164c31b80d51646 0x329c40f8649105a)) (q (w 0x132c1bc805b0d6a 0x125c32a894b130a 0x108c6508a3919e2 0x2f64005857b0af2) (w 0x17442a18b17169e 0x6b43a6808b0642 0xb1c5c7408b8446 0x21744558357073a))) (q (q (w 0x315206ac08b1022 0x80c08f85cf0dfa 0xb2c17088a912be 0xd34322839d1086) (w 0x3543dc85330cce 0x22c408885d1156 0xfa463b8da681ab 0x354646411f8fd2)) (q (w 0x22c0d687e916be 0xe741678b0481ab 0x1e5a111c3571546 0xd3439b839d059e) (w 0xccc19186670566 0x132c1b78111141e 0x33c46d084971296 0x13fc65082230f72))))))) (q (q (q (q (q (q (w 0x15e42bd84231086 0x193400582ed0e9a 0x204442e87e91156 0xbba111c543035a) (w 0x2c5c2bd84231546 0x242c14f82b38a86 0x1ee442e87e91156 0x88c41581ad194e)) (q (w 0x354459854310e6 0x3532045c08b035a 0x193415a8c731152 0x356045889b101e) (w 0xddc111cbed072d 0x2b340968068856b 0xbbe39f8ce880d3 0x420b81190749))) (q (q (w 0x2c5c17780690012 0x19d411688628013 0x164c1ce839706e6 0x131c11787da80d3) (w 0x178c09c813f13da 0xd344ad866b159a 0x151c2a4841700d2 0xefc694422d8012)) (q (w 0x8b4324889c8643 0x1edc14f82b51082 0x2fc44148ca71216 0x203c3f2889f10b2) (w 0x354453889b1bc6 0xb146ed422d8116 0xddc526839b113a 0x2b342638138874b)))) (q (q (q (w 0x1ad620b8901074f 0xf544d5821f05bd 0x11cc3058ddb1ba6 0xe6c1198862843f) (w 0x1ad45668675027e 0x105c034835112b6 0x151c10f889d0b26 0x21043cd80090a76)) (q (w 0x2ff43db8441074a 0x227c42c822d0a66 0x229c44d8de3101e 0x1d22034c08b01aa) (w 0x3565f88829194e 0x1a406a85330e91 0x22c407889b1bc6 0x31414d803a80d3))) (q (q (w 0xb143e986248077 0xd34135408b873a 0x1994176811c81ab 0xdbc21e421f8bda) (w 0x183c1ce8397058a 0xd342f6883718b2 0xe5c12f808a845b 0x2b4c20e897d0c22)) (q (w 0x25f2045c34d0bda 0x97e309860f1002 0xe7416289b30c49 0x17b4116808b04be) (w 0xd34297851d09fe 0x2892045cb83043e 0x69c3e287ab0e22 0x22c525422d8a66))))) (q (q (q (q (w 0x87c5c1800b045a 0x11ec16b803a8117 0x2344383897d0156 0x69c0d787ab0e22) (w 0x13fc0058a030336 0x22c525852f0a66 0xee0348b83043e 0x2ff408e87e507d1)) (q (w 0x1a42f68bbd0cca 0xb5c13c408b8076 0x87e5c18068823b 0x227c42c879b171d) (w 0x20a40cf87b7069a 0x32e2116c7b7101e 0x66c0d1879508f6 0x184c34d80ab073a))) (q (q (w 0x2ff43db822d12fa 0xd3410f85330a5e 0x203c3f280690bda 0x292c01d808b114e) (w 0x3284587403b80d2 0xe5c2bd84231092 0x150c1ce82cb059e 0xe7450e8d4880d3)) (q (w 0x2bc46a4408b834e 0x207450682b306f2 0x205440384c10d06 0x87e2b7803b034e) (w 0x1ce43508db51671 0x252c1bc81ad1b62 0x8b624b84cb022a 0x7d44f6802719c5)))) (q (q (q (w 0xc2c13d82830516 0x8b44018ab10212 0x1ea440a8807069a 0x6b42bd8ca1162e) (w 0x261402d894b06f2 0x204424b84cb022a 0x204c6618b3e84bf 0xbb410282170262)) (q (w 0x6b440a88070016 0x330c0168ce2842f 0xc2c0e485a713da 0x85c40183690212) (w 0x1ea412f839d169a 0x16c4a58379162e 0x125c2658115130a 0x108c2bd8ca119e2))) (q (q (w 0x326410f8815035a 0x28340058807103a 0x13042b7803b0d06 0x96c53242179022) (w 0xde402d82170b96 0x252c67089850996 0x15ec6508cf1092e 0x28340d68c990846)) (q (w 0x2c2608683103a 0x2054403856f0076 0x1d6a10bc21f1022 0x87e0d88ad514a6) (w 0x2d0c12fccef0a25 0x1ac56b87d884d7 0x1cc5a3406b83a2 0xa6e2ea8139027a)))))) (q (q (q (q (q (w 0x281216fc077150d 0x32842bd43a580ee 0xfa658b8a3907ab 0x15e42bb81af1609) (w 0x96a21ec00b04be 0x1a46d8838d0136 0x15ec2bc83790ba2 0x144e5a788c68137)) (q (w 0x335214dc29b0815 0x175438d87691676 0xa6c22184c9099e 0x15ec289850305be) (w 0x174413a84230af2 0x26fc2364577834e 0xa6c39885d50afa 0x32e214dc6f90816))) (q (q (w 0x444201446d8146 0x2ec45d68775109e 0x100e07081030216 0x19744be82d7182d) (w 0x169c0e484030616 0x109421088bd0f46 0x15f42ef846708d6 0x31ec41b829b0a16)) (q (w 0x21d4463880105be 0x15dc2a185410a7a 0x15bc01d800b0d06 0x100e0d382170ba2) (w 0x1a0c2898275087a 0x1d9221ec56f0076 0x265c67e8cc3005a 0x1ac1aa8993117a)))) (q (q (q (w 0x1c322bbc00b05da 0x6c43d185df859e 0xc2c0e4804302f2 0x15dc41b83690212) (w 0xbcc53245778f8a 0x167431b85930c17 0x252c670879b0136 0x46c08a8577162e)) (q (w 0x17442bc84ff09da 0x16c28982750806 0x276c24b84c90996 0x15bc01d8683087a) (w 0x15da04dc1ad042e 0x110c2678119022a 0x15e42bd8ca109fe 0x1a0c20182170ba2))) (q (q (w 0x26c13a856f0076 0x4241b487668137 0x6b404d443d8a66 0x15de0d684228137) (w 0x2bec581409b8136 0xa6c03b8ab7027e 0x29d441b429b8ba2 0x169a2cec1c903a2)) (q (w 0x9ac2be84250842 0x1f140d6829b0b3a 0x150429e8875118e 0x2c341809b0a86) (w 0x85c2e8856f0076 0x150c1f4409b8806 0xf5214dc1a704d7 0x8b403443e98a86))))) (q (q (q (q (w 0x125c2658119035a 0x177c3cb40698a86 0x10f418581b10392 0x1a4415810906d2) (w 0x2c2bc857b04be 0x1ee40d683e90a86 0xec34188b30536 0x85c455885d0ade)) (q (w 0x192442140698136 0x22cc03481e10e9a 0x26c2b7803b0d06 0xd64165839c80d3) (w 0x150c0d38422842f 0x150c2bb80688537 0x15bc01d86831166 0xabc30240698136))) (q (q (w 0x18b446b809b8cee 0x132c02d8d2e8807 0x11d422845778992 0x336417a44758902) (w 0x14f428185788b3b 0x1a648780688b4f 0x9aa16bc2d708ad 0x195448d426b8536)) (q (w 0x292c27f80d48537 0x3562f68bbd0d06 0x13f40a8854d04f1 0x1f4414288830a3a) (w 0x1a0c5af86451b4a 0x115e08d8bb6850b 0x133c2218503168d 0x140e2bd85790846)))) (q (q (q (w 0x348c2a6c46b197d 0x1a64355807b0a06 0x140e01480e3136a 0x325a27ac68309e9) (w 0x15ec2bc84cb092e 0x28a42618a148bbf 0x150429e86590c0e 0x1a843b587430bbe)) (q (w 0x1e7467586990d2a 0x3c4072837506e2 0x2eec617813d062e 0x1a4115800b0236) (w 0xb84187866d029e 0xe722efc1ad16b2 0x2acc354815b0162 0x53c528857b0af2))) (q (q (w 0x22aa0adc029061e 0x3540ee838313da 0x97436a86830c82 0x8ac2818acd0bae) (w 0x77609e802900d2 0x18463e689f10f55 0x184465388d10db1 0xdbc3418da517ee)) (q (w 0x53c0ee8ab3153a 0x1e740ad853b0052 0x177c08d8bbb027a 0x2c034822b061e) (w 0x125c51a415b835a 0x132c2bd85790846 0xe720eec513099e 0x33ac5b58db1115a))))))))) (q (q (q (q (q (q (q (q (w 0xc5c01983750d42 0xb846138c2f01ca 0x46c0d6830f029e 0x177e6a387268067) (w 0x1cbc357826700f6 0x16f44a188b30c6e 0x99e24c88c70456 0x172437f841f1bdd)) (q (w 0x99c45e820f0db6 0x7ec15383710792 0x332c1748a9d13c6 0x20dc55983690932) (w 0x150429e86fb0066 0x140c0ee87c50a76 0x384463879d0052 0x46c5dd874d027a))) (q (q (w 0xc3c0a7815b035a 0xce034822b0016 0x17020adc3bd07e1 0x38220eec6310986) (w 0x3c43544267864a 0x132c09c813d0932 0x16f626783cd04ea 0x4e424b80f1168d)) (q (w 0x108c2bc82750996 0x2d7c6cd82848b93 0x184601980690d06 0x133c23480530b91) (w 0x16f62bd85bd027a 0x4fc58280751929 0x17261e580ed0b4e 0x125c47d8b3519e1)))) (q (q (q (w 0x191430846598c62 0x140c24c8ab28c23 0x132c267802900a6 0x197613a813d0272) (w 0x76e50281db12c1 0x1c6c3b48b3b19a5 0x1a6e2c981db0d4a 0x2124357ca050d41)) (q (w 0x1cdc3cb87270162 0x8b4507839d058a 0x9d445987b91296 0x44448785130af6) (w 0x172467881190d36 0x1a411585bd022a 0x15ec211851304ea 0x132400583cb0af2))) (q (q (w 0x108c13a800b0cb2 0x8b628985790af6 0xacc3928af10115 0xfa421182750b4e) (w 0x351c3938b388117 0x18dc3738b230e6a 0x23f46f585fa8567 0xaca1e5c7cd1056)) (q (w 0x17fc1e584970b26 0x13b44a58ce106f2 0x119c04587ab19e2 0x207c2bc84ff0af6) (w 0x197408a8b1707d2 0x8ac13a84230016 0x1844289822d106e 0x1812116c03300d2))))) (q (q (q (q (w 0xf2e4a58ce106f2 0xbcc0ac877119e2 0x20b430888bd07d2 0x15e4211822d116a) (w 0x264c00582750af6 0xac3c78dac845b 0x4e409f84c70baa 0x39464242f38dc6)) (q (w 0x1a2179c2f301e2 0xa1629d8033050a 0xac37a45bd845a 0xcfc17281190162) (w 0x4e409f89c10546 0x3b43ac82fb05ee 0x171219fc85f06ae 0x18c426181dd177e))) (q (q (w 0x1bfc205876b05e6 0x184c05582c28b93 0x17ec10982d5070a 0x1bec5698b3f1166) (w 0x142c214842d0f8a 0x14ec034857d09fe 0x150c019884f1002 0x2e02055c41f045a)) (q (w 0x2140d888b3077a 0x1f143d18b3f05ba 0xcfc23584250842 0x21d42e480ab08ce) (w 0x8ac26085bd118e 0x150c4c9803300d2 0x2c64116853d0a82 0x2ae11685430066)))) (q (q (q (w 0x2ac42286451179 0xcc4c9822d0a86 0x2cd401c8b068157 0x47c2c989ed0b3e) (w 0x178c36c86830b4e 0x2d7c06a8ca70cc6 0x197403480ab0d06 0x108c176822b0016)) (q (w 0x1a4055857909fe 0x210a08fc033043a 0x13241bc85b90566 0x13b44a58ce11286) (w 0x33c40848369092e 0xfa458b808b0f5a 0x108c2bd8033109e 0x144c32e81150af2))) (q (q (w 0x8ac05582ed023e 0xc8a10ec00b00d2 0x1d641b789411256 0x1d72116c325069a) (w 0x27b412a8219028a 0x19a403785e30c36 0x40c0e4813f0cce 0x8b45d5830501c2)) (q (w 0x874159c3251912 0x15e432e84ff0222 0x8ac005811f0a26 0x47e05582ed00d2) (w 0x19a42f18aab13d9 0xa16142811e843b 0x3402074c12301d1 0x40c0f1841302ba)))))) (q (q (q (q (q (w 0x14bc5d5830515a6 0x3a4159822d0a3a 0x200442783251912 0x1a408f8543050a) (w 0x3a65e480ab0066 0x182a08fc0330712 0x33c44a58ce1055e 0x3a4423800b0116)) (q (w 0x108c2bc857b07d2 0x47e019811f109e 0x211408f8543134d 0x22f2019c0e90066) (w 0x144c32487bb0116 0xcc13380e90c8a 0x13a2045c0690156 0xcc04585430c8a))) (q (q (w 0x2c840a7403381d2 0xce0d680e90066 0x29444f588b70739 0x1c54676834d05c2) (w 0x53c2bc84ff177a 0x33b2045c5cb0b66 0x2ae2d984d10e9a 0x115c6d289f10f71)) (q (w 0x35429d87e91086 0x172c034822b0116 0x30d2045c6830066 0x264c045859911fa) (w 0x2612045c0330b96 0x3a624b8ce10b6a 0x22c019890f0155 0x47e3a688368117)))) (q (q (q (w 0xdd418b8a110279 0x26ec47680f101ca 0x2114416811b05c2 0x8ac4c9808b029e) (w 0xef42d7408b80d2 0x321a142c1e9045b 0x30343418b5f0fd2 0xace01985cb00d2)) (q (w 0xcc03482850155 0xe0a055c08b0566 0x22f2142c2ed0d06 0xa1608d828518fe) (w 0x12641078db913c5 0x1e742a085031566 0x4e409e865d0052 0x19044de88c70236))) (q (q (w 0x1a4115800b050a 0x22c1c4820f85da 0x15da142c0ab029e 0x96c3b884030796) (w 0x19742bd84230232 0x96e1f485431932 0x83c4238285109e 0x1a4115800b0156)) (q (w 0x6b404582ed029e 0x125c1bf8ce08117 0x108c0ac825e8157 0x5662a183d50af2) (w 0x83e48582d508f9 0x182a142c6450115 0x252c67080ab06f2 0x32642bd842302b2))))) (q (q (q (q (w 0x150c1f48b4f17b2 0x2c2cc828509a2 0x29720acc033035a 0x37c2868941031a) (w 0x63619281030246 0x1d74680807f0499 0xc9417581b9031a 0x14320c6c2671912)) (q (w 0xc94109821915f2 0x96a0c6c18d1912 0x6342e58861116a 0x564176864509a2) (w 0x15bc00582bf035a 0x22c01980690456 0xce0458649121e 0x1b3c34a88650d3d))) (q (q (w 0xb8c172811903be 0x4e44e082fb0546 0x3b41ce839705ee 0x368c09f406986ae) (w 0xd5c07680690117 0x226c49e882880d3 0x227c44e880f1082 0x210c43b881e82b3)) (q (w 0x1d7a0c6c68f100a 0x6340dcc68f0236 0x5660f0803302b2 0x6364208a4d1ac1) (w 0xcc44e803b101e 0x303c5ae41df83c2 0xd02126c68f0c9a 0x211c42187ad0012)))) (q (q (q (w 0x199c1a6824d100a 0x53c019890b053e 0x330429d8c9f0336 0x19340ac8ca70a4a) (w 0x1fb20acc1df0d1e 0x5643e487d11a6a 0x14943478cc10a76 0x171c0c6415983be)) (q (w 0xcc44e803b101e 0x6342928b7e831b 0x1eda0acc1590bda 0x1ac1a6835717f2) (w 0x105c5638b2f0856 0x2c2c981d1132e 0x243c44d418d8066 0xcc4078829031a))) (q (q (w 0xe7456687b0831b 0x77e0cf813f072e 0x66c597842b1985 0x10f40e485930b46) (w 0x424487830b1136 0x2c0ef87b706d2 0x3584407889f10b2 0x1a82126c0330076)) (q (w 0x1cfc12dcacd025a 0x67c1cb839d06e6 0x6c4487843c84cf 0x1e43ca82670f6e) (w 0x227c42c824d00ee 0xcc01d8d61101e 0x4fc56682ee849b 0x1edc0cf83510f36))))))) (q (q (q (q (q (q (w 0x203c44f8859087a 0x2c5c0048ab0850b 0x66c3cd813d098e 0x227c42c828504ee) (w 0xcc44d82ed101e 0xbbc1d3800884ef 0xace0cf83510f36 0xacc3db81b10879)) (q (w 0x226c13b80790f2a 0xf34126834d151e 0x3584407889f10b2 0x8b213bc0330076) (w 0x105c657889b0392 0x2484004422d8066 0x168c597819f06a2 0xa1421e822f0f6e))) (q (q (w 0x351c407889f10b2 0x8be019889b0b26 0x45403b86a112b5 0x42409c813f0f6e) (w 0x8bc0cd821d01c2 0x226c48087db0c06 0x9dc126834d151e 0x8b46b0889f10b2)) (q (w 0x876019880f0076 0x8be133825b12b5 0x24140cf82df0f36 0x35840c6822d043a) (w 0xec40785c70d06 0xcc42c889f113a 0x1e2443b87968077 0xef44bc418d8d1e)))) (q (q (q (w 0x17cc608421d8bda 0x200c6198b9116fe 0x1494347848909ba 0xb3c0da818c845b) (w 0x8b4333834d073a 0x14943478c9f0336 0x8b626e8ac8831b 0x1a3c6198b9108a1)) (q (w 0x27cc00486b8849b 0x9d42898c331722 0x8b412683410f36 0x7840c68645194e) (w 0x33040cd853b043a 0x1a3c26e8489193e 0x13040ac803b0a4a 0x256a004c0330c9a))) (q (q (w 0x18c1f6403b959a 0xb9434c415987ee 0x19cc10586370db6 0x6743ca418d918a) (w 0x1a3c6268c4683c3 0x1a3c37d8348843b 0x1edc4bd896884ef 0x229c15e853317fa)) (q (w 0xa16019889b1ac2 0x46c1bb8b931551 0x123439387948567 0x1a841f888491b62) (w 0x13243fd81150792 0xde444f88590996 0x24041e6818c857b 0x216415e867514b2))))) (q (q (q (q (w 0x1eda161c2b30b26 0xb0c47d84bd020e 0x8ac0138083077e 0xf343178ca4804f) (w 0xdcc52c89010cee 0x1fec65a42c386f2 0xbae2df84cf0992 0x1a843db819f03b5)) (q (w 0xcfe42c80cb141e 0x76c35080e50259 0x86455787950352 0x370c42c833f0efa) (w 0x168c1d682bc867f 0x33240eb80f10c6a 0x216419f8849128e 0x17141e683c91082))) (q (q (w 0xdcc1bc82c305d6 0x164c115889f0566 0xcfe1f584bc857b 0x63468380f10265) (w 0x296448081dd079a 0xde41b985930cea 0x1e540708df6831b 0xaf40378085067e)) (q (w 0x227c42c8027031a 0x14320eec22b0566 0x370c3be89410206 0x1f941928c891a02) (w 0x1e540d48af6867f 0x77415e806f010a 0x227c159818d004e 0x2a62013c22b10b2)))) (q (q (q (w 0xf34013890501da 0x63416182eb0b8a 0xdcc1bc833f1052 0x227c42c822b06de) (w 0xacc420866d0b26 0x45467a40278066 0x25743018cc90ff6 0x63633e8b1711be)) (q (w 0x776239847f0031 0x32b215ec19f1585 0x63646f818d01e2 0x7c179841f0815) (w 0x1b43ca80a90352 0x21641e484c3155e 0x11cc62f42f3913e 0x1bfc20f8d0f07ae))) (q (q (w 0x240463585ff0db6 0x15242a386fb05e6 0x1fc10c818d0a76 0x370c507877d009a) (w 0x8ac15e87b70fce 0x21042c9889f10b2 0xbce01380330566 0x1f9419f83850bc1)) (q (w 0xaf448282f2867f 0x2104013833f1052 0x226c142866d0566 0x240dc80278066) (w 0xa164e587d08373 0x330464f891f17c9 0xbb426e822d0912 0xaf63478c4d0a4a)))))) (q (q (q (q (q (w 0x1374660891f193d 0xa1415e821d106e 0x1a3c62685250372 0x357a0dcc009004e) (w 0x132c47584991992 0x27b421582f0843b 0x251c0eb812f0b46 0x1a8431b88491b62)) (q (w 0xf3410e8115098a 0xb0c33882eb0b8a 0xdcc2c982b3169e 0x30c413a421d86f2) (w 0x872006c489001a 0x14ec0cd827503b6 0x76e2c98cc1193e 0x335a0c6cb4f0319))) (q (q (w 0x2542c6848304ee 0x88c0cd81a917aa 0x1a3c292818d0a76 0x1a3c00681db05da) (w 0x2504485400d8a4a 0x30cc2aa8325083a 0x330408888e91b9e 0x13743af822d0912)) (q (w 0x6361b7868f0a4a 0xe6c2ff82c5149d 0x327c29d819b0cfa 0x8ac006818d1982) (w 0x24013868f0a4a 0x245a006c1b90566 0x137411684891866 0x340c6c68f0a4a)))) (q (q (q (w 0x632004c009004e 0xcc00482fd0b96 0x4641e684ce8013 0x9e24c8cc4801b) (w 0x1a20c6c1b7179d 0x149466f4069833e 0x28a433a84ce8373 0x220edc11b1552)) (q (w 0xb146014009921e 0xde408c8204843b 0x9d62aa8d988447 0x1374660822d1866) (w 0xcc44e85250d1e 0x351c55842778012 0x33942ca8acc850b 0x9da159c19f175a))) (q (q (w 0x228450042bd9326 0x9dc01986491082 0x77c08c813c8587 0xbbc5a041df833e) (w 0x1bc03b8a6f0d42 0x326c070813f1386 0x1e6c0138513162e 0x14ec1a0866d049a)) (q (w 0x3304244822d0336 0xcc326868f193e 0x137415e852504ee 0x239c6b840338586) (w 0x2eb40cd81a90f02 0xca126c11b11c6 0x83a019c2771896 0x1f42107c68f0912))))) (q (q (q (q (w 0x934292820f0c92 0x137464d80e10212 0x149413b82bd0066 0x1a7c37840338586) (w 0xddc402420f85a2 0x192c423424d903a 0x173c2e142779122 0x12aa15ec5db0bb2)) (q (w 0x7f421742c392e2 0xbae34888a483fb 0x229444387a51161 0x111431884c885df) (w 0x14646c442f196da 0xcfe28c8d5885e7 0x199c33189fb09f9 0x1e421a0c33f0a32))) (q (q (w 0x6760cd819d17a6 0x5744a0817b09f9 0x3694444417b864a 0x202c0bd883d181e) (w 0x25f41b3834d00f2 0x1e4428c86670fba 0x4f21a4c033036a 0x77c405437f8236)) (q (w 0x20f4322817b1112 0xd9c1a6834906fe 0x1f744be88511102 0x2f6c28c86670066) (w 0xcfc01987b3033a 0xbca0bdc5190682 0x13640bd887909ba 0x1e43e7417b85e6)))) (q (q (q (w 0x20940058826833b 0xcc005876283bf 0x8400b801d0fc2 0xd062ab886a867f) (w 0x290a1a4c8c10cf1 0x1cb4202437f89b2 0x7c01180190752 0x1744446438389b2)) (q (w 0x313a1c4c80d112a 0xbca1d3c15f0016 0x2a7c30a43cb8aa2 0x147c4e8437f86fe) (w 0x4f4014813887ab 0x8241e68a068053 0x7660ec85a08413 0x32624682db0191))) (q (q (w 0x4e409f804f1661 0xb453b43cd96ee 0x4fc25884ab009e 0x14c2e243eb8272) (w 0x100e3fd813d00a2 0xe6a202c2c91609 0x14467a44179616 0xc64014813d05ce)) (q (w 0x10be54e8417062a 0xddc21ec6430ee9 0x20fc005883c88af 0x5ee2aa817a88fb) (w 0x10ce206843319f5 0x130e005803310f5 0x77a262c6470fc1 0x1b92263c8270066)))))))) (q (q (q (q (q (q (w 0xf3c53b871d138a 0x2cbc140823489d3 0xb9c37241cd839a 0x181c594876b062e) (w 0x152a274c00709d2 0xddc47244ed920e 0x14363418a4a8a07 0x592289c1c50b5d)) (q (w 0x125425541658a56 0x15de0e2896a8a93 0xc222c6c5231475 0x167e0e2801d1682) (w 0x1f322d1c37b0a9d 0x38407a85051462 0x2d942e04505838a 0x14409d45b58b86))) (q (q (w 0x16f624580648b73 0x1a822e3c12b0281 0x1a622e4c0e701e6 0x23141cc45db81ca) (w 0x9f412243998b26 0xe5c1a188630466 0xc0088399073a 0x231457040118b26)) (q (w 0x351c55882338b26 0x27542788011067a 0x4e407280cf0c6e 0x29c2008c593027a) (w 0x173459a40cf80fa 0x3d444442458b26 0x233a1ccc83709c2 0x194c18384b90cbe)))) (q (q (q (w 0x288442744f18656 0x4243e289290c7e 0x222427084f101c2 0x2fca278c8cd106e) (w 0x233427082950606 0xa3c14c81c2852b 0x193c25d8b7904d2 0x20dc27083010c76)) (q (w 0x27d418341c39112 0x213a147c8370236 0x249c14783038c7e 0x20dc27882950386) (w 0x70e0d68889119a 0x2fbc1d68ad91165 0xc0440e8d0d0976 0x229c27089550392))) (q (q (w 0x233441b84f10386 0x12c2cd41c39112 0x7760ee83f6851f 0x4a609281290ee9) (w 0x233c3e283991265 0x260417c835701c2 0x72418182ed05c2 0x70e44488cd0386)) (q (w 0x145c56981290c29 0x4e214ac4d7122a 0xc0e0d0844f1516 0x384492864b109d) (w 0x1dd41ed83028733 0x20dc08481030f8a 0x72414a88a70732 0x38422c83bd09ae))))) (q (q (q (q (w 0xa564448783008e 0x12c181c0470975 0x4a626a81290733 0x233c2998bb90f89) (w 0x4a44538111106e 0x13c62608004889f 0x13c422784d7051d 0xa3e09488a7103a)) (q (w 0xa3c227c00503ed 0x20742608129114e 0x2074260844e8253 0x135c1cc428f852a) (w 0xc0a147c889051e 0x155c611430389aa 0x145c0818ad30eea 0x7dc25b84bb0a46))) (q (q (w 0x1dd2181c4d50606 0x7dc26a810309f6 0xa3c45383030096 0x12e44482950252) (w 0x305428b861515f9 0x1354181804b0972 0x2224094828f114e 0x37c3ba404b852a)) (q (w 0x13dc27c84d307b6 0x22f4268870481bf 0xeb445981c90c8e 0x12fa094c1c3052a) (w 0x4fc08880e101be 0x2b4c45381ab027a 0xfb4239848908fe 0x9a44798cfe81bf)))) (q (q (q (w 0x7dc5ab81f883ef 0x1dd406f83d907ce 0xfc042807f0f46 0x2bd446740df80de) (w 0xfdc1e9847f15a6 0x12c09480df07e6 0x222426b8889052a 0xf7403e83f08097)) (q (w 0x2b3467240df891a 0x7de31585a48253 0x1bcc08c86c105a1 0xa8c37686e50d42) (w 0x233a147c39d072e 0x12c44c82958066 0x12aa025c1c31112 0x147c25c41c39bd2))) (q (q (w 0xe66293861c8607 0xbea1eec1030971 0x225a227c27f04fa 0x1a2459e44bf8ab6) (w 0x103420a853889e3 0x1cb41e98018882b 0x13e628b8c5889ef 0x20d424e863d03bd)) (q (w 0x13ee3458b7a83bf 0x149456488e91981 0x240c41288350d1a 0x47a0efc64d03be) (w 0x209c31f881f0c72 0x47e0ef88290c7a 0x3164049848716c1 0x4320efc1b10c26)))))) (q (q (q (w 0x9fc1cb459b802a 0x178e0db85908bc3 0x13e22fdc14b02dd 0x166422c83fb122a) (w 0x116227cc4d50c8e 0x147c3d581a51a86 0x123423f878918b2 0x182e22c83fb08ce)) (q (w 0x1e24308c1ab027d 0x182c1fb806f010a 0x200c1de878301c2 0x182e323882d0b9e) (w 0x182c2ccc6470b31 0x13e4414460b89ae 0x4943bf44f98c16 0x12344c387888c17))) (q (w 0x122427f882908ce 0x2d4017813e8c37 0x17c42d4402f80ea 0x26c40cf83ea816b) (w 0x30ec7ab105e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,9335088446317437706327),(5,16979255381),(6,56631157776391),(7,140204712566957),(8,17282053283485685419283147776415940627),(9,1116993323036344440),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,6308945939),(20,2147663877),(23,360305563516649477),(25,139102516093015),(29,32038969464750270773895174),(32,118761216065669),(33,125355601207437),(34,4021732515179024228398),(36,7342691439533838475398),(37,139649050722388),(42,14508290530588405591506951),(43,8523726907),(50,1013430876867526816),(51,14942159959821339664390),(52,450407795049955357),(53,257522056647699677509469937670),(68,88255274419400942389723140),(69,270245116848013317),(70,1117016417612955768),(74,9335065933273747808416),(77,110621398517228527652814911),(78,53332622876701),(85,4685945929314257821783),(86,67102983767830900373586054),(87,572010485164728400),(89,151043193563002863555249766407),(90,15369535661),(92,8302034753247149006993),(94,17614360195764928077464284904494039061),(95,468430991934283783),(96,6494042131851214160008),(100,779210706197250184),(103,936836693155217543),(106,1148557008569114656),(108,1139537711398051893),(111,127006747533447),(116,4685945929314459148375),(123,32989308690452),(126,572024229395554336),(142,837766849014022289),(143,16711581748),(148,262463237633850772946902228998),(150,47830903455763),(153,55528894341140),(154,1116978477548609557),(160,549700692145365843807141281937),(161,436899746557763616),(162,1031427681043259561),(167,1491011),(169,722988418703555085364703068164),(171,140200551743650),(172,118761216049287),(173,1031441426616467592),(174,105015642783906),(175,981902380337037398),(176,572013783364026447),(178,8302034751047588905117),(189,9445872500154771120212),(195,68007870329103000978653317),(198,8302034753247350333585),(206,22541934690321),(220,139103590686933),(221,1013428127618597000),(222,125359158239381),(223,1139540462861156384),(224,6510051376),(225,9445872502344801468436),(230,3837386693621563334694),(233,3837377684775725506565),(236,3984965149814423920645),(237,4685941425714160517175),(238,981903479177019525),(239,72241361313134381284597812),(240,1008885487810912285),(242,125907236135081),(245,129757741392005),(246,828761848849604741),(249,810742502202318980),(250,1026915284316102788),(251,554002134573023268),(252,1026919682631049348),(254,2150098843603716459575852614696964),(256,17114824758),(258,262473816140686350512724017158),(260,56630687752199),(261,10846928735012546469894),(262,10847144907794660253702),(263,32038674262801896899411984),(264,10847144912193109417993),(267,24741763350557),(269,1031448024491663508),(270,97315302375479),(271,62870636630565721706995752),(273,21103644618593711066890286699850686484),(274,123709353934984),(275,1035923583082487942),(276,1035927981531652230),(278,139103322153165),(279,21103644583925042368377804664550244356),(281,468430992873742368),(286,262463237744594295481530769412),(288,722988418740655753939327975428),(289,34088820334630),(290,3800484196078147936288),(294,1144014372185038888),(301,122406949266705198939684868),(303,262471399174598936929398964252),(306,1144000075715485717),(307,2576128489248662461534013315137540),(309,314468810091766577251376955421),(310,1013428127954239645),(313,981899631423553588),(314,8486515706431924699238),(315,7181353014),(316,102266259734690),(322,2150192940044241205894887984447516),(326,105015642824869),(327,17614035677211874224287235610173915140),(329,1153060604975915181),(330,1144031411797172311),(331,1144045712428351662),(333,69825297342519),(334,3020136465),(340,30239925592079),(342,1216014784571498502),(345,3911007011441152860182),(346,9445872497399817494560),(348,1035932930072174726),(350,544994385696464934),(351,1035953269560516713),(352,572010484829167636),(353,414377898989232148),(363,5152286701149666038394332898271368),(367,22542136090629),(373,141304157642848),(375,1134981879599726676),(376,3837386685927398170694),(377,9445872500154973249752),(382,8486529217774857560160),(385,986407079945412756),(390,2751643665),(392,117110270566547),(397,2150173129678587115110931150110740),(400,120960574726277),(410,7969876198701979140116),(412,9150598491985956544632),(415,139102583545977),(416,9445746396616225120463),(418,418881500093194260),(420,4685968447862754230310),(429,572010484829167671),(433,633901773380000877872617373853),(438,463918595073040425),(447,1153045214095073300),(448,9150598490336890331256),(449,8302016736099391078562),(451,9408654724793481052317),(452,9150611998933997396054),(453,2150170653798360943369593620054020),(455,38387158331941710465400836),(456,1139529467276009619),(460,8302034749398522790045),(463,80273342496835),(465,828762940978290711),(466,29139809861637),(467,9335034403677772824780),(468,887298196832829572),(469,896305396087570564),(473,1459212463857246212),(474,1459221259950268420),(481,1031444175731146949),(482,47831507533831),(483,1026937276964839556),(485,9445872500154771898583),(486,32040260876468462656159764),(487,1468220762757849094),(488,1468229558850871302),(490,140202431127709),(494,990910679572979859),(495,127008023109777),(496,1040450275138724036),(497,1035945575865442438),(500,572010484829118496),(501,32039928803546090067722260),(508,4685950429614880497685),(509,125908511531215),(511,140754468577468),(512,33551602663459632861003820),(513,36573843430036157654892551),(514,262470492148165809932798926895),(515,77380587539275689678356637),(516,9335079443514820132892),(517,15053020595190753755202),(519,923326993851793540),(520,238718270792957957),(521,932334193106534532),(522,1135030266232430748),(523,279253416621113366),(524,986377388634980484),(525,127005875118215),(526,119860593524899),(529,53332622811168),(535,32038969469258819210313750),(537,76775497444672370961154222),(541,990909029768396941),(542,968354193227153534),(550,314470321470415540720478142508),(551,29140346839060),(552,981897982156013608),(553,968383332164452484),(554,8486475169086804394118),(555,7932757550916841234487),(556,125908847091925),(566,7674764365205163180177),(570,981899629007347752),(572,136349911810081),(574,1139528367697477686),(589,14351972260597132320786),(592,74961075454361527884324984),(596,468429889603969029),(599,4464598510126361813012),(607,138553566421078),(609,1139533859148005463),(610,15503482966),(611,1139528365549494324),(616,9371981942711529709673),(628,6328060360181297961070076001270360651977022056877330660638724),(630,262472306053458114634320543810),(631,14757823148216879308818),(632,1148544913673683120),(633,932341890627543180),(634,9408979010358152020125),(635,981902929958592674),(636,7933059317379904643124),(637,139104932765880),(641,69826370789398),(642,139099160354837),(646,140204712960188),(648,626465670110148971608518500514),(649,139103590449315),(676,50583239294995),(678,436891497200328721),(679,69826370846779),(694,1067443828376248418),(699,15369674915),(710,9445746394417000456352),(711,1153045214564909216),(714,30239321489415),(716,8412683670495607726132),(717,810733704834072711),(718,122105418761066291059302436),(719,959367887847710748),(721,69826370822199),(723,436899197472735261),(727,139103590449316),(730,98531513050719486512644174),(732,21441953300487),(734,1013430876867133585),(739,549710363957796167558135783569),(740,1824004582758588422),(745,10133676052),(746,1842020080779714564),(749,14499438108649581494276),(751,468429893160771601),(752,34088149164064),(753,77379554481080115716661393),(755,1139534415548506272),(756,200118431940652),(757,200118431744044),(759,15369609380),(764,1139536613564719249),(765,6936818032816577216652),(766,1135037413527748780),(770,1648378493358686254),(771,1648386740299874350),(773,7932910682650155450420),(774,122406949266710146943524885),(776,53327656263688),(778,123709488226454),(781,121510062096436),(782,54407417681187210439262260),(784,633900261816956547207403905144),(808,7563957791726800871560),(813,9482765990501347401810),(823,136903425769556),(832,96218610139281),(835,17249017982),(842,1751936540138848260),(843,9335047913926496256052),(844,1769950938648330244),(846,139103590326445),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,468429892288651341),(852,19948751844240868136501252),(854,3252489),(855,122406174444907307244519430),(856,3318025),(857,1148554259388268664),(859,4021795574921199894572),(860,981897982155915292),(861,9445872478711744676002),(862,3350799),(863,9298118379386046660742),(864,17593662578695),(865,14429438059),(866,25994340335139282386731012),(867,262470492037476332793191841836),(869,74961370777932934717407352),(870,32039744336098754493218836),(872,3252517),(873,247613700556247612757293187076),(875,756690505009790997),(878,3252519),(879,1148557009912430812),(881,3350823),(882,1769972931565568044),(884,1783483730447679532),(885,8301967182756507205777),(886,1819512527466643500),(887,1842030525603495980),(892,14352044320389790793794),(893,1139532766214004893),(894,468396903785209861),(895,14499618272979467206722),(896,14794766178158820032578),(898,468430992873914404),(901,3350845),(903,38085074311363111413989420),(905,29139474219027),(907,68916594074378699415814276),(908,3318085),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(921,572024229395554366),(924,3318097),(925,468400752277372945),(926,1837537925454839866),(927,1819512527466668073),(928,468400752277233669),(930,14942159958721828036612),(931,1139527816330977437),(932,123155772080161),(933,3318109),(934,69825498636343),(935,3318111),(936,14905446626656480796713),(938,136351858475049),(939,80273342496875),(940,6510067772),(941,756685010740740136),(942,1026900988382969956),(945,954843394345042004),(946,1643850149081956356),(951,138548264091780),(954,1143994578694602878),(955,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,1008886589873487968),(959,810728206269186100),(961,125908511531156),(962,657604719426961424),(966,31435797989182994966487072),(973,69822142816288),(974,47832446869511),(978,125909182619784),(983,12684369982),(990,262470492295739762522475110406),(991,97315302334496),(995,1013431976379072662),(997,824258248953725061),(999,15944260919304),(1003,15502852163),(1005,544992186539229222),(1007,544996034964398118),(1009,139103322087600),(1013,125908847075476),(1015,1139528917520195732),(1016,572010483016982557),(1017,9335169515514951745656),(1018,2150098844208105591415719610859524),(1019,572017632124526614),(1021,544992186538844167),(1023,118761551700173),(1028,2150098844208105591414070947512326),(1035,262474118076930293647676858374),(1041,1148557008569802909),(1048,860289795288826018),(1052,53330475188253),(1053,8412544059460069523593),(1060,1819524075560099884),(1065,1117012568181407864),(1067,1031448024222597253),(1069,140202833469609),(1071,29140279623709),(1075,85771570913308),(1076,113812608196743),(1079,1116972980930379896),(1081,121502545199136),(1097,15089679871965743341574),(1104,127002116546615),(1120,554003234286264358),(1124,279256165937225769),(1129,6936804533563372576901),(1130,51682885672982),(1131,69825297276990),(1132,46733271146546),(1133,46733271162933),(1134,46732801212438),(1136,21103644531929143198848045331077283846),(1137,47832447057940),(1138,572017629976780822),(1142,34088551882774),(1143,1139532216055480348),(1144,9445746397716005126301),(1145,1144045712428294318),(1146,118761551200389),(1147,118761551470725),(1148,3691421725),(1151,130306355789908),(1152,495453140528439366),(1156,7932847631706153353351),(1157,9445872497403442348194),(1158,16980418756),(1159,16980418773),(1160,1139534415614607388),(1161,29319587216278420849852428),(1162,123709555384525),(1164,4161241117),(1165,69827176415287),(1166,1153058408301502633),(1169,990910679573176468),(1170,30240126828564),(1172,16711139414),(1174,959370087072440467),(1175,69825297080375),(1176,252569087675446006927650267140),(1177,1139529467276009620),(1178,118479379365666524575940649),(1179,9445872500154973225117),(1180,1153060607593390268),(1181,1153060606586618013),(1182,32040371606481295364235305),(1183,1139511872942481556),(1185,1031427680908943508),(1186,9408979014205906002082),(1188,47834460618772),(1189,69825498669118),(1190,1153060608801546448),(1191,77380587521269540660576461),(1192,46733808001044),(1193,1153060607928737949),(1194,16711950520),(1195,1153052360450875589),(1196,77379554463061318557016224),(1197,1819512527667970077),(1199,32989040254996),(1201,972894631258988692),(1202,633901772974231069892522983478),(1203,69822679760934),(1205,15369674916),(1206,118761014722696),(1207,118761551667336),(1209,274854729019115366590001463342),(1210,53330475032593),(1211,1153051260939264175),(1214,1139514621721690274),(1215,1004372540053184550),(1216,32989040255012),(1217,32040223973969267557703684),(1218,572010484829143110),(1219,53332488618001),(1220,69822679744544),(1221,139102919516317),(1222,16980418765),(1223,468430989786751023),(1224,34088551882790),(1226,1139514621251829917),(1227,463926291520200745),(1228,53330475081745),(1229,1013430876934627488),(1230,846777897163399315),(1231,3837377660034230853670),(1232,1139511872942481541),(1233,69822679785510),(1234,54431530385428),(1236,14905541226988136898592),(1238,9445868003702574022860),(1239,572010484829044791),(1240,98966516178965),(1242,1787965337157812228),(1243,3726656680787848798228),(1244,6509723656),(1245,3763527634444456624148),(1246,1040401339421220919),(1247,53329065590801),(1248,29140078297108),(1251,46732935602212),(1252,1153061707440685213),(1254,851279847053607069),(1255,51683154124822),(1257,53332018757661),(1259,101167217877140),(1260,46732801359908),(1262,104466222637213),(1263,572008833883758630),(1264,29140078370836),(1266,436895898602283028),(1267,436900846605959197),(1268,1842018981268070406),(1270,544994935452770340),(1271,122602056810528),(1272,9445872493554681790621),(1274,9999482902),(1275,1153060607929073877),(1276,6715317457704702353462),(1278,30240126844950),(1279,9194176534),(1282,29139205685253),(1284,572010484829044787),(1285,7674624745369370738828),(1289,8117553784115428565140),(1290,4501469469831491633191),(1291,1148556458747240655),(1293,67102135271651103980306574),(1295,544758907138607916221928480809),(1297,9335065933273747398801),(1299,118211795779732),(1301,819740899793092629),(1302,936844940499099784),(1303,1013428126947508360),(1305,108312969494662),(1307,103366442524805),(1310,9445872500154570481824),(1311,69825095983126),(1312,9445746394417134698656),(1314,896273507364388902),(1316,846777897163235461),(1317,140754468774076),(1319,140753462108336),(1320,51682885427219),(1322,140753327890608),(1323,1031425481885515909),(1324,495453140528439334),(1325,76472675441733133644497041),(1327,66497856797758229383905413),(1328,4161085457),(1329,1071978770998018193),(1331,123709555261576),(1332,1139534415280119956),(1333,1876173),(1334,571987392802971689),(1335,1040455223477338247),(1336,7674566190327542120583),(1337,1747442840008957956),(1339,32039670540121858879045636),(1340,53332018438152),(1341,2576128491365168170659189658861612),(1342,382843355748802580),(1343,269900248446815801249853095980),(1344,752191854459879465),(1345,1787965339640979460),(1346,64079746868077093224218708),(1348,495452590638030889),(1350,8275485590897981956027835883208736),(1351,139103590645948),(1352,123709555245192),(1353,118209647976595),(1354,9335065932723052249140),(1355,463926292258414633),(1358,4161200147),(1360,53332421550148),(1362,572010485097603104),(1363,463918594066391081),(1364,47833453936695),(1366,127007955009590),(1368,32038784983802034472189980),(1369,207993875794555023565875363844),(1370,999917878961037335),(1371,468429889805295621),(1372,120960709206164),(1373,139102986543292),(1374,50583239319571),(1375,9335169515514481582200),(1376,3837386691973973729321),(1378,990910679572979869),(1380,139102718173389),(1381,1117015317564457080),(1382,1823994134915096582),(1383,69822679752751),(1384,454896551404675113),(1386,7674638256169058181253),(1389,122060287959175),(1390,136353871233078),(1391,1139536614907093149),(1393,136354073288824),(1394,53332488609824),(1395,441397847553171511),(1396,1139547608881946673),(1397,1117010915222388856),(1398,69827176046639),(1399,7969876220142590550098),(1400,69825296998447),(1401,16913195062),(1402,1139531116745236676),(1407,110621398422651286210592814),(1408,33539064520742),(1410,32039854998555396720312336),(1412,122408425186410819356295234),(1414,9150292210922579591288),(1416,125358754791478),(1417,3099395315889445421062),(1418,14429241398),(1419,8523595835),(1421,119688342092277903713206338),(1422,76472860098352545632034985),(1423,1139537160501665897),(1425,262462330902642123870004674578),(1426,436895898266763281),(1427,4685941425713019543593),(1428,468430992672219143),(1429,468430992873758767),(1430,46731995906053),(1431,486445391383175204),(1432,262473817100029646078455365636),(1433,463901001746030614),(1434,3837386691975785865248),(1435,1837514832556367876),(1439,486445941273698372),(1442,12684083232),(1443,2150165702038093121384051967574020),(1444,4021809092317285990449),(1445,7674633752568625479820),(1448,37935298805765),(1449,118760544542855),(1450,8412688191693260423366),(1451,972894630655205523),(1452,436896996302168093),(1453,549493036985049138),(1455,140754468643021),(1456,936844940499099788),(1457,7859141737249185743005),(1459,136903559659574),(1460,56628540227631),(1461,17614360195764928077450771906454241284),(1463,1765480330611507246),(1464,7674638256168252850309),(1465,999917878961578119),(1466,139103590686896),(1467,55531511914501),(1469,140754200207544),(1470,1035950524204638342),(1471,139104060448988),(1473,140754468774108),(1474,1026929028479910053),(1475,100616589066280),(1476,1067410293204492356),(1477,7342659926432953843847),(1478,7010591510958125006983),(1483,9335065929424920166576),(1484,7859128219301800099880),(1485,125908847100117),(1486,125909182677205),(1487,1153045214564901024),(1488,52232909922324),(1490,139103321890973),(1491,1035927981732978822),(1492,5704802357),(1494,1946337300),(1495,120960776315013),(1497,10000015382),(1498,53332018438166),(1499,29139205857302),(1500,53329870954518),(1501,6509740052),(1502,140204712960220),(1505,1153061707239112879),(1506,1153045214564942039),(1507,1031424932129874068),(1509,990910679572783237),(1510,15101255815),(1512,1035953266741813289),(1517,1153045214564941984),(1518,436896996302069777),(1519,1139534415280120004),(1520,1567305453124837404),(1521,1153061707440578750),(1523,29140413816852),(1524,46732801359901),(1525,46732935602205),(1527,125908578640020),(1530,1153061708313141438),(1533,1116968032187777040),(1534,9335061429123894853728),(1535,22542136016913),(1536,14227628085),(1537,69823015346224),(1538,1139547610023370909),(1539,382828510462582801),(1540,138550747259012),(1541,454892702174257172),(1545,1139547610023633044),(1548,6510313552),(1549,34087612186641),(1550,136904298922168),(1551,69827176546359),(1552,8302034751047790600349),(1554,16980418724),(1556,136904298971296),(1557,69822679760918),(1558,69822679785494),(1559,47832917008437),(1561,1153045214430691535),(1563,69826371108919),(1564,30240126771220),(1565,7969952820925654245509),(1566,441397847687389234),(1567,1153061707238989887),(1568,139102651064525),(1569,118761685901447),(1570,69824827285557),(1572,8744783630414852522182),(1575,981901280825409620),(1576,1135007170179031093),(1577,9408654726442077364369),(1579,10804707348),(1580,981897982156111924),(1582,810733704968315012),(1584,9150242661430939549736),(1585,2576128490155799620174094440783916),(1586,1062975418221822120),(1587,1153061706232332450),(1588,139104932896988),(1589,727940178971584252433408524294),(1590,1153058408301519017),(1592,959366236768223379),(1594,423386197889835030),(1596,1837537925454880826),(1600,454893802491289620),(1602,123616465476733269268643844),(1605,118211795656837),(1607,828762948495523990),(1608,828762948495548566),(1609,9445746396616225054880),(1612,69825498677335),(1613,139103322153108),(1615,1153045214430666912),(1617,123314344747336099095494722),(1620,4464575992129231691817),(1621,17114824806),(1622,454892702778163205),(1623,468430988847120391),(1624,1153060606787821713),(1625,1062975418221863080),(1627,1153060607526084765),(1629,5839044627),(1632,1153045214564942037),(1635,34088014913568),(1636,55528894382125),(1637,47832447107091),(1638,10773348927599706152964),(1639,14315123789751604518916),(1640,51682885427238),(1642,13429698115552707969092),(1643,981897982155816976),(1645,9445746397714998100125),(1646,1139534415213011140),(1647,139103590686940),(1648,69826371084375),(1650,14905446623357140467741),(1651,46733271195701),(1653,252559716987521837668862312452),(1654,8486529194685113376822),(1657,963887429252317270),(1658,262463237744553761983627837444),(1659,2150158271677774314969489413120046),(1660,8412679160296561352741),(1663,130855843766437),(1664,855785096552456327),(1665,136901412503606),(1667,262460819745340580137078677510),(1670,16711139430),(1671,1008926177124515936),(1672,136351723798648),(1673,17614360195764928077432756408097587204),(1674,14905446626106859135008),(1675,4058752127205888016406),(1676,1153060608197394608),(1679,103915929854108),(1681,119687567288493311217205314),(1682,1648378493358686257),(1683,8117540287063663362181),(1688,463904850171043881),(1689,46732801130504),(1691,4464575966839121977352),(1692,4685972946511357853718),(1695,9408843893572164190248),(1697,121502545084448),(1699,468429893160902701),(1700,6510067760),(1703,441403896880578610),(1707,1842030525804879918),(1713,1157564204535513140),(1715,14905541229190247309356),(1717,22541464928263),(1718,1319609671501783044),(1725,34088014839825),(1726,15369412741),(1727,107764219936820),(1728,855785096552431751),(1730,1819512527802261548),(1731,1148556447135899687),(1734,16912932990),(1735,16912465974),(1736,139102986404013),(1737,3689691126247949647876),(1739,138553096519884),(1740,1035947774888738918),(1744,9445872497402972487837),(1746,140754602934447),(1747,9408979010358152175778),(1748,9445746396616225063069),(1752,1819512527668027438),(1753,138550545391637),(1758,6862949995027451101320),(1760,16980418723),(1763,572013781216305193),(1765,486445391383273513),(1766,53329065574417),(1768,1139540462795194525),(1770,3874271165776117669908),(1772,140751381332143),(1775,436900846203306001),(1788,2751627281),(1789,262463237855265752722788368388),(1792,2150158270771006118239079124811820),(1793,9445872500151751557277),(1795,1139511872942481555),(1797,1139547610023633080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc1d684890375 0x131c4d8813f0962 0x1eac0cf811f1066 0x193e4c587aa8377) (w 0x20cc263857d0a12 0x16642634659823e 0x2e0a2ccc11f1066 0x16642f686290c36)) (q (w 0x1e240d786588cbb 0x11fc239848d18b2 0x16645ba882908ce 0x20cc26384f9104a) (w 0x18b460f4659823e 0x1eac4d8881f13ca 0x13e4412898b0c96 0x1a0c41b8b751052))) (q (q (w 0x196431185ff0cba 0x20cc26385990bda 0x55429b4671823e 0xd3413f86691562) (w 0x168c6a48397159e 0x131a29bc1ad06ee 0x1a6e08f88330c96 0x19c42ff882f0a6d)) (q (w 0x207c2f686590c46 0x13e432e8683106e 0x16642638b751052 0x263434d811f1066) (w 0x159c62c44f98b32 0xf046bf45378ac6 0xe6a1e0c5990b2e 0x13641e54659835e)))) (q (q (q (w 0x20cc26388291ac6 0x35441b465d823e 0x6bc40f865906ee 0x18545b9860a8cb3) (w 0x13dc62c83f508c2 0x14a426c84890f9a 0x122466f86718c3e 0xf044148d630cba)) (q (w 0x20cc26385990bda 0x192c32c43c1823e 0xb743c483c10cb3 0x17b427c82c51966) (w 0x47c41984c70b32 0x11641fd86968783 0x13e608f8833098e 0x6fa2ccc5ed1965))) (q (q (w 0x196426341bf8bda 0x1e24162811f1066 0x1974338465985ba 0x186c26388291ac6) (w 0x6fc32c811f1066 0x7ac16e87890352 0x7ae2f682c50b32 0x1c8a2ccc6310cb5)) (q (w 0x170c2da805d1126 0x111433a85990b82 0x186c2be85790c52 0x17b41e084c109fe) (w 0x20940f58b751052 0x191c416822b09f2 0x19a408f8833098e 0x1d043a245998bda))))) (q (q (q (q (w 0x12c411d82350dda 0xeb40e4827b092a 0x16a42d58c650cb6 0x13fc401882f1042) (w 0xde42cc81bf1496 0xd3441b833706ee 0x17b41ce80d50736 0x7ac5ba88290782)) (q (w 0x20a20dfc4f9104a 0x16660f58b75035a 0x1e242fc898b18b1 0x1eac67b844108d2) (w 0x2c5c211857b15e2 0x131c417882113ce 0x35441b8aa5037e 0x7ac5ba88290b32))) (q (q (w 0x47c41984f9104a 0x307c325881e8c37 0xdc4c1462d8c5a 0x196625384ab0842) (w 0x15c431185ff0c5a 0x196e2a2882f08ce 0x12962528b511305 0x262c3e681df14b5)) (q (w 0x77e08f8833098e 0xb341648d670d8d 0x12340ef86228ce3 0x12b407086710f12) (w 0x131c41788210c5a 0x9ca0efc11f1066 0x77c2ff862308fe 0x2c243d5898b094a)))) (q (q (q (w 0x350c2be85070a12 0x131c41788210cb6 0x151408f8833154a 0x6fc06a88370c36) (w 0x7ac5ba88290b32 0x165c2f684f9104a 0x1eac284861c837f 0xeec04b843e83bf)) (q (w 0x33dc6a3839c812f 0x20dc2808b1714f6 0x14ec2b485790af6 0x2cd42e282ab015a) (w 0x19441481af1202 0xf241e0882f1042 0xf64416859307a6 0x107c3c481bf1056))) (q (q (w 0x5240928c41104a 0x17cc29a80970efe 0x1f344c584f708fe 0x47c41984c707b6) (w 0x1bfc53d8b6e815b 0x2cfa0d7c5790a02 0x2c6c35b89b50762 0x6bc3218837154a)) (q (w 0x240459a82330bbe 0x66c0d988290806 0x25c3bf80cb015a 0x17cc6208535104a) (w 0x262c27b841f08fe 0xf043e6882f1042 0x20b42c983db0792 0x47c41984c707b2)))))) (q (q (q (q (q (w 0x2b63c481bf1056 0x20bc410854d1611 0x2a542c340cb8346 0x20a46b1848909b2) (w 0x6be08f8833098e 0x20bc1cb80cb12b5 0xf4c29d81af034a 0xf6441686030cea)) (q (w 0x32e08f8833098e 0x13dc0f5c04909f9 0x1f344128c41096e 0x47c41984c707b6) (w 0x32e06587aa84e7 0x131c0658643106d 0xf04480811f1066 0x20b41e481bf1056))) (q (q (w 0x47c41984c707b2 0x135c1398ab88197 0x279c2bc882509fe 0x131c1e981af034a) (w 0x279a139c11f1066 0x31044148825034a 0x32c13985370ab6 0x20cc26380ad0f56)) (q (w 0x207a056c789023e 0x20dc401869b164e 0x20b41e083c90c86 0x47c41984c707b2) (w 0x188c2b682508197 0x7ec06582dd010a 0xf0448085c50bfe 0xf6441685930792)))) (q (q (q (w 0x20ac08f8833098e 0x2b6056848d037e 0x20a4206855b035d 0x32e08f8833098e) (w 0x209429684ff0375 0x31641a088290a4a 0x13646b1865d0196 0x47c41984c71052)) (q (w 0x20cc32184c68197 0x20b20d2c837023e 0x15140ef41af8c8e 0x107c0aa81bb813a) (w 0x32c2638c41104a 0x182a139c11f1066 0x2d121ddc4d315b6 0x192c40f866906ee))) (q (q (w 0x20cc06584c7035a 0x2bfc6a344a5823e 0x33da27cc35d04b2 0x1dac27c839d0592) (w 0x1be437f8b050e06 0x129227cc57b162e 0x17cc13987ab0a6a 0x2743274273834a)) (q (w 0x20cc06584c7094b 0x5340ef4537823e 0x77e29d854509fa 0xeea29bc0cb0a6e) (w 0x158c1dd454d8a76 0x131c056882509ae 0x30622b4c11f1066 0x14dc2b6c5070d4e))))) (q (q (q (q (w 0x6fc41583c10ad2 0x15b441545378196 0x15a60df83c10196 0x12942b481df0195) (w 0x47c41980cb098e 0x209426b8bae83bf 0x20cc263853703be 0x15a40dd41df823e)) (q (w 0x1a5c29088250f56 0x9cc62c80cb034a 0x6941398c5903be 0x6ee020854c834b) (w 0x26c40d085090799 0x1b020efc82f0f56 0x2c6c58289b51506 0x15f41e686a701ce))) (q (q (w 0x32a139cb770a7e 0x164c2da44a5835a 0x298c1ef85ff105a 0x26d21efc4410982) (w 0x180c54e809f005e 0x164c2da84030cea 0xf7c3c481af0e3e 0x141c35e8b1b0e3e)) (q (w 0x129413985711946 0x20840dd84d7104a 0x20ac26384c1105e 0x6942398441015a) (w 0x20cc0df80cb0782 0x20dc325881f023e 0x47c41984c70c86 0x55414d84f8835f)))) (q (q (q (w 0x1104415882f1042 0x6fc1e08423034a 0x349c1dd41bb8196 0x6ec0ef882509ae) (w 0x1e240d5857909fe 0x1104056882b14c6 0x190c41b81bf08e6 0x47c41984c7034a)) (q (w 0x17fc61b40ad8196 0x131c3218837015a 0x192c40f811f1066 0x6bc08f8833098e) (w 0x47c41984c70ace 0x26c33d40ad834a 0x32e0d885c68137 0x47e0798a77094d))) (q (q (w 0x166a056c0ad1069 0x7ac25b401b8036 0x6be1bb8758834b 0x6bc0ddc27f0735) (w 0x6b40dfc377085e 0x31605080c483bf 0x2d7a0f5c27f085d 0xddc4ba42738d06)) (q (w 0x2cac2018cf48537 0x3c42ed43bb8b26 0xbc622182f08783 0xa461a382911061) (w 0x2814078802b1249 0xf7e24080ce868f 0xeca252c0ed0f69 0x1d842f443b3805a))))))) (q (q (q (q (q (q (w 0x15546cb44c78d3e 0xb3c11c44f99336 0x1e42e682030a6f 0x213440d81b50f42) (w 0x22ec2c1863f123a 0x302a2a6c5850c76 0x311444b456981da 0x213431c863d119e)) (q (w 0x20d42b4881b18da 0x1f0c2c185850a9a 0xff4287454d8a4e 0xcc42843fd8a2a) (w 0x37043fe450f90e2 0xf0e1e185a88a2b 0x15a6442800b1129 0x1f3a05ac3bd0169))) (q (q (w 0xf144da456d81da 0x18bc4b3458385be 0x2aa42db83188b33 0x4bc1cb459b8236) (w 0x47e08f84b08b6f 0x171e28b852310a5 0x6522edc11b0631 0x14945fe45e98296)) (q (w 0x262d980088c17 0x288a30dc1b50dd5 0x137448a461d8a5a 0x16f60da85bc8c5b) (w 0x131a203cdc1080d 0x176420044c78bae 0x5060d881408803 0x10ca1c1c41d0705)))) (q (q (q (w 0x17340e644338872 0x175e0728712839b 0x101220bc375082d 0x173449e426384c6) (w 0x98e1318cf6880b 0xeea201c5cb0805 0x172c45843bb8b96 0x1224278464f9176)) (q (w 0x2c366884c89e3 0x2284467465b829e 0x19760058641109a 0x1f0c467885b1399) (w 0x1976324865c8ce3 0x19d628d855511e1 0x1c45d83770b35 0x36cc33889428b37))) (q (q (w 0x19c63fe80e101de 0x464214802d1b25 0x12ac256813f022a 0x1244077819f175a) (w 0x2ae2a380aa8cf7 0x151e0708bc71b65 0x2ac2a381610635 0x15bc32288cf0cf6)) (q (w 0x21c446185970922 0x197445d85cf1036 0x166a055c00b000e 0x2c055884d0cba) (w 0x584338865a82c3 0x22ec2e7881b0156 0x1974003800b1186 0x2c32780068157))))) (q (q (q (q (w 0x174440d40ab8156 0x255c4d641619162 0x151e324884c8637 0x166e055800b1142) (w 0x2c46786410155 0x11dc23240ab8b36 0x226c4cb889c8b37 0x1976005887c8cb7)) (q (w 0x45c4f44671911a 0x10fa33dc13f027a 0x168204cc0990bee 0x24c1ef45a184fa) (w 0x17de08084b887bf 0x21fa34bc48f1695 0x211234dc00b0066 0x2e8427646a78c96))) (q (q (w 0x324c13a858a8d6b 0x22e434684df0a5a 0x223c005887f0d36 0x11c62388d9884eb) (w 0x1ffc13a858105e6 0x1a6c45c84df0d1a 0x36a4447800b10fe 0x22e426f852d0d1a)) (q (w 0x223c005887f0d36 0x1622179c55b04eb 0x14b40d9898b08e2 0x15446cc447184ea) (w 0x11c613a84710aae 0x11c417981b302c9 0xbcc26c827485e7 0x1ecc00487c284eb)))) (q (q (q (w 0x206c019880a8013 0x20d462284be85e7 0x138c175865288e3 0x11c446744bf8ade) (w 0x9244b545519852 0x33042a688b105de 0x18e446784711852 0xca4426832b110e)) (q (w 0x206c2b782eb097e 0x6cc31c855085d7 0x20d41758beb0f86 0x12fc194884d0656) (w 0x10dc5aa42eb9036 0x80c2ed432987da 0x233c45d889706ee 0xbac31c863b0c7a))) (q (q (w 0x11c631f884c85d7 0x149c5e542eb85d6 0x34461e8a9c897f 0x1b3c34f869505ce) (w 0x2cfc01a82870482 0x13da01ac5930e0a 0x146c27e40d182ca 0x145c5ce4241829a)) (q (w 0x15460d587a08a9b 0x1d622c0c5bf0fed 0x10bc2c4cd4904fe 0x7a46de458b835a) (w 0x27b410188b11036 0x32ac66581fb0ffa 0x1f0c559838704e2 0xa0c1ac828b106a)))))) (q (q (q (q (q (w 0x1ff4438827b06aa 0x3945584271800e 0x9c437686a1159a 0xdc41ba88711186) (w 0x83439e8a1484e3 0xba426682310a7a 0x1b7424c8ccb14a2 0x1bb437486ef0d42)) (q (w 0x9c41ce837106ea 0xa409e806f0f3a 0x162c09c81df119e 0x6b446188710236) (w 0xe1c0d886808463 0x38c07287c3106a 0x206c3d086a90ffa 0x8c413d82cb0e4e))) (q (q (w 0x1bc3ce8271073a 0x4e4467813d0052 0x230c0d681df0b16 0x31e2118c11b10e2) (w 0x24406442718686 0xbac05588ca8193 0x26d46918aee870f 0x464037802d0a0e)) (q (w 0x4e409f84ab022a 0x21c44618949075a 0x130424e84e50922 0x2d1a2c5c387114a) (w 0x15e402d84430a02 0x1324211857b11aa 0x229424888711186 0x4f2221c0f3070e)))) (q (q (q (w 0x12442ea8c851262 0x110c2a0853d151a 0x230c2c580f301ce 0xe1c452849110e2) (w 0x110e1c388a5035a 0x18fc22144918c72 0xd6c467458b909a 0xe1c452849106b7)) (q (w 0x26f446743878b16 0x213444b88a50c82 0x2fbc324878309ba 0x2043b781f30206) (w 0xef406f80b512d6 0x206c2e788bb02c2 0x19044d788ce816b 0x225c1e48649109a))) (q (q (w 0xfdc17783f109ae 0x58424e83bd016a 0x12342e788bb0ba2 0x191c44b40b59036) (w 0x2d4443844301bf 0x206c2e788bb0c9a 0x19245ee884c816b 0x2d43d08489114a)) (q (w 0xbbe40d85cf1176 0x213405a8bdd0f41 0x206c2e788bb0c92 0x13741f08d96816b) (w 0xbbc05a88a50a9a 0xe1c44383bd14d6 0x206c2e788bb02c2 0x206c2e788bb01be))))) (q (q (q (q (w 0x2b340898138816b 0x67c16f8ce50d42 0x58603a82d081bf 0x2b3437882ef827e) (w 0x2b3c4ad869f0d42 0xd6408b81131312 0x6b40d781df06a2 0x53c1a38dfa87c3)) (q (w 0x37c1f043f7861e 0xc3c0a781df022e 0x1b8c3b98d2481bf 0x15c399820d841a) (w 0x9fc558833d1602 0x53c0ef811707ee 0x2a744c48acf061e 0x37c0d681af06ee))) (q (q (w 0xf862e58b3e83bf 0x29ca1fbc6891981 0xb6c08e44438df2 0x12460488a0a823b) (w 0x56e246808502b5 0xc622c5c3750d3d 0x80c2e78b27156a 0x6cc1cc45d586ee)) (q (w 0x136406845db8ac2 0x46c69c8cd081a3 0x222c04e87b48d03 0x1b66347894c8d9b) (w 0x11dc33f82910c49 0x14a40af855d0c1e 0x337c2f68a4b0a32 0x190444742918fc2)))) (q (q (q (w 0x1b9e22485c08cff 0x1bae28c852902bd 0x1bd62a9855d02bd 0xddc10185990cf1) (w 0x1afe08186be8b33 0x110a37cc11316d5 0x1bbc1384443806e 0x2d82138c3430ce6)) (q (w 0x28c0d8819502ce 0xd0e347894e832b 0x284a32ec0330cb9 0x6c41ef46738a3e) (w 0x121c2f9843e87bf 0x225c1c38886887f 0x1c0e5bb8b30890f 0x25645be80631521))) (q (q (w 0x2c44440638912 0x8da383c6391252 0x45c47089250262 0x2644599837b0226) (w 0x1554120470d8406 0x81c4c782b08483 0x81e1be82a90c06 0x344a154c3471505)) (q (w 0xb844768317054e 0x1c4629189228563 0xe2a389c3d707d9 0x124c0168421022e) (w 0x4e42be813f092a 0x3bc4f289d313ce 0x15f21c5c1a10a12 0x2b941e64715888a)))))))) (q (q (q (q (q (q (q (w 0x64c231818e8e37 0x1ed4603879288c7 0x2222391c879101a 0x1f82396c8990156) (w 0x1eca397c7dd0156 0x313a398c7b50156 0xc8a39ac15f0156 0x1c4202fc06100be)) (q (w 0x2ac43f471189ba 0x1aec0564737911e 0x1cf601e84128d77 0x223a12fc42304bd) (w 0x130c445469b8d36 0x197632e888c8e83 0x27b4382842b0765 0x1d0e1a78ce68767))) (q (q (w 0x1d163cd8db11351 0x222a3acc2eb1149 0x14b4335475f8016 0xcb6176832c8cd7) (w 0x1d9e3d9800b0f69 0x62002c0050159 0x313a3b4c52b0a36 0x2a123bfc5210a6a)) (q (w 0xe1a3c4c7b3020a 0x14b42f1478f8016 0x1e5e081830a8bc7 0x21ea29ec53d139d) (w 0xa6c3c8475f8ebe 0x1e9e29987b48537 0xe1a3d5c37714c1 0xe1e43d888b0ebe)))) (q (q (q (w 0x21e23d8c1131775 0x1c6a26dc4e109b6 0x343a3e6c1a10a12 0x2a0c47647d38ac6) (w 0xcac05647d598c6 0x1f962ad888c8fb3 0x92c527855f052d 0x6c68f8b7d044a)) (q (w 0x12e43338c9f02d2 0x17cc1e341698a4a 0x1fc5bf8b831522 0x18c1f1857f002a) (w 0x18f40b48b1d08b6 0x138c48e89550c76 0x155400f40638d22 0x18a415b88f282d3))) (q (q (w 0x5a41dc84390636 0x18ec03f8a9114ce 0x18c24484e30d22 0x155401140638c72) (w 0xa5c21c826f0752 0x1041258a4f14aa 0x18c5be8a6707da 0x255424486390c76)) (q (w 0x18e27186910c7a 0x1184533824b149d 0x138c4aa806308b6 0xcac60e40638d22) (w 0x24dc3b34169815a 0x18fc31e847d11f2 0x138c03182eb0d1a 0x219a0b4c4e302d2))))) (q (q (q (q (w 0x1a344fb4225833e 0x18c2b781690eb2 0x5a61b8858a80c7 0x12e2125c5331795) (w 0x2dc2195c51d034a 0x15ac69f4461823a 0x15fe51b80ac8ad7 0x274c284814307d5)) (q (w 0x162e40a87a90dae 0x1ea23f3c12509a5 0x2e6408080ad11f2 0x2b23f4c64b100a) (w 0x120c1a141098212 0x1e1c23a821e8907 0x11d640389b500ea 0x11423f6c78f1019))) (q (q (w 0x380417b47ff8ace 0xe5c1ce82a31382 0x230c01988809003 0x140c2df86809007) (w 0x2c43f811b03b6 0x187c2ff850283b7 0x1d343a0868f0912 0x172c47f811b0982)) (q (w 0x2284005887f03b6 0x67c07689c083b7 0x24c5b08994903f 0x179c33a8c4f1276) (w 0x6d43ee848f0d1e 0x2b2410c1551222 0x78c056436586ca 0xc1618280ac83c7)))) (q (q (q (w 0x2b2184c3090159 0xc9c05641ed83da 0xc2e18580ac864f 0x432412c8d30159) (w 0x414056410d85da 0x3fe07f80ac820b 0x2b2081c1030159 0x42c05642ff85fe)) (q (w 0xc0618080ac8217 0x2b20f3c1e70159 0xd7c0564325864a 0xd861b080ac86bf) (w 0x2b20f4c1e90159 0x7c405641ef83de 0xcce176833283e3 0x7ca197c2ed065d))) (q (q (w 0xbb40fc41f385da 0xda61b480ac83f3 0x2b21b3c3670159 0x26840564827927e) (w 0x20ae4e680ac9053 0x2b2416ca490159 0x275c05642938526 0x20c64be80ac905f)) (q (w 0x2b2419ca570159 0x20ec05648359526 0x3e00780ac906f 0x2b241dc8f70159) (w 0x254c056485b96c6 0x219660280ac90c7 0x2b2411c8230159 0x322c056486798e2)))))) (q (q (q (q (q (w 0x21de62980ac90d7 0x2b2441cadf0159 0x2e940564893996e 0x22b66d380ac9153) (w 0x2b245bc99d0159 0xc1c0564145828a 0x144628880ac860f 0x2b234ec69d0159)) (q (w 0x35f405648c59c0e 0x36617680d891a3 0x2b2469c9450159 0x167c05648d59216) (w 0x237e1768c5c8b3f 0x2b21eec3dd0159 0x24b405648e196ae 0x6e176801a91cf))) (q (q (w 0x2b2176c7cb0159 0xc8405647978f2e 0x1afe35f80ac8643 0x2b23c4c7890159) (w 0x254465640ad958a 0x18d44ec47cb8762 0xb401588e9895a 0x221431d887e805b)) (q (w 0x23c608b8d6a91d7 0x48e09381230eed 0xb8418b8a6d0479 0x10460788410847b) (w 0x72c4c8837b0479 0x44c350423d839e 0x23ac005888e86f7 0x23ce1af830a91d7)))) (q (q (q (w 0x4b247bc559173d 0x1ba41e289b5159a 0x1e6c16f83731092 0x23ee0d38839042e) (w 0x4b247ec42314f5 0x21b42c1490181c6 0x69401149019202 0x43430a84d30042)) (q (w 0x18b426c8baf11be 0x330434786be834b 0x6962ad8bcd034a 0x12e40d2848904d9) (w 0x49430a41a589b2 0x69429185170046 0xfbc5b9873c84db 0x23d420944b5896a))) (q (q (w 0x1ff225ac3d3096a 0x155c5e684b50a4a 0x13640d2826d0912 0x149428b85231b2e) (w 0x14a427b41a5834a 0x6cc66d426d8a32 0x80c3408d16896b 0xc4c3198ac08aaf)) (q (w 0xa0614085a08627 0x1f02189c2030625 0x11ac01745a18e62 0x2262017c2d1013e) (w 0x7ca0d7c639035e 0x16a425d80470532 0x1e9c44b462d8b5a 0x7a42d8468186ae))))) (q (q (q (q (w 0x1ed433588968e7b 0xd22335c34d06ae 0xabc4c847a786ee 0x57419142af8556) (w 0x14e42f683c291eb 0x14e64c387808787 0x1e52481c56d0f41 0x240a2b6c7b70ada)) (q (w 0x14742b6853900de 0x122424684730786 0xfb40378467086a 0xfce27f83bd07e6) (w 0x38432489251099 0xf8c4b581c917de 0xfcc2608033082a 0x23bc3e144358ade))) (q (q (w 0x2bd41e1453987f6 0xfee1fd83bd1882 0x14e42b6c1a10669 0x13fc1de878301c2) (w 0x12942b687b48a73 0x13fc1de84350a72 0x12962928740886b 0x64229cc435114a)) (q (w 0x117c22e86270b0a 0x374011824708b6 0xa6408688df03e6 0x16b42d48bef007e) (w 0x148c2a68489077a 0x66c09f40dd8f4a 0xfcc06e8538821b 0xf601e8bee81bb)))) (q (q (q (w 0x22920c8c24703e5 0x10d406e81a507f6 0xfec31e88ca81bb 0x232a123c0dd034a) (w 0x644311429981ba 0x11c22e845519fe 0x17b43f980d915c6 0xef414c8af517de)) (q (w 0x91c06e889507e6 0x6442d788ca8323 0x18b206ec0dd077a 0x187a0c8c3bd00c6) (w 0x64420a85ed0d16 0x11541f183e708ba 0xfcc12380dd0c76 0x6c5f740dd877a))) (q (q (w 0x6e1de84b701ba 0x37600f84730e25 0x12343c281ab0669 0x4041d5877d07da) (w 0x13fc2bb8bef01c2 0x14c428f80dd0a4e 0x4061de801b1736 0x147c080803d03b9)) (q (w 0x6e1de801b1736 0xf600d810917dd 0xfb425b84890785 0x15dc1d5840f0826) (w 0xf41de801b11c2 0x37423f81588203 0x23441de810101bb 0x67440741018036))))))) (q (q (q (q (q (q (w 0x7a460c87b70f2a 0x564233848d12d6 0x2fbc25b80e109fe 0x2344080854d0832) (w 0x15dc00d88e1007a 0x2bc3d1401b877a 0x1e4c3c08cd707aa 0x135c2be81a10356)) (q (w 0x1e845ff881a807b 0x13fc0d684bd01c2 0x119c00d83bd007a 0x2434239847f091a) (w 0x6ac3c9403d877a 0x1cf2057c5510066 0x9e40348bc30c32 0x55c27e87c302a2))) (q (q (w 0x365c2a188cf07aa 0x13fc29d890f112e 0x15dc2cb857d0af6 0x8ac239847f08ce) (w 0x2bc1de803d03ca 0xf600d84d7091a 0xf4057c7411149 0xf600d84dd09ae)) (q (w 0x16c2080c4d7015d 0x4020c8c5f103de 0x1f52080c01b09ba 0x151458d8573068e) (w 0x225a0cec30f029e 0x7762f6801b09ae 0x26bc3fb85bf1175 0x150c08d89bd19a2)))) (q (q (q (w 0x77608085ed03ba 0x33444d78581071d 0x79607885430236 0x7be08d85cf0aad) (w 0x7761de81dd0b51 0xcc08080b50461 0x135c4878896816b 0x2d605a82318036)) (q (w 0x230c45d835516d5 0xbd415383370c82 0x3940788c2f13fa 0xcc187814f124a) (w 0x12740ee804b0392 0x2d44b581e905c2 0x225a05ac2310236 0xcc42641dd9932))) (q (q (w 0x13fc0ee4231907e 0x40426b890d119e 0x77632283bd0036 0x2d40ee890f1099) (w 0x6c26b823083bb 0x8c632280b5816a 0xbe2123c6110f09 0xa6644b83c91412)) (q (w 0xfc4124823f11e9 0x38401e80db0532 0x17b40e4801b09ae 0x40424e82310096) (w 0xef42d485f103e6 0x15dc05a896b008e 0x56c037824681b7 0x15dc06d83ab07e2))))) (q (q (q (q (w 0x7cc08080e1007a 0x11c1de85a90be2 0xa641f840db92d6 0x17c40f980db00fe) (w 0x724023804b0bda 0xef424e896b0b52 0x8c40708101007a 0x7743f5801b09ae)) (q (w 0x36e0ee87ea808f 0x1bc1808b8b07e1 0x574093813f0b5a 0xef40c8803d0aee) (w 0x2d408081ad01c2 0x11c35f804701b6 0x20c201ec90f01b6 0x232a023c65f12ee))) (q (q (w 0x138401e83bd121a 0x9cc2b5401b8036 0x2d63c782f2807b 0x203206dc4890731) (w 0x2f8a0adc1a5016a 0x158c3ff41918d12 0x192c06f880483bb 0x1ea40ad880f102a)) (q (w 0x206c321881d0a66 0x1d6a0adc0b5101a 0x2ebc0ee8adb0fd2 0x135c564815b1572) (w 0x2d605a880d1036 0x56e05a863d1031 0x2d440c86911981 0x2d440c82eb0a4a)))) (q (q (q (w 0x2d431c881883bb 0x1d3431f88048463 0x2d440c815b101a 0x7744078231103a) (w 0x1d3401e881c83bb 0xf60ee815b101a 0xcb433382ff1825 0xf44078e0b0a4a)) (q (w 0x2d440c868b100a 0x206c05a88190c7e 0x2d602e8d06807b 0x202a07bc34f01ed) (w 0x2f120adc03d0fda 0x192c12641dd8ab6 0x8fe0ad866d0463 0x18bc1a688d906d1))) (q (q (w 0x3522123c6770cd2 0x91c226823f0bc2 0x27455284230f52 0x2c5c2f68807035a) (w 0x8fe01e880b1036 0x203c0eec68f03b9 0x8fe0ad881b047e 0x92640e8bbd1035)) (q (w 0x3d4400423f847e 0x5e214cc34d06d2 0x2602179c08f020a 0x191c0ad42f584fa) (w 0x23a20adc23f1026 0x16a42d583ad0392 0x6ec1cb423f81ea 0xc0607c82c28377)))))) (q (q (q (q (q (w 0x3e45f486350385 0x70e547881a81f3 0x1b94315871d0b69 0x230219ac54f0cf2) (w 0x70a150caed0542 0x1a3c5e241c3869a 0x15d41188396871f 0x32c3c342318cda)) (q (w 0x32e3e4827b059a 0x32c1bc83730ddd 0x328c284824d0f52 0x6b42be839d072e) (w 0xe3c40782310a8a 0x14ec40388150386 0xf4405866d02b6 0x28cc2d5415b9036))) (q (q (w 0x162c28487148387 0x8c601e880b0f52 0x202c3f6815b0491 0x164476415b807a) (w 0x2a403642499322 0x8c611889e68153 0xf440581ad0f52 0x12c421083ea877b)) (q (w 0x47c23587868787 0xc541628059043e 0x2014126898912ce 0x3d425188350c96) (w 0x151432c86350786 0x2a942bc880d08ce 0x165c40a8c990afa 0x6b4336815b09fe)))) (q (q (q (w 0x1661de803d1016 0x16408fc6431039 0x16601e880b0fda 0x87e01e878f1015) (w 0x1b5c22885d30c29 0x14b429485190f52 0x56c01e880b1036 0x164407821f101a)) (q (w 0x56e30385b480b3 0x352218ac71d0ed6 0xfc21f1c84904c6 0x1343ad8a33007e) (w 0x201c40a8b1b136a 0x18c42d2403f88ce 0xfc1d78425094e 0xda427b830b0392))) (q (q (w 0x20d440d85210a6a 0x15f407080f501ce 0x20745bb871b0af2 0x1f2440a84ff0c86) (w 0x202c0d680591022 0x1fec09e43e7807a 0x26d41ec80711026 0x1e1c2358b1b007e)) (q (w 0xc2c02181790362 0x3d40738369106a 0x15e42be881b01c2 0x201c40a8b770e36) (w 0xf9c0d680591022 0xf4405863d1032 0x4f4059835c807f 0x98c038870b0382))))) (q (q (q (q (w 0x1e1c2348b471946 0xc2c02181790362 0x201c40a80e101e6 0x141c0d6815500b2) (w 0xf4405881b06d2 0x19244f688128167 0x20141ae82830516 0x98c3858a830382)) (q (w 0x201c40a8ca30e52 0x202c28380591022 0x17cc1234263807a 0x202c220844708a2) (w 0x1d41314247807a 0x4e409f8247160a 0x55440388150166 0x206c28381ad154a))) (q (q (w 0x202c40c8571162e 0x1c941f140b3807a 0x1ec3588848848f 0x91c22384690cfa) (w 0x4fc09987cb009e 0x2c5c05980f511ba 0x204440388150ae2 0x141c0d68aa500b2)) (q (w 0x355a059c03d1016 0x13c03d88491332 0x4fc09987cb1002 0x6b455280f511ba) (w 0x82c3ed8d24848f 0x11d41308057153a 0x35241cb82c506ba 0x16440888151092)))) (q (q (q (w 0x1c2437081ad02aa 0xa2405b42618ee2 0x50406587870382 0x96404f8589049a) (w 0x13c1e7826104f6 0x1f2409c813f0222 0x1af438f853b0cda 0x2c6c3568247106a)) (q (w 0x15ec2a28b091946 0xf9c40d898b0166 0xfc28381ad0982 0x164408863d1032) (w 0x2054403803d1016 0x20143fd8b86813f 0x1e1c038867b027a 0xc2c02181790362))) (q (q (w 0x27c07080f3168e 0x328c14c86ad048e 0x15ec2a28b091636 0x141c40d898b0166) (w 0x201c40a8aa5007e 0x202c0d680591022 0xf9c31e8819007a 0x14b40ee403f823e)) (q (w 0x206c01f880f0087 0x16607d87ca807f 0xf4405803f0fd9 0x27e2ad8342807f) (w 0x185440d83cb08a2 0x1b5c0cf81390222 0xfc3d4803d1016 0x122410f880d09b2))))))))) (q (q (q (q (q (q (q (q (w 0x203c01f83bc8167 0x1a3c40d40b38166 0x69c11840b38166 0xf440580b3101e) (w 0x24e201ec03f0f52 0x8f44e3403f8a52 0x32e12488168167 0x39434d83710561)) (q (w 0x53c06c811b185e 0x3ee0058803061e 0x1d1208fc6a5166d 0x21ba10fc3a50d42) (w 0x324441588b70afe 0x8c61928d010ff2 0x8c4009810505d9 0x5160a2803c8463))) (q (q (w 0x8f608981170d29 0x2262123c9f91079 0x1e4a126c8890016 0x23aa12cc7910016) (w 0x17342e883890c76 0x3732130c6710456 0xddc3d7426381ea 0xac63458a4a8533)) (q (w 0x2df400a83c702b1 0x198c2c385f31892 0x1a3427184890c76 0x545228328802b) (w 0x9842c984e30912 0x18ec4478c250ce2 0x32c45c28a90802b 0x1e4c2718b750912)))) (q (q (q (w 0x8dc16282cf00de 0x724345822b046a 0x22342e68203002a 0x199a00ac63b111e) (w 0x54534852505fe 0x223c698895509c6 0x292a00ac68b0c76 0x1bac6988477008e)) (q (w 0xddc00a85ed18d2 0x18ec447868b0fc2 0x18c01e40159252 0x565b3801502b3) (w 0x21e426d86810971 0xcb211bc0e101ea 0xf32176c6530c7e 0x13fc290815f0882))) (q (q (w 0x8dc49d88910cce 0x1a2c11582ed09b6 0x6b41a683570f6a 0xac444680151116) (w 0xd7617d8237869a 0x136a1c4ccaf043d 0x1a2c11582ed01ea 0x21e21aec35d077b)) (q (w 0x16c427f84b30586 0x72467c85ed18d2 0xbb411b83bd06ba 0xac211bc22b0d16) (w 0x6c46988990532 0x5444580050fc2 0x8de11b863f107e 0xf434587d916f5))))) (q (q (q (q (w 0x1a043334299846e 0xa6614c868b069a 0x20fc00a81af1115 0x199a0d7c2990c7e) (w 0x45c38142998d16 0x14840af844111ba 0x3d41ab87b50a6a 0x18fc41f81ad1122)) (q (w 0x5444581af10f2 0xac61a6829909fe 0x2ecc08b85451661 0x1c1c070857916ee) (w 0x224415887d9060e 0xf431f883f035a 0x222c0d78879046e 0xd3414c84ff002a))) (q (q (w 0xac4525888c8563 0x16a2158c68b069a 0x24a21aec5ed086e 0x57a1dec88b0fe2) (w 0xef43da84070a42 0x543458b8306ba 0x8dc01e863f107e 0xd8c332435d8562)) (q (w 0x8dc01e868b0fc2 0x6f4434877686c7 0x1f641838825118a 0x57c1b1866111b6) (w 0x18fc41f85350a42 0x6bc43c8237007a 0x22620afc35d0562 0x1ed411bc7f10c72)))) (q (q (q (w 0x222c31f883f02be 0x20fa0afc2b1002a 0x54445863f046e 0x236c1b440158562) (w 0x57c14c80150f6a 0x20fc0d788790562 0xc03d40158c7e 0x1bd41fb415f8242)) (q (w 0xad20d7c52504e6 0x1a3c2928c9f0336 0x6be41f81af1132 0x189407c86131061) (w 0x1ed423b839d058a 0x17b43f0852d0dd6 0x21e45c1834d0d1e 0x22542b781010d1e))) (q (q (w 0xc0441840f9802a 0x11dc0d1879308da 0x14b429486eb0f6a 0x6e443c8cdf09fe) (w 0x3e61a687e101f2 0x3bc39182c30a21 0x66c1a687e1036a 0x5ac3da86eb09fe)) (q (w 0x2e0c07c852510f2 0x1a3c52540f98d1e 0x95c01e40f981f2 0x5ae0f4803c8203) (w 0x37628e81bd01b9 0x153a0d1c2530079 0x159c3e941b9866e 0x310419584f6837b)))))) (q (q (q (q (q (w 0xb2c37741e987b6 0x355c1cb839d06e6 0x28458642378f36 0x199a0c9c1970326) (w 0xb5414b41978fe6 0x1fd2129c61f0c52 0x13c1cb881f0546 0xd5c09f8139073a)) (q (w 0x137425f425781da 0xa8e0d687488533 0x1e4c3cf80ab0f21 0x28cc0938b8c8563) (w 0xc4425e8309070a 0x149c084859f10b6 0x209c24342b582aa 0x1e22161c64b056a))) (q (q (w 0xc0609381230156 0xcae3c480ab0eed 0x7c0b1848514e1 0xc7c030861b031e) (w 0x33a030c0a10482 0xc8c0ae80910916 0x740d482b100c2 0x41407f83010656)) (q (w 0x66c32582b50586 0x5ba030c64d02aa 0x33e047882d030e 0x2ba0b7c1ad0f29) (w 0x186030864b035a 0x1840d6863f1145 0x23c41b80c2815f 0xe0411881051066)))) (q (q (q (w 0x28c31f82410026 0x41406740c3870a 0x33c31f8012819f 0x25543fc40cf9056) (w 0x1840cd80c3019e 0x25543cf40c3815e 0x18406180cf8352 0x18406740c3815e)) (q (w 0x24c53840cf815e 0x5740a0805f011a 0x123c3fc80a10922 0x2d84049885280bf) (w 0x186c11882270482 0x17c24786490646 0x7b445b886e830f 0x61c1c2815d1056))) (q (q (w 0x33c31f87f900be 0x66c03080af0186 0x1ed4019873080bf 0xa8c3e1864b00c3) (w 0x11e2057c19f00be 0x17e02f80af0c7e 0x182057c5290b79 0x185435c40c38b7a)) (q (w 0x4ac05780c30a32 0x67c11287c300c2 0x17c19384790546 0x5d2067c8a90187) (w 0x124427981890672 0x574415809105b6 0x9e20c3c48f070a 0x12444ee809316c2))))) (q (q (q (q (w 0x4c0c980a1011a 0x61c24782f310de 0x1a5c049808c8313 0x123c41581950146) (w 0x4c2f484608327 0xce4046861b014a 0x5ca0cac48f0a56 0x62407fc14901fe)) (q (w 0x1e7c0c38193032a 0xc04050818e830f 0x5540b981090656 0x312050c0ff05e6) (w 0x554084832b02c6 0x49c30d801e818b 0x2ac25e876282c7 0x24c0b187770752))) (q (q (w 0x52c08e80c502f2 0xbcc24780a1029a 0x3140ba40a181fe 0x57404882db02f2) (w 0x123c17980ff0142 0x59c18e818e8123 0x20ac0ae80a30d2e 0x149c24340a186ca)) (q (w 0x61c06780a10122 0x17c19380c30352 0x36a048c64b0336 0x10ec0b840a18abe) (w 0x36c2aa818b19ae 0x20aa051c1090a4e 0x3160b9818f070a 0x3140a6871119ad)))) (q (q (q (w 0x30c08485270336 0xa643c240c58352 0x28405180c5024e 0x66c04882b10622) (w 0x6a4061805f064e 0x155420e40918c96 0x1f7408487110732 0x28619387f90156)) (q (w 0x149c050855f0171 0x1e14055848f0fba 0x5c00e87f90fc2 0x66c32580910042) (w 0x6a4061805f064e 0x229432587408123 0x24402f83271146 0x122436c405f835a))) (q (q (w 0xfe347803e8123 0x28641f803308f9 0x12051c5330efd 0x13643be80c3880a) (w 0x3163ae84c10eae 0x45c21580f51625 0x2ccc65489250226 0x33e00281d11b96)) (q (w 0x1d8c282810d1479 0x3fe3478c41081e 0x21c2f1810f106d 0x6941878331145e) (w 0x34c4062868f0912 0x21bc067877d08ae 0x1d743bd84c10c7a 0xf241894087807a))))))) (q (q (q (q (q (q (w 0x17443bd8457010e 0xf431e886f0eba 0x122404f83c6810f 0x314067877d034a) (w 0x130401e875d010e 0x18f443786470ef6 0x17b40e1890c810f 0x1cc3b24087810e)) (q (w 0x3fc24a8cd503a6 0xf1c2568593083e 0x1ff46e085050eba 0xeb41cf803d0b9e) (w 0x6943b1877b09b2 0x27e1d484c1098a 0x1a3c1a1855904a5 0x122426c876f081a))) (q (q (w 0x13140d283c70872 0x27e04f83a90982 0x27c062c63d0ff1 0x37043b7409f8752) (w 0x29a204fc3a9013e 0x18c176866705fe 0xcc29287f912aa 0x1ddc26e87fd0d1e)) (q (w 0x1d8a067c3a9013e 0x1ddc067810d8f1e 0x1b7c3b7409f813e 0x18ec137861f052e) (w 0x1a2c3b740cf8752 0x10dc206847f019e 0x12067c3c70872 0x2cd435b410f932e)))) (q (q (q (w 0x2cfc1438593035a 0x1dec15f8aa10e0a 0xea41d6839f098a 0x21bc1e3841f0eba) (w 0x1d8c04f877d019e 0x2c5c34f40cf821a 0x17ac35b87610a7e 0x1094216857c821b)) (q (w 0x6b41198b35021a 0x164c1f08705050e 0xeb41cf87570ef6 0x1ddc32187750eba) (w 0xea4262809f0efa 0x4342628b1e821b 0xafa086c3a90ffa 0x434062414d898a))) (q (q (w 0x1dba062c7770752 0x33e06780c50066 0x1dd43a6863f0fa1 0xea406787f90c72) (w 0x1454062809f0efa 0x192c3e8409f8752 0x32643be4087810e 0x1dd425b8bdf09fe)) (q (w 0xcfc3fc84e10c72 0x21e043809f0eee 0x1072012c61d0049 0x13641bf83cb015e) (w 0x2be6fc87850d1e 0x12bc4e0842b14fd 0x14087871b048a 0x21bc057877d035a))))) (q (q (q (q (w 0x1ddc262863d0ef6 0x21c3b1878f0a0a 0x1d741cf8757007a 0x21e3b7809f0a26) (w 0x1ba43258a830ef1 0x1e146a3833700ea 0xb1416e839d1a92 0x4e409f806f04a2)) (q (w 0x2be0d6839f0eae 0x3842828a270fb9 0x6b411980ae818b 0x3fc20e40af8b26) (w 0xf2c1f6806f07a6 0x1a3c26c84891522 0x53406280af0efa 0x131431e877b10de))) (q (q (w 0x144c3ae81c7038a 0x21c3b784c1013e 0x1d34031877c815f 0x18fc3bc86390eea) (w 0x2bc3bb833f0ff2 0x214a031c76f010e 0x104c20c803309c2 0x21e3b78063081e)) (q (w 0x182c64c86390ee9 0x27c04384b709fe 0x103c3b7803310a6 0x21e03184130832) (w 0x2eec08889ef09a5 0x12ec25b80e109fe 0x1df403181ad0756 0x1ddc3b7809f19ba)))) (q (q (q (w 0x21c3bb84d7010e 0x1d5c0d6871a810f 0x3d404f890d0eba 0x2be3b780870ec6) (w 0x44c28140c58efa 0x6744978b6b089a 0x2be05785070a02 0x1064043864b074d)) (q (w 0x18c067c413081e 0x191c6cc40ff8ede 0x104c3b78087074e 0x4360318419081e) (w 0x32b41cf8757015d 0x81c07a892503ae 0x24343ae85cb05c2 0x18f44378763013e))) (q (q (w 0x103c20c8087074e 0x2be3b780630826 0x43405781dd0ef9 0x21c1d380ff0ef2) (w 0x18c209840f0832 0xe0c06240af8ede 0x21c1d380af09fe 0x18c209840f0832)) (q (w 0x10641d3843d0ede 0x1dbc0318413081e 0x18f41d340af810e 0x104c207876f0832) (w 0x143a062c08700c6 0x1e3c40140ff8f1e 0x860108062821b 0x48a031c5590de9)))))) (q (q (q (q (q (w 0x1a6c475410f8256 0x5362ad81bc8247 0x220b1c1a902dd 0x177413840098f1e) (w 0x5be26e858c82cf 0x234a05cc5270171 0x1a1414841718036 0x61e0d28b9682e7)) (q (w 0x110a0c4c5d912e5 0xa94150418b8742 0x11e3308046831f 0x100a016c0f30059) (w 0xb6401e40f38b26 0x6560f1803c8327 0xf20cec2dd0079 0xb4c01e41bd85aa))) (q (q (w 0x216042803c8387 0xf203fc07f0079 0xc9401e41c583ce 0x75e109803c838f) (w 0xf20eec2150079 0x86401e40838106 0x79e3ec803c83c7 0xf20f6c24f0079)) (q (w 0x94401e421384aa 0x7d611581f4807b 0xcca0f9c22b03e5 0x8ac19642158456) (w 0x8960d689008433 0x12c2113c0ef0f99 0x172c01a83e11692 0x127c1d783ea8457)))) (q (q (q (w 0x164c573822b0946 0x195c39986470ef6 0x2b3c2178ab1022e 0x26241cb8aa50b12) (w 0x10641d381ad06ee 0x1d74010840f0826 0x2bc3b7800b000a 0x1d8c3ab839f0716)) (q (w 0x10f4062886f010e 0x21c2098419074e 0x2be3b78021081e 0x156c1d581110f8d) (w 0x10641d380af0efa 0x8420780870826 0x7ac1cb40c58ede 0x943c241eb8736))) (q (q (w 0x3140f581a9033e 0x190c3ba83770ab6 0xe7c3ab80af0efa 0x103c2098419074e) (w 0x96043876f0042 0x8401280cf0ef1 0x1dbc04f890d0ede 0x21e1e2821e804b)) (q (w 0x22c2057caed041d 0xac17c40c58fbe 0x1b4a067c0f10276 0x10a41da420f8c6a) (w 0x1c6424a8549095a 0x22436786d50d2a 0x4e4016804f041e 0x144699420f827e))))) (q (q (q (q (w 0x3bc3e740518ff6 0xd5c0458256843f 0x230c045c19f01da 0x1524350423190e2) (w 0x6f413c42458b92 0x2ca409b41938326 0x3640198122849f 0x2adc08f42518982)) (q (w 0x16c09d411f8ba2 0xee44b6405380a6 0x4045d381a280b7 0x9560b5830884a7) (w 0x249212bc5d1133d 0x132a01bc039006e 0x90a137c4cd0892 0x90e165873f1b0a))) (q (q (w 0xbf2006c5430019 0x1e410f42718036 0x22943218740843f 0x5c00e8020850f) (w 0x7600d864e802f 0x8629485190705 0x92148c16b1849 0x6600c8023003e)) (q (w 0x6200fc4dd0b1d 0x5bc00f855d0aa6 0xd9c0ca8304803f 0x1c41f4023838e) (w 0x270437c416f907a 0xa5e2758d4e832b 0x62118c2310f85 0x35b404442a1814a)))) (q (q (q (w 0x12ac25685070072 0x53c1548138854b 0x122403242a9861e 0x1c843b9815a80cb) (w 0x8cc59a8db11aae 0x8cc102415b8b26 0x13c06a888d02b6 0x3d446e813f090e)) (q (w 0x222c4478891035a 0x56e5d4866d000e 0x223215ac645107d 0xd343c784870a1a) (w 0x1e3c46d82b4857f 0x22ea161c5cb057e 0x190c0ad82c30246 0xb0e322816e82b7))) (q (q (w 0x17d433a8c670e69 0xd3433587311276 0x19140b788db17d6 0x5c2448689090e) (w 0x5cc24342d38156 0x2ac16985cb111a 0x56e321815b0e6e 0x1aa20b9c6451079)) (q (w 0x3941aa82d38e4e 0x238c1a3813d01f6 0x21440b9811b017e 0x221c0d6887910fe) (w 0x2fe321815b10f6 0x23e43d989111391 0x221c3428645107a 0x309205fc0bf02b6)))))))) (q (q (q (q (q (q (w 0x191441e89810392 0x221c07dc50d069a 0x21fc05f85cb10fa 0xf3c63540bf82b6) (w 0xf820adc59301e6 0x1c6a16acb49093e 0x124c16a822b0946 0xa141b88ae71a92)) (q (w 0x8cc187814f0716 0x164c0d68b3501e6 0xb4403a8a828457 0x1724378813f0272) (w 0xa0437686e90d3e 0x53c1cb839d06e2 0x164c0798233061e 0x3540b7888d0456))) (q (q (w 0x1c44884870c8a 0x190c447888b035a 0x34206ac007017e 0x6340db83f50a36) (w 0x136400b848b010a 0x22b463386ea81a3 0x1a24243800f0ac2 0x1c06a86430e5e)) (q (w 0x1bc08040d5817e 0x4061ce813f058a 0x1a6c0b885cb1119 0x2fc24380170016) (w 0x294206ac64301aa 0xa455984990022 0x46079811b11c6 0x221a0b7c1a70b4d)))) (q (q (q (w 0x50a0c6c7dd02e2 0x2cd40c580110a16 0x164c3ce80350a7a 0x105c09c813d0b96) (w 0x22040d6818d10fa 0x1cd2008c11b10a2 0x19d443184b5142e 0x1c9a01ac5610d12)) (q (w 0x7ac3548d8512b6 0x3ac5668417027a 0x1ecc0cf8bad01c6 0x12240c68209006a) (w 0x20f408d801110f6 0x191443c88511102 0x2fc06a887f0c86 0xd66ea82a48023))) (q (q (w 0x4205fc2a90dd1 0x2c41cd40118c82 0x102c392867b1b0a 0x6b4187814f08d2) (w 0x1d441cb40b188d6 0x297c18540d58736 0x1b3c0a940eb820a 0x4c637e823d0262)) (q (w 0xafa0a1c3b50959 0x1c3c15382570c86 0x3d40d681c11382 0x9dc33682870e86) (w 0x8020a9c0110f1e 0x140e0834d0a1a 0x222a0c5c0110f1e 0x54c0c5818d8c86))))) (q (q (q (q (w 0xa9c10841538f1e 0x62e0e8899f0476 0x13a20b4c169199d 0x164c3ed81cd03a6) (w 0x6de1018a89152e 0xb8459981cb0df1 0xdd41b8830f029e 0x173c10182350056)) (q (w 0x24d40b441cb9a6e 0x5a61ba83710dca 0x22340d388230f69 0x5a414181cd073a) (w 0x80c11a802b0396 0x121c44885cf1a6e 0x44336878f0cfe 0xc5a015c64302a6))) (q (q (w 0x632066c2e9019a 0xad2015c02b0f1e 0x54e01580ab0c86 0x2a2444680f9090d) (w 0x2fd42ff86090e6e 0x44344836f0c86 0xae01580ab02a6 0x173c32186410e6d)) (q (w 0x35220b4c01102a7 0x23da0c6c2870056 0xac344839b0336 0x14b439841cb831a) (w 0xfc031819f17b6 0xd34243819b0d12 0x72c00383950736 0x6340b4802b031a)))) (q (q (q (w 0x5a632182c28057 0x123445d86831a31 0x173c5e882cf0f32 0xac162801102d2) (w 0x1a842e487b0831b 0x236a0e5c30f029e 0x14ec61f4201869a 0x20c43da86cd1072)) (q (w 0x14341a682011046 0x8063418007002e 0x121c10080c31119 0xa1c321888f1122) (w 0x30e0038011031a 0x1e3c0c6c643111d 0x190400880c30b9e 0x440a981688187))) (q (q (w 0xebc5c441538186 0x13c439b81b70c52 0x3e41308671091e 0x190c44884870562) (w 0x19b432682cf058e 0x1a24055802b058a 0xae0a980110186 0x3ec43e40c382e6)) (q (w 0xac4408011080a 0xffc0a8801881f7 0x20c40ab8c670696 0x369407d800f0d76) (w 0x30c43f80170d06 0x3ee01588870056 0x80c07d853b19a1 0x21fc32188790186)))))) (q (q (q (q (q (w 0xae320802b0022 0x2eea061c09703e5 0x6b41708b69032a 0x54628e801881f7) (w 0xd1c4af834f01f5 0x5ac01e40fb835a 0x194415080c682a7 0x55e0ce80c78362)) (q (w 0x17742ec8c1f04ed 0x5ce23d801882d3 0x6560ce8651018e 0x6de1be82af0cf9) (w 0x29424885671435 0x5c0d8812b08f6 0x7ce11b8ca28257 0xddc46482491bf5))) (q (q (w 0x52c231420194da 0x8ae59481208423 0x214a0cac1b10329 0x22fc36384411576) (w 0x8d61aa834d10da 0x2da411bc6471171 0x3dc4c5823505c2 0x141c31e80f511b2)) (q (w 0x8d617084ff0a02 0x212a11ec6431199 0x1e7a11ac63d046a 0x8d212bcbfb018e) (w 0xb2412b42358c96 0x95e6a48ae3058a 0x2b8c5fd81570f3d 0x374430c819682af)))) (q (q (q (w 0xfd41a68ae308e6 0x3184229884b12be 0x92c32585f701c2 0x13fc00b84d71572) (w 0x65e31e8235110a 0x2ebc56581e90d95 0x8d600b84d71882 0x13fc3e08509110a)) (q (w 0x18f4465863d032e 0x9862b18018832f 0x212a04cc0990185 0x192c45780e11902) (w 0x65c27f801b1572 0xa162f6823e8187 0x25c0ba81490049 0x214c2f9809307be))) (q (q (w 0x25e246898b0362 0x212c3cf834d0256 0x7446e3826305f6 0x52632188cd01ea) (w 0x2661dc80990bdd 0x264429844103e5 0x13fc0a488af0bda 0x23344c58ae3035a)) (q (w 0x1f0445f886d0c86 0x30c44282370a12 0x26631e81971196 0x62061c2751139) (w 0x156c0d984b5012a 0x6cc03240958d1e 0x26426c88a28293 0xd0400c41758c7a))))) (q (q (q (q (w 0x65e34784830796 0x228c2ad81751196 0x26627f863d0132 0x1b2a060c1c30181) (w 0x14740f48ae30082 0x5c62082351596 0x14c428f801882eb 0x7ce47c8adc8387)) (q (w 0x5d626b81751195 0x1d454182570dd1 0xd544c58157027e 0xddc4af88dd01ee) (w 0x3d40d6886d117e 0x2af436242359196 0x237409f807100ea 0x264260898b02ae))) (q (q (w 0x232c07a81ad10da 0x221432188cd046a 0x228c0f987c102ea 0x25e55f809682af) (w 0x18d44ec81c90b55 0x17b407a80990956 0x232c07a89b7115e 0x55c0ba88850132)) (q (w 0x55e00b82788133 0x20aa0bac0171329 0x5c41841f3802e 0x8de00b8412846b) (w 0x13da12bc01710b5 0x5c43b4263802e 0x12600b804884eb 0x57213cc0171159)))) (q (q (w 0x5c701415d802e 0xa8600b8da0850f 0x5c20a0c0170281 0x5c4f84171802e) (w 0xa9e00b8a5a854b 0x472154c01711a9 0x5c136411d802e 0x11e00b804684db)) (q (w 0x13d2157c01708a5 0x5c63342b5802e 0x7a600b81e8857f 0x6200bc0170325) (w 0x30e442541938482 0x69444280f50c96 0x120c0990f82 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1026874047126208553),(3,66527433515093),(4,702628069236203548),(5,16979255381),(6,572013784035155975),(7,140204712501300),(8,140201960611880),(9,1116993323036344440),(10,139104932773974),(11,12483698728),(12,14631420108),(13,1876181),(14,1135033564229738601),(15,1153061707440627872),(16,1139534415615680718),(17,1139511322648936488),(18,9798992004),(19,6308945939),(20,2147663877),(21,17114497145),(22,46732801024005),(23,3390080791251400998552736499807782449195302917),(25,139102516093015),(26,2129893194443745929845020870090772),(27,37936842579973),(29,32038969464750270773895174),(30,792724804889280552),(31,139103322087612),(32,118761216065669),(33,139103322169501),(34,4021732515179024228398),(35,9335047911177784369204),(36,896324638145159302),(37,139649050722388),(40,36573806527532011868184583),(41,4764893191),(42,14508290530588405591506951),(43,8523726907),(44,55531041890309),(45,125908578574472),(47,12281348129),(48,9335065928871405625372),(49,1148541615004549206),(50,123709823836320),(51,14942159959821339664390),(52,450407795049955357),(53,257522056647699677509469937670),(63,9195020328),(65,9195003944),(66,9731907624),(67,314468809722737113038185562130),(68,88255274419400942389723140),(69,58278545891357),(70,1117016417612955768),(72,139104194699489),(74,9335065932174102028445),(75,626472621212246322690764447864),(76,1117015867319582773),(77,13503588686185123004494),(78,53332622876701),(79,108311694327940),(80,1139528365683712054),(81,1139532215585316948),(84,7637843850511506276487),(85,123703179010133),(86,990910679572783156),(87,314473646126955815360006520848),(88,262472608100423056806059016209),(89,314468809648950137843664363558),(90,262464748901864310168371920935),(92,1013431976244519057),(94,17614360195764928077464284904494039061),(95,262460819782265594581669380116),(96,6457081081462711713832),(97,1139537160098857056),(98,9298185900392490786854),(99,8043717261627418091656),(100,779210707002597512),(101,17614339903451804111510816558892253223),(102,30239120072723),(103,29140413759493),(104,8302034750494611742760),(106,14905446627206236545056),(108,139103723774005),(109,1013431976244543645),(110,76472970801337186055790727),(111,572015433302335517),(116,4685945929314459148375),(117,8117414157133615767604),(121,544992186538917895),(123,3959857172),(124,1139536614907363414),(125,32040334685952308727422996),(126,572024229395554336),(127,8120885315),(128,6789140442452037206036),(129,117107988783156),(130,86321663090740),(132,117108525670452),(133,117107988668468),(134,8121049175),(135,100615448461398),(142,12483698833),(143,20106622167613720132847410734847639558),(145,1139537163924963430),(148,262463237633850772946902228998),(149,968387731620339857),(150,47830903455763),(152,2109618206736936199844706553880597),(153,55528894341140),(154,1116978477548609557),(160,8191178622027387027601),(161,97926681120450758465191940),(162,1031427681042202664),(164,123709823836317),(166,122609976574048),(167,1491011),(168,1139532216055480524),(169,8449401510561984184360),(171,12483674284),(172,16711950376),(173,443777058048177936718159668127330583511072),(174,12819292332),(175,5639163528149804608873601035214854),(176,91880170278820815613009925),(177,15033565217),(178,8302034751047588905117),(179,553994985197125676),(180,8523702358),(181,125905154768936),(183,53332421566493),(184,140204712960052),(185,119860794851473),(186,139100905914525),(189,9445872500154771120212),(195,1139534415212888240),(196,33551455035463848864268334),(197,5963285945833097389970071075815465),(198,140203168415830),(199,572014334193311791),(200,140202833731774),(201,123708884222109),(202,981871040161447976),(203,9335065933273747882199),(206,11879456808),(209,828753601908244520),(210,15101255893),(215,9335065928875231330390),(219,572008833413980207),(220,69826370838587),(221,4161118240),(222,11879702568),(223,38387305919393554151768086),(224,6510051376),(225,121510330744989),(226,90718635196456),(227,101717106917416),(229,14942299595601526964228),(230,463926289976598566),(233,3837377684775725506565),(235,100617059360808),(236,3984965149814423920645),(237,9335007334245144911927),(238,96218475716648),(239,4685950432364330410024),(240,1008885487810912285),(241,100616522227752),(242,38386973832958183658029077),(243,136901613223976),(244,9335052419175995318471),(245,3911007015290383106070),(246,828759099600830504),(247,4686017986907825692713),(248,125905155432500),(249,103915527053364),(250,1026915284114505769),(251,554002134573023268),(252,1026915284114505781),(254,2150098843603716459575852614696964),(256,314468808947924322346483204100),(258,262473816140686350512724017158),(259,4685941425712012869679),(260,56630687752199),(261,10846928735012546469894),(262,274853519207667371243443904518),(263,30226281734124975140634644),(264,7637807833260030664854),(265,828759099600601128),(266,136351857418281),(267,24741763350557),(268,101717039816745),(269,1031448024491663508),(270,97315302375479),(271,46731995881489),(273,21103644618593711066890286699850686484),(274,119995037722297792964403229),(275,477437092348731421),(276,1035927981531652230),(277,688326097714452092432729432082),(278,139103322153165),(279,21103644583925042368377804664550244356),(280,16912711733),(281,468430992873742368),(282,139100905914420),(283,113809252466820),(286,136353871282296),(287,129757740703797),(288,1117010915557834805),(289,14905446623357677412390),(290,14942277077604128309252),(291,7822239228153448603702),(292,34088551882759),(293,1139529467276009605),(294,1144053407936053374),(295,31435871780629899720589319),(296,1139477233024032821),(297,69520023849405603923410984),(298,1031425479670136872),(299,959367887377899572),(300,1139528367697166352),(301,122406949266705198939684868),(303,17614238570642527759756376763237924892),(304,122609976590540),(305,119861197504711),(306,1144000075715485717),(307,2576128489248662461534013315137540),(309,314468810091766577251376955421),(310,1139534415615680711),(311,47834259382294),(312,8486511197329034125408),(313,140204712829133),(314,1148515222295814196),(315,7181353014),(316,1148557008100360244),(320,468429893160804397),(322,139103589539893),(323,1153060607928680605),(326,105015642824869),(327,17614035677211874224287235610173915140),(328,139103589269544),(329,1153060604707446836),(330,1144031411797172311),(331,53882311630898),(332,123709353599109),(333,64078381673879059237888041),(334,3020136465),(336,1153060607593136285),(337,15033663521),(338,1153060607123374237),(339,9335043388883103547537),(340,1153060607593136180),(342,1216014784571498502),(343,118210855846020),(344,9150598488138068394000),(345,3911007011441152860182),(346,1148557008100360349),(348,1035932930072174726),(350,544994385696464934),(351,140754602811564),(352,572010484829167636),(361,163426220733351536239468134404),(363,5152286701149666038394332898271368),(367,22542136090629),(373,16913473761),(375,752682354924100121503320932357),(376,468430991934496847),(378,270246217769164845),(382,8486529217774857560160),(383,103916265185332),(385,986407079945412756),(386,103366442385460),(387,103366442254388),(388,101166076821556),(389,103365100077108),(390,2751643665),(392,117110270566547),(394,970583075800442688314964295726),(397,9445868003702574022853),(400,120960574332980),(403,136901614297140),(404,8412710711890688999622),(407,136351858475061),(410,21103725760616665366321801553984733228),(418,418881500093194260),(419,30240126795781),(420,4685968447862754230310),(429,9372080949882702700599),(431,103916399468596),(432,139100906020916),(436,139100905775156),(438,463918595073040425),(445,14942159967518256578564),(447,1153045214095073300),(451,123159665344608),(452,21103644626026187005835980423169310738),(453,3911146639523953696797),(455,1139534415682830551),(456,1139529467276009619),(460,8302034749398522790045),(465,828762940978290711),(466,29139809861637),(467,9335034403677772824780),(473,802221719300356454291347898377),(477,164714279950016639465063052577125869699076),(480,1769950940997263366),(481,32039928803547739469381652),(482,47831507533831),(483,1026937276964839556),(485,9445872500154771898583),(486,32040260876468462656159764),(487,1468220762757849094),(488,1468229558850871302),(490,140202431127709),(494,990910679572701236),(500,572010484829118496),(507,1148541614937571541),(508,4685950429614880497685),(510,1567305453124878364),(512,4095636594410358423596),(516,9335079443514820132892),(517,15053020595190753755202),(520,29140413915141),(525,127005875118215),(529,53332622811168),(535,32038969469258819210313750),(537,9371981930071911170222),(543,9335043405928150999180),(551,29140346839060),(556,125908847091925),(568,16913473590),(572,136349911810081),(574,1139528367697477686),(579,16913187028),(584,7674624745370176069774),(589,14351972260597132320786),(592,74961075454361527884324984),(594,9335047914476721348704),(596,468429889603969029),(609,1139533859148005463),(611,490947338857463852),(616,9371981942711529709673),(630,262472306053458114634320543810),(631,14757823148216879308818),(633,932341890627543180),(636,76170628674978484984578208),(637,139104932765880),(641,69826370789398),(667,468396903785177096),(670,53332421566486),(675,16913326134),(692,1139547059529613432),(703,103366442131508),(705,119989097627480888594112530),(714,30239321489415),(716,572017632728244265),(717,8781663611061588770958),(718,122105418761066291059302436),(720,9150598488138068492316),(721,69826370822199),(730,98531513050719486512644174),(731,34088887181333),(732,21441953300487),(734,123709823836305),(739,9150598491986426708088),(740,1824004582758588422),(746,549710667369640007405794680873),(747,3557064723),(749,1148541614333493405),(751,468429893160771601),(755,1139534415548506272),(764,1139536613564719249),(765,6936818032816577216652),(766,1135037413527748780),(770,1648378493358686254),(771,1648386740299874350),(774,122406949266710146943524885),(784,633900261816956547207403905144),(808,7563957791726800871560),(813,69521647351997886754103337),(814,1139536064412590180),(823,136903425769556),(824,1139536064413335652),(825,8080633274370245238932),(829,15089819494550314680328),(835,17249017982),(844,1769950938648330244),(845,1139537163924217958),(846,139103590260788),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,126458266435638),(852,19948751844240868136501252),(855,122406174444907307244519430),(856,3318025),(857,1148554259388268664),(858,2150173131189781296628164591108116),(862,3350799),(864,17593662578695),(865,14429438059),(866,25994340335139282386731012),(867,262470492037476332793191841836),(872,3252517),(878,3252519),(881,3350823),(882,1769972931565568044),(883,4058752127208774164559),(884,1783483730447679532),(886,1819512527466643500),(887,1842030525603495980),(892,17614360195764928077450771906454282244),(893,1139532766214004893),(895,14499618272979467206722),(896,14794766178158820032578),(898,468430992873914404),(902,314468810350093051878288302121),(904,123709353992340),(907,68916594074378699415814276),(908,3318085),(909,32040260898990309553471508),(911,3252551),(912,3318087),(915,4026900497),(916,14610298737421724516418),(917,15052948535398095282194),(918,9371959417022582866041),(920,8301998720048258031644),(921,572024229395554366),(924,3318097),(925,468400752277372945),(927,1819512527466668073),(928,1139533865389334624),(929,5704736821),(930,14905541226987667136544),(931,1139527816330977437),(933,3318109),(934,69825498636343),(935,3318111),(938,136351858475049),(940,16913473632),(943,1139533865390080096),(947,1139528367697264668),(948,1013431426018943109),(966,31435797989182994966487072),(967,712789),(971,959370085729984564),(973,69822142816288),(974,47832446869511),(979,4685968447862754172966),(981,69822679687185),(990,262470492295739762522475110406),(991,97315302334496),(1003,15502852163),(1005,544992186539229222),(1009,139103322087600),(1010,1026944425064693846),(1011,999917878962077843),(1015,1139528917520195732),(1016,572010483016982557),(1028,2150098844208105591414070947512326),(1039,3557138461),(1040,9335065927771961303124),(1043,1139511871331794996),(1044,1139511871331672116),(1047,101166680801332),(1050,118208037281844),(1053,118761551077428),(1060,1819524075560099884),(1065,1117012568181407864),(1067,1031448024222597253),(1071,29140279623709),(1074,1139547610023174196),(1075,959351393092788276),(1077,118211795263540),(1081,121502545199136),(1089,1139536614906896436),(1097,1153060607525888052),(1104,127002116546615),(1122,1139511871331786804),(1131,69825297276990),(1134,46732801212438),(1137,47832447057940),(1138,572017629976780822),(1139,959370087072161844),(1144,30239321391111),(1145,842263300809064500),(1148,3691421725),(1149,314468810091766577252652097565),(1150,21103644608692307258302842932247756832),(1151,130306355789908),(1156,7932847631706153353351),(1158,16980418756),(1160,1139534415614607388),(1161,29319587216278420849852428),(1164,4161241117),(1165,69827176415287),(1170,30240126828564),(1175,69825297080375),(1177,1139529467276009620),(1181,1153060606586618013),(1189,69825498669118),(1194,16711950520),(1197,1819512527667970077),(1199,32989040254996),(1201,972894631258988692),(1202,633901772974231069892522983478),(1203,69822679760934),(1205,15369674916),(1207,118761551667336),(1215,1004372540053184550),(1216,32989040255012),(1218,572010484829143110),(1220,69822679744544),(1221,139102919516317),(1227,463926291520200745),(1229,1013430876934627488),(1233,69822679785510),(1234,54431530385428),(1242,1787965337157812228),(1244,6509723656),(1245,3763527634444456624148),(1247,53329065590801),(1248,29140078297108),(1251,46732935602212),(1257,53332018757661),(1263,572008833883758630),(1264,29140078370836),(1268,1842018981268070406),(1274,9999482902),(1278,30240126844950),(1279,9194176534),(1291,1148556458747240655),(1295,544758907138607916221928480809),(1301,819740899793092629),(1302,936844940499099784),(1311,69825095983126),(1312,9445746394417134698656),(1317,140754468774076),(1324,495453140528439334),(1328,4161085457),(1329,1071978770998018193),(1332,1139534415280119956),(1335,1040455223477338247),(1340,53332018438152),(1342,382843355748802580),(1344,752191854459879465),(1345,1787965339640979460),(1351,139103590645948),(1352,123709555245192),(1358,4161200147),(1362,572010485097603104),(1363,463918594066391081),(1364,47833453936695),(1366,127007955009590),(1368,32038784983802034472189980),(1369,207993875794555023565875363844),(1372,120960709206164),(1373,139102986543292),(1374,50583239319571),(1382,1823994134915096582),(1383,69822679752751),(1384,454896551404675113),(1386,7674638256169058181253),(1389,122060287959175),(1393,136354073288824),(1395,441397847553171511),(1396,1139547608881946673),(1397,1117010915222388856),(1401,16913195062),(1402,1139531116745236676),(1408,33539064520742),(1410,32039854998555396720312336),(1412,122408425186410819356295234),(1416,125358754791478),(1418,14429241398),(1419,8523595835),(1421,119688342092277903713206338),(1425,262462330902642123870004674578),(1426,436895898266763281),(1427,4685941425713019543593),(1428,468430992672219143),(1430,46731995906053),(1431,486445391383175204),(1434,3837386691975785865248),(1449,118760544542855),(1450,8412688191693260423366),(1452,436896996302168093),(1453,549493036985049138),(1460,56628540227631),(1461,17614360195764928077450771906454241284),(1466,139103590686896),(1467,55531511914501),(1469,140754200207544),(1473,140754468774108),(1486,125909182677205),(1487,1153045214564901024),(1492,5704802357),(1494,1946337300),(1498,53332018438166),(1499,29139205857302),(1500,53329870954518),(1501,6509740052),(1506,1153045214564942039),(1510,15101255815),(1520,1567305453124837404),(1523,29140413816852),(1536,14227628085),(1537,69823015346224),(1540,138550747259012),(1545,1139547610023633044),(1549,34087612186641),(1551,69827176546359),(1552,8302034751047790600349),(1554,16980418724),(1557,69822679760918),(1558,69822679785494),(1559,47832917008437),(1561,1153045214430691535),(1565,7969952820925654245509),(1568,139102651064525),(1569,118761685901447),(1570,69824827285557),(1576,1135007170179031093),(1579,10804707348),(1589,727940178971584252433408524294),(1594,423386197889835030),(1607,828762948495523990),(1612,69825498677335),(1613,139103322153108),(1615,1153045214430666912),(1617,123314344747336099095494722),(1622,454892702778163205),(1623,468430988847120391),(1629,5839044627),(1632,1153045214564942037),(1635,34088014913568),(1636,55528894382125),(1638,10773348927599706152964),(1648,69826371084375),(1650,14905446623357140467741),(1653,252559716987521837668862312452),(1654,8486529194685113376822),(1657,963887429252317270),(1665,136901412503606),(1670,16711139430),(1672,136351723798648),(1674,14905446626106859135008),(1682,1648378493358686257),(1700,6510067760),(1707,1842030525804879918),(1725,34088014839825),(1728,855785096552431751),(1731,1148556447135899687),(1734,16912932990),(1735,16912465974),(1736,139102986404013),(1752,1819512527668027438),(1763,572013781216305193),(1768,1139540462795194525),(1772,140751381332143),(1775,436900846203306001),(1788,2751627281),(1789,262463237855265752722788368388),(1797,1139547610023633080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c3f18263030d 0xca20c3c4d90d1e 0x10c04c426d84da 0x55a021c8cb0482) (w 0x26606081750bf6 0xb8454e874316d5 0x2ce10180b28183 0x6211bcc43046d)) (q (w 0x18f402142418a46 0xb0e24485da8087 0x1b02163c48d0941 0xb1c3cf41ab8356) (w 0x9cc35982b4858f 0x14943478cc0856b 0xde410242d58ad2 0x3444102c357072e))) (q (q (w 0x21b42b4801b115e 0x4640768479117e 0x1f045dc8b591096 0xb664658043112a) (w 0x15a416a822d0119 0xb64451804305ab 0x88c1cb42d99196 0x22bc45f886d0272)) (q (w 0x232c0d685690036 0x1282111c043112a 0x1d435042db833a 0x1ba44248d7a85bb) (w 0xbb603a89b50d42 0xbb43cf848d05b5 0x4b44dc81390232 0x88c1a78355035a)))) (q (q (q (w 0xb6443688bf0622 0x232c3a6884b0ad2 0xe22111c043112a 0x88c16dc1d10b9a) (w 0x22bc45c88bf10da 0x6b409685690036 0x10c44a88cb01b2 0x4e408d884a8447)) (q (w 0x6b411188cd0c8a 0x1882111c043112a 0x228c244868f045a 0x232c2b485330446) (w 0x92111c2d90086 0x2a2179c2990622 0x5d433940a987ae 0xf940368185014e))) (q (q (w 0x2a442986fb0606 0xefc04f801303c6 0x1bc25e8311076e 0x6b4070813d00db) (w 0x88c07a88850a66 0x22543a6884b05b2 0x212204fc8cd0086 0xb1a053c3970e4e)) (q (w 0x1a841ce80a7058a 0x22fc436809f0232 0xc440d680e501e2 0x22543a6884b05b2) (w 0x3d444288cd0086 0x1c4176409f8446 0x1b6299806c8153 0x352415382c90f3d))))) (q (q (q (q (w 0x1a843748849053e 0x1b409e8119136a 0x21b404f8355069e 0x39407880e1117e) (w 0x3d44428533035a 0x1d3442582d90446 0x1b64668043112a 0x1b40d680e505b5)) (q (w 0x22fc43680d91172 0x3d4442801b115e 0x10c44a88cd0446 0x2341cc406d9196) (w 0x228c24487110366 0x221407082d900da 0xad2036c22301ea 0x3d444282d90a66))) (q (q (w 0x1b6465806d0446 0xc8a046c38505ad 0xaec0cc409f83c6 0x61600a889682eb) (w 0x920ccc25f0af1 0x9203fc08300fe 0x6c4464083824e 0x1b40218184824f)) (q (w 0x24ca12fcc450447 0x13845dc87c513ea 0x46c46788a7035a 0x1b431c806d0446) (w 0x97e036825f0cde 0x6f40ee81f90079 0xa9403f802504d2 0x7e600d824b0722)))) (q (q (q (w 0x3b45dc81190409 0x6c42181f90f5a 0x211c111814f09c2 0x340c0368841035a) (w 0x97c036883d109a 0x38462b8c9e83f3 0x1b417585251826 0x18e46228888840b)) (q (w 0x46c0fc806d040a 0x30cc00c42058446 0x137c292896484bf 0x1b42b7875900da) (w 0x18fc0fc8205107a 0x7e6111878f00da 0x88c0fc868b18a1 0x1b40fc868700da))) (q (q (w 0x48a0fcc06d0c7e 0x10c45d868b16f6 0xe22021c06d0c76 0x7442e682058bae) (w 0x211c41e801b1086 0x53c0d6874d0f1e 0x7e410c80430446 0x13ec4aa875e84d3)) (q (w 0x371c420429f8eb2 0x864134804312aa 0x3434021c06d03f2 0x2a9c681421980da) (w 0x7e403680430446 0x10e036863f0432 0x123461d8b530049 0x7944dd406d8792)))))) (q (q (q (q (q (w 0x7e62db82f683cb 0x22ea10cca830d91 0xcc3da42238d36 0x20843c842698f86) (w 0x44c10042a58f66 0x192c3d64113985a 0x170405a85c28403 0x130414a872c816b)) (q (w 0x8861108d80854f 0x22f204ac98b0129 0x190c427418d831a 0x190c44b42b5907e) (w 0x7942a342bb919e 0x79602184c10446 0x26a163c4110225 0x229a04dc76d1636))) (q (q (w 0x65a16bc88b0c86 0x2f20cbc4d50a4a 0xde46a440bd85c2 0x37ec0fc42d9831e) (w 0x81c1bb8c2b0492 0xb6e07280f105c2 0x1be2176c5e70031 0x224217cc2e116d2)) (q (w 0x130c45243018d86 0x286050884c8627 0x1c3218bc0330549 0xaf60218203057a) (w 0xbd61aa82f51805 0x20fa0a8c52f02a1 0x1eea18fc8450c8e 0xbda061c8bb0186)))) (q (q (q (w 0x4fa171c2e306a6 0x2222192c139009e 0xca644c87c50fde 0x4e409f832502bd) (w 0xddc06589a282bf 0xc7e324831e8197 0x21fa05fc0f7017d 0x652195c223034a)) (q (w 0x2c246ef4195810a 0x1a9c111432d8d8e 0x77c18f804303be 0x1e543478b9e83bf) (w 0x7b40ce87a10f26 0x6a409789250392 0x2b3c29d839b0336 0x7ec1a780cb036e))) (q (q (w 0x268c616832f03f2 0x193418782e106ee 0x191c55640cb8086 0x22c0ef80c30196) (w 0x4be323818c8197 0x4bc0dbc6411131 0xc02065c0cb031a 0x17742ec8277183e)) (q (w 0x1f5c43040cb8196 0x175c06b8034825f 0x13c01686c505ca 0xd609780ca805b) (w 0x3d446e802d027d 0x262c0ca402d835a 0x29ba027c7b702c6 0x9a418882f300fe))))) (q (q (q (q (w 0x1374622808b0142 0x3fc08681e50626 0x10c2608223090e 0x1e8405c83128197) (w 0x133c0d481ad0a76 0x33ac3ce805d027a 0x3c407289fd06ea 0x9a44dd811b185e)) (q (w 0x121c08680ff0116 0xc4a05cc0430982 0x191405041df8586 0x2e606588cf0172) (w 0x10c01a84c104a2 0x2494141895e806b 0x21fc3f787ba8197 0x79607080f501da))) (q (q (w 0xd5440f81c10185 0x7b645d81e5089e 0x7b20fcc1a90549 0x20f20f6c0350c8e) (w 0x72467942518c96 0x21e41aa8cc91302 0x36401a80cb01ea 0x10c17081ed0446)) (q (w 0x23c08380988197 0x23e0d88311004a 0xeb444681c90b59 0x3d453e813305f6) (w 0x21420d808f10f2 0x22c39387b50f26 0x20fc1aa825d04f6 0x36409780cb01b2)))) (q (q (q (w 0x10c0f68223006a 0xd405c8896806b 0x44a01ac04303da 0x6340f28925039e) (w 0xc3c0a784c1116a 0x53c17082c6810b 0x191c042408f861e 0x5ca042c6a7006a)) (q (w 0x191c04240998902 0x2e632582b4810b 0x214065c6471175 0x22440478034810b) (w 0x10c042822301b2 0x41e1b58746811f 0x2ab2089c6490445 0x21411180d9011e))) (q (q (w 0x3640db408f8086 0x10c0428223011e 0x6b40138086811f 0xdbc53040d98a86) (w 0xbcc20d82210f42 0x28413480d90626 0x1934622808b042a 0x230c4388223006a)) (q (w 0x2140478897090e 0x25ac458412f8086 0x5ce4c08ad10392 0xdc4072835503f9) (w 0x30bc5dd817313fa 0xe9446188710236 0xe342ce4173835a 0x1a8437080d50316))))))) (q (q (q (q (q (q (w 0x22c40e885d10bae 0xf141d281730036 0x230c4388035035a 0x2140478897090e) (w 0x22c13481df0086 0x225c243812f119e 0x21404788711186 0x1c740ad40358086)) (q (w 0x141c65186ff0dc6 0x9dc5528b35079a 0x262c06340858b26 0x3560868276811f) (w 0xbd41cb834f05f1 0x53c0b48377185a 0x3d4194412f861e 0x4bc18080fb01c2))) (q (q (w 0xc3c47c8347029e 0x5ce32184c1035a 0x2242c98b3502b5 0x57c090807505ca) (w 0x1a8c39086d10dba 0xc9437686e90d62 0x3dc4e08139027e 0x80203ac1ad0086)) (q (w 0xb6403a80e10fde 0x56e04581730982 0x80429984591621 0x22c0ad85cb02bf) (w 0x53a0adc1730086 0x3540ad818b8c96 0x56e021803502e6 0x9420c6cdb1014d)))) (q (q (q (w 0x130416c807501ea 0x10c0b980d502b6 0xb412841b7806a 0x13040ad8c01036e) (w 0x5cc05c803502e6 0x4ba0adc0350982 0x4be0d6874d068e 0x1aac09e818d00f5)) (q (w 0x3cc1e086c50d42 0x3c4072801b111a 0x4bc0d682d900ea 0x1ee021803310aa) (w 0xcc03d85cb024d 0x3d403a407b8086 0x1abc0c6412790f2 0x6541fa825900de))) (q (q (w 0x139c24b89850792 0x9c2bd819908ce 0x1e3c2a1800d07d2 0x1d9c0d682d9024e) (w 0x4bc03d8c010116 0x30040168878801b 0xfa40748198824f 0x34093878f0a86)) (q (w 0x1ec60084e50116 0x4bc0d6856f0c9a 0x354021815b006a 0x3601a8043025e) (w 0x53c1aa834f0179 0x1ee1708b69061e 0x260413e83710179 0x3ec03d839d072e))))) (q (q (q (q (w 0x2da4187814f035a 0x434448407b85c2 0x3a63228898817b 0x2f403d80a10066) (w 0xac12640fb8086 0x3407dc0fb024f 0x3601a804302b6 0x4be02185cf0409)) (q (w 0x192c41e82851085 0x22c09781d102be 0xd46e380d5035a 0x56e0c58043001a) (w 0x6c2f6823f10f1 0x36409781d10cba 0x10c6e380d5035a 0x57c07f885482bf))) (q (q (w 0x3401a804302b6 0x13040b980b8801b 0xd4006804301f6 0x2640f08bb6801b) (w 0x92c1f78af50f6e 0x49403f8025077e 0x7a456d84d30222 0x69462084d7029a)) (q (w 0x14c02887da8133 0xd22028c04301ea 0x173c30181ff06f2 0x2a411581368173) (w 0xb9442480af0d46 0x217c1cb862f0c66 0x23e440f8be705c6 0x5a40768357033e)))) (q (q (q (w 0x19545ad891a8153 0x16ec23784310816 0x2be4d182e10c02 0xcd433e862b0dcd) (w 0x3ee1bb8169183e 0x131c05781a9068d 0x32b401883fd01f6 0x1a8439c874b006e)) (q (w 0x92407b8db11aae 0x24944af8207153a 0xb841bb82f505b6 0xf3a018c4c102d2) (w 0xde05a8c6b0c02 0x409080cf0c66 0x1bb439086a30006 0x5a407b86e50db6))) (q (q (w 0x2ca42dc85c48003 0xb94350800380a6 0x1b3c00080890c66 0x3dc0b486ed0d3e) (w 0x1b14354813a8003 0x18cc17281d50006 0xd540d482f705f6 0xda000c0011382)) (q (w 0x1b9436d86ed0e42 0xde0a487b28007 0x14e48881490401 0xc4029809910f5) (w 0xd400684c10152 0x152c38f87528063 0x19542e084490b6a 0xde433c867d0c56)))))) (q (q (q (q (q (w 0x152c46b40538c06 0x18043a784ad0926 0x30407d86ed0072 0x5a41bb82f5138e) (w 0xe63a180f500a6 0x144001c1330005 0x1d0c01c80010b26 0x5a4029803101ea)) (q (w 0xc601a800d0982 0xc3c62281af10f1 0x164c07b80028113 0xc0708a688007) (w 0x940268b9d111a 0x244426e83910532 0x2f405488790f6a 0x22602187410112))) (q (q (w 0x4fc192811505b9 0x46436040998272 0x26407880e50d42 0x22c15281f9031a) (w 0x1d0405e80890066 0xd5c0fc40898086 0x14c1ca839b0066 0x1d04044818f06f2)) (q (w 0x14400140898086 0x3d401c80530002 0x1d0404480ab0003 0x340218031017a) (w 0x3540454003806a 0xc6021835712be 0xc201cc27110f5 0x6f4143403181da)))) (q (q (q (w 0x6943d9818700a7 0x16cc01c868f0062 0xd40218003001a 0xe607a820e8063) (w 0x12241bf80210b21 0x66c02784d90d1e 0x3d40b4808b0072 0x172c00684c10062)) (q (w 0xc601a80430006 0x1cc4347805316e9 0x197407c803300d2 0xc2e580310e82) (w 0xe01a800d0086 0x216442a81a510a1 0xc602180ff1752 0x93a029c64b1081))) (q (q (w 0x2f9c404863300e6 0x173c0768357033e 0x69401b40698086 0x35403480531222) (w 0x10c01880b91b8e 0x14e0958018806f 0x24c32d83ad087d 0x262c02985350bf2)) (q (w 0x14e42087b70f2a 0x841c78b830fc9 0x14c260868f06fe 0x1a401b80f51bf2) (w 0x371c01880b901aa 0x1a82029c5b30086 0x164c0e980510bae 0x1bb4029807383a2))))) (q (q (q (q (w 0xdc07a874313c2 0x371c06a80b90062 0x3e201bc0430b9e 0x14e32e8741062e) (w 0x4dc11c83a30735 0x14c03c81a9059e 0xc405c80d500d2 0x173c6e380370142)) (q (w 0x7e404340538086 0x384072821b10f2 0x184296865d00a6 0x2e46e380d500d2) (w 0x10c01b87410062 0x1ac022811e80a7 0x32bc2eb8b2f0856 0xc402981d1132e))) (q (q (w 0x11602185cf0172 0x1cc3a080f90cb9 0x3d43a189e10dda 0xdc3a080450156) (w 0x8546e380b901aa 0xc432680030b9e 0xe0218035001a 0x190c45381a51111)) (q (w 0x161c1398062806f 0x137444c86850912 0x49c3a08033094a 0x19201bc043006e) (w 0x181a022c52d0336 0x9143a5877317c2 0x2fc37686ef016a 0x164c02c80510466)))) (q (q (q (w 0x11401c89c10b96 0x4412688a70f8a 0xc04018808b093a 0x3d402180f70f1e) (w 0x16f43d14011806e 0x1f146fc88a70a5a 0x22c008802b049a 0x127407a878f0602)) (q (w 0x340188003006e 0x2bca001c043006a 0xc01a88c300f6 0x6c18d83f0801b) (w 0x26142ff807f0792 0x119c24b8ce10622 0x15ec0cc884d0f86 0x1ec045869307d2))) (q (q (w 0x230c438864d035a 0x150c443856f0cda 0xd4001800d112e 0x230c06c40118086) (w 0x3444b801110e2 0xb6403a400d8006 0x230c438807b005a 0x343c780f50006)) (q (w 0x35c0a14011806a 0x91435081d10a0e 0x1d1409783250e32 0x440d688dd165a) (w 0x21c401a800d01ea 0x13e2006c0031186 0xc4403f80db12de 0x1f0c42685270366)))))))) (q (q (q (q (q (q (q (w 0x230c438808b188a 0x22940d2889709ba 0x4bc1c9811e8023 0x265c50f8027083e) (w 0x22c429d84f903a2 0x6cc026801b01b6 0x2134118852705e6 0x225c00e8011057a)) (q (w 0x16cc44381a509ba 0x230c4388043006a 0x46001800d114a 0x6a43d0855b01a1) (w 0x1f0c00085cb0072 0x229446188710116 0x10c24e84870f1e 0x40598af28003))) (q (q (w 0x34008849d090e 0xc4618871006a 0x8cc04c86ec8003 0x6c0ca88b10f42) (w 0x16cc00e80f71382 0x22c3e183d5035a 0xac46188710576 0x312006c8cf0086)) (q (w 0x1b6c3b5820b0c0e 0x3cc1198b350782 0x3400d88b10b26 0x230c43881ad00f6) (w 0x16cc467802b003a 0x10c01a80030002 0x22c16187c2801b 0x230c438800d114a)))) (q (q (q (w 0xc00088cf0056 0x2a9c6c7400d8086 0x415d8035001a 0x159c13040018006) (w 0x1f1432187b48007 0x460158888801b 0xb62a082f10af5 0x1374388899b0325)) (q (w 0x902018c1b30a4e 0x6c1fb8a170a2e 0x1f9c01240358ac2 0xefc13185671886) (w 0x2ae425d851d02a2 0x87201bcc4109ae 0xe601f87e3069a 0xc8c0d1828d0425))) (q (q (w 0x10e14d883c807f 0x12440ae821102ad 0x11604680a508f6 0x1360d6811b037d) (w 0x14600083611495 0x14e00081030611 0x2b441a82370385 0x25fc2ea40598002)) (q (w 0x221a030c3770406 0x40b5801b184a 0x15f433d8ca280c7 0x189c0a9846700de) (w 0x2c0407e85ff03f6 0x1a4c558833d0b46 0xb14567827f0716 0x26240b48397184a))))) (q (q (q (q (w 0x6b4015856f06ee 0x400d806302d6 0x1ae000829080d3 0x6c0158069119e) (w 0x1a4035884c80d3 0x22040264069829e 0xd6a039c02b1112 0x1ce01580730016)) (q (w 0x211c42783f90581 0xac0a78073107a 0x41b4866880e7 0x1ee06f87b280eb) (w 0x23fc443888100ea 0x6c01588890b2e 0xf24531804280eb 0x173c2cc8b270bfe))) (q (q (w 0x15e429d864710fe 0x1a443c807509fe 0xac44481ad00e6 0x28c03d40438036) (w 0x220444380750086 0x10e00d802b1112 0x168c10180fd1a49 0xe5c39f8243067a)) (q (w 0x6b41bb81691312 0x2a3c46740758ee2 0x1ee00d802b09fe 0x11141e180e1060d) (w 0xd3403d85790afa 0x72c03a88c71a2a 0xac0218595165a 0x1cc0348755035a)))) (q (q (q (w 0x2a3a021c0010036 0x91c426807586d2 0x1ee000801b09fe 0x38451588271099) (w 0x15e42be85450786 0x20f442382b500f6 0x6b403487550086 0x10e000801b00e6)) (q (w 0x26d437b81610cf5 0x3f458d8b091946 0x141c558833d125e 0xb42034c00104fe) (w 0xf0c05885c90dee 0x1a42bc857d0a8a 0xe2c567827f022e 0x2a940f58397153a))) (q (q (w 0x6b41bb81691312 0x5ac61288ca80d3 0x1d446540738002 0x292a03ac00109fe) (w 0x98c05284650c2e 0x1e7c2fc80970942 0xddc2bc853b14c2 0x2b8c0d68643119a)) (q (w 0x41b485ed1ba2 0x1e3c4658895118a 0x6c442875500ea 0x4021884b00e6) (w 0x51c03b821880eb 0x2ed43f8833b01a6 0x2c14213891314f2 0x14242bc857d0a8a)))))) (q (q (q (q (q (w 0xddc53081a11296 0x6c44288bf00e6 0x40b888ca80e7 0x1f0409a8073119a) (w 0x6c442814f00ea 0x932021c0431096 0x18f40b881850e9a 0x1ce000801b110e)) (q (w 0x1d63c7863d0309 0x18f423e407380e6 0x10c00d8073109a 0x41af83048087) (w 0x1de3c7818480e7 0x1ee03e80810049 0xc2203ec0010609 0x418540818002))) (q (q (w 0x2260008108810f 0xbfa045c0010205 0x4085408d8002 0x25e00081f08127) (w 0x20a2051c00106d1 0x40f940a58002 0x2b600082928153 0x8d2057c001105d)) (q (w 0x441a40b18002 0x3e000800e8167 0x2ac205ac0011645 0x441d40b98002) (w 0x3060008ab2817f 0x95a002c0010009 0x42bf40c58002 0x3460008864819f)))) (q (q (q (w 0x21aa069c00110cd 0x413a40d78002 0x36e000888281b3 0x3332072c0011125) (w 0x413c40ed8002 0x3d6000869c81e3 0xaa207bc0011189 0x41ee41038002)) (q (w 0x42e00088e68213 0xc8208cc0010f2d 0x4193411f8002 0x41600081048243) (w 0x11a092c00111e5 0x40f340478002 0x4be000816a8257 0x17a099c0010389))) (q (q (w 0x40e3405f8002 0x4de0008144826b 0x8a09dc00104a9 0x407540238002) (w 0x4c6000813081d7 0x182000c00102a5 0xd14255414589b2 0x112431a81310d6a)) (q (w 0x2c9c4b389df0632 0xddc03582030b9e 0x229c44f814f0b2e 0x6c021887b0056) (w 0xe1c02184c1114a 0x222a098c01b0086 0x10c43d878f0c8e 0x10c098889d0036))))) (q (q (q (q (w 0x4c431e88a28263 0x1e3c43d41318086 0x222c00d8043028f 0x92098c0430262) (w 0x2cc5e6807f10ae 0x5d4114414989b2 0x2a4400080490572 0xb14043807d09a6)) (q (w 0xe6c1a6811100de 0x67c48c8139027e 0x1f0c2ad8bcd01de 0x52409784d90b66) (w 0xddc0978c2500c6 0x4c403584c10576 0x55a000c06b0196 0x2445ba80ad056e))) (q (q (w 0x232c024c68f00a2 0x22ea031c63d028a 0x18e03186470092 0x130403180490575) (w 0x102000c1310002 0x594012851b04c6 0x122426c8bcd00ca 0x1060d980b30ab6)) (q (w 0xac39681db01f1 0x4c400d84870036 0x1efc5ba40638002 0x15a4005819f0cde) (w 0x121c06d80f90ece 0x4c400080630036 0x402488408003 0x6000884d0086)))) (q (q (q (w 0x15a2005c7591195 0x2212021c48700ee 0xac44c40118022 0x4bc0804049912a) (w 0x4ec0708137069a 0x18e000805f026a 0x50a035c64b0001 0x9143508507092a)) (q (w 0x23a056c7190b92 0x23e24680b300f6 0x10e24381270085 0x1b4405680ed195d) (w 0x17fc02b86e90dda 0xb3c3c9848d0c46 0x173c2cb82c50596 0x215413b8b2d0f36))) (q (q (w 0x18c1878649111e 0x6c43c8049112a 0x2b6035800100be 0x14ec3b381410f25) (w 0x8ec2bc89d300f2 0x24340e484ff075a 0xc742d5866901ea 0x17b4056839d069a)) (q (w 0x223c2e7801b10f2 0x402f80630c92 0xe9a03cc06b112a 0x37440d8810f008a) (w 0x21c3b3805b012e 0x384077806f0f26 0xac09c813d137e 0x2b41ce834d09ca))))))) (q (q (q (q (q (q (w 0x6c43c85ed0ebe 0x2254000805f00c6 0x2a04191404580d6 0x11408880790b56) (w 0x1d7c056839b06de 0x17c24385ed01f2 0x4324888f0b9e 0x6c035889500c6)) (q (w 0x23f2022c06b030a 0x16e2a183e902de 0xd3405188fb0f65 0x220464c84ff0cd2) (w 0x1e6031801b10a2 0xac4376803b0131 0x47410b8057073a 0x1ecc02885ff058a))) (q (q (w 0x36c347809116ea 0x121c47f807910f6 0x1e6c2cb88511102 0x6c03583c50022) (w 0x18c000805f008a 0x6c3c780448037 0x92000c0010c7e 0x6e06b84d715b6)) (q (w 0x11606b84d700b1 0x1460b480df0f85 0x310404580030035 0x1140288003806e) (w 0x1bc401d82ee8037 0x1ba434f81171506 0x5a413f8351085e 0xddc4c48397159e)))) (q (q (q (w 0x6c001884c806f 0x1a9401787008037 0x1cac27786f10d7a 0x40d680050936) (w 0x164c323887e805f 0x24bc07e802f15ce 0x45c13f80b90cae 0xe5c54e8acf1296)) (q (w 0xddc6a4803703d6 0x6c43e8881107a 0x40d68005029e 0x2b9c2c9820c8037) (w 0x168c49780fd005e 0x9fc05c86571602 0x2a74567894b022e 0x352401b81eb072e))) (q (q (w 0x20fc446889106ee 0x53c00281ad0036 0xc452401b8002 0x6e00d888b10f6) (w 0xbe08580cf0049 0x92022c0cf03e9 0x202028c08b0126 0x6a02bc0930266)) (q (w 0x2c401740598c96 0x57419181d703c6 0x225c017c1350046 0x1409a8057021e) (w 0x400d805910f2 0x164325888a80b3 0x141c3c6401b8036 0x21459a87bc80b3))))) (q (q (q (q (w 0x2a94002859301e6 0x29a031c00100b2 0x6b41c682cd065a 0x2c52035c37306f2) (w 0x1a442181ad00c6 0x40b4814f000a 0x1ccc592818880c7 0xb2405c86570372)) (q (w 0x53c426808f0f16 0x9fc16287ad154a 0x89c0d68d49072e 0xab203cc0011086) (w 0x21605d80b700e2 0xfc433b83ad03ed 0x1af404284670ae2 0x377a042c1890816))) (q (q (w 0x1540d540918a8a 0x21438d89e900e2 0xa0c14480910816 0x1ac0e080b90516) (w 0x262c0ca878b164a 0x1fc0d68aa5109a 0x210c11387ad0166 0x1e41b98379029e)) (q (w 0x33b42e583d90002 0x1a4421816900c6 0x156000814f000a 0x13b40e483af0e09) (w 0x2b9c0fd8493007a 0x2e42c98b01125e 0xe5c0b480fb0c02 0x2b3c16283770376)))) (q (q (q (w 0x191c44e403d9312 0x1edc059807f007a 0xf6000889b006e 0x1a4c06485fd0c51) (w 0x67403d848d0ca2 0x58c0cf804f0166 0x19b401e819b0546 0x6c02a8841029e)) (q (w 0x23c3db403d8002 0xb3c6728795114a 0x26242ca86a1058a 0x114039404f965a) (w 0x28b40ab80a90002 0x2cc03d848d0192 0x13c0cd82a302c6 0x2a740a7803d0eaa))) (q (q (w 0x5a402a884106ee 0x191c17e403d8036 0x400d8055007a 0x41578716807b) (w 0x2cc0bc80eb008b 0x24240ee8432809f 0xf1c0a5817d002e 0x9402283f102ee)) (q (w 0x4059807f055e 0x13c04381330c8e 0x5e57180b300fe 0xabc1f88abb078d) (w 0x403f80a3020a 0x1140518016808b 0x5e059898b15c6 0x1160998105010d)))))) (q (q (q (q (q (w 0x5c1f88535078d 0x2cc03f8aeb055e 0x114000898b15c6 0x19b424e88cb0146) (w 0xd4459286c6802f 0xb42022c359035a 0x2b3c34f80450de2 0x1fc41a883590736)) (q (w 0x5c3e0809d0a8a 0xddc00281ad1296 0xf442588bf1146 0x5e000814f0036) (w 0xf607b80a50049 0x1a200bc64b002d 0x6c4458855000a 0x27a022c001002e))) (q (q (w 0x29401e815d021e 0x1ed424381350046 0x11441f8005044e 0x5c44688911116) (w 0x5e000801b093a 0x6e1d889a503a5 0x5a022c63d002d 0x306a00bc045030a)) (q (w 0x92022c79502c6 0x434026404f87ae 0x5a026c30f029e 0x75c64740558e9a) (w 0xa745824063826a 0x9a402dc16f00b6 0x108c2bd8063018a 0x6b4604802d0466)))) (q (q (q (w 0xcc00e80571162 0x4d407f85430982 0x360200ec0010b66 0x1d9a034c13503c6) (w 0x15ec034803d00b6 0x57401682330846 0x19c401185cb035a 0x150c260801d090e)) (q (w 0x44c000813501fe 0x7626080d50142 0x5c260802f0ad1 0x15a409a80570026) (w 0x232c42580170982 0x4e00b8055003a 0x15409584fb08e1 0x18fc41e401d8026))) (q (q (w 0x130403b8055003a 0x7d2009c013002e 0x73405a401d8bea 0x338414b84c90b7e) (w 0x164c2a184971296 0x6642c18728805b 0xbe0d684230f1e 0x26c20084a91369)) (q (w 0xb632a8ce1005a 0xfa464c8423005e 0x1e6c1e28027162e 0x22c446188710ba2) (w 0x40d685431196 0xf608f81f4805f 0x21c0008533020e 0xd3447d40558146))))) (q (q (q (q (w 0x21b445f8d9100b7 0xf6000803d0066 0xf2035c1ad042d 0xf62a181ad10e6) (w 0x1c61bc83730dd1 0x1f0402d803d010d 0xcc45f886d00aa 0xd4466386e8807b)) (q (w 0x1c403581ad11f6 0x2243e0822500d6 0xcc45f886d007a 0x1d3400b802f002e) (w 0x9aa017c013002e 0xb40cc403d834e 0x32643cd83e90846 0x1340d683c5004e))) (q (q (w 0x21442e88b17007a 0x121c33888851102 0x150c260878f005e 0x9e00080170026) (w 0x199a016c0af03e9 0x21a017c08d01ba 0x11cc0238665003a 0x405f84b902a2)) (q (w 0x740178050803b 0x1d34426868b09f6 0x5c00084e10c7e 0x20f2009c0270026) (w 0x130403b863f0e9a 0x4e0098027002e 0x22c2013c0a11095 0xbe00088af0cba)))) (q (q (q (w 0xdb4022808b00d9 0xa7c270812b003a 0x18ec44e84c106ee 0x5c18988a30d16) (w 0xa7a00ec013114a 0x130400e88410242 0x4c00b83131146 0x32ec13783d0803b)) (q (w 0xf61e281150932 0x4c00b801d028d 0x12241368bc48027 0x40cb868f09b2) (w 0x102404a87b8802f 0x339200ec0010ade 0xc9409f803700ce 0x21f400e80ef033e))) (q (q (w 0x217454e87e5032e 0x223400983771156 0x22c44468b110002 0x234609401d8002) (w 0x382c022c5250cce 0x74260802f0ce2 0x400988b10d1e 0x2d541e98768803b)) (q (w 0x2cc6108065004a 0x2f3424484d90366 0x67c01b40258002 0xc60448030806f) (w 0x314188808300c5 0x4844aa404780ae 0x1562ad8016809b 0x69400b80250f85))))))))) (q (q (q (q (q (q (w 0xc3c0a780370ab6 0x191c19540178026 0xf6401c8b54804b 0x4c24484d9034a) (w 0x6d43cc40578002 0x15c0618a41043e 0x18401280cb0d1e 0x15bc00b84d90912)) (q (w 0x69412840178026 0x192c51540258026 0xe3c010852d06fe 0x94579855b0d1e) (w 0xbb200bc0170026 0x14b407280218366 0x215401b80390e62 0x4c18781af0d1e))) (q (q (w 0xbb2012c017112e 0xde347852d01ca 0x339459683250d41 0xdc2d0819f01de) (w 0x1eac3c981b50072 0x6bc43c8a9d004a 0x21543268013112e 0xddc18780171122)) (q (w 0x640de8dd8804b 0x28c072893b0542 0x326a01cc68f0a5a 0x112c1e6405180a2) (w 0x223c3ed84ff14b2 0x192403181fb0206 0x4e40378111007e 0x14443c80ef027e)))) (q (q (q (w 0xe43da815d00d2 0x17c4488023026a 0x82011c0130d1e 0x14b405180e51276) (w 0xe600980218d1e 0x149411684dd04bd 0xfe347887902f6 0x2af451684ff0205)) (q (w 0x1e4c362806f036a 0x6c09c813f064a 0x1ed401f80ef043e 0x17c42a80230072) (w 0x122444b868f107e 0x172c08940238026 0x9400e883f0046 0x1540054017802e))) (q (q (w 0x8e00980170ade 0x2c01180151129 0x2e00b80130ade 0x2aa42df88a10445) (w 0x46c1bb88e50632 0x4a00ac4c10142 0x5400540178062 0x7241d94023826a)) (q (w 0xec03e8719027e 0x172c02f834d12b6 0x2b3404c82d0804b 0xa0437286ed0de6) (w 0x2c1cb839d06e6 0x4c0558025003a 0x17c11980f30b26 0x9600e800b0b96))))) (q (q (q (q (w 0x1a3c051893b006d 0x240d98047090e 0x543248223004a 0x4c260810d01fe) (w 0x232a004c0230016 0x2c260801585aa 0xeea004c0090026 0xb7c1a8803b025a)) (q (w 0x6ec1cd803104d2 0x3fc08684c1072e 0x2122011c05f078a 0x9a410b82df04b6) (w 0x130400980230062 0x1e6c1e280ff021a 0x8e005801d00be 0x256c390803d0d41))) (q (q (w 0x5c13482df04ce 0x3fc08684c10046 0x2c02f879b078a 0x1cc416f822e802f) (w 0x1e6c00b84870042 0x1304009805f078a 0x5e00580ff021a 0x1dac2f281d90d31)) (q (w 0xb9c0c486050802 0x112402e82ab0c66 0x31d46158a3f0632 0xddc54e8aa90a06) (w 0x5c050811b03de 0x742e884c101fe 0x4a004c0090016 0x2c00484c1002a)))) (q (q (q (w 0x401680808013 0x240ac8012802b 0x255402282ea802f 0x8600980090d22) (w 0xddc0cf8ae90735 0x1d9c2e682030f4e 0xbac091847d01a2 0x18ec00584c1003a)) (q (w 0x4c2448021002e 0x134009400b8012 0xba004c00b0012 0x2400088b30c86) (w 0x642b280f08017 0x1a0c00782bf02a2 0xc44c800f84e6 0xe00482bb0012))) (q (q (w 0x1e8431b85df02cd 0x3040ca82e90932 0x12740aa83d50332 0x4e00481ad119e) (w 0x38c01d82d3051d 0xa45dd80130f86 0x4f41b8811b035a 0x14f41198b3503d6)) (q (w 0x4340198593035a 0x4e08d85cb0412 0x233c00980350625 0x130401380090066) (w 0xe005814f0006 0x1a62009c0090629 0x140438d8b7701ce 0x3cc59a80130dfe)))))) (q (q (q (q (q (w 0xb5c0d680590466 0x2c2e58593029e 0x10c02a8009118e 0xac46780110f1e) (w 0x2252001c0090006 0x2e0048003047a 0x13042b4800f1199 0xc465800b0012)) (q (w 0x2e00480e88007 0x2c01980091b19 0x2262005c0030c96 0xac26880070c96) (w 0xc2d9800b0022 0xa005c0010012 0xe004800b1a22 0x22f400486471131))) (q (q (w 0xa52005c0090006 0x2c3c780110012 0x190c111400b8012 0x2e00580030c82) (w 0x233400186411171 0x232a001c0090016 0x774058400b801e 0x1fc12981a300fa)) (q (w 0x233c09580530c76 0x222402580090006 0x1d400186390012 0x2554453400f8006) (w 0x18fc00140138012 0x2b5400a4003801e 0x3e06c848d0362 0x13cc084816d0231)))) (q (q (q (w 0x258c063801900f6 0x4740d8848d0606 0x1200ac089024a 0x40018009052a) (w 0x1bc29b87a2802f 0xf2423983f5002a 0x1734101836d0032 0x138445e830312c6)) (q (w 0x22400b88cd0c76 0xc002804b1166 0x1cea00ac0010012 0xfd200cc003059e) (w 0x643d1848d13fe 0x1734101836d0792 0x233431d84e1117a 0x543e281a1002e))) (q (q (w 0x2445980050236 0x233200ac0010006 0x5442780170c7e 0x231c15940158012) (w 0x1f14004800310ea 0x2264427811b0062 0x544538009034a 0xa9c44c40178012)) (q (w 0x4a00cc009034a 0x5c00c88cd0242 0x4e0048015114e 0xa40608d870199) (w 0x46c0d68bbb078a 0x560008003000a 0xf1456688c319c9 0x46c0d68bbb002a))))) (q (q (q (q (w 0x53c0008003000a 0xc00980050066 0x190c32680270002 0xc3400140158026) (w 0x5c0078794802f 0x222c08d864d0eaa 0x22400188410c86 0x33943068bac801f)) (q (w 0x1edc001811b0546 0x210444f888b001e 0x4c321814f002a 0x4c31c800a801f) (w 0x1914009400b801e 0x6bc15d400b8016 0x238a007c009034a 0x213405e87c30252))) (q (q (w 0xcc1e28003029e 0x7c0cd800f034a 0x3e00180310d12 0x166c06980bf009d) (w 0x183c0c0818302fe 0x15841fb85c70322 0x1a2400f863909ba 0x19140058013001e)) (q (w 0x19bc008400b8026 0xb5a005c0090016 0xc0008009000a 0x3e24e800a800b) (w 0x22cc2e880070009 0xc004800b119a 0xdec67240058002 0x6c5d688f1033e)))) (q (q (w 0x21d44638265001a 0xc45985d1000e 0x3600080090016 0x12400680410009) (w 0x22cc2e88007056a 0xc0058009119a 0x124325800f0002 0x22cc46685d1000e)) (q (w 0x24007800b0006 0x122000c6430002 0x24005800f0f1e 0xe31e80018002) (w 0x2c00180770001 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  intro h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h116 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R u37 Z1878 37),Z2823⟩,⟨⟨(R u100 Z180 100),Z4118,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),(R u100 Z2050 100),Z3291⟩,⟨Z492,Z1328,Z2330,Z3560⟩,⟨(R u79 Z756 79),(R u79 Z1591 79),Z2470,Z3896⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u37 Z1906 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u79 Z331 79),Z4136,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),Z2124,Z3325⟩,⟨(R Z538 u15 15),(R u123 Z1387 123),Z2365,Z3649⟩,⟨(R u12 Z790 12),(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u58 58) u178 178),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,Z1958,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,(R u85 Z1170 85),Z2170,Z3417⟩,⟨(R (R Z639 u5 5) u15 15),(R u21 Z1461 21),Z2387,Z3706⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),(R (R Z2615 u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),(R u101 Z1998 101),Z3204⟩,⟨Z459,(R u57 Z1239 57),(R u100 Z2263 100),Z3505⟩,⟨(R Z697 u142 142),Z1533,(R u79 Z2418 79),Z3810⟩,⟨Z908,Z1809,(R u101 (R u85 Z2742 85) 101),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u37 Z1885 37),(R u120 Z2837 120)⟩,⟨⟨Z247,Z4123,Z247,Z247⟩,(R u21 Z1084 21),(R u120 (R u100 Z2054 100) 120),(R u120 Z3298 120)⟩,⟨Z504,(R (R Z1338 u89 89) u122 122),Z2342,Z3603⟩,⟨(R u79 Z764 79),(R u79 Z1599 79),Z2483,Z3901⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,Z988,(R u37 Z1910 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u79 Z344 79),Z4141,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1141 21),(R (R Z2139 u44 44) u170 170),Z3351⟩,⟨(R u79 Z556 79),Z1429,Z2369,Z3665⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3943⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1029,(R u37 Z1969 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z405,Z4161,Z405,Z405⟩,(R u32 Z1190 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3445⟩,⟨(R u79 Z645 79),(R u85 Z1481 85),Z2399,Z3746⟩,⟨Z883,Z1765,(R (R Z2643 u113 113) u116 116),Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),Z2020,(R (R Z3209 u122 122) u125 125)⟩,⟨Z469,(R u57 Z1251 57),(R u37 Z2278 37),Z3521⟩,⟨Z709,Z1545,(R u79 Z2427 79),Z3817⟩,⟨Z924,(R u100 Z1855 100),(R (R Z2775 u56 56) u62 62),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,Z962,(R u101 Z1892 101),(R u120 Z2841 120)⟩,⟨⟨Z287,Z4127,Z287,Z287⟩,(R u85 Z1104 85),(R u57 Z2067 57),(R u120 Z3307 120)⟩,⟨Z512,Z1358,(R Z2353 u62 62),Z3613⟩,⟨(R u79 Z772 79),(R u32 Z1614 32),Z2487,Z3907⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4045,(R u1 Z41 1),(R u1 Z41 1)⟩,Z995,(R Z1931 u166 166),(R u57 Z2926 57)⟩,⟨⟨Z372,(R Z4146 u62 62),Z372,Z372⟩,(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3357⟩,⟨(R u12 Z567 12),(R (R Z1445 u76 76) u96 96),Z2373,Z3689⟩,⟨(R u79 Z805 79),Z1732,(R (R Z2593 u116 116) u122 122),Z3948⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4081,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1038 u116 116),(R u37 Z1973 37),(R u123 Z3088 123)⟩,⟨(R u1 Z415 1),(R Z1205 u56 56),(R (R Z2196 u59 59) u171 171),Z3491⟩,⟨(R u79 Z660 79),(R u32 Z1503 32),Z2409,Z3752⟩,⟨Z898,(R Z1788 u36 36),Z2662,Z3986⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4099 u62 62),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1066 85),(R u100 Z2042 100),Z3226⟩,⟨(R u12 Z473 12),Z1296,(R u37 Z2290 37),Z3545⟩,⟨Z719,(R u32 Z1554 32),Z2437,Z3824⟩,⟨Z929,(R (R u100 Z1867 100) u116 116),(R u120 Z2792 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u101 Z1898 101),(R u120 Z2899 120)⟩,⟨⟨Z293,Z4132,Z293,Z293⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z3319⟩,⟨(R u12 Z521 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2358,Z3639⟩,⟨(R u79 Z776 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2551,Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4051,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1937 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z378 u136 136),Z4151,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1166 85),(R (R Z2166 u105 105) u122 122),Z3375⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2379,Z3694⟩,⟨(R (R Z829 u76 76) u96 96),(R u100 Z1750 100),Z2606,Z3953⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R Z3129 u62 62)⟩,⟨(R Z429 u137 137),(R u120 Z1221 120),(R u100 Z2254 100),Z3498⟩,⟨Z684,(R u32 Z1514 32),Z2414,Z3757⟩,⟨Z902,(R u100 Z1799 100),(R u37 (R u21 Z2716 21) 37),Z3992⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4114,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3553⟩,⟨Z723,(R u32 Z1562 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨Z934,(R u37 Z1873 37),Z2796,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4017,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u37 Z1879 37),Z2824⟩,⟨⟨(R u100 Z183 100),Z4119,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1081 21),(R u120 Z2051 120),(R u120 Z3292 120)⟩,⟨Z495,Z1331,Z2333,Z3598⟩,⟨(R u79 Z758 79),(R u79 Z1595 79),Z2474,Z3898⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u37 Z1907 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u79 Z334 79),Z4138,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1131 21),Z2126,Z3326⟩,⟨(R u79 Z550 79),(R Z1388 u89 89),Z2366,Z3651⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1672 1) 37),(R (R Z2565 u58 58) u178 178),Z3917⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R u37 Z1959 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z401,(R Z4158 u62 62),Z401,Z401⟩,Z1180,Z2181,Z3422⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1462 21),Z2388,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,(R (R Z2616 u59 59) u179 179),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R u101 Z1999 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u12 Z460 12),(R u57 Z1242 57),(R u100 Z2266 100),Z3506⟩,⟨Z702,Z1536,(R u79 Z2421 79),Z3811⟩,⟨Z920,Z1817,Z2753,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4023,(R u1 Z10 1),(R u1 Z10 1)⟩,Z957,(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120)⟩,⟨⟨Z262,Z4124,Z262,Z262⟩,(R u21 Z1085 21),(R u100 Z2055 100),(R u120 Z3301 120)⟩,⟨Z505,(R (R Z1339 u89 89) u122 122),Z2344,Z3604⟩,⟨(R u79 Z765 79),(R Z1601 u96 96),Z2484,Z3902⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3352⟩,⟨(R u79 Z557 79),Z1435,Z2370,Z3666⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,(R u37 Z1970 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z406,(R Z4165 u62 62),Z406,Z406⟩,(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3446⟩,⟨(R u79 Z647 79),(R (R Z1496 u89 89) u125 125),(R Z2404 u15 15),Z3747⟩,⟨Z894,Z1782,Z2649,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),Z2026,(R Z3210 u122 122)⟩,⟨(R u12 Z470 12),Z1256,(R u37 Z2281 37),Z3522⟩,⟨Z713,Z1546,(R u79 Z2428 79),Z3820⟩,⟨Z925,(R u100 Z1859 100),(R (R Z2777 u56 56) u62 62),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,(R u101 Z1894 101),(R u120 Z2842 120)⟩,⟨⟨Z288,Z4128,Z288,Z288⟩,(R u85 Z1106 85),(R u57 Z2070 57),(R Z3313 u96 96)⟩,⟨(R u12 Z515 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2354 u62 62),Z3632⟩,⟨(R u79 Z773 79),(R u32 Z1620 32),(R u57 Z2490 57),Z3908⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4047,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1001,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨(R Z374 u136 136),Z4147,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1156 85),Z2154,Z3359⟩,⟨(R u12 Z570 12),(R (R Z1446 u76 76) u96 96),Z2374,Z3690⟩,⟨(R u79 Z807 79),(R Z1734 u36 36),Z2594,Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u116 116),(R u37 Z1974 37),(R (R Z3104 u116 116) u122 122)⟩,⟨(R u1 Z417 1),Z1214,(R Z2218 u105 105),Z3493⟩,⟨(R Z669 u69 69),Z1506,Z2411,Z3753⟩,⟨Z899,(R u100 Z1796 100),(R (R Z2672 u36 36) u56 56),Z3989⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4100 u62 62),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1068 85),(R u120 (R u100 Z2043 100) 120),Z3227⟩,⟨(R u12 Z474 12),Z1305,(R u37 Z2291 37),Z3546⟩,⟨Z720,(R u32 Z1557 32),Z2439,Z3825⟩,⟨Z930,(R (R u100 Z1868 100) u116 116),(R u120 Z2793 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u101 Z1901 101),(R u120 Z2900 120)⟩,⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),Z2086,Z3321⟩,⟨(R u12 Z522 12),Z1372,Z2359,Z3641⟩,⟨Z777,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2557,Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1938 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z379 u136 136),(R Z4152 u62 62),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1167 85),(R (R Z2167 u105 105) u122 122),Z3380⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u21 Z1455 21),Z2382,Z3696⟩,⟨Z830,(R u100 Z1751 100),Z2607,Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1995 101),Z3198⟩,⟨(R u65 Z434 65),(R u120 Z1224 120),(R u100 Z2257 100),Z3500⟩,⟨Z690,Z1517,(R u79 Z2415 79),Z3773⟩,⟨Z903,(R u100 Z1800 100),(R u37 (R u21 Z2719 21) 37),Z3995⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4115,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1076,(R u120 Z2047 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3555⟩,⟨(R u79 Z751 79),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3870⟩,⟨Z936,(R u37 Z1874 37),Z2797,(R Z4013 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4018,(R u1 Z6 1),(R u1 Z6 1)⟩,Z946,(R u37 Z1880 37),(R Z2829 u56 56)⟩,⟨⟨(R u100 Z186 100),Z4121,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1082 21),Z2052,Z3293⟩,⟨Z502,(R (R Z1336 u89 89) u122 122),Z2336,Z3599⟩,⟨(R u79 Z759 79),(R u79 Z1596 79),Z2477,Z3899⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,(R u37 Z1908 37),(R u120 Z2909 120)⟩,⟨⟨(R u79 Z335 79),(R Z4139 u62 62),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1133 21),Z2135,Z3327⟩,⟨(R u79 Z551 79),Z1422,Z2367,Z3661⟩,⟨Z792,(R u37 (R u1 Z1677 1) 37),(R (R Z2566 u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1026,(R u37 Z1960 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z403,(R Z4159 u62 62),Z403,Z403⟩,Z1182,Z2185,Z3427⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1470 u157 157),Z2390,Z3743⟩,⟨(R u85 (R u65 Z862 65) 85),Z1758,(R (R Z2618 u59 59) u179 179),Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4091,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),Z2009,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u12 Z462 12),(R u57 Z1245 57),(R Z2272 u76 76),Z3517⟩,⟨Z703,Z1543,(R u79 Z2424 79),Z3813⟩,⟨Z922,(R u100 Z1846 100),Z2772,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4024,(R u1 Z11 1),(R u1 Z11 1)⟩,Z959,(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1102 u150 150),(R u120 (R u100 Z2056 100) 120),Z3302⟩,⟨(R Z506 u76 76),(R Z1340 u122 122),Z2347,Z3608⟩,⟨(R u79 Z766 79),(R u32 Z1608 32),Z2485,Z3904⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨(R Z349 u69 69),Z4143,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353⟩,⟨(R Z562 u76 76),(R (R Z1441 u76 76) u96 96),Z2371,Z3668⟩,⟨(R u32 (R u12 Z796 12) 32),Z1712,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3945⟩⟩,⟨⟨⟨Z88,(R Z4063 u62 62),Z88,Z88⟩,Z1036,(R u37 Z1971 37),Z3052⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1196 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3449⟩,⟨(R u79 Z648 79),Z1500,(R Z2406 u15 15),Z3749⟩,⟨Z896,Z1785,Z2651,Z3984⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,(R u85 Z1064 85),(R (R Z2034 u36 36) u56 56),Z3211⟩,⟨(R u12 Z471 12),Z1288,(R u37 Z2284 37),Z3524⟩,⟨Z717,(R Z1547 u96 96),Z2429,Z3821⟩,⟨Z926,(R (R u100 Z1865 100) u116 116),(R u120 Z2790 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u101 Z1895 101),Z2858⟩,⟨⟨Z290,Z4130,Z290,Z290⟩,(R u85 Z1107 85),(R u57 Z2074 57),Z3317⟩,⟨(R u12 Z516 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2355 u62 62),Z3633⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2511,Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4048 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨(R Z375 u136 136),Z4148,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1157 85),Z2161,Z3372⟩,⟨(R u12 Z576 12),Z1447,Z2375,Z3691⟩,⟨(R u79 Z812 79),(R Z1735 u36 36),Z2600,Z3951⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1040 u116 116),(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨(R u1 Z420 1),(R u120 Z1215 120),Z2250,Z3495⟩,⟨Z671,(R u32 Z1511 32),(R u79 Z2412 79),Z3755⟩,⟨Z900,(R u100 Z1797 100),Z2700,Z3990⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4101,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1069 85),(R u100 Z2044 100),Z3231⟩,⟨(R u12 Z475 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3547⟩,⟨Z721,(R u32 Z1558 32),Z2444,Z3854⟩,⟨Z932,(R (R u100 Z1869 100) u116 116),(R u120 Z2794 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u101 (R Z1904 u69 69) 101),(R u120 Z2905 120)⟩,⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),Z2117,Z3322⟩,⟨Z528,(R u123 Z1377 123),Z2361,Z3644⟩,⟨(R u12 Z788 12),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2560,Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,(R u101 Z1939 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z385,Z4153,Z385,Z385⟩,(R u85 Z1168 85),(R (R Z2168 u105 105) u122 122),Z3390⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u21 Z1456 21),Z2383,Z3697⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1752 100),Z2610,Z3955⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1048 21),(R u101 Z1996 101),Z3199⟩,⟨(R u65 Z437 65),(R u120 Z1227 120),(R u100 Z2260 100),Z3501⟩,⟨(R Z692 u142 142),(R Z1525 u62 62),Z2416,Z3774⟩,⟨Z904,(R u100 Z1801 100),(R u37 (R u21 Z2720 21) 37),Z3996⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4116,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1077 21),(R u100 Z2048 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z484,Z1325,(R (R Z2325 u105 105) u125 125),Z3557⟩,⟨(R u79 Z752 79),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3871⟩,⟨Z941,(R u37 Z1875 37),Z2804,(R Z4014 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4020,(R u1 Z7 1),(R u1 Z7 1)⟩,Z954,(R u37 Z1882 37),(R Z2830 u56 56)⟩,⟨⟨(R Z188 u76 76),(R Z4122 u62 62),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1083 21),(R u120 Z2053 120),(R u120 Z3295 120)⟩,⟨Z503,(R (R Z1337 u89 89) u122 122),Z2340,Z3602⟩,⟨(R u79 Z761 79),(R u79 Z1598 79),Z2482,Z3900⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z985,(R u37 Z1909 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u79 Z555 79),Z1424,Z2368,Z3663⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u37 Z1961 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,(R u32 Z1187 32),Z2188,Z3428⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1475 85),Z2394,Z3745⟩,⟨(R u85 (R u65 Z868 65) 85),Z1763,(R (R Z2619 u59 59) u179 179),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u12 Z463 12),(R u57 Z1248 57),Z2276,Z3519⟩,⟨Z705,Z1544,(R u79 Z2426 79),Z3816⟩,⟨Z923,(R u100 Z1851 100),(R (R Z2774 u56 56) u62 62),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4025,(R u1 Z15 1),(R u1 Z15 1)⟩,Z960,(R u101 Z1890 101),(R u120 Z2840 120)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u85 Z1103 85),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨(R Z507 u76 76),Z1341,(R Z2352 u62 62),Z3610⟩,⟨(R u79 Z771 79),(R u32 Z1609 32),Z2486,Z3905⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,Z992,(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R u21 Z1144 21),(R (R Z2142 u58 58) u170 170),Z3355⟩,⟨(R u12 Z566 12),(R (R Z1443 u76 76) u96 96),Z2372,Z3670⟩,⟨(R u32 Z797 32),Z1729,(R (R Z2592 u113 113) u122 122),Z3947⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4064,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u116 116),(R u37 Z1972 37),(R u123 Z3085 123)⟩,⟨⟨(R u1 Z414 1),(R Z4167 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1199 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u79 Z656 79),(R u32 Z1501 32),(R Z2408 u15 15),Z3750⟩,⟨Z897,(R Z1787 u36 36),Z2656,Z3985⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u85 Z1065 85),(R (R Z2036 u36 36) u56 56),Z3225⟩,⟨(R u12 Z472 12),Z1293,(R u37 Z2287 37),Z3525⟩,⟨Z718,Z1553,Z2435,Z3823⟩,⟨Z927,(R u100 Z1866 100),(R u120 Z2791 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u101 Z1896 101),(R u120 Z2894 120)⟩,⟨⟨Z291,(R Z4131 u62 62),Z291,Z291⟩,(R u85 Z1108 85),(R u57 Z2076 57),Z3318⟩,⟨(R u12 Z520 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2356,Z3635⟩,⟨(R u79 Z775 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2541,Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z377 u136 136),Z4149,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1159 85),(R (R Z2164 u105 105) u122 122),Z3373⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u21 Z1449 21),Z2377,Z3692⟩,⟨Z818,(R u100 Z1749 100),Z2604,Z3952⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1041 u116 116),(R u101 Z1986 101),(R u57 Z3118 57)⟩,⟨(R u1 Z421 1),(R u120 Z1218 120),(R u100 Z2251 100),Z3496⟩,⟨Z681,(R u32 Z1512 32),Z2413,Z3756⟩,⟨Z901,(R u100 Z1798 100),(R u37 (R u21 Z2710 21) 37),Z3991⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4102,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1073 85),(R u120 Z2045 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z477,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3550⟩,⟨Z722,(R u32 Z1560 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z933,(R (R u100 Z1870 100) u116 116),(R u120 Z2795 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,Z1905,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4135,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1129,Z2122,Z3323⟩,⟨Z532,(R u123 Z1385 123),Z2362,Z3645⟩,⟨(R u32 (R u12 Z789 12) 32),Z1659,(R (R Z2562 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1957,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z396,Z4156,Z396,Z396⟩,(R u85 Z1169 85),(R Z2169 u122 122),Z3413⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2385,Z3703⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1753 100),Z2613,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1049 21),(R u101 Z1997 101),Z3200⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1229 u96 96),Z2261,Z3503⟩,⟨(R Z693 u142 142),Z1532,(R u79 Z2417 79),Z3800⟩,⟨Z906,Z1808,(R u101 (R u85 Z2736 85) 101),Z3997⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4117,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1078 21),(R u120 (R u100 Z2049 100) 120),(R Z3261 u125 125)⟩,⟨Z491,Z1326,Z2329,Z3559⟩,⟨(R u79 Z753 79),(R Z1579 u15 15),Z2465,Z3872⟩,⟨Z943,(R u37 Z1876 37),Z2806,Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
