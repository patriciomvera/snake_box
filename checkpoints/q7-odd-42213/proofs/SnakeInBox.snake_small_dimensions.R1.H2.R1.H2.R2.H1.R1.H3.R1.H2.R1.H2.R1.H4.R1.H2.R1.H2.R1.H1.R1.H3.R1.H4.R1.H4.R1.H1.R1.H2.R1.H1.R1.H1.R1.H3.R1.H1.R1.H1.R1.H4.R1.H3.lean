import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2703233 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 6107619411) (lf 3260675)) (node (lf 927837190414786694) (lf 106115288719541) (lf 69825364418639) (lf 3244349)) (node (lf 972878685320454294) (lf 17114341567) (lf 128108608659625) (lf 100065222246416)) (node (lf 10847144907794660253702) (lf 745551) (lf 1007715) (lf 139650862661696))) (node (node (lf 13221798021) (lf 62125695672361) (lf 51682885550102) (lf 3326229)) (node (lf 1812127763) (lf 4228358203) (lf 140202699579599) (lf 3227975)) (node (lf 35736342700049) (lf 35738289045536) (lf 13429788191944442740780) (lf 117657945423896)) (node (lf 26391030841380) (lf 15906513101) (lf 8523833435) (lf 131956428636256))) (node (node (lf 13355901063) (lf 106114751766673) (lf 6376104027) (lf 3326241)) (node (lf 30238247673863) (lf 11658900736126696767532) (lf 9445746397716005191840) (lf 3244381)) (node (lf 123708011454617) (lf 6778560517) (lf 69826438291503) (lf 1966192)) (node (lf 8560118009301034123400) (lf 14027448463) (lf 69827243663455) (lf 8560118009301034123400))) (node (node (lf 2751668233) (lf 4094074917) (lf 12839366271999406669900) (lf 3260715)) (node (lf 118209782161559) (lf 69823216705591) (lf 1892455) (lf 3244397)) (node (lf 125905692598437) (lf 12027736550504854511622) (lf 1974385) (lf 105565330604086)) (node (lf 7315365933) (lf 7584096337) (lf 141304358904001) (lf 7315365933)))) (node (node (node (lf 1106053) (lf 12819226767) (lf 6241820755) (lf 3350935)) (node (lf 44533509529617) (lf 106115288719513) (lf 123710025195735) (lf 3211583)) (node (lf 155037179535378) (lf 12819292335) (lf 131957033582760) (lf 123154966773776)) (node (lf 100616656707719) (lf 1794255) (lf 811059) (lf 126458065109076))) (node (node (lf 4764803079) (lf 62125695639569) (lf 122060287959190) (lf 3277079)) (node (lf 5704458259) (lf 8254906427) (lf 1843297) (lf 3195211)) (node (lf 1297071879269580816) (lf 141300197630113) (lf 139104396091597) (lf 131951596797976)) (node (lf 101716168335525) (lf 6376005711) (lf 2072701) (lf 131956697071716))) (node (node (lf 1140924423) (lf 132503030800529) (lf 6376087635) (lf 3260709)) (node (lf 47832446984199) (lf 139101174472891) (lf 6913040483) (lf 3211615)) (node (lf 24741763391493) (lf 11953940565911115702276) (lf 13503584176538181550126) (lf 100066832859176)) (node (lf 483375) (lf 16040845519) (lf 69827176546366) (lf 483375))) (node (node (lf 84122371432581) (lf 34638307680295) (lf 139103322218715) (lf 3211569)) (node (lf 12282159239) (lf 11732696719620923932726) (lf 60480052543558) (lf 3162479)) (node (lf 1368103) (lf 126457663250566) (lf 62129722499121) (lf 125356540198966)) (node (lf 12684992677) (lf 132506252353743) (lf 141304224555201) (lf 12684992677)))) (node (node (node (lf 73733) (lf 1450033) (lf 120960776315076) (lf 3260685)) (node (lf 114910844559497) (lf 101716973658265) (lf 140202833862871) (lf 3326271)) (node (lf 10805797015) (lf 1581121) (lf 62129722662989) (lf 138548129792016)) (node (lf 819750800968704134) (lf 6241787981) (lf 2072789) (lf 123159664394326))) (node (node (lf 4764917767) (lf 91882494649641645491191824) (lf 119311441764505) (lf 3195163)) (node (lf 5704687641) (lf 35738222026805) (lf 53332555735073) (lf 3342667)) (node (lf 10805780625) (lf 9445602264933327044768) (lf 1135037413527748780) (lf 1474612)) (node (lf 128105521160359) (lf 5302181903) (lf 68726792364093) (lf 138554572243056))) (node (node (lf 13745036271621) (lf 3557187603) (lf 1810525) (lf 3211559)) (node (lf 10268893331) (lf 139101174472877) (lf 59930162520101) (lf 3318163)) (node (lf 55528088969221) (lf 5839118407) (lf 140203907735759) (lf 100067638165556)) (node (lf 12483674284) (lf 7583965263) (lf 140754603065534) (lf 12483674284))) (node (node (lf 1207006484530044932) (lf 34088551858198) (lf 1135028616763703500) (lf 3326257)) (node (lf 2214797335) (lf 106115691405495) (lf 128108608413863) (lf 3309935)) (node (lf 30239321546759) (lf 5436383241) (lf 62129789599792) (lf 139650191573046)) (node (lf 7449485359) (lf 123709085556881) (lf 1157564759124213952) (lf 7449485359)))) (node (node (node (lf 303109) (lf 62126769446959) (lf 52232641372183) (lf 3195157)) (node (lf 1204243) (lf 833265998702641304) (lf 17114603743) (lf 3293509)) (node (lf 999887088542466190) (lf 35738221944865) (lf 68726792429645) (lf 98966247473176)) (node (lf 26940786663461) (lf 7315628109) (lf 1745077) (lf 138552827412566))) (node (node (lf 13355786375) (lf 132504104607919) (lf 119311374647448) (lf 3178785)) (node (lf 1243039680132431876) (lf 68723839311925) (lf 53332488618016) (lf 3342673)) (node (lf 15100813457) (lf 6778626117) (lf 62129856897071) (lf 1753174)) (node (lf 128105521160329) (lf 4058707078566841466894) (lf 563017030879117372) (lf 128105521160329))) (node (node (lf 2751537157) (lf 11289668611578937106450) (lf 53332555767885) (lf 3326247)) (node (lf 12282175639) (lf 69823350956091) (lf 59380406698020) (lf 3309923)) (node (lf 10773132750418941878276) (lf 5839052807) (lf 140203773255855) (lf 126455917625396)) (node (lf 7315267629) (lf 7583965261) (lf 141304359002353) (lf 7315267629))) (node (node (lf 9731956871) (lf 104465954168998) (lf 53332690001999) (lf 3277107)) (node (lf 17593863946248) (lf 12953575607) (lf 1071984270166769830) (lf 3219847)) (node (lf 56628540203047) (lf 5369282568) (lf 8892402629997261095088) (lf 125357211287616)) (node (lf 4228243471) (lf 1080978823360118928) (lf 3187075) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 5839151123) (lf 3293443)) (node (lf 1187857) (lf 101717107974313) (lf 12913153249393756520526) (lf 3277117)) (node (lf 972878684850667656) (lf 12819325111) (lf 132506789404841) (lf 105562780467216)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 1007699) (lf 117661971955796))) (node (node (lf 882795696314450053) (lf 62126769446957) (lf 122610110881943) (lf 3162391)) (node (lf 3422740499) (lf 4094124083) (lf 14967038159) (lf 3293511)) (node (lf 53328528744465) (lf 35738154827808) (lf 139104396091621) (lf 123155503644696)) (node (lf 22542538801160) (lf 14027432077) (lf 8523833403) (lf 138553498501216))) (node (node (lf 13356032135) (lf 132504104607917) (lf 6241869907) (lf 3178789)) (node (lf 47830433718279) (lf 11658900734477227950124) (lf 9445746397716005126304) (lf 3277149)) (node (lf 123708011454609) (lf 55531042086981) (lf 13503584177088541540430) (lf 2064508)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 69827243532351) (lf 8560118009301034107016))) (node (node (lf 79790579942186610048679940) (lf 32988906012708) (lf 12839492374438441861196) (lf 3309867)) (node (lf 12282159251) (lf 69823216672815) (lf 61029808365607) (lf 3260781)) (node (lf 99517145063557) (lf 127008023109831) (lf 62129856946257) (lf 116560447045686)) (node (lf 11879686309) (lf 6510223377) (lf 141304358772929) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 5704933445) (lf 3178761)) (node (lf 2951623176328392572936) (lf 101717107875993) (lf 140202833862875) (lf 3244351)) (node (lf 12550627475) (lf 140200551833775) (lf 131957033566376) (lf 125353990062096)) (node (lf 127005875314855) (lf 14631420108) (lf 679987) (lf 131955623329876))) (node (node (lf 1543626759) (lf 62126769446929) (lf 118761685827734) (lf 3293463)) (node (lf 5704687635) (lf 4501284810151336230938) (lf 53332690051153) (lf 3244363)) (node (lf 1297089471455625232) (lf 7121298999747529801888) (lf 139104396091565) (lf 138548666662936)) (node (lf 92919941079177) (lf 7449747535) (lf 68727732019293) (lf 138553766936676))) (node (node (lf 22541666164743) (lf 132504104607889) (lf 8255168603) (lf 3309861)) (node (lf 10256632912558071889926) (lf 139100906021045) (lf 194620404039779) (lf 3244383)) (node (lf 55528357437477) (lf 125358554316997) (lf 140203907735783) (lf 105564391079976)) (node (lf 163831125229612) (lf 16040714383) (lf 69827176415294) (lf 163831125229612))) (node (node (lf 92919001325701) (lf 30239992635415) (lf 123709890928845) (lf 3244337)) (node (lf 14429905047) (lf 11732696719620923932718) (lf 60480052543526) (lf 3211631)) (node (lf 30239724216359) (lf 5436399685) (lf 62129789829200) (lf 126456051843126)) (node (lf 1433647) (lf 123709085573265) (lf 141303419248833) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 35737416622121) (lf 1761367) (lf 3211535)) (node (lf 6493974569610265067656) (lf 106115288604825) (lf 15101321431) (lf 3350935)) (node (lf 12819112087) (lf 35738356260913) (lf 62129722662957) (lf 139647641436176)) (node (lf 1035923583082487942) (lf 7315529805) (lf 2072757) (lf 125358687682646))) (node (node (lf 4765048839) (lf 106114751783081) (lf 123709622509721) (lf 3244315)) (node (lf 5704687621) (lf 68723839311931) (lf 53332622934096) (lf 3178833)) (node (lf 12953329817) (lf 9445602263833815416992) (lf 1957999) (lf 1490998)) (node (lf 97318121808009) (lf 7449862223) (lf 68727664902236) (lf 139654083887216))) (node (node (lf 1140924421) (lf 3959873587) (lf 53332555817045) (lf 3227943)) (node (lf 100615582834835) (lf 139100905971885) (lf 55531981545509) (lf 3342687)) (node (lf 29140078338053) (lf 6912860231) (lf 140203907735727) (lf 105565196386356)) (node (lf 1417261) (lf 62128917192783) (lf 140754602934462) (lf 1417261))) (node (node (lf 112161729937549) (lf 30239925518358) (lf 1826911) (lf 3162419)) (node (lf 1677910025) (lf 12953575611) (lf 131407143297191) (lf 3342703)) (node (lf 56628540153895) (lf 5369282628) (lf 62129655382064) (lf 116561118134336)) (node (lf 4228243495) (lf 132505178579089) (lf 1157564758318907584) (lf 4228243495)))) (node (node (node (lf 565253) (lf 62125695688721) (lf 51682885648454) (lf 3227925)) (node (lf 188435) (lf 864792845495894168) (lf 140202699612375) (lf 3342661)) (node (lf 999903581619568790) (lf 292768064666468384) (lf 68726792429613) (lf 100065759117336)) (node (lf 22542605918217) (lf 6241755149) (lf 8523849851) (lf 139652339056726))) (node (node (lf 11208351879) (lf 106114751766697) (lf 123159866687640) (lf 3211553)) (node (lf 1237015) (lf 68723839311917) (lf 141302345441441) (lf 3162451)) (node (lf 15101075617) (lf 5167947781) (lf 69826572574799) (lf 1835104)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 68726725247036) (lf 6789194545579406164104))) (node (node (lf 22541666230281) (lf 1482805) (lf 68725987057749) (lf 3162411)) (node (lf 14429659287) (lf 35738356211759) (lf 55531914428452) (lf 3342691)) (node (lf 10773348923201055662084) (lf 6912794631) (lf 1080995317645164718) (lf 131953475846196)) (node (lf 4094009381) (lf 5436448785) (lf 141304359002337) (lf 4094009381))) (node (node (lf 11745239183) (lf 104465954168982) (lf 69825498701911) (lf 3309875)) (node (lf 119307280507017) (lf 140200686117047) (lf 127558852591782) (lf 3342715)) (node (lf 56628003266567) (lf 5369266184) (lf 9445818464107209818288) (lf 126456722931776)) (node (lf 7449600047) (lf 5839167571) (lf 3195139) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 12470404365078758055954) (lf 3318163)) (node (lf 26940249612297) (lf 101717107974297) (lf 12913288357932669026382) (lf 3309885)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 132506789388457) (lf 116557896908816)) (node (lf 100617059377319) (lf 1695949) (lf 1007667) (lf 123159530176596))) (node (node (lf 1543577607) (lf 35737416572945) (lf 122060287959238) (lf 3211543)) (node (lf 10335994003) (lf 8254890043) (lf 17114587351) (lf 3342663)) (node (lf 53330676293657) (lf 141300197744829) (lf 132507057823949) (lf 125354526933016)) (node (lf 26391030841352) (lf 1695823) (lf 8255135803) (lf 139653010145376))) (node (node (lf 1122313) (lf 106114751733905) (lf 8255152219) (lf 3195173)) (node (lf 47832447000599) (lf 11658900736126696718380) (lf 9445746397715736690848) (lf 3293533)) (node (lf 1351717) (lf 46734412128261) (lf 13503521126143398363182) (lf 2080894)) (node (lf 385069) (lf 16040714439) (lf 69826438225983) (lf 385069))) (node (node (lf 84122371432583) (lf 103366442524836) (lf 12839492372788973043788) (lf 3326251)) (node (lf 14429642899) (lf 11732417495893935570990) (lf 56631493189671) (lf 3309933)) (node (lf 125906229469349) (lf 127008023044231) (lf 62129856946225) (lf 117659958689846)) (node (lf 11879686285) (lf 7583965201) (lf 141304224686305) (lf 11879686285)))) (node (node (node (lf 9798992004) (lf 16040452239) (lf 6241820741) (lf 3211529)) (node (lf 2951695233922430500872) (lf 106115288703145) (lf 15101321435) (lf 3277119)) (node (lf 14698373275) (lf 17114325175) (lf 1941613) (lf 126453501706256)) (node (lf 127005875364007) (lf 1679437) (lf 67076786634802) (lf 138552693194836))) (node (node (lf 4764852231) (lf 91880723694654925561987088) (lf 122060220711062) (lf 3326231)) (node (lf 3556974597) (lf 12819325083) (lf 53332690051105) (lf 3260747)) (node (lf 1297089473536073752) (lf 9445602264933595545760) (lf 132507057627309) (lf 139648178307096)) (node (lf 101716705222823) (lf 6375989319) (lf 68727732019261) (lf 139653278580836))) (node (node (lf 1677795335) (lf 3691421747) (lf 6376087579) (lf 3326245)) (node (lf 10256777027746147745798) (lf 106115557138605) (lf 1876069) (lf 3277151)) (node (lf 29139809902597) (lf 116561924366468) (lf 132507192058063) (lf 123156577386536)) (node (lf 1433773) (lf 1712209) (lf 69826371108926) (lf 1433773))) (node (node (lf 92919001391241) (lf 34638307581975) (lf 139103322218709) (lf 3260721)) (node (lf 118209782145159) (lf 11732696719620923899950) (lf 56631426072614) (lf 3244399)) (node (lf 25841275035655) (lf 4765294601) (lf 62129789829168) (lf 131953610063926)) (node (lf 3288719399) (lf 132505178595473) (lf 1157564759124345056) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 52232641470487) (lf 3244303)) (node (lf 7674566190327676371080) (lf 864792845495992488) (lf 140202833862863) (lf 3178821)) (node (lf 14966841505) (lf 35738356260897) (lf 68727060930637) (lf 1245208)) (node (lf 1035927981531652230) (lf 6241755205) (lf 1876181) (lf 126458199326806))) (node (node (lf 10134560903) (lf 132503030849705) (lf 123709622493337) (lf 3277083)) (node (lf 1243022086067339268) (lf 68723570860085) (lf 53332622934048) (lf 3211601)) (node (lf 15100813465) (lf 1613893) (lf 69826572574823) (lf 1572928)) (node (lf 101716168319113) (lf 6375989263) (lf 68727664902204) (lf 139654889193596))) (node (node (lf 22541666164741) (lf 3691405331) (lf 68725987057755) (lf 3260711)) (node (lf 118207768879251) (lf 1564735) (lf 59930162274341) (lf 3162467)) (node (lf 55528894341157) (lf 5302181895) (lf 140203773452495) (lf 123157382692916)) (node (lf 3288703013) (lf 53331750412305) (lf 1153061708313116862) (lf 3288703013))) (node (node (lf 112161729912964) (lf 34088551759894) (lf 53332690034775) (lf 3195187)) (node (lf 18143619768329) (lf 140200686117051) (lf 130857454854342) (lf 3252619)) (node (lf 56627600613383) (lf 43985163288584) (lf 9445818464107210014928) (lf 117660629778496)) (node (lf 3154436111) (lf 132506252353681) (lf 1157563658807279808) (lf 3154436111)))) (node (node (node (lf 4630814725) (lf 35737416605737) (lf 51682885648406) (lf 3277077)) (node (lf 417811) (lf 864792845361676440) (lf 14967070935) (lf 3162439)) (node (lf 999903581619536014) (lf 35738289143856) (lf 13429734148748914294828) (lf 105563317338136)) (node (lf 26940786663433) (lf 14027432133) (lf 8389615707) (lf 125359358771296))) (node (node (lf 13355835527) (lf 97318390276241) (lf 123159866671256) (lf 3244321)) (node (lf 30238247673875) (lf 68723570810925) (lf 9445746397716005191888) (lf 3277139)) (node (lf 106113677861009) (lf 6778691653) (lf 69826572574767) (lf 1867876)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 1153060608667254972) (lf 8560118009301034123428))) (node (node (lf 1677860873) (lf 4094074931) (lf 68725987057741) (lf 3195179)) (node (lf 100615582834823) (lf 69823350956087) (lf 59380406452260) (lf 3178861)) (node (lf 10773348927599370608644) (lf 56630687948871) (lf 1144046262788145326) (lf 138550545711156)) (node (lf 3020201997) (lf 62128917192781) (lf 141304359002305) (lf 3020201997))) (node (node (lf 13892722831) (lf 101167352037526) (lf 69825498701903) (lf 3178813)) (node (lf 828750302635278472) (lf 12953575599) (lf 130857387475110) (lf 83572547584016)) (node (lf 56628540137479) (lf 647245) (lf 9445818464106941382832) (lf 131954281152576)) (node (lf 4058562945784431820814) (lf 6107603027) (lf 3227907) (lf 4058562945784431820814))))) (node (node (node (node (lf 141838207991812) (lf 16040452263) (lf 1744981) (lf 3326211)) (node (lf 44533509398537) (lf 106115288719529) (lf 12913288357382577635406) (lf 3326269)) (node (lf 972878685320454280) (lf 17114325179) (lf 131957033582820) (lf 117657408552976)) (node (lf 127005338443943) (lf 1794253) (lf 811091) (lf 125358553464916))) (node (node (lf 2617319431) (lf 62126769446953) (lf 999917878962077846) (lf 3227927)) (node (lf 3556974611) (lf 4228341811) (lf 17114587343) (lf 3162443)) (node (lf 53330676293649) (lf 141300197728433) (lf 132507057823917) (lf 126454038577176)) (node (lf 26391030824968) (lf 5436465223) (lf 13946306041455445753914) (lf 126459138850916))) (node (node (lf 22541129293831) (lf 132504104607913) (lf 6241869851) (lf 3227941)) (node (lf 47832446984211) (lf 106115557187765) (lf 9445746396616225063072) (lf 3342685)) (node (lf 29140078370853) (lf 55531042021381) (lf 13503584177088541343790) (lf 98967321215016)) (node (lf 483373) (lf 13893165199) (lf 69827176546398) (lf 483373))) (node (node (lf 92919001325703) (lf 1499191) (lf 123709890978005) (lf 3178801)) (node (lf 118209782145171) (lf 96114251527134608856891438) (lf 61029808136231) (lf 3342701)) (node (lf 99517413499013) (lf 117661570228358) (lf 62129856716849) (lf 123157516910646)) (node (lf 15906250925) (lf 101553901350691461298487312) (lf 141304224686273) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 50583239802948) (lf 3178765)) (node (lf 2951695242168969052172) (lf 106115288703129) (lf 123710025162959) (lf 3309887)) (node (lf 119859250946194) (lf 17114325167) (lf 68727060930661) (lf 131951059927056)) (node (lf 127005875298439) (lf 5436448837) (lf 2072805) (lf 139652204838996))) (node (node (lf 2617434119) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3162395)) (node (lf 5704458245) (lf 1548349) (lf 53332689952801) (lf 3293515)) (node (lf 1297089473536073744) (lf 9445602264933595480224) (lf 1080994217999302828) (lf 1376296)) (node (lf 101716168335497) (lf 7449731143) (lf 68727731888189) (lf 138553901154406))) (node (node (lf 2751537159) (lf 3959857203) (lf 122060556427418) (lf 3162407)) (node (lf 10256777044238822162438) (lf 139101174472885) (lf 59930162520133) (lf 3293535)) (node (lf 55528894308389) (lf 1630279) (lf 132507192058031) (lf 138549740404776)) (node (lf 1532077) (lf 6510223439) (lf 140754603065566) (lf 1532077))) (node (node (lf 756683911430455428) (lf 34088551858214) (lf 139103322218701) (lf 3309873)) (node (lf 1253401) (lf 11732696719070832541742) (lf 60480052314150) (lf 3285391)) (node (lf 56628003282983) (lf 5436399625) (lf 508967238280806448) (lf 138550679928886)) (node (lf 4228259887) (lf 132506252353741) (lf 1157564759124345024) (lf 4228259887)))) (node (node (node (lf 106501) (lf 62125695688745) (lf 47834326425623) (lf 3178773)) (node (lf 7674638256168252850312) (lf 864792845495992472) (lf 15101321423) (lf 3227973)) (node (lf 14966841499) (lf 35738356162593) (lf 68727060930605) (lf 92369177608216)) (node (lf 1384489) (lf 7315497029) (lf 1876149) (lf 131955757547606))) (node (node (lf 11208302727) (lf 106114751783057) (lf 123159866687700) (lf 3326235)) (node (lf 1243039678253383684) (lf 35738221977645) (lf 53332622835744) (lf 3293521)) (node (lf 12953329809) (lf 5704884293) (lf 62129856897103) (lf 1736788)) (node (lf 128104447385737) (lf 7449731087) (lf 68727664771132) (lf 128104447385737))) (node (node (lf 1677795333) (lf 3959840787) (lf 68725718605909) (lf 3309863)) (node (lf 10268893319) (lf 35738356244535) (lf 59380406698052) (lf 3228003)) (node (lf 55528894275589) (lf 6912925767) (lf 140203773452463) (lf 125356405981236)) (node (lf 4094042157) (lf 6510223437) (lf 140203706269886) (lf 4094042157))) (node (node (lf 1216014783430647814) (lf 855785096552431766) (lf 69825498701915) (lf 3227955)) (node (lf 2214797321) (lf 106115691372719) (lf 130857454854310) (lf 3187075)) (node (lf 30239724199943) (lf 4698177544) (lf 9445818464107210014896) (lf 123158187999296)) (node (lf 7449468967) (lf 1080987069898670284) (lf 3162371) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 26941055115281) (lf 47834259308566) (lf 3293461)) (node (lf 679955) (lf 1531963) (lf 17114587355) (lf 3211591)) (node (lf 1318945) (lf 35738289143840) (lf 13429788193594314162220) (lf 116558433779736)) (node (lf 26940786647049) (lf 14832771277) (lf 8389615675) (lf 126458870415456))) (node (node (lf 11208417415) (lf 132503030833321) (lf 1794139) (lf 3293473)) (node (lf 47830433718291) (lf 11658630518499585720364) (lf 8302034753247350751392) (lf 3178845)) (node (lf 123705863905425) (lf 5704818693) (lf 69826438291535) (lf 1884262)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 2089087) (lf 8560118005452542083208))) (node (node (lf 2751602697) (lf 3557187621) (lf 68725718556749) (lf 3244331)) (node (lf 118207768879239) (lf 69823350956079) (lf 1062977070777794724) (lf 3195245)) (node (lf 99517413531813) (lf 56630687883271) (lf 1144045712428351662) (lf 139650057355316)) (node (lf 7315234853) (lf 53331750395921) (lf 141304358904033) (lf 7315234853))) (node (node (lf 13892706439) (lf 104465886920854) (lf 69825364451415) (lf 3195197)) (node (lf 972865490711134344) (lf 140200686117039) (lf 132506789404901) (lf 1179664)) (node (lf 10846928735012546469894) (lf 745549) (lf 9445818463007429755056) (lf 138551351017536)) (node (lf 11879702695) (lf 5704933395) (lf 3252619) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a3dbc3570835 0xfec20e47b98b36 0x16cc2c1840e8f77 0xbd417f81d08f7b) (w 0xbfe2c185ca85eb 0x10823dfc4a10849 0x5ac13747c186ae 0x197c0ad81cb05c6)) (q (w 0x17f42fc85ff0c86 0x17223e1c0070bee 0x161413847c58a6a 0x1f262c5841c8f8f) (w 0x10a23e5c24d04e1 0x166c2db47cd81b6 0x34406b800c8f9f 0x195637786548fa3))) (q (q (w 0x1f4e3d1813b0efd 0x1f56148828f0e95 0xbce17982fd03a1 0x1aa217ec4c909d1) (w 0x1bbc37147d78df2 0x178c26046e38d86 0x1f6e09d84990fb3 0x9da3eec30f03a1)) (q (w 0x161c26d47df861a 0x1f8e186827a8fc3 0x1f963a5828b0ec1 0x1f9414482930e91) (w 0x1c5c143871c8fcb 0x171a3f2c7e50e36 0x124c21447e78b36 0x1fae2c185c68fd3)))) (q (q (q (w 0xa3438e47ed8836 0x172238bc7d50e2e 0xb742e547ef8b36 0x18c637c86308fe3) (w 0x189406647f38d92 0x1fde11d81d08feb 0x1cd43fcc2930e5d 0x7e40fa826e8ff7)) (q (w 0x1ff616a832083eb 0x18aa3ffc5230b79 0xa4c3a346058c0a 0x1aba315c7d50ea6) (w 0x72c1c186630da2 0xec41db87ec8fab 0x4cc18083308763 0x72c3048664876f))) (q (q (w 0xbe40c482768ccb 0x2006180811c8fdb 0x1f32401c58909b5 0x1bd431347cd894a) (w 0x1d1c14587508c4f 0xa441428748900b 0xa2c3994805900a 0x182431648078e5e)) (q (w 0x202629485bc8c5b 0x742405c2dd0641 0xbe413d480d860a 0x1d540a08752901f) (w 0x1e140a087729023 0x205626484da9027 0x109a40bc50d0b79 0x16842e548198926))))) (q (q (q (q (w 0x207609980fc9037 0x72a40fc46f0979 0x126426246638cc6 0x14d42e64821826a) (w 0x132429a84e89047 0x14ac11f857e904b 0x4ec24c8800904f 0x374069800c9003)) (q (w 0x20ae16e826e9053 0x20b61c187d70dd5 0x1bd42fe482f8a8a 0x20ce003865f1063) (w 0xb2e16582d303a1 0xe0c00388310d55 0x20c6126826285a7 0x106a41ac58109b1))) (q (q (w 0x934137483788f6 0x181e30486069073 0xe0c30786f70d4d 0x161c26b460980e2) (w 0x53c0d0483b881e 0x20fe1fd841a907b 0x20e2420c59b0b65 0x53c26d484385ba)) (q (w 0x211e19e8778908b 0x21263b4850f0ed9 0xe2a425c3e10971 0x15f42bb83bb0a5a) (w 0x15f40f38574909b 0xc8a0f3c5750a62 0x31421045758572 0x214628b85b4909f)))) (q (q (q (w 0x3e2429c5650b69 0xcf420748558176 0x17fc2fe800690af 0x15f41d085308bfb) (w 0x1841bb45318aee 0x216619e87568bff 0x1bca42dc2b90b6d 0xcf43b4485d8cca)) (q (w 0x21861cb85b290bf 0x184431c3e106f1 0x20ce41981ca90cb 0x72a433c3e30971) (w 0x1624137465f8cbe 0x21ae2c084d690d3 0x742355c6ab0705 0x160c2db486d858e))) (q (q (w 0xdca438c40f10df 0x2c43984873867a 0x21de092873490eb 0x103a43cc5850b95) (w 0x17dc003487b88b2 0x2ec21045f78bf2 0x127e24f85d68bf3 0x3e243ec4730969)) (q (w 0xb6442e487f8182 0x171c2e581fb0a8a 0x220e12682729103 0x16ca442c58b04e5) (w 0xc342eb48878a1e 0x222e0a781a29113 0x18ba446c5850b6d 0x184445462f8dee)))))) (q (q (q (q (q (w 0x224618385d6911f 0x224e3b0818b0e95 0x16d244ac04506f1 0x1b2244bc517057a) (w 0x121c3ebc3830fae 0x20610280809133 0x21b244dc2250645 0x14f42e3486d859a)) (q (w 0x227e19a8410913b 0xe862be83a10aed 0x13a2450c0610349 0x229620f88a38b0e) (w 0xcc4196823710d9 0xccc12082f4914f 0xf941bc48a9865a 0x22b629a85c69157))) (q (q (w 0x992457c48f0849 0x174a0f1c33303c6 0x22ce17d88b18922 0x13aa45ac4990ba5) (w 0x51413248b78992 0x11c623884bc9173 0x1f5245dc3c50ab9 0x13b245ec53f0a82)) (q (w 0x8e419848bf8b0e 0x230e2c084e89183 0xbca462c36f0ae1 0x231e19683330486) (w 0x1312464c4930989 0x16d2465c3e9091e 0xd3c27e48cd8a1e 0x234628784dc919f)))) (q (q (q (w 0xdea469c4510821 0x7fc19848d587ca 0x235e166886d05e6 0xcb4199824105e5) (w 0x8dc03d820e91b3 0xb3443688d705e6 0x90c0e8420f91b2 0xcb419982f105ee)) (q (w 0x13241ab84ec91af 0x237629984e891b7 0x1f3a46fc8bf083d 0xd3c27648e188a2) (w 0x239617d827891c7 0x992473c42f0851 0x178c45948e9803e 0x22fe45f841a9167))) (q (q (w 0xd5c20f48eb86ae 0x23be29a87e691db 0x1372284c4fd0a11 0x181c00348f19172) (w 0x23ce02f837a8c0f 0x15ca47ac23910d9 0x63c13e48f787ca 0xcc417b886c91f3)) (q (w 0xd5c27748fb8666 0x2036185880c91fb 0x23fe13d820304f9 0x9da480c4910851) (w 0x15b2481c16905aa 0xabc45c49058a6a 0x241e29985d69173 0xc2413b82050239))))) (q (q (q (q (w 0x7fe0ff8276840b 0x13b2484c80d04f5 0xbec13d490b8992 0x4ec1798330921b) (w 0xb4416481d0921f 0xbdc0ff83309223 0x244e06c87e283ff 0x23ee47d88f511ad)) (q (w 0x245616682430665 0x245e0e883070ba5 0x20248cc33d0f55 0xa0448640818076) (w 0x247614289129237 0x23623f6c0e90fd9 0x12041d848d9826e 0x83e09b820e8763))) (q (q (w 0x1a301c603000d 0x180400345fb8bf6 0x180632d81ca800f 0x72a32dc65d0395) (w 0x19dc12c41cb8cc2 0x198633c82588cbb 0x96233ac67504b1 0x19cc12c46778cf6)) (q (w 0x19ce353838284b3 0xe0a33cc6a90705 0x1abc1c1467b8d5a 0xe0e35883828d4f) (w 0x1012354c6bd0809 0x1b5c26544058d76 0x1abe36d84ca8d5b 0x132a358c6d90995)))) (q (q (q (w 0x1bec2d344cb8daa 0x188e37b86228b4f 0x1a72327c6f70c9d 0x1bdc374469d8dee) (w 0x180637b86008d77 0x19ca12cc6f704b1 0x1bdc20246738dee 0x132e37b84ca880b)) (q (w 0x191230cc6f90c31 0x1be433f46458df2 0x1af637c86de8cff 0x196a2fdc6f90bf5) (w 0x1be433a465b8df2 0x19e637c86788ceb 0x191a30dc6f50c35 0x1bd432946478dea))) (q (q (w 0x1a5e37a86968ca7 0x1972350c6f50d41 0x1bd4356465d8dea 0x192637786488d5b) (w 0x19b2308c6ef0c21 0x1bbc003466d8dde 0x72e37781ca800f 0x187a33dc6ef0cf5)) (q (w 0x1b4431f461f8da2 0x1a6636886988c7f 0x1ada351c6d10d45 0x1b4436246b78da2) (w 0x1b3e36886ce8d8b 0x1a9a301c6d10c05 0x1a4c34846a78da2 0x1936349864c8d23))))))) (q (q (q (q (q (q (w 0x196231bc6930c6d 0x1a4c31046598d26 0x1a1e34986868c43 0x19c2320c6930c81) (w 0xa1c3f646718d26 0x1b460a784dc8d27 0x1b560a7880304c5 0x13ea36bc2b90e85)) (q (w 0xd5c3ac46d98316 0x1b7e1ac85fc8db7 0x1ba620e84210806 0x1cc2377c22b0641) (w 0xfa425e46f58572 0x152c0c584f6897b 0xc042e946f78a0a 0x98a37dc4a50df3))) (q (q (w 0xbdc19847ed829e 0x23342c287ec9007 0x2486092884a923f 0x248e26c85810b65) (w 0x24961ff83fd05a5 0x1f52493c3e106f5 0x51426d49298542 0x24ae207858704ca)) (q (w 0x20ca496c4730859 0xb0a497c16f02ea 0x742498c6010cfa 0x17f211bc241046e) (w 0xb541954241817a 0x24d612986649267 0xe0a49bc4771035 0x42249cc3d307ba)))) (q (q (q (w 0x16842e340a18142 0x12bc2b389391277 0x24fe288856a927b 0x11f423b85c50d4e) (w 0x1994331893d0966 0x11dc49d493d85c2 0xe0a49dc5671272 0x11f423b85c5127e)) (q (w 0xb84332893b096e 0x17242d186649277 0x250649b85671272 0x33a4a1c173116d) (w 0xbba4a2c0070c52 0x6924a3c65b0d12 0x2f4169494984da 0x5a428584f69297))) (q (q (w 0x94c419494d832e 0x68c1378151129f 0x1584299894c92a3 0x13624a6c1730f12) (w 0x2f42c48951033e 0x253413a826f0182 0x88410b87870aca 0x25462e284b6929b)) (q (w 0x18a24a9c0e50149 0x3c41384955800e 0x14824acc58512af 0x103a4adc6a70dca) (w 0x304303495d924a 0x257e07c80af0152 0x258602a804b0c0d 0xe0a4b1c0a912be))))) (q (q (q (q (w 0x12e425b845908fa 0x9c24b2c9631272 0x19943038253017a 0x5440a5817102d6) (w 0x9c24b3c1a7034a 0x25ae05e896984aa 0x25864b5896112cd 0xa044b3c0eb101d)) (q (w 0x25be08482aa92db 0x103a4b8c16b0cbd 0x11dc25a497388a6 0x60c0d0497588a6) (w 0x25e605485fc92ef 0x205a4bdc4a50ba5 0x724176497d88a2 0xc043b842e985d2))) (q (q (w 0x162c13842ed85f2 0x26062ee86fa92ff 0x260e33986bf08c9 0x5cc27649858882) (w 0x69c26a8572930f 0x262603083e106f6 0x181a4c5c58504dd 0x263e13a898d82e2)) (q (w 0x2646030833d06f5 0x253a4c9c17104e5 0x9d413880af02e2 0x1774197494f92d6) (w 0x265e2ee85d2932b 0x47c43b89950e89 0x265643b87450602 0x1cca4ccc28104f5)))) (q (q (q (w 0x267643b899b92da 0x267e09b896d0e01 0x25924d0c2270e69 0x304120496592ea) (w 0x2e24d1c2730483 0x68c0a889a304aa 0x18407c49a58c36 0x26a629a856a934f)) (q (w 0x21244d5c45b1081 0x253a4d6c7630ede 0x26be110821701e2 0x1fba4d8c50f09ad) (w 0x26b44d7878d129a 0xccc197828105aa 0x16fc2f68211023e 0xcca4d9c4a90ac2))) (q (q (w 0x15844d68281133e 0x25342b549b58422 0x1e1c287893b1282 0x26cc4da89650f1a) (w 0x17b411082170452 0x24ee25485610b7e 0xcc24a0c45b0971 0xa0410889b385f2)) (q (w 0x23324dac229133e 0x1e343c389b78b36 0x15844da89ac9373 0x1cf422d893c935b) (w 0x26b44b289af0e86 0x85c49d82af1372 0x15842df85ed0442 0x143c4d5493b8952)))))) (q (q (q (q (q (w 0x24ec3bf87790ee6 0x19f415f493b844e 0xa944b2c601127b 0x116c4d5c5bb0b66) (w 0x1dbc3b489ad8a1e 0x47c176832b0502 0x199449c49af84b6 0x16cc25c859d054a)) (q (w 0x143c22d89b58b76 0x17b24dcc76f0ed2 0x26ee199832b05f6 0x26f6287845b1245) (w 0x26e4140899f1375 0x26bc11485610952 0x84411382170442 0x164c49d87370b26))) (q (q (w 0x12e42b485ba933f 0x2674157874308b6 0x267e2c9899f0e6e 0x16cc2c280f104e5) (w 0x116c4de850f0332 0x5c40578978935f 0x16142cf82730cbe 0x16dc150896492f3)) (q (w 0x1cf24bcc94f12f2 0x24e24d7c743135e 0x12e42b485b30b3a 0x26bc4b1874308b6) (w 0x6644d2865e935f 0x248c15289b9833e 0x15aa4ddc5bb0b66 0x26ec25889bf920e)))) (q (q (q (w 0x88410b84a50602 0x13624ddc7870a1e 0x26e62c0859f1372 0x15ac4a683b31251) (w 0x24a61108217096e 0x5c426e801b0bf9 0xa844b5826f0332 0x24e4355866504a6)) (q (w 0x26e4466892907a6 0x26ec4da845d08aa 0x1e343c3878f0a1e 0x85c12d899f135e) (w 0x24a62c9893b0442 0x1dfc3bc89ad0ee5 0x89c10b82211252 0x24f2494c59304b6))) (q (q (w 0xf742ce82a50ce6 0x15cc2dd85b307a6 0x116c4de850f0296 0x24ee0e5868c87a7) (w 0x267e150894d85d6 0x96c3a183d30e79 0xecc25b49ad8622 0x26be49c83830ae2)) (q (w 0x26b649485931359 0x24a44d689890f0d 0x4941e987789313 0xc840fd89b4935b) (w 0x143c1e9814b0ada 0x26b439e845b137a 0x26ba1e9c25b0e86 0x7ec33289b508aa))))) (q (q (q (q (w 0x15b415982bb07ba 0x49419183210ae6 0x1e343c387730a1e 0x164c494898907a6) (w 0x198c15085c887a7 0xf4a494c6a71132 0x94c2c643d38b32 0x26b62cf85b69313)) (q (w 0x5744d7c6030c95 0xf4e1e98738936b 0x253c33482e10cb5 0x17224a7c1d90462) (w 0x17324ddc1ef03e2 0x68a4e0c1ef03e2 0x270e02580f9005e 0x19a24e2c6790d69))) (q (q (w 0x271e118851f0d7a 0x27044e4c1d90726 0xcf44c8883b095e 0x49410882cf132a) (w 0x1dba4cac8770246 0x3c42c589251326 0xf3c207896d015e 0x24643bf899107ae)) (q (w 0x147a4cac125132a 0xe4c4e5c6730dba 0xff442b49cd83b2 0x12d41d489cd139f) (w 0xcf441d49d18972 0xf4c4ca89d113a7 0x274602a81a2932b 0x26ea4eac1d91395)))) (q (q (q (w 0x262e0f781ed1316 0x199a4ebc5450b8d 0x276e11889d98c02 0x1d0a4eec01b09b9) (w 0x76428f49df8b26 0x17dc30b80b893c3 0x27962ec85ce93c7 0x9ca4f3c30d0ba5)) (q (w 0x27724f4c0f9033a 0x181c35249dd82a2 0x33c316838293d7 0x17642e949ed9386) (w 0xa9c32e865e93df 0x152c4a1877a93e3 0x1e042ec85cf0a66 0x15142e449f38efa))) (q (q (w 0x27de17d85d293eb 0x162427649f98bc2 0x164c2cc878c93f7 0xe0a4cac99513fb) (w 0x146411889ff8ce2 0x11f42d989bb03ae 0x28062cd87cf08ee 0x280e0f781ed04e9)) (q (w 0x25e60ec80f112f2 0x75c4ac81ef1355 0x26744bc85bb0b66 0x255a4acc12504b6) (w 0x7644cf89db0546 0x28160f7826e92f3 0x75c2c289b90332 0x26e62dd85b31246)))))))) (q (q (q (q (q (q (q (w 0x276c2cf89790b6d 0x17f4340497983b2 0x68c2db8151057e 0x9bc07a80c10b0a) (w 0x7bc0f6896b04ea 0x7644bc8a078392 0x2564500899d1372 0x256612d81250246)) (q (w 0x28044dcc2b30fa9 0xea43e781d71376 0x16cc28c84770972 0x13b42a24a098b36) (w 0xbc018892909a2 0x3e405480cf1386 0x75c4dd8a0900b6 0x1bc433d86290f9e))) (q (q (w 0x16cc28c84770d4e 0x258c25c83a90b36 0x11dc25c83a90706 0x282e2cd85b30a32) (w 0x283606780010171 0x19cc33d86170c52 0x282402d80f90136 0x11dc25c83a904b6)) (q (w 0x282c2cd85b30a32 0x166c4dd89b89413 0x13242c649b983ae 0x94c508c545141f) (w 0x1a9c37887d51252 0x3e404d867b0d52 0x28244dc8a0100b6 0x26ec0eb85191416)))) (q (q (q (w 0x166c3e784770b66 0x24a625c83a907a6 0x146c4dcc1d70b75 0xea44e788989403) (w 0xd0c41d49cf8972 0x273e4e78a098a32 0xd82505c2b31359 0xd0406785ff1286)) (q (w 0x3e404d80b90002 0x1aec509c54700c2 0x199c30c86230d3a 0xea450082310cd2) (w 0xc42ff46238972 0x26c0a884d5128a 0x17fa50ac0f90346 0x181c3528a1786c2))) (q (q (w 0x54426a80c11286 0x3e40d18a15017a 0x22642ce85b300c2 0x16ca50ac4b90752) (w 0x286628c838f10d6 0x188c0f881ed1429 0x256425c8a1904b6 0x285634c866e8c47)) (q (w 0x181435186f31425 0xea433186650c3e 0x188c1098a0b0972 0xf8c4ac8a0104b6) (w 0x256425c8929139e 0x276a311c99507a6 0x1f3c3dc89c10542 0x256625287809253))))) (q (q (q (q (w 0x25e650089791355 0x4944bc8a01140d 0x48c494899d0246 0x280431184b5024a) (w 0x188e1e9825b132a 0x22da494c03109d9 0x27a24bcc1f103da 0x19a412985fb0182)) (q (w 0x1eba4cac23113b6 0x27cc3bf49cf8a96 0x280626484d893e7 0x281e140886d04c9) (w 0xeb4509c3b309d1 0x3e404d86069437 0x1d0a50ec19f02a2 0xbc4944a1f859e))) (q (q (w 0x2886186897a9253 0x1d12511c7810ec2 0x21dc50f832f0602 0x272426c4a25823e) (w 0x27a4501819f0b12 0xe4c4f04a2781f2 0x28ae25287b49453 0xbaa516c2d504dd)) (q (w 0x152c2be4a2f8552 0x28ce26484d69463 0x28d60c180610345 0x1b9c2fb8a1d13a1) (w 0x164c3bf49d18dba 0x246c3da4a07940e 0xc2c2e84a1d8b26 0x28743be87810aa6)))) (q (q (q (w 0x164c3b7430b940e 0x19e422c80b8943b 0x26c11886690c32 0x54450380f903d6) (w 0x96c0a281d5033e 0xe541cc84dc8c33 0x1b0c0548464940f 0x28de355867b0bfa)) (q (w 0x71c51cc2e50b91 0x1bc44dd82310a8a 0x1a9c2c0868d0ce2 0x280426c867b0706) (w 0x12b430c8a0713aa 0x182230cc47d0882 0x2514015808b0736 0x27b2304c09b02a2))) (q (q (w 0x3e404d8609140e 0x11f430c805b043e 0x182625684ab0882 0x1024221809f0809) (w 0x271e0ec89c68c33 0x28424f6c0eb04fd 0x172c2e389f10756 0x168c04d86bb0c32)) (q (w 0x8c44ed80f90cce 0x270412d81d5033e 0x1bcc32c8a349423 0x16042e383ab0a8a) (w 0x28444e18a0109b2 0x284625b89c11392 0x28d606080bd0bf5 0x54411880f90cd2)))))) (q (q (q (q (q (w 0x27a251dc1d5033e 0x13742c4801b1296 0x270c50389d509b2 0x22c1cd80709297) (w 0x17dc309860f00ee 0x3e406080bd0bf6 0x7540cf81511476 0x12ac220847d1296)) (q (w 0x253c26b460f895a 0x9cc4d28589081a 0x8c43358199033e 0x8c43348a3503aa) (w 0xde24a7c1d502a2 0x151437886a306c2 0x26941d78378934b 0x2696139819d02e2))) (q (q (w 0x269407a826d0345 0x16242c085cb0b8e 0x281c4e38a0109b2 0x262c09184b1129e) (w 0x1bb41d58544929f 0x160400d85fd0b8e 0x136426e89c3017a 0x272451d8a271402)) (q (w 0x253c4ce49a59316 0x188c25683d304b6 0x183e4c5860e929f 0x182630786091439) (w 0xf8c25b89a51421 0x188c1e98609096e 0xe644ea4609929e 0xb6437589f48c1f)))) (q (q (q (w 0x28042c087d50cf2 0x1b9a4a7ca0709b2 0x2e24d2c9e10cca 0x16042e349c788a6) (w 0x27a61e787d49393 0x284651b803106f1 0x3e4508839506f5 0x183c4a7819f02a2)) (q (w 0x494255844108fa 0x172a307c21d0426 0x289e16c8a118b46 0x1f5426b83ab1391) (w 0x25d42068a27134a 0x12dc1c885990f1a 0x188c1e985930c1e 0x182410e8213024a))) (q (q (w 0x17642ee877c8c13 0x1e042f387b28c1f 0xb14155460f8c1e 0x19a451a82729393) (w 0x28d64ed823104a6 0x1ec43bf85e10f69 0x844512860f8c1e 0x992512c3d30c12)) (q (w 0x288a51dc281143e 0x28f63078a1d12da 0xc2e307830b1439 0x278a50ec39909ad) (w 0x18744e3838308b2 0x2f40608607000e 0x215418549c781f2 0x28fe2a585d48617))))) (q (q (q (q (w 0x1ec43da87af1456 0x27ce4ac89f29483 0x29042ea85331285 0x164c3da8a2b0602) (w 0x5140cf830b13e6 0x1a1c162430b8c1e 0x27844d286e70556 0x2774223844503b2)) (q (w 0x7b450389c71296 0x269c0d1826b04da 0x137420689e29287 0x252e2fe86e113c2) (w 0x2f450389c304b6 0x1b8c23249c7934e 0x271c05789dd13c2 0x281c12d89430702))) (q (q (w 0xbac0e389948dc7 0x13642c4826f03de 0x1c4e8868d13c2 0x1b8c02a805b033a) (w 0x270c50389a7017a 0x1824512830b147a 0x24a2185c3d30c46 0x10344fe46098992)) (q (w 0x26c4a280310bfe 0x4940cf80f902a2 0x60a346c30b0c46 0x1b9c32889e11402) (w 0x68c04d86070bf6 0x269c50389c301e6 0x60a371c1250426 0x278426486dd0c9e)))) (q (q (q (w 0x6c0d184dd09b6 0x270c50386e300aa 0x49431183d30d1a 0x25ea346c30b0426) (w 0xb5c32f46e38bb2 0x994157831f1287 0x3e405e80c10bfa 0x84c0a2819f02a2)) (q (w 0x281c4a54995843a 0x11941c08a169297 0x1b74372869d0d8a 0x68c26e817313c2) (w 0x252c02a80af0036 0x270c50389a7017a 0x1a34133829b132a 0xf4c0cb825b01de))) (q (q (w 0xc2c09283110c46 0x134430c858c8617 0x276c15382a10b6a 0x12b411887b90cce) (w 0x7542cd89bb0246 0x12ac1ea89d68d1b 0x19b403882310116 0x185c30e86bb0c22)) (q (w 0x278c05c802b0c12 0x54434680f90136 0x117422d81d5033e 0xde2015c59b1376) (w 0x1814067468d80c2 0x136c26481830cae 0x26c4f1801b019f 0x166c4dd81a301f2))))))) (q (q (q (q (q (q (w 0x146c26e494b9386 0x12dc1d585c6932b 0x75c2da49c788fa 0xb843dc49d18a36) (w 0x48c256899d13b6 0x27d24ebc59b1376 0x3e44a5817304da 0x1bac118805b0346)) (q (w 0x271c33986790cce 0x116c12d802b13ae 0x27444dd845508ba 0x19cc30b402b8b36) (w 0x3e404d80b91297 0xc7a4ebc19f02a2 0x1f542d889f385b2 0x4944e389d7129e))) (q (q (w 0x117422d825b0056 0x166c4e889bb08aa 0x16d426a837a8057 0x1c2c28683057e) (w 0x280c4b5826f0182 0x267451a81c903de 0x75412d81230962 0x1a0e0a88199033e)) (q (w 0x253e2d584d10b19 0x1dc24ebc86b0b69 0xf3c1bc49f5894a 0x185c0188673142f) (w 0x3e404d80b913c6 0x117412d86830173 0x5440cf845b08aa 0x1a0c09280b88d07)))) (q (q (q (w 0x117412d819f02a2 0x278a05cc45b08aa 0x33c0d146838136 0x1a0c00180550036) (w 0x4944e1845b04b6 0xc7a067c125134e 0x68c26e826d0b62 0x269c34180550036)) (q (w 0x49410989c3019e 0xc2c05c845b04b6 0x1cd2067c3d30c46 0x18c4084499b9336) (w 0x276c11882ab0cd2 0x9b42c081d90b62 0x136c26e81ed04d6 0x1a0c02a801b0346))) (q (q (w 0xf8c1bd4a25817a 0x16c341801b146b 0x96c4e189a7144a 0x27424e1c45b08aa) (w 0xdea4e8c51b106a 0x267c2c685b5099e 0x199c138861901ee 0x276c118859f04a6)) (q (w 0x12c44e880f11406 0x33c4cd89c30246 0x188c185802b0172 0x21fa015c73d07a6) (w 0x640d140b98096 0xc2e1cb8382819f 0x17d230cc1d91371 0x188e2e985d70a96))))) (q (q (q (q (w 0x1560a88055034d 0x69407c802f0d05 0x1a0e12d805500c2 0x1a0a4cdc5990e6d) (w 0x116c4ef46838056 0x109a4cdc99b1373 0xe4c41d49c388e6 0xd3c4e14a25871e)) (q (w 0xbc49249c38176 0xf3c07c81a5081e 0xcf4057837b144a 0x266c015868300c2) (w 0x16944cf85b68d07 0x1a9433c865b12c2 0xdec1e783610d3e 0x26ac26a851906ee))) (q (q (w 0x4940b9816b02e2 0x1840d3814b034a 0x2172352c25b133a 0x7ec27385450542) (w 0x12bc1e785c70b96 0x16cc26a837706f6 0x69435287cf0b36 0x1a9603081a70296)) (q (w 0xb4a4b0c6ed0a89 0xffc51283cf0066 0x103c4c8837707fa 0x267619e8061034a) (w 0x172251ec47d0b95 0x17843a24a418b46 0x267435289fc9487 0xf4c4cd868300aa)))) (q (q (q (w 0x1ef2015c73d0056 0x14721e9c38f0726 0x784341c6a70dca 0x266e37985448d4b) (w 0x12d24cec2bb1065 0xe4c3ea4a4588b6 0x29262ce85b6948f 0x198a4f9c2b313e5)) (q (w 0xc82525c213043a 0x63427b4a4d85be 0xae0158738949f 0x174a528c43d0851) (w 0x289c3ea4a53901a 0x295e1fe840e94ab 0x174a181c30303a1 0x174252cc5e105ea))) (q (q (w 0x296e2f0824305ea 0x151252ec34106ed 0x82c48b4a5f8de2 0x1a9a530c5d30b9e) (w 0x1aaa531c47d08ee 0x121a532c47d08ee 0xff44b944878882 0x1274251838a92e7)) (q (w 0x29a607587e294cf 0x15ca535c5490ad9 0x82c4364a6d8a1e 0x4dc46c820f114e) (w 0x229e1ef84b8841f 0x2366121823903a1 0x10b2537c3e3096d 0x1dba538c0bb069e)))))) (q (q (q (q (q (w 0xabc4384a7388b6 0x143c41d492b9256 0x16742d9483b88b6 0x29de15d832294eb) (w 0x174c2e7820b0ab5 0x109c05d82748417 0x79e2a881e694f3 0x12da51ac05d1469)) (q (w 0x29ee1e78373075a 0xc8253ec04d01f1 0x25e41904a7f9406 0xce428c84d69503) (w 0x8fc11a81d09507 0x286a542c5791122 0x286c25b4a878992 0x2a162a58a849513))) (q (q (w 0x2a2e16d817904dd 0x904546c17d04e5 0x2a3e331865f0c06 0x2a461d583a709d1) (w 0x140c5424a899512 0x2a4e3758546950b 0x13aa54ac1df02b1 0x16dc2c085d70a66)) (q (w 0x2a6615c85b4952f 0x2a6e30086dd0a39 0x2a7600386290195 0x78a54fc2dd063d) (w 0x78e2f182f5059a 0xbe40ff89110659 0x236440141ff81b2 0x200e46b82c91222)))) (q (q (q (w 0x275a46cc33d1255 0x2a8619e892b8a1e 0xdda52dc54b14b5 0xe41b44aa3867a) (w 0x10a4215848f154b 0x10cc06d87e8954f 0x24ae15c892a8fd3 0x200a554c0e10851)) (q (w 0xf8425b48038bce 0x10a41e183689557 0x14dc1a984e8955b 0x2ac6068800c955f) (w 0x2454559c2f50659 0x2ade0bc88b6956b 0xdca43ec11f10f9 0xd40834ab986ae))) (q (q (w 0x5a445f40358202 0x1f0416a80bb04ee 0x1f3a45fc3570f72 0xf842594abb88b6) (w 0x252e1e7894a957b 0x2afe07180e90019 0x181a560c1df1395 0x1ba4561c0bf0186)) (q (w 0xee2562c6ab0706 0x14ec1a883b18762 0x4dc11b832a8773 0x2b1e02e88d4846f) (w 0x10aa455c05d1155 0x18641914ac981da 0x31420f4acb8576 0x2b3e15c891e959b))))) (q (q (q (q (w 0x1722568c59b0b19 0x83408e485390a6 0xfd42614ad38baa 0x173a56bc5e515ab) (w 0x10c43e64ad98a96 0x2b6e1f4838a8f9b 0xeda56ec4950ba9 0x4cc0804adf848e)) (q (w 0x2b8e24c85d495c3 0x129e2a884a70ba9 0x10aa011c0730045 0x3f2039c4290786) (w 0x1fc21e1c13100da 0x1042144ae58b36 0x17407c4ae7884a 0x2b9623d8ae495d3))) (q (q (w 0x1fba575c2f30655 0x12642614aed8a6a 0x2bc606a80a495df 0xc72579c489089d) (w 0xefc2ea4af585ba 0x5042624af7877a 0x214615d885095f3 0x93457dc2dd04e1)) (q (w 0x2bfe1f2857095fb 0x89c2b8422b8456 0x2c0e15c82629603 0x3fa582c61b0d01) (w 0xda42124b0781b6 0x2c2e22d840e9613 0x10a2377c1270ddd 0xc3413f4b0d893a)))) (q (q (q (w 0x1ffe2f287fe961f 0x151a588c2891005 0x62c13e4b1383ee 0xf9c35b8656962b) (w 0x13b40b48b0e962f 0x2c6e15c831e9633 0x177c1c283e903cd 0x2c763e4827283cf)) (q (w 0x9cc16b809b1065 0x1fda58fc26f1516 0xfec20f47f78466 0xe6422083829643) (w 0xb8417187d49647 0x13b40fb817e964b 0x3d425b4b2789d2 0x178c37d4b2986f2))) (q (q (w 0x2ac05986069657 0x2cbe22d8870965b 0x43a579c46915e5 0x1f24138410f855a) (w 0x181c59147c9818a 0x98c2db85b50032 0x2cce06c82769663 0x16da59ac10f0231)) (q (w 0x10dc0804b37857a 0x1b6628086d89673 0x56a59dc1df1535 0x180c32380c91326) (w 0x16ea59ec6630cbe 0xf2c2ad4b3f83be 0x2cfc131420d841a 0xcc20f43cb857a))))))))) (q (q (q (q (q (q (q (q (w 0x16325a0c0c904e6 0x1fac20e4b438b3a 0x2d16099832c8fd7 0x17425a3c2d512f5) (w 0xe5c1b94b498a96 0x2d3633d86a89697 0x2d3e29984730ba9 0xbd25a8c1410661)) (q (w 0x11ec2e34b53859a 0x14742da4b558b36 0x2d6614883c296af 0x12ca575c13315d5) (w 0xbd44604b5b86d6 0x230655a891510da 0x205a55ac82d0a8d 0x36407e4817855e))) (q (q (w 0x2d161498b4496bb 0x12da5afc5a10b19 0x4941914b61879a 0xa4c035810696c7) (w 0x25f6157897c96cb 0x4fe09f83f50989 0xdea5b3c04506f5 0x15a45144b69872e)) (q (w 0x2dae2ec8b489453 0x28224e6c5691399 0xa0447d4a0988be 0x23062f088c091f7) (w 0xee24e8c1d513a1 0xe4451243b98902 0x28661c88a18944b 0xee21e9c45f07a5)))) (q (q (q (w 0x11641c143b987a2 0x13244224b6d88a6 0x215c4be86d0908b 0x24a4419497d8daa) (w 0x98c0f782a10136 0x93441c82730342 0x75c1314b6f82e6 0x5cc1268b6f0342)) (q (w 0x2dc64bc81a096df 0x5cc0d1801116dd 0x16325b7c14f0992 0x12c0d14b738d5e) (w 0x176c2e74b7582ea 0x2b562ef8ad496ef 0x2db25bcc17304e5 0x2fc20f4b7b965a))) (q (q (w 0x13025bec3570806 0xa8c13744398872 0x21a42754b7f8542 0x2e060f881ef10d3) (w 0x13245c1c35709d1 0x266617c8998970b 0x2e1e234846f0715 0x4fe2488433027d)) (q (w 0x14d420f802f09dd 0x1a9c30386b106b2 0x2e262c383b90706 0x1cac3b7891d0f69) (w 0x2fc20e4b8b8eba 0x2fc1ae82d2971b 0x12125c7c7bb0836 0x135a5c8c6790d92))))) (q (q (q (q (w 0x2e4e2c383390a22 0x2e56063825504e5 0x2e5e22f8861081d 0x103c2db801b1339) (w 0x2e660fb8548933b 0x2e6e2fb86170169 0xd4441f83a906f1 0x2e7e0ea815c973b)) (q (w 0x2e86110821f07cd 0x26d25d1c64302b9 0x75405780b10152 0x26d603081a50346) (w 0x41a5d2c0c51639 0x6ea5d3c4350282 0xa3c40e4207840e 0x2ea62ab85d6903b))) (q (q (w 0x12ca41ac8351199 0x3245cd4bab88b6 0x10b25d6c0c5018e 0x11242594baf8922) (w 0x7dc2b84bb18886 0xc0445a4bb383da 0x15c40ec895a976b 0x11243544bb78ad6)) (q (w 0x2ee615d85b68d53 0x9c4137802f0199 0xfc02184269777 0x124c0728428807f) (w 0x168423f85c681cb 0x2efe3e385c8977b 0x2f0623f84810fa9 0xfae1f883eb0715)))) (q (q (q (w 0x12d21f8c5db13cd 0x1c325e1c4b70722 0x6025e2c72700da 0x1dba5e3c6030cae) (w 0x13da5e4c72b0516 0x1c425e5c18b0a02 0x2cb41c14bcd87c6 0x26be4d7815a979f)) (q (w 0x2f4632f865302fd 0x17325e9c3e10ae1 0x16242754bd588f6 0x1cda5ebc17304e6) (w 0xa1447f4bd98162 0x19cc35f846091ff 0x26ba5eec44717b7 0x15aa4d7c2630032))) (q (q (w 0x2f7e29d85c70752 0x2f8619e826109b9 0xd640bd854109dd 0xe0c3558b2d0d5a) (w 0xd4420d417b8faa 0x2cb43574be38902 0x98a5f2c35706b2 0x26c5cd4be782aa)) (q (w 0x11e423a86aa97d3 0x2fb60f8854497d7 0xb4a406c80d0bad 0x5a44674bef866e) (w 0x9340628270919f 0x2fce23d87b897e3 0x13da5fac03906cd 0x53c0d34bf789fe)))))) (q (q (q (q (q (w 0x2fee070827c97f3 0x9ba5fec4e304dd 0x5cc0d24bff82e6 0x2ffe1268bfe9803) (w 0x198a601c5170fa9 0x16c0d24c05856a 0x9fc1a785f880b7 0x9cc2c58acc8bf3)) (q (w 0x1632604c0c5180f 0x1ab42c64c0b8806 0x303e2e1858c981b 0x402608c0c70839) (w 0x3540814c1381a2 0x305e0708104982b 0x9ba60cca9d083d 0x25fc5664c1b90f2))) (q (q (w 0xadc5f34c1d818a 0x2cce1458b32983f 0x9d2610c2db0fa9 0x640ac4c238832) (w 0x76c0f084d8984b 0x30a606d80fc984f 0x1992615c0eb04ed 0x20aa616c2b1056e)) (q (w 0x21124fdc17313f6 0x17ec3fa4c2f867a 0x237a618c2550feb 0xc82619c35f0192) (w 0x191c32f4c35824a 0x167422b85b2986f 0x30ee07082769873 0x69a61ec0db084d)))) (q (q (q (w 0x2a9407f4c3f80c2 0x2ac54e4aa58856 0x27ec6118c1a9883 0x151a611c17305ba) (w 0x10c1b44c4390ba 0x311e0a28262988b 0xc8a624c5390fa9 0x53c5004c4b84c2)) (q (w 0x166c2da4c4d8a1e 0xd5c5948420989f 0x11ec5554b2987c2 0x314e16e8aec98a3) (w 0x12ca62ac4551179 0x40262bc3e108f6 0x234a62cc13501b6 0xf41b44c5b866a))) (q (q (w 0x31760538a8e807b 0x11ec4274c5f815a 0x318622a84b2909f 0x22fa46cc45b11b1) (w 0x2a5426b48bf88f6 0x29c1694c6389b6 0x319e127826298cb 0x171a634c25304dd)) (q (w 0xd22635c47d0a7e 0x180a636c6070d36 0x27444194c6f8c12 0x31ce22b8a5698e3) (w 0x8740d34c75867a 0x27141f34c778296 0x10640628b26938b 0x136a63cc4c90c12))))) (q (q (q (q (w 0x242a63dc151068e 0x31fe0ba8c7d86be 0xf5c1bd83950971 0x1342fd86689903) (w 0x2902641c22f00ae 0x18fc0974c8585b2 0x322622f85b2990f 0xdea645c53b0ae1)) (q (w 0x7cc0d24c8d80c2 0x197c0b885fc991f 0x324e113831c9923 0x16ca64ac0c50f75) (w 0x24e264bc59d0882 0x326625a84b708aa 0x326e2cf82b50b69 0x9ea64ec4d504c5))) (q (q (w 0x75c3ea4c9f8506 0x328e111831c9943 0x7642b54ca58576 0x49458d4ca78ae2) (w 0x19ec36184629953 0x1b0e1ac83788cf7 0x301a655c4590971 0x32b60628029004e)) (q (w 0x15ca657c65b0ca1 0xb5418f4cb18722 0x16cc1c8856a9967 0x178c2ea4cb58a2a) (w 0xea41d68372996f 0x32ee07588e69973 0x198a657ccaf0301 0x1f1265ec2df05b2)))) (q (q (q (w 0x2c823e2c5351186 0xfec5cb4cbf8c12 0x69c0a38cbc9983 0x330e112805f063a) (w 0xeda4d9c2891365 0x7541314cc58bc6 0x332619e86d4998f 0x22b4665c58109d5)) (q (w 0x19f41604ccd8a6a 0x5cc5ca4ccf8c02 0x229e22e88a699a3 0xe0a669c1fb0ae1) (w 0x3242fe4cd588ea 0x33660be8c3299af 0x336e0f981fb09d5 0x98a66ec4a50c45))) (q (q (w 0x93418e88390332 0x25564aa8bba99bf 0x1f82670c1e10ae5 0xdb420747e1867a) (w 0xb540b4883899c7 0x339e05985fc99cb 0x15c2674c0330349 0x2fa2675c3b30752)) (q (w 0x1eec20d8ced8062 0x5440d34cef87f6 0x12641f84cf18022 0x33d600e81a699e7) (w 0x1eec67bc3ad083d 0x33ee0b885fa99f3 0x198a67ec5db0ba5 0x180c0f982a103b6))))))) (q (q (q (q (q (q (w 0xc8419181a5034e 0x33fe07880f30186 0x2b0c303835f083d 0x6940128b209a03) (w 0xc72681c17506be 0x341633b82a70546 0xd0c2078b2309ad 0x107c1d6844b0d56)) (q (w 0x2bc1fd8cff0f76 0x17f4682858d0152 0x2bc1fd8d010c06 0x34162648d030152) (w 0x28761a18a1d081d 0x341e3998b0f0e89 0x22dc48583af0a8d 0x1bcc4f08a010332))) (q (q (w 0x289a684c9790dce 0x14fc331838308fe 0x27845008199116e 0x340430186e71a12) (w 0x342663f8213043a 0x1aac18f80f119f1 0xacc2c68457054e 0x17f4331859f1416)) (q (w 0x2a405783fb0c06 0x342e222858c99f3 0xe0c5c7835d1425 0x1f9a509c3fb1a02) (w 0xd7c65f4b8f875e 0x34361c08462997f 0x2b52687c3ad0ce5 0x33e46844ad58932)))) (q (q (q (w 0x3414113821d0426 0xfec2648c7f143a 0x341605480af04b6 0x181c20f804b19d1) (w 0xb0c18d4ce99586 0x6940c181c903e6 0xb0e07880f318ee 0x194422b84410f76)) (q (w 0x17f42fd83830d02 0x28942ff835906a2 0x33a44c8833d10ae 0x2a4057825b07f6) (w 0xc342ef85d49a13 0x344e2a584991a23 0x32f42408bed1481 0x28742c085c89a2b))) (q (q (w 0x345e379838317da 0x1bac2c48a1d0cf1 0x29042d185450556 0x345c31b86650212) (w 0x134415985b49a2f 0x33e432f81a30b02 0x17f42fd86510306 0x2a405780f30186)) (q (w 0x282a67cc213043a 0x3466355865f08ae 0x2e4268dc4571491 0xc6468d8d179a2e) (w 0x347602580f9062e 0xd4430386b907cd 0xcf451285ff06b2 0x158405480af1322))))) (q (q (q (q (w 0x33e235ccd09044a 0x12641f887b11412 0x289c3d0876d0f66 0x180c67f8a4b044e) (w 0x2a405787bb0186 0x1ec41f887b29a13 0x89c68a87a10eda 0x1a0432882c31496)) (q (w 0x17f42fd86030de6 0x3cc0618ac318ee 0x110451b42c388e6 0x264442b8359144a) (w 0xfc61d680af07f6 0x2bc1fd82c3083e 0x341435c8d090152 0x33e467f42c384b6))) (q (q (w 0x28de50480a9015e 0x33a463bcc750705 0x282405480af07f6 0x346468e85fc99f3) (w 0x33e4113821d0426 0x282451b841f075a 0x2a405783fb0586 0xb0e68286b91a12)) (q (w 0x12d41d384530d55 0xfec25b841b1786 0x2db451284b88d73 0x17f435c847917d6) (w 0x269c09280c31586 0x2a405782c3024a 0x1ae63038c768587 0x1cba51bc51b0b69)))) (q (q (q (w 0xd0c20742c38586 0xfc451286b899f3 0x2a405783ad1322 0x9d418b81a487e3) (w 0xfc405c81710096 0x3143dd83fb159a 0x1cd2161c2c30e5e 0x246e3a287331236)) (q (w 0x1dfa153c2a70ced 0x246a4ccc76f1332 0x7b40c14d058fce 0x3412684c1a3034e) (w 0x266450486b9075e 0x2fc06180af0b26 0xfec3dd841b0176 0x346c3bf49998586))) (q (q (w 0x1ed42f1832c9a0b 0x1d1250fca1f0fa6 0x1e8a68cc28111ca 0x1ccc14085b7143e) (w 0xa8c2c98d0505da 0x112c23f858d0cee 0x284c30184750882 0x31fc63d8a1d0152)) (q (w 0xb0c12d83fb0992 0x2ec48d4a139332 0xcc0d14a1f883e 0x30c025841f1a0b) (w 0x19440798d089a3b 0x34741f885fb083e 0x347e05480af07f6 0x163415182591279)))))) (q (q (q (q (q (w 0x103c26a84d30b72 0x16d249ec4410896 0x290415382a1129e 0x26ec11486630a8a) (w 0xa9e0a5859b025e 0x3e2690c2c30e69 0x1bac0cf8463054e 0x19045618ce90d7e)) (q (w 0xe0c33986790d4e 0x1dba153c47f0902 0xfec1534a3b9476 0xa9e68f80a9015e) (w 0xa9c20784d51081 0xa9e5048d1f07f6 0xa9c5c883ad143d 0x164c51d893d1412))) (q (q (w 0x2a468f814b028a 0xafa153c3fb04b6 0x1a1c2dd85b30b3e 0x11e4207838309aa) (w 0x282449e82a708b6 0x52c69085931476 0x284c0548d1f028a 0xb0c12d83fb1332)) (q (w 0x2f0434482ea854f 0x52c0f78a1d0cb6 0x9d42c48253034a 0x5c45a0804b1a3a) (w 0x1eec1fd8acd07e2 0x1cbc16182a7018a 0x2c946138a36854f 0x1afc23142c388fe)))) (q (q (q (w 0x24f62cf8b5687e3 0x115c33987d50dba 0x284e2cf85b49333 0x5740d281c50305) (w 0xc6a50ecd09173e 0x71c0e281db05de 0x3422177cb9f02ba 0xebc1c1831b8cb2)) (q (w 0xd5c50e4a1f89ce 0x17ec30186510c96 0x2fc06180af01e6 0xfec3dd841b018a) (w 0xe0a51dc2a704b6 0x1064561868d0752 0x2904271858c96af 0x26641f844e38546))) (q (q (w 0x28415543f18ce6 0x347e188891a9333 0xdda49ec2b31279 0x348620c80f3081a) (w 0xb642d184e3063d 0x33fc5cf8a4b0346 0x28ea271c4850e6a 0x89c1f34cff9a42)) (q (w 0x1cd417781a7044a 0x2fac1c0847f0d1a 0x1a242fe841916ae 0x17ec301864b0d6a) (w 0xbbe12d80c50186 0x287436480f109c5 0x17ec32886030c96 0x96c06280c301e6))))) (q (q (q (q (w 0xdf41bf838f0972 0xfec67f840f05de 0x2a40578a3b054e 0x246a177c0f301e2) (w 0x31405d8b5708fe 0xe5c20744e38622 0x277c22f88411237 0xdfc1be83fb090a)) (q (w 0x103c1c784b896af 0x138c1be8b5716da 0x17ec30386c905de 0x2a40578a3b07f6) (w 0x3472177c0f10186 0x19346748607173e 0xe0c1c88c8c89c7 0x2bc05484e30d93))) (q (q (w 0x107c1d6825b054e 0x28ec22083fb05de 0x192c50e4b57881a 0x33a62fd86030ca2) (w 0x33fe030835706b2 0x11fc68ec3370705 0x107a690c41f075a 0xfec05780a919fe)) (q (w 0x34861fd8d2099ff 0x164c691c5971231 0x69c0ef81db0b72 0x5ac12986631496) (w 0x1abc30189b50b1a 0x112c030835706b2 0x1cd467f8d21090a 0x1b4c51d841f075a)))) (q (q (q (w 0x2bc05482ef09c6 0x2d5c207825b054e 0xeb468e45b987f6 0x2a417784e3083e) (w 0x103c12d82a7015e 0x28ec23a83fb16ae 0x110436445b98b72 0x138c20f83ad081a)) (q (w 0xfec12d80af0152 0x2d5e23f83828d93 0x87c0d381dd0119 0x112c2c682530cc6) (w 0x5ac03b8b57090a 0x1944325812f143a 0x180c4da86130c76 0xd6407c86af0bf6))) (q (q (w 0x1841ab833706d6 0x107c1d686c9081e 0x2bc05484e30da6 0x23618883fb04b6) (w 0x7760d18b9f0349 0x15cc10b86191355 0x1b2668e840e8c27 0x16e4046847516da)) (q (w 0xbbc20f83ad09c6 0xfec51d80af0152 0x23639782a704b6 0xbaa153c6df17d5) (w 0x1a2434282bf038a 0x1d7a177c5fb0c06 0x1d443ae875519e6 0x16e60eb8cce89c7)))))))) (q (q (q (q (q (q (q (w 0x1ee415081fb05c9 0x21d24dac7cf0fce 0x180c33b408d811a 0x166c66083828cef) (w 0x12e251dc47f0902 0xaec51b4cff824a 0x34960468714946f 0x1abc32186591439)) (q (w 0x18140654d278996 0x34ae0ae81a09a53 0x115c3ea82b307e1 0x284e1598a1287e3) (w 0x1af635e893d0cb5 0x24f619f835105a5 0x34b616785e90665 0x5046968cc50f69))) (q (q (w 0x164c3d14cc5851e 0x347c3984cc5998a 0xccc5a983309a3f 0xd740b787d496a7) (w 0x34c648e876c9a5f 0x1d1267ac01519e9 0x2432699c733123a 0x240c411490d8512)) (q (w 0x63c27d4903999a 0xbc417b81d0831f 0x4406742f184f6 0x4400c81a6819f) (w 0x87442e8bec9a6b 0x7dc6778d35044e 0xb742e68c1b075e 0x289c1fd841b1846)))) (q (q (q (w 0x34d46948a4a9a6f 0x34dc54e80310136 0x26c0468735144e 0x1eec1fd841b0062) (w 0x1d0409a8ad49a53 0x1c543a2873b0dfe 0x33bc69a8225044e 0x234694873508a2)) (q (w 0x34de3288d0895ab 0x117c22b8a1f0fcd 0x640d180310e86 0x106c12d8cef0022) (w 0x287e04687bb07f6 0x287c13687b90e85 0x4400c81a30b26 0x96c3dd808d19de))) (q (q (w 0xe9c1d7856a943f 0x85610a865e9a73 0x34b614781411a59 0xa3c69681331671) (w 0x106c00d8cec9a5b 0x34ee1fd87bb081e 0x287c12d8d3d811a 0x34fe0598c40943f)) (q (w 0x197c52582b715e9 0xe0a6a0c5fd0c06 0x172c1d78d438b42 0x7640d34d458b9a) (w 0xc0e18483029a8f 0x7841604d4984f6 0x31026a5c4dd0daa 0x1eec1fd841b0062))))) (q (q (q (q (w 0x2f945af4c418166 0xfec19e8337127a 0x5ac6a04d4d8156 0xc439a8a271086) (w 0x2cc3dd83fb0836 0x34a469f8d290156 0xfec20d8031011a 0xcf46744d298f76)) (q (w 0x287c3984ce98036 0x350614482f0943f 0x1ea26a7c2f90659 0x17326a8c7691622) (w 0xd5c6844d538a7a 0x2cc54e4d5586da 0x356619e897c9aaf 0x28426adc24d1a99))) (q (q (w 0x51c3e14a1185c2 0x92c19747c3849a 0x163c297870b05e6 0x206c231805f071a) (w 0x75c0d381a104da 0xabc16085bd03a6 0x114450887c304c6 0x9346ac8d5b081e)) (q (w 0x17f436386811882 0x50405980ab165a 0xc404685e91a4a 0x16a43dd83fb0836) (w 0x92e50f8d290622 0x1cea297c14f0f85 0xc469f424b8496 0xaf4171865e8f87)))) (q (q (q (w 0x98c3a1881b8f72 0x2cc2fe8a110a5e 0x287c620824d018e 0x1eec20d80310496) (w 0x172a125c08d07f6 0x682694c5a30542 0xb7413682c103ae 0x151422c8c569ab7)) (q (w 0x17346a2816b075e 0x206c6ad8bff1072 0x1a04508852f04c6 0x2cc59685fd0de6) (w 0x287c620824d018e 0xfec20d8031011a 0x15ba125c24b0f76 0x15be10b81a503ee))) (q (q (w 0x206e27f854b09e9 0x130c1f483ef0715 0x310635386b0943f 0x16326adc35106ae) (w 0xa240804d5d8d62 0x88410b865e9abf 0x117c22b86aa9ac3 0x85610f82149ac7)) (q (w 0x60a10fc2b518cd 0x283e0e482a5141e 0x319e1ab836d19d1 0x8c2674c37d1a19) (w 0x2346ab4d0d8116 0xfec20d80310136 0xe4458b4d578f76 0xdec6848225044e)))))) (q (q (q (q (q (w 0x33bc00880191a6a 0xd441ab8c67081e 0x26c54e4b1787f6 0x26c0468b169acb) (w 0x1eec1fd841b0062 0x15ac1184b179aae 0x359e0cf84d10116 0xd5c1c186590305)) (q (w 0x347c39a4d6986a2 0x1eec05d824b1a3f 0xdea58bcb171aae 0xe446abc8390336) (w 0x11142d3846305ae 0xfec0a78be50b1a 0x35ae20686c7049a 0x7f24b8c9710341))) (q (q (w 0x292c16d816b03ea 0xcdc49e85a5167a 0x35ac5f2840f0b1a 0xfec1a883570a86) (w 0x93430386f30c06 0x2c7a6b6c147029e 0xa942d34d6f82e6 0x6826b9c4451ae3)) (q (w 0x6826b0cb7f1ac2 0xdb44a44d7582d6 0x35ac113840f063a 0x181c1fd8d6d04c2) (w 0x252606380c90166 0xadc1588a4b12e1 0xe0a4b8c24d04c6 0x346c6b185bb1236)))) (q (q (q (w 0xfec4b882611292 0x2cc30185fd0c0e 0x246e1a880c70192 0x355a4a4c19b1071) (w 0x118c2d383910552 0x1116363840d088a 0x5ac41c81ef0349 0xcdc1c185a5167a)) (q (w 0x51c222840f06da 0x11161a8824d07f6 0x103c0eb836d034d 0x98c1528d730582) (w 0x111612683fb088a 0x11146b1859d0d91 0xfec1268be50b1a 0x69a222c3510d02))) (q (q (w 0x28a41bd45a5918a 0x2dfc2a485a5033a 0x7846a5851f0392 0x33243688d63140e) (w 0x11140a7833d10ae 0xfec1a883571236 0x1a0430386f30dce 0x31c06480b30bfa)) (q (w 0x1de0fc8076833b 0x1e8a0fcc3970b75 0x1c8c3bb87551a5a 0x16962c285b2888b) (w 0x106c0ce808d19dd 0x92c58b87bb07f6 0x103c1888ad48d93 0x106c0ce86c90036))))) (q (q (q (q (w 0xfec58b824b0f76 0x1d7c2f18aee918b 0x1cd42228133198a 0x104c2038715118a) (w 0x34d410880bb011a 0x1b2400d840f08a2 0x92c3dd841b033a 0x1992222c3fb162e)) (q (w 0x163435a859f1742 0x115c35683830cf2 0xf341c884451ac6 0x103c69a835106f6) (w 0x9ac0b9816b0036 0x1b2400c80110346 0xfec58b87bb0836 0xf9c11282c4888b))) (q (q (w 0x111c34386b70556 0x26944e686e70dca 0x111e2b481d90a3e 0x16c43ea86371331) (w 0xdec2238c7518ee 0x7641fd840f06a2 0x31ec4ee8a070b02 0x5ac136826b088a)) (q (w 0x6469a81a3081e 0x67436480110036 0xfec58b87bb0836 0x2d6c207419d8496) (w 0x111e1a88b7a888b 0x1eec20d8031088a 0x3544392451f87f6 0x147c0ce46b78ef2)))) (q (q (q (w 0x1d5c2c7875c8a3f 0x67422d851f13be 0x1b2428f8d3c8d93 0x231622d88568d93) (w 0xaac1628319096d 0x1a1c0c1826d0142 0x1b74373862f0c9e 0x27544f089a5074e)) (q (w 0x60e0ec81ed0062 0x19fc32d80a11391 0x9b4094863b0c62 0x8a42b484b71a3e) (w 0x16042648183044e 0x68c0f681d90b12 0x646788c7b13ba 0x114c22c8cef0022))) (q (q (w 0x1b240ce824b011a 0x106c3dd80bb0a3e 0xa3c132418387f6 0x103c1a38cee8497) (w 0x147c364808d0306 0x116c69d418387f6 0x6740468183058b 0x17643d041838a3e)) (q (w 0x17644f3419d8bb6 0xd1e2c787690f52 0xd1a28fc03b0325 0xd6449e434788e6) (w 0x163c39e464f866e 0x1b26327841e8cff 0x1d9a33fc67f0e85 0xa4682491b93ce))))))) (q (q (q (q (q (q (w 0xfec0ce8d58927b 0x279c56c876a833b 0xd0c5f585fd18fe 0x11cc1fd85d912fa) (w 0x2ac059819d0e82 0x25f601281a2833b 0x6760c1819d0e85 0x24f420f802f12f9)) (q (w 0x19fc0ce8744927b 0x98466183e6833b 0x193c027893d06f2 0x1a9c33c8b2d0d6a) (w 0x1ad605583fb0706 0xc7418f82250255 0x25f60a38261197a 0x1c2a35ac3370d69))) (q (q (w 0x23cc09a8ad70b1e 0x11440c184731333 0x1c5439d83fb081e 0x1ad4207867b0722) (w 0x60c23d847f0902 0x1d041fd808d033a 0x281c67c46b58e86 0x2ac30389a58706)) (q (w 0x1ad40a7893d0166 0xfec0ce847f0902 0xd1c3a146b58306 0xa240ff43478e8a) (w 0x163c35b41ff8bd2 0x1d0c39d8715026a 0x26921a3c34708f6 0x2cb40ce847f0902)))) (q (q (q (w 0x1ad41a3814f127a 0x6760c1808d07f6 0x32c21a3c3970ae5 0x1e9235ac67b0732) (w 0x33cc39946b79236 0x1d1235bc6b70e8a 0x11cc35b873b0bb6 0x33ac22086b48d6f)) (q (w 0x1ade35b87428d6b 0xd1e49c83470705 0x15cc48dc39712b5 0x51c1308323095e) (w 0x33ac1a38b2d127a 0x269623a83fb044e 0x2cb419182611279 0x26942078b6d095a))) (q (q (w 0x26961fd822719d6 0xe5c4ad82b70639 0x33ac58085730b8a 0x25f449e49c9844e) (w 0xe0c3538641165a 0x103c23f89c9071e 0x33ac4d286b50d6e 0x60c04683fb044e)) (q (w 0xbec4cb46b7833a 0x27262f487a4934b 0x27362ee85db0eed 0x27264e689c90f01) (w 0x265a4e6c9e70ec1 0x1cd24e6c9cd05da 0x11cc3a289cd0bba 0x273635b81830e86))))) (q (q (q (q (w 0x163410b85a31781 0xbc0a3825f034a 0x2cb420f893d009e 0xfec5c483830c9e) (w 0x2ac059848108fe 0x17a406c8b3893ab 0x1ccc09982891366 0xe5c2b989b38422)) (q (w 0x104c20389d5071e 0x103c4d986b493ab 0x101c39a871513aa 0x1adc04683fb0826) (w 0x6744e6818308f6 0x364144880e833b 0x1dfc395876f101f 0x67604686b7033a))) (q (q (w 0x118a35bc3ad1831 0x103c503844117d6 0x2cb42fe86c7067a 0x53c49e80b30156) (w 0x6760c183fb033a 0xde24d9c0c7083d 0xeb41d482d71292 0x112c36984850b4e)) (q (w 0x35bc357858d12fa 0x180c5968971028e 0x2ac2fb86390bfa 0x2cc1fd824d1682) (w 0x13bc0fd85469293 0x2f94358817317fe 0x9341c0844b0b1a 0x169a4b8c6f307f6)))) (q (q (q (w 0x13bc357858d0552 0x1632154c24d1072 0x66c35782631ae2 0xecc1bc82a902e6) (w 0x93424283ad0752 0x163c3d642a98da6 0x1e8a2d3c9c90baa 0x169c3da877f196e)) (q (w 0x2ffc27782d50a66 0x16345f286b102e6 0x2cb423982a90896 0xfec12680ab0c06) (w 0x11fc2408d1c8b4f 0xaa22d3cb2d0b4e 0x2dca154cb2d07f6 0x9cc13881730b86))) (q (q (w 0x25f420c837292fb 0x110423183910552 0x1b1c4a485a7081e 0x2d040598183165a) (w 0x2340ce83fb049a 0x2db419b840e8553 0x17f4154847917d6 0x2cc0c180ab165a)) (q (w 0x6741fd824d1682 0x281c22084628553 0x1b1c0a783fb10ae 0x2db467c4463965a) (w 0x17f4231847917d6 0x2d0415480ab165a 0xfec0ce824d0166 0x33ac28e419d8306)))))) (q (q (q (q (q (w 0x107a231c3830553 0x17ec3288a9d1aaa 0x2cc1fd825f127a 0x1adc6b145a78156) (w 0x2cc1fd893d0bfa 0x169c20786b78156 0x118a2d3c3fb04be 0x346c1e585bb072e)) (q (w 0x1b9c15c8a0b1496 0x2526225858c88c7 0x2a7420f864f17ca 0x25f61fd80ab0166) (w 0x25f24e4c54b17ed 0x941bc45a78b4e 0xeb41d4841f12fb 0xfec4eacb91139b))) (q (q (w 0x9843e78d1b03f2 0xfec20685a7127a 0x27860468183033a 0x13c37288630a39) (w 0x16ec1cb86a706b2 0x9844f0847908ea 0x10342d3893d028e 0xfec0468183033a)) (q (w 0xeb4065841e8b4f 0x1c1c1862913c3 0x2ac05983fb165a 0xd6402783769453) (w 0x147435686e095ab 0x25ba56bc58d0b6a 0x2b5451442e985d2 0x169c207844108be)))) (q (q (q (w 0xfec0ce8183011a 0x53c35b88568b4f 0x60c04683fb0b4e 0x5cc27745a7833a) (w 0x103465c8d628d6f 0x9345a080ab0bfa 0x358256ac0b307f6 0x1abc68d817304c2)) (q (w 0x180c22589710b1a 0x28ec05980ab0bfa 0xfec1268b41165a 0x8546ba866292e3) (w 0x16ec0948261056a 0xe3c1cb84b90796 0x1b4c1268383090a 0x67c15485ba842b))) (q (q (w 0xdf41268263028e 0x20e40f781a08553 0x98415e866302d6 0x1abc2c6859f0552) (w 0xea41d983790d6e 0x118c4b88215075a 0x28ec31c8ad5081e 0x17dc30185fd0dce)) (q (w 0x60c04680ab165a 0x9345a080b3033a 0x20e210ac5a707f6 0x198c0b5883d03de) (w 0x2ac15a82bd0c06 0x2d0410a814f04c6 0x6742d3824d0166 0xdb450e419d87f6))))) (q (q (q (q (w 0x342210ac41f11da 0x14d46ae42a98caa 0xbc20f44638b82 0xd642d3c04f03ba) (w 0x44e686a70c96 0x25c62cb87aa8cab 0x195c10a4a1d8eba 0x107a10ac09b0c96)) (q (w 0x6c1fd8a9d18ce 0x28742c984e2953b 0x1a9c10a8a9c89c7 0xfec00d83370caa) (w 0x85435a840e842b 0x11fc10a4ad5844e 0xe444cc4b178902 0x2666228867b0e82))) (q (q (w 0xabc19182250df9 0x10e43ff811f0272 0x101c4cc87250e52 0xfec20784510826) (w 0x10e42c7879c8873 0x17943a0443988e6 0x11fc58b84390e76 0xfec56a84e30902)) (q (w 0x10e6271848108fe 0xcc404883c10101 0x3f42618277023a 0xa2417c80d90bd2) (w 0x1c643a887531022 0x103c22885930eaa 0x11cc1fd8439042a 0x2874271848108fe)))) (w 0x2060ce8183011a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,61662448698732287580242053),(21,8412530502476195242009),(26,972878685320454279),(30,126457663250575),(31,999917878961823879),(42,454889953395154949),(45,216195324652494865),(57,118761685901462),(59,1216014784571498502),(64,415985333590077034011120025641),(70,92364815900697),(80,155037179535383),(92,247720521641435143),(103,2751774725),(114,123709555400851),(135,119859586490514),(159,77380661380305078736593041),(189,172880059753965457153665213017122918539308),(193,756656420283916329),(199,1044962120432017543),(206,756652571858739241),(229,220455974060076),(238,88255274414892394825711620),(241,77077322904565522978218144),(243,77078319244940828349309135),(250,30239925592079),(252,563000536124137532),(255,9335065917328345792665),(258,8191183131675536392342),(259,72240106916522971331068040),(261,9445881515601102094542),(262,131957436235919),(263,1153027619828441233),(266,136128733176457622849378239669066422099992),(271,68723436593188),(277,62129789476881),(283,7121298999747664085137),(288,1787959290313760772),(293,869298094323564697),(300,14351828127814722674706),(339,29319956398883716089397252),(340,121198576795374533795184646),(353,172884214057974943905535714886222642405431),(354,37782510954693660795895832),(357,139100905971886),(361,3320765255821304053764),(372,432886028566170838442820860875521208500242),(374,106115690905654),(375,2555742085427971425037309714677764),(376,869295895434592406),(377,12953575596),(378,140200686117036),(382,60480052568134),(383,69825297276990),(385,12819292332),(389,1837528577391312965),(397,123616428434603792144596998),(419,123314603001751481291939888),(449,224306412503116),(464,9445818464106941358256),(472,38387453479846891496267846),(475,9445881489759491457177),(476,69826572378191),(481,828755250437603473),(485,563000534513369133),(489,68725181653069),(501,123709689569425),(504,170159794680888893517279396277449465905196),(514,14351972260597132320786),(546,3579091739247865643079),(547,29319882611912369053802502),(561,1000293939306824141793743487026),(568,5192920848324896149784143857320140),(579,12913288357382778961998),(591,140203706245310),(595,1153061708514320574),(606,77380144799411771899838671),(613,213861857525859),(644,8855509140198292521126),(655,1035923583082487951),(663,2576009637333004807194080471728132),(664,633901471333153050184327233708),(695,4169450593401734242312),(698,562985691106377760),(722,68726725247027),(723,5922711218571306997774414086463492),(732,4575080794195117875246),(763,213856219611140),(764,7342659925882056720471),(765,216055242866692),(766,218254266122244),(767,38487470710809),(768,213858904293420),(769,222652312633348),(770,3318039),(771,224851335888900),(772,56631627014151),(775,1157494381789184064),(776,3285261),(777,309519165960660277070708244521),(780,68725651152941),(781,3252501),(783,3318037),(784,3350805),(785,77078319199900433626169534),(787,3252503),(789,833250047998459944),(790,3350807),(791,3186971),(792,3219739),(795,3350811),(799,3318049),(800,3350817),(802,3219749),(803,3252517),(804,3285285),(806,3350821),(807,3320805793169309999122),(809,3252519),(810,2028476196176672308781892231307271),(812,3350823),(813,216057927548972),(814,14646976032994075500562),(815,217707194990636),(816,14757656497436332810258),(817,222105241501740),(818,224854020571180),(822,3285297),(824,3350833),(825,213861052039244),(826,14499402080404399087634),(827,17531416866987303042596868),(828,216060075294796),(829,4575224926977527496780),(831,1015908),(833,33853944789827131569438764),(835,3350845),(838,43985163067417),(840,3350847),(841,106115154387079),(843,3252549),(844,3318085),(846,3187015),(848,3252551),(849,3318087),(850,33853944789827131569438781),(851,222657145061452),(852,14757823148216879308818),(853,217709342736460),(854,218259904036963),(855,224307217989731),(856,222108194734179),(858,4575301489820795904048),(859,495452588557656105),(860,309515538334588153195650924548),(861,3187055),(862,973058653942692927491902128172),(865,47834124582919),(866,3318109),(868,27204041057649034826792978),(871,3318111),(872,486444289657053225),(874,454900949786730537),(875,138542827675701),(876,1040457421293019305),(877,1035926876180766772),(879,1787976885586771972),(881,1148557009375387838),(884,1787980734951243780),(887,508960088569397265),(890,98964435640381),(891,9408924972111030050985),(892,140754602934465),(893,140754602877121),(907,833265441161150488),(987,56631157776466),(988,69827377741886),(989,51682885672982),(990,563009333223923780),(991,1148536666665377990),(992,56631157776406),(993,3136266277794537996311),(994,572019281995808830),(995,67624126308374),(996,423386197889835033),(997,34088551882774),(998,140202162692249),(999,69827377725500),(1000,10268893316),(1001,1134995625105686592),(1002,3320765255823988736044),(1003,192970331111500),(1004,77077323035185857238147232),(1005,1148541614803321025),(1006,140200551858348),(1007,1148519072331514006),(1008,55531042136100),(1009,140200082071702),(1010,833201119059836952),(1011,69827377872990),(1012,15101255833),(1013,572017632124526614),(1014,454896551270432809),(1015,69827377872958),(1016,572024229194113079),(1017,2875675),(1018,3172948079714691497988),(1019,106115355779241),(1020,106115288473640),(1021,101715093749800),(1022,105007722922016),(1024,1148541612990840974),(1025,9335137974922451017888),(1026,833250047327371304),(1027,101715093667880),(1028,9445872508950931939516),(1029,571992890495336480),(1030,1148548761762848940),(1031,12953510041),(1032,6641553030194527731764),(1033,7822144650911939199040),(1034,56631627382820),(1035,1153060607592603709),(1036,1013428677844189334),(1037,1148550411634647238),(1038,869294244153704584),(1039,77380587521269540660576461),(1040,9445881507353825247385),(1041,572019281996005438),(1042,572019281996062790),(1043,77380587593332631719485609),(1044,100615582834820),(1045,571992890495352870),(1046,201766424133708),(1047,33854018585810625662386222),(1048,32989040255012),(1049,2140029502323630850052),(1050,4612194984565687156772),(1051,572010484829143110),(1052,34088551882790),(1053,4612194980717128228932),(1054,454892702644117542),(1055,51682885673030),(1056,69827377856604),(1057,571992890495377446),(1058,463926291520200745),(1059,1026926273861558336),(1060,8855464076159572877366),(1061,62128917282848),(1062,633898146676441616215547707565),(1063,4685909891719534927897),(1064,563017031214440493),(1065,38388007008284184792236081),(1066,83015275585544),(1067,55531511914578),(1068,1026919676791791668),(1069,563017029805154357),(1070,201764276387884),(1071,1026920776303419446),(1072,563017029805252677),(1073,62128917102600),(1074,508960088904769561),(1075,53332488224785),(1076,495452588020785190),(1077,67627213692996),(1078,106115557138606),(1079,68725651431484),(1080,563000536661000252),(1081,55531042111558),(1082,12080291865),(1083,105559626096665),(1084,69825297104947),(1085,436895898602676292),(1086,122606351818844),(1087,247715573369208839),(1088,314473646348514927369418973228),(1089,30240126844950),(1090,45633423851542),(1091,563017031214735452),(1092,140203706269879),(1093,454892702174330888),(1094,68725651243059),(1095,454892702174330905),(1096,140203706269883),(1097,8523260544995784310824),(1098,9194569798),(1099,563017031214342189),(1100,4649007398023202455628),(1101,292766963879641105),(1102,572024230469419055),(1103,120960776314949),(1104,26391030841369),(1105,60480052420678),(1106,495452589698629654),(1107,563003284902903825),(1108,77380661164111953577377937),(1109,62127104794641),(1110,572024230469492830),(1111,1013428677844263110),(1112,1153061707440644286),(1113,1148541614467588279),(1114,140754602959038),(1115,60480052568102),(1116,101167216959525),(1117,1144046262788087982),(1118,38387490413869084560539692),(1119,55617339782629798798172247),(1120,9408924951217289207968),(1121,67627347927110),(1122,563005485268770898),(1123,9445818439364976771232),(1124,9445746394417134698656),(1125,77380144799408473029337248),(1126,563017031214735420),(1127,130857386434599),(1128,563012082606833700),(1129,118761551593565),(1130,62126970511368),(1131,77380144655277889710121120),(1132,6789217039383924580437),(1133,56631627538470),(1134,131398552535110),(1135,463918595072901142),(1136,121504558719036),(1137,109408319979558),(1138,1148524020201087142),(1139,1013431976379195542),(1140,846777897163235461),(1141,56631157776422),(1142,56630687973398),(1143,572025879736934494),(1144,6936804533559278477380),(1145,43985028849681),(1146,1085473625753428145),(1147,62129655119889),(1148,1040432681274491015),(1149,9445818439364641202336),(1150,60480052453414),(1151,824258249356419222),(1152,1148541614534877334),(1153,55617339886213690410459230),(1154,572019282331623472),(1155,140202632265839),(1156,1148519072331563158),(1157,56631627399206),(1158,1148524020133732502),(1159,9445746381770670342316),(1160,139101174472878),(1161,140200082071705),(1162,77380144655275690485457056),(1163,1153061707238981804),(1164,1135032458745126981),(1165,37480722248671019093499948),(1166,140200014946457),(1167,4612194980714644938793),(1168,508960090381361177),(1169,563009333827960868),(1170,3136320334185749331972),(1171,62128917086216),(1172,56631425687559),(1173,4612194980715181908021),(1174,118210788769887),(1175,31131979875570177766735876),(1176,4575067281746565644332),(1177,7121289990348714803263),(1178,1842002487587225644),(1179,69825498669118),(1180,1837530776884428881),(1181,175375997321260),(1182,391858250309730311),(1183,508967237811044429),(1184,563003285440167968),(1185,14610114074992051601452),(1186,3173083187703512612868),(1187,4648863265240792809516),(1188,441404996392206386),(1189,1247550429136035916),(1190,4648867771589467684908),(1191,37782953708079925550268453),(1192,4685972947612547407904),(1193,14429667475),(1194,212944427136656475319624056836),(1195,279253416822448153),(1196,1004420927289540672),(1197,37480722248671019093557292),(1198,27808430148951558582222852),(1199,15089819488501457166344),(1200,14610325770565971460142),(1201,15089819488502061203481),(1202,2361457992901419450412),(1203,118210453504183),(1204,34088551628819),(1205,34088551653395),(1206,118210453495989),(1207,698235057715145910666859528210),(1208,138550612820068),(1209,53332421550148),(1210,572010485097603104),(1211,727939572700668332718904606726),(1212,56631627227183),(1213,140754602877118),(1214,43985162919943),(1215,45633893752854),(1216,140204712845505),(1217,4575211414528975290444),(1218,4575220423377497473100),(1219,463924642386993193),(1220,549493036112371767),(1221,69822679752751),(1222,15089684372816524361732),(1223,123614952699581494068396036),(1224,454910296977645593),(1225,247725470047715335),(1226,563005483322286116),(1227,1148557008100139198),(1229,15053047628335000698926),(1230,20771662115917615945649282286008549382),(1231,4648867771589669011500),(1232,105560699969577),(1233,14646962519995230396420),(1234,1148557008100139191),(1235,22542136057878),(1236,572019282331623504),(1237,37782916774043436552929324),(1238,68725651243067),(1239,247606143699950350403966746630),(1240,563012082607079492),(1241,391858252256043027),(1242,96114288695359378257608758),(1243,572025879736918076),(1244,99512312635477),(1245,69827176046639),(1246,4612194980717128228900),(1247,9408839381170336399440),(1248,69825296998447),(1249,972895723387936791),(1250,33853465129440271045066768),(1251,572024229395554336),(1252,1148550411634647206),(1253,37480832969667857997201452),(1254,427889798859579399),(1255,9408974517205159870566),(1256,68726255132717),(1257,59380406648917),(1258,311989907624873326180309762055),(1259,563009333827764284),(1260,167679415926828),(1261,33852284393686771224117264),(1262,59380406231045),(1263,1482876),(1264,5638745104719790798569898594418694),(1265,378330957209452548),(1266,1148557009375576286),(1267,140754602934455),(1268,29319771904421380357472300),(1269,179771359150084),(1270,118210252169382),(1271,1148557009375445182),(1272,19042574141505591390339090),(1273,572025876515348512),(1274,1004420926618452022),(1275,1153061707239137463),(1276,1148550411030372535),(1277,4685936903971114770473),(1278,12147720276),(1279,167681563672652),(1280,59380540940324),(1281,30239858483222),(1282,247725470584791078),(1283,55531578957860),(1284,68726255427661),(1285,68725651284027),(1286,688378080897443154994013593618),(1287,5963278512146756822074980332527622),(1288,69825297080375),(1289,68726725025851),(1290,2662705),(1291,53331616120840),(1292,68726255394893),(1293,56631426277455),(1294,138546787418164),(1295,77380144799411771899855008),(1296,140754602877111),(1297,9445701345220747591734),(1298,55531042119757),(1299,69825297129531),(1300,1927051767851252924138447939239942),(1301,1135029716073300092),(1302,105007051849766),(1303,11732696752056584101934),(1304,77380661380308928101482672),(1305,59380540940356),(1306,53330877554705),(1307,563017030409134125),(1308,787368252881775604444546121774),(1309,15053115190025522962517),(1310,572024229395554366),(1311,9445881516150925017278),(1312,69826370846779),(1313,141303418986622),(1314,563003286044188704),(1315,32946549363266367393218604),(1316,68725651497020),(1317,1819489987478298665),(1318,571992890025566240),(1319,1071984270166646959),(1320,8265141262350883684502),(1321,1153061707239055532),(1322,314465183056012789434441646124),(1323,50583642480708),(1324,1148550411030372524),(1325,1148550411634352305),(1326,55530034888709),(1327,14905473675745324285998),(1328,140754602934444),(1329,1824027674583752780),(1330,1783495277937418316),(1331,14967038156),(1332,140202162454711),(1333,906210194089666827543604756526),(1334,563012082606932016),(1335,53332622442513),(1336,122060219670551),(1337,9297978721614351212598),(1338,68726725247067),(1339,562985690770808864),(1340,67103352950434537419497510),(1341,53331616104480),(1342,17593863946247),(1343,2398355982998862823446),(1344,3800484178484821090336),(1345,68726255534157),(1346,77077913394052658443714729),(1347,56631627604047),(1348,463924644199129120),(1349,463906499438460975),(1350,463901001544548359),(1351,2089231806845254059076751080964100),(1352,56631426162767),(1353,14462814868921438027822),(1354,10773389459995748507652),(1355,631416522428858306711823810598),(1356,563017030878896181),(1357,33853944789819433645621292),(1358,1764780106180336712452179830652934),(1359,571992890830938144),(1360,563012082606972988),(1361,55531042029576),(1362,69521204589668200392892566),(1363,8486515702584237539465),(1364,999917878961954969),(1365,62128917299232),(1366,8486475169636761649286),(1367,62129319985231),(1368,84122774061188),(1369,77380661164111953577476256),(1370,38085295888482371839295534),(1371,495452590638030895),(1372,56630687957060),(1373,572025878663045180),(1374,62128917299292),(1375,12282159236),(1376,37480832969667857997201445),(1377,1842020078028251140),(1378,28413077566733106960080900),(1379,62126970576913),(1380,972895730301067399),(1381,563000535318634528),(1382,391858252256043033),(1383,4612194980714980483113),(1384,572025878730129458),(1385,77380661294717441678770326),(1387,20771662165440356115957213199719612460),(1388,1153061708514517214),(1389,1085491219885859020),(1390,9445881514501254799550),(1391,77380661380287484470304921),(1392,972883634733392022),(1393,1153061708313141438),(1394,4686035998007800373303),(1395,122060287959175),(1396,17593863946257),(1397,7121289990348714901657),(1398,572025879736934462),(1399,9445881507354093682848),(1400,118207836004499),(1401,1139534415481462938),(1402,571992890830938160),(1403,1153061706366836926),(1404,77379554490087314971697305),(1405,571992890495352854),(1406,571992890495377430),(1407,62129789337617),(1408,508967236401635369),(1409,562985691106394148),(1410,2597141),(1411,972895727750684808),(1412,8486502191785355886726),(1413,563003285440184388),(1414,120411020517526),(1415,140200014823574),(1416,9335137974922383720601),(1417,13503584177088541343783),(1418,1040432681274646678),(1420,9408663718793965224006),(1421,562985691710398496),(1422,423386197419933718),(1423,255035295166724126634533765124),(1424,47834460635158),(1425,1837528577726980174),(1426,38386715538020300621275180),(1427,88859848212345678522023942),(1428,4169428084752600719385),(1429,140202833797313),(1430,224855832567814),(1431,563003285440069692),(1432,2535603286540910613948541442342918),(1433,855784545857093785),(1434,67103426629303556386209934),(1435,563017029805056045),(1436,67707742059747068282609814),(1437,33853944789819433645621285),(1438,16617114660564635238629881849370001412),(1439,563000534983090213),(1440,391858251249369095),(1441,563003835598651442),(1442,9445602264933595422873),(1443,140754602876991),(1444,1153061708514517182),(1445,59928753053766),(1446,27204004159657838140555282),(1447,1153061705090981983),(1448,77379554359468630516039833),(1449,77380661164109754352926880),(1450,572025879535558743),(1451,15053115173532311601228),(1452,815244451555491985),(1454,828762947488784520),(1455,572011034853392434),(1456,114905475432480),(1457,436884902009765913),(1458,7969862727490080022661),(1459,9194569796),(1460,59928753053704),(1461,1148557009375518910),(1462,1837521980522930254),(1463,463926290647785513),(1464,3800484168587807080484),(1466,463893304023654407),(1467,1148557009174143198),(1468,463901001544704022),(1470,56630687506451),(1471,33539064520742),(1472,463901001477644326),(1473,60480052543575),(1474,60480052568151),(1475,139103322218702),(1476,2576145824339438990847552293847044),(1477,9297726534876007923736),(1478,423386199231766547),(1479,572025878461669447),(1480,4649011904371877331020),(1481,62129185644621),(1482,47832447107091),(1483,563017029335531597),(1484,13503584176538181550119),(1485,234200375970807812),(1486,47834460708872),(1487,10773348927599706152964),(1489,14315123789751604518916),(1490,423386197419933721),(1491,8301994206005149507720),(1492,1148544913472209071),(1493,563003286044188752),(1494,391843407640846340),(1495,1148541614467629206),(1496,53332421533776),(1497,62127776063527),(1498,140754602959041),(1499,307043285955912527111399260236),(1500,563017029805154349),(1501,84023517582450822507331602),(1502,69826371084375),(1503,572017629976780822),(1504,38386900045993434027507756),(1505,53332622811168),(1506,8486263457566811160592),(1507,30829305680793252013326340),(1508,9297992271997732044824),(1509,1071983720276615337),(1510,1134986279256858705),(1511,3320796782122099974150),(1512,17531416839961858464342022),(1513,62129789739056),(1514,572017632325853246),(1515,495452587550908438),(1516,14227513369),(1517,3542193746401240399948),(1518,3542193743102302847003),(1519,572024230469533775),(1520,486444290797969461),(1521,69824827506767),(1522,3689794718939480645685),(1523,454896551270432813),(1524,234200376306352132),(1525,1783478785128718412),(1526,13503521126143398363185),(1527,27203967239140392348729348),(1528,391847256133115929),(1529,572025878663061566),(1530,117661570228361),(1532,454892702644117512),(1533,968375087236694169),(1534,4095641109555126394930),(1535,463904850171043881),(1536,463901001410486280),(1537,309519165997544756920166334510),(1538,14905532195049400811564),(1539,3210048751038498021398),(1540,391851654179504153),(1541,549493036447842323),(1542,14647264289761727758386),(1543,4685914399718014181426),(1544,423386199232012307),(1545,972878685320454291),(1546,7969961814927749570696),(1547,65289927187904618030112904),(1549,572008833883758630),(1550,391851654649405465),(1551,454899300049502253),(1552,222852783929048802568889098284),(1553,4685936913316963606569),(1554,1315079681447624741),(1555,55531914371117),(1556,968375085693083784),(1557,968378385838825638),(1558,1842007985816510510),(1559,463926292661051433),(1560,25993934493259411985842180),(1561,463918594066268167),(1562,436884902143983641),(1563,161082346160172),(1564,68726725238869),(1565,7932955736791659626649),(1566,999917878962077849),(1567,26391030824985),(1568,3763586205431351590988),(1569,38085295888475773427105836),(1570,126457663250599),(1571,90713736257586),(1572,279808000370424894123485380652),(1573,292763116058746912),(1574,4612194981816908029993),(1575,69827377856572),(1576,572019281593294880),(1577,4686036006804967137335),(1578,2576175538225075449395465706487852),(1579,572019281593335895),(1580,1013428677844074649),(1581,118761550749765),(1582,2089231806845364757556692634509316),(1583,255033179546553315131432206361),(1584,563003286044237904),(1585,88255311515560969450618884),(1586,27203708975707365537005572),(1588,34088820334630),(1589,572024229798355023),(1590,30226244885681618611650564),(1591,14942326625993236824068),(1592,309515537338333352333466976260),(1593,68725584339012),(1594,68726255476821),(1596,727939876666328871027303718935),(1597,454917444138770437),(1598,463926292795146247),(1599,463926292795170823),(1600,53331481591816),(1601,2271751207637107473953484406128649),(1602,69826370871355),(1603,1824010629938421776),(1604,563017030879060045),(1605,572019280452378672),(1606,43985028849689),(1607,283753167957860360),(1608,143617668984422448746939432964),(1609,508942496182009897),(1610,423386199433338905),(1611,68726725271643),(1612,15053106176229332729888),(1613,68726724976693),(1614,4021845109568224796722),(1615,855784546662424726),(1616,27203708975711765798461486),(1617,508942496182009901),(1618,563012080190865453),(1619,62129789599789),(1620,4612122903329531928601),(1621,436895898468458528),(1622,391843405828792327),(1623,30829748429675369062522886),(1625,105007723020320),(1626,563017031214809165),(1628,6375989316),(1629,1013431976379195575),(1630,1819524072808636460),(1631,463926292795531271),(1632,563017029469773901),(1635,270245118056210477),(1637,67627347927078),(1638,572019281996005414),(1639,4575080794195117850668),(1640,463918594066292755),(1641,508950742586228783),(1642,15052980065543490486348),(1643,14647106637931078631428),(1644,56630687752199),(1645,56631426015279),(1646,77078319199900433156407486),(1647,2398355985748178935849),(1648,508950742452011053),(1649,414377900465774601),(1650,105014568083509),(1651,1787975784867184646),(1652,1567320846489067599),(1653,62128782958640),(1654,319784162456428548),(1656,55528558764037),(1657,140204712927415),(1658,37936372719621),(1659,427889798859579414),(1661,14499388562457818710020),(1662,1148557008301703358),(1663,436899746759057433),(1664,123616465476733266517180420),(1665,3800421139084214607879),(1667,91269532467254),(1668,88859811120683203371794438),(1669,441403896880578610),(1670,413801968990553399821884927436806659604488),(1671,1751952487889862727),(1672,9408924975959052632247),(1673,1148550411634614455),(1674,549957119701187065921674457201578011402284),(1675,5624908488673081985938627359446261627037378280062340596858898),(1676,869295345544511614),(1677,68725584339004),(1680,123315119501576697106964502),(1681,1135006620221874245),(1682,92369177993301),(1683,2069053397503233977329353310126084),(1684,69825297096763),(1685,722987208006830026910370938884),(1687,2089311044680134223620899460161575),(1688,9408920441018511130678),(1689,99516071002166),(1690,3221561349),(1691,118478493701241618152095750),(1692,62129655373895),(1693,3468402264857574277144),(1695,3136189716049170718726),(1696,869295344940425366),(1697,1837538475210555468),(1698,15053115172981817532478),(1699,490917101146767368),(1700,101167352086678),(1702,314463067251329494049802829830),(1703,9445602263833815474336),(1705,572019281391763503),(1708,77380586962747861326274601),(1709,3689794720588882346055),(1711,7969862735186661417110),(1713,1783494178157273166),(1714,243207575561093124),(1715,227489855797359425006805100850754769338636776033599500),(1716,222855504012169952133688647686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703233,get4 s2703233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c042558215081d 0x17643a985330eb6 0xc344f389970bae 0x11cc1fd875f0ea2) (w 0x24623a847b08f2 0x2421e0cd310e51 0x24743c040918b26 0x2445c544398e3a)) (q (w 0x60c046808108f6 0x31c4b44081833a 0x138e12a8c0f0123 0x181c00e80150345) (w 0x441bd401d972a 0x5040f1832c8dfb 0x67439847ff851e 0x265e113857292d3))) (q (q (w 0x14cc2c48a2d0ba9 0x26660b986b709da 0x25a2516cbad083d 0x263c69049698b26) (w 0x6c5d682dd0122 0x6744b48a1c931f 0x287616a85d292d3 0x2b560cb85a912d1)) (q (w 0x30cc58bc0cf1735 0x2e6a5adc173172a 0x28bc2c64b738036 0x2e5406780b4945f) (w 0x274517809096f7 0x6c00e860702d6 0x2fac35686550d22 0x11d423d84790706)))) (q (q (q (w 0x6740c183fb066e 0x19240ae401d832e 0x7410a4a2f8c3a 0x11d423c819d011a) (w 0xf0200ec1970306 0x77c0ae43c19182 0x7458587429717 0x198200ecad507f6)) (q (w 0x1924265858d0546 0x325c68d8b8b0c86 0x20404682150896 0x273449e80050036) (w 0xfec0cb8183033a 0x16341b68d268cc3 0x2a7404d809d083e 0x65c0ce808d07f6))) (q (q (w 0x60c10a844b0036 0x19840cb808d033a 0x27346b28cf6939b 0x23400d81830cc2) (w 0x1c6a330c3fb032e 0x169a4e6c281051e 0x18743398649075a 0x1400080b50c2e)) (q (w 0x356c5688b908b4f 0x2e6c20f809d075a 0x18144f04a9d9aca 0x342432886570cf2) (w 0x2a7400180110032 0x85c2b949e18b4e 0x278254ec56b0a92 0x1984207844108be))))) (q (q (q (q (w 0x2340ce83fb0102 0x2b4600e81970306 0x2e860648359083d 0xa842db4bf787f6) (w 0x1634357869105d6 0x2c92607cb910896 0x11fc3e7884103c2 0x2e54048816b181e)) (q (w 0xeb45fb8b9b013a 0x60c1fd8bad083e 0x740cb808d033a 0x2fde00d840d15a2) (w 0x1754196855710d9 0x138a607c5e30602 0xe0c35586070d5a 0x1ed423f84810caa))) (q (q (w 0x1e8c3e9828f181e 0x1d74395877f0f5e 0x2340ce83fb17ee 0x2b540cb818308e6) (w 0x195600d8ad1003a 0x2ac601a8ab10201 0x21b232ac3370ca9 0x5043ff83310402)) (q (w 0x303a3ffc5e3051e 0x1e8c3e987b5051e 0x1c543ae877f0f5e 0x11042398b9108be) (w 0x17241108bec97ef 0x94c1348d351782 0x1bc4271858d1736 0x1a9c356817102d6)))) (q (q (q (w 0x117c6b1862116f6 0x6741fd8a3b0b36 0x65c0c18441011a 0x2345fb874309c7) (w 0x2b540cb819d0306 0x2b4432a840f003a 0x19541b9401d87f6 0x60c00e83ad0752)) (q (w 0x167c4c4401d832e 0x23b404d80b48cab 0x262600d83830c42 0x1d4c3af89f90eb5) (w 0x340c3248b9e95a3 0x2d45cd861d127a 0x65c046819d07f6 0x51410881a08c93))) (q (q (w 0x346256ac2650656 0xf0456a877102d2 0xf0639a82ed139a 0x33441e08ad10ea1) (w 0x16ec08f82af0c92 0xe3c1cb84b90c26 0x116c585801b1312 0x11cc0ce808d07f6)) (q (w 0x11d423d8479003a 0x2021e0c1970306 0x2340ce83c116b6 0x1d82040c01d032e) (w 0x4ec39143c18872 0x178c4f344398266 0x1d543a887530ebe 0x2b460a0873a8c27)))))) (q (q (q (q (q (w 0x2b440f187ff0ba9 0x1d1439d87150bc6 0x78e3098735139a 0x1d04309c5eb11f5) (w 0x27362cb873c8fff 0x3f402286db06ed 0x1d4c408828901b2 0x8544e687190ea2)) (q (w 0x2340f1847f0902 0x65c0c18473033a 0x206040801d09c2 0x65c0ce808d162d) (w 0x740b98b951866 0x2ec476401d8102 0x78e44a80fc8103 0x11e40ce808d0429))) (q (q (w 0x2c2c0cb818308ea 0x334432446db87f6 0x9d40b88b729023 0x2e2c2dd48958122) (w 0x292c1b682bb034e 0x2fac35387d50c8e 0x2b56505847508f2 0xe5c25c83150b75)) (q (w 0x225416d8ad5071e 0x6c36d8bad083e 0x60c1fd845b1616 0x740cb808d033a) (w 0x24f451780b48db7 0x26c4764895800a 0x103c00d86610c92 0xeb45c8464987f6)))) (q (q (q (w 0xfec5f48661883e 0x110436d808d033a 0x28be22f81970306 0x107c06586bd0c49) (w 0x87411383f1075a 0x28bc0018d350426 0x1924220845f0b4e 0x2340ce818307f6)) (q (w 0x192636d801d032e 0x1b3435689490909 0x2e540b581cb0cbe 0xeb444a8b9b013a) (w 0x2e420e5cbad083e 0xaec68d85bb072e 0x204450586db0396 0x6c5d6841f075a))) (q (q (w 0x1924046819d081e 0x65c0c183fb003a 0xfec5d686608397 0x110432486db033a) (w 0x72c22f81970306 0x16bc606865e8d7b 0x18fc52545af8566 0x2b5c18f859f0256)) (q (w 0x107c135826d0b5e 0x89c0b983f1075a 0x33c109821d044a 0x72c22f86bd1a6a) (w 0x65c046818307f6 0x72e32486db003a 0x27842d38be911d9 0x11fc36d859b1982))))) (q (q (q (q (w 0x2340e583fb033a 0xfc22d3c1970306 0x34d4109821d044e 0xfec10a840f0b4e) (w 0x11fc36d808d033a 0x166c66081830902 0x8560cb801d0396 0x263c61184e3081d)) (q (w 0xfec0e58481042a 0x740cb819d0306 0x72e02f812a803b 0x25a210ac2db0cc5) (w 0x107a00ec197003a 0x16ea1f8c1a5004a 0x138e28789231172 0x169e00e83fb1189))) (q (q (w 0x215a2d7cd2f16e1 0x1af600e864987f6 0x2e42366c23112ed 0x72468646db8882) (w 0x18f412c8071025a 0x186c4a786110cda 0x24f40d286170c3a 0x35940178025016a)) (q (w 0xea41da841f0136 0x143c28d86db075a 0x196c34582e884b3 0x342432886530c62) (w 0x33c2c484c903da 0x4400c8cf118f6 0x146c12c80030002 0x11041fd89d70b56)))) (q (q (q (w 0x7422d845f0306 0x10340cb808d033a 0x26c33042598d7a 0x60c22083fb05d3) (w 0x65c35e845b08be 0x1b6e01281a48cc3 0x7246b38811805e 0x1c415f812d083e)) (q (w 0xeb41d483b50766 0x184433686850c7a 0x187430f861b0ce6 0x198405a8b9b0c2e) (w 0x277426b84dd0296 0x11041fd82590b62 0x7422d845f0306 0x10340cb808d033a))) (q (q (w 0x7cc3f740718d7a 0x26ec0d0825983ee 0x17c36686118b36 0x233428d894f1a12) (w 0x15ca30ec59b13ae 0xdea330c1a506de 0x1514330819f0ace 0x7241508a0f0b92)) (q (w 0x16c426e814b057e 0x107c2c684c90c3a 0x166c002809b013a 0x34220cfc6a70de2) (w 0x4400c8c7b0992 0x67c2b3c0b50002 0x196431086870ce2 0xfec03884811476))))))) (q (q (q (q (q (q (w 0x7422f81830882 0x10340cb808d033a 0x16bc33140718d7a 0x16ac28d858d04ae) (w 0xfc20cfc4c909b2 0x180452583ad02da 0x2e6c30b861f0ce6 0xcf400e4257816a)) (q (w 0x67c4a784d687e3 0x7cc6b4419f8992 0xba22d7c1a1063a 0x194c2b342e98882) (w 0xaa431445678c36 0x24f45cd80cb0022 0x4ac4f8831e8553 0x6944eb8225129e))) (q (q (w 0xbc01281c90566 0x640a58b9b04ae 0xecc20f82fd0552 0x159c31e8d63075a) (w 0x6741fd83f105d2 0x169c00e8a09011a 0x60c03886bd0882 0x34542d742a9832e)) (q (w 0x146c28785b11782 0x1a9c37884dd0c22 0xc82174c4410902 0x292c0fb81a50396) (w 0x275c2e482b30faa 0xba40a5894f197a 0x26c04e841f033e 0x169c1fd800507e2)))) (q (q (q (w 0x282424086a70b36 0x190435e8441003a 0x60c04682a91476 0x1aac2b3819700e2) (w 0x1af422082a90902 0x2824046819d0306 0x2e42038c197003a 0x52c4ca419f964a)) (q (w 0x107c1d6833d033e 0x28241fd80c70122 0x110422d801d00e2 0x345a0e5c1970306) (w 0x65c0c183fb033e 0xaa600e80711412 0x18fc045c12d0115 0x8c2174c66313b6))) (q (q (w 0x18bc33686390116 0xba415580a10c6a 0xea41da841f04da 0x33c0b582a9075a) (w 0x2e6c008801719e2 0x143c2d885890992 0x136c49e85ab0a36 0x116c046819d09ba)) (q (w 0x72c0cb81830882 0x1c41fd83f10d7a 0x343c30b4017803a 0x645d680b5083e) (w 0x1af422081cb002e 0x2340ce818307f6 0x740388a09032e 0x18c44b7865a802f))))) (q (q (q (q (w 0x9b418f812b0c76 0x89415483ad083e 0x2e6c67880cf0426 0x136c49e85890992) (w 0x116c00b808d033a 0x72c0cb81830882 0x16ac03883fb07e2 0x16c400e850f0a36)) (q (w 0x94c12b408b8d7a 0x146c0458019129e 0x5c504819d011a 0x72c0cb81830882) (w 0x7403883fb0d7a 0xacc15d825680e3 0xfc403889d713ba 0xfec35e84410396))) (q (q (w 0x65c0ce8183011a 0x5e00b801d1412 0x7606c81350201 0x1caa00bc01713bd) (w 0x5c39840718b26 0xe0a00bc197033a 0x103c05483431a02 0x1bfa045c3fb015e)) (q (w 0x5fa046c735026e 0x180c33b86570392 0x132417e84eb06be 0x7dc63e86768307) (w 0x1bcc0c185470392 0x1634057809d1a02 0x60e264801707f6 0x2f3a0cec8750e29)))) (q (q (q (w 0x2c2c12683431682 0x7261fd872b0e32 0x1cb20e5c0b10e39 0x1cba12bc75f0162) (w 0x9345a042a9802e 0x243a1dacb2d05d3 0xfc62f58247122a 0x8cc11d886d1565)) (q (w 0x165c392456796a6 0x16ae32489cc8b4f 0xbd22d7c13b0e75 0x184619683330476) (w 0xde22d5c5ab0339 0x1ac00640498092 0x18a61e589ae8c3b 0x17841238293076d))) (q (q (w 0x18be2d582a90e82 0x41c01a80d10c39 0x47c20384370202 0x86e10d8128806b) (w 0x104c25480351095 0x18bc2d582a90526 0x18442f1873a806b 0x2ec0f1461d8526)) (q (w 0x2e441d683a9083e 0x16dc2dd844b072e 0x18741578293081e 0xd4568874307f6) (w 0x137a01ac5ab0552 0x58628281610a4e 0x197a01ac0350e89 0x1cd20f1c63d0436)))))) (q (q (q (q (q (w 0xdfc2424035806a 0x164c43a421b86fa 0x2c438a45ab8e2a 0x18be2d580348c3b) (w 0xedc30882c90fed 0xb2614985dd0266 0x1d1401a862f0552 0x2cd408e40358e6a)) (q (w 0x1daa03fc0d700fe 0x248c045850d150a 0x34943b7871b0ed2 0xede058871a8117) (w 0x32fc39346118ea2 0x21640588b2d0e4a 0x3402317c3110c46 0xfec38c87590152))) (q (q (w 0xed61fd83b48caf 0x90407c8cad0bf9 0xed438c86618152 0x324501466d8c22) (w 0xb6c04883210bfa 0x1af656586628d0f 0x74414f86cd9232 0xc442fa85d70aa6)) (q (w 0x75c49a8b4090eb 0x244190831f0bfa 0x1a9c343887505aa 0xe3c2578beb0706) (w 0x11d423c84a908e6 0x1c9243ac3fb081e 0x231667f889590ae 0x246605d836b083d)))) (q (q (q (w 0x21d404589359212 0x5140af88c5079a 0x11e423982650b2e 0xfec207801b08ea) (w 0x12a469283110bea 0x2fac33683828117 0x11d423c838f095e 0x934314466d8036)) (q (w 0x1c6415c82e90156 0x19b467f872b0392 0x11d423c80170c22 0x24d20e4c3fb081e) (w 0x584317461187f6 0xcd41c783830c22 0x2422308c3110bea 0x1bdc0b087270102))) (q (q (w 0xc343088cff118a 0x11d423c84730392 0x17d41fd840f066a 0x2062548d250622) (w 0x1a1c18f82d70d99 0x103c1c786a70036 0x246413d461187f6 0x2fac308885f1966)) (q (w 0x2314157838f095e 0x11e404085970116 0x2061fd840f08ea 0x2a456182a7083d) (w 0xe0c00d83fb0e36 0x22e23c8475071e 0x1caa153ca0b0d79 0x22c34382a70cc2))))) (q (q (q (q (w 0xe3c2578beb0d4e 0x103c00d847508f2 0x165c462408b87f6 0x34941fd82830116) (w 0x1846239862e8117 0x1c9c01782b9152d 0x2c4514841f0e56 0x184437b865706d6)) (q (w 0x11e4239838f0706 0xfec207801b08ea 0xa5c18682671a4a 0x20425485f50116) (w 0x311c26f46118622 0x18a62db850d0b0a 0x1c6428282b90b76 0x184467f88c50e56))) (q (q (w 0xcd469280810116 0x12a42fa83fb081e 0x1a1c15340818622 0x18464948b268117) (w 0x2e5416d89890301 0x194c05a80050122 0x11d423c8beb0c36 0x247442f462f8036)) (q (w 0x96c2cb83370c5e 0x3bc1fd840f002e 0x56a330c0350102 0x98c1e5864709aa) (w 0x16dc1cb858517d6 0x1d3c3a382b90b76 0xc8c0f7831e8cdb 0x1dbc35ec2b9054e)))) (q (q (q (w 0xa9c3ae46cd8ea2 0x6c36683b50d0e 0x1d62153c3fb081e 0x1bd40b4818b152e) (w 0x1d7406c830d0fbe 0x1a1c35e87428d0f 0x2fac1c186a7054e 0x11e4239838f095e)) (q (w 0x103c00d866d08ea 0x18ba153c01707f6 0xe0c39986cd876a 0xfec207847508f2) (w 0xae42dd46f581de 0x21d63a8876f0def 0x33042dd83150f8d 0x6c3ae8bad118b))) (q (q (w 0x24661fd840f072e 0x21d448c86f70e85 0xfec20786f5072e 0x198415384b91226) (w 0x198601a8081002e 0x16ec18a8bad0f8d 0xe3c1cb8cc10972 0xa44402874f0c5e)) (q (w 0xfec207801b04b6 0x135428e47c781de 0x16dc2c283cb04c6 0x20145e488750572) (w 0x1b94366828b01de 0x11d423c83830d4e 0x6c3e3866d01de 0x5c01a83fb081e)))))))) (q (q (q (q (q (q (q (w 0x2043308337100b 0x12a418885f50ac2 0x20601a83fb081e 0x3e43038029083d) (w 0xfec09280a91586 0x1984317871a8cc3 0x6c23a84790706 0x169a49ac3fb081e)) (q (w 0x169e1a1838f19fe 0x5c2d389e71269 0xd41fd840f08e6 0x34ca2d3c25b0102) (w 0xfec20780170c5e 0x169c077825b006a 0x103c1cb88c48b4f 0xcdc2d348c587f6))) (q (q (w 0x98a2d3c3fb081e 0x16dc0ad89498b0a 0x1db415c850f0a2e 0x1b343a8876f10ea) (w 0xf0c05d86c88d9b 0x246405586f70e22 0x49c37a839710ea 0x11d40e482a70972)) (q (w 0x103c00d85a70cda 0x279c00b803507f6 0x2312153c08108e6 0x12e4395871b175a) (w 0x1f1c49a838f19fe 0x103c00d801704b6 0x1b322d3c03507f6 0xe0c40286470ac2)))) (q (q (q (w 0x11d423c801717d6 0x3bc1fd840f0036 0xcdc01a85a70392 0x72615383fb081e) (w 0x169e14282831a49 0x1b26395885b0e31 0x33fc330838f0705 0x19861fd840f0036)) (q (w 0x18bc1a185970f59 0x18be1fd840f04b6 0x1d7c1da830b0ded 0x7243da87710c5e) (w 0x19841fd840f002e 0x72601a847908ea 0x7242d382a70e89 0xf0c09387128617))) (q (q (w 0x1ed43af80d90d7a 0x11d433082a70e5a 0xc2c33681c908f2 0xd41fd840f0036) (w 0x2042e9462f802e 0x1984239872d061a 0x72401a847908ea 0x1a9c1cb86f68103)) (q (w 0xa9c31787b50ebe 0xc2c33680810516 0x11d4207801b0392 0xd400b83fb08f2) (w 0xfec671841e8103 0xa9e1d68a2c8393 0xcc30082db04e9 0xc2e05a8b9b0c2e))))) (q (q (q (q (w 0x133c27286650d5d 0x2445ca858d05b6 0x107c185809d813a 0x112c64b8bb9175a) (w 0x1b3c045462f9722 0x2eb424288c50d96 0x103c1bf837d0036 0x6c153408b87f6)) (q (w 0x15c2153c3fb081e 0x7dc35c851d06d6 0xcc2fe899d0dc2 0x3e418a831904ea) (w 0x27418581c98392 0x346c5dc8bad083e 0xa9c5c8844b192e 0x6c12d80810e66))) (q (q (w 0xd450583fb081e 0x346c5dc81c8813b 0x7265c8844b192e 0x272185c2a70c5d) (w 0x2761fd840f066e 0x27604e864912e1 0x137c27485010ed5 0x2e443b483ad0766)) (q (w 0x1604131814509aa 0x14342db8d1b0b0a 0x1d243a888750572 0x103c19a8081002e) (w 0xdae1fd8035013a 0xf2c13184d5135d 0xba412686f70572 0x18be1fd840f0156)))) (q (q (q (w 0x2a456680c50391 0x103c00d8719054e 0x72601a8a0b07f6 0x18bc0e480ef0615) (w 0x6c040801706d6 0x27450583fb081e 0x1bdc04541c9806a 0x2040e4839710ea)) (q (w 0xfec01a809d081e 0x26bc0ea831c8117 0x13940c0409d84c6 0xac415b86628393) (w 0x22e0458742854f 0xde2185c5971129 0xea420f836b81e6 0x204330cb91075a))) (q (q (w 0x15ac3d4466d87f6 0x294c40685df0a66 0x16ec157826502be 0xe3c1cb87ad0f3a) (w 0x165c185866d0686 0x103c04084731a4a 0x19b604585a707f6 0x165c324891d0f59)) (q (w 0x7f2324c66d0116 0xb407c83150632 0x107c2a180330052 0x197406186ed0cbe) (w 0x60c267858d0cee 0x103c00d8a0b09c6 0x2ee42db825b07f6 0x2afc3f1402d8152)))))) (q (q (q (q (q (w 0xc2c0b1802d0f5a 0x99413383fb1a4a 0x169c2db82af0b2e 0xe042258c971a66) (w 0xd404582670c92 0x1c8c0588754805b 0x1bdc15c8c9c8307 0xc2e36487190b0a)) (q (w 0x1d64186818b04fd 0xecc20f82fd0176 0xc2c0588b91075a 0xd420780810686) (w 0xfec01682571a4a 0x140439342578116 0xecc0a284e909be 0x2e442868263075a))) (q (q (w 0x16142c086f70572 0x20436487190e4a 0xfec01a840f066a 0x198412b8d25005a) (w 0x86a185c3fb0102 0x1b6432b84e38da6 0x2b0c27144e9869e 0x1c643ab84e9083e)) (q (w 0x95c18583970dee 0x103c00d808b0102 0x3494016803507f6 0x103c266885884af) (w 0x112c36480b107f6 0xc2e016803504ae 0x106436c88ed0eb1 0x138e3ab83fb069e)))) (q (q (q (w 0x1ac419081f309dd 0xde42c682190ac6 0x180c33b899d0a3a 0x3c407980c30dce) (w 0xc2c271841f1586 0x1b245dc80a90162 0x95c1bf844b192e 0x282c04582671a4a)) (q (w 0xd41fd840f0036 0x25242db4257805a 0x28a2225c4d50617 0xae41cb8d1b13aa) (w 0x99c3a384e38dee 0x103c016825701de 0xd4040808b07f6 0x1a1c3af44e9802e))) (q (q (w 0xa2c01a802d08e6 0x138c045825709d2 0xfec207825701de 0x22c1338081006a) (w 0x48437f402d8e86 0x141429184de806b 0x22e106811c8103 0x1d6a12bc30f15a5)) (q (w 0x2ea2271c7290162 0x215c39e430f861e 0x14cc2ea44e987f6 0x150e12b89168a47) (w 0x13a2324c1350e75 0x1bfa016c02d0b1e 0x201c48944e98262 0xa2c489465784ce))))) (q (q (q (q (w 0x19b64dc802c8cc3 0x1c5233bc3fb1599 0x17f2343c733159a 0x1b2c05780a91742) (w 0x1c5433b83ad090a 0x1ccc016844107f6 0x117c4ef46778cda 0x19b401684411722)) (q (w 0x3f40228b9c8d73 0x2c8405d872f0522 0x1ae41d68649002e 0x130a33bc6770cda) (w 0x2c8235cc3cd0bbe 0x2e443f183ad0176 0xb422f85a70882 0x1b263238d628d7b))) (q (q (w 0x277c33b866d0d79 0x116c39d466d8e62 0x18743364677805a 0x2db41da87328d7b) (w 0x1b36016866d08f2 0x1d3c3bf86930019 0x1d0c16487348d27 0x1cfc45b8bb68593)) (q (w 0x1d040b4818b0a66 0xc342ec87df0bae 0x1d0c40389e701b2 0x2db41da86cd0e5e) (w 0x5c23c84ab08b2 0x19b4016844108e6 0x1d9a366c6bd0cee 0x5c3a686bd0cc2)))) (q (q (q (w 0x2cb436946618d9a 0x1b1a242c441090a 0xba42428ce9076a 0x1b3433086f587f6) (w 0x1986336802d0cee 0x1cd233bc64302b5 0xa424246cd8282 0x121665c837b06e6)) (q (w 0x5c40389130e65 0x103424246bd8d7a 0x117c2208b910752 0x1984016866d0952) (w 0x7260e4858c890b 0x12a401684850de9 0xb633686bd0cc2 0x1d12242c4c9164d))) (q (q (w 0xa343b0402d805a 0x26e439846618b4e 0x1d4414387528cdb 0x325438a46618cc2) (w 0x1bd60778d3a8d7b 0x173a242c6510909 0x111420d4713878a 0x164c398444587f6)) (q (w 0x11123a3c7430e5b 0x1114223802d0cda 0xfec3dd841b0062 0x1f8c3994445805a) (w 0x111e01687bb0176 0x1cc4336c5a70e65 0x111e01686bd088e 0x1d041bd84990d71))))))) (q (q (q (q (q (q (w 0x1ae605d80fd008a 0x235403685970e15 0x2fa400c86b911a2 0x114401880ef081a) (w 0xaa405d80fd008a 0x8443fe46b98c92 0x1ae4148872e8e9f 0xfec20d80170e76)) (q (w 0x277c39886f50f76 0x1cc40168445088e 0x1ae60778d3e888f 0x1ae431783511ac5) (w 0x5c04d80b30bfa 0x111439d462f8062 0x1bd630e84468d73 0x106c01880b11a7d))) (q (q (w 0x1cfa3a8c7bb07f6 0x358c42b873d0db2 0xd5c1a883590bfa 0x1cbc20d83fb069e) (w 0xb400b83fb0e66 0x1d4e22380b30156 0x215c3278be51685 0x106c1a88d63081e)) (q (w 0x1d4c12682e90bfa 0x2cc055802d07f6 0xb243974753888e 0xb2637a80170ea6) (w 0x20e23a9c0ef0f85 0x1d562a48b9905b6 0x60433182d71071 0x4ac0f683208eaf)))) (q (q (q (w 0x74c11588390eae 0x22d448b874105aa 0x95c39f875515b2 0x176c24c835706a2) (w 0x19443a986490e86 0x17ec30186f30c76 0x5c05580b3165a 0x18bc01880bb01de)) (q (w 0xb43dd83fb0836 0x111c35c86f50592 0x15c2016c745088a 0x864190412b8a72) (w 0x7cc0c0425785b6 0x11165ca80910593 0x2f0c56183a70705 0x3c405784b712ea))) (q (q (w 0x11ec162444788f6 0x1eec223871900e2 0xfec016883708f6 0xabc20688f0858b) (w 0x1ca428788cd110e 0x10e42cb83f10e4a 0x62c13c44398e46 0x3404399873f05f2)) (q (w 0x2bc05483fb1476 0xb14154859b0872 0x2b0c51d42c5805a 0xb1616287348873) (w 0x162413a82c31399 0x2bc3038b410066 0x1c540628acd0152 0x12041628a3b07f6))))) (q (q (q (q (w 0x1cc4016859b1982 0x2bc1ac86068587 0xfec38b8acd0152 0x1cc40168a3b002e) (w 0xb0e15482c30cc2 0x1a4a162c13b0ecd 0x164c3b782f101c6 0x38e132815f02c6)) (q (w 0x1dbc17b818504f1 0x38e07182cf10da 0x6160ce82c313bd 0x9cc2e182e30391) (w 0x358c4da41c984e2 0x1c5405785fd0d16 0xebc3dd80310136 0xb420d859b0b8e))) (q (q (w 0x38a161c6bd07f6 0x1c2071c017051a 0x61416180e3192a 0x38e0ce87350552) (w 0x9940af80d905e1 0x1cf428787fe830b 0x61415785b50e76 0x166c23d81330b2e)) (q (w 0x6cc3e8881c830b 0x9940b1815f15d6 0x2bb435886548587 0x143c28b8b251782) (w 0x7ac39d83f10e82 0xb0c157886d0b6a 0x3304353813307f6 0x1ccc240847f0b36)))) (q (q (q (w 0x277c016847b030a 0xb0e6ad858c830b 0x38c31581850551 0x6163988735002e) (w 0x2d14199823b05e5 0x111e09980e285ef 0x12a43dd80bb1671 0xcaa29cc413080e)) (q (w 0x297a2c9c2650366 0x10341ab86a711aa 0xabc3e786ff08ae 0x1b41d781fb0b26) (w 0x3f420d87e7008a 0x1eec16a80bb1982 0xb41fd859b0f72 0x5c3158185088e))) (q (q (w 0x164a317c2a901c6 0x57c05d80fd05e6 0x23522c9c7bb04ca 0x1143d887111a46) (w 0x2ec07e83f116b2 0x164c16787a30f76 0x61422385390c5e 0xaa407180170c56)) (q (w 0x602071c7310e6a 0x88c35a418583ee 0x28ec1a28545081e 0x19e42fd865b0de6) (w 0xcc0c086510cb2 0x9d427381f704a6 0xfec20f8bbf04e2 0x244240847f08f6)))))) (q (q (q (q (q (w 0xb3e00b802d05ba 0xfc619f801106ed 0x1bf2223c33f17dd 0x1bcc1a2854507b2) (w 0x194432c86790bf6 0xebc27381f70302 0x31c2e68c1b0b42 0xc400b82dd0fe2)) (q (w 0xb43dd83fb0836 0x2a40578606868b 0x28ec1ac87150a73 0x164e01683fb083e) (w 0x136c26b80191529 0x135e39287270992 0xc8a315cb150e7d 0x56407b81db03aa))) (q (q (w 0x190c1c88a0706f6 0x14e42fb840f0706 0x2bc1ac864f0e7a 0x11fc00b83fb0152) (w 0xb403885970902 0xfec20f859301c6 0x135e32684d68b27 0x135a21cc0af0871)) (q (w 0x5c3928a3b067a 0x165c0168439005a 0x169c2c980bb162a 0x19d221cc2a90e66) (w 0x17042c6831f0546 0xbf426486510b8a 0x3c439e873f18f2 0x2fc20c801707f6)))) (q (q (q (w 0x165c58a843900e2 0x164c05d87330b4e 0x1c601682a901c6 0x106413383fb0d0d) (w 0x1c60718071059e 0x2c5205fc53d0b91 0x23b4399873f01b2 0x405a44398522)) (q (w 0xfec21c809b0196 0x28ec31686210552 0x32e016807101de 0x11407e80d90e65) (w 0x19ec1c8829106f6 0x941bb44398c92 0x10e226bc359083e 0x120423f847b081a))) (q (q (w 0x32c03882a9005a 0x103c19e89cc80e3 0x2cca038c3fb00e2 0xfc45d640cb8606) (w 0x38c03882cf0832 0xb3e1c8837a80e3 0xfec2cd84570585 0x19b431587328587)) (q (w 0x106c3dd83570176 0x1abc5af443987f6 0x1c421c82a88b27 0x1cc40718071068a) (w 0x1b6445d8bca80e3 0xdec0228b5c81c7 0x135c51486490722 0x11fc23d807107f6))))) (q (q (q (q (w 0xaa6077828b005a 0x1cca21cc61d00e1 0xfec20784390552 0x10e632480fc8553) (w 0xc7226bc1df04c5 0x225c65e85c90aca 0x169e2cd82b90b6a 0x17062e48bed0639)) (q (w 0xaa600b82a90e5d 0x18ae2f585e50efd 0xc72316c40d0551 0x133c0bd462f9376) (w 0xad42c68cc11082 0x166c3e7825d057a 0x5ee038802d07f6 0x58404081ab0195))) (q (q (w 0xcd43a1873d0e82 0x1c2c0718bc48103 0x15845c483e51252 0x11420f83790102) (w 0x10e459683c30c9e 0xb42df83fb0156 0x36410280ef00e2 0xcdc19f828b026a)) (q (w 0x11cc19b8383067a 0xaa4316817b08f6 0x1cec016847f0902 0xb0a040c02d08f6) (w 0x32e19e864f04a2 0x15b2040c0810e65 0x20430e40e38a7a 0x20600b872f00e2)))) (q (q (q (w 0x2ac05985fd1ac5 0x2cc4194161881e 0x1d44038417b8156 0x125c1c540818102) (w 0x196c34482e48357 0x58422b80ca840b 0xfec5f1859b1982 0x1abc5f08be68197)) (q (w 0xb8432d8b230b1a 0x194432c81f30b86 0xd5c0e4827304e2 0x120412683fb0832) (w 0x7261c8837282c3 0x31c30384470706 0x5c0b0841f07e2 0x1c404083fb05d2))) (q (q (w 0x586016848108fe 0x1abc289815509b9 0xb842c685450cbe 0x35142d08bbd05c6) (w 0xaa6379824d0cf6 0x61641c81850b99 0x197c04781d7198d 0x61417182e100ee)) (q (w 0xe441cd837b00c6 0x182c328812d0552 0x17dc2fd86150c7a 0x5c05983b50bfa) (w 0xd5c5f18345049a 0xba441f802d0196 0x1c43dd80c707f6 0x181c2c940178102))))))))) (q (q (q (q (q (q (q (q (w 0x5c19f833d088e 0x9340168be306ae 0x31c41f83fb05d2 0x5e04080710f76) (w 0x2f8c00b83b516d9 0x1c464a802d07f6 0x111a00bc1610102 0x103c016847f0902)) (q (w 0xfec00b80ab05d2 0x20fa03bc0710102 0x5c20780771a9a 0xb41fd82e9049a) (w 0x13da00bc08100e2 0x6c493402d9176 0x7844b240718022 0x241a040c1fb00ef))) (q (q (w 0x153c27b408f88e6 0x4b609388668197 0x221a0b0c39306e5 0x17f45f5418590d6) (w 0xb0e4dd80e28553 0xcca1a2c5151805 0x7a609d890f03d2 0x15b21c8cbb3178d)) (q (w 0x2dda1cdc5730756 0xb7c31743b58aaa 0xfee10c80e287e3 0x209221cc53309f1) (w 0x15541b3444786ae 0x47410685d68a9f 0x182e16b8c208b27 0x18561bb802709d9)))) (q (q (q (w 0x18b622f84570fa9 0x267a317c2af1265 0x1986139864f83e6 0x131a336c30904fd) (w 0xfa42af44c787de 0x19d60be88328abf 0x56a21cc34f0871 0x1914306467b986e)) (q (w 0xb5c16d88328d0f 0x85616b82148d27 0x15ca35ac3e306f1 0x53429746b98632) (w 0x1af61f188f28a5f 0xf262e883c90ba5 0x353a36cc52b05e9 0x1b642bb46f58266))) (q (q (w 0x1b6652d854b16d6 0x293a37ec7fb0e29 0xb427d42018402 0x10e60b48438805b) (w 0x172c2e382d91179 0xc1e18387dc8e23 0x4122adc55b0ba1 0x180c153410581b2)) (q (w 0x1c663538cbc8e2f 0x156a3a8c04b01f1 0x63433643c98792 0x156e0278862831b) (w 0x3122336c219054d 0x22c44447538a6e 0x98a045c30d01b2 0x13c0d24755828e))))) (q (q (q (q (w 0x1d662188aa88eaf 0x4fa3adc2831629 0x178c5da413f8bbe 0x1eee2188c148ebf) (w 0x1b622b3c28d0acd 0x2c03f46d98bc2 0xbde09982f680ff 0x11123e1c1791701)) (q (w 0xd646b44445800a 0xbbe15082ee8f8f 0x1fa3eec43318b1 0xa4c17b407f8712) (w 0xf6402c82d28527 0xbde1a684de85a7 0xdda1a6c1e10ad9 0x1522169c37305a6))) (q (q (w 0x49438a454990ba 0x1ff603480fe8fe3 0x20dc60d84390b99 0xd3c27d47ff88f6) (w 0x30c20e4805906e 0x20761098a4c901b 0x19b618f866d0641 0x5c39b483f997a)) (q (w 0x125c03e811c90b3 0x4741de8096892f 0x7542b9407d80fa 0x88c65e485b83be) (w 0x14cc2fc84f890bb 0x160c17f85c705aa 0x314227cc47b100a 0x217419145f9824a)))) (q (q (q (w 0x2e4c3554805863e 0x217620e86e90802 0x20fc40281c5054d 0xd3c29984fc900b) (w 0x2f1a27ec4210fd6 0x10e43f5483f8806 0x1074171883e90cf 0x1f2606287c9163a)) (q (w 0x1ffe23d82ff0ffd 0x9cc41fc0330841 0xfac1fc486b8192 0x21d61dd838a87f3) (w 0x5c44ac5910e6d 0x22de092831e916b 0x1fac37483af12c1 0x17ec69b46e98842))) (q (q (w 0x231607b837a9177 0xdda478c6950691 0x30c3a848f3871e 0x244e0618a7c8ea3) (w 0x1fac20e81fb05fd 0x51c59e46e98dd2 0x20fc3e44919829e 0x69a3e4c0c5163a)) (q (w 0x93448c483f9896 0x24ce29988889233 0x24d613181470cbd 0x1072024c3e50091) (w 0x25a623f89618802 0x25be2fb8617016d 0x25c64b7801904c5 0x10724bbc4031821)))))) (q (q (q (q (q (w 0x26264b78d650806 0x263e171816b1071 0x118a4c9c0c91325 0x290413885cb082a) (w 0x14bc30182e10b46 0x1b524cac24d1326 0x19944cd489f913e 0x26760998b109337)) (q (w 0x1bd24b8c24d12e1 0x9343f646f58512 0x26e606c87de936b 0x1eda4e6c24d16f1) (w 0x7b44ed49d58b16 0x277e02e86b493bb 0x2b62368c3350da1 0xc0425349e18916))) (q (q (w 0x1edc2c38b82894f 0x283e5a788a493e3 0x28a60b983571811 0x307445282d50a45) (w 0x12541da4523818a 0x148c2398420876b 0x8e44884495818a 0x148e17086628473)) (q (w 0x1f043db826d05fd 0x132454448eb91d6 0x28be4bb896e945b 0x2f5a51dc1731999) (w 0x88c10a4a4f8a6a 0x249a529c323063e 0x15b252dc0590682 0x7ec2a24a5f920e)))) (q (q (q (w 0x18442104a7d8b8e 0x2a163db83570b0e 0xf0a104c2091221 0xd4442e43c381b2) (w 0x1ccc1e186fe90bb 0x2a560638cd68787 0x9cc16d82d7195d 0x7dc5494ab38f96)) (q (w 0x2a4e5c288db0cf2 0xde41b980150691 0x2afc34b8bea957f 0x2e84013888495a3) (w 0x17ec20189b2910b 0xde400a80630c1a 0x561ab8cd906e6 0x26ce35382a714a5))) (q (q (w 0x1252148c2910e61 0x29c303449586ae 0xd5c2ff4ad3815a 0x2b5e561869a95ab) (w 0x2a324bfc97f11d9 0x85432f8603152a 0x7544824b0b85ae 0x297602b8a5c920b)) (q (w 0xd7e061835f0841 0x13ba588c4031719 0x2e0a58ac8a504da 0x2c5e29a85c90b02) (w 0x30743e085c51149 0x10c1b34b21818a 0x1082599c4f509ee 0xa0c13c485d90ba))))) (q (q (q (q (w 0x26c4b74b358316 0x29be0938a6e967b 0x98a5a1c1270dfd 0x19440ab865b0562) (w 0x32460f8181178e 0x93441c809104e2 0x2d1619e883a82af 0x2d2617d85e11691)) (q (w 0x9da26dc33d09b5 0x116c2db4b4f988a 0x2d66217842496a7 0x13d244dc1271135) (w 0x2b42fe454d8a9a 0x2d7600981a096b7 0x25ba5afc16b1921 0x14725b8c5fd1ac6))) (q (q (w 0x161c20d4b73872e 0x15b25bcca910752 0x2d7c4d14b7b8a1e 0x268e12680a7015a) (w 0x245446388f5121d 0x24562ed820a91eb 0x113c08884290e71 0x44623484c1116a)) (q (w 0x1dca227cae706d1 0x29c41bc4b818b22 0x5c39c4a7181f2 0x2e2e021827e9713) (w 0x2e3629582d10b79 0x69a4fbc48b13ed 0x53c030888b03da 0x2e4e19e8a329117)))) (q (q (q (w 0x14225cccccb0b91 0x2252284c34f0a66 0x124c26145ab8b56 0x16ac0a081fe912b) (w 0x131443a8c3c83ff 0x11bc23481410bd2 0x123c1c545ab8866 0x11a6234846f0b56)) (q (w 0x11a42d5c4930981 0x11a62f484330282 0x1732088c4890221 0x13d25cec47d0a76) (w 0x3e25cfc55506c6 0xacc5e04ba98022 0x282c32f4bad8576 0x6b413d4bb59596))) (q (q (w 0x6b618180eb04fe 0xbca5dcc49119f9 0x10c4e442d185a2 0xaf43aa40439036) (w 0x262651789888eab 0x13b2517c4550705 0x182407c80270052 0x29607380a48c13)) (q (w 0x3e412980271065 0x29fc13882751752 0x5c3b14a7f92d6 0x5c3ba4ba98eca) (w 0x14825e2cb81177f 0x24fa290c6650dce 0x16741a243dd87ba 0x11fc3db493f8b3e))))))) (q (q (q (q (q (q (w 0x16443c24bc98802 0xae418e4bcb802e 0x2f8621984c4979f 0x2f9620084410835) (w 0x2afa0e4c3950391 0x2f6a5f3c50f0ad2 0x1f5c2414bed8732 0x2dde2488b768faf)) (q (w 0x16ea5f7c22716f5 0xcd426a841108a2 0x2a441a9837297ef 0x2aee15c8aba9523) (w 0x93405580b312a9 0x300e1d687d492ab 0x13ba604c0ab19cd 0x472606c17d06b6))) (q (q (w 0x12445f04c0f878e 0x27641164be18bc6 0x30461708a4093b3 0x305619b85150f79) (w 0x32a253ac45514e9 0x12444734c1985aa 0x30861cf84c0983b 0x1224611c4670981)) (q (w 0x30de0758b0e9867 0x166c16e885315e9 0x100423f880c90a7 0x2c405384610c06) (w 0x2bba406c6c5015a 0x2062577c5e30276 0x10b240cc43301b6 0x117c60a4c3d894a)))) (q (q (q (w 0x2a40578602982b 0x31262cd8886988f 0x225c15e81551291 0x100464b841a9897) (w 0x1f660a087d898a3 0x107a62cc5df15b1 0x14ec3f34c678b06 0x29c2fd4c7799d6)) (q (w 0x132466d8a8098f3 0x223644687ec9503 0x1a9a3f0c7e1081d 0x117425c4c7d86a2) (w 0x153264ac3d71923 0x84208454d86c6 0x327611381a08043 0x10825e7c227179d))) (q (q (w 0x9345814cad88f2 0x13401780f89963 0x2d6e0538b5a9967 0x22ba65bc06114e1) (w 0x122421448af86c6 0xbf40fb8c428913 0x131a621c4c909da 0x30cc1c544c788d6)) (q (w 0xc8a465c8cb098e 0x21fa619c1e103b2 0x335425a487f809a 0x330615a8b5e997f) (w 0x20c43aa80a7015a 0x9c2661c24d04e6 0xe3c1a446618cc2 0x116c1e984b8998b))))) (q (q (q (q (w 0x331e47084c287a7 0x4ec465c42f1195 0x2b22666c5eb1993 0x94c5af4ac986ca) (w 0x16e114805a99a3 0x335617082e312c9 0x10b266bc2210ae5 0x1342fe4ce381d6)) (q (w 0x10c1b34ce780ae 0x1944164481b9036 0x2b62674c27304e2 0xb7466a4cef8bc2) (w 0xeee1dd87be99ab 0x265a3dfc2dd0b91 0x1a5c55f4cf18a1e 0x2a364948a8c99ef))) (q (q (w 0x24520d6c23f0359 0x94c15549158922 0x154425089e499f3 0x154600c815c8943) (w 0x153243dc33710f5 0x29f42e5454d89fe 0x171c1d7837294fb 0xd8267ec47d079e)) (q (w 0x33fe1b9837b0052 0x11f4681c3cf0965 0x16cc04087e69a0b 0x166c3dc87cf0542) (w 0x2576057895c8103 0x3426224809f1699 0x2a7a686c3650855 0x4940404a9f824a)))) (q (q (q (w 0x343e073827c8103 0x254a68ac5050af1 0x76c26e49538216 0x20604084b49a2f) (w 0x34a43ea82bb05c9 0x166c2e587e703f6 0xc8268cc6a70d1e 0xc8268eccbd1382)) (q (w 0x48c5744d1f83ae 0x26fe18089be95d3 0x29fa51fc5e1147d 0x339c3554a7f83ae) (w 0x2a042fe8bb49a43 0x348e02f8128976b 0x20ca5ccc5351731 0x25e626489790c12))) (q (q (w 0x2de263cc0ad18f1 0x161c3084b79874e 0x1e12308c4210836 0xf4c3ea4d25802e) (w 0x1e6c00b878e9a4f 0x63e1b2818e8f37 0x9e21b2cd0f0019 0x14043974d2d85f2)) (q (w 0x34be00b87208a03 0x2e2439b4d318e3e 0x34de3738b729a67 0x15941d98441105d) (w 0xc742e585c903e2 0x1f3c2cd8a990732 0x28645d64d3b8572 0x166c67888cd0a7a)))))) (q (q (q (q (q (w 0x34f63e7874499e3 0xc7c2dd81ef148d 0x291e5658a0b0646 0x1de2db82a100ed) (w 0x20b269fc5851055 0x1f3c2da85c10732 0x166c2db84410b36 0x17063f787b90766)) (q (w 0x1df2416c58b1741 0xbf25d0c77718b2 0xc7a485c90b1626 0x11544f44b1381e2) (w 0x27a65e184b5096e 0xb2613882c904e5 0x31660268c470c95 0x23762c088dd0bad))) (q (q (w 0x5826a5c48907d5 0x72430188410676 0x5862a088bd0cc6 0xaec18e81d90b69) (w 0x94c5fe86548677 0x25fc23f8161082a 0x33641ab87b90122 0x1edc2008160882b)) (q (w 0x105417085c512ee 0xdca0b0c35719b2 0xee41d5851d0682 0xe4c5a544158d4e) (w 0x17f24bfc1c91082 0x1f5420a83ab12fa 0x108420d84010806 0x197c5e086e70fce)))) (q (q (q (w 0x1f9a20ac6630cca 0x129a4bec7b903f6 0x124c65d44a78bc2 0x4e609c84969697) (w 0x122224bc14117c1 0x17ac47a4489885e 0x2f861a88cac91eb 0x2a923f0c33d0fc1)) (q (w 0x2c43ae4aa580e6 0x18a437b475d8e56 0x18a615c8335081a 0x16324f0c5df13c1) (w 0x2d5c53e4bfd9882 0x20c25abcd430de6 0x310615e8c4f03be 0x1afc1a284611081))) (q (q (w 0x11042db46bf8ce6 0x5c3c34cad8b3a 0x32aa6a1c7931977 0x13429c4cab87ae) (w 0x75426c4d4d92be 0x2efe5df87729a9f 0x32502ca050341 0xa841384d5181be)) (q (w 0x124457342a38546 0x124c61088c895cf 0x5c2c887889843 0xeb45c74d558f2a) (w 0xeac1d487e6971f 0x355e2c887428757 0x7ec2774d5d8e6e 0x33141bb4d6183e6))))) (q (q (q (q (w 0x12346114d6386f2 0x113e2278424891b 0x11ec3f5c4e70fd5 0x2c2a611c0c51642) (w 0x944424b0b9516 0x28c62f08a30910b 0x29e64fd834f14f1 0x359621980d51201)) (q (w 0x359e22b845f1389 0x324253bc21d14ed 0x11e423a83831272 0x309c6274c919932) (w 0x11ec4be4c998a36 0x12cc04785709ad3 0x339c4798378811f 0x151c37586ed0cf2))) (q (q (w 0x1bb625285ce8a8f 0x106a479c1251281 0x28641bd4d6b9a72 0xd4450b4a198672) (w 0x35b66238662942f 0x34da6b7c62d0b65 0xf3c25b4d378cca 0x244e48986069ae3)) (q (w 0x1b9c1c1851d1871 0x35d66198c4e9ae7 0x1de2cd80771081 0x694257808907cd) (w 0xd84018803301f2 0x1bc435086b314fa 0xe9c35386ab0ce6 0x1844c88c750bfe)))) (q (q (q (w 0x226504859b067a 0x175a1f3c5e313ed 0x3452359c42d09e6 0x291c25c49f78a4e) (w 0xde46738bea948f 0x345649083e108ba 0x35de0f681f109dd 0x117425983930b65)) (q (w 0x35ee16d86009af3 0x35f62d182e119f1 0x206a66bc51719ad 0x308c58e44a7894e) (w 0x308e29285789037 0x29e26bfc4770689 0x35ca53cc2dd02e6 0x1ae42da4d8198ea))) (q (q (w 0x276235cc3d90a2a 0x27662b5857103b2 0x303e06d8c0f170d 0x1fa01ec3c70079) (w 0x24c1d183f7077a 0x1fe03c8065012e 0x23021dec16b1409 0x1cc21e3c731051e)) (q (w 0x2dac3ca486d90da 0x21861ca88609183 0x1722233c46715b5 0x281616e81731a7e) (w 0x264a56dc0f30345 0x152c688482d905a 0x207e2f2881e9a23 0x3fc080806d0529)))))))) (q (q (q (q (q (q (q (w 0x24416d89429a7f 0x192c323861f016e 0x262230fc01902b6 0x164465d464b90d6) (w 0x250e1f08baa90d7 0x33425d5c0df1a19 0x157c2bb4cbb84aa 0x65610181948abf)) (q (w 0x2f4060852f15b5 0x5cc41c89cd05c2 0x1ee46bc8b248aef 0x7f256dc59b1882) (w 0x7d42a081790f86 0x5c3c54cd185c6 0xad44d64d0d8b22 0x330e0a78cc2935b))) (q (q (w 0x1042446c4511119 0x1b4622885b10da2 0x1f2c13981f30ce9 0xa043984675849a) (w 0x302e1288c0a8503 0x1cc26c1c0b10f1d 0x5c3c448fb91f6 0x25b64b687309b0b)) (q (w 0x3646a482430655 0x24ba121c28905f2 0x326c3ea4cf599ea 0x59e0b3824a9a93) (w 0x1f3a6c3c45b0e6d 0x1e42317c7b90c5e 0x2f2c3c84d259a4a 0x362e05887829b13)))) (q (q (q (w 0x67612d819d0e3d 0x1ce25b0cb610af5 0x117462a4d8d916a 0x31960568c6498ab) (w 0x1e2a6c7c0a7135d 0xefc1fb4d918162 0xfde6c88728877f 0x244a245c48b0ba5)) (q (w 0x2012489c0ad014e 0x1b444914d9194c6 0xe8c1df46d1829e 0xefe44e87d48747) (w 0x12fa44ec2bb0cc9 0x352e24980eb1a96 0x2b3e39e8acf0e69 0x2f6a6c9c0b10ee5))) (q (q (w 0x223444f4a07940e 0xf3c4898382911b 0x12d425b8bc308aa 0xae0158730913f) (w 0x1c7241ac50f1069 0x32cc45d49139b26 0x22041a884149b27 0x3656058802a882b)) (q (w 0x6124b0c47512c1 0xd6421041858a1e 0x111405b4d978192 0x366e0f681569b33) (w 0x85406480190c05 0x9cc5ca8263183e 0x35226cec24d1072 0xbc4aa4d49912e))))) (q (q (q (q (w 0xb7457e884312ab 0x9c44aa826e9b3f 0x32ec13a4955849a 0x155456e4da184e2) (w 0x35466a8842895bb 0x98c660c2bd1981 0x354406a84289b47 0x275c5fb88349aa3)) (q (w 0x261425b48358a1e 0x2540f28074930b 0x16843eb4075812e 0x2a8445c88d0812b) (w 0xf8c38741e5867a 0x22e623a8c608e1f 0x9c46d085170b49 0xd1629d83449b4b))) (q (q (w 0x9ca6d3c13b1841 0x197a6d1c24d1b46 0x9cc0b589a39346 0x23c26d4c24d018a) (w 0x135c2da48f18ce6 0x1d546d444d7857a 0x1d544d14da9849a 0x1c4c22749a3849a)) (q (w 0xe14238444f884a 0x5cc64e43858712 0x11c616b8d7a8713 0x1c4e2878515157d) (w 0x1cc2570c0db15c1 0x280c66945998b32 0x5e40be8d6c9407 0xcc411c832c993b)))) (q (q (q (w 0x334e5ed8c488473 0x32d424082e30d7d 0x2ef43f387ef1822 0x27042b846bf8b36) (w 0x1a944204bbd8a7a 0x166c22d897f16a6 0x32f2352c47d08ee 0x167c6054d759aea)) (q (w 0xfbe1f7881e9817 0x348240fc4a514c1 0x11e46b84a6196fa 0x1ff609887fc9a43) (w 0x135a6b8c4550969 0x18ec0974d7b8b16 0x14f44dd85709b57 0x93c4db8d8e9b5b))) (q (q (w 0x36be2cd8897056a 0x2c825c6c5e71719 0xa3c3984b2186ae 0x2a640ea8948851f) (w 0x252615b8c330646 0x36c643083d906f5 0x1cc26d9c3bb092d 0xb1c398415f82be)) (q (w 0xb361668730858f 0x1cc2132c2650e61 0xa3439845978b2e 0x58e0b18730851b) (w 0x1cc2141c2830e61 0x5943984285850a 0xa7612d829c82cb 0xa5a14cc25b0531)))))) (q (q (q (q (q (w 0x96c14a429784b6 0x23a64748730852b 0x1cc248ec91d0e61 0x27f439842cb8596) (w 0x83e107873093fb 0x1cc247fc8ff0e61 0x327c39848d991b2 0xf061e08730993f)) (q (w 0x1cc20c1c25b0305 0x96c271475b8eb6 0x159e2b3873089c7 0x1cc2309c6130e61) (w 0x23d43984b35966a 0x92e125873091eb 0x34fa3aec25b0eb9 0x59c398425b84b6))) (q (q (w 0x7960f2873082cf 0x1f5a398c229034d 0x166c2e487b90766 0xeac5c783789a7f) (w 0x5a428484de9b6b 0x514286857106f2 0x23dc1f281a5066a 0x8a402f88d50e62)) (q (w 0xde2284c1970ac2 0x14ba398c1a5119e 0xe7426f452f85c2 0x32821cec5250afe) (w 0x15b464b82a11376 0x1f9c3f78c4f17be 0x612292c59b196a 0x30e431687d50686)))) (q (q (q (w 0xacc44e41858a1e 0x15fe142827a8687 0x1b743018a5d0a39 0x22f43008663192e) (w 0x139c0be825312fe 0x1fbc2a0827504e2 0x2fb244ec7b912d6 0x233e3e78c4f195a)) (q (w 0x219e58e88670841 0x2d5435f48f78b8a 0x9bc2c489868d7f 0x29760ec8d4e930f) (w 0x173a58ecb250fdd 0x7646274ca18936 0x353e0a382bd0342 0x3c42fe8bc30d55))) (q (q (w 0x7fc5c04bc3815a 0x2f2c2c88ba91703 0x2d2c3b74db78826 0x36e63c687a30f32) (w 0x1cec5c085910ec5 0x36dc3a14b819b72 0x228438d4db79702 0x34cc0ff84690e92)) (q (w 0x73c1784749880e 0x1c8c3848289046e 0x3ac0d2806100be 0x1e443b3874d1222) (w 0xcaa0e7c0170e92 0xa1c178823b0b5e 0x1e443b3891101d6 0x1db457f8700846f))))) (q (q (q (q (w 0x24441978247048a 0x8dc0ff85e9058a 0x36dc3a18017039e 0x1c0c09c8b86839f) (w 0x15c41e683e50986 0x1f401141ff8efa 0x11bc5c3800d0696 0x287c01d81a9035e)) (q (w 0x42c2c7827f04f6 0x46c08e81d1021a 0x2efc0d6849301d6 0x6c42af88268047) (w 0x1d8413f827b1126 0x6b4011852b032e 0x3ac24985bf03fe 0x72a011c761177e))) (q (q (w 0x4e45c384bf0866 0x15c41e683e50e06 0x124c011862b0efa 0x2efc0758c9f0eee) (w 0x8e3b084070e86 0x327c01181350c39 0x101c5df80eb0eee 0x303c6a540238ec2)) (q (w 0x1c0c09a88190866 0x694030805f0e3a 0x1ddc24980230e96 0x1d842038743177e) (w 0x7cc0fd8db7039e 0x7ac16f82e303de 0x165c015402385aa 0x17f431e812e8077)))) (q (q (q (w 0x9cc54687f480fb 0x261a085c58b07fe 0x51c6a3410d82e6 0x125c1cf87d88237) (w 0x179c11c41398922 0x6b61cc851c8353 0x6c615c85b71532 0x1c420e5c9c70fa9)) (q (w 0x36b46bf41cf8fae 0x8e416888c683ff 0x11c433b42378bce 0x2cc4aa88310473) (w 0xae43148b2e858b 0x7dc0fd883885a3 0x167c287867a85e3 0xcbe2db83cb0b76))) (q (q (w 0xd2e10b82f10ae1 0x9d401882550199 0x189c0b9810d1056 0x43616e865f1336) (w 0x87c64d814f0359 0x4ec47a41ad838e 0x4ae10b812a8277 0x1f221cfc0411715)) (q (w 0x3145d2884f0fd6 0x130e056849788f6 0x106a2afcd791a31 0x11e429b835d1146) (w 0x18a622a86788bd3 0x105233bcd75063d 0x314172467b8b36 0x2d5c2008691083a))))))) (q (q (q (q (q (w 0xa430342e5905e 0x7644f981ca8d23 0xfc4191845d08aa 0xae43e78a99024a) (w 0x11dc6b841cb8b36 0x1c2617885c883b3 0x88c13181df0ad9 0x18b45244749856e)) (q (w 0xc1c52f474b8faa 0x1d360e985170446 0x1f2a3e4c2df1aa5 0x75441847d985aa) (w 0x209e1d48d728fd7 0x15aa451c3e10ad5 0x10cc55448c787a2 0x2446058895491eb))) (q (q (w 0x14d46d68bb31995 0xcdc1eb837292ab 0x287e68f831e930f 0x3dc3018c051735) (w 0x32ac1bd83ff0022 0x1a0c19b83d7172e 0x1a94420835b03c2 0x11dc23e845b16a6)) (q (w 0x7b466546a58b36 0x15043f74a499376 0x2a3665e866314bf 0x2592073c0e70859) (w 0x304151827502ee 0x20e401787ca82ef 0x9341e582c492cb 0x86467542c58572)))) (q (q (q (w 0x1b9c1e7851d0966 0x190c32686010ce6 0xc2c43d86f702b6 0x2d4c2c1859d0b3e) (w 0x147605982b9099a 0x1474554c5850795 0x27aa28ec2b916a6 0x33fc1ff80290166)) (q (w 0xcdc43d8987124e 0x112c597487b87c2 0x112e22d82b90dee 0x284c1fd8bdf0309) (w 0x616287859b10a2 0x183465c8a6f00c5 0x2ac60485fb0d56 0x14444b980b10c1b))) (q (q (w 0x14461f083730052 0x11641b980290c19 0x18361f08973124e 0x345a4f5ccb91a05) (w 0x9843f04aff83c2 0x4c1b08aa296af 0x193434f8c630002 0x136c1fe83830cf2)) (q (w 0xe9c55143618b0e 0x11bc40443a786f6 0x136e2348d3288df 0x136c0cecbd90339) (w 0x202639684db8b22 0x2a8e146816304c9 0x934002809b1565 0x2ace20188ec800b))))) (q (q (q (q (w 0x1fa585cb0b04da 0xb8c384407f8262 0x1ec409285748e13 0x2e2e3be87290f42) (w 0x32d464282df1781 0x214429a8aed11de 0x271467b4ba58b36 0x12041d84c058d56)) (q (w 0x35ba1d8c3ab0a7e 0x10345054c0f9426 0xdcc008869098c7 0xa45cd469186f6) (w 0x2e6e1bd83730022 0x17da65cc2dd1a75 0x148a05ec0bd0182 0x1d8a291c2e31882))) (q (q (w 0x361c3a14a7394e6 0x13dc2a784fa99ef 0x340e2998bd28a9f 0x2e863bb84911741) (w 0x345e38280170e0d 0x293268cc0311289 0xe0c33b83431376 0x49c45381d90d4e)) (q (w 0x10c457046778b36 0x1cba526c28f114f 0x10cc57041c38386 0x347e39c828f0e76) (w 0x2b820b2c1650e5d 0x361c69e4d47851e 0x352e14788e9055e 0x5cc33386bb0a89)))) (q (q (q (w 0x17242b081a30462 0x99416a85ed028a 0x3414157832b0666 0x12a418886190f9e) (w 0x262c2cd82110b52 0x1bc04187451b0e 0x10c46a58045051e 0x18ba041c72f1a8e)) (q (w 0x16a41478cf7125a 0x3ec04180390e8a 0x4cc1088d470862 0xd3c06a892c8107) (w 0xf84431800d0966 0x1aee1e3874081f7 0x114032806901f6 0x1aec11486fe81f7))) (q (w 0x33da07dc13301f6 0x20c2d480fb0b32 0x20e68f87390e5e 0x167c0ef8d3516bd) (w 0xabc6c385b70b76 0x51404c8a4d0496 0x133 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,30830006724629745713348627),(3,220453289377796),(10,31133049948863736154619920),(11,712789),(14,1013428675763691673),(16,990910679572848773),(17,572025328839942191),(21,8412152194057900466201),(22,9372026980913873535142),(26,79169199546393),(29,436896446344929305),(30,15436669071),(31,999917878961823879),(33,1148550411634647175),(36,62127104729095),(42,454889953395154949),(45,508929300431577105),(56,7584096261),(57,118761685901462),(58,62871669612198455084646532),(59,38388006873149258003284014),(62,29016581002621219397222404),(63,8855446058464407855239),(64,38388006895683750760710169),(65,3914921047604439850727184066314289),(68,2576175538527270028821526403686425),(69,77077876473537962840424601),(70,10805051408),(71,77076031272140709898616880),(72,47832917008403),(74,38387933104204405648506956),(76,2397592832253772195321464606191051622725247013),(78,2028401911310838193864330094723078),(80,155037179535383),(82,118209782169747),(92,247720521641435143),(94,1751930493294796804),(95,572024230469156911),(101,1085495069048692902),(103,2751774725),(113,572019282331172911),(114,123709555400851),(115,999917328065290387),(130,7969822202790015082632),(133,2089330851418863430236513182613508),(134,1416249785051858071799064795492179242675150872),(135,119859586490514),(136,9445872500154771898583),(141,490921499461754888),(149,508963388110790697),(150,53332488495121),(156,77077323008161509956657305),(157,1085491218207932468),(159,9408924968811555397777),(171,2069055869756940962659333069717544),(175,95119098552372),(176,38388006958739093010702380),(177,92919806599220),(178,125905154768936),(179,7121289984299857125428),(187,158475065629483205501621837831),(189,3136207730449156767750),(193,1008889885857849397),(194,4686036006804833083457),(198,127005875363990),(199,1044962121572868231),(202,1035932929870848134),(206,14228324405),(207,237713202851774116047855476780),(212,9335137974922853679264),(213,123710025187532),(214,110016861775403971802210345),(216,901258132033129809411611992108),(225,8560118009300698333224),(228,6241755206),(229,4686035998006323879961),(231,21103969142101850619400032097747345452),(236,572025878663094304),(238,88255274414892394825711620),(241,980482665629869768148489871384),(242,6788964831207721967668),(243,77078319244940828349309135),(244,9445746381770670342309),(250,30239925592079),(252,563000536124137532),(255,21104030036377521703014940302641840186),(256,1044962119425335471),(258,2361467000100808409132),(259,72240106916522971331068040),(260,1139516821416157327),(261,9445881515601102094542),(262,131957436235919),(263,1153027619828146228),(266,1819489987813892140),(269,1576329145255452749),(271,68723436593188),(277,62129789476881),(283,1139543209829400736),(284,247607655226182268162763169796),(288,1787959290313760772),(289,8892199941622461628569),(293,869298093182623796),(299,508942495712141344),(300,69827377356839),(301,534848132125961283850170671157),(306,103366442385460),(320,106115288719412),(321,101717107875892),(322,101717107744820),(326,106115288604724),(327,106115288473652),(328,101716168220724),(329,1153027620096778393),(330,864792845495894069),(331,864792845495762997),(332,833265997897203765),(334,864792844556238901),(337,33539064520726),(339,1819489987679658030),(340,29319956398883712532529156),(353,572024230469533743),(354,20771215902906637951035321897233743896),(355,106115557187636),(356,88859811125191751070040070),(357,139100905914420),(358,106115557072948),(359,51132458631176),(360,70126146709437536547643445),(361,279801652587444636142385905670),(370,11601918239147480104742537701976965884848447537177),(372,391858251249393671),(374,106115690905654),(375,311980235037594164794558038020),(376,61026586763311),(377,12953575596),(378,140200686117036),(379,71335183677954199131553924),(382,60480052568134),(383,69825297276990),(385,12819292332),(387,17114325164),(389,563000534983155748),(391,140203236507823),(397,123616428434603792144596998),(407,20771479574223626224264158461368246276),(413,563017027993190445),(417,1842040971433844782),(418,314474553079813667132507897902),(419,123314603001751481291939888),(421,4169324478868675223593),(422,508967235126427693),(431,463922444504342535),(432,16949705682579025691499415636292304936),(434,7932928714642998476932),(437,43985162936343),(449,224306412503116),(450,633901470742785173434417152207),(452,4169428067157797052452),(456,279805279438555332391464910852),(461,62129655373872),(462,77380144830940816575168676),(463,109414159147143),(464,9445818464106941358256),(465,1080995317242536077),(467,454910296910757896),(469,69827377635407),(472,4686036001306335371334),(474,1148557008704381135),(475,819738700769837109),(476,69826572378191),(477,1148536666665394383),(478,247725470450524196),(479,2576168111188970573994360398364716),(480,7084117213045512896536),(481,828755250436816912),(483,9408924951215678365748),(484,9445881515601101832366),(485,563000534513369133),(489,563003285440143392),(494,508967237811183693),(499,1148541614736023735),(501,123709689569425),(503,9335137992517187469517),(504,572024227247915055),(507,1080980469002928181),(508,8855450585157538005196),(509,572019282331312175),(514,14351972260597132320786),(522,11602063208965356537582268313438129224910480195628),(540,1044962114592628775),(546,10847144930335655264275),(547,572019281996062807),(549,4612140935321771057205),(551,9445881510103007035607),(561,1000293939306824141793743487026),(563,8892344074954493010124),(564,1139534415212847257),(567,9445872508951267483836),(568,1751935993403334700),(578,118478530806414892184436742),(579,12913288357382778961998),(580,1013430327111753878),(581,1153061707440677054),(582,9445746396066469290144),(586,9445881440274957656089),(587,38386973832958182785490948),(591,140203706245310),(592,1148557009375387855),(595,9408924972111030304961),(606,77380144799411771899838671),(609,38386973832958183658029081),(611,77380144799408472895103136),(613,213861857525859),(619,563017027187785773),(621,139103321989173),(625,1080947480969519157),(628,10805780496),(636,70126220757660545743331415),(638,8523143429417253658646),(640,128108608659496),(644,125901665017873),(648,153825742628470310992836430290368344432644),(654,567014320503649851264486252584),(655,1035923583082487951),(656,37480722248663321169739820),(657,14905541237433698803765),(658,572025879736991852),(663,314455812589526081664652034054),(664,633901471333153050184327233708),(668,224855832338438),(673,9445881505701604622486),(675,2555860942179922658157415312334866),(676,38085258954455229361668140),(678,1085494519158989007),(679,9408884439713376944262),(680,1315106070263595045),(685,508960088904769543),(687,2576175541549400078894363406999606),(691,9445881489758484693044),(695,4169450593401734242312),(698,562985691106377760),(699,4685936895723972141081),(703,855784544783220788),(713,77077876473537963310186646),(715,1876020),(716,1744948),(722,68726725247027),(723,14905541237437054328885),(725,9445746396616225120416),(727,12953329760),(732,4575080794195117875246),(736,38388006963242141405921340),(756,508963389251969103),(763,213856219611140),(764,4685981954812271927321),(765,216055242866692),(766,218254266122244),(767,38487470710809),(768,213858904293420),(769,222652312633348),(770,3318039),(771,224851335888900),(772,3800484196624749502471),(773,27203708975713965157310508),(774,18777313064476030406594896751055011844),(775,1157494381789184064),(776,88859848194340626935234600),(777,8892344059559316553780),(778,463924642387099655),(780,68725651152941),(781,3252501),(782,10201243701),(783,2028456387321843234921523932602392),(784,3350805),(785,77078319199900433626169534),(787,3252503),(788,14499703845221684592716),(789,1157557610485874752),(790,37782363340203724858834988),(791,477900472245833618766617624668),(792,3219739),(795,3350811),(799,3318049),(800,3350817),(802,3219749),(803,3252517),(804,10805780576),(805,28412966872745219692101636),(806,3350821),(807,4648867771589668995111),(809,3252519),(810,563003834994483255),(811,140200014716968),(812,3350823),(813,216057927548972),(814,14646976032994075500562),(815,217707194990636),(816,38083524775852071021019158),(817,222105241501740),(818,224854020571180),(822,14905478154053499658272),(824,3350833),(825,213861052039244),(826,255033179546553311831286497284),(827,4686035998007196393489),(828,216060075294796),(829,1416267479901558014923051031400693934240153644),(831,1015908),(833,33853944789827131569438764),(835,2400521),(838,43985163067417),(840,224855497146386),(841,19647369106213181461676036),(843,3252549),(844,3318085),(846,3187015),(848,3252551),(849,3318087),(850,2576175538527306917812122180821038),(851,222657145061452),(852,14757823148216879308818),(853,217709342736460),(854,218259904036963),(855,224307217989731),(856,222108194734179),(857,77077544396111991228653718),(858,53331011706888),(859,495452588557656105),(860,4612235519709501988897),(862,53330877685777),(863,38388006967750140556378167),(865,47834124582919),(866,3318109),(868,1319623416538112078),(870,123705863905344),(871,3318111),(872,534854476883351220476549963817),(874,454900949786730537),(875,138542827675701),(876,9408979020804318355649),(877,216195324652478471),(879,1787976885586771972),(881,1148557009375387838),(884,38387527302855832113430532),(886,140754603065559),(887,508960088569397265),(890,1153027620096893081),(891,563009333223759925),(892,140754602934465),(893,140754602877121),(894,101709120864280),(900,572024226576769071),(903,1080943082923106385),(904,314473646016437503046470606892),(905,97927603583770077453484102),(907,19647295310230786880356356),(908,38386715538020300755558444),(918,2072628),(920,8781690554583355826184),(931,1015860),(932,4169459592355054501933),(933,309510702373046261654355296300),(934,9408839345436208144429),(935,105015239254048),(936,391835709717291015),(937,34156250045217882449068076),(938,562979093835259945),(939,26391030841351),(940,999917329071923353),(941,1040432130579152948),(942,1134990677303271477),(943,17114603713),(973,139652339761278),(987,56631157776466),(988,69827377741886),(989,7933059319581075726472),(990,563009333223923780),(991,572024230267854903),(992,56631157776406),(993,56628540219439),(994,572019281995808830),(995,27204041017110589860069415),(996,572019281391788079),(997,34088551882774),(998,140202162692249),(999,69827377725500),(1000,10268893316),(1001,1134995625105686592),(1002,3320765255823988736044),(1003,3542202753600629358668),(1004,105007051874326),(1005,1148541614803321025),(1006,123709488038041),(1007,1148519072331514006),(1008,55531511914532),(1009,140200082071702),(1010,833201119059836952),(1011,69827377872990),(1012,15101255833),(1013,270246217769164845),(1014,454896551270432809),(1015,69827377872958),(1016,83569393803297),(1017,2875675),(1018,3172948079714691497988),(1019,106115355779241),(1020,106115288473640),(1021,101715093749800),(1022,972861642219069573),(1023,70126220505421030774784055),(1024,1148541612990840974),(1025,9335137974922451017888),(1026,14905541230836763238432),(1027,101715093667880),(1028,16980385985),(1029,571992890495336480),(1030,1002769818758124531896023425049),(1031,12953510041),(1032,26391030718471),(1033,7822144650911939199040),(1034,56631627382820),(1035,1153060607592603709),(1036,123709488152729),(1037,314467903397433403022699077654),(1038,571992889958408224),(1039,140754602877100),(1040,9445881507353825247385),(1041,572019281996005438),(1042,572019281996062790),(1043,8275532637153315603952261388664876),(1044,100615582834820),(1045,571992890495352870),(1046,47832447131655),(1047,33854018585810625662386222),(1048,32989040255012),(1049,2140029502323630850052),(1050,7969952775290217078844),(1051,572010484829143110),(1052,34088551882790),(1053,4612194980717128228932),(1054,454892702644117542),(1055,2398315446753523138568),(1056,69827377856604),(1057,571992890495377446),(1058,463926291520200745),(1059,1026926273861558336),(1060,8855464076159572877366),(1061,62128917282848),(1062,633898146676441616215547707565),(1063,4685909891719534927897),(1064,563017031214440493),(1065,4686036006802416959543),(1066,83015275585544),(1067,55531511914578),(1068,1736791),(1069,62127776047141),(1070,4169419075903608242180),(1071,1026920776303419446),(1072,68727664648261),(1074,508960088904769561),(1075,70126220505419381507285014),(1076,495452588020785190),(1077,139103522553943),(1078,106115557081140),(1079,68725651431484),(1080,563000536661000252),(1081,55531042111558),(1082,119860794851527),(1083,105559626096665),(1084,69825297104947),(1085,279805280065951821773243260981),(1086,122606351818844),(1087,30238717452295),(1088,314473646348514927369418973228),(1089,30240126844950),(1090,47832446869511),(1091,563017031214735452),(1092,140203706269879),(1093,454892702577008665),(1094,65289853135170858488602665),(1095,454892702174330905),(1096,140203706269883),(1097,8523260544995784310824),(1098,9445746396616157954208),(1099,563017031214342189),(1100,4649007398023202455628),(1101,436884902009708561),(1102,2576175538527306746652243173515286),(1103,37782510954693658648248345),(1104,26391030841369),(1105,62129789829217),(1106,495452589698629654),(1107,968391030826533017),(1108,77380661164111953577377937),(1109,62127104794641),(1110,572024230469492830),(1111,1040455223477985487),(1112,1153061707440644286),(1113,1148541614467588279),(1114,2072663),(1115,436884902144081945),(1116,563003285842878544),(1117,252556090025577527100190015492),(1118,38387490413869084560539692),(1119,55617339782629798798172247),(1120,77078356138419077612617814),(1121,67627347927110),(1122,43985028784153),(1123,62129789829199),(1124,9445746394417134698656),(1125,9445818456958974992544),(1126,563017031214735420),(1127,38388006891180700352495676),(1128,563012082606833700),(1129,118761551593565),(1130,62126970511368),(1131,77380144655277889710121120),(1132,6788964824610383765556),(1133,56631627538470),(1134,9408839381171007447110),(1135,463918595072901142),(1136,121504558719036),(1137,109408319979558),(1138,1148524020201087142),(1139,1013431976379195542),(1140,846777894210412596),(1141,572013783833829431),(1142,56630687973398),(1143,572025879736934494),(1144,30226466282644251840389124),(1145,4612122914325856264217),(1146,1013431976378949785),(1147,574473998380472134501881274390),(1148,1040432681274491015),(1149,9445818439364641030196),(1150,60480052453414),(1151,824254949345116212),(1152,1148541614534877334),(1153,55617339886213690410459230),(1154,4685981960860659458085),(1155,140202632265839),(1156,1148519072331563158),(1157,110621361578704934185582662),(1158,1148524020133732502),(1159,9445746381770670342316),(1160,387356301359243317),(1161,954868684319883317),(1162,77078356133924276428005582),(1163,1153061707238981804),(1164,1764713253186938012756388855562244),(1165,37480722248671019093499948),(1166,140200014716980),(1167,4612194980714644938793),(1168,508960090381361177),(1169,563009333827960868),(1170,3136320334185749331972),(1171,62128917086216),(1172,56631425687559),(1173,4612194980715181908021),(1174,118210788769887),(1175,31131979875570177766735876),(1176,4575067281746565644332),(1177,140202632208495),(1178,119685870012375052243550249),(1179,69825498669118),(1180,1837530776884428881),(1181,175375997321260),(1182,391858250309730311),(1183,4612240023311276949550),(1184,563003285440167968),(1185,563012082338611285),(1186,3173083187703512612868),(1187,4648863265240792809516),(1188,562985691106353184),(1189,1247550429136035916),(1190,4648867771589467684908),(1191,37782953708079925550268453),(1192,4685972947612547407904),(1193,14429937811),(1194,572019281995890735),(1195,279253416822448153),(1196,1004420927289540672),(1197,37480722248671019093557292),(1198,27808430148951558582378502),(1199,15089819488501457166344),(1200,53332421566486),(1201,15089819488502061203481),(1202,34088551882759),(1203,118210453504183),(1204,69825095983126),(1205,34088551653395),(1206,118210453495860),(1207,378315564046663684),(1208,25389656068923175989297158),(1209,53332421550148),(1210,572010485097603104),(1211,51682885427219),(1212,2089338270595290063989420543066116),(1213,140754602877118),(1214,69827377741871),(1215,69827377602630),(1216,140204712845505),(1217,4575211414528975290444),(1218,307038449625372706996845379616),(1219,53332018831430),(1220,3468379745206075965444),(1221,69822679752751),(1222,15089684372816524361732),(1223,571987392802971689),(1224,454910296977645593),(1225,391843407506776071),(1226,21103786592985056144139077716493352964),(1227,508966136890007593),(1228,77380661294669605875671081),(1229,33854018585804027250196524),(1230,1139543209829392537),(1231,4648867771589669011500),(1232,105560699969577),(1233,37781071932996831668412441),(1234,1148557008100139191),(1235,22542136057878),(1236,572019282331623504),(1237,37782916774043436552929324),(1238,68725651234869),(1239,247606143699950350403966746630),(1240,563012082607079492),(1241,2292135137996567806704209902288928),(1242,454896551404675113),(1243,572025879736918076),(1244,1148519072331514009),(1245,69827176046639),(1246,4612194980717128228900),(1247,9408839382819603841104),(1248,69825296998447),(1249,972895723387936791),(1250,33853465129440271045066768),(1251,572024229395554336),(1252,1148550411634647206),(1253,37480832969667857997201452),(1254,463901001746030614),(1255,9408974517205159870566),(1256,68726255132717),(1257,59380406648917),(1258,56631157776435),(1259,563009333827764284),(1260,279807697290302658488111005712),(1261,33852284393686771224117264),(1262,33852284393686771089858576),(1263,53331011772433),(1264,1148550411634614491),(1265,378330957209452548),(1266,1148557009375576286),(1267,140754602934455),(1268,37782510954677715259981856),(1269,53332488609860),(1270,118210252169382),(1271,1148557009375445182),(1272,60480052510807),(1273,572025876515348512),(1274,1004420926618452022),(1275,72846562313399169212326057),(1276,1148550411030372535),(1277,4685936903971114770473),(1278,8322187316),(1279,167681563672652),(1280,59380540940324),(1281,4169324483266855952406),(1282,4685968447310448222249),(1283,30528919139015787901730852),(1284,68726255427661),(1285,68725651284027),(1286,688378080897443154994013593618),(1287,633902376145341804362129260566),(1288,69825297080375),(1289,68726725025851),(1290,2662705),(1291,53332153065480),(1292,68726255362056),(1293,56631426277455),(1294,140754602934335),(1295,35738289020960),(1296,140754602877111),(1297,9445701345220747591734),(1298,55531042119757),(1299,69825297129531),(1300,463918594066292761),(1301,1135029716073300092),(1302,463926293466570784),(1303,15053106167432971141196),(1304,77077913376038258994585776),(1305,59380540940356),(1306,53330877554705),(1307,563017030409134125),(1308,787368252881775604444546121774),(1309,4685981958111276490793),(1310,572024229395554366),(1311,9408924972110560370878),(1312,69826370846779),(1313,141303418986622),(1314,563003286044188704),(1315,309514329667076999896604573728),(1316,572017632728195119),(1317,1819489987478298665),(1319,4685981958108659130390),(1320,8265141262350883684502),(1321,14905478154053365456928),(1322,314465183056012789434441646124),(1323,50583642480708),(1324,1148550411030372524),(1325,508962289739964421),(1326,55531914272813),(1327,572025879065509935),(1328,31133160660866022603169801),(1329,1824027674583752780),(1330,1783495277937418316),(1331,14967038156),(1332,140202162454711),(1333,906210194089666827543604756526),(1334,563012082606932016),(1335,53332622712849),(1336,8191322686629538373640),(1337,9298113876332685008950),(1338,68726725288027),(1339,562985690569449504),(1340,549710667369639997507639894057),(1341,53331616104480),(1342,110621398517234025747955790),(1343,160950945708053964401347338262),(1344,463926291318824992),(1345,68726255534157),(1346,10847149437785720930344),(1347,56631627604047),(1348,463924644199129120),(1349,463906499438460975),(1350,122106193817078851504128044),(1351,2089231806845254059076751080964100),(1352,56631426146372),(1353,311994743623349231121865490508),(1354,1787976884513071108),(1355,631416522428858306711823810598),(1356,563017030878896181),(1357,33853944789819433645621292),(1358,906210194089666827543739220009),(1359,4685909879624235933721),(1360,563012082606972988),(1361,869298093518004276),(1362,8486475169634144428182),(1363,8486515702584237539465),(1364,563017579560869933),(1365,62128917299232),(1366,8486475169636761649286),(1367,62129319985231),(1368,972878685320454276),(1369,56630687481875),(1370,38085295888482371839295534),(1371,495452590638030895),(1372,56630687957060),(1373,4686035998007666155573),(1374,62128917299292),(1375,11953940565911384195142),(1376,37480832969667857997201445),(1377,1842020078028251140),(1378,28413077566733106960080900),(1379,62126970576913),(1380,1040450275608289415),(1381,563000535318634528),(1382,391858252256043033),(1383,8412580057467071143977),(1384,247617327813474943094565208134),(1385,224853684854790),(1386,463918594938707993),(1387,1463717709329129476),(1388,1153061708514517214),(1389,314474552489441285133971152949),(1390,9445881510652964102334),(1391,77380661380287484470304921),(1392,972895729965531289),(1393,1153061708313141438),(1394,4686035998007800373303),(1395,1148541614534877319),(1396,53327991848977),(1397,7121289990348714901657),(1398,572025879736934462),(1399,1148541614803255489),(1400,118207836004499),(1401,1139534415481462938),(1402,571992890830938160),(1403,1153061706366836926),(1404,77379554490087314971697305),(1405,571992890495352854),(1406,571992890495377430),(1407,55529901105197),(1408,508967236401635369),(1409,562985691106394148),(1410,2597141),(1411,972895727750684808),(1412,8486502191785355886726),(1413,2089303610390326816050881071734788),(1414,120411020517526),(1415,140200014823574),(1416,51682885181459),(1417,292768064666279959),(1418,4058747614811174461495),(1419,572019281995948094),(1420,9408663718793965224006),(1421,562985691710398496),(1422,314474552969038610054706028588),(1423,255035295166724126634533765124),(1424,572013783363805209),(1425,1837528577726980174),(1426,38386715538020300621275180),(1427,88859848212345678522023942),(1428,4169428084752600719385),(1429,140202833797313),(1430,224855832567814),(1431,563003285440069692),(1432,2535603286540910613948541442342918),(1433,1071984270166900942),(1434,1040435979809529908),(1435,563017029805056045),(1436,67707742059747068282609814),(1437,33853944789819433645621285),(1438,378315564382208004),(1439,563000534983090213),(1440,391858251249369095),(1441,79171347292193),(1442,563012082607071317),(1443,140754602876991),(1444,1148550411634352311),(1445,123709488275639),(1446,27204004159657838140555282),(1447,69520835582720337681768598),(1448,77379554359468630516039833),(1449,563017030140862524),(1450,572025879535558743),(1451,454914145604050997),(1452,1013431976379195590),(1453,218256615088134),(1454,216195324652363781),(1455,17531453724441157293981700),(1456,633898146676459607517467230240),(1457,436884902009765913),(1458,7969862727490080022661),(1459,9194569796),(1460,59928753053704),(1461,1148557009375518910),(1462,1837521980522930254),(1463,463926290647785513),(1464,37782363308648837968609284),(1465,13429734148748914237484),(1466,463893304023654407),(1467,1148557009174143191),(1468,56630687965263),(1469,563012083211083824),(1470,56630687506451),(1471,33539064520742),(1472,4575224923128834031670),(1473,60480052543575),(1474,60480052568151),(1475,139103322218702),(1476,1753173),(1477,623994323614014656020375576624),(1478,1139543211641413805),(1479,69827377619015),(1480,4649011904371877331020),(1481,59380540940373),(1482,47832447107091),(1483,563017029335531597),(1484,572019281995743270),(1485,360325357074841618),(1486,572019281593229374),(1487,1148545463832207567),(1488,77077544364574144218267712),(1489,14315123789751604518916),(1490,4686036006804967317569),(1491,8301994206005149507720),(1492,117661972742198),(1493,1040450275608043655),(1494,314474552415622775944287592494),(1495,1148541614467629206),(1496,53332421533776),(1497,62127776063527),(1498,2535556246633323030260554022305796),(1499,307043285955912527111399260236),(1500,1148557008301646014),(1501,84023517582450822507331602),(1502,572019281391910959),(1503,117661972824128),(1504,38386900045993434027507756),(1505,1967626491485306554723745220673542),(1506,139102583783488),(1507,30829305680793252013326340),(1508,69825901322327),(1509,139103254085719),(1510,1134986279256858705),(1511,4612194960923569856553),(1512,17531416839961858464342022),(1513,62129789739056),(1514,572017632325853246),(1515,495452587550908438),(1516,14227513369),(1517,3542193746401240399948),(1518,3542193743102302847003),(1519,572024230469533775),(1520,53332153065494),(1521,69824827506767),(1522,51133398310982),(1523,802222928558244474498673328177),(1524,234200376306352132),(1525,1783478785128718412),(1526,4021822604766240997454),(1527,4612194985665198825513),(1528,391847256133115929),(1529,572025878663061566),(1530,117661570228361),(1531,65289853135170859092639781),(1532,454892702644117512),(1533,968375087236694169),(1534,302088200883787143912926838834),(1535,463904850171043881),(1536,463901001410486280),(1537,28715308972093318854197292),(1538,2271877492634384626566694634569744),(1539,3210048751038498021398),(1540,218258762801158),(1541,4612127419023585878035),(1542,60480052191239),(1543,309521886043722883689515171884),(1544,69826370822199),(1545,972878685320454291),(1546,68727060734029),(1547,65289927187904618030112904),(1548,7047219239441146486809),(1549,572008833883758630),(1550,1148541614467752086),(1551,454899300049502253),(1552,9445746394417134674080),(1553,72846562326921515114274992),(1554,1315079681447624741),(1555,55531914371117),(1556,968375085693083784),(1557,968378385838825638),(1558,1842007985816510510),(1559,463926292661051433),(1560,25993934493259411985842180),(1561,59927746158624),(1562,436884902143983641),(1563,140202162446502),(1564,68726725238869),(1565,7932955736791659626649),(1566,140202162569366),(1567,26391030824985),(1568,572025875844210733),(1569,311994743623349224523654709292),(1570,126457663250599),(1571,222656809082886),(1572,572025879736918108),(1573,563012082606710829),(1574,4612194981816908029993),(1575,69827377856572),(1576,563009333156831302),(1577,4686036006804967137335),(1578,314474553005990655443782287404),(1579,572019281593335895),(1580,161084157927433),(1581,118761550749765),(1582,2089231806845364757556692634509316),(1583,255033179546553315131432206361),(1584,563003286044237904),(1585,562996687296536635),(1586,3320765255823653019654),(1587,67625804152854),(1588,34088820334630),(1589,572024229798355023),(1590,30226244885681618611650564),(1591,14942326625993236824068),(1592,309515537338333352333466976260),(1593,68725584339012),(1594,68726255476821),(1595,572025879736737840),(1596,216057591832582),(1597,454917444138770437),(1598,1824007332947394631),(1599,463926292795170823),(1600,53331481591816),(1601,2271751207637107473953484406128649),(1602,69826370871355),(1603,1824010629938421776),(1604,563017030879060045),(1605,572019280452378672),(1606,43985028849689),(1607,283753167957860360),(1608,15053106176229332672544),(1609,508942496182009897),(1610,68725986926624),(1611,68726725271643),(1612,572025878931587117),(1613,68726724976693),(1614,31132976062808249782820889),(1615,855784545856962612),(1616,1153061708313092311),(1617,508942496182009901),(1618,563012080190865453),(1619,62129789599789),(1620,4612122903329531928601),(1621,53332018831392),(1622,68725852823612),(1623,30829748429675369062522886),(1624,562985691240636452),(1625,21442624430087),(1626,563017031214809165),(1627,8191322686630142410777),(1628,4686036000755102965813),(1629,2029371555881054167044),(1630,1819524072808636460),(1631,123314012683421475182051360),(1632,309503447969474753250602401796),(1633,37782658352987170354176022),(1634,11953940565911451246596),(1635,633893310382759229058416877628),(1636,9445818456958974992577),(1637,67627347927078),(1638,1085491219684565185),(1639,4575080794195117850668),(1640,572013781216280623),(1641,2576175538829464567721237097857100),(1642,4685756755037546512428),(1643,563012081197359145),(1644,56630687752199),(1645,56631426015279),(1646,77078319199900433156407486),(1647,2398355985748178935849),(1648,508950742452011053),(1649,122060220711095),(1650,105014568083509),(1651,218254735982601),(1652,118478493705750165850341382),(1653,62128782958640),(1654,319784162456428548),(1655,1148550411634589889),(1656,2576175538829833525123458406031401),(1657,140204712927415),(1658,255036504203215198506912636946),(1659,138552692973661),(1660,4501284810151336271898),(1661,14499388562457818710020),(1662,572024229395554372),(1663,12027736550504988786756),(1664,123616465476733266517180420),(1665,131399223615536),(1666,69825498677327),(1667,91269532467254),(1668,3505268729757827711052),(1669,441403896880578610),(1670,139104327958615),(1671,968375087236694163),(1672,9408924972110761935031),(1673,1148550411634614455),(1674,2535581004225293697815950764744722),(1675,117661972430864),(1676,3173159765939943784452),(1677,68725584339004),(1678,122106193677446371126640672),(1679,869278847165186100),(1680,53332153065504),(1681,10625612839375056601097),(1682,123159665344608),(1683,2535541388028047405901083754987552),(1684,69825297096763),(1685,722987208006830026910370938884),(1686,106115221610662),(1687,117657945415704),(1688,117661972496408),(1689,1753300),(1690,3221561349),(1691,33853944789815585354924076),(1692,62129655373895),(1693,4686036000755103023157),(1694,139646366089276),(1695,38388006891177951707627582),(1696,869295344940425366),(1697,125358688600164),(1698,15053115172981817532478),(1700,2535603291982183741980529763196974),(1701,5152256984240497406077846720094260),(1702,1842018980529963033),(1703,4686035973815725793318),(1704,999917878961709188),(1706,139103657705574),(1707,1745020),(1708,77380586962747861326274601),(1709,3689794720588882346055),(1710,1015892),(1711,7969862735186661417110),(1712,56629546967087),(1713,11953940565910712549380),(1714,1148541614467260563),(1715,309518863286488021993932832784),(1716,572025878663061551),(1717,4169450601101000327247),(1718,3136207726600731697158),(1720,563003286044237856),(1721,1010196855121254340687550840876),(1723,56629546852399),(1724,563017030140936269),(1725,563017029201076269),(1726,571990141984759834),(1728,1010196855121213808290904506412),(1729,1144030862040801305),(1730,126458065109079),(1731,116556621946973),(1732,139103255052384),(1733,963886874261626905),(1734,2072790),(1735,247606143699950350403966803974),(1736,314470925711986937148620578848),(1737,16948752297899146146178560586592354308),(1738,8412152194060115058713),(1739,51682885427207),(1740,5963711797206095146526713565085700),(1741,16949705685048860366105256507327447079),(1742,30528586971505176942649382),(1743,38386567995586860485615640),(1744,2287643987311497232388),(1745,309501634506904309066553769988),(1746,309519165370229344977742381060),(1747,9445746394417134674113),(1748,37782141857665005685907481),(1749,1765463834782605328),(1750,572024230469304367),(1751,314474553079579449162203340806),(1752,563017031214538760),(1753,77077323008161510090875033),(1754,69827377618952),(1756,9297717512285738139702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2703233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1c252830f0b25 0x21b42cc82f31a96 0x4cc14788e9059a 0x129469e40fb81b6) (w 0x36c125842d055e 0x1bc2cc80391b0e 0x264006403981f6 0x51407d803900ca)) (q (w 0x1ce404181a7034a 0xe639780451a3e 0x1ce401c896d0e65 0x19616681668073) (w 0x30a2037c3e10e1d 0xa3c01c80838266 0x175a01cc7470e72 0x108c4368327040e))) (q (q (w 0x1ac5b28aa305ea 0x37c006806502c6 0x1962b3828f01aa 0x10b42ab855906d1) (w 0x21b419284a50bae 0x6cc17a832a8133 0x19c04c826502be 0x159c147806501fa)) (q (w 0x47c03784b880cb 0x361c0328099827a 0x1962cc872d0e86 0x1942f0828f15bd) (w 0x19639c80391a3e 0x21bc3d688570f1d 0xabc57540d58f9e 0x37e6c3828f01aa)))) (q (q (q (w 0x1664123824b02be 0xb3406f40fb8b2e 0x1664123859701f6 0xe468f80650e86) (w 0x1cb467b40df8e5a 0xb1c14940fb8b32 0x12a439685ed0fee 0xa3c04c833282cf)) (q (w 0x2641578d3c8133 0x12a42f680fb02ce 0x19406f872d0e86 0x23fa01ccd1f0072) (w 0x226425a406581c2 0x216401c40999956 0x166469940398b32 0x19e033872e81bf))) (q (q (w 0xb4a07dc1bf0e5d 0x220c1e88cc5082e 0x17dc660834b0d2a 0x264c0a6814f1232) (w 0xad42008403049a 0x36c463e837682cf 0x25bc33180590036 0x25c415a8167077a)) (q (w 0x264c2c184030802 0x1a9a0b3c24d0eaa 0xd441ec858d0b3a 0xddc1bd88d10d5e) (w 0x164067801b02e6 0x1a9c1ec8a9c80b3 0x6fe2cd859d0b5a 0x143c4438c97140d))))) (q (q (q (q (w 0xeb40df858d0d5e 0x2a544bb841f11da 0x199437980590bfa 0x20c410f865f0cc6) (w 0x9343aa8993077a 0x166c49f8a6a80b3 0x1ab437981990b1a 0x246432f8665172a)) (q (w 0x6fe0a7814d049a 0x262428a84411ab5 0x167c64d86550b6e 0x81e1268993056a) (w 0x5ac10b836f0349 0xd5c10381bf0696 0x5340b3824d0eaa 0x129467741bf829e))) (q (q (w 0x92e204894e840f 0x13dc1a78169180d 0xa3e2a580c509ea 0xe82149cd9b1071) (w 0x30ea163c5d10e9e 0xa8452042cd8512 0x10245ab86d485a7 0x2422179cd59067a)) (q (w 0x199217ac0e1050a 0xc7c19182d9043a 0x36ca192c81d185a 0xecc4cd43278866) (w 0x161443c87bf078f 0x105e01180be8813 0x172461a83930129 0x7cc10c83fb1766)))) (q (q (q (w 0x108e1d6803317a2 0x2cf227ac5151351 0x15664b285578032 0x24743f845678f96) (w 0x1aee48e87148ba3 0x47464f807b0a3d 0xd46838499061a 0x1aec2df811f04ce)) (q (w 0x1ee35d81250e76 0x1ec28fc0eb01bd 0x1aee0fb88a080f7 0x284c5f7839b0a92) (w 0x1d0428782270e9a 0x13842df873d0e86 0x33cc24c8d110b2e 0x1ec1868b350e5e))) (q (q (w 0x1fc439d407b8e2a 0x1ee48e807b0737 0x7421a84331a65 0xdc13e470f850a) (w 0x1a45a1873a806f 0x1c3c142811f01fa 0x1c3c39d406981b2 0x1d0c67b87ce8e9b)) (q (w 0x5a40d2872d0632 0x340228b391a1e 0x1d143878069006e 0x47c06c80fd00f6) (w 0xf0c3978599050a 0xa143a6812704ce 0x46424980de80d3 0x1e4074800b021e)))))) (q (q (q (q (q (w 0xe1c01b80748017 0x1e407480090016 0x321458084228013 0x2c5c3e28b990b9a) (w 0xf341fa87410a6a 0x1d1439f80090017 0xe6c08f8267006a 0x1ec18181d305aa)) (q (w 0x1c5403480e911f2 0x26074827b00d2 0x9ea01bc51f04f5 0x614044407581d6) (w 0x64c27085970e7a 0x1f5a03cc4130e5e 0x27dc39e8a0918ea 0x1cfc0058aed0e82))) (q (q (w 0xecc03c875b047a 0x1d0c3f787b90a66 0x2d2c13e87370e5a 0xc2416a82670826) (w 0x37c075830303a6 0x1ec01a8745006e 0x24034839b0fe2 0x1cf2004c0690e2a)) (q (w 0x1cdc0c2800b8b2e 0x30fa01ac07b0e8a 0x34fc18b82d91676 0x1f3c68d83f108be) (w 0xde209859b189e 0x303c54d837f0905 0x1ee436785410a7e 0xaec18a8a8d0b92)))) (q (q (q (w 0x104c2cd80370566 0x1634054865c806f 0x34fc2a083fd0cbe 0x166c15983150b92) (w 0x1c4450d81ce80f3 0x282451b80791a36 0x104c2cd80370992 0x165c044873c806f)) (q (w 0x2d2c39b8035006e 0xa0c39782670826 0x1ec3a2839b0fe2 0x313a01ac0690012) (w 0x25f4513867b062a 0x1aec2e440378f72 0x233c18a8319175a 0x18450c80370902))) (q (q (w 0xa0c39780170fe2 0x1ce42cb873d146e 0x166c0348009006a 0x1ee201bc07b0e8a) (w 0x23345f78cf1062a 0x1cbc2cb873d006e 0xd439c859b0506 0xde004807b0e8a)) (q (w 0x1e628c88611465 0x150429f8bad119d 0x2262cd85c90f72 0x197c02a8b110bf9) (w 0xb7c18b82d91782 0x31fc51b80790112 0x2f943e740558b36 0xec40448c05062a))))) (q (q (q (q (w 0x2e9402a835712fe 0xd439c8017006e 0x4843f882830e5e 0x1a4004807b0e8a) (w 0x2603487150e8e 0x2ea201ac5e508dd 0x339c1bc40378b22 0x1a66568d7080ab)) (q (w 0x1ee4e381d914a9 0x85426e8261063d 0x32ac53d86a71396 0x93460f833d12e6) (w 0x37e06d8c3c8113 0x3572074c0390e29 0x10cc09c410f802e 0x4e609982428233))) (q (q (w 0x29220c2c541156d 0x14f41a241cf83e2 0x90e22d8d6683b3 0xec2184c59b07e1) (w 0x14545f3434586ba 0xdfe264860886bb 0x1cba1c3c6d11119 0x8f4397423b8476)) (q (w 0x8fe11f872e847b 0x1cba0afc15f0e5d 0x91439742338466 0x91e123872e848b) (w 0x1cba1d8c5050e5d 0xa1c39743c38a06 0xa36146872e850f 0x1cba124c2490e5d)))) (q (q (q (w 0x6cc3974235846a 0x1b6036872e8367 0x1cba035c06b0e5d 0xa2c397416382c6) (w 0xa0e141872e8517 0x1cba0dcc1b90e5d 0x62c3974187830e 0x6be0d7872e8317)) (q (w 0x1cba0dbc1b70e5d 0x62439741b5836a 0xa46148872e8313 0x1cba0dec1bd0e5d) (w 0x70439741bb8376 0x6460cb81908383 0xa6a0c9c1970325 0x65c285429b832e))) (q (q (w 0xa760cb829c87e3 0xa5214cc1970531 0x5c35f4197832e 0xc8453f831e852b) (w 0xaf408d8c4e87eb 0x11be12381c08847 0x25ba26eca6314f9 0x80c0c84503927a)) (q (w 0x2d44a58b9a8323 0x31d442b8151013e 0x282422d833d0fc2 0x1f841308b2e813f) (w 0x31c20a8c33d08b6 0x222c5fc821f005e 0xbe030814f111e 0xbe40c5828704ed))))))) (q (q (q (q (q (q (w 0x9de0788cc28407 0x69c0d189d113b9 0xcc614383308a0b 0x9d412981f70811) (w 0x32b4523440984e2 0x2ed2285c4b90752 0x142c25a451f86fe 0x100468086f28b9b)) (q (w 0x2df41ab8a931216 0x28441d782e48c13 0x35a45aa884f1af2 0x166c23d8ae517e6) (w 0x1efc51b840885cb 0x2f1a204c59b05ba 0x19760198357015a 0x7e00f81b506c9))) (q (q (w 0x6d6145806b06c9 0x2fea1b2c28708dd 0x24f445d446f8516 0x2c3c18686b28cf7) (w 0x1aee20588448d67 0x8d611f823503a1 0x1bda35fc4a50b25 0xa1c47246d188b6)) (q (w 0x124c3c1470f8316 0x1cbe34d8d628e23 0x2afa3a6c537118d 0x181c355869b07a2) (w 0x15e02b804d19ce 0x31456684e51105 0x1f4c44a474f8b0e 0x1ac5d3475b8952)))) (q (q (q (w 0x1fc60698d5e8f8b 0x62c27e80bb04f9 0x414033800c89fb 0x211600c815a8fef) (w 0x1916322865b043e 0x2d3a1c3c50f070d 0x328a039c42b00e6 0xbec198484f856e)) (q (w 0x218e15c888c8663 0x11ba436c0bb1105 0xfc0c948798316 0x12e02581a4807f) (w 0x188a039c0e100e5 0x1ac081419385aa 0x2256556842a911b 0x22ee213803d0239))) (q (q (w 0x6d20b1c16304c9 0x2f2c3d141b58316 0x8fe11f81c2918f 0x1fba467c38f1389) (w 0x23961ab8161162a 0x214e16e88530b81 0x24454582930139 0x93466f8965063a)) (q (w 0xf0c0e0429385b6 0x7dc41e48e98316 0x253247cc21716f6 0x23fe2878c4b1936) (w 0x107202cc16700b1 0x15aa485c41f075a 0xd2248cccd70a92 0x7242d9493d8d2e))))) (q (q (q (q (w 0x27160cf894b8a2a 0x31a2134c2691615 0x272e10e8a4b042a 0x27460c5850109f5) (w 0x339a4eec2df14bd 0x336c60149f796fa 0x22f42e482fd0fce 0x136217ec59b0992)) (q (w 0xd7a2e4c51b02aa 0x81c3cf435f88f6 0x81e3d087a50eee 0x2e4c40a8a911581) (w 0x99c51147a58992 0x281e2a586ec902b 0x340b4886d1119 0x1eee21887bb0376))) (q (q (w 0x32e1e181870195 0x12f20c3c17310d1 0x20243b9448f891e 0xe161f48384897b) (w 0xfa61d8816509bd 0x137e2488ae71611 0x4641c583010915 0xf1426f4119864e)) (q (w 0x12442178b590baa 0x2b74245838a864f 0x21a63fc8b508ee7 0x9d41a780bb175d) (w 0x21b624881731332 0x2be2446c49115b1 0x119c2604a23886a 0x10d40a08a23098e)))) (q (q (q (w 0xa243e287f688cf 0x130621a81410fe2 0x10043f8c0ad1589 0x12340d547f78f6e) (w 0x50421a8467098e 0x25c1d180928357 0x14cc10685710422 0x19c035800c8127)) (q (w 0x1ccc1458a688747 0x180c33644679a66 0x288e25284288cdb 0x28ce39980eb087a) (w 0x7244c14a4188ce 0x2aac490835708ea 0x362c00b8d0d0bd2 0x34c46aa81250b52))) (q (q (w 0x29046c48bc5148f 0x9f2233c4670bea 0x3b6141818901da 0x6262fa84670e59) (w 0x24240e6830d0791 0x1ccc14580e1039b 0x3640e643c98312 0x6241e480370516)) (q (w 0x2d1428e8768839b 0x1d8c3b7876d14e6 0x7360e686570ec2 0x7360e686570ecd) (w 0x116c225851d0f25 0x247439943c9802e 0x212c3cb41cd839a 0x2882233c01708b6)))))) (q (q (q (q (q (w 0x1e0a0c4c7330312 0x2df468a4a418792 0x1c7c3c483571652 0xfdc3a18a41002e) (w 0x34941fbcbbf148e 0x29a20e6c1cd0312 0x5a446f4a478506 0x1e0c13c80bb06ae)) (q (w 0x119c18687e30f12 0x1d0c5df80091a4a 0x734141872d0312 0x103453d41898e66) (w 0x2aac25c84411366 0x9345458cab07c2 0x119e39f8741039b 0x164c3f1c2d51221))) (q (q (w 0x36c2528467023e 0x1a42233c7370826 0x338246fc0ab081a 0x119c39a49b383ae) (w 0x116c16244678312 0x3bc3a182c58896 0x34cc233873a9493 0x7040b2850688cf)) (q (w 0x1fc0ca41bb8376 0x24c11e85d50376 0x36c2a18b4300da 0x250c25c8473023e) (w 0x1d0422d829107c2 0x99c3a385a90bea 0x119c39b80170e72 0x1fe39d87350312)))) (q (q (q (w 0x138c0e680b10e4d 0x65668185d68127 0x1ca448882d5062e 0x104c0498125094a) (w 0x6ee4b5866c8127 0xfdc48980930e6d 0x1e12049c18900fe 0x1fc04981838306)) (q (w 0x12e20e6c7470127 0x8f622d83e10736 0xea44ae833d1ae5 0x29144798cab1596) (w 0x1ca40928d4d10fe 0x1fc0e6845b047a 0x1a6452941cd8312 0xeb43a6835d0b62))) (q (q (w 0x17d424a889919d6 0x11044fe85a908ba 0x1e2c49081251556 0x16fc0e6871f0f12) (w 0x1cd4049807f0312 0x1b40e1407f8e76 0x1c041d881650492 0x311449640938ed2)) (q (w 0x16f4228846f096a 0x9ec16a831f055e 0xa2c07089090a56 0x34cc39984a10bb2) (w 0x1474225876882cb 0x17320c4ca730ede 0x1d0c0e6c2b908b6 0x2a0b2c165047b))))) (q (q (q (q (w 0x1d0c14883ad91b2 0x59603f81650e5a 0x1cca049c8d90125 0x4121d8c5d91442) (w 0xdc383828b00da 0x49c08f83b1086e 0x56c32386e0820b 0xc2c5978b7307ef)) (q (w 0x1b44225845b0166 0x24240e987430572 0x10de145856101c2 0x62421b83c90e85) (w 0xa442e880928793 0x49c08283c90e86 0x24e03f801702ca 0x16a42b080890e79))) (q (q (w 0x1cfa044c72d0b1e 0x199416d83210f86 0x282c1d488d91ae6 0xf4c56584b9096a) (w 0x8f4148874308b6 0x24c03f85610112 0x17645a389108113 0x1fc6998105802e)) (q (w 0x24a0b2c72d0126 0x24e0b280171492 0x165c385806d1851 0xcd41f4423d8522) (w 0x236411e43c98a1a 0x24c3a187390522 0x22408f812702ca 0xec46994089802e)))) (q (q (q (w 0x41405887208127 0x22400b807f0126 0x3ac51140938e5a 0x49e0e6875c820b) (w 0x49c09282c50e55 0x29043a14127802e 0x10f40938189020a 0x4160498089002e)) (q (w 0x1da2093ca470edd 0x31d46398c390792 0xea41e980171132 0x291c22d84b9096a) (w 0x2438d41658b7e 0x49e0938165024a 0x31cc61c83c90e49 0x59600b889918ea))) (q (q (w 0x5946a68d810131 0x2b2c1e980170ac2 0x116c25c84b50752 0x16fc09387430736) (w 0x165c63a8792824f 0x23cc22d83a90132 0x1c843a18125148a 0x5c0498105024e)) (q (w 0x1fe044807f0b7e 0x260c044c4431a15 0x1fc39b4093849a 0x27a454387d480ff) (w 0x325403482d70472 0x2a2c15c8b1b1292 0x2666588019049a 0xc8c18f8a5d0429)))))))) (q (q (q (q (q (q (q (w 0x4161c186a70686 0x19a433c8a2d0c89 0x252403481ef045e 0x49415c8ca90aea) (w 0x1fe03f8734824f 0x85411c8c6f0ce9 0xae44a4831f05ae 0x1fc39d41659962)) (q (w 0x24541dd882080ff 0x34cc3a184330bb6 0xa2c60b418980fe 0x201c0708102839b) (w 0x35941d184330e66 0x59408f8b06847b 0xe8c11e873f0156 0x5960598d650866))) (q (q (w 0x34ca045c4990115 0x5960c4807f02ca 0x1b341d18433160d 0x1fc0b28bbf1aca) (w 0x36343a141658c3a 0x8f649d82e68313 0x1f72173c1650e8d 0x1fc0b283b18522)) (q (w 0xf2624885928777 0x18d41bd833f000d 0x15a4138810901ea 0x167c50982530556) (w 0x15219fc96b1a36 0x1563e1865f06a6 0x1d4c3a583d10ae1 0x9ca1f4cc151a36)))) (q (q (q (w 0x161446e856d09ce 0xb541f488510a2e 0x1521f4c2db05ae 0x3c41f4405587a2) (w 0x159460643e98646 0x1d2a19fca13067e 0x329460a833f00aa 0xc7410c896b063e)) (q (w 0x85443f8c4680ab 0xfa41118317067f 0x1d04523873300aa 0x15638a84910e7e) (w 0xcfa1f4ca470e65 0x21fc6b6433f862a 0x327413a443784ae 0xcfc21b844381e2))) (q (q (w 0xfa439f82bb0566 0xeec38a80550e82 0x34cc173816500fe 0x22a02ac7370e6a) (w 0x10cc227408b826a 0x2c438a84910bbe 0x5c39c807f00aa 0x14ac5c385bc82cb)) (q (w 0x2bca173c5df0942 0x154c1c581d1055a 0x2ddc250803505ce 0xfdc0d840359772) (w 0xb9e0b287468363 0x177c219838509bd 0x16a403f849100aa 0xd6c4ae438585ce))))) (q (q (q (q (w 0x2e4c54885b11886 0xfa21ddca090992 0xe1438a43e982ca 0x4242cf8cf8870b) (w 0x8bc33486310cb6 0x113e2ef85d287ef 0xc7409087c307ed 0x113c16a896b063e)) (q (w 0x346c40f81d30e7e 0x124402a85df0ac2 0xe1417383e900fe 0x1cf419e83ba80ff) (w 0xaec15985970e7e 0x15842df838500fe 0x34cc173816500aa 0x1afa02ac7350e6e))) (q (q (w 0x154099830101b6 0x5964c0872a80ff 0xb9e399828712cd 0x1540b280b10e8d) (w 0xd3c212416580fe 0x212c23980f706f2 0x1d0422d83e11286 0x59421e873b0e2a)) (q (w 0x178437d407f80fe 0x2cac02a807f02cb 0x149c17b405580aa 0xcac108819480ff) (w 0x2e2402a8736832b 0x218453040558e6e 0xf842f48ab906f2 0x183c40a42f786ae)))) (q (q (q (w 0x28821c2c5610b7e 0x88c62e43bb8bea 0x93445b8b6305ae 0x88e09280ad04ae) (w 0x251c2cf81b1043d 0x2d8c18f81ef015a 0x95e15c81251292 0xfa64a484ad0795)) (q (w 0x8ba1fbc5190ded 0xfa432544258cce 0x32c400c824d0c3e 0x8fe0af823e87d3) (w 0x1c5221ec45115dd 0x18344e9444f8ff2 0x2cc19e89270a22 0x1cec39a87410e7a))) (q (q (w 0x2ac349891088cf 0xcf443989270052 0xa660f841300e2 0x1d0a233c50108cd) (w 0x119c39a858f05a2 0x934014446780aa 0x1cd439e802987c2 0x1cec39984670e82)) (q (w 0x1c52233cb890162 0x119c02a846f90f2 0x2402233cb890162 0x1c5424ac43301b6) (w 0x92c438446788ce 0x2c4233424b93ae 0xb4439d44679a66 0x119c2c783c30e86)))))) (q (q (q (q (q (w 0x1764376450780aa 0x144602a854b0e86 0x1d9c42f8a7310e1 0xcf4125451d8b52) (w 0x93465882c50f3a 0x11bc28e424b8572 0x141c28882b90496 0xb16209805508ce)) (q (w 0xb12237c18b186d 0x25642eb42c58162 0x224c126826f05aa 0x152c2df89c902d2) (w 0x281a283c05508ce 0x14462b085bf0c1e 0x1ddc283877902a2 0xb1602a8467058a))) (q (q (w 0x9242be83ed1665 0x173c2398a6f0e0e 0x5c3a187910bb2 0xfb602a83c30a96) (w 0x23a2168c3c305a1 0x34c18283a3046a 0x62c145827d04f2 0xb4428e8d2f060b)) (q (w 0xfb415c80550162 0x141c00b824a8a0f 0xfb439d80b105a2 0x2efc162846700aa) (w 0x177c446424b858a 0xb460c584f6858b 0x119c12582c51711 0x62c615424b80aa)))) (q (q (q (w 0x15439982fb050e 0x2d1439243ed8496 0xf841c844678e52 0x26043a1439180e2) (w 0x7bc04745078496 0xabc4188911065e 0x1c41268413032a 0x12e408f894308e6)) (q (w 0xb54227845b07c2 0x104c12580b11222 0x1cec28383ed0e82 0x6562c78742811f) (w 0xe2a047c08f1a65 0x152c2f08ca1173e 0x12cc2398cee87db 0x1b641e6874308b6))) (q (q (w 0x91c1e1873b1462 0x23e1258055011e 0x34ca08cc5e30231 0x92c047844f9656) (w 0x1de2125c747011f 0xb443994507968a 0x564343806285a3 0xd541d785130456)) (q (w 0xf4400988731a72 0xc82031c33d074e 0x1a9c4af8215010e 0xf7c09283d50706) (w 0xa4446c873c810f 0x8ac49084668457 0x27ac1b0422b88b6 0x1ea45048857067a))))) (q (q (q (q (w 0x165c22d84130456 0x8ae047805509c2 0xebe15f86470d01 0x16ec2cf8c27184a) (w 0x20ec287888709a6 0x1df42cb8779137a 0x92c047845b0456 0xabc285422b8e76)) (q (w 0x1b45a184b504ca 0x32c0e8815f047e 0xf0c14884a51122 0x2e6a11fc54b08b6) (w 0x215c1ff8361079e 0x116c392833d1412 0x8440c98c3486c3 0x226461c850d0af2))) (q (q (w 0xf4c1e684730752 0x16fc09288f3096a 0xf5622d83c30a96 0x104c270823f06c1) (w 0x1cb420983d50b2e 0x8ac04787350e8e 0x8ae5c4873b00aa 0x8ac14683ad0495)) (q (w 0xe841f6422b811e 0x91c2f0854b0786 0x8ae115873a847f 0x19ca1b0c08f0b2d) (w 0x5643218c59074e 0x7943a043a18032 0xd8439982830e7a 0x5621b0c24b011e)))) (q (q (q (w 0xaec03180190d92 0x2a8428788d10f7a 0x10da031c725067a 0xacc19f858912ae) (w 0xcf455089b10576 0x18e3a080630e7a 0x31d44688aff0741 0x211c38e8c151542)) (q (w 0x12a40318ba10ef2 0x92c1b085970762 0x34cc115808f00aa 0x18c1628d3280c7) (w 0x8ac227822b00aa 0x11c430b40558e6e 0x18e00c80b70ace 0x284c10f850f1089))) (q (q (w 0x252410c864d0cca 0xae40928b631922 0x18e0028062811f 0x7c4116415982aa) (w 0x143c5368c4b0ad6 0x1a843378cff0692 0xf8435586a70d2e 0x92e1ac80488457)) (q (w 0xcfe64a8beb1555 0xd8630d86531b31 0x13ec2a7804104f9 0x32ba1d0c18b0a02) (w 0x367464d858305d2 0xae42878c4b119a 0x8e61268b030472 0x177c2a584990b9d))))))) (q (q (q (q (q (q (w 0xeb60ba875685d3 0xf841d6812b02f5 0x1daa095c2b1044e 0x324c427812b1112) (w 0x2f4c29985d705aa 0x1cec3a084a5044e 0x4ae00b873900aa 0xec6290837d0a91)) (q (w 0xb5c0a3802502f5 0x2ffc4e683891802 0x1cfc113824d1516 0x4ae3a080550256) (w 0x156a0bdca1d17fd 0x260439a438986b6 0x26043bd43d58256 0x5c1ea873887bf))) (q (q (w 0x1dd41dd876087ab 0xfb600b83d50256 0xffe23989431455 0x1ccc21bc0e11219) (w 0x5c39c83ed1466 0x267c13083bc87db 0x1d0c22d8755152e 0x5cc12685bf07fe)) (q (w 0xf540958bff05aa 0x4ae39f83ed00aa 0x27341c480710fe9 0x2c405580170713) (w 0x5c1f6812b0f2a 0x24a44a2412b80aa 0x1cec095874087ab 0x124447a87328257)))) (q (q (q (w 0xf221f6c61d0256 0xb5405d84290976 0xfb45ff89cd02f6 0x4ae02a812b0922) (w 0x1cfa1e4c0bb0851 0x1cea095cd330256 0xb542eb853317a6 0x2f4a1f6c2271926)) (q (w 0x1cec02a82271266 0x1ccc4d287350e66 0x38435943ff894a 0x4ac2df83ff1456) (w 0x10dc1dd43ff8e66 0xffe39983ff0b52 0xac41a583b1132d 0xfb41f08bd3056e))) (q (q (w 0x4ac27085bf0052 0x1cec02a822707fe 0x2f3c2fa8a1c8053 0x15418880290b52) (w 0xbcc39e4029894a 0x15439a858f0bba 0x26cc4cf43b18052 0xec61d8874287db)) (q (w 0xad421bc59f16a5 0x1fd410b86da889f 0x2d7c41c8883129a 0xec43aa80ab089e) (w 0x93407784130b7e 0x1541ff80b30052 0xa63a0861d0e76 0x23d21d8c1970fb9))))) (q (q (q (q (w 0xa408c83b10922 0x205c2b6411980aa 0x244a1ffc2271926 0x14cc16a83ff1012) (w 0xed45bb8bb9170e 0x154014812b0bb6 0x29a41db412b8232 0xed602a8311053a)) (q (w 0x1cd21dbcb2b0ec1 0xa41da83b71166 0x4ac3ae43b58232 0x1b6c44141198232) (w 0xb5c10a8b5f0c06 0x89c5e780b30156 0xed412681190eaa 0x2cac39a411980aa))) (q (q (w 0x1ce43a080290232 0x4663a38029802e 0x9d45eb82d5120d 0x28ac2ea412b82e6) (w 0xede22d884a876b 0xffe01c85970a0d 0x1cca1dbc3b70231 0x12ee1ff84678012)) (q (w 0x2fa227dc02517d1 0x287469a8da51022 0x3bc1ff845b044e 0xa401c85f50976) (w 0xedc08c85a900aa 0xede01d871c8233 0x104c01d81190e29 0x1cec252802900aa)))) (q (q (q (w 0xffe457838a8233 0x46225dc04f0345 0x5a461b4495892a 0x1cd2283c2271142) (w 0x1c54399850712da 0x141e014849500aa 0x1a342b883f10871 0x8a41f285091142)) (q (w 0x1d0c0f2800a8453 0x125414d80290e5a 0xa602a850704ce 0x124401485e30df1) (w 0x4aa014c7410232 0x2e462341198792 0x4ae07882748173 0x22844e580b9062e))) (q (q (w 0x36c3fe429b82e6 0x1cdc0148b888793 0xfc650e8bce8053 0x2f4079864303b9) (w 0x34e46a440bd819e 0x1f1a0eec8f90a1e 0x10e61f08bb31172 0x18042658c0b0bed)) (q (w 0x85c0a683490d2a 0x10e444788a10346 0xd5c1f08cd700c2 0x15bc48c443986b2) (w 0x10e428a8c9b092b 0x21946468a1706ae 0x25ba21cc3e100c2 0x2ff2283c24d1326)))))) (q (q (q (q (q (w 0x32ec1cb893f0806 0x34d44f18a1702d6 0x323466b8a6d0ae6 0xf84030882d1142) (w 0x692285c0c512c2 0x23043a1450d96ba 0x1ce437187428a3b 0x149e2ec8a208a43)) (q (w 0xb54290c5210051 0xe143b0452b802e 0x17da1c2c0170e72 0x251c36e81f30eae) (w 0x318c368814716e6 0x21bc207830b0896 0xae422d80b30156 0x15401485610b7e))) (q (q (w 0x37a2a1c73b0a56 0x1c04098811d007a 0x27d416a80db025a 0xb5438d86230b7e) (w 0x27d422d83110b52 0x193469540df8b7e 0xea44a38d7303e6 0x291426682bb07a6)) (q (w 0x2d8c09280af1282 0x152622d8a0b1b2a 0x22640d2837112e5 0x12d44a383a903e6) (w 0x2425c8acb07a6 0x16fc505854901be 0x116c02a80290ac2 0x37e29585430826)))) (q (q (q (w 0x5c2a4891d0e41 0x2ea401485610b7e 0x150c29580df00aa 0x336c11e40df8e76) (w 0x16dc1858581028e 0x24bc13081a0847b 0x2cc227823d057a 0x1c6a11ec45b0156)) (q (w 0x23ea1d4c7610072 0xa42f089f910fa 0x1526070857e8a87 0x1cfc39a84a5147d) (w 0x37c16a8029047a 0x8f629580550b7e 0x1ccc2a1803b0781 0xee20980550b7e))) (q (q (w 0x14ac22d80df047a 0x2c7a06fc73b1712 0x5cc01281a1028e 0x9340598c01139a) (w 0x14ae37187ae847b 0x8f42958b6b0e85 0x37c16a802900aa 0x154e0558b5e847b)) (q (w 0x34da11ec23d0e8d 0x112c3688b2f0eaa 0x2e8a2adc2b9049a 0xaec59f456b88e2) (w 0x5cc0d080130ad6 0x2dcc2dd456b9802 0x12e22b6c45b165e 0xf4e1e984b5104e))))) (q (q (q (q (w 0x199436e856d062a 0x116c16d82d708e2 0x15ac66e873e8adf 0x16a422d831105aa) (w 0xb5c16d823d0ab6 0x154014856101be 0xb6c11e855b013e 0xa42b080df05ae)) (q (w 0xaec2b7456b80aa 0x15ac0158b63099a 0xb6c11e855b0826 0xa42b080df05ae) (w 0x154a11ecb8900aa 0x19fc4da883d0542 0x15ae02a80df0166 0x5c4301868f05d5))) (q (q (w 0x7140a381a10156 0x154059856b038e 0x1d1c11e85bf01be 0x9405887f48ad7) (w 0x220c0d280ab0166 0x113c055875516be 0xef22b7c0b3049a 0x1b9c300864d0aa2)) (q (w 0x15b42c2859f0dba 0x5722a8c45b0b6e 0xa8432781a1075e 0xef44a6415d8aa2) (w 0x16ec2c2859f09aa 0xebe22d85b7165e 0x95612a809b04e5 0x95415f8b050169)))) (q (q (q (w 0xac1d782a10c9e 0x34d42b7815d099a 0x17c09484b8816b 0x18fc623815d86e2) (w 0x69c0b882eb0d1e 0x2cbc2dd81df0342 0x9560e281c708b6 0x1a3c054863f02b9)) (q (w 0x1ef40b882eb05de 0x76c0f081a1034e 0x71c22d8d3504aa 0x104c2b780b5038a) (w 0x15401485610b7e 0x2e242b5823d01be 0x16d422f8a9a816b 0x2d439d40df8b6e))) (q (q (w 0x5762ef88b0816b 0x2d416a81c58052 0xb540ae40b59712 0x57600b80290e72) (w 0x177c00b88b10e71 0xae423341db8052 0xc8418e8521047b 0x25ea12ac017016a)) (q (w 0xa42b085bf0c1e 0x6841308a96857f 0x2ac059844f125e 0x12c62342ef88b6) (w 0x154177803a8097 0x188c3bd403b88b6 0xafc2d487770076 0xbbc39f403b84aa))))))))) (q (q (q (q (q (q (q (q (w 0xbbe0148a3f00aa 0x116c17785430e65 0x95415f803b0e76 0x2ffc295403b894a) (w 0xa43a18b6b0e5a 0x300212ac055016a 0x1cf2177cd3509f6 0x188c39f4371813e)) (q (w 0x30d469a8da105de 0x95415c85a90622 0xec05a8055063a 0xebe483818684ab) (w 0x95625282550e75 0x27bc1d789cf0ba9 0x15842df860f094a 0x154a233c0550052))) (q (q (w 0x174a27dc839089e 0x1546014877b0bc2 0xebc2a88a3f0c45 0x119c2d480550052) (w 0xee05a803b04aa 0x2cc5ff84fb040d 0xee252803a84ab 0x24ba1d7c9e70ed1)) (q (w 0xebc41e873f0166 0x17642c78ad90156 0x15418e82b10052 0xc343b743af816a) (w 0x119c1d7872c88cf 0xa21d7c03b094a 0xe162df82ed070a 0xc721d7c03b075e)))) (q (q (q (w 0x1d8211ec321047a 0x154e2df82ed061a 0xec05a83af047a 0x14cc0c3873e875f) (w 0x176402a89e515b2 0x6420c3c4a50052 0xdc4021c9c90086 0x99c01482ef0e7e)) (q (w 0x30d40c387430572 0x368405a8055063a 0x2d402a803b1a6a 0x1eba0c3c73b075e) (w 0x144402a8bff07be 0x1dea0c8c7470052 0x3cc17743718602 0xe452842ef9802))) (q (q (w 0x9bc67d862487bf 0x103c04d858b1776 0x10c01583df108e 0x5c01482ef06e2) (w 0x64422d8d3504ce 0xbbe05d8055016a 0x3684177830112b1 0x16fc0c882551a6a)) (q (w 0xec05a80290ac2 0x1cec0c383af00aa 0x207a01dc0170e72 0x1d0c39c80290bb2) (w 0x5c05a831d0576 0xafa0c3c03b03a6 0x5c39c8255870a 0x116c15e830a857f))))) (q (q (q (q (w 0xbbe02a8147057e 0x1ccc17a8543076d 0xafc177845b00aa 0x61c00b87390e76) (w 0x1ce2177c03b03a6 0x1d520c8c0170322 0x7842d942f5849a 0x188c2a841e18b6e)) (q (w 0x12942d4802914b2 0x9bc0b983070e72 0x64422d81e10b0a 0x61c01d81d3016a) (w 0x1cec1778055002e 0xa44f787428077 0xd423341878922 0xa40c3831d055e))) (q (q (w 0x5c39c803b016a 0x1cfa01ac0b5047a 0xa42ef886d058a 0x2d402a803b006a) (w 0x76c18087351712 0x10c3b440358076 0x16945cb8a9a8077 0x61e01c8724816b)) (q (w 0x1d0a11ec0170a41 0xbbe01487330a4e 0x1b445978a0b1a6d 0x158439d82b908b6) (w 0xbbc10e8213099a 0x1d1c02a80350052 0x15b418c83d285df 0x282c30086650dba)))) (q (q (q (w 0x87439d830788b6 0xa42b084cd0426 0xbbe177803500aa 0x1cfc49780470345) (w 0x15b405982611812 0x197c30089db0dba 0x186405580290ac2 0x116c02a89ad006a)) (q (w 0x16dc665873e808f 0xdb40d1431d88b6 0x35dc2c3840f04c2 0x7c40f6845b09d6) (w 0x7b40f8831d0e7e 0x11e02a8035008e 0x11c39985430e69 0xbbc12a845b099a))) (q (q (w 0xc3411e41ed8e76 0x112c04f41f18e66 0x84c00b8d95060e 0x7c439d82ef843a) (w 0xd4014856100aa 0x1aec2c6431d83da 0x16b412e873f0992 0x11c0a789230616)) (q (w 0xf02023c45b00aa 0xea422d85bf0a86 0x154023836d8056 0xc7412a873b002e) (w 0x11e00b873903da 0x14aa0f6c4a502f5 0x5c01481ed0fc6 0x2dbc3d541ed80aa)))))) (q (q (q (q (q (w 0x7b42ec82558f5e 0x1d1c0f6c0550052 0x6560238b89032a 0x13ec0f7855b1299) (w 0x116c30c80b3089e 0x13346ca809e863b 0x186400b8213060e 0xd418e809f88b6)) (q (w 0x16fc02a80290ac2 0x162c12980b4870b 0x267c21b40b58b0a 0x1f0c05a826f129a) (w 0x2d622d861902e6 0xac63d810b10ad 0x5cc05a84cd0992 0x116c18e83850e7e))) (q (q (w 0xd401485610b7e 0x65439d801700aa 0x119c11e4047808e 0x1c2a085c58f016b) (w 0x14a42bd83f305e6 0x17642508ca10716 0x152c01a821100aa 0x89402380b50052)) (q (w 0x1d1c0858055006a 0x2d8205ac2bf1a66 0xe2c66f85290632 0x279465082d508e6) (w 0x17642508b6b0e5a 0x2442085c54b0422 0x1d0a0cac9b50626 0x11c01a80290216)))) (q (q (q (w 0x1cb2085c055016a 0x1d0c0218d43032a 0xd4014810b0a3a 0x99c00b804709c2) (w 0xed2085c055016a 0x64439c82d516d6 0x15842df810b0c1e 0x5c01480470a96)) (q (w 0xbba05ac73b016a 0x84c10e8307099a 0xe2c1e68c228217 0x646239849b0966) (w 0x16a43998b490c45 0x116c27f854d0322 0xd410880470a96 0xc3402141918052))) (q (q (w 0x15405a87390322 0x10e0148047002e 0x10c05a81510e79 0x154085804306da) (w 0x5c01a80290ac2 0xc742cb4043816a 0xd405a80430b7e 0x11e014856100aa)) (q (w 0x276a0c3c1870ef1 0x162c5bf826f03de 0x215c59786bd0332 0x61c22d833d0fc2) (w 0x186404f80470056 0x16fc22d8043063a 0xd4014856100aa 0x10e39d80b5002e))))) (q (q (q (q (w 0x11e2a58b770e85 0x7c42c781ed0e59 0xa402180470e86 0x12444f340478312) (w 0x10c01485df0e66 0x10cc08c870c813f 0x124402a8029027e 0xd4c3168a96816b)) (q (w 0x266416a82d70626 0x84c393817310da 0x1cfa08cc491043a 0xa42ef81190536) (w 0x89404f80b5008e 0x2b64021803500aa 0x10c24880290bbe 0x154c0e240359712))) (q (q (w 0x10c01a80170e72 0x177c0ae886c808f 0x10c00b80290e72 0xdc40ed405580aa) (w 0x11c021803500aa 0xa41628738806b 0x1cdc01a8043002e 0x10e15c8cde806b)) (q (w 0x1f62023c30115c5 0x1562e984290176 0xd204fc5671961 0x164401a40b58f9a) (w 0xdbc42a842c8233 0x174641413f869e 0x62608c85f482bb 0x180a0c8c0b50e29)))) (q (q (q (w 0x14cc3a48215014e 0x9340dd82d50baa 0x6560928aab08e6 0x121c159837d08c9) (w 0x86436086cb0cbe 0x22dc61a8a1f19ce 0xd420385bf12d6 0x28740928aab0882)) (q (w 0x2aac2398a710e66 0x624209892107c2 0x1cec3a08191024a 0xa2c03941898e6a) (w 0x4641dd40738862 0x2620c4c1890333 0x1c6c393872b0736 0x166401a8591016a))) (q (q (w 0x1f3438e4099806a 0x1c8a0e2c0350377 0xd40e280990f9a 0x29c4053815c8133) (w 0x75410a41c5879e 0xa9c45b83231062 0x2b454580a70c06 0x1ebc3b7887f049a)) (q (w 0x28d409341db824a 0x325410f8c9b09aa 0x25243b5894704ae 0x4942ba8ca903de) (w 0x29c43f8602824f 0x252409380ad042a 0x16fc09281db1952 0xd42c8873b0ac2))))))) (q (q (q (q (q (q (w 0x1d0a093c0990312 0x4fc62141db8232 0x115450584b91596 0x2a042648a89020a) (w 0x4160928c950b7e 0x2a0f6c5950e79 0x1cfc3998561020a 0x49c04c818903b6)) (q (w 0x1f34395400b8e76 0x4163ac87148133 0x175a093c5dd0415 0x1ccc0f8c7cb05aa) (w 0x2d641e28c1d0176 0xd40c4842f09be 0x16640c480351696 0x49c3a14189806a))) (q (q (w 0x277c37f41278312 0xc0408e81370e76 0xd3c01e83690082 0x5e447f81ec8083) (w 0x1ccc39f87cb1106 0x49c020842d0176 0x64418880350b7e 0xdaa020c7410312)) (q (w 0xf8405d842d069e 0x8ac0be8606824f 0xcbc22e84550706 0x280c1f68831014e) (w 0x16fc57487cb1106 0xf841268035080e 0xc44209812700e2 0x1cec0c483a50322)))) (q (q (q (w 0x1d0402081db0e66 0x174c02a82ec8083 0x16fc020842f0bc6 0x1d2020c189006a) (w 0x62402ac2fb050e 0x10601a85990082 0xc3c48b81d300c5 0x1cac38d871d1962)) (q (w 0x17d42708035080e 0x1d840c98ca880eb 0x2d402080750ede 0x21fc0ca41278232) (w 0xe4209bc071024a 0x6264b5883912ca 0x1f520cac4e10326 0x1a464a82d7038a))) (q (q (w 0x32a415c81ef03aa 0x1ec45c581251962 0x49c02081950efa 0x46405a804100ea) (w 0x2c6c07887ca824f 0x1d9c3d181930417 0x2d403a81270eee 0x174a03ac1190082)) (q (w 0x1f2c3dd82d50652 0x1ccc25c84510042 0x10a405d8bab00de 0x1ac083813d023e) (w 0x10c40208d510ff2 0x41e03a873b006a 0x26fc28785950e49 0x1644395803507c2))))) (q (q (q (q (w 0x7c208cc729006a 0x15541b1842d0176 0x304574822c824f 0xfb43228d8f0cd2) (w 0x143c299857103de 0x16fc4df85d70a2e 0xb541f0824d0622 0x10427081938312)) (q (w 0x1ccc08c874103b6 0x10639d810700ea 0xd43a0883503d9 0x164439a87430572) (w 0x1d601a8041085e 0xb5403a85e30ba5 0x307405d87330f96 0xdda020c0350082))) (q (q (w 0x664020407599ce 0x4664c284b8820f 0x2d2c0208055020d 0xd42cc80350082) (w 0x2e00587348083 0x2e00581650081 0x22643398a6f0849 0x1a464a81ef038a)) (q (w 0xae40928ca916c6 0x16fc20987610e36 0x32c202ac0410ac2 0x572031c71d00c6) (w 0x2d8c0538a7105b6 0x158415c81251952 0x15e41e687350082 0x224411a838b0a5a)))) (q (q (q (w 0x1cd2083c04103a6 0x18c083849f1832 0x101c0ed8055024e 0x1f3411f83c309c2) (w 0x22440e881d3006a 0x2c02080cb0a96 0x18e120888280ab 0xb6c16b81690cbe)) (q (w 0x51400c820b037a 0x1e8c10387231962 0x7440e980550ece 0x32c4488297046a) (w 0x152c1e1823f0f9a 0x15842df800b09c2 0x2e01a80410b22 0x2c02ac5990069))) (q (q (w 0x71c3418c9a8017 0x41e2ca87aa8197 0x16443d78b190992 0xd40758ce3069e) (w 0x134458c873e824f 0x167c64d80190362 0x7bc4a48947043e 0x16fc15c8323063e)) (q (w 0x2320a2c11f04ce 0x15840a2871513be 0x4741a787590082 0xc3401a8ce3007a) (w 0x2c39d812701d6 0xd42cc800b08de 0xb1408983268017 0x2c2ef8c1d1196)))))) (q (q (q (q (q (w 0x1c72005c0350082 0x1cd201ec72907e2 0x16a42fa803d026e 0x2c05a873303b6) (w 0x1a546d88348807b 0x25340b885f70b3e 0x2ec3e58883014e 0x32dc1a78277085a)) (q (w 0x1c540308865191a 0x16fc1f080710696 0x2c01a82f5080e 0x1ccc0ed803d0622) (w 0xf639d8741016a 0x106432834f19c5 0xd2046c061107d 0x2c01e8041020a))) (q (q (w 0x1a546b1403d8e82 0xf601e873a8083 0x17fc355802f1279 0x325403480a7079e) (w 0x269c0568cb7027e 0xd420382b9024a 0x1cfa034c7350016 0x1784005873302f6)) (q (w 0x76c0c8806919de 0xa745344069807a 0xd403487590016 0x1cec034803d13f2) (w 0x280c4a6403d80aa 0x1a6310869a80ab 0x26205ac5910edd 0x2d43e582d51772)))) (q (q (q (w 0xd401e8c1d0176 0x5340cd80408133 0x101c4318cb108e2 0x2d641a7842f0376) (w 0x1ccc3e5888305ea 0xd460e80bb0132 0xe2a020c00b007a 0xc9c2458add1b4e)) (q (w 0x1f2c16a80410bc6 0x307405d842f0e66 0x1d02020c035007a 0x177c2f18743159e) (w 0x47c1e68595098a 0x1842c880f90d1a 0x2ec217800b0082 0xf45ac834f183a))) (q (q (w 0x2d2c01a8599006a 0x2e252803d006a 0x1a0a01ec2b90e69 0x2db2020c841166e) (w 0x1cdc1f0809991be 0x2aac25c874508fa 0x2d6005874107c2 0xb32082c00b0e89)) (q (w 0x39a089c18b05f2 0x1141d18379069e 0x47646f84b881cf 0x49e14580e101f9) (w 0x4de3538d1d14a9 0x185209fc02706ed 0x16142c48a7d06b6 0x2cb420681d504c6))))) (q (q (q (q (w 0x12d409b82b70646 0xf3c35386f10706 0x4de6558975096e 0xe0a0a2c09b0bf9) (w 0x32ac23b847d023a 0x5960368126823b 0x1ccc38a86ff09d2 0x8da0bdc4131b3e)) (q (w 0x1fec11b41918266 0x1020ccc4e90e6a 0x11dc23e859b02a2 0x1c540cc87428083) (w 0xf8c255817b0082 0x4146558561023a 0x824199411d816a 0x4f42f380970352))) (q (q (w 0x1fec3a1806d0492 0x90c38a86ff0e6a 0x4dc1e683e3079e 0x41408e84b7096a) (w 0x25e5ec80b50ac2 0x1cda05ac7f90321 0x2d9c0414097812e 0xb744884083881a)) (q (w 0x39e0738126823b 0x2c940428337124d 0xb8c653857113b2 0x102c5fe408585c2) (w 0x1a446068337067a 0x33fa093c24d165a 0x148c35283370d46 0xb8c682804102a2)))) (q (q (q (w 0xb8429a81888083 0x594399413d9822 0x47c254839b1686 0x47c073861c82a3) (w 0x25c257873308e6 0x240c089873e81cf 0x1cd407088030e82 0x1c0a089ccf70e2a)) (q (w 0x12cc1f1896702ca 0x39c399811f0226 0x25c08281510fca 0xb9c43b40e78e2a) (w 0x1d12073c09701ce 0x2c20981251b3e 0x20a089c0e7012e 0x12c438a87350ff6))) (q (q (w 0x1d0a041c0970226 0x10405ac741016a 0x11f42578413010a 0x1cd448885c508ee) (w 0x39c08981050106 0x2d2020c413012e 0xf843a082470c5e 0x47c3fc80410966)) (q (w 0x44c08280830e6a 0x1cdc5ec8715012e 0xf840ff89428083 0x1bd427140838b36) (w 0x3414041877d0eda 0xabc22788411576 0x1d0c042c45b0f9e 0x1d14254858f0bda)))))))) (q (q (q (q (q (q (w 0x30bc39e40978016 0x25e02080970e7e 0x13c09482270e61 0x19cc60485330c72) (w 0x21ec23b8a65176e 0x138468284b90966 0x14ec04c83e1099a 0x2d628483e11602)) (q (w 0x89c05a88770119 0x2c2f98735010a 0x212046c4130952 0x21625485a90bda) (w 0x1ccc046880f0c39 0x2c02080970e8a 0xbcc40785f2811b 0x234058873d0e2a))) (q (q (w 0x1d1439980850e86 0x1d0402084a90016 0x12b41928b6c811b 0x53c3f0409788fa) (w 0x4dc2588098816b 0x302449a4099812e 0xd542c282df062a 0x237c1b98cfd1a8a)) (q (w 0x289c2588099081a 0x25e22c8097026e 0x31ac29f83531185 0x13c0ba81a28133) (w 0x18740708d4081cf 0x1ccc04b8735171a 0x2c228874519ee 0x25e04685610082)))) (q (q (q (w 0x1d1405a8abb0cfd 0x44e02080970016 0x4e209bc99d0e69 0x1d0c3e78735055e) (w 0x44c30e8733026e 0x2c0468745012e 0x181c0b884ba811b 0x114c5928b6d028e)) (q (w 0x302431e409788b2 0x29ec1bd8129009e 0x103435e8097079e 0x13e05880ab1222) (w 0x17145db838910f5 0x2d405580b11222 0xf8425984771a0a 0x21044d68082812f))) (q (q (w 0xe0a041cd05012e 0x11dc2e285c3024e 0xf8c19b8d050966 0x259438b40978d7a) (w 0x44e4c782dd19be 0x1d1402784130239 0x234059800b0826 0x276c2b7404f8082)) (q (w 0x25c2c787431882 0x20c05a873d05c2 0x263c05980ab0226 0x104c02787451222) (w 0x13e020808d0016 0x20e29e821717a5 0x1a0c34c834919f9 0x87c3f686e5029a))))) (q (q (q (q (w 0x93c64d82b5035a 0x115422e859b038e 0x25e0c587de811b 0xfbc088848f0715) (w 0xd6c63240ab8bca 0x2b41a440b386a6 0xad415e865e816b 0x49e4ed81a48227)) (q (w 0x69209bc03306f1 0x21d209cc16f039e 0x4d440c88c91842 0x298c49c84f482a3) (w 0x2d2c3b5416588ee 0x11741df416f8f3e 0x5ee2cd847b08aa 0x11fc3dc897d0409))) (q (q (w 0x2b4c67386c28323 0x2f845f58383014e 0xe0a0ccc0c507c2 0x3146cb8ad317c2) (w 0x62c28084f68353 0x1f3c5f685b48363 0x26cc66741bb8b36 0x74e14584fc838b)) (q (w 0x76e145818b04f9 0x7621a828b0039 0x22a069c0d30745 0x22e14580d9012e) (w 0x1c4a03fc39d00fd 0x299405989a90d2e 0x23bc1f084f508ee 0x7c623b80b2812f)))) (q (q (q (w 0xbb4400820d15c5 0x11ec40d41ff8ee2 0x8260fb84ec840f 0x182a105c4ab15a1) (w 0x2a4a106c27112c2 0x9ca10cc47508f2 0x90467385fd026e 0xf840c482e30cbe)) (q (w 0x1d1409bc24d027a 0x29c41880190e82 0x1cec0f6883102aa 0x26cc09b42258e2a) (w 0x4de05380ad07c2 0xcc6b1422b8e82 0x1cec1158744846b 0x197c65780628457))) (q (q (w 0x11545ef86a680c7 0x3124287866308ba 0x1c5211bc59b056a 0x125a112c2250456) (w 0x20c43c1878f0032 0x4dc3cb422b8162 0x8ac3cd80410986 0x8940c182250082)) (q (w 0x5c0278720826f 0x89409b87230e3e 0x14d46538a8e826f 0x6466883e1027a) (w 0x60e12680a71062 0x1f2c08482410c65 0x284417082ab08ee 0x29c41880190b46)))))) (q (q (q (q (q (w 0x60c3a04225849a 0xf8409e81c48307 0x25e1268cd1012e 0x299209ec97f14c5) (w 0x1d020e2c2411902 0x25e0c18407012e 0x25c0208b890f05 0x1eca04bc7451642)) (q (w 0x180c1538223153e 0x49405680a710fe 0x25e12680971516 0x29c54781df1209) (w 0x60e12688310032 0x9346688b5b0cbd 0x77e29a8c11181a 0x1cea111c1d70699))) (q (q (w 0x25e38a8137012e 0x249c091822d068d 0x1a9c0538ce71902 0x8143338937173a) (w 0x197c33186650c02 0x2ba41168572826f 0xf8467f894509aa 0x8ae2fd869f0cd2)) (q (w 0x1dfc3d7828709f9 0x8f645a847b0ede 0x98c00c822b1b1d 0x2ec4202422b814e) (w 0x56c32184cb0b1a 0x8b45d889fe82b7 0x135426985730b1a 0xde40188ae90672)))) (q (q (q (w 0x56c115804d124e 0x2c41318019014e 0xf8409b85a3049e 0x14ec23e85c68063) (w 0x318422e87f082b7 0xc423d8c57047a 0xf8409b85a302b6 0x363c1ee83828063)) (q (w 0x29c13180190c0e 0x249c26a891a82b7 0x166c131815b009a 0x228c23b847d0b0a) (w 0xc429e8bbd1b5a 0x6c4399403187c2 0x1362115c73f0e7a 0x98c2c4822b0a26))) (q (q (w 0xc4653853310b6 0x36b4102403187c2 0x8b211fc59b0fde 0x17467385730cd6) (w 0x212c08c8c810732 0x133c2b9405d87c2 0x3424337858d045a 0x8ac49383390d4e)) (q (w 0x24dc02e80f70246 0x333c2d182a11a52 0x2c41f089b3047a 0x14cc018825d014e) (w 0x1f5202ec53b0a7a 0x81467389371b62 0x1742cd82b50226 0xc44d9853d0a76))))) (q (w 0x33fa02ec0a707c2 0x11f4531869d072e 0xb045de867d0d0a 0xf844d9823d199e) (w 0x17445182d3047e 0xc61f080311366 0x1d0202ec0eb0405 0x18c0970062))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,30830006724629745713348627),(3,220453289377796),(4,100609676443681),(5,2089175),(10,31133049948863736154619920),(11,712789),(14,1013427026428895272),(15,64986515060305552884154408),(16,990910679572848773),(17,572025328839942191),(20,17114726612),(21,8412152194057900466201),(22,9372026980913873535142),(23,309515537153829871254816047108),(24,345766766175183149732050991370103364583449),(26,2089172),(27,139102583701558),(28,12953264180),(29,631422266339431771251239469097),(30,105561505374261),(31,69521425955105633276846121),(32,968390474627194920),(33,4611978786491718869033),(35,1153061708313141441),(36,62127104729095),(37,14942245532064094142489),(39,968390474627457077),(42,2555863408689866828652165233737750),(43,2292159900424426170606615120723977),(44,20771479584135307931550253823977357336),(45,508929300431577105),(46,1040449724376080424),(49,16948833462204113462208488191410880516),(50,968374536943902772),(51,84121834545192),(52,2662677),(53,84121834528808),(54,84122371432488),(55,131951059804241),(56,7584096261),(57,69521167687164059169529896),(58,1787967539536666642),(59,38388006873149258003284014),(60,563017030543646797),(61,21104030036372685446239567487525290016),(62,29016581002621219397222404),(63,5192893615759910283117138451660932),(64,38388006895683750760710169),(65,572019281592967209),(66,628946080192186055406903541813),(67,1967616586453945731687391428812817),(68,53882311630898),(69,9408920465209780543528),(70,2576175538527085525350891032846377),(71,309519165554809381203885752345),(72,47832917008403),(73,307038751856827609554493038645),(74,38387933104204405648506956),(75,76775644991574216284741672),(76,69825901371471),(78,2028401911310838193864330094723078),(79,37782031208729609245204504),(80,155037179535383),(82,118209782169747),(85,76473450434700800018809047),(89,3800434644936837996569),(90,97926681115943859833446425),(92,14942245535912384790553),(94,30225174866423560580309015),(95,572024230469156911),(101,309518863434048459936100737077),(103,2751774725),(105,824242854582886440),(106,9371972926716114599996),(111,2535603291679657116643798167175212),(113,572019282331172911),(114,123709555400851),(115,56627600588807),(116,12952436760),(118,968374534258720808),(125,8560118003803140194344),(130,1761406),(131,138552760303716),(133,37783064370525570110726185),(134,1416249785051858071799064795492179242675150872),(135,1015895),(136,9445872500154771898583),(137,1783494176009527342),(140,37480279454750158468251680),(141,490921499461754888),(142,4685860351023786680373),(147,2271788349465137299205109686861832),(149,279253416017141785),(150,53332488495121),(155,172882219708829406786756498136290809937945),(156,572013780679335944),(157,1085491218207932468),(158,14942434725583399936070),(159,38487470694407),(162,218254601666564),(168,9445746395516713492633),(171,2069055869756940962659333069717544),(172,2069055868850246566422063412977688),(173,1260141844077140479313907547922336570021191686),(174,277313379838514095941587451913),(175,95118829191208),(176,38388006958739093010702380),(177,846777893941313576),(178,1010281480482142292326591766623),(179,2535581001202573302387110565978136),(183,8486470664931112648758),(187,158475065629483205501621837831),(189,2576175538829316980256198869073964),(193,2576145825244694365387993024675865),(194,572013784303329327),(195,1026875694917255192),(196,279805280065843718887833927705),(197,127005875298344),(198,127005875363990),(199,1044962121572868231),(200,314474552268048816757071593516),(201,347124904251054836818626893900585550282777),(202,2843688055824512944261049017090734682190184473),(203,864792845494951977),(204,2292152474295569143315033158492185),(206,14228324405),(207,237713202851774116047855476780),(212,240188780698930505336469495833),(213,9445818456958840610969),(214,110016861775403971802210345),(215,101716033871912),(216,1071983720276615208),(217,97317853143080),(218,69823399006939383589814312),(219,128104178720808),(220,128105520898088),(221,38388006891177951573426236),(222,8560118009300832780328),(223,170159960570687326689360508631059458727960),(224,8560118009300832550952),(225,8560118009300698333224),(226,2576106208745401009439115808145412),(228,6241755206),(229,4686035998006323879961),(230,65289927183388373549121576),(231,69825900978223),(233,69822218280196380820168744),(236,38388006967750691788636218),(237,1040432129505411112),(238,2535603291981925487562397982302249),(239,38387564200826136401641497),(240,68727664771117),(241,980482665629869768148489871384),(242,6788964831207721967668),(243,77078319244940828349309135),(244,9445746381770670342309),(246,1744996),(248,314467903397437900576086466585),(250,30239925592079),(252,563000536124137532),(255,5192891139275221143031588460675126),(256,1044962119425335471),(258,2361467000100808409132),(259,38387195238940656766492694),(260,499956190064197679),(261,247617327813501966341865308230),(262,1967609156697905367639404285624342),(263,1153027619828146228),(266,1819489987813892140),(268,311994743623349234970693132364),(269,1576329145255452749),(271,68723436593188),(273,62129789444141),(274,38386973711363192876605465),(276,8855477549019665997841),(277,1071912793118523432),(281,106114751782952),(282,97926681115923514774315012),(283,2576175538829464572208891725987884),(284,1393950399487433887375910630352435509201272836),(285,106114751766568),(290,106114751537192),(291,132504104607784),(293,62128245579783),(298,76170813164884432853049385),(300,69827377356839),(301,534848132125961283850170671157),(306,103366442385460),(308,255041944627725441412058374148),(315,37782658352987170354241561),(320,106115288719412),(321,101717106917416),(322,101717107744820),(323,106115288719400),(325,101717107744808),(326,106115287646248),(327,77077913376038250873282585),(328,101715093651496),(329,3210026235790281318447),(330,4686036006805437079607),(332,833265996822650921),(334,864792843481686057),(337,33539064520726),(339,1819489987679658030),(340,29319956398883712532529156),(353,572024230469533743),(355,633902378027517761154663850016),(356,88859811125191751070040070),(357,139100905914420),(359,51132458631176),(360,1071984270165590056),(361,69826370838587),(370,314474553042879639991171342361),(372,140203907670241),(376,61026586763311),(378,562980193548214313),(379,309521886228271399666941878297),(382,314474552710833739215743172652),(383,69825297276990),(385,12819292332),(386,9408924972107942797352),(388,572025876515356719),(389,563000534983155748),(397,123616428434603792144596998),(407,20771479574223626224264158461368246276),(408,77380661164109204261437480),(413,563017027993190445),(415,14610384318460303433760),(417,1842040971433844782),(418,572025879065714767),(421,4169324478868675223593),(430,97927603583770077453402161),(431,4685936918815997894663),(432,982955222011103912747275059204),(434,72846340790326953545629736),(447,463926289104052231),(449,224306412503116),(451,65289853135177458309832745),(463,109414159147143),(464,77077544427636638461911080),(465,84122438541352),(467,454910296910757896),(469,69827377635407),(470,56628070391815),(472,68010010318065780465770537),(476,69826572378191),(478,247725470450524196),(481,132506789404712),(483,33854018585813373099032620),(484,972895727280857221),(485,563000534513369133),(490,31133455804254404632264708),(499,1148541614736023735),(500,20771215915286340538450540156099559448),(501,123709689569425),(506,2398355982997856133142),(507,4612140932572455116853),(508,8855450585157538005196),(509,572019282331312175),(511,8523409191831235911884),(516,314474553042879642188718202902),(522,11602063208965356537582268313438129224910480195628),(523,4686031508153813434415),(529,4686035973815725793288),(540,20937876514616649996771352375047036953),(542,1148541613997826141),(545,255041340054112651657076809753),(546,10847144930335655264275),(547,572019281996062807),(551,563003285439995957),(561,1000293939306824141793743487026),(564,1139534415212847257),(578,118478530806414892184436742),(580,1013430327111753878),(582,9445746396066469290144),(586,20937876514619975096159613612529623048),(595,9408924972111030304961),(606,1139534415010627648),(608,8301994206005082398760),(609,38386973832958183658029081),(611,77380144799408472895103136),(619,563017027187785773),(621,139103321989173),(622,8215282099975579702837564225994828),(628,10805780496),(636,70126220757660545743331415),(638,69822255308792517060386856),(640,128108608659496),(641,215426957303318770511025160196),(642,2535578529552997117917126090424328),(643,215426956307248636475016888324),(645,170159960874955659905719694355698410659865),(646,26391030841349),(655,2535556246633323030260554492166148),(657,14905541237433698803765),(658,572025879736991852),(663,314455812589526081664652034054),(664,633901471333153050184327233708),(668,224855832338438),(675,2555860942179922658157415312334866),(676,968378385771470900),(679,9408884439713376944262),(683,378322711275036678),(684,25389729855899471699968023),(687,2576175541549400078894363406999606),(698,562985691106377760),(699,4685936895723972141081),(715,1876020),(716,1744948),(723,14905541237437054328885),(725,9445746396616225120416),(727,12953329760),(732,4575080794195117875246),(736,38388006963242141405921340),(740,563005485335617581),(763,213856219611140),(764,4685981954812271927321),(765,216055242866692),(766,218254266122244),(767,38487470710809),(768,213858904293420),(769,222652312633348),(770,3318039),(771,224851335888900),(772,2555860939762476887834575279169540),(775,1157494381789184064),(776,88859848194340626935234600),(777,8892344059559316553780),(781,3252501),(787,3252503),(788,14499703845221684592716),(789,1157557610485874752),(790,37782363340203724858834988),(795,3350811),(799,3318049),(800,3350817),(802,118781573913544846685339688),(803,3252517),(804,10805780576),(805,28412966872745219692101636),(809,3252519),(810,563003834994483255),(811,140200014716968),(812,3350823),(813,216057927548972),(814,215423027224516386889220169746),(815,217707194990636),(816,38083524775852071021019158),(817,222105241501740),(818,224854020571180),(824,3350833),(827,4686035998007196393489),(828,216060075294796),(829,2069021205924277774537687931355140),(838,43985163067417),(843,3252549),(844,3318085),(849,3318087),(851,222657145061452),(852,14757823148216879308818),(853,217709342736460),(854,218259904036963),(855,224307217989731),(856,222108194734179),(858,53331011706888),(859,495452588557656105),(860,4612235519709501988897),(862,53330877685777),(866,3318109),(871,3318111),(874,454900949786730537),(875,138542827675701),(879,1787976885586771972),(884,38387527302855832113430532),(887,508960088569397265),(891,563009333223759925),(894,101709120864280),(900,572024226576769071),(903,1148544911525994536),(904,1013432525932642388),(907,19647295310230786880356356),(908,38386715538020300755558444),(918,2072628),(919,15052993570293917220868),(933,309510702373046261654355296300),(935,3800475183379724541977),(936,391835709717291015),(940,999917329071923353),(941,633901470742776165685137473600),(943,17114603713),(953,9445881510652964077758),(973,139652339761278),(978,307042983466207710022134759492),(987,56631157776466),(988,69827377741886),(991,572024230267854903),(992,56631157776406),(993,56628540219439),(994,68009936535594184767217704),(995,27204041017110589860069415),(996,572019281391788079),(997,34088551882774),(999,69827377725500),(1000,10268893316),(1001,1134995625105686592),(1002,3320765255823988736044),(1003,3542202753600629358668),(1005,1148541614803321025),(1008,55531511914532),(1010,833201119059836952),(1011,69827377872990),(1012,15101255833),(1013,270246217769164845),(1014,454896551270432809),(1015,69827377872958),(1017,2875675),(1019,31133308234818612279812121),(1020,106115288473640),(1023,70126220505421030774784055),(1026,14905541230836763238432),(1028,16980385985),(1029,571992890495336480),(1030,1002769818758124531896023425049),(1033,7822144650911939199040),(1038,571992889958408224),(1040,9445881507353825247385),(1041,572019281996005438),(1042,572019281996062790),(1044,100615582834820),(1045,571992890495352870),(1046,47832447131655),(1047,33854018585810625662386222),(1048,32989040255012),(1049,2140029502323630850052),(1050,7969952775290217078844),(1051,572010484829143110),(1052,34088551882790),(1056,69827377856604),(1057,571992890495377446),(1058,1315106069726691365),(1060,8855464076159572877366),(1061,62128917282848),(1062,633898146676441616215547707565),(1064,563017031214440493),(1065,4686036000755103006775),(1068,1736791),(1069,62127776047141),(1070,4169419075903608242180),(1071,1026920776303419446),(1072,68727664648261),(1073,65289853135170858824146985),(1074,508960088904769561),(1075,70126220505419381507285014),(1076,77379554359468629978980392),(1077,139103522553943),(1079,68725651431484),(1087,30238717452295),(1088,314473646348514927369418973228),(1089,30240126844950),(1090,47832446869511),(1093,454892702577008665),(1095,454892702174330905),(1097,8523260544995784310824),(1098,1035946675980648582),(1099,563017031214342189),(1101,436884902009708561),(1102,2576175538527306746652243173515286),(1103,37782510954693658648248345),(1104,26391030841369),(1105,62129789829217),(1106,495452589698629654),(1107,968391030826533017),(1108,77380661164111953577377937),(1109,62127104794641),(1110,572024230469492830),(1111,1040455223477985487),(1114,2072663),(1115,436884902144081945),(1117,69521425955105634350530710),(1118,38387490413869084560539692),(1119,55617339782629798798172247),(1122,43985028784153),(1123,123153624596567),(1125,9445818456958974992544),(1126,563017031214735420),(1127,33853465129440271045009424),(1129,118761551593565),(1130,62126970511368),(1131,77380144655277889710121120),(1132,6788964824610383765556),(1133,56631627538470),(1136,121504558719036),(1137,109408319979558),(1138,4686036001306335174700),(1139,1013431976379195542),(1141,572013783833829431),(1142,56630687973398),(1143,572025879736934494),(1144,30226466282644251840389124),(1146,1013431976378949785),(1147,574473998380472134501881274390),(1148,4612194980714175127593),(1150,60480052453414),(1157,47834259382294),(1158,1148524020133732502),(1159,9445746381770670342316),(1160,387356301359243317),(1164,20937876514619975096159613612529664041),(1167,4612194980714644938793),(1168,508960090381361177),(1170,3136320334185749331972),(1171,62128917086216),(1172,56631425687559),(1173,4612194980715181908021),(1175,31131979875570177766735876),(1176,4575067281746565644332),(1179,69825498669118),(1180,1837530776884428881),(1182,14647165200672710238212),(1186,3173083187703512612868),(1188,562985691106353184),(1189,563017031214538822),(1190,4648867771589467684908),(1191,37782953708079925550268453),(1192,4685972947612547407904),(1193,14429937811),(1194,572019281995890735),(1197,37480722248671019093557292),(1199,15089819488501457166344),(1200,53332421566486),(1201,15089819488502061203481),(1202,34088551882759),(1204,69825095983126),(1205,34088551653395),(1206,118210453495860),(1208,25389656068923175989297158),(1210,572010485097603104),(1211,51682885427219),(1212,2089338270595290063989420543066116),(1214,69827377741871),(1215,69827377602630),(1219,53332018831430),(1220,3468379745206075965444),(1221,69822679752751),(1222,15089684372816524361732),(1223,571987392802971689),(1224,454910296977645593),(1225,391843407506776071),(1226,21103786592985056144139077716493352964),(1227,508966136890007593),(1229,33854018585804027250196524),(1232,105560699969577),(1233,37781071932996831668412441),(1235,22542136057878),(1237,37782916774043436552929324),(1238,68725651234869),(1239,247606143699950350403966746630),(1241,62127776178221),(1242,454896551404675113),(1243,572025879736918076),(1244,1148519072331514009),(1245,69827176046639),(1248,69825296998447),(1249,972895723387936791),(1250,170161456479554950114239618792342096896044),(1251,572024229395554336),(1254,463901001746030614),(1256,1040457421293019176),(1257,59380406648917),(1258,56631157776435),(1261,33852284393686771224117264),(1262,572025879065534511),(1264,1148550411634614491),(1268,37782510954677715259981856),(1270,118210252169382),(1272,60480052510807),(1273,572025876515348512),(1275,1787985682753593353),(1277,4685936903971114770473),(1280,59380540940324),(1282,4685968447310448222249),(1284,68726255427661),(1285,68725651284027),(1286,688378080897443154994013593618),(1287,633902376145341804362129260566),(1288,69825297080375),(1290,2662705),(1291,53332153065480),(1292,68726255362056),(1293,56631426277455),(1295,35738289020960),(1298,55531042119757),(1299,69825297129531),(1300,463918594066292761),(1303,15053106167432971141196),(1307,563017030409134125),(1308,787368252881775604444546121774),(1309,4685981958111276490793),(1310,572024229395554366),(1313,141303418986622),(1319,4685981958108659130390),(1323,50583642480708),(1325,508962289739964421),(1329,1824027674583752780),(1330,1783495277937418316),(1331,14967038156),(1335,53332622712849),(1338,68726725288027),(1339,562985690569449504),(1340,549710667369639997507639894057),(1341,53331616104480),(1342,110621398517234025747955790),(1345,68726255534157),(1346,10847149437785720930344),(1349,463906499438460975),(1354,1787976884513071108),(1356,563017030878896181),(1357,33853944789819433645621292),(1359,4685909879624235933721),(1362,8486475169634144428182),(1363,8486515702584237539465),(1364,563017579560869933),(1365,62128917299232),(1367,62129319985231),(1368,972878685320454276),(1369,56630687481875),(1370,38085295888482371839295534),(1374,62128917299292),(1376,37480832969667857997201445),(1377,1842020078028251140),(1378,28413077566733106960080900),(1379,62126970576913),(1380,1040450275608289415),(1382,391858252256043033),(1385,224853684854790),(1386,463918594938707993),(1387,1463717709329129476),(1389,314474552489441285133971152949),(1392,972895729965531289),(1393,1153061708313141438),(1394,4686035998007800373303),(1396,53327991848977),(1398,572025879736934462),(1399,1148541614803255489),(1400,118207836004499),(1402,571992890830938160),(1403,1153061706366836926),(1405,571992890495352854),(1406,571992890495377430),(1409,562985691106394148),(1414,120411020517526),(1417,292768064666279959),(1422,314474552969038610054706028588),(1423,255035295166724126634533765124),(1425,1837528577726980174),(1427,88859848212345678522023942),(1428,4169428084752600719385),(1432,2535603286540910613948541442342918),(1435,563017029805056045),(1440,391858251249369095),(1441,79171347292193),(1445,123709488275639),(1446,27204004159657838140555282),(1449,563017030140862524),(1450,572025879535558743),(1452,1013431976379195590),(1457,436884902009765913),(1460,59928753053704),(1462,1837521980522930254),(1463,463926290647785513),(1464,37782363308648837968609284),(1465,13429734148748914237484),(1466,463893304023654407),(1468,56630687965263),(1470,56630687506451),(1471,33539064520742),(1472,4575224923128834031670),(1473,60480052543575),(1474,60480052568151),(1479,69827377619015),(1480,4649011904371877331020),(1482,47832447107091),(1485,360325357074841618),(1486,572019281593229374),(1492,117661972742198),(1493,1040450275608043655),(1497,62127776063527),(1501,84023517582450822507331602),(1503,117661972824128),(1504,38386900045993434027507756),(1505,1967626491485306554723745220673542),(1507,30829305680793252013326340),(1508,69825901322327),(1510,1134986279256858705),(1512,17531416839961858464342022),(1514,572017632325853246),(1516,14227513369),(1517,3542193746401240399948),(1518,3542193743102302847003),(1519,572024230469533775),(1521,69824827506767),(1522,51133398310982),(1524,234200376306352132),(1525,1783478785128718412),(1528,391847256133115929),(1529,572025878663061566),(1530,117661570228361),(1531,65289853135170859092639781),(1532,454892702644117512),(1534,302088200883787143912926838834),(1535,463904850171043881),(1538,2271877492634384626566694634569744),(1540,218258762801158),(1544,69826370822199),(1545,972878685320454291),(1546,68727060734029),(1549,572008833883758630),(1551,454899300049502253),(1558,1842007985816510510),(1559,463926292661051433),(1560,25993934493259411985842180),(1561,59927746158624),(1562,436884902143983641),(1564,68726725238869),(1567,26391030824985),(1568,572025875844210733),(1571,222656809082886),(1572,572025879736918108),(1574,4612194981816908029993),(1575,69827377856572),(1576,563009333156831302),(1577,4686036006804967137335),(1578,314474553005990655443782287404),(1581,118761550749765),(1583,255033179546553315131432206361),(1587,67625804152854),(1589,572024229798355023),(1590,30226244885681618611650564),(1594,68726255476821),(1595,572025879736737840),(1596,216057591832582),(1600,53331481591816),(1602,69826370871355),(1603,1824010629938421776),(1604,563017030879060045),(1605,572019280452378672),(1607,283753167957860360),(1609,508942496182009897),(1610,68725986926624),(1611,68726725271643),(1612,572025878931587117),(1613,68726724976693),(1619,62129789599789),(1621,53332018831392),(1622,68725852823612),(1623,30829748429675369062522886),(1624,562985691240636452),(1625,21442624430087),(1626,563017031214809165),(1628,4686036000755102965813),(1630,1819524072808636460),(1631,123314012683421475182051360),(1635,633893310382759229058416877628),(1636,9445818456958974992577),(1638,1085491219684565185),(1639,4575080794195117850668),(1640,572013781216280623),(1641,2576175538829464567721237097857100),(1642,4685756755037546512428),(1643,563012081197359145),(1644,56630687752199),(1650,105014568083509),(1651,218254735982601),(1652,118478493705750165850341382),(1654,319784162456428548),(1658,255036504203215198506912636946),(1659,138552692973661),(1663,12027736550504988786756),(1664,123616465476733266517180420),(1670,139104327958615),(1673,1148550411634614455),(1675,117661972430864),(1676,3173159765939943784452),(1680,53332153065504),(1681,10625612839375056601097),(1683,2535541388028047405901083754987552),(1684,69825297096763),(1686,106115221610662),(1689,1753300),(1690,3221561349),(1693,4686036000755103023157),(1695,38388006891177951707627582),(1700,2535603291982183741980529763196974),(1703,4686035973815725793318),(1706,139103657705574),(1707,1745020),(1712,56629546967087),(1713,11953940565910712549380),(1716,572025878663061551),(1717,4169450601101000327247),(1721,1010196855121254340687550840876),(1724,563017030140936269),(1725,563017029201076269),(1726,571990141984759834),(1729,1144030862040801305),(1730,126458065109079),(1736,314470925711986937148620578848),(1737,16948752297899146146178560586592354308),(1742,30528586971505176942649382),(1744,2287643987311497232388),(1745,309501634506904309066553769988),(1746,309519165370229344977742381060),(1748,37782141857665005685907481),(1749,1765463834782605328),(1751,314474553079579449162203340806),(1752,563017031214538760),(1754,69827377618952),(1756,9297717512285738139702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2703233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f4351839519fd 0x17e455588051b22 0x1d0409283e11242 0xde2018c7450062) (w 0x56a101c35b009a 0x93c4568c6b08ee 0x329c4aa81370b46 0x4de1f082030a6a)) (q (w 0xb4c667820515d9 0x14d44aa8ca7026e 0x364209bc74107c2 0x248455588a30732) (w 0x4dc3a081250a6a 0x1cec04b80310e8a 0x71455540318e2a 0x2f6204bc061134e))) (q (q (w 0x268a09bc7430b22 0x2c449e415b844a 0x36c413b815b0226 0x1c404b81370b36) (w 0xc40418061124e 0x13c39b40978e66 0x22d439c859102b7 0x2b447841c58e86)) (q (w 0x2af422a81dd83ba 0x166c0308db1124e 0x772101c865171e 0x36c45c7820308ee) (w 0x99c0e2859b010a 0x1844938865012e 0x1cec3a087450062 0x180c11a81a28063)))) (q (q (q (w 0x16dc33182610d32 0x323c05f4085935a 0xc438a4097842e 0x1d0c2c880288063) (w 0x64c0ca40bf8062 0x16a400587950eca 0x6620c9caab08e6 0x212c22a8aab192a)) (q (w 0xc405f81930e66 0x65600587388327 0x62406283cb00a9 0x26b409283e1049a) (w 0x6542df84ad0e66 0x15601880bf0326 0x2af422a845d0351 0x2fc0ca80550e66))) (q (q (w 0x1c3c39a40558062 0xc40ca808f0e7e 0x1cf202ac0bf00aa 0x1543a0408f8a1e) (w 0x6266aa87ae80ab 0x268a0c9c8d31359 0x1d920ccc3e10696 0x1ce20ccc1990872)) (q (w 0x64c0cc82670872 0x16fc4938335017e 0x2c21d8029080e 0x15602a80610062) (w 0x1d4444f80a70551 0xc6a0ccc0ad192a 0x2b141c18359029a 0x12c422e845506f2))))) (q (q (q (q (w 0x6640308a17095a 0x15602a87408353 0xbdc19f80f518cd 0x2ca41bc847513ee) (w 0x1ce43a0835707c2 0x154018800b017e 0x21fc63c8ce88063 0x2e4202ac24d018a)) (q (w 0x10841e883d90802 0x7cc32e8379159a 0x2fc405380f71106 0xc439d40bf818a) (w 0xd441e8868c8063 0x100444b89c481eb 0x2b343e08c67155e 0xd5c0628bf10e9e))) (q (q (w 0xd5c50787c0838b 0xc6018871483bb 0xf2c28a81e30ae5 0x26242568beb135a) (w 0xd8431e81290496 0x78e1f0824d00e2 0x107c33081bf1061 0x141c0b380c71216)) (q (w 0xf8466b824d00e2 0x6fe2c88db882cf 0x10aa101c0b10f19 0x36bc031422d869e) (w 0x225c43f80ad0e12 0x143c11542358b36 0x7ac4dd80e30aba 0x2d2c39940e38b36)))) (q (q (q (w 0x8ae3a2823503d7 0x148c0198049190d 0x3c44418271178e 0x166c38480ad014e) (w 0x12a43a28049849a 0x22ac1a78b58847b 0x18fc3dc812f08e6 0x8fe2548663040a)) (q (w 0xcd43228ac71b55 0x8fc15a8193136e 0x22bc2cd889701c6 0x12a4115823d02de) (w 0x1743b840e3885e 0x12a411e816f01c6 0x16aa071c7350456 0x17bc3a287cf08a2))) (q (q (w 0x16a407183110572 0x38e115811f085e 0x19945c78b230fcd 0x1f3c34c835d0aca) (w 0x2a642ba89f30612 0x166c44b82b90b4e 0x38e071873882df 0x1cca024ccb90091)) (q (w 0x1cd402ec73f00ba 0x5ba0c9c137046a 0x360c09b81930162 0x64e018813701c6) (w 0x64c39a804900b9 0x17609b80310952 0x1c1421f83eb198d 0x31dc3a581bb0e22)))))) (q (q (q (q (q (w 0x17bc184831705b2 0xae40908d3b0d72 0x166c44b805d0622 0x4dc07185a90952) (w 0x360c0c9811f0062 0x34cc018813701c6 0x17609b803101c6 0x104419a822d0bfd)) (q (w 0x11ac1ff873e81c7 0x2f64217848901c6 0x38e03080f90176 0x9c46d181710a5d) (w 0x2b405380f11106 0x38c0f58193849a 0x1d1409b805d0062 0x68c12f808880bb))) (q (q (w 0x1b146b1803308c2 0x198c34b86ad0bfa 0x21405380610cbe 0x29c0308db1112e) (w 0x1ce402e8bd881c7 0x16440ef8db880bb 0x6fa09bc4070952 0x4dc0e382230306)) (q (w 0x4de20385350952 0xf441ec80951045 0x2564aa8023082e 0x12a404a813717b1) (w 0x1e3204ac05d0062 0x20946b14137897a 0x29c07b860306b6 0x198c34c80b1015a)))) (q (q (q (w 0x1d120c1c535190a 0x15c1bc4095812a 0x23bc3eb80b30756 0x1494287859b196a) (w 0x6fe05380b10a6a 0xd6c1b7894501f1 0xad410289551ac2 0x5bc0ef81bf195a)) (q (w 0x2bb405880ad014e 0x88e2cd889711de 0x166c44b89dd0305 0xd6c03e41838446) (w 0x8144aa8d6107ca 0x29c0df8cad056a 0x88c0c181df015a 0x2bb4477859b112e))) (q (q (w 0xc404a84a90e8a 0x5d4277405d80ba 0x65402e407d86b6 0x1ed204ac10f00bb) (w 0x5d6209879b0b22 0x1520c1c0f30e5d 0x1b7c1bb40498092 0x36ba0cac8f10d56)) (q (w 0x225c4b481910186 0x36c40ca41918b36 0x145416141bf802e 0x339c6d786ab0cbe) (w 0x77e2cd8897009a 0x77c6d88cd3037d 0x166c00b80490322 0x1ac404440498772))))) (q (q (q (q (w 0x6fc071880d049e 0x29c0568017010a 0x36c404b88970772 0x3522044c59b00c2) (w 0x143c017885d192e 0x18404b8db10112 0x166c05380ad0092 0x20343e740498772)) (q (w 0xae42d3816f0d72 0x1262cd80170092 0xde202ac0bf00a9 0x28645ed835107a2) (w 0x145424a4089802e 0x6fc0ca859f07b2 0x25e07a8061002e 0x11840448ce70d81))) (q (q (w 0x233419c86f70b3a 0xae400b892b0a1e 0x12a402487448113 0x12602e80950062) (w 0x2f244bf8057037d 0x5c2cd83b9088e 0x2b5c6b1405786ae 0x12402b8744817f)) (q (w 0x17405680a7012a 0x11e2f180468093 0x154399870f0e7d 0x1cf202ac5bf0952) (w 0xa439a85950112 0xc425480a700aa 0x15604a805d0092 0x15439f82290dfd)))) (q (q (q (w 0xfac21e85b680af 0x247c04b843f0b3a 0x16fc14c88a9055e 0x50c2f180a7015a) (w 0x1dcc2358aee81c7 0x38c1f382fb07d6 0x1542f180570e7e 0x1740248029012a)) (q (w 0x2b0c35740298062 0x1004656841d0b1a 0x98412f80970b3a 0x2b40308c3f17f2) (w 0x15401489a1014e 0x25402e80490b7e 0x7fc05d81dc8053 0x71427085bf0602))) (q (q (w 0x12a402e80950052 0xcc401880490bc6 0x178c37f8143048a 0xd5c45580310092) (w 0x2f6a02ac05d0052 0x32b443785371296 0x1f0447688a518ce 0x2fa02bc357002e)) (q (w 0x2b40c1409781e6 0x1cd4061808915a6 0x2df400b803d00ae 0xc4254805506ae) (w 0x156014809500ba 0x15a44d68cf511f9 0x31445f288970ac6 0xf643fb8b910b3a))))))) (q (q (q (q (q (q (w 0x15456a80f50d1a 0x254014835716fa 0x12a402e80490b7e 0x1fba014c7410062) (w 0xc610287b9078e 0x218409783db06e9 0x26b437381ac8093 0x1564168da915a6)) (q (w 0x98412f816d1661 0x26ec2408c3f034a 0x166c053806112fa 0xe6440686e480af) (w 0x2140188c9b035a 0x29c056805500c2 0x1ba202ec0570b36 0xbc50c821f1782))) (q (q (w 0x15c211805d029e 0xbe05380ad00c2 0x162c4d683cb05f9 0x27dc6808bdb032a) (w 0x25fc3558383015a 0x2df41ab83451792 0xa6014871480af 0x100c063896917f9)) (q (w 0x20c428a814d132a 0x1762cd824d189e 0x17202cc26100b1 0x1661dc8059123e) (w 0x1762f58cc90e71 0x1ce2042cd570339 0x63c00f4089820a 0x91c1438365037a)))) (q (q (q (w 0x1cd400fc18b0786 0x3e468c8376812b 0x38e5a58bd8817f 0x3ce08285910f31) (w 0x1e220a1c18b09f1 0x2b46c9416d809e 0x53c053888f00c2 0x60e027878c82df)) (q (w 0x19ea0c7c0ad0dd1 0x11dc58e41918b16 0x32544e38a7d0a8a 0x31e437541958b36) (w 0x1c24620819510fe 0xeac53e41bf8b36 0xcc4bf837914c6 0x199403186f301ee))) (q (q (w 0x1f2c44182e10a46 0x31040df80f1015a 0x21439d859b0e12 0x253a031c0290ac2) (w 0x146c62741c5969a 0x18c39941dd857a 0x1cfc04a873880c7 0x27b20efc1cb012b)) (q (w 0x7c3bb8d3b05aa 0x77c3cf87910316 0x7e042802900c6 0xc2031c193037d) (w 0x108c0a7888b043e 0x18c399419380c2 0x7c04280290ac2 0x9640d240638e76))))) (q (q (q (q (w 0x2320dfc59b1376 0x72c01889ad089e 0xc603081bf0846 0x1e7405885950f09) (w 0x64e2b080310326 0x34ec14e82d504f5 0x99c07581930622 0xc43c88029010a)) (q (w 0x158400f806304ce 0x232a00fc0850052 0x1cd42f580318b5e 0x32e4031c19d0952) (w 0x1ce40148085003e 0x254014419d8e66 0x32b44404095833a 0x199436384610702))) (q (q (w 0xb642ca8793146e 0x2c407187831a76 0x2a643e783090732 0x15840ce80950572) (w 0x12a4042859b0052 0x18c39c4095803e 0x5ba00fc01f0052 0xb6454d8bf9062e)) (q (w 0x2a6469d87cf0732 0x674133801f0572 0x2540308423037e 0x2142cd80290ac2) (w 0x18fc0268048803f 0x32cc32e8481033e 0x220c0c785230c06 0x1c2405680a712d2)))) (q (q (q (w 0x130c62080c517e2 0xa42b087330b36 0x13f2024c01f010a 0xa1c39d873f08f6) (w 0x224c1e184f880c7 0x18c133877b0eee 0x18e0248029003e 0xf0c0c581e90379)) (q (w 0x17ac12382870e7e 0xa402480630e6a 0x158402a81928093 0x12a400b802e80c7) (w 0x7c042804900c6 0x1e72017c0290ac2 0x32f451b80498b2a 0x34ec0e5880d0f0a))) (q (q (w 0x2a6415c87cf0732 0x6ea031c0b10b36 0x3c42c5896917c6 0x203465e894909ae) (w 0xae43e783991a76 0x18c254859b1532 0x21400f802f0162 0xa3a017c089003f)) (q (w 0xf0c2a582d10786 0x1d1401780290e7e 0x53c2824063803e 0x1cd4253873c812b) (w 0x48c4d680950052 0x1cec03081990352 0x154209873f0e8a 0x18c2b0801f005e)))))) (q (q (q (q (q (w 0x1d8204ac029010a 0x1d142a58d13008e 0x158402a80950e7e 0x18c00f80850052) (w 0x4940cc4047805e 0x53c0c887ec812b 0x344c01d8ae281c7 0x38c3a285df0a96)) (q (w 0x29c39f80950e76 0x11c15c8055015a 0x7c017806300c2 0x7e0148561010a) (w 0x1cec39c8d570081 0x136c02e8202805f 0x2aa017c02f0052 0xbc39a403b88da))) (q (q (w 0x11e15a8224805f 0x334402ac24d18bd 0x11e0238c41049a 0x35f41cc853f17b9) (w 0xad464d89ad1822 0x310402380b100aa 0x4f2023c24d19a2 0x81430187b906b6)) (q (w 0x218446240558cc6 0x358202ec3d7192a 0x15043f787e703e2 0x32a031c59b00ba) (w 0x326c4d68455038a 0x1d2042c24f043e 0x115405986ab11e2 0x2c463581dd166e)))) (q (q (q (w 0x166c02e80a7015a 0x31ac031808500aa 0x17405380ad0162 0xbc02380558b36) (w 0x1cec0148561003e 0x2c40188736805f 0xbc25487390bd6 0xbe04487350052)) (q (w 0xc60e782df1869 0x2b454f887f0e2d 0x11e0188125014e 0x2fc4bc86990691) (w 0x57416c8cbd1902 0x2b40588b63116e 0x11c0188125014e 0xd6c1bf8d6280bb))) (q (q (w 0x197c34c860319ce 0x17415882a700c7 0x49405380ad0162 0xdbc4a8405d8062) (w 0x19440bf8b2709d6 0x3e2026c04d18f2 0x98c2c4804d07aa 0xadc50f8b6303aa)) (q (w 0x29c056804700ba 0x2c4a018c031024a 0xb7457d89650e2e 0x29c056824d19a2) (w 0x1361ad8d62808f 0x25e402ec6990c06 0x8c16c8cbd02ba 0x198a03ac31f0646))))) (q (q (q (q (w 0x8c190406380c6 0x8e1588063039e 0x1ce439d81eb0e6d 0xbc01880b1008e) (w 0x2240148561003e 0x231c6ab8136805f 0x1f0429f8bc28063 0x2df423d835f13e2)) (q (w 0x15c01840479792 0x1dba018c017008e 0x8c03a4037806e 0x162c04b88ec8047) (w 0xc8c0ea82631402 0x2df401182b71866 0x5c0238057015a 0x1204467402386ae))) (q (q (w 0x3dc3e0837706f2 0x11c011812101e2 0xd5c2b08bc90062 0x100450d85468047) (w 0x2b343e088a51ac2 0xd5c0628bf10e9e 0x8242a3403196fa 0x22942c384010766)) (q (w 0x2df41ab87c111da 0x25c63c8484808f 0x2b401880470186 0x5c1ab85610046) (w 0x8e00f8029005e 0xdfc05a8a150461 0x251405f83e3075a 0x4e44d38c810232)))) (q (q (q (w 0xbe04c857700c2 0x1632018c92f024d 0x139c27285c70d52 0x1c3348231034a) (w 0x93c058835b18f2 0x29c09c80310b46 0xeb2003c061015a 0x1a6c2fb86710462)) (q (w 0x34a43f68d630d2a 0x93c003868d095e 0x15401781230062 0x4e405380ad0162) (w 0x172003c57700c2 0x1844978663111e 0xbe05380ad0162 0x158400380b11701))) (q (q (w 0x1a6402640078aee 0x6b436e86e50bee 0x1c15a89ad0fda 0x2c42b0802f049e) (w 0x18409c80a7015a 0x358c2738a38800f 0x98c34d86890b0a 0x28040eb8ad318f2)) (q (w 0x46c61f8b750346 0x2c400381c7028e 0x18409c8577015a 0x120c3f98108800f) (w 0x22dc155853f089a 0x289c16c85a3190a 0x30fa018c2b1049e 0xc40178147043a)))))))) (q (q (q (q (q (q (q (w 0x29c0308139000e 0x8c00f80290112 0x11ec02b810e800f 0x2b541c787f7002e) (w 0xbe1ab868d16f2 0x11c0568609012d 0x1a345bc838f005e 0x1c1ab8ad5002e)) (q (w 0xa42b0801f0046 0xce426e40078e2a 0x166c35a837b171e 0x1fac57a401f87c6) (w 0x441ba4023856e 0x2a545c783ab0036 0x28444338a7d0cbe 0x1052008c59b0e12))) (q (q (w 0x9c2014c59b1782 0x934170821f0ab2 0xc629f8d72805f 0x20c44b2811d0aad) (w 0x11e15c82dd15fa 0x1eda026c4c90b91 0x160c5b88b830766 0xf2c26b81530b02)) (q (w 0x93466c8831018e 0x2444b84055857a 0x32c400c8b1f04d2 0xae400b824d19b2) (w 0x21bc0e4820a80af 0x5c1ab87c111da 0x18e10589d480bb 0xd5c2ab89af0616)))) (q (q (q (w 0x1d602e809b002e 0xf5c22e81f906e5 0x166c6bd8836810b 0xd145e481ba8123) (w 0x135a04ac2b9002e 0xd5c126805518ce 0x4a402f801e80ab 0x198c31d86eb032a)) (q (w 0x53c10f898f0cb6 0x23604689ac803f 0x196c50b863b1a45 0x2d5404689e91336) (w 0x25e00b8d6908f6 0xc2416c83990051 0xa62e08c4f0f9e 0x5c6b4808d0cc5))) (q (q (w 0x17c09c87d4814f 0x2ae4bf8c050196 0x2ac0a7821f05f9 0xd144bf86a7014e) (w 0x29e1ab80171792 0x108c048805f1809 0xd144bf80a7009a 0x1361ab80171792)) (q (w 0x1e12053c8451061 0x27443b140ab826e 0xd43a240ad8f0e 0x2ce01a878e8163) (w 0x32fc05ac45d145d 0x30e5548b36817f 0x225c48f88f9046d 0xae441a40e38b36))))) (q (q (q (q (w 0x27344e186b681e3 0x3741b340f79476 0xe8c07f40dd83b6 0x10cc06d813501ca) (w 0x542084c00701cb 0x3640ed41118222 0x46e2f581aa8233 0xdca084c1090e71)) (q (w 0x1cea08ecb8f0756 0xae44db41098212 0x48e09980068243 0x9e2093c28b0741) (w 0x4de003828b0316 0x4dc3b481dd0051 0x42415c8d3b05aa 0x4e600e876e826f))) (q (q (w 0x1644003873b026e 0x4dc08c8ba8826f 0x46608480070826 0x3ec010803d11c1) (w 0x1304414877f00d6 0x3bc3f2818b03b6 0x1c39d84350b22 0x46c3b040218786)) (q (w 0x86003873b0042 0x843b684c10ef9 0xd92010c0070e76 0xf0c0c581db01a6) (w 0x843c58ba9177e 0x1c00b84130232 0x1b5c14940218212 0xb7465c87ab02ae)))) (q (q (q (w 0xb22069c1090b22 0x28644bf88850832 0x194437580111782 0x166c384824d0cb6) (w 0x3bc3bc802f1882 0x840848007002e 0x3ee08d80068023 0x34c07d80110efd)) (q (w 0x1644010873b0786 0x32e408740118e82 0x6f208cc10901a7 0x17ac0f4886919ca) (w 0x4645df87f9048e 0x84008878b0786 0x1c39d80170826 0x7442440118212))) (q (q (w 0x1c39d82b9189e 0x1cec2c881390ac2 0x4d42624021800e 0x2ecc3e483cd08e6) (w 0x32e43d581571086 0xc442f7802105ba 0x10d42c885610b7e 0x8600381090e76)) (q (w 0x1cd43fc87c51561 0x1c39d8435026a 0x104c69980110042 0xc143a240118212) (w 0x47c1634021800e 0x152c0f3838b098e 0x843b889e10bbe 0x1c05984350786)))))) (q (q (q (q (q (w 0x1ecc045876c8233 0x4fa045c0070232 0x645fb8bc706b2 0xa4c6ce8831000a) (w 0x5d408ccc1f0572 0x93421a82e90f5a 0x4405985910116 0x424003873b002e)) (q (w 0x1ea408c87b0826f 0x1644045824d026e 0x5c00880b3086a 0x22e00381090e76) (w 0x104c01b80f10ed1 0x5c00e80b281e3 0x8e404e4119800e 0xdcc42d8359000a))) (q (q (w 0x104425f8335079a 0x6424c832f08a2 0x20d414988310f5a 0x2cc12684350572) (w 0x42439d8135002e 0x6bc2a74005800e 0xe8c03380d10202 0x5a42a74067800e)) (q (w 0x3fc05d80d71106 0x304a033c00700ce 0x27600383a30372 0xde420083d10d4d) (w 0x86c01980271682 0x85442e8caf0d9e 0x220c00782d705b6 0x3fc05d87d10f96)))) (q (q (q (w 0x1eac60f8067013a 0x104c09a80050f6a 0x22c08c80f1049a 0x440598591086a) (w 0x424003873b002e 0xba407d8780800b 0x20d2007c0170166 0x9e3bc877f007a)) (q (w 0x9a019c75f0ef9 0xcc3af8007086a 0x1644002800f0e8a 0x1cec00b80110166) (w 0x8040e040058212 0x274401683c517ea 0x1404145818b0362 0x462ca8004801f))) (q (q (w 0x1a007c127001d 0xb63e880278202 0x6c41e280dd000d 0xce2668ba9015a) (w 0xcc01a80d30f1d 0x104c00b80050022 0x1ac0e1403d8212 0x17ac0f4890f00fe)) (q (w 0x31b2033c7f9048e 0x345c46a824b0036 0x1c022806d1b62 0xd43c7859b0826) (w 0x23dc3e5406b802e 0xa5403580fd0176 0x194422280670f16 0x1fe462087090c8a))))) (q (q (q (q (w 0x2ac4098bbf0b36 0xd43c78033007a 0x1426685010022 0x1c39d80170826) (w 0xb2002c73f0212 0x6d408140118f8a 0x96a016c28b01c2 0x11cc53787010262)) (q (w 0x2eac01680db0852 0xc4400387390862 0x3a016c4e1000a 0x104c39980070042) (w 0x50c399400f805a 0x13840028501001e 0x26e43a2400f805a 0x1ccc0c580070516))) (q (q (w 0x77409080288043 0x74c3b480370572 0x1c007802108f6 0xb427080050826) (w 0x1c07783e8801f 0x1c0778cb102b2 0x155c1314021800a 0x10a2014c00701de)) (q (w 0x32e46ab402d8862 0x1d0a019c00f09c2 0x138404485910042 0x3e019800f080e) (w 0x3bc0f18361067d 0xa2019c005000e 0x192a01ac24d0192 0x98c00c800701de)))) (q (q (q (w 0x11744d6403d849a 0x7cc01e8beb05d6 0x1a2c01a87cb1106 0x3bc131801906c2) (w 0x19e002824d000e 0xce00280710065 0x14e1f1805306f5 0xcca035c00f0e69)) (q (w 0x1d0203fc2471486 0xabc099807f0066 0x101c007808900ce 0x1ac3fc8d5709c2) (w 0x26e43b04033800e 0xcc3f287811126 0x19e00380ef001e 0x19c399870f0e89))) (q (q (w 0x91c2f640338066 0xb54157832b065a 0x12a43dc803d0266 0x1c3fc847b0b7e) (w 0x142038d5700cf 0x3c01987350b22 0x13f4399407f89c2 0x1384002803308f6)) (q (w 0x3bc007807f0fca 0x229c39c400f800e 0x1c03587f9001e 0x140208d33001f) (w 0x1dea007c00f09c2 0xfda010c00f0042 0x11d433286a7016a 0xf416b821508f2))))))) (q (q (q (q (q (q (w 0xfa460f82b9013e 0x93400380ef1516 0x8620380210e6a 0x20c419181d5014d) (w 0x2fac1c18647185a 0xf8425783d70432 0x11d423c824d1516 0x82c26480928067)) (q (w 0x541b9812d072a 0x1c07784790066 0xf5c55a403386ae 0x100400a8b7907c2) (w 0xcc3db89f114de 0x840c4877f1516 0x101c007800701de 0x7f200ac591049a))) (q (q (w 0x7d43e182f11ac2 0x15a010c24d02f2 0x1cd400380ef00aa 0x155c1384033800a) (w 0x20c4126800701de 0x1ae1348b1e80af 0x15c0358155020d 0x336436b88310032)) (q (w 0x93420380330efe 0x5600a80050b22 0xdca00cc00f0e7d 0x1784122801b00de) (w 0x1984196832b152a 0xc4412682af0226 0xce09180070ff2 0x3bc01a8ab312e1)))) (q (q (q (w 0xca035ccd9000e 0x15403587450602 0x1c07783570042 0x20ca019c4070032) (w 0x183c0e88071053e 0xcb406382330476 0x93415786610656 0x1ac00387f90622)) (q (w 0x1c099802119b2 0x863da83570602 0x9143078bcd1365 0xc44157832b065a) (w 0x4cc180802100d6 0x101c00c80330f6a 0x1c00a87f90b22 0x4621a80108043))) (q (q (w 0x84019c73b0282 0x22400380150ff2 0x319c4668218802b 0x2f42010c3570f82) (w 0x844948029049e 0x2e1446d8a8303ee 0xae420384c90b92 0x358c03480b68043)) (q (w 0x604d8001004a 0x1d401480630185 0xd5c02e80850002 0x84000c00701de) (w 0x1cd400c82b9080e 0x743994021802a 0x54010873b000e 0x1ed432b80068043))))) (q (q (q (q (w 0x7439d405d8b22 0x8402e8036803b 0x543994021802a 0x243406c8006802b) (w 0x8400a8745000e 0x31040b040158112 0x865aa877b0ec2 0xd1428d8bc90fa9)) (q (w 0x6454c8a270002 0x35a46bc80210572 0x166c203800f08f6 0x1544724001802a) (w 0x25400380ef0ec2 0x600a8001000a 0x20e40be86d700ad 0x62401b877f05ba))) (q (q (w 0x54203800f0002 0x2f2433c40018b22 0x14fc4bf86110ca2 0x19c3b587e706ae) (w 0x101c019800f08f6 0x43fc8591002a 0x11ec4754005800e 0x84008873a8043)) (q (w 0x140c480370266 0x3c00380010ff2 0xa2c45f4001802a 0x5400c801d000e) (w 0x1ce46ab80070002 0x1608280019a66 0x18145dd80030289 0x1cfc66882a70cbe)))) (q (q (q (w 0x2bf44b280290562 0x101c12682dd0046 0x3c39a800701de 0x1ccc0008413000a) (w 0x104c48887368007 0x1ccc001800105ba 0x1cd400084130112 0x445380408007)) (q (w 0x1600380030ff2 0x4639d84690e85 0x200ac4330e75 0x5400387f915c2) (w 0xc0028001000e 0x1cc08a87588007 0x3c0208431004e 0x1c00180e10516))) (q (q (w 0x3c55340058002 0x4003800301c2 0x66002873a801f 0x6400786490399) (w 0x1400080070006 0x40038005002a 0x12d462d83768003 0x11cc1a78045023e)) (q (w 0xb421581030202 0x65c00380db000e 0x56a001c15b0002 0x1cec00180058862) (w 0x4541cf4003800e 0x22542158759154a 0x1a007c00701c2 0x21343d4401589d2)))))) (q (q (q (q (q (w 0x6940a78211044e 0x5a427884f30346 0x2940e8811704fe 0x3840c6800112a6) (w 0xf2437f4019800e 0x3fc0228019001a 0x17c436b889b002a 0x2b2458685910b2a)) (q (w 0x1d64000800b001e 0xc00380e10856 0xe39d815b0e6a 0x1cec0018005000d) (w 0x400383b10007 0x1c24988f48017 0x2001c0030016 0x2005c53501ee))) (q (q (w 0x3e2c8859504aa 0x3c003815b0021 0x5b43cf400f8006 0x10cc0c187a2802b) (w 0x2a6a00cc0070862 0x2d41c58841071a 0x22ec33284a3093a 0x2dbc63582d505c2)) (q (w 0x44c782f517fe 0x1c09980db0b36 0x1af4094401d8006 0x8e00e873e8043) (w 0xb5445d84930091 0x36c0008bff16de 0x8c00180070266 0x9c666879e804f)))) (q (q (q (w 0x8e2b080030046 0xc2019c01d02d9 0x299c3f38785071a 0x22ec33284730926) (w 0x2ffc5b782d505c2 0x36c000898f05ea 0xc600180070266 0x158401180330e7e)) (q (w 0x2dcc0108c948047 0x1b7405a88411536 0x198c30086650c7e 0x13c04c808d16de) (w 0xc4400380ef02da 0x44c782f50006 0x302413080e68043 0x2ffc170865f01be))) (q (q (w 0x843c2879f185e 0x166c01184330862 0xbd42b08007131e 0x3e0828001001e) (w 0x2c3d4858f0f61 0x3c39f800116de 0x7401380308047 0x2e011873f0016)) (q (w 0x2dbc027858f0f0d 0x1c21880110002 0x52008c0190006 0x5600384310866) (w 0x148c01081651159 0xb8417a86650b36 0x66000898f17fe 0x1e8429a807d1811))))) (q (q (q (q (w 0xbd432f80190f0a 0x545ff801105c2 0x263c00584330862 0x414000800f000e) (w 0x16e45fc400b8e66 0x16442ca87ab136a 0x3fc23980451422 0x263c06d8133005a)) (q (w 0x10c400080030622 0x3e20980f3000e 0x3bc39e8387003d 0x10c400183110002) (w 0xbd42ca8089000e 0x13840008413001e 0x1fa439d400b8016 0x1cec0ad80070016))) (q (q (w 0x2e39980070fd2 0x4cc14480050201 0x2c003800301c2 0xe00387e90e76) (w 0x2bdc1fc40058e72 0xc04410848d08d6 0x2e2f187db0236 0x1c07780470ee9)) (q (w 0x2b9439a400f8006 0x3e6ab800f0023 0x66c37b839316d1 0x11e444180b5041a) (w 0xb5c01e85570cca 0x10c15c8b0305b6 0x264c17a800701de 0x22439a8001049a)))) (q (q (q (w 0x3e6ab8407001e 0x162c12883410a05 0x3bc0a787ed0daa 0x1cca00ac001000e) (w 0x218c0f6400f801e 0x1c39d84350002 0x3e0078d570e6a 0x6600380ef005d)) (q (w 0x9343e589650051 0x10845c78ada803b 0x17f4067826d12c2 0x11ec00c89770cbe) (w 0x264c17a898f17e6 0x276a00cc001049a 0x2a5400d8d3500a6 0x93415a81130cc2))) (q (q (w 0x32a00fc00105ea 0x253423c89ad08ba 0xd400e803d12c2 0x6400082f5003e) (w 0x325469080be803b 0x18e40d2805f0252 0x53430385f703de 0x5ac1de8b951072)) (q (w 0x264c00380ef003a 0x7a00ec001049a 0x40a789b5077a 0x1400c801d049a) (w 0x3bc0b384070622 0x640008311000e 0x1d0200cc407000a 0x1cec003801d8236))))))))) (q (q (q (q (q (q (q (w 0x239402c401f8032 0x417a840701de 0x1400c801f000e 0x5040058744803f) (w 0x1cec00f8007086a 0x2e6ab800f0032 0x353c59b84550f8d 0x3bc02680970122)) (q (w 0x35a42cd8001000e 0x2e0058732801f 0xe00580031a65 0xae400280170029) (w 0x3a005cd5703da 0x99c2cd847b1af2 0x35aa007c0050006 0x136448c858708f2))) (q (q (w 0x143c47c8c4d043e 0x14000814f01c6 0x290c46b401987c2 0x641578741001e) (w 0x48c2ca873d002a 0x1cec6ab87350512 0x1400b8003000e 0x7439a40038016)) (q (w 0x2e003800b0006 0x355c005838703d9 0x40038003086a 0x2e145e488bc8003) (w 0x5c00087368007 0x11cc53c4001800a 0x1e0008598800b 0x189410e850d0bf5)))) (q (q (q (w 0x94c05180cd021a 0x1504415827506b6 0x281429f817313f6 0x42cb400b85ba) (w 0x56000813a801f 0x1cd200cc00101d1 0xb9200ec0010072 0xb3a00fc0c5040e)) (q (w 0x26aa010cbdb10c2 0x85c47884510a2a 0x142c19a801b0822 0xf84493843b19ae) (w 0x3bc20384a912c2 0x28a403080c50826 0x20ba00dc00101ea 0x2d422a8659150a))) (q (q (w 0x35e425a8d211ad2 0x2aac2cd847b16aa 0x189c506402388f6 0x3e432f809b0c36) (w 0x2453b881d13e6 0x1ee2013c00100c2 0x762002c2dd000a 0x116c42087ef1416)) (q (w 0xb600387368053 0x261c1518d3519d9 0x265c4d9895b1262 0x89c2d483e10106) (w 0x2b94399402f8002 0xce00388588063 0x6040288535045d 0x194c2fe866f12be))))) (q (q (q (q (w 0x271c5328a6316da 0xa945088c1116fe 0x75c22d84591262 0x19bc11740358002) (w 0x21c29c8c471272 0x75c06080350972 0xfd418f896b1316 0x49416e880b12ea)) (q (w 0xde0008264806b 0x1cb201cc0010501 0x4165403d8002 0x10e00089308083) (w 0x2fa2015c0010055 0x446c40458002 0x1260008612808f 0x202026c00119a9))) (q (q (w 0x403b404f8002 0x14e000896c80a3 0x83a02ac0010509 0x40f240578002) (w 0x176000817680b3 0xa3202fc0010521 0x45cd40638002 0x26000800880cf)) (q (w 0x57a034c0010505 0x4032406b8002 0x1be000816280cb 0x61a038c00101d9) (w 0x405e40738002 0x6000854880eb 0x1de2f284330221 0x1fbc15982bb078d)))) (q (q (q (w 0x172a03ec5c10f72 0x5203fc5a10882 0x20243a1401580c6 0x1f5c41787e68103) (w 0x20e028845f08ae 0x2160b98075149d 0x35f431b80a115f5 0x1f541c182530566)) (q (w 0x2261e88c8a810f 0x22e31f812f0171 0x23611082170cc5 0x4bc2c6826b01f1) (w 0x2494355863d0b42 0x216c0a483d90bfa 0x22840b8816b0cc6 0x1840468089187e))) (q (q (w 0x9ac03a40898116 0x11240458da508c6 0x1ee469f80af08ae 0x22203acc150fde) (w 0x1d4170808b0d62 0x1c05840758152 0x22e02987348113 0x236021882f1821)) (q (w 0x232048c00f0e79 0x32ac53d898b0f4a 0x24dc190831f143e 0x3f2046c33d05ba) (w 0x47c5a1806d80da 0x17c06d8091011a 0x6cc0db8530811b 0x13a401b80fd00d6)))))) (q (q (q (q (q (w 0x28f415785330cee 0x116c3e787ef0be2 0x16fc04685a90b36 0x17c01680db05ba) (w 0x1ccc38a8741001e 0x6940128044811b 0x1f40b58d3504ea 0x2e00582dd0216)) (q (w 0x2c022c03d0e85 0x2e399808d005a 0x23663a8a091a7d 0x1bfa005c00b0e75) (w 0x17c06d84e900da 0x19a02fc2dd0dde 0xcf44d98da10136 0x1d0c01783e114b6))) (q (q (w 0x2e7402f8c930052 0xb416e89370016 0x2e39d87330e2a 0x3c01580350e65) (w 0x2e016800b0e76 0x1cd2014c1d70085 0x1742fe400b8016 0x28240f0804d14ca)) (q (w 0xbe057859b0f9e 0x784017804d12d5 0xa2017c59b0f9e 0xc7c51387b91382) (w 0x3ac13d82d50642 0x1ac0e840298012 0x345788037055a 0x33dc06a400d80de)))) (q (q (q (w 0x3415780410e86 0x1c438a800100ca 0x3c20385bf00d2 0xa402a8714801b) (w 0x3541598d268053 0x3c203845b14ee 0x25d4014847d008a 0x242df800d103a)) (q (w 0x1ac1578036801b 0x9ec16a8303063e 0x34015806901d6 0x3c0058009005a) (w 0x2e39c87350e76 0x1343dc400d8032 0x116c5a9802f03c2 0xc443a1873d0b36))) (q (q (w 0xb4006803d001e 0x14c399400d8016 0x2e39d800b001a 0x4bc02d80a91319) (w 0x361c1864112c6 0x1d0a005c00b0e71 0x3c3bc886b15ca 0xbfc273841a8053)) (q (w 0x2efc16e8c1b17aa 0x1644005847b0826 0x3154028402b8e86 0x1f9c0c282e11932) (w 0x1324005847b0f72 0x2c014802b15ca 0xb741e187fe8053 0x2c2098bbf0f12))))) (q (q (q (q (w 0x5c3a180290b22 0x2c3a18d0d0016 0x46008800a8053 0x43c00540298052) (w 0x32646bc80028057 0x11ec26487b905b2 0xe007873d0b36 0xc423d81d31b09)) (q (w 0xe0018715000e 0x1d8445f81d30ef5 0x11ec00186fd0e3a 0xe014800b0056) (w 0x1cd400581250045 0xe01580030052 0x35e46b48a7700f5 0x1cca011c47b0b36))) (q (q (w 0x2c57280230012 0xe01580030e6a 0xe43d3818b1a59 0x13f43c44023801e) (w 0x22fc23d8023008e 0x286431440238072 0x7ec2a2804f0dd6 0x5c3f38db50f0e)) (q (w 0x22fc01180610f72 0x11ec2098ba90072 0xac00c801f001e 0xe001800b000e) (w 0x157a008c0110055 0x11ec5ef89b714ea 0x5e048850f0b36 0xac001800b0022)))) (q (q (q (w 0x2ba402b86fe8023 0x16fc2f68063018a 0x355c00c85610b52 0x7e00580030022) (w 0x2f7c2c38c9902f5 0x166c23d841d1082 0x2fcc170801b0a1e 0x6418880c5003e)) (q (w 0x2c00180111aae 0x355c001800b002e 0xe39d800b10b2 0x262c0fb812b0641) (w 0x2e2cd87bf05ba 0x1d02008c0e50005 0x1d0c38a800300ee 0xb5404640178e72))) (q (q (w 0x4600887388033 0x20ac00980251861 0x84c0b581a50342 0xb74002807d0812) (w 0xfa002c091002e 0x1ee403e847309c2 0x4032827d05aa 0x240708055103a)) (q (w 0x1439980030866 0x4400b80030866 0x1c5400e87150e72 0x1954221851e8003) (w 0xff403f84c9015e 0x2c504808700fa 0xcec3f787b90766 0x4048896b0b36))))))) (q (q (q (q (q (w 0x9ac471400585ba 0x112405d858d084e 0x277403c8087113a 0x1ee41d984730992) (w 0xb742cd833b0fde 0x1439b842f0122 0x239a005c0030002 0x1cdc00584090176)) (q (w 0xc3dc8473000a 0x1602282dd0122 0x2e00181eb0ec5 0x23463a811d0e31) (w 0x28dc00184a910be 0x460078a090b36 0x1a4075801904f5 0xc254802d0022))) (q (q (w 0x4e00280450122 0x2a00bc37f188d 0x2642005c001004e 0x12c189874b0756) (w 0x1f416a89ed02d2 0x27cc40e8663002e 0x2c50480110012 0x2440008a370026)) (q (w 0x16022859b000a 0x232c3e984930075 0x18ac25480ab085e 0x295c560400b8006) (w 0x1d6c22889d30fc2 0x26441d383cd144a 0x1cd4404801500c2 0xc315800b067a)))) (q (q (q (w 0x604880050002 0x12a469f82e105f9 0x32642cd80790006 0x332439b400b8992) (w 0xc00287350bd6 0x47400580828023 0x23419e8c7505c6 0x4404880030952)) (q (w 0x1cd2000c0050002 0x1243994005800a 0xc25480050b5e 0x63a087390002) (w 0x2002c5191911 0x7438a40018066 0x120c0478c968017 0x14ec42983430da6))) (q (q (w 0x314c3dc87ef0a7a 0x400184a905ba 0x46399800f008a 0x2f7c1fd862d0e6d) (w 0x2144048850f1892 0x24000800713e6 0x26022859b0022 0xc04080118e6a)) (q (w 0x18c02c802c8027 0x4c00880910002 0x1cc04280008023 0x1e1a00ac00f0012) (w 0x8a403a800f000e 0x1cc3b480150f4e 0x42b080030952 0x3c00880130012))))) (q (q (w 0x2e004800a800f 0x1461c80af0019 0x2f7c00480030952 0x4009859b0a1e) (w 0x52c11081a6800b 0x8464b87b9009a 0xc254800500c2 0x166c2878bdf136e)) (q (w 0x44003800b1892 0x639980010026 0x1ce400080090115 0x890066) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h36 h44 h52 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703233 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),(R u57 Z2076 57),Z3323⟩,⟨(R Z349 u69 69),Z1421,Z2399,Z3601⟩,⟨(R Z614 u74 74),(R u79 Z1589 79),Z2677,Z3902⟩,⟨(R Z959 u17 17),(R u37 Z1879 37),(R u57 Z2923 57),Z4078⟩⟩,⟨⟨(R u65 Z71 65),Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3420⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2425,Z3645⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2778 u53 53),Z3930⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z3117 57),Z4137⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u37 Z2278 37),Z3475⟩,⟨Z520,(R Z1524 u14 14),Z2484,Z3745⟩,⟨Z822,(R u36 Z1728 36),Z2824,(R (R Z3957 u14 14) u78 78)⟩,⟨Z1040,(R u101 Z1988 101),Z3225,Z1040⟩⟩,⟨⟨(R u36 Z161 36),(R u10 Z1305 10),(R Z2351 u14 14),Z3522⟩,⟨Z548,Z1566,Z2594,Z3813⟩,⟨Z922,(R Z1791 u33 33),Z2859,Z4050⟩,⟨(R u21 Z1085 21),(R u36 Z2028 36),Z3299,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1169 85),(R u10 Z2124 10),Z3328⟩,⟨Z373,Z1426,Z2409,Z3608⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1596 79),(R (R Z2698 u100 100) u124 124),Z3909⟩,⟨Z970,(R u101 Z1895 101),(R u57 Z2927 57),Z4117⟩⟩,⟨⟨(R u1 Z92 1),Z1201,(R (R Z2219 u105 105) u123 123),Z3427⟩,⟨(R u10 Z463 10),(R u21 Z1462 21),Z2435,Z3663⟩,⟨(R (R Z798 u14 14) u15 15),Z1652,Z2793,Z3936⟩,⟨Z1017,(R u37 Z1960 37),Z3158,Z4144⟩⟩,⟨⟨(R u36 Z148 36),Z1227,(R u37 Z2287 37),Z3493⟩,⟨Z532,Z1530,(R u57 Z2490 57),Z3752⟩,⟨Z895,(R Z1737 u33 33),(R Z2832 u53 53),Z4018⟩,⟨(R u21 Z1050 21),(R u101 Z1998 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1050 21)⟩⟩,⟨⟨Z178,Z1352,Z2358,Z3546⟩,⟨(R u79 Z555 79),(R Z1576 u15 15),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩,⟨Z936,(R (R Z1814 u97 97) u100 100),Z2875,Z4057⟩,⟨(R u85 Z1107 85),Z2045,Z3306,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1182,(R (R Z2165 u74 74) u105 105),Z3376⟩,⟨Z398,Z1434,Z2414,Z3612⟩,⟨(R u79 Z751 79),Z1606,Z2765,Z3916⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),(R u122 (R u121 Z2978 121) 122),Z4124⟩⟩,⟨⟨(R u1 Z103 1),Z1206,Z2253,Z3443⟩,⟨(R u10 Z475 10),Z1501,Z2450,Z3670⟩,⟨(R u79 Z808 79),Z1657,(R Z2804 u117 117),(R (R Z3944 u14 14) u78 78)⟩,⟨Z1024,(R u37 Z1971 37),Z3178,Z4163⟩⟩,⟨⟨Z152,(R u57 Z1245 57),Z2329,Z3500⟩,⟨(R u79 Z539 79),Z1541,Z2548,Z3756⟩,⟨Z899,(R u36 Z1770 36),Z2840,Z4034⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2017 36),(R (R Z3259 u123 123) u125 125),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2380 u78 78),Z3551⟩,⟨(R u10 Z566 10),Z1580,Z2630,Z3824⟩,⟨Z944,(R u36 Z1831 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4064⟩,⟨(R u21 Z1133 21),Z2052,(R Z3313 u124 124),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1191,Z2188,Z3413⟩,⟨Z406,(R Z1444 u124 124),(R u79 Z2418 79),Z3639⟩,⟨(R u79 Z772 79),Z1620,Z2770,Z3923⟩,⟨Z990,(R u37 Z1913 37),(R u122 (R u121 Z2982 121) 122),Z4131⟩⟩,⟨⟨(R u65 Z118 65),Z1217,(R (R Z2273 u100 100) u124 124),Z3469⟩,⟨(R (R u10 Z484 10) u14 14),Z1513,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u79 Z812 79),(R u36 Z1724 36),Z2813,(R (R Z3951 u14 14) u78 78)⟩,⟨Z1035,(R Z1983 u167 167),(R (R Z3183 u58 58) u190 190),Z1035⟩⟩,⟨⟨(R u36 Z157 36),(R Z1256 u17 17),Z2340,Z3506⟩,⟨(R u79 Z544 79),Z1557,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩,⟨(R Z904 u17 17),(R u36 Z1774 36),Z2852,Z4043⟩,⟨(R u21 Z1080 21),(R u36 Z2023 36),Z3292,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1389 u89 89) u123 123),Z2387,Z3559⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1585 79),(R Z2643 u113 113),Z3868⟩,⟨Z954,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2908,Z4071⟩,⟨(R u21 Z1143 21),(R Z2060 u100 100),Z3318,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R u57 Z2080 57),Z3325⟩,⟨Z353,Z1422,(R Z2404 u15 15),Z3602⟩,⟨(R Z615 u74 74),(R u79 Z1591 79),Z2680,Z3903⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2924 57),Z4114⟩⟩,⟨⟨(R Z87 u74 74),Z1197,Z2203,Z3422⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),(R u79 Z2426 79),Z3649⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2790,Z3931⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R u57 Z3118 57),Z4139⟩⟩,⟨⟨(R u65 Z130 65),Z1223,(R u37 Z2281 37),Z3488⟩,⟨Z521,(R Z1525 u14 14),Z2485,Z3746⟩,⟨Z823,Z1729,(R Z2827 u53 53),(R (R Z3959 u14 14) u78 78)⟩,⟨Z1041,(R u101 Z1995 101),Z3227,Z1041⟩⟩,⟨⟨Z162,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3524⟩,⟨(R u79 Z550 79),Z1571,Z2607,Z3814⟩,⟨Z923,Z1808,Z2862,Z4054⟩,⟨(R u85 Z1103 85),(R u36 Z2029 36),Z3300,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),(R u10 Z2126 10),Z3351⟩,⟨(R Z375 u136 136),Z1428,Z2411,Z3609⟩,⟨(R u79 Z656 79),Z1597,(R (R Z2699 u100 100) u124 124),Z3910⟩,⟨Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2928 57),Z4120⟩⟩,⟨⟨(R u1 Z99 1),Z1202,(R (R Z2220 u105 105) u123 123),Z3428⟩,⟨(R u10 Z469 10),(R Z1470 u157 157),Z2437,Z3665⟩,⟨(R (R Z799 u14 14) u15 15),Z1653,Z2794,Z3938⟩,⟨Z1018,(R u37 Z1961 37),Z3166,Z4146⟩⟩,⟨⟨Z149,Z1228,(R u37 Z2290 37),Z3495⟩,⟨(R Z533 u15 15),Z1533,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3753⟩,⟨Z896,(R (R Z1759 u97 97) u100 100),Z2837,Z4019⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z181,Z1355,Z2366,Z3547⟩,⟨(R u79 Z557 79),(R Z1577 u15 15),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨Z941,(R u36 Z1819 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058⟩,⟨Z1129,Z2046,Z3310,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1187,Z2170,Z3384⟩,⟨Z400,Z1437,(R u79 Z2415 79),Z3613⟩,⟨(R u79 Z756 79),Z1608,Z2766,Z3917⟩,⟨(R Z985 u81 81),(R u37 Z1908 37),(R u122 (R u121 Z2979 121) 122),Z4125⟩⟩,⟨⟨(R u1 Z104 1),Z1213,Z2256,Z3445⟩,⟨(R u10 Z479 10),Z1504,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u79 Z809 79),Z1658,Z2806,(R (R Z3945 u14 14) u78 78)⟩,⟨Z1027,(R u37 Z1972 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4164⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1248 57),Z2330,Z3501⟩,⟨Z541,Z1544,Z2551,Z3757⟩,⟨Z900,(R u36 Z1771 36),Z2841,Z4035⟩,⟨Z1076,Z2019,(R (R Z3260 u123 123) u125 125),Z1076⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3553⟩,⟨(R u10 Z567 10),(R u79 Z1582 79),Z2639,Z3825⟩,⟨Z945,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4068⟩,⟨(R u21 Z1140 21),Z2053,(R Z3315 u124 124),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1192,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1445 u124 124),Z2420,Z3641⟩,⟨(R u79 Z773 79),(R (R Z1627 u28 28) u160 160),Z2771,Z3924⟩,⟨Z992,(R u37 Z1914 37),(R u57 Z3106 57),Z4132⟩⟩,⟨⟨(R u65 Z126 65),Z1219,(R (R Z2274 u100 100) u124 124),Z3470⟩,⟨Z512,Z1515,Z2480,Z3697⟩,⟨(R u79 Z813 79),(R u36 Z1725 36),Z2814,(R (R Z3952 u14 14) u78 78)⟩,⟨Z1036,(R u101 Z1985 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1036⟩⟩,⟨⟨Z158,Z1288,Z2341,Z3517⟩,⟨(R u79 Z545 79),Z1558,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩,⟨(R Z906 u17 17),(R u36 Z1775 36),(R Z2855 u117 117),Z4046⟩,⟨(R u21 Z1081 21),(R u36 Z2024 36),Z3293,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1390 u89 89) u123 123),Z2388,Z3560⟩,⟨Z600,Z1586,(R (R Z2644 u113 113) u123 123),Z3872⟩,⟨Z955,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2909,Z4072⟩,⟨(R u21 Z1144 21),(R u57 Z2067 57),Z3319,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),(R Z2086 u33 33),Z3326⟩,⟨Z370,Z1423,(R Z2406 u15 15),Z3603⟩,⟨Z616,Z1592,Z2686,Z3907⟩,⟨Z967,(R u101 Z1889 101),(R u57 Z2925 57),Z4115⟩⟩,⟨⟨(R u1 Z90 1),Z1199,(R (R Z2217 u105 105) u123 123),Z3424⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u21 Z1456 21),(R u79 Z2427 79),Z3651⟩,⟨Z796,Z1636,Z2791,Z3932⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1958,(R u57 Z3124 57),Z4140⟩⟩,⟨⟨Z141,Z1225,(R u37 Z2284 37),Z3489⟩,⟨Z522,(R Z1526 u14 14),Z2486,Z3747⟩,⟨Z883,Z1730,(R Z2829 u53 53),(R (R Z3960 u14 14) u78 78)⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),Z3231,(R u21 Z1044 21)⟩⟩,⟨⟨Z172,(R (R Z1335 u74 74) u89 89),(R Z2354 u14 14),Z3525⟩,⟨(R u79 Z551 79),(R Z1574 u15 15),Z2610,Z3816⟩,⟨Z924,Z1811,Z2863,Z4055⟩,⟨(R u85 Z1105 85),(R u36 Z2030 36),Z3304,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1171 85),(R u10 Z2135 10),Z3352⟩,⟨(R Z376 u136 136),Z1431,(R u79 Z2412 79),Z3610⟩,⟨(R u79 Z660 79),(R u79 Z1598 79),Z2753,Z3911⟩,⟨Z980,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4122⟩⟩,⟨⟨(R u1 Z101 1),Z1203,(R (R Z2222 u105 105) u123 123),Z3430⟩,⟨(R u10 Z473 10),(R u85 Z1487 85),Z2439,Z3666⟩,⟨(R (R Z800 u14 14) u15 15),Z1655,Z2795,Z3939⟩,⟨Z1020,(R u37 Z1969 37),Z3167,Z4147⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1239 57),(R u37 Z2291 37),Z3496⟩,⟨(R Z534 u15 15),Z1537,Z2541,Z3754⟩,⟨Z897,(R (R Z1760 u97 97) u100 100),Z2838,Z4025⟩,⟨(R u85 Z1060 85),Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨Z184,Z1358,Z2367,Z3548⟩,⟨Z558,(R Z1578 u15 15),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨Z942,(R u36 Z1822 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4061⟩,⟨(R u21 Z1130 21),Z2047,(R Z3311 u124 124),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,Z2183,Z3385⟩,⟨Z401,(R Z1442 u124 124),Z2416,Z3632⟩,⟨(R u79 Z760 79),Z1609,Z2767,(R (R Z3918 u14 14) u78 78)⟩,⟨(R Z988 u81 81),(R u37 Z1910 37),(R u122 (R u121 Z2980 121) 122),Z4126⟩⟩,⟨⟨(R u65 Z116 65),Z1215,Z2262,Z3446⟩,⟨(R (R u10 Z480 10) u14 14),Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u79 Z810 79),Z1712,Z2811,(R (R Z3946 u14 14) u78 78)⟩,⟨Z1029,(R u37 Z1973 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4167⟩⟩,⟨⟨Z155,(R u57 Z1251 57),Z2332,Z3503⟩,⟨Z542,Z1553,Z2560,Z3765⟩,⟨Z901,(R u36 Z1772 36),Z2849,Z4041⟩,⟨(R u21 Z1077 21),Z2020,(R Z3261 u125 125),(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2383,Z3555⟩,⟨Z570,Z1583,(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨Z946,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2906,Z4069⟩,⟨(R u21 Z1141 21),Z2057,(R Z3316 u124 124),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1193,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u10 (R u1 Z414 1) 10),(R Z1446 u124 124),(R u79 Z2421 79),Z3642⟩,⟨(R u79 Z775 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2776 u53 53),Z3925⟩,⟨Z995,(R u101 Z1932 101),(R u57 Z3111 57),Z4133⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R (R Z2275 u100 100) u124 124),Z3471⟩,⟨Z515,Z1518,Z2482,Z3703⟩,⟨Z820,(R u36 Z1726 36),Z2815,(R (R Z3953 u14 14) u78 78)⟩,⟨Z1037,(R u101 Z1986 101),(R Z3208 u125 125),Z1037⟩⟩,⟨⟨(R u36 Z159 36),(R u10 Z1294 10),Z2343,Z3519⟩,⟨Z546,Z1560,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩,⟨(R Z908 u17 17),Z1782,(R Z2856 u117 117),Z4048⟩,⟨(R u21 Z1082 21),Z2025,Z3294,(R u21 Z1082 21)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1391 u89 89) u123 123),Z2390,Z3598⟩,⟨(R Z612 u74 74),(R u79 Z1587 79),(R (R Z2646 u113 113) u123 123),Z3895⟩,⟨Z956,(R u37 Z1873 37),Z2910,Z4075⟩,⟨(R Z1154 u151 151),(R u57 Z2070 57),Z3321,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1168 85),Z2117,Z3327⟩,⟨Z372,Z1425,(R Z2408 u15 15),Z3604⟩,⟨(R Z617 u74 74),(R u79 Z1595 79),(R (R Z2694 u100 100) u124 124),Z3908⟩,⟨Z969,(R u101 Z1891 101),(R u57 Z2926 57),Z4116⟩⟩,⟨⟨(R u1 Z91 1),Z1200,(R Z2218 u105 105),Z3425⟩,⟨(R u10 Z462 10),(R u21 Z1458 21),(R u79 Z2428 79),Z3661⟩,⟨Z797,Z1647,Z2792,Z3933⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R Z3129 u53 53),Z4141⟩⟩,⟨⟨Z147,Z1226,(R u37 Z2285 37),Z3491⟩,⟨Z528,Z1527,Z2487,Z3749⟩,⟨Z894,Z1732,(R Z2830 u53 53),Z4017⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨Z175,Z1341,Z2356,Z3545⟩,⟨Z554,Z1575,Z2613,Z3817⟩,⟨Z926,(R (R Z1813 u97 97) u100 100),Z2869,Z4056⟩,⟨(R u85 Z1106 85),Z2035,Z3305,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,Z1180,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3372⟩,⟨(R Z377 u136 136),Z1432,Z2413,Z3611⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1599 79),Z2764,Z3914⟩,⟨Z982,(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122),Z4123⟩⟩,⟨⟨(R u1 Z102 1),Z1205,Z2250,Z3441⟩,⟨(R u10 Z474 10),Z1500,Z2444,Z3668⟩,⟨(R (R Z801 u14 14) u15 15),Z1656,(R Z2802 u117 117),(R (R Z3943 u14 14) u78 78)⟩,⟨Z1023,(R u37 Z1970 37),Z3168,Z4152⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3498⟩,⟨(R Z538 u15 15),Z1539,Z2547,Z3755⟩,⟨Z898,Z1765,Z2839,Z4032⟩,⟨(R u85 Z1062 85),(R u36 Z2016 36),(R (R Z3258 u123 123) u125 125),(R u85 Z1062 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2369,Z3550⟩,⟨Z565,(R Z1579 u15 15),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩,⟨Z943,(R u36 Z1825 36),(R (R Z2882 u52 52) u184 184),Z4063⟩,⟨(R u21 Z1131 21),Z2051,(R Z3312 u124 124),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z1189,Z2185,Z3412⟩,⟨Z404,(R Z1443 u124 124),(R u79 Z2417 79),Z3635⟩,⟨(R u79 Z766 79),Z1614,Z2768,Z3922⟩,⟨Z989,(R u37 Z1911 37),(R u122 (R u121 Z2981 121) 122),Z4129⟩⟩,⟨⟨(R u65 Z117 65),Z1216,(R (R Z2270 u100 100) u124 124),Z3449⟩,⟨(R (R u10 Z481 10) u14 14),Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u79 Z811 79),(R u36 Z1723 36),Z2812,(R (R Z3950 u14 14) u78 78)⟩,⟨Z1031,(R u37 Z1974 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1031⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1254 57),Z2335,Z3505⟩,⟨(R u79 Z543 79),Z1554,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3769⟩,⟨Z903,(R u36 Z1773 36),Z2850,Z4042⟩,⟨(R u21 Z1078 21),(R u36 Z2022 36),(R (R Z3263 u123 123) u125 125),(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1388 u89 89),Z2385,Z3557⟩,⟨(R u10 Z576 10),Z1584,(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨Z953,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2907,Z4070⟩,⟨(R u21 Z1142 21),(R Z2058 u100 100),Z3317,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3418⟩,⟨(R u10 (R u1 Z415 1) 10),Z1447,(R u79 Z2424 79),Z3644⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2777 u53 53),Z3929⟩,⟨Z1001,(R u101 Z1933 101),(R u57 Z3112 57),Z4134⟩⟩,⟨⟨(R u65 Z128 65),Z1221,Z2276,Z3473⟩,⟨Z516,(R Z1521 u14 14),Z2483,Z3742⟩,⟨Z821,(R u36 Z1727 36),Z2823,(R (R Z3954 u14 14) u78 78)⟩,⟨Z1039,(R u101 Z1987 101),Z3211,Z1039⟩⟩,⟨⟨(R u36 Z160 36),(R u10 Z1296 10),Z2346,Z3521⟩,⟨Z547,Z1562,(R Z2590 u113 113),Z3811⟩,⟨Z920,Z1785,(R Z2858 u117 117),Z4049⟩,⟨(R u21 Z1083 21),Z2026,Z3298,(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1393 u89 89) u123 123),Z2394,Z3599⟩,⟨(R Z613 u74 74),Z1588,Z2674,(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z957 u17 17),(R u37 Z1875 37),Z2911,Z4077⟩,⟨(R u85 Z1156 85),(R u57 Z2074 57),Z3322,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
