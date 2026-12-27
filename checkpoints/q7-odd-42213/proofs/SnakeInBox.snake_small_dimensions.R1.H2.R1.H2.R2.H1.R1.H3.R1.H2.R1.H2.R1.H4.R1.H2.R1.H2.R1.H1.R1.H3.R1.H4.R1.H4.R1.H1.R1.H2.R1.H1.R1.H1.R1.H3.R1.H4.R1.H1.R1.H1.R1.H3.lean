import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s289953 : Store4 := (node (node (node (node (node (lf 9798992004) (lf 14564384981) (lf 9798992004) (lf 9798992004)) (node (lf 5838675991) (lf 7047274537) (lf 5838675991) (lf 5838675991)) (node (lf 8707709976289488437388) (lf 9408965512754617893054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17114325167)) (node (node (lf 92919001325703) (lf 14832853205) (lf 92919001325703) (lf 92919001325703)) (node (lf 1269907) (lf 1007667) (lf 1269907) (lf 1269907)) (node (lf 106114751783057) (lf 3285391) (lf 106114751783057) (lf 106114751783057)) (lf 125908377182341)) (node (node (lf 9731956871) (lf 15101321423) (lf 9731956871) (lf 9731956871)) (node (lf 53328528744465) (lf 1728691) (lf 53328528744465) (lf 53328528744465)) (node (lf 4161060886) (lf 2064508) (lf 4161060886) (lf 4161060886)) (lf 14966989007)) (node (node (lf 151738241974293) (lf 15504023779) (lf 151738241974293) (lf 151738241974293)) (node (lf 125906229469349) (lf 16980598971) (lf 125906229469349) (lf 125906229469349)) (lf 16980091067) (lf 117112149942421))) (node (node (node (lf 13221601413) (lf 14564384921) (lf 13221601413) (lf 13221601413)) (node (lf 14429659287) (lf 15638257893) (lf 14429659287) (lf 14429659287)) (node (lf 11879702695) (lf 141304224555201) (lf 11879702695) (lf 11879702695)) (lf 35738289045536)) (node (node (lf 10268778629) (lf 16980386013) (lf 10268778629) (lf 10268778629)) (node (lf 12684845205) (lf 2007267) (lf 12684845205) (lf 12684845205)) (node (lf 483379) (lf 3277179) (lf 483379) (lf 483379)) (lf 14430036103)) (node (node (lf 13892968591) (lf 14967038159) (lf 13892968591) (lf 13892968591)) (node (lf 1319057) (lf 16980549813) (lf 1319057) (lf 1319057)) (lf 106115288604825) (lf 15101206735)) (node (node (lf 117110136283283) (lf 9003074085041039229124) (lf 117110136283283) (lf 117110136283283)) (node (lf 1368103) (lf 68726725247036) (lf 1368103) (lf 1368103)) (lf 16980123837) (lf 9003002018649834406036))) (node (node (node (lf 9597689991) (lf 14967070875) (lf 9597689991) (lf 9597689991)) (node (lf 1253401) (lf 139104127590605) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 3178773) (lf 16040583343) (lf 16040583343)) (lf 9445602264933595480224)) (node (node (lf 9731940485) (lf 1826911) (lf 9731940485) (lf 9731940485)) (node (lf 990895282450497676) (lf 2023651) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 32988906012692) (lf 1474612) (lf 32988906012692) (lf 32988906012692)) (lf 972891882010476680)) (node (node (lf 10403094675) (lf 53332690051105) (lf 10403094675) (lf 10403094675)) (node (lf 15100813465) (lf 17114783959) (lf 15100813465) (lf 15100813465)) (lf 12550824091) (lf 14698586323)) (node (node (lf 99516071190661) (lf 7382827111) (lf 99516071190661) (lf 99516071190661)) (node (lf 163831125229612) (lf 9445872510601273245884) (lf 163831125229612) (lf 163831125229612)) (lf 4362592315) (lf 712726))) (node (node (node (lf 1122313) (lf 68725987057749) (lf 1122313) (lf 1122313)) (node (lf 6789122479188201341064) (lf 1957999) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362477609) (lf 3260715) (lf 4362477609) (lf 4362477609)) (lf 15369609413)) (node (node (lf 13758472325) (lf 15101321435) (lf 13758472325) (lf 13758472325)) (node (lf 999887088542466190) (lf 2056403) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 9002857885867424645268) (lf 1753174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14631420108)) (node (node (lf 7748434236364146507923) (lf 53332488618016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15101075617) (lf 8389615675) (lf 15101075617) (lf 15101075617)) (lf 35738221977645) (lf 14698569875)) (node (node (lf 14295408773) (lf 9076870067985174806694) (lf 14295408773) (lf 14295408773)) (node (lf 11611185293) (lf 69827176415294) (lf 11611185293) (lf 11611185293)) (lf 140200686117051) (lf 9076770979996205891734)))) (node (node (node (node (lf 9463472261) (lf 119311441764505) (lf 9463472261) (lf 9463472261)) (node (lf 152837887819799) (lf 860261) (lf 152837887819799) (lf 152837887819799)) (node (lf 3288719399) (lf 141304359002337) (lf 3288719399) (lf 3288719399)) (lf 1581121)) (node (node (lf 10268778631) (lf 123709890928845) (lf 10268778631) (lf 10268778631)) (node (lf 1532059) (lf 999474) (lf 1532059) (lf 1532059)) (node (lf 106114751766673) (lf 3252619) (lf 106114751766673) (lf 106114751766673)) (lf 14430101703)) (node (node (lf 11745239183) (lf 17114603743) (lf 11745239183) (lf 11745239183)) (node (lf 53330676293657) (lf 9224480056518695862450) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 2080894) (lf 106115288703145) (lf 106115288703145)) (lf 16040714383)) (node (node (lf 99516071190675) (lf 7248609381) (lf 99516071190675) (lf 99516071190675)) (node (lf 125906229502117) (lf 1144052860663316666) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 121510330671253))) (node (node (node (lf 13221666949) (lf 14564368537) (lf 13221666949) (lf 13221666949)) (node (lf 118207768879239) (lf 15638241449) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819226791) (lf 141304291885280) (lf 12819226791) (lf 12819226791)) (lf 35738154827808)) (node (node (lf 10268844169) (lf 139103053717709) (lf 10268844169) (lf 10268844169)) (node (lf 14832328853) (lf 2007251) (lf 14832328853) (lf 14832328853)) (node (lf 12550840499) (lf 1179664) (lf 12550840499) (lf 12550840499)) (lf 118211393151111)) (node (node (lf 927837190414786694) (lf 17114587351) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1581217) (lf 16443547861) (lf 1581217) (lf 1581217)) (lf 105565532881064) (lf 15101206733)) (node (node (lf 10268876933) (lf 8707908163813707907236) (lf 10268876933) (lf 10268876933)) (node (lf 6912548903) (lf 9445872513900345000124) (lf 6912548903) (lf 6912548903)) (lf 16980091061) (lf 9002984002601856041108))) (node (node (node (lf 10134560903) (lf 14698569883) (lf 10134560903) (lf 10134560903)) (node (lf 18143619768341) (lf 139104127590573) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452239) (lf 3227927) (lf 16040452239) (lf 16040452239)) (lf 9445602264933327044768)) (node (node (lf 11611021453) (lf 69825498701911) (lf 11611021453) (lf 11611021453)) (node (lf 990895282853150860) (lf 2023635) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1044953874094915720)) (node (node (lf 10403111059) (lf 53332622934096) (lf 10403111059) (lf 10403111059)) (node (lf 12953329809) (lf 16577781975) (lf 12953329809) (lf 12953329809)) (lf 16845856923) (lf 14295916691)) (node (node (lf 117108257235077) (lf 6980165670) (lf 117108257235077) (lf 117108257235077)) (node (lf 12483674284) (lf 2089087) (lf 12483674284) (lf 12483674284)) (lf 4362592303) (lf 9076798002144061571270))) (node (node (node (lf 22541666230281) (lf 191323345518685) (lf 22541666230281) (lf 22541666230281)) (node (lf 7969714099905612644488) (lf 8523735143) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3288670225) (lf 3178813) (lf 3288670225) (lf 3288670225)) (lf 15369674949)) (node (node (lf 13758734477) (lf 123710025162959) (lf 13758734477) (lf 13758734477)) (node (lf 999903581619568790) (lf 2056371) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228276247) (lf 1835104) (lf 4228276247) (lf 4228276247)) (lf 14027432077)) (node (node (lf 1220629) (lf 8302034753247350751392) (lf 1220629) (lf 1220629)) (node (lf 1351717) (lf 1702429936701104186) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 1744981)) (node (node (lf 14295670933) (lf 1908841) (lf 14295670933) (lf 14295670933)) (node (lf 15906218149) (lf 9445881521099733975230) (lf 15906218149) (lf 15906218149)) (lf 12953575599) (lf 9076798002144061472918)))) (node (node (node (node (lf 10000343173) (lf 15101272279) (lf 10000343173) (lf 10000343173)) (node (lf 118207768879251) (lf 7047258153) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 141304359002305) (lf 4228259887) (lf 4228259887)) (lf 35738289143856)) (node (node (lf 11342520455) (lf 139103322218709) (lf 11342520455) (lf 11342520455)) (node (lf 1794203) (lf 2023669) (lf 1794203) (lf 1794203)) (node (lf 1466419) (lf 3162491) (lf 1466419) (lf 1466419)) (lf 13893165191)) (node (node (lf 11745222791) (lf 140202699612375) (lf 11745222791) (lf 11745222791)) (node (lf 53330676293649) (lf 16980549861) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703129) (lf 1712209)) (node (node (lf 12147925139) (lf 6980149284) (lf 12147925139) (lf 12147925139)) (node (lf 125906229436549) (lf 2072701) (lf 125906229436549) (lf 125906229436549)) (lf 12953559221) (lf 9003002018649834406084))) (node (node (node (lf 13221798021) (lf 15101272217) (lf 13221798021) (lf 13221798021)) (node (lf 14429642899) (lf 1941613) (lf 14429642899) (lf 14429642899)) (node (lf 16040452263) (lf 1157564759124213952) (lf 16040452263) (lf 16040452263)) (lf 141300197695665)) (node (node (lf 11342651529) (lf 14832804045) (lf 11342651529) (lf 11342651529)) (node (lf 990879889287708812) (lf 2007219) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12148170899) (lf 1245208) (lf 12148170899) (lf 12148170899)) (lf 127008023044231)) (node (node (lf 2951695242168969052172) (lf 1843297) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 1843361) (lf 16443547829) (lf 1843361) (lf 1843361)) (lf 105565532782744) (lf 15101206673)) (node (node (lf 12147957909) (lf 9003056068993060733092) (lf 12147957909) (lf 12147957909)) (node (lf 95668787273862) (lf 9445872513899808129212) (lf 95668787273862) (lf 95668787273862)) (lf 16980091053) (lf 9003002018649834291348))) (node (node (node (lf 13355786375) (lf 9224371956933029675162) (lf 13355786375) (lf 13355786375)) (node (lf 17593863946260) (lf 130307497500845) (lf 17593863946260) (lf 17593863946260)) (node (lf 8781505959783715618958) (lf 3162411) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445602263833815416992)) (node (node (lf 13758505101) (lf 192420978090070) (lf 13758505101) (lf 13758505101)) (node (lf 14966595739) (lf 2023603) (lf 14966595739) (lf 14966595739)) (node (lf 9002857885867424759956) (lf 1572928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1044953874766020744)) (node (node (lf 12013756563) (lf 53332622934048) (lf 12013756563) (lf 12013756563)) (node (lf 12953329817) (lf 2056315) (lf 12953329817) (lf 12953329817)) (lf 1548349) (lf 14698602707)) (node (node (lf 117110136316053) (lf 9076870068535266394310) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 69827243532351) (lf 4094042157) (lf 4094042157)) (lf 8523358271) (lf 8191327264458147414166))) (node (node (node (lf 84122371432583) (lf 123709890978005) (lf 84122371432583) (lf 84122371432583)) (node (lf 7969822190145161576596) (lf 140203773452495) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362477585) (lf 3178845) (lf 4362477585) (lf 4362477585)) (lf 14295801989)) (node (node (lf 918828891648401540) (lf 140202833862871) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 999903581619536014) (lf 1859795) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4161159206) (lf 1867876) (lf 4161159206) (lf 4161159206)) (lf 14832738501)) (node (node (lf 46732801155093) (lf 9445746397716005191840) (lf 46732801155093) (lf 46732801155093)) (node (lf 55528894308389) (lf 17114833147) (lf 55528894308389) (lf 55528894308389)) (lf 11658900734477227950124) (lf 753749)) (node (node (lf 117110136283269) (lf 7047274597) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684992653) (lf 9445881521099197104318) (lf 12684992653) (lf 12684992653)) (lf 140200686117039) (lf 9076798001593970114710)))) (node (node (node (node (lf 13221568645) (lf 123709622509721) (lf 13221568645) (lf 13221568645)) (node (lf 10268893319) (lf 860201) (lf 10268893319) (lf 10268893319)) (node (lf 7449485359) (lf 141304358772929) (lf 7449485359) (lf 7449485359)) (lf 35738289143840)) (node (node (lf 84122371432581) (lf 15101305045) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684894363) (lf 2056437) (lf 12684894363) (lf 12684894363)) (node (lf 434227) (lf 3187075) (lf 434227) (lf 434227)) (lf 15503909063)) (node (node (lf 13892706439) (lf 140202699579599) (lf 13892706439) (lf 13892706439)) (node (lf 1319065) (lf 16980549845) (lf 1319065) (lf 1319065)) (lf 101716973658265) (lf 6510223377)) (node (node (lf 14295408787) (lf 130307766132901) (lf 14295408787) (lf 14295408787)) (node (lf 1026915284316102788) (lf 68727731888189) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139101174472885) (lf 8117540287063797563540))) (node (node (node (lf 7231862348606289805445) (lf 14832853147) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 14429642887) (lf 8389501029) (lf 14429642887) (lf 14429642887)) (node (lf 12819226767) (lf 141304291655872) (lf 12819226767) (lf 12819226767)) (lf 9445602264933595545760)) (node (node (lf 1155085) (lf 16980353237) (lf 1155085) (lf 1155085)) (node (lf 990895282853200020) (lf 2056439) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 32988906012708) (lf 1376296) (lf 32988906012708) (lf 32988906012708)) (lf 1035945575865442438)) (node (node (lf 6493974569610265067656) (lf 53332690051153) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953329817) (lf 16443416757) (lf 12953329817) (lf 12953329817)) (lf 8254890043) (lf 14430150867)) (node (node (lf 14295441557) (lf 9003074085041038983332) (lf 14295441557) (lf 14295441557)) (node (lf 468400752277356552) (lf 9335178535360133824700) (lf 468400752277356552) (lf 468400752277356552)) (lf 1564735) (lf 770135))) (node (node (node (lf 13355901063) (lf 1810525) (lf 13355901063) (lf 13355901063)) (node (lf 17593863929864) (lf 138554371571884) (lf 17593863929864) (lf 17593863929864)) (node (lf 4362477613) (lf 3244331) (lf 4362477613) (lf 4362477613)) (lf 14295867589)) (node (node (lf 11610988677) (lf 123710025195735) (lf 11610988677) (lf 11610988677)) (node (lf 14966546583) (lf 2056419) (lf 14966546583) (lf 14966546583)) (node (lf 9002857884217955877012) (lf 1736788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1044953874766004360)) (node (node (lf 14161240211) (lf 53332622835744) (lf 14161240211) (lf 14161240211)) (node (lf 15100813465) (lf 8523849851) (lf 15100813465) (lf 15100813465)) (lf 35738222026805) (lf 14430134419)) (node (node (lf 12147925125) (lf 9076843046387410583718) (lf 12147925125) (lf 12147925125)) (node (lf 7315267629) (lf 69827176546366) (lf 7315267629) (lf 7315267629)) (lf 12953575611) (lf 9076798002144061571222))) (node (node (node (lf 9731907719) (lf 139103322218715) (lf 9731907719) (lf 9731907719)) (node (lf 7969822190145161576584) (lf 140203773452463) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318524493969) (lf 3162463) (lf 97318524493969) (lf 97318524493969)) (lf 15369543813)) (node (node (lf 1171471) (lf 15101321431) (lf 1171471) (lf 1171471)) (node (lf 1318945) (lf 1859763) (lf 1318945) (lf 1318945)) (node (lf 4161159190) (lf 1884262) (lf 4161159190) (lf 4161159190)) (lf 13758931085)) (node (node (lf 151736094490645) (lf 9445746396616225063072) (lf 151736094490645) (lf 151736094490645)) (node (lf 99517145063557) (lf 16980599003) (lf 99517145063557) (lf 99517145063557)) (lf 106115557187765) (lf 696340)) (node (node (lf 1237015) (lf 860263) (lf 1237015) (lf 1237015)) (node (lf 15906218125) (lf 9445881518900173848766) (lf 15906218125) (lf 15906218125)) (lf 17114341567) (lf 123709622509781)))))
set_option maxRecDepth 65536 in
private def p289953 : Prog := (q (q (q (q (q (q (q (q (w 0x4ce09982ad0271 0xbe209cc07701be 0x5f407942ad85ae 0x6fc01e417982f2) (w 0xbc415382ec82fb 0xb4412381f2854f 0x9ac154826e848f 0x44e089804a84d7)) (q (w 0x6e2137c2a1027d 0x79a154c2410472 0x4fa0f3c1ed0556 0xb440fb41ed824e) (w 0x7ea178c08905db 0x68c0fac1f50566 0x6740f543458476 0x5ec079434780fa))) (q (q (w 0x1d40f4417782ee 0xd2616e82ea82f7 0xbea1a5c18101e5 0x69c0fc434d82fe) (w 0xd4611f81f6869f 0x7ea1a9c19703c9 0x7ee168824b0352 0x7d20bdc2cf02f5)) (q (w 0x5d417c43558352 0xd26181834886af 0xbaa1acc1a90001 0xbc21adc16b0592) (w 0x31c04d42f18496 0xc4e191831286bb 0xc8e036806f0665 0x7e4199c2ab05d5)))) (q (q (q (w 0xd8611b835486bf 0x9c21b1c2df0429 0x640db43658536 0x6840f54019838a) (w 0xc44193831486cf 0xa5a030c06101e2 0xda6134826d01f6 0x4f2119c23303dd)) (q (w 0x5b4079436b824e 0xdb6059816182c2 0xcaa1b7c12d00b1 0x71c12b43718192) (w 0x42c084819086e7 0xc5e18b80f08217 0x4da0afc15f01e5 0xc405943758576))) (q (q (w 0xde60d081e686ef 0xb0a1bdc22f03d1 0x7c20a8c15302a2 0x58c0af415380fe) (w 0x64c0c7812102bf 0x27c002809c86fb 0x5dc0848192800b 0x5da04fc16302be)) (q (w 0x4260c781950246 0x5dc09080430229 0x4240b1815f013e 0xbac15d8134813f) (w 0x7740ef821700b6 0x58e02280bc822b 0xb3c0e7807503d5 0x64e11281e8831f))))) (q (q (q (q (w 0x65617e82af05fd 0x5f2089c1c30225 0x8141a240098012 0x63e101818e82fb) (w 0x4220e1c08f03f5 0x34c04f410981a6 0x4561648114813f 0x3c20fdc31501e1)) (q (w 0xca416d40f18632 0xb6e19282da85fb 0x7ea17fc327063d 0xc9c16d41fb864e) (w 0x3c619080f085b7 0x3ba18ac1270261 0x7aa00dc11b0036 0xb7417d40ef8402))) (q (q (w 0x7ec18d815c8237 0x48c09080f282bb 0x75c04680588243 0x194046c0a1025a) (w 0x7ee1ba82ee8247 0x36c146821700b6 0x99413181dd03be 0x77a18cc2c9067a)) (q (w 0xc6419b431b80b6 0xb4408d4319850e 0x8040f4431f82fe 0xb24117832180f6) (w 0xbba18cc319039e 0x3ac1394325845e 0x1a403e800081d7 0x1f618c833880d3)))) (q (q (q (w 0x91a0d2c1a50361 0x8ac1a942478346 0x1f60b5807c8457 0x7da09ec2a10279) (w 0xd52139c1cf0402 0xa3c1314319811e 0xc82193c33d0682 0xa8a190c1cf059e)) (q (w 0x9240fa41298252 0xca604781a90372 0x1f603e8287064d 0xbda1a2c2cf068d) (w 0x5da083c105020e 0x53409943478066 0x40c09e810686a7 0x69c0f94107820a))) (q (q (w 0x40c0a0413d85a6 0x3d41744105820a 0x4dc15d82ea85d3 0x21bac2c902ce) (w 0x3dc174400d801a 0xba610081e481ef 0xcda1bfc05b015d 0xa841ab427384e6)) (q (w 0x73c09e42a1827e 0x92c1a1413d8402 0xdf4088815e8703 0x27e0698109013e) (w 0xa8a069c29f0329 0x8640ee41098276 0x57e0d181b88223 0x3b20cac1750541)))))) (q (q (q (q (q (w 0x3b613b8275021a 0x6c2086c1c10369 0x77419b40138026 0x39e0cd80e68433) (w 0x2ec05c810f0095 0x7240e581b90472 0x43e01180008097 0x79a13ac23103dd)) (q (w 0x8c41ab437d844a 0xe1609680008707 0x39a1c3c2310631 0x60417d40e7833a) (w 0x19603280008713 0x1921c5c1cf03c9 0x4c0be406580ee 0x78c11181b90392))) (q (q (w 0x7c2009c1a9043a 0xa0c19340818102 0x1740ef438d867a 0xd0c16b834080bb) (w 0xc2612e83070612 0x2e0f2800b03d1 0x204ac0c30129 0xe241a1438f80a2)) (q (w 0x49c15143898466 0xe3e039838e8723 0xe321c9c111066d 0xc24151439585ca) (w 0xe5e04083388613 0xb5c1a182d10699 0xe66040832c869b 0xe6e100820b0672)))) (q (q (q (w 0x1e4000439d83d2 0x3c417e439f80a2 0xe8e1cf839c8743 0xa3c1d2c28304c5) (w 0x26c015832a851f 0xe9e12c839b038e 0xea6013839b0135 0x31c1d380c50656)) (q (w 0xe341cd8378874f 0x28400083a7042e 0xe3c17281f100fe 0xc4021836c874f) (w 0xc04159839c8087 0x44a159c2c705ba 0x54c05e41138086 0x8bc00082b30226))) (q (q (w 0xe3c0b780c70142 0xe8a089c1750686 0x44c1a042b3858e 0x2089c337074e) (w 0x284117816b06ee 0x44a1b6c0c50656 0x5640c5411384ea 0xc44078805f022e)) (q (w 0x4ec15182db05fa 0x8640f781f104a2 0x44c0ed811103be 0x2440b9817502e2) (w 0x60402480bc80bf 0xdc01c80f30372 0x2840aa80010166 0x1fc0c380a3018e))))) (q (q (q (q (w 0x85c12883430462 0x86411981ef03e2 0x17c19b81df00b6 0xe6c1bc833c806f) (w 0x74c000828d074a 0xb7416382b305de 0x12614282648073 0x61c0aa822f0071)) (q (w 0x3840994039871e 0xe401b40f1828e 0x44e02f82330686 0x2cc0a5811f02c1) (w 0x10c0188099009e 0x7b4000807f004e 0xcac19880a1045e 0x44c05f80c506da))) (q (q (w 0xcd401b838f00be 0x40c0304043814a 0x4c416c825101ee 0xdac1518187030a) (w 0x2030c12702b6 0x31419580a10752 0x4e204cc38f017e 0x408c832f028e)) (q (w 0x6240c381550142 0x1fc03083310132 0x10c1a081f103de 0x29402f803703b6) (w 0xcf201bc3350122 0x4641d2832f01e2 0xb7416482ef051a 0xa8c08183a08087)))) (q (q (q (w 0xcc4093836b02ae 0x77c10b805b0086 0xbcc01c83370432 0x6240c380f502aa) (w 0xc4c18b40398682 0x10e0f681570106 0x3d4083805f82ba 0x20e04881870312)) (q (w 0x4da04cc14f0251 0x63c0918125001a 0xcdc19182a3059e 0x10c08882d70662) (w 0xce404881070106 0x2640c480f502aa 0x80c178400d830e 0x20e19b8043839e))) (q (q (w 0x341a180390222 0x82404d400d8672 0x403580270073 0x2fc062832b0142) (w 0xa41ae40278112 0xbc402d81d70002 0x224139820903be 0x5d41a1838105a2)) (q (w 0xcd419d8027001a 0x3619d80370672 0x9e12d81cb0371 0x81c044823f02fa) (w 0x8ec0e4825a806f 0xde068803680d7 0x1cc078c1df066d 0x834014809b00b6))))))) (q (q (q (q (q (q (w 0xce406881f100fe 0xde052800d006e 0xde01b80a10001 0x772006c00d044e) (w 0x3407bc337042e 0x124197400d806e 0x39406f833d006f 0x40b2813301b6)) (q (w 0xcf2081c145071e 0x82c04e411381c2 0x46602980cf022f 0x40e1c781450206) (w 0xe3c0678153022d 0x1208bc00d01ee 0x45c19c82030112 0xe3c08c8001019e))) (q (q (w 0x26a002c00d01ee 0x45e00080cf0052 0x7aa024c0dd0091 0x46616580dd8336) (w 0xcbc1988049067a 0x984076411f839e 0xcfc19e82d3034e 0xcbc13d8281050a)) (q (w 0x40c1c7811e8247 0x34002814901ee 0x45c02b80dc823f 0x7c419e807f0596) (w 0x40c198838f0092 0xcbc07b811f0672 0x82c00680050292 0xa94175400581ee)))) (q (q (q (w 0xb740bf811b02d2 0xd041a18231060a 0xce4088823303de 0xcdc10682090676) (w 0x33c04e40dd8416 0x14c19781490237 0x67419e80010092 0x79c08183310336)) (q (w 0xce2029c0dd071e 0x1fc044810383e2 0x45e0508116823f 0x45a094c2d3069d) (w 0x3400280dd023e 0x3402983370636 0x50c0994005800a 0x3941c2400d81c2))) (q (q (w 0x7aa029c133026a 0xcfa08bc19b0736 0x67c075826d0512 0xcbc04083390246) (w 0x1f6040807c8273 0x4b419780010272 0x4cc09b8143057e 0x59c1648005065a)) (q (w 0x406f80368273 0x50c01b413b81b6 0xcf409d8055026a 0xde06d81670592) (w 0xb4c0d3828901d9 0x48c075833f04c2 0x3419780810672 0xcb40b38139006e))))) (q (q (q (q (w 0x39c0f54037800a 0x20419b83390402 0x8f406940e78222 0xb8c079830702f2) (w 0x98416982c302a2 0x29409180eb067e 0x39c19d8397065e 0x384000805700aa)) (q (w 0xcb416680e501c6 0xe5401b8341000a 0xc9a02ac0370682 0x4cc0a1832f050a) (w 0x40202bc33d02ca 0x3cc0dc803b052a 0xd3414f829d031a 0xe0419f817f0602))) (q (q (w 0xa8c16b80eb0686 0xad409282bb0256 0x14c09b832f0246 0xb341a08165001a) (w 0x29401b805500ae 0x194002832d072e 0x4f405b8128801b 0x73c13e833f0402)) (q (w 0xc9c1638324806f 0xcf4131828d05aa 0x5a419340538546 0xce419b803700a6) (w 0x14196808100ba 0xcf40068331024e 0x15616a82a2806f 0xcfc14d827f04e1)))) (q (q (q (w 0xb2c0e7811680af 0x20419c8065873e 0xcc401b805d066e 0x36002832d001a) (w 0xb340e781a101dd 0x8140358026806f 0x85c19d823f019a 0xdc19b82190222)) (q (w 0x20419c80a10002 0x1dc0004027865a 0xcda013c02700a2 0x9c198805d00ca) (w 0xe5419680810672 0x9e1a08005014a 0xde04082050671 0xe5a028c2d300ad))) (q (q (w 0xe5a02bc00b03fe 0x89402b8065839e 0x53202bc001058e 0x1ae09a813701be) (w 0xcb402e833102d6 0xcdc18d82c10556 0x4fc03f835080ef 0x5d403582b5024a)) (q (w 0x85c0b583490686 0xb240ef821900b6 0x17404083310672 0xcd419b803700ee) (w 0x141968057065a 0x2840008027001a 0xafc145826c80af 0x3940cf813706a6)))))) (q (q (q (q (q (w 0xbbc14683a5067a 0x77c02d82c905ba 0x5ac0ed8219042e 0x1ae196805d0662) (w 0x1de04c80f502b9 0x5d40c48187020e 0x1ac069c343016f 0xcd406182e500ba)) (q (w 0x194159406b865a 0xcec0358337045e 0x9c050800100ae 0x16002832d001a) (w 0x360f481bd03d5 0xd0c013c2d706ad 0x7da02bc2310486 0xe0200bc1f3002e))) (q (q (w 0x26a032c231004e 0x1fc06780a180de 0x44419b839b03e2 0xd04040832d0046) (w 0xcd41198343060a 0x7c403f835c81bf 0x1bc040832d0416 0xcaa071c081065a)) (q (w 0x5bc08e80bd0082 0x2f2073c1870316 0xce02080330696 0x1340b7803f0179) (w 0xcc195811d0312 0x39c0aa80b3005e 0x94402d80c70146 0x8640ef8217049e)))) (q (q (q (w 0x1fc11880e3066e 0x20419681f103de 0x1406f82330686 0xbc0118398805f) (w 0xe1c12a402f800a 0x8040e781e9042e 0x5c03283408067 0x80401982a5058e)) (q (w 0xe0201fc0c3039e 0x1da026c231032a 0x1de0c48187020a 0x4dc1d281130299) (w 0xbbc160828d026a 0xd0c16882dd03fa 0x134047807702ea 0xd04198816b0592))) (q (q (w 0x864088805d042e 0x140d4803f066e 0x30c0c1802f0672 0x136196809500b6) (w 0x8aa03bc2490371 0x2560e78201058e 0x37e19580c106e5 0x16c0b480b3006a)) (q (w 0xcdc10c81df042e 0x2d412481b9012a 0x6e205ac2310422 0x11402380f30076) (w 0x28c05280b3017a 0x85c02d81690196 0xe6c19b821903be 0x5bc04780b50632))))) (q (q (q (q (w 0xcdc10081c28077 0xec1a0830b0222 0xab201dc335049a 0x70c1a14045870e) (w 0x44419b8201008a 0x9e40748140808f 0xcfc16981fd057a 0xbdc11882990536)) (q (w 0x9bc04781a905f2 0x11c1a083050686 0x1402683350076 0xee196802f0672) (w 0xd0416b81090089 0x84412481b9012a 0xcaa022c2010632 0x95c0dc81c7006a))) (q (q (w 0x3ca023c2310492 0x7ea026c17702c6 0x11c02680ff01f2 0x28c05282c90166) (w 0x16c04981690196 0x77c10b83410662 0xcdc10c811100ba 0x11e03f8335008a)) (q (w 0xb441a0811104e5 0x11c1a18381060a 0x532023c07f066a 0xb0409a813701c2) (w 0xe940d4833d03fa 0xb4416e82ef051a 0xec023818300fe 0xb24002802f0672)))) (q (q (q (w 0x77c02d81dd042e 0xd0402e833102d6 0x174069832d0222 0xec02380c30222) (w 0xcb4002802f0672 0x934179830e809b 0xce401d80470306 0x2961968005005e)) (q (w 0x2941a182d104e5 0xce401d807f009a 0x92c187404d805e 0xec0238183009a) (w 0xce41268005065a 0x3d402f403b805e 0x6240c381070132 0xdea023c1750122))) (q (q (w 0x73c10182c700de 0x11e1728046809b 0xcdc0ef805b0071 0x314195801d009a) (w 0x60c1868047017e 0xd0c19c808b049a 0xe618d809a803b 0x22c1048023019e)) (q (w 0x7d41088076808f 0xcdc10181a9012a 0x11e19a808b008e 0x51410180750235) (w 0xe44198839300bf 0xcd4023834105ae 0xd0c19c808b003a 0x8241c081f4803b)))))))) (q (q (q (q (q (q (q (w 0x74179808b0352 0x1401783390076 0x5a400a835e803b 0x85c02d80dd0136) (w 0xb740ee81df01aa 0xb4404581110682 0x1341a040158106 0xcc41c882d7005f)) (q (w 0x541a1808b00be 0x374011809a802b 0x77c06a821700b6 0x22c00a833703ba) (w 0x3410781b8802b 0x1d4167817b0356 0xe44118833103ea 0x73c04582d7004e))) (q (q (w 0xd0a006c02f0406 0x5419a800d0086 0x274010814a801b 0x140b580a70072) (w 0xcfa010c1df00b6 0xcf40d6826304fa 0x9e15282c503f2 0xb7400b83830685)) (q (w 0x9c17582af05aa 0xcca013c2a7051a 0x22c01080270572 0xcd40ee8217000a) (w 0xcdc08883410412 0x740028015001a 0x94406380e6801b 0x7c40f7807f0462)))) (q (q (q (w 0xcd200ac15503ba 0x3ca00ac01501ba 0x28c1c480b301fe 0x7bc1528231018e) (w 0xd0c02d82dd05d6 0x54153823303be 0xd0200ac1db01ee 0x5619c80150222)) (q (w 0x1fc06380230071 0x5619c801503e2 0xcdc06380870141 0x83c0f440218046) (w 0x82c01040278426 0x140068015066e 0x50c04f400d803a 0x73c174401581be))) (q (q (w 0x95410b80810672 0x13c1a381908043 0x1040518121003e 0x2fc06081650656) (w 0x1f40cd8021003f 0x46200ac015065e 0x8040cd81e50156 0x73c1988049067a)) (q (w 0x79405581ea8043 0xb9c0e28252805f 0xbac13d8341036a 0x78c09880a900a6) (w 0xe4416a812700b6 0x73c100802f0336 0xcb419880810672 0xe401383288073))))) (q (q (q (q (w 0x804012802f032e 0x8419781cf0352 0xcb400a80810672 0xb2c163838c802b) (w 0xbd4022813e8043 0xd341a0831f0686 0x8c4093839105aa 0x1ec00f8032804b)) (q (w 0xe5c01080250662 0x561968021002a 0xdc40858277067d 0x3cc133801b01d6) (w 0x36c07d807d050e 0xcbc15782b705c2 0x50c1ad8375054e 0x77c08a821700b6))) (q (q (w 0x17419881a903ba 0xce4088834102d2 0xcc200dc3370102 0x5400d401f80ba) (w 0x7c19b4015865a 0xe5200dc2c70592 0xd0408883370596 0xb4417d401f8036)) (q (w 0xb5c0c3834302de 0x1941c8815b05aa 0xfa010c0810672 0xce4088833700f6) (w 0x30c01083310102 0xcb40028015066a 0x861a0801d001a 0xae415781a903f9)))) (q (q (q (w 0xb741a18383011e 0x5600a833505aa 0x17419880f706b5 0x2a41ce4025866e) (w 0x940e7822f05d6 0xcb4002801f002a 0xe5c010801d001a 0xcf2006c00d065a)) (q (w 0xa8200ac291074a 0xbfc05b8093046a 0x8640ef821b063a 0x760ba81db00ba) (w 0xcdc0e78051002d 0xcec1818343003a 0x5200bc33905ca 0x8fc18c4015851a))) (q (q (w 0x8fc1028318803b 0xcda00fc0810672 0x8602d81df00de 0x26a012c01f065a) (w 0x8c1068025010e 0xcec00f832d01a2 0x40a002c005001a 0x6c2006c07f0116)) (q (w 0x86200fc1cb0332 0xcb2012c217044e 0x79a013c037041a 0xcba017c0750336) (w 0x162019c33f01d6 0x214031812d03ae 0x5f41b081b8806f 0x204068832c8073)))))) (q (q (q (q (q (w 0x6a400f80388077 0xca00fc0230116 0xce13d82890516 0xec006805b0135) (w 0x7c19c802303be 0x6e40e481a4801b 0xbc10e82230336 0x36011800d066e)) (q (w 0x9aa00fc0ff052d 0x6da00fc01f0066 0xe60e4802f8066 0x7c15b821f0429) (w 0x1c4072800f04da 0xdc0ea82370002 0xe40dc82cd000a 0x3e0198027001a))) (q (q (w 0x40ec82390429 0xda4072821f05be 0x3c0d7826104da 0x140dc80330366) (w 0x9c0068039059a 0x3c0e5802e801f 0x54c04d400f804e 0x18c01b83390076)) (q (w 0x14007819f0002 0x462007c027001a 0x12c12d402f83a6 0x7c410b823100fe) (w 0xbc10c803b03de 0x403180370672 0x34007802b0052 0xce2006c027000a)))) (q (q (q (w 0x7a007c081011a 0x40dd80e5033e 0x2b411f801d04b6 0x86410b80af02d6) (w 0x20419c800f019a 0xcb40ed8027000a 0x792007c31b001a 0x1a41cb81cf0026)) (q (w 0xaf401983688027 0x79c08c837d0446 0x3c19b819b0026 0x9c166800d065a) (w 0x344120825a801b 0x6e404081c9065a 0xd04112837d032e 0x73c0e88339051e))) (q (q (w 0xa3c1a0400f867a 0xcf40078193003b 0x8dc1b1400f859e 0xd0c1b2833e803f) (w 0x6e411d8247027a 0xa3c19c8341003e 0x65c0f181e10102 0x3c03a832d0026)) (q (w 0xa0c0138005059e 0x16c078800d067a 0x4e08f809a801f 0x334114816b015d) (w 0xcf4007828f0682 0xcda006c005001a 0x8dc19c400f8636 0x6ec0e081ef0372))))) (q (q (q (q (w 0x7e12e825f0462 0xe01e80030025 0xc0e682a904b5 0xd0c0ba81848027) (w 0x96c1958243023a 0x55400981bb006a 0x35c05680af01fa 0x1741968219042e)) (q (w 0x3c19b8331000a 0x7a015c027001a 0xe4416b8343060e 0x2bc05681690682) (w 0x340078331000a 0x940158335004e 0x3e015833501b2 0x8c40f7823f0671))) (q (q (w 0x7e11381270612 0x2b40b681bf0025 0x1403781e7015e 0x4e013800f044e) (w 0x97400b80670001 0x73c11f81930016 0x4c19680810672 0xcd4113824d058e)) (q (w 0xcc4013800f003e 0x3f4004400b801a 0x7340f380af015a 0x15c098825b00b6) (w 0xcd4005834102b6 0x49c0138005003e 0x3c113800d0662 0x1541774009819a)))) (q (q (q (w 0x2e093831502aa 0x962006c06f0659 0x2007c0970032 0x1e411682210652) (w 0x73c08c81e500ce 0xce41cd82cb0336 0xcec0888081066e 0x8bc0f240138012)) (q (w 0x6c1cd819b039e 0x20419c80130682 0x77c10b837e802f 0x5a400b83370432) (w 0x1405f80c3066a 0x2419d80130682 0xa4c064803c802f 0xd0c16e82ef002a))) (q (q (w 0x32c19a806b016e 0x16c0b580b1015e 0x1740ef82170662 0x24400283370432) (w 0xcec00983410036 0x3a00ac0170012 0x7ac0f2805b042e 0x541cd819b039e)) (q (w 0x2040198339002e 0xcec00983410036 0xc84198400f8012 0x16c0ef800b066e) (w 0x20419c83a5051a 0x3c19e838d0036 0xce40e7839c8017 0x3c1c6801b0102))))))) (q (q (q (q (q (w 0x5ac0fd40138016 0x4c19b805d0662 0x6c1d2828d0016 0xa0c13280db071a) (w 0x862005c00f067a 0xe340058217045e 0x164087400b801e 0x7e40e082b5036a)) (q (w 0x2007c1a303ea 0xd62009c08b010a 0x1400981f900b2 0xcd200ac00b065a) (w 0x10c19c401780c2 0x8bc00e401983de 0x2c00c832c8037 0x4c03983668033))) (q (q (w 0x80c0e782d103ee 0x5fc00b401d8596 0x2c004833b02de 0x5c06380ba802f) (w 0x7419c81f100fe 0xcb400280190462 0xb5c1a181db0016 0xcf411783410722)) (q (w 0x22404d40178036 0x6e005832d0033 0x63c00d8007021d 0xce405f8203006e) (w 0xcec00281ef04aa 0x2c19680750012 0x4c1aa8000800f 0x140e78037068a)))) (q (q (q (w 0x1c118800b065a 0x2c063832c8037 0x40e9836e803b 0x2e404d80110052) (w 0xce40f8807f003a 0xcb403a80050036 0x82c00382310016 0x2c19680170662)) (q (w 0x1e10b8219042e 0x44419b800b0019 0x36004833b0682 0x1c0f3819b0729) (w 0xd040888337001a 0xcb410580090676 0xd0408883370016 0x2ba006c0090676))) (q (q (w 0x2ec0c081610042 0x2c1968005018e 0x8cc1a1800d000e 0x7bc11881f100fe) (w 0xdfa004c0090676 0xcb400281df018e 0x13419b80070016 0xce4006800b065a)) (q (w 0x7400c40118012 0x77c02d802d0412 0x124197804d066e 0xce4006800b065a) (w 0x31c05740178012 0x1400cc16b00da 0x34003800b065a 0x5e19e80170662))))) (q (q (q (w 0x5200dc19b0715 0xac415f80030062 0x2b4135826d0522 0x5b4097801d01b6) (w 0x49c019800502aa 0x6c19b81df00b6 0xb14005832d0412 0x2419c8017001a)) (q (w 0xcc2001c011000e 0xcb400280030032 0xe003800d0016 0xd0c0dc824505d9) (w 0x9c402d829b001e 0x4a419f827f03be 0xc0cf81990026 0x6c19b8033000a))) (q (q (w 0xb14005832d0412 0x2419c8017001a 0x4340fa4003800e 0x40af81b90046) (w 0xcc0cf81990026 0x2c1968209002e 0xce400181d503ae 0xa408740018012)) (q (w 0xa440dc81a30366 0x75c0ea800104d2 0xcc1048003057a 0x2419c8017058a) (w 0x5832d001a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok289953 : (runProg 5 (evenMask 217) (s289953,get4 s289953 0) p289953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  intro h14 h15 h27 h28 h33 h44 h58 h59 h60 h64 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u56 := (R (R u33 Z4095 33) u120 120)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s289953 := ⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u100 Z2251 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u27 Z522 27),(R u60 Z2656 60),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1128,Z3263,Z1128,Z1128⟩,(R u79 Z1599 79)⟩,⟨⟨Z175,(R u78 Z2362 78),Z175,Z175⟩,⟨(R u79 (R u78 Z645 78) 79),(R u57 Z2925 57),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1216,Z3823,Z1216,Z1216⟩,Z1758⟩,⟨⟨(R u79 Z331 79),(R u79 Z2417 79),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z795,(R u121 Z2944 121),Z795,Z795⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u33 Z4099 33),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,(R u101 Z1986 101)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u14 14),(R u121 Z2516 121),(R (R (R Z481 u2 2) u9 9) u14 14),(R (R (R Z481 u2 2) u9 9) u14 14)⟩,⟨Z924,(R u121 Z3138 121),Z924,Z924⟩,(R u78 Z1536 78),Z2152⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z2258 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z545 79),(R u100 Z2676 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u85 Z1156 85),Z3306,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨⟨(R u100 Z182 100),(R u78 Z2371 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u78 Z703 78),(R u121 Z2932 121),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3870,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u100 Z1800 100)⟩,⟨⟨(R u79 Z346 79),(R u79 Z2426 79),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u121 Z2979 121),(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,Z1437,(R u100 Z2042 100)⟩,⟨⟨Z495,Z2588,Z495,Z495⟩,⟨Z936,(R (R (R Z3184 u58 58) u64 64) u190 190),Z936,Z936⟩,(R u78 Z1542 78),Z2166⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u101 Z2317 101),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z565,Z2796,Z565,Z565⟩,⟨(R u85 Z1170 85),Z3412,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1656⟩,⟨⟨(R u78 Z284 78),Z2382,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u78 Z722 78),(R u121 Z2936 121),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u33 Z4036 33),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,(R u100 Z1866 100)⟩,⟨⟨(R u65 Z437 65),Z2439,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u79 Z810 79),(R u121 Z3037 121),(R u79 Z810 79),(R u79 Z810 79)⟩,(R u85 Z1490 85),(R u121 Z2096 121)⟩,⟨⟨Z499,(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z499,Z499⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3210,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,(R u27 Z1554 27),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨Z141,Z2341,Z141,Z141⟩,⟨Z612,Z2806,Z612,Z612⟩,⟨(R u56 Z1200 56),Z3522,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u100 Z1750 100)⟩,⟨⟨(R u78 Z291 78),(R u79 Z2412 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u79 Z772 79),(R u121 Z2940 121),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨Z1340,(R u33 Z4083 33),Z1340,Z1340⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨Z455,(R (R (R Z2461 u44 44) u64 64) u176 176),Z455,Z455⟩,⟨(R u78 Z819 78),(R u57 Z3112 57),(R u78 Z819 78),(R u78 Z819 78)⟩,Z1511,(R u121 Z2109 121)⟩,⟨⟨(R u78 Z503 78),Z2646,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u85 Z1108 85),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1583,Z2220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z2253,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z534 u3 3) u9 9) u15 15),(R u60 (R u56 Z2658 56) 60),(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨(R u21 Z1130 21),Z3293,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1606⟩,⟨⟨(R u100 Z176 100),Z2366,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1222,Z3854,Z1222,Z1222⟩,(R u100 Z1796 100)⟩,⟨⟨(R u79 Z334 79),(R u79 Z2418 79),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z796,(R u121 Z2945 121),Z796,Z796⟩,⟨Z1431,(R u33 Z4101 33),Z1431,Z1431⟩,(R u101 Z2000 101)⟩,⟨⟨Z488,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z488,Z488⟩,⟨Z927,(R Z3155 u117 117),Z927,Z927⟩,Z1537,Z2161⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z2264 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z547,(R u100 Z2689 100),Z547,Z547⟩,⟨(R u85 Z1166 85),(R (R Z3311 u120 120) u124 124),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨⟨(R u100 Z185 100),Z2372,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u78 Z704 78),(R u121 Z2933 121),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u121 Z1268 121),(R u33 Z3904 33),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z1809⟩,⟨⟨(R Z349 u69 69),(R u79 Z2427 79),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u121 Z2980 121),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,(R (R Z1442 u91 91) u124 124),(R u100 Z2048 100)⟩,⟨⟨(R u78 Z496 78),Z2590,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u27 Z945 27),Z3207,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u78 Z1545 78),Z2167⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u101 Z2320 101),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z566,Z2797,Z566,Z566⟩,⟨(R u85 Z1171 85),Z3425,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z1657⟩,⟨⟨(R u78 Z287 78),Z2388,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u78 Z723 78),(R u121 Z2937 121),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1335,Z4039,Z1335,Z1335⟩,(R u100 Z1868 100)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u79 Z811 79),(R u121 Z3039 121),(R u79 Z811 79),(R u79 Z811 79)⟩,(R u85 Z1493 85),(R u121 Z2100 121)⟩,⟨⟨Z500,(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),Z500,Z500⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3211,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,(R u27 Z1558 27),Z2217⟩⟩,⟨⟨⟨Z158,(R (R (R Z2353 u14 14) u38 38) u45 45),Z158,Z158⟩,⟨Z613,(R u56 Z2811 56),Z613,Z613⟩,⟨(R u56 Z1201 56),Z3598,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R u100 Z1752 100)⟩,⟨⟨(R u78 Z293 78),Z2413,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u79 Z773 79),(R u121 Z2941 121),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u27 Z1353 27),(R u33 Z4085 33),(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R u101 Z1935 101)⟩,⟨⟨Z459,Z2483,Z459,Z459⟩,⟨Z883,(R (R Z3129 u45 45) u53 53),Z883,Z883⟩,Z1513,Z2117⟩,⟨⟨(R u78 Z504 78),Z2647,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u85 Z1109 85),Z3260,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u79 Z1587 79),Z2221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u100 Z2254 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z542,(R u60 Z2662 60),Z542,Z542⟩,⟨(R u21 Z1131 21),Z3294,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨⟨(R u100 Z177 100),Z2367,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u121 Z2930 121),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1235,Z3865,Z1235,Z1235⟩,(R u100 Z1798 100)⟩,⟨⟨(R u79 Z343 79),Z2420,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z797,(R u121 Z2977 121),Z797,Z797⟩,Z1432,Z2011⟩,⟨⟨(R u78 Z491 78),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z929,Z3158,Z929,Z929⟩,(R u78 Z1538 78),Z2164⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u100 Z2267 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z551 79),Z2753,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 Z1168 85),(R Z3313 u124 124),(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1650⟩,⟨⟨(R u100 Z187 100),(R u78 Z2373 78),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u78 Z719 78),(R u121 Z2934 121),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u121 Z1271 121),(R u33 Z3926 33),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z1811⟩,⟨⟨(R Z377 u136 136),Z2435,(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u121 Z2981 121),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,(R (R Z1445 u91 91) u124 124),(R u100 Z2055 100)⟩,⟨⟨(R u78 Z497 78),Z2591,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R (R Z983 u81 81) u91 91),Z3208,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R u78 Z1546 78),Z2169⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2798,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1180,Z3517,Z1180,Z1180⟩,Z1658⟩,⟨⟨(R u78 Z288 78),(R (R (R Z2404 u15 15) u39 39) u45 45),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u79 Z754 79),(R u121 Z2938 121),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1337,(R u33 Z4065 33),Z1337,Z1337⟩,(R u100 Z1869 100)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u78 Z815 78),Z3105,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1500,(R u121 Z2102 121)⟩,⟨⟨Z501,Z2641,Z501,Z501⟩,⟨(R u21 Z1078 21),Z3227,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u27 Z1560 27),Z2218⟩⟩,⟨⟨⟨Z172,Z2356,Z172,Z172⟩,⟨Z614,Z2849,Z614,Z614⟩,⟨(R u56 Z1202 56),Z3742,(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u100 Z1753 100)⟩,⟨⟨(R Z296 u69 69),Z2414,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u79 Z775 79),(R u121 Z2942 121),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u33 Z4087 33),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,(R u101 Z1936 101)⟩,⟨⟨Z475,Z2484,Z475,Z475⟩,⟨Z898,(R u121 Z3132 121),Z898,Z898⟩,(R Z1525 u14 14),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨Z505,(R u60 Z2649 60),Z505,Z505⟩,⟨(R u85 Z1110 85),Z3261,(R u85 Z1110 85),(R u85 Z1110 85)⟩,Z1588,Z2222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z2256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z543 79),(R u60 (R u56 Z2665 56) 60),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u21 Z1133 21),Z3300,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨⟨Z178,(R u78 Z2368 78),Z178,Z178⟩,⟨(R u78 Z700 78),(R u121 Z2931 121),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3866,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u100 Z1799 100)⟩,⟨⟨(R u79 Z344 79),Z2425,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u121 Z2978 121),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,Z1434,(R u56 Z2031 56)⟩,⟨⟨(R u78 Z492 78),Z2580,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z932 u81 81),Z3168,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1539,Z2165⟩⟩,⟨⟨⟨Z87,(R u101 Z2311 101),Z87,Z87⟩,⟨(R u79 Z556 79),(R u56 Z2764 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1169 85),(R (R Z3315 u120 120) u124 124),(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z1655⟩,⟨⟨Z247,(R u78 Z2374 78),Z247,Z247⟩,⟨(R u78 Z720 78),(R u121 Z2935 121),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u33 Z4020 33),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,(R Z1817 u97 97)⟩,⟨⟨Z400,Z2437,Z400,Z400⟩,⟨(R u79 Z809 79),(R u121 Z2982 121),(R u79 Z809 79),(R u79 Z809 79)⟩,(R u21 Z1456 21),(R u121 Z2093 121)⟩,⟨⟨(R u78 Z498 78),Z2593,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1015 u28 28) u148 148),Z3209,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,Z1553,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2329,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z2803 u117 117) u120 120),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u56 Z1197 56),Z3521,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u100 Z1749 100)⟩,⟨⟨(R u78 Z290 78),Z2409,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u79 Z763 79),(R u121 Z2939 121),(R u79 Z763 79),(R u79 Z763 79)⟩,⟨Z1339,(R u33 Z4081 33),Z1339,Z1339⟩,(R u100 Z1870 100)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u78 Z816 78),(R u57 Z3106 57),(R u78 Z816 78),(R u78 Z816 78)⟩,Z1501,(R u121 Z2106 121)⟩,⟨⟨(R u78 Z502 78),Z2644,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u21 Z1080 21),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u79 Z1582 79),Z2219⟩⟩,⟨⟨⟨(R u100 Z174 100),Z2358,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z616,Z2850,Z616,Z616⟩,⟨Z1214,Z3750,Z1214,Z1214⟩,(R u100 Z1754 100)⟩,⟨⟨Z300,(R u79 Z2415 79),Z300,Z300⟩,⟨Z777,(R u121 Z2943 121),Z777,Z777⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u33 Z4089 33),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,(R u101 Z1938 101)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u14 14),Z2487,(R (R (R Z480 u2 2) u9 9) u14 14),(R (R (R Z480 u2 2) u9 9) u14 14)⟩,⟨Z923,(R u121 Z3137 121),Z923,Z923⟩,Z1527,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨Z512,(R u60 (R u56 Z2652 56) 60),Z512,Z512⟩,⟨(R u85 Z1112 85),Z3262,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u79 Z1589 79),Z2250⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p289953 ok289953)
