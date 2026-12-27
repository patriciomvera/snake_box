import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2505799 : Store4 := (node (node (node (node (node (lf 57349) (lf 1613893) (lf 2007251) (lf 57349)) (node (lf 5704458261) (lf 132506252353743) (lf 3178761) (lf 5704458261)) (node (lf 15100813465) (lf 6241820749) (lf 92368640737296) (lf 15100813465)) (node (lf 1450033) (lf 9076843046387410583718) (lf 1450033) (lf 1450033))) (node (node (lf 13221666949) (lf 127008023044231) (lf 17114783959) (lf 13221666949)) (node (lf 47832446984199) (lf 1744981) (lf 3227943) (lf 47832446984199)) (node (lf 56628003282983) (lf 12913288357932669026382) (lf 131951596797976) (lf 56628003282983)) (node (lf 8855234388183685070992) (lf 132506789388457) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 13745036271623) (lf 7315628109) (lf 137455329968348) (lf 13745036271623)) (node (lf 13745439023113) (lf 51682885550102) (lf 3293509) (lf 13745439023113)) (node (lf 22542605918217) (lf 53332622934048) (lf 126456051843126) (lf 22542605918217)) (node (lf 1107989974220161190) (lf 69826572574799) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 26939175837705) (lf 14966989007) (lf 2105599) (lf 26939175837705)) (node (lf 414348759649124364) (lf 1794139) (lf 3211615) (lf 414348759649124364)) (node (lf 3288719399) (lf 468429893160960036) (lf 123159664394326) (lf 3288719399)) (node (lf 1564847) (lf 508967238012370992) (lf 1564847) (lf 1564847)))) (node (node (node (lf 1204359) (lf 1459212463857246212) (lf 2023635) (lf 1204359)) (node (lf 5704425477) (lf 1080978823360118928) (lf 3211543) (lf 5704425477)) (node (lf 15100813465) (lf 15101305045) (lf 125353990062096) (lf 15100813465)) (node (lf 1369121227842846736) (lf 62129454243941) (lf 1369121227842846736) (lf 1369121227842846736))) (node (node (lf 4764803079) (lf 745549) (lf 16577650871) (lf 4764803079)) (node (lf 100615582834835) (lf 46734747664404) (lf 3244331) (lf 100615582834835)) (node (lf 30239724199943) (lf 15101321431) (lf 116559507521576) (lf 30239724199943)) (node (lf 3691405331) (lf 200118633341004) (lf 3691405331) (lf 3691405331))) (node (node (lf 22541666230281) (lf 14832738501) (lf 69827243532351) (lf 22541666230281)) (node (lf 17593863929864) (lf 9076798002144061571222) (lf 3293511) (lf 17593863929864)) (node (lf 468400752277356552) (lf 9445746397716005126304) (lf 1753174) (lf 468400752277356552)) (node (lf 9076653868811560468630) (lf 140203907735783) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1543675923) (lf 13893165199) (lf 2105569) (lf 1543675923)) (node (lf 12819062927) (lf 6376087635) (lf 3309923) (lf 12819062927)) (node (lf 3154436111) (lf 9003056068993060733092) (lf 139652339056726) (lf 3154436111)) (node (lf 17114325179) (lf 9445818464107209818288) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 2483101701) (lf 116561924366468) (lf 2056371) (lf 2483101701)) (node (lf 116558232961156) (lf 5704933395) (lf 3326231) (lf 116558232961156)) (node (lf 6778331173) (lf 53332690034775) (lf 92369177608216) (lf 6778331173)) (node (lf 16174686383) (lf 62129454243881) (lf 16174686383) (lf 16174686383))) (node (node (lf 10134560903) (lf 1794255) (lf 2089211) (lf 10134560903)) (node (lf 118207768879239) (lf 9002984002601856041108) (lf 3178801) (lf 118207768879239)) (node (lf 10847144912193109417990) (lf 17114587355) (lf 126455112319016) (lf 10847144912193109417990)) (node (lf 303125) (lf 16175177901) (lf 303125) (lf 303125))) (node (node (lf 92919001325701) (lf 1695823) (lf 69827176415294) (lf 92919001325701)) (node (lf 1269787) (lf 123709622509781) (lf 3244363) (lf 1269787)) (node (lf 1044931881915941000) (lf 194620404039779) (lf 1966192) (lf 1044931881915941000)) (node (lf 174826577117230) (lf 131407143362735) (lf 174826577117230) (lf 174826577117230))) (node (node (lf 1677893651) (lf 1712209) (lf 3195139) (lf 1677893651)) (node (lf 999903581216882830) (lf 9224371956933029675162) (lf 3285391) (lf 999903581216882830)) (node (lf 4058562945784431820814) (lf 56631493189671) (lf 139653010145376) (lf 4058562945784431820814)) (node (lf 17114325167) (lf 1007667) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 10000343173) (lf 56630687883271) (lf 2007269) (lf 10000343173)) (node (lf 30238247673863) (lf 14430150867) (lf 3195173) (lf 30238247673863)) (node (lf 125905424130181) (lf 69825498701903) (lf 117657945423896) (lf 125905424130181)) (node (lf 16174686381) (lf 7584161833) (lf 16174686381) (lf 16174686381))) (node (node (lf 13355835527) (lf 7315529805) (lf 1153058959936815324) (lf 13355835527)) (node (lf 14429905047) (lf 52232641372183) (lf 3309887) (lf 14429905047)) (node (lf 127005875364007) (lf 9371954918371161194702) (lf 116560447045686) (lf 127005875364007)) (node (lf 34088551858198) (lf 1957999) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 1155085) (lf 6375989319) (lf 9445881521099197104318) (lf 1155085)) (node (lf 119859250946194) (lf 123159866687700) (lf 3211601) (lf 119859250946194)) (node (lf 15906250925) (lf 55531981545509) (lf 125358553464916) (lf 15906250925)) (node (lf 17114325179) (lf 62129856946257) (lf 17114325179) (lf 17114325179))) (node (node (lf 204821) (lf 53331750395921) (lf 3293443) (lf 204821)) (node (lf 6509830161) (lf 6241869909) (lf 3187075) (lf 6509830161)) (node (lf 12819226791) (lf 495453140528185382) (lf 131956831289446) (lf 12819226791)) (node (lf 17181425824) (lf 67076786634802) (lf 17181425824) (lf 17181425824))))) (node (node (node (node (lf 155653) (lf 55531042086981) (lf 2007219) (lf 155653)) (node (lf 172037) (lf 132505178595473) (lf 3211529) (lf 172037)) (node (lf 1319057) (lf 12839366271999406669900) (lf 100065222246416) (lf 1319057)) (node (lf 62125695688745) (lf 9076870068535266164902) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 13221798021) (lf 117661570228358) (lf 17114783927) (lf 13221798021)) (node (lf 10256632912558071889926) (lf 51132995510293) (lf 3309863) (lf 10256632912558071889926)) (node (lf 30239321546759) (lf 123710025195735) (lf 139648178307096) (lf 30239321546759)) (node (lf 1466419) (lf 131957033582820) (lf 1466419) (lf 1466419))) (node (node (lf 22541666164743) (lf 14027432133) (lf 140753864851676) (lf 22541666164743)) (node (lf 17593863946260) (lf 135804653068487) (lf 3342661) (lf 17593863946260)) (node (lf 468400752277372964) (lf 53332622835744) (lf 131953610063926) (lf 468400752277372964)) (node (lf 1107989974220161174) (lf 69826572574767) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 44531361882121) (lf 16040730831) (lf 141304358904033) (lf 44531361882121)) (node (lf 10805797015) (lf 6376104027) (lf 3318163) (lf 10805797015)) (node (lf 4228259887) (lf 486445941139210276) (lf 125358687682646) (lf 4228259887)) (node (lf 17114325167) (lf 508966138500743216) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 9798992004) (lf 1459221259950268420) (lf 2023603) (lf 9798992004)) (node (lf 117108257235091) (lf 1728595) (lf 3227927) (lf 117108257235091)) (node (lf 15100813457) (lf 15101305037) (lf 126453501706256) (lf 15100813457)) (node (lf 11879702697) (lf 7047274597) (lf 11879702697) (lf 11879702697))) (node (node (lf 2617434119) (lf 745551) (lf 2056315) (lf 2617434119)) (node (lf 12282175639) (lf 50583239688212) (lf 3260715) (lf 12282175639)) (node (lf 56628540203047) (lf 15101321423) (lf 117659019165736) (lf 56628540203047)) (node (lf 12550856883) (lf 200118431940684) (lf 12550856883) (lf 12550856883))) (node (node (lf 9740061023700435124228) (lf 15906480325) (lf 69826438225983) (lf 9740061023700435124228)) (node (lf 720660063086346376) (lf 9076770979996205891734) (lf 3342663) (lf 720660063086346376)) (node (lf 792726454291169416) (lf 9445746397715736690848) (lf 1835104) (lf 792726454291169416)) (node (lf 1126004372998078618) (lf 132507192058063) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 1812127763) (lf 16040845519) (lf 17248952545) (lf 1812127763)) (node (lf 855771900466610318) (lf 8255168603) (lf 3342691) (lf 855771900466610318)) (node (lf 7449468967) (lf 9003074083391570215076) (lf 125359358771296) (lf 7449468967)) (node (lf 12819292335) (lf 9445818463007429755056) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 4630585349) (lf 125358017388676) (lf 1859763) (lf 4630585349)) (node (lf 1237015) (lf 6107619411) (lf 3244315) (lf 1237015)) (node (lf 6778298373) (lf 69825498701915) (lf 100065759117336) (lf 6778298373)) (node (lf 11879686313) (lf 7047274537) (lf 11879686313) (lf 11879686313))) (node (node (lf 11208302727) (lf 14631420108) (lf 2056411) (lf 11208302727)) (node (lf 118209782161559) (lf 9003002017000365523092) (lf 3211569) (lf 118209782161559)) (node (lf 100617059377319) (lf 14967038159) (lf 131952670539816) (lf 100617059377319)) (node (lf 3355738132) (lf 15906676941) (lf 3355738132) (lf 3355738132))) (node (node (lf 92919001391241) (lf 5436465223) (lf 69826371108926) (lf 92919001391241)) (node (lf 155037179535378) (lf 119311441764505) (lf 3260747) (lf 155037179535378)) (node (lf 2441262) (lf 15504023779) (lf 2080894) (lf 2441262)) (node (lf 174830805049390) (lf 1080995317645164718) (lf 174830805049390) (lf 174830805049390))) (node (node (lf 1677893651) (lf 62128917192783) (lf 3227907) (lf 1677893651)) (node (lf 1318945) (lf 1810525) (lf 3342703) (lf 1318945)) (node (lf 11879702695) (lf 495453140528414790) (lf 126459138850916) (lf 11879702695)) (node (lf 17248542897) (lf 811091) (lf 17248542897) (lf 17248542897)))) (node (node (node (lf 11074084997) (lf 1468220762757849094) (lf 2007253) (lf 11074084997)) (node (lf 47830433718279) (lf 14698586323) (lf 3227941) (lf 47830433718279)) (node (lf 94569275629700) (lf 69825364451415) (lf 123155503644696) (lf 94569275629700)) (node (lf 11879653521) (lf 132506789404901) (lf 11879653521) (lf 11879653521))) (node (node (lf 11208417415) (lf 6241755205) (lf 140754267570412) (lf 11208417415)) (node (lf 118209782145159) (lf 51682885648454) (lf 3350935) (lf 118209782145159)) (node (lf 127005875298439) (lf 1843297) (lf 117659958689846) (lf 127005875298439)) (node (lf 30239925518358) (lf 69826572574823) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 5167521805) (lf 7449731143) (lf 9445881518900173848766) (lf 5167521805)) (node (lf 761883) (lf 119311374647448) (lf 3342673) (lf 761883)) (node (lf 15906218149) (lf 59930162274341) (lf 126458065109076) (lf 15906218149)) (node (lf 12819292335) (lf 62129856716849) (lf 12819292335) (lf 12819292335))) (node (node (lf 5704458261) (lf 62128917192721) (lf 3318163) (lf 5704458261)) (node (lf 53328528744465) (lf 53332555767885) (lf 3219847) (lf 53328528744465)) (node (lf 11745419407) (lf 9076870068535266394310) (lf 139653412798566) (lf 11745419407)) (node (lf 140750240481440) (lf 2023669) (lf 140750240481440) (lf 140750240481440))))) (node (node (node (node (lf 141838207991812) (lf 46734412128261) (lf 2056439) (lf 141838207991812)) (node (lf 5704425477) (lf 132506252353741) (lf 3227913) (lf 5704425477)) (node (lf 1843361) (lf 15101305051) (lf 1179664) (lf 1843361)) (node (lf 62125695688721) (lf 9076870067985174806694) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 1543577607) (lf 126457663250566) (lf 16577781975) (lf 1543577607)) (node (lf 10256777027746147745798) (lf 50583239802948) (lf 3162411) (lf 10256777027746147745798)) (node (lf 56628540153895) (lf 15101321435) (lf 100066832859176) (lf 56628540153895)) (node (lf 450611) (lf 1941613) (lf 450611) (lf 450611))) (node (node (lf 13745036271621) (lf 14832771277) (lf 2089087) (lf 13745036271621)) (node (lf 13745371906056) (lf 9076798002144061571270) (lf 3211591) (lf 13745371906056)) (node (lf 468396903785332744) (lf 53332488618016) (lf 139650191573046) (lf 468396903785332744)) (node (lf 1107986125593821334) (lf 69826438291503) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 6493974569610265067656) (lf 14966972615) (lf 17248952545) (lf 6493974569610265067656)) (node (lf 14966595735) (lf 6241869907) (lf 3342687) (lf 14966595735)) (node (lf 7449485359) (lf 9003074085041039229124) (lf 126458199326806) (lf 7449485359)) (node (lf 2089151) (lf 132507057660081) (lf 2089151) (lf 2089151)))) (node (node (node (lf 1089541) (lf 125908377247941) (lf 2056419) (lf 1089541)) (node (lf 117108257235077) (lf 5839167571) (lf 3277079) (lf 117108257235077)) (node (lf 1351717) (lf 14832804045) (lf 131951059927056) (lf 1351717)) (node (lf 132503030849705) (lf 57731273498665) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 4764917767) (lf 181425459019852) (lf 8523833435) (lf 4764917767)) (node (lf 14429659287) (lf 9003002018649834406084) (lf 3309867) (lf 14429659287)) (node (lf 10846928735012546469894) (lf 17114603743) (lf 123156577386536) (lf 10846928735012546469894)) (node (lf 12282388627) (lf 16175177957) (lf 12282388627) (lf 12282388627))) (node (node (lf 92919001325703) (lf 15906611405) (lf 69827176546398) (lf 92919001325703)) (node (lf 972865490711134356) (lf 9076798002144061472918) (lf 3162443) (lf 972865490711134356)) (node (lf 1044931881915957412) (lf 9445746396616225063072) (lf 1867876) (lf 1044931881915957412)) (node (lf 1564735) (lf 140203907735759) (lf 1564735) (lf 1564735))) (node (node (lf 3025491222364862709779) (lf 14966972559) (lf 3162371) (lf 3025491222364862709779)) (node (lf 999903581619568790) (lf 6376087579) (lf 3309933) (lf 999903581619568790)) (node (lf 4228243471) (lf 1892455) (lf 126458870415456) (lf 4228243471)) (node (lf 140200551833775) (lf 1007715) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 4630683653) (lf 1630279) (lf 1728691) (lf 4630683653)) (node (lf 30238247673875) (lf 5839151123) (lf 3326235) (lf 30238247673875)) (node (lf 1315106069458231300) (lf 53332690001999) (lf 1245208) (lf 1315106069458231300)) (node (lf 132503030833321) (lf 7584161893) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 13355786375) (lf 5436448837) (lf 2056379) (lf 13355786375)) (node (lf 118209782145171) (lf 1761367) (lf 3211583) (lf 118209782145171)) (node (lf 100616656707719) (lf 17114587351) (lf 139649252048936) (lf 100616656707719)) (node (lf 1499191) (lf 15906676909) (lf 1499191) (lf 1499191))) (node (node (lf 684626317392527492) (lf 6376005711) (lf 9445881521099734106302) (lf 684626317392527492)) (node (lf 14698111123) (lf 123709622509721) (lf 3293515) (lf 14698111123)) (node (lf 1433773) (lf 1876069) (lf 117661971955796) (lf 1433773)) (node (lf 12819325111) (lf 1144046262788145326) (lf 12819325111) (lf 12819325111))) (node (node (lf 172051) (lf 62127843434513) (lf 3252619) (lf 172051)) (node (lf 2214797329) (lf 53332555817045) (lf 3252619) (lf 2214797329)) (node (lf 12819243183) (lf 495453140528414758) (lf 131956697071716) (lf 12819243183)) (node (lf 12752126112) (lf 811059) (lf 12752126112) (lf 12752126112)))) (node (node (node (lf 13221568645) (lf 1468229558850871302) (lf 16443547861) (lf 13221568645)) (node (lf 47832447000599) (lf 14698602707) (lf 3309861) (lf 47832447000599)) (node (lf 1368103) (lf 69825364418639) (lf 125354526933016) (lf 1368103)) (node (lf 16174686377) (lf 128108608659625) (lf 16174686377) (lf 16174686377))) (node (node (lf 13355901063) (lf 7315497029) (lf 140754267570396) (lf 13355901063)) (node (lf 1253401) (lf 51682885648406) (lf 3178821) (lf 1253401)) (node (lf 1035923583082487942) (lf 53332689952801) (lf 123157516910646) (lf 1035923583082487942)) (node (lf 100617327796375) (lf 62129856897103) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13892722831) (lf 7449862223) (lf 17249067249) (lf 13892722831)) (node (lf 270357) (lf 123159866687640) (lf 3342675) (lf 270357)) (node (lf 15906218125) (lf 486445941139456068) (lf 131955623329876) (lf 15906218125)) (node (lf 1564855) (lf 508967238281003088) (lf 1564855) (lf 1564855))) (node (node (lf 1677893637) (lf 12396644407632502292496) (lf 3326211) (lf 1677893637)) (node (lf 10805780625) (lf 6510321749) (lf 3342715) (lf 10805780625)) (node (lf 16040583343) (lf 9076870068535266394278) (lf 139654083887216) (lf 16040583343)) (node (lf 140750240481440) (lf 2056437) (lf 140750240481440) (lf 140750240481440))))) (node (node (node (node (lf 1204357) (lf 55531042021381) (lf 2023651) (lf 1204357)) (node (lf 696341) (lf 1008921229322190992) (lf 3326217) (lf 696341)) (node (lf 10805780625) (lf 14832853205) (lf 116557896908816) (lf 10805780625)) (node (lf 62125695639569) (lf 1908841) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 2617319431) (lf 647245) (lf 16577781943) (lf 2617319431)) (node (lf 10256777044238822162438) (lf 50583239802900) (lf 3195179) (lf 10256777044238822162438)) (node (lf 56627600613383) (lf 123710025162959) (lf 1376296) (lf 56627600613383)) (node (lf 417811) (lf 62129722662989) (lf 417811) (lf 417811))) (node (node (lf 22541666164741) (lf 15906513101) (lf 69827243663423) (lf 22541666164741)) (node (lf 17593863946248) (lf 8191327264458147414166) (lf 3227975) (lf 17593863946248)) (node (lf 468400752277372936) (lf 9445746397716005191840) (lf 1736788) (lf 468400752277372936)) (node (lf 1107989974220062870) (lf 13503584176538181550126) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 7674638256168252833928) (lf 16040714439) (lf 2105585) (lf 7674638256168252833928)) (node (lf 12819062935) (lf 8255152219) (lf 3228003) (lf 12819062935)) (node (lf 4228243495) (lf 9003074085041039229092) (lf 131955757547606) (lf 4228243495)) (node (lf 140200551866551) (lf 9445818464107210014896) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1409359877) (lf 125908377182341) (lf 2056403) (lf 1409359877)) (node (lf 83572884127876) (lf 6107603027) (lf 3293463) (lf 83572884127876)) (node (lf 2751766533) (lf 1826911) (lf 139647641436176) (lf 2751766533)) (node (lf 11879702673) (lf 7584161895) (lf 11879702673) (lf 11879702673))) (node (node (lf 4765048839) (lf 1794253) (lf 207816154374234) (lf 4765048839)) (node (lf 100615582834823) (lf 9003002018649834406036) (lf 3326251) (lf 100615582834823)) (node (lf 10847144907794660253702) (lf 14967070935) (lf 125355600674856) (lf 10847144907794660253702)) (node (lf 417829) (lf 16175177933) (lf 417829) (lf 417829))) (node (node (lf 92918464454789) (lf 15906480269) (lf 69827176546366) (lf 92918464454789)) (node (lf 972865490711134344) (lf 9076798001593970114710) (lf 3195211) (lf 972865490711134344)) (node (lf 1044931881915957384) (lf 6913040483) (lf 1884262) (lf 1044931881915957384)) (node (lf 69823216672815) (lf 140203773452463) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1220629) (lf 16040714383) (lf 3187075) (lf 1220629)) (node (lf 999903581619536014) (lf 4501428942933745877018) (lf 3342701) (lf 999903581619536014)) (node (lf 7449600047) (lf 61029942616135) (lf 131956428636256) (lf 7449600047)) (node (lf 17114325175) (lf 1007699) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 4630814725) (lf 56630687948871) (lf 9224480056518695862450) (lf 4630814725)) (node (lf 47830433718291) (lf 12470404365078758055954) (lf 3178789) (lf 47830433718291)) (node (lf 125905692598437) (lf 69825498701911) (lf 116558433779736) (lf 125905692598437)) (node (lf 11879686289) (lf 7047258153) (lf 11879686289) (lf 11879686289))) (node (node (lf 11208351879) (lf 6241787981) (lf 17114816699) (lf 11208351879)) (node (lf 12282159239) (lf 47834326425623) (lf 3277119) (lf 12282159239)) (node (lf 127005875314855) (lf 17114587343) (lf 1490998) (lf 127005875314855)) (node (lf 34088551858214) (lf 1080994217999302828) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 756683911430455428) (lf 7449747535) (lf 9445881521099733975230) (lf 756683911430455428)) (node (lf 14698373275) (lf 123709622493337) (lf 3342667) (lf 14698373275)) (node (lf 12483674284) (lf 59930162520101) (lf 123159530176596) (lf 12483674284)) (node (lf 1564859) (lf 1974385) (lf 1564859) (lf 1564859))) (node (node (lf 5704425491) (lf 62128917192781) (lf 3260675) (lf 5704425491)) (node (lf 6509830169) (lf 6510321755) (lf 3162491) (lf 6509830169)) (node (lf 16040468655) (lf 468430992672604198) (lf 139653278580836) (lf 16040468655)) (node (lf 17181425840) (lf 679987) (lf 17181425840) (lf 17181425840)))) (node (node (node (lf 10000375941) (lf 127008023109831) (lf 17114783975) (lf 10000375941)) (node (lf 47832446984211) (lf 14430134419) (lf 3211559) (lf 47832446984211)) (node (lf 30239724216359) (lf 12913153249393756520526) (lf 126454038577176) (lf 30239724216359)) (node (lf 16174686353) (lf 132506789404841) (lf 16174686353) (lf 16174686353))) (node (node (lf 13356032135) (lf 5167947789) (lf 140754267504860) (lf 13356032135)) (node (lf 18143619768341) (lf 47834259308566) (lf 3227973) (lf 18143619768341)) (node (lf 1384489) (lf 53332622934096) (lf 125356540198966) (lf 1384489)) (node (lf 855784546461073558) (lf 62129856897071) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 927837190414786694) (lf 14027448519) (lf 17249067233) (lf 927837190414786694)) (node (lf 761889) (lf 123159866671256) (lf 3342685) (lf 761889)) (node (lf 1433647) (lf 486445941139456036) (lf 139652204838996) (lf 1433647)) (node (lf 17114325175) (lf 508967238281003056) (lf 17114325175) (lf 17114325175))) (node (node (lf 46730922074117) (lf 12396716465226540220432) (lf 3350935) (lf 46730922074117)) (node (lf 1319065) (lf 6510321741) (lf 83572547584016) (lf 1319065)) (node (lf 16040452239) (lf 8781695141208057757862) (lf 16040452239) (lf 16040452239)) (node (lf 17181311136) (lf 2007267) (lf 17181311136) (lf 17181311136))))))
set_option maxRecDepth 65536 in
private def p2505799 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fe2a0838f0a85 0x6fe0df840b038d 0xaf20e3c0810185 0x78c0ab4581851a) (w 0xfbc22841d983b2 0x110c1fe843e83c7 0x73c08f81b687fb 0x125c254811502a6)) (q (w 0x11b4239846f08ea 0x104c1be443f800a 0x27406144438816 0xeb401082128b07) (w 0x10cc21c82ad055e 0xaf214dc29b0836 0x6940dc458587ee 0x106c21884388b0f))) (q (q (w 0x162e14682a68b13 0xb1e16384090599 0x75e0eb81e102ad 0x10f20f0c0ff019d) (w 0x133a166c43108c2 0x10c421e458d89f6 0x152c16b85468b1f 0x164e16a85488b23)) (q (w 0x10a40e145958a96 0x16660d281b28b2f 0x11322cdc3290591 0xbf4155459d87de) (w 0x1686218843a8b3f 0x6da2d1c19302ad 0xff20b4c16d02d2 0x11ec247416d875a)))) (q (q (q (w 0x123e215845088f7 0x8b425684e309a9 0x6740fb45a582a6 0x16a60e681c28b4f) (w 0x12ba2d5c1e503f9 0x70a257c15308fe 0x4d40df45ad8846 0xaa22d8c1dd0b5f)) (q (w 0x79407745b3851a 0x16de0d681c28b6b 0x122a2dcc43502ad 0x11fc248448b89ea) (w 0x16ee1d783fc8923 0x55a2dec133037d 0xe941fe41e783ce 0x170621684508b7f))) (q (q (w 0xaa22e1c43305e1 0x12b40a945c587ee 0x171e1dd8452895b 0x17261a783bb06e5) (w 0x172e1d8819507d5 0x16d6082832d0b69 0x173605780a90015 0x12a42e7c4f508e5)) (q (w 0x173c26845d1800a 0x13422e7c22d000a 0xc5c15d45d389ea 0x175e0d281b68bab) (w 0x105a23ec47f08f9 0x73424744178356 0x123e0d5815688ff 0xbf42ecc087054d))))) (q (q (q (q (w 0x177614682ba8bb7 0xd0a21bc43702ad 0x11cc00245df84f6 0x5cc0fb447388ea) (w 0xfdc153447582f2 0x5cc0fd45e18366 0x12bc279417982f2 0x178e24781c289e7)) (q (w 0x17440a945e58272 0x12a625481528ba3 0x14da2f3c3f5036d 0x8b22f4c527026e) (w 0x2040d944d189a2 0x17b61da83668bd7 0x122f7c3f108a1 0x7d2236c46f08da))) (q (q (w 0xbf4153446f83ba 0x17ce17e83408be3 0x11522fac0f70681 0x1f406445f78862) (w 0x1ce03980c28bf3 0x17ee29583170a69 0x17f604382fd0b15 0x1636116858d09c1)) (q (w 0x113202fc17b00bd 0xfd41af45ff8786 0xeec22646018366 0x181602485048c07) (w 0xdf2303c26707a9 0x6640eb460986a6 0xe12305c1f903fe 0x3321c2c3b9042a)))) (q (q (q (w 0x75a306c0cf0032 0x183e0fc81ff032e 0x7540ed819902ad 0x702308c1f903fe) (w 0x7540ab46138272 0x108c0ef81c08c2b 0x18661c9854e8c2f 0x1230dc3ad0875)) (q (w 0xe5c2ba447d88fa 0x4ec0e2461d8732 0x79e0f681e68c3f 0x6fa310c2f30b15) (w 0x6fa311c11d039a 0xd3c1bb417382e6 0xe9421584408c4b 0x18a60eb81fc8c4f))) (q (q (w 0x1152315c309055d 0xd4c1bd462d8822 0x76c0b981fc8c5f 0x7f60ee81be82e7) (w 0x82c11685d3097d 0x174e1cc8550897f 0x115a318c40d06d5 0x18ce21b815703d2)) (q (w 0x116622c840508b5 0x16c202fc03700bd 0x10642f640b7816e 0x16c621385e488b7) (w 0x122f2c1030c1d 0x11c4002447988f2 0x1623b800488e3 0x54a23bc4a502a5)))))) (q (q (q (q (q (w 0x12ac0a944a5894e 0x129e266822c82a7 0x8b2255c4cf0459 0x135411644cd89a6) (w 0x8b626b822c899f 0xd4214bc4dd052d 0x13ac1a844d389ce 0xd46274835089ab)) (q (w 0x10ba26bc4fd085d 0x13e423b442f89ee 0x129e27c84a688ef 0x1262217c4f9085d) (w 0x13ec238449989f6 0x129627d84a488e3 0x1212255c4fb0955 0x13d424d448589ea))) (q (q (w 0x128627a84a08937 0x134a263c4f5098d 0x13c400244d389ea 0x54e2788152800b) (w 0x1302266c4f10999 0x138c26444c189c6 0x11e627184788993 0x1252267c4e3099d)) (q (w 0x12ec24344958976 0x12ee2d881be890f 0x6ca14dc22f0535 0x44430044dd87ea) (w 0xd8e088836289c7 0xe02273c3970a99 0x16b2274c137084e 0x21c15444eb83ce)))) (q (q (q (w 0x22c046800a89e3 0x14fc1ca854289eb 0x13e61ca854c89ef 0x13ee1c583950af1) (w 0x13f6184841b0b1d 0x61e0c380490291 0x7e40c781970c29 0x80415945ad83fe)) (q (w 0xa4414785ce8b63 0x180613b83448bdb 0xff421e81590b71 0x48409385d08b73) (w 0x185621884568c1f 0x18d60cb818f02ad 0x170231bc09508e5 0x9dc11645c18626))) (q (q (w 0x10b4177463984e6 0x18ee208844085df 0x29a31ec3a707b9 0xac31fc005091a) (w 0x133c27683aa8c83 0x190e0d481b889db 0xc4c1a04645812a 0x1852324c2f50c8f)) (q (w 0x7942a244218842 0x9341db464b83ba 0xbec300424d8876 0xcd40f284208c03) (w 0xbdc323433588c2 0xf74313844c8843 0xfc40db46278782 0x48e09181ba8c8f))))) (q (q (q (q (w 0xa9a326c4610c29 0x26431b464f85e6 0x54e0a984b68c6f 0x7340fd41d383a6) (w 0x194e19982c68ca3 0x19560b18165089d 0x9fe13f84ab09b1 0x58c0b086470ca9)) (q (w 0x11de23b84b089b3 0x12c6104847d0985 0x7da323c1ef0c29 0x2d4005465583be) (w 0xb41bb46578176 0x11c03f80c88cb3 0x19761a7835e8cb7 0xa9c15582030bd9))) (q (q (w 0x96412e83728407 0x196601586588bdb 0x11ca32fc4670a85 0x113a330c4d100e2) (w 0x104421e466383a2 0x1184233857c8ccb 0x19a614c82b28ccf 0x1132335c0470bf1)) (q (w 0x19b618c834304ae 0x6ea1abc35707f1 0xc3c163466f8282 0x19ce23385508ce3) (w 0x19c233ac4150591 0x15f2338c093042a 0x163a33bc50f033e 0x79c22b458f88ba)))) (q (q (q (w 0x19e608e814488af 0x67e0cf810303f5 0xd0233dc4350875 0xec421d467d84aa) (w 0xc6418984ce8cff 0xc6418984d08d03 0xcbc19982328627 0x6640c881568d07)) (q (w 0x66633c81c48323 0x162233cc23506b9 0x184a342c3af061a 0x6340ab461383d6) (w 0x92c109418d832a 0x84e2f68342832b 0xdca2f6c67d0689 0x84e109825704a6))) (q (q (w 0xfe2027c04f0015 0x1fc15541a38346 0x1234051467d840e 0xeb421c40a3800a) (w 0x24400480568d0f 0x5640d04009819e 0x6860ee81f880af 0xff2344c1df03f1)) (q (w 0x187a02bc1ff00ae 0x2b42cd461f884e 0xe54299459b85aa 0x1184344468b8a5e) (w 0x1a3623386108d13 0x82a347c1d903f1 0x1102348c46d097a 0xf0c2d24693876a))))))) (q (q (q (q (q (q (w 0x1a5615d845304b6 0x185a34bc35306cd 0xf3e09c83cf0c5a 0xf7a01dc03b0279) (w 0xf04226462d8302 0x1a6e0ac81f68d33 0x7d234ec2990559 0x3c234fc1030c6a)) (q (w 0xc241fe40d981b2 0x16b608585ac81e3 0x1a8617182e9054d 0xaba351c09d057d) (w 0x30a010c2ad0042 0x1a9e07b86a580f2 0x3ba2cfc07b0b3d 0xb2a354c45902fe))) (q (q (w 0x3fc06646ab884a 0x83e10782b28d5b 0x1682357c33708b1 0x18aa358c3b50832) (w 0x994165462b8836 0x14c06542658592 0x92415842cb81fa 0xf416442b1855e)) (q (w 0x3ec2ef42c5858a 0x1ad60eb81f48d67 0xfaa343c4190d0d 0x12406446b7833a) (w 0x19ee1d6867a8d73 0x186a2e1c3230b85 0xb14005461b8832 0x1aee2078438858b)))) (q (q (q (w 0x106c1218247055a 0x1af613183e68487 0x1afe14e832f0591 0x10e2360c46502d9) (w 0x106421883ad08ba 0xc2420d82ac8d87 0x1b1e09b81c48d8b 0xd2234dc69b0b41)) (q (w 0x5dc1ea46c9820a 0x168e0c585a28d97 0x90612082e30459 0x169220bc427082d) (w 0x5ac09646cd839e 0x13a2096c37306ee 0x22423e46cf86a6 0xa742e146d180ee))) (q (q (w 0x2ac0df45c3860a 0xb64066405f80be 0x1b3e1ce86ce85b3 0x5fe0bf826f07a5) (w 0x2840dd802f057d 0x1b56129821c8da7 0x1822309c4270c25 0x167415e46098272)) (q (w 0x1b5e07f81f88b3b 0xf261e4841f0bed 0x32235ac0ff0d69 0x6ac0e046d981ea) (w 0x93c0ae83b68db7 0x12c243863882bb 0x986130834c849f 0x19b412983ef0ba9))))) (q (q (q (q (w 0x182621386088cdb 0x104c16083850b39 0x109c0df81c10126 0xe2c3124385862e) (w 0xebc14283ea8c4b 0x1b760438598850b 0xf22358c4610d61 0x91412143c988ba)) (q (w 0x91620c867a8487 0x172214dc3070535 0xe2c32e43898712 0x13f622f84fc88bb) (w 0x16b21e7c427079d 0x101c1c145ad88d2 0x7b41e7437f86fe 0xe0e088859883db))) (q (q (w 0xf3e1a7811106c1 0x1452203c6190a4d 0xe2c1e745c98c0a 0x1a432c85d0879f) (w 0x6ec0a181b302c6 0x174609281a50bae 0x6942e8800f0365 0xd3c092838d028a)) (q (w 0x13541fc438d8222 0x181608981b28ba3 0xff232ec1250375 0xb6c1a3424b8496) (w 0x191e21186468cf7 0x5940b185e706e9 0x179e04e80c482cb 0x8ca36fc3b107f9)))) (q (q (q (w 0x173a370c3050616 0x160415d8097042e 0x12ac27083208dc7 0x27c0d481ba8643) (w 0x1b9607c83448353 0xcc619b83310465 0x1542373c4f90aa1 0x9841a346e984f6)) (q (w 0x5840b583e084c3 0x1a661f786988dd7 0x138a376c2d10d89 0x13b41ee46ef8102) (w 0x6dc01580a48de3 0xc6c22640a58372 0x132c10e46f3885a 0xd0c11b83408deb))) (q (q (w 0x4dc1ce837c846f 0x11b424046f786a6 0x11e424e44818096 0xc74229449d822a) (w 0x6ec1fa83748df3 0x10a405a82c88df7 0x924125429f853e 0x92e08881b28493)) (q (w 0x1bf60a7801b0299 0x105420480b30385 0x1c060ac81fa8dff 0xf04226825507b9) (w 0xc5418884d08e07 0x13ac099848e8e0b 0x109c363448f837e 0x69404e81b889d7)))))) (q (q (q (q (q (w 0x1c1e21386f68d8f 0x872384c0350445 0x6da263c4d1098e 0x1762385c1a5024a) (w 0xec0e1470d851a 0x11f437a403b8382 0x6ec1fb86a28deb 0x1c4604f82bc8e1f)) (q (w 0x173a389c0a3057d 0xc04268471584aa 0xa64376471785f2 0x106c14c80208ddb) (w 0x100c0e040218612 0x1c6e05981be8e33 0x89238ec0ad058d 0xefc2d2403f807e))) (q (q (w 0x1c7e1d385a4877f 0x892390c28b054d 0x18dc25440398072 0x1c9604e85808e47) (w 0x2fe2c080bf0b15 0x1c9e04b809b08f9 0x134424280f50095 0xa4013870e8e53)) (q (w 0xbfc1a2470f813a 0x1a92396c2770e57 0x129424f472f813a 0xfb41ba4731825e) (w 0x1232399c3bb0c06 0xf82002c0a5000a 0x26c062448d84b6 0xbc0a347358086)))) (q (q (q (w 0x12aa39bc21d0052 0xaec39b84c505f2 0x94c2464739851a 0x1ce614682bb0e72) (w 0x1cee12e825507c1 0x132c39b86d50919 0x160415d802d08fa 0x28423e448d851a)) (q (w 0x1cfe17383f88e7b 0x1bd23a0c6d50575 0x584098474384b2 0x3123a2c1450292) (w 0x10e393847d0086 0x1ca23a3c02f0289 0x1a8411d82070e1e 0xa9c15485830bce))) (q (q (w 0x160414686a304b2 0x25c34846a3813a 0x1d2611d809b0e53 0x12fa3a5c0130d21) (w 0xafc06282590026 0x1d3e00980c88e9b 0x8ec2c086a10e99 0x1d4614682a70552)) (q (w 0xbe40c186e30e71 0x13bc37783a9095a 0x26c04b84790e4e 0xa9c154823b0b02) (w 0xaa42c08749051a 0x742371c28d054e 0x1ec371473982de 0x196c06f82a68dc7))))) (q (q (q (q (w 0x196e14686e300fe 0x1a8439a87290e99 0xa3415382a90476 0xea40c1873a8dc7) (w 0x11e425684ef045a 0x4442f581a70086 0x8ec35087350dde 0x1b8c14682a70552)) (q (w 0x1d12021c07b0cb6 0x129412e849f06e6 0x5140a481610b4a 0x5c15c85eb07ea) (w 0x1a842f380c50476 0x1fc02382a70552 0xa3432d80430002 0xdce11a86908087))) (q (q (w 0x722021c0430a4d 0x7ec20285b902f2 0x5e620c8469087a 0x1692231c4630cf5) (w 0x131a32dc2170242 0x188c2e346e384b6 0x4ec1c046ef8e66 0x10f423f81f88277)) (q (w 0x7540ed815688ff 0x28a394c1c303b7 0x10c0168069010a 0x2162c0828d0576) (w 0xa3415d802d0145 0x10b411647498b02 0x1d36229845104b6 0x85c1dd86f3097d)))) (q (q (q (w 0x1d5608886908ea7 0xaec016809f0b32 0xa9c154823b0b02 0x180c3a24757851a) (w 0x5e420c86648eb3 0x774082851d02f3 0x24c0d381b30222 0x127c3ac466588d2)) (q (w 0x58436084a50a42 0x5240a2851d07e2 0x43c10380130366 0xb428986650e92) (w 0xbcc15485810576 0x1d5a289c28d054e 0x144c332c599021e 0x15d2289c043010e))) (q (q (w 0x1ca23abc53f0c22 0x10f42a184050822 0x1d5c20c86c1076a 0x1ca623483fd0212) (w 0x12a23abc1a10a7d 0x10ac1fc85ff09a6 0x1d4c3ab8419087a 0x69c0d981110e52)) (q (w 0xaec2c080930e92 0xaa411d82f308d2 0x134e084828d054e 0x1ca424f86030261) (w 0x5141f88161094a 0x81c00981b30292 0xb404984d3021e 0xbcc15485810576)))))))) (q (q (q (q (q (q (q (w 0x4c6332828d054e 0x4c224fc1a5087d 0x4c60218513010e 0x81c0d981a70e91) (w 0x134e14682a90222 0xd4c25d83b506d5 0x1a342b787530ada 0x43408780ff03ba)) (q (w 0x80415d85810126 0xa3415382a90476 0x15ac20c851b0a7a 0x188c2f7451389a6) (w 0x6cc0d3874b028a 0x24c29e84d30a26 0x8ec2c082bb005a 0x199414682a70552))) (q (q (w 0x127e088849e89a7 0x10c098808709a5 0x1d1417c865a8263 0x5860b084a90942) (w 0x1d52098c5fd0261 0x1232269c23b021e 0x60c17c81430cb6 0x1a4427183a90952)) (q (w 0x8ec23e847309de 0xaec01682a70552 0x5220a1c581051a 0x50c009814502c2) (w 0xa9c154823b09a6 0x160414682bb005a 0x10bc1a883f88287 0x12fc25e84c1042e)))) (q (q (q (w 0x6cc08882f90416 0x8ec0a18003034e 0xa3415d82a70552 0x108c0e441318262) (w 0x21604281308287 0xa9c154823b0d21 0x52617384d68263 0x586044810f0b31)) (q (w 0x58414683830261 0x1604050809f010e 0x191c29e4085810a 0xa601487468417) (w 0xafc01580250289 0x17c07740298052 0x82e105857080bf 0x85e21181df0c99))) (q (q (w 0x106421e42e78a7e 0xb9e21882e705f3 0x2ac12885ad00bd 0x148c2a2832101fe) (w 0xc3c105864b05ce 0x15c202fc23b05e6 0x17c173c46108d2 0xa3415382a90d42)) (q (w 0x10c14685db010e 0x3fc0d0405f810a 0x146c082867a8343 0xc3c15a82a10342) (w 0x18ea1a8c537062e 0x109c25d81c3076a 0x3bc01b817b027a 0x10640ee80ab037e))))) (q (q (q (q (w 0x146c29e856b01fe 0xa9c179835108d2 0xc5c1878043051a 0xde043805f010a) (w 0x81c12081a708f9 0xa9c15484e30366 0x964389405f8222 0x6cc02f8207034e)) (q (w 0x21c088828d0552 0xa3401b81110052 0x1b2014c0850086 0x36c0988037813e) (w 0xa9c0d286d302c2 0x10641b44043851a 0x49422485d080bf 0x10a036c1bb0372))) (q (q (w 0x1b72021c029010e 0xa601480430222 0x82a021c12506f1 0xc3c18a831d05ce) (w 0x4f62068364810b 0x46a0b0c09f0c85 0x4fc014411b876a 0x5ee21184568053)) (q (w 0x1a3a105c1a50da5 0x12fa120c1ff0326 0x3fc12042e78c02 0x1184120435188c2) (w 0x1ad408b81508483 0x7e40ea85a28753 0x38c0e541d583fe 0x103624781570356)))) (q (q (q (w 0x4ba096c6590259 0x20428d412f86e2 0x115e1d98232885f 0x7a422c817f01dd) (w 0x7a63198157083e 0x14820f8c1f10d51 0x7c40f4448d8102 0x7c605785ae83d3)) (q (w 0x123e351809d0ea1 0x8ec24780850641 0x17f428d842f0552 0x1c341718029051a) (w 0x17f41a8852c810b 0x5fa042c029010a 0x16d43268459083e 0x41423181e508be))) (q (q (w 0x96415f809302ff 0xa3415a82a10642 0xcec17182f3061e 0x9663868301010a) (w 0x21612c81010109 0x90412cc2170a49 0x216042830f0052 0x452097c12f07f1)) (q (w 0x135c24b83f906b2 0x36c01b847d08da 0x21c2cc82a9002e 0xa34042820b034a) (w 0x154c38682e30052 0xb405f80a2806f 0xa9415d8341002a 0xa342c0858b00d2)))))) (q (q (q (q (q (w 0x1032034c03705fa 0x77c0fb818b0326 0x1a43928514810b 0x3cc16c4069806e) (w 0xa842c5806f0682 0x1604049833b056a 0xd640a483f88147 0x28c03440bf88fa)) (q (w 0x2fa034c2fd006e 0x28e15481b30c0a 0x2fe2b686cf0ad5 0x5fa034c0690a95) (w 0xbcc04982b5065a 0x160414682a1054e 0x36e0348087006e 0x1a220a4c1ad09d5))) (q (q (w 0x9020bfc5250212 0x5fe014817f0212 0xaa400b80a30939 0x160404f8599054e) (w 0x21c0bf81a50416 0x1a401b8029051a 0x13a201bc55301b6 0x14f2034c4eb0826)) (q (w 0x36e2c180a3820a 0x6ec22481cf025d 0x4140ea412f8372 0x64c0eb417f88d2) (w 0x64e36b81ff0317 0x1bda152c3c3089d 0xb6621386cf0c0e 0x1a32190c3ed08a1)))) (q (q (q (w 0xa041a4432d81fe 0xf0c1ef435988ca 0x1a61cf8068881b 0xe841d684190279) (w 0x12d40e8413d8d0e 0x176c2a5445f894a 0x11b60bf8463851a 0x14da24bc4a109a1)) (q (w 0x11b6014852708da 0x13241fc83710439 0x6ec0dc84a30892 0x4be18e82b9025e) (w 0x6cc11d80170b9d 0xafc04f80870552 0xa418d831d025e 0xdc146820b034a))) (q (q (w 0x73c3a6402988da 0x5c23e84730952 0x13c4151823b0366 0xa42ee8581013e) (w 0xdc146820b034a 0xa614685d908da 0xdf201bc19103f5 0x1c240a7412f8c0e)) (q (w 0x87608b845a8417 0xd22151c32b06b1 0x1194343431d848e 0xdee365837a86b3) (w 0xf7a224c10503fd 0x82a22dc3e304ae 0x6ac2218267031a 0x1a609b84eb00d2))))) (q (q (q (q (w 0x6360dd816703a5 0x74e2d181f30db5 0x7220f9c741067d 0x5c154420b83d6) (w 0x64a221c1b30262 0x10c4042419381fe 0xc1421e408583aa 0x127621a85a288db)) (q (w 0x4140ff818b03f1 0x127e087849e8317 0x1bba0bac1750b71 0x762251c2bd0126) (w 0x9ac30a41d98d62 0x16e2135c43108aa 0x63c0cb8435049a 0x1ae20cbc1fb0c6a))) (q (q (w 0x11d401d40fb81f6 0x16fc271403b8382 0x7e40798582849b 0x115604086c7039a) (w 0xd9c01182490421 0x10641d6839b06ca 0x46c1b4402386a6 0x132a08dc41906ca)) (q (w 0xa3415381f30da2 0x149c01184e68423 0xd9e01482a10493 0x7ec1fd83ff06f5) (w 0x73421580f3087a 0x94c37c844d0686 0xbd4263825104b6 0xb410882f305f6)))) (q (q (q (w 0xc5c2ea8581042a 0x1a2a108c445051a 0x174c293425b8c3a 0x64c014836706d3) (w 0x15e21b3c54f0a2a 0x118a1bdc5310732 0x149a1b3c36708d2 0xe3c33985150326)) (q (w 0xd9e1b380290726 0x5ce07f80ab02e5 0xe020bbc1770c11 0x1b8c226412f825e) (w 0xfc42ea820505ea 0x16cc2218131054e 0x9242e94131851a 0xa841c9813f0a9e))) (q (q (w 0x75c01b42058052 0xa8c1d78232806f 0x72c06b862107fa 0x7ec0c884350356) (w 0x1c94292810503ba 0x72e04082050a5a 0x53c37e803100a9 0x14dc2a585ad00d2)) (q (w 0xad4392854f0bd2 0x6740148387017a 0x926140823280ab 0xeb40b683eb060a) (w 0xe2c2a582850a9a 0xe1c0e5819d00aa 0x150a02ac2050052 0x14cc2b7817f0e4a))))))) (q (q (q (q (q (q (w 0x1562fe820500aa 0x18420e5c7250a6d 0x2740514281820a 0x14cc0c5856e8147) (w 0x25c00686908547 0x160408d823b0136 0xd4c2d98201054e 0xa34297837b0102)) (q (w 0x15fa006c029070e 0x46e01483870422 0x1a42108c0f30185 0x25c17ac5b30e9e) (w 0xd0417d82110136 0x20408d81d501e6 0xa41c783950e4a 0x28c23f411b87ae))) (q (q (w 0x1064153858105e6 0x1c94014828d09ee 0xbd418082a68147 0x84604d8097051a) (w 0x28c0ea80f30b02 0xf5c00680810236 0x1540148395071e 0x192c0fb4055840a)) (q (w 0x46e07986508147 0x149c2a980850395 0x21604285528397 0x15610280550395) (w 0xc140eb82490b95 0xa14082867b03f6 0xa84293854b033a 0xa41c380bd056a)))) (q (q (q (w 0x15418b830f040a 0x15418b82050546 0x5dc32785b88397 0x106408281dd03f6) (w 0x14bc1bd852d0a4a 0x62c29e4177870e 0x3cc10880c28317 0x123c0bb818b03aa)) (q (w 0xc5c102828d0102 0xe541c783d700aa 0x9620bbc1cb0052 0xc3c102853508aa) (w 0x1561b3817700aa 0x14da0c5c45506cd 0xd9c0bb818b010a 0x25c098405580aa))) (q (q (w 0x123418b85810e6a 0xe5c1cc83930ade 0x32042c029017a 0x14b41aa838f062e) (w 0x214014825b0a66 0x77409b8384801b 0x15bc246848f0cbe 0xa405e839509f6)) (q (w 0x1c9418b842e82ef 0x14f20c5c0bd091e 0x11341b78131017e 0x25c10a844307e2) (w 0xa342c082bb0136 0xc5c2a540298052 0x62c00680810052 0x2140068177010a))))) (q (q (q (q (w 0x154234846706ce 0xa62308552801b 0x642006c00d00aa 0xf2c1194055848a) (w 0x2fe1d88156810b 0x17da098c39b0d2d 0x2ac067417787a6 0x62e1878646819f)) (q (w 0x5da0e5c3310c8d 0x4e4105417784d6 0x82e1de83be840b 0x82102c4270409) (w 0x4ac0b2402185a2 0x1a61cf806882cb 0x10f41fe8435017d 0x8460e6870a817f))) (q (q (w 0x722122c43308d9 0xf1a124c4050822 0x1c141a0425989e6 0x139c293428588e6) (w 0xe3c1c98532851b 0xc1419283468547 0x15341c5854e85eb 0x5f60be82d885f7)) (q (w 0xb662a8838f0a9d 0x30a180c0970185 0xb9415d43678136 0xdbe26484cf0daa) (w 0x10e21bdc4330879 0xc3411943858866 0x77c13543af860e 0xc3c10b85fa877b)))) (q (q (q (w 0x7ec0c785b8877f 0xc5c10b8552831f 0x63a1e3c341061e 0x106c0ee83d38206) (w 0x3407d85470a0a 0xa4c23e863887ff 0x9cc37a82bb085f 0x10bc2ea44398686)) (q (w 0xc5c1a182730dea 0xf1c17983fe885f 0x179428143c78a4e 0x3dc1e3852501f6) (w 0xffe2718574878f 0xc5c33382770509 0x10e2142c341068a 0xd0a21cc4730e0a))) (q (q (w 0xc5c11684438cda 0x199c17b82ff08fa 0x115417f843888ab 0x30c0238097050a) (w 0xa161b687350192 0xfc42f787390899 0xdbc00884b90366 0xd0c0128273085e)) (q (w 0x3240618341046e 0xefc29985350602 0xad42338461050a 0x1512142c3c706da) (w 0x25c32f8461085e 0x1cd406480c3008e 0xf1c1b682850a4a 0x7cc1498638850b)))))) (q (q (q (q (q (w 0x3dc14241f3867e 0xe5c27142858a2a 0x1d0c15f436f874a 0xafe1fb81a70b0a) (w 0xcac02ec05d01dd 0xefe00685468657 0x10f42dc81390491 0xa142a5413983f6)) (q (w 0x24c0ee81388493 0x4e623483090836 0x11a4184841b031d 0x15341da81da878f) (w 0x44407885c9078e 0x31402382bf0366 0x1cd4234836d0272 0xefc12481050a4e))) (q (q (w 0x7e40ba81fe808f 0x4e407980da8273 0x14f420d830908d2 0xa1400680470a72) (w 0x5f438340478a2a 0xc6c14982ee81b7 0x7540e9846e82eb 0x7f20bec0c301e6)) (q (w 0x4dc213817d0126 0x11e28a8537008e 0x179c0b3870f0e61 0x2740d286c70376) (w 0x6942cc866f02fb 0x11c1b685e7013a 0xbc16040478a2a 0x8ca017c0a10376)))) (q (q (q (w 0x1e402341d3841a 0x7fe11c83de808f 0x1c42124c0470a29 0x47c2eb4285852a) (w 0x2a40a4411f839e 0x40423481388153 0x52618481018836 0x98c11942bf8492)) (q (w 0x1b40b384ae85df 0x27c0d48161050a 0x6941c1849f052a 0x284091406d8b32) (w 0x1b60d2806d013f 0x16c2050c2bf0a95 0xec401b412380de 0xde21e83fd086a))) (q (q (w 0x12b403a808308f1 0x4c204fc09f00eb 0x108c1de41318832 0x20e041860482c3) (w 0x85c0bb80e50b79 0x3960f2842303aa 0x16241d283b307fd 0x72c29982a3061a)) (q (w 0x15e4397854301ca 0x5de29080f700f2 0xb320d4c1a50cb9 0x106c1e68233060e) (w 0x72c19884588397 0xce20e5c68503ca 0x3ae07680eb04da 0x3b620484150381))))) (q (q (q (q (w 0x148c07b872f0145 0x143a051c193033a 0x1cbc07d864b033e 0x85e07b81c180f2) (w 0x7ec31280550aed 0x1c2c0dd81cd0572 0xcb42a281a5024a 0x15ec0e0852301fe)) (q (w 0x2740d441c18a6a 0x48e091836284db 0x74a157c2dd055d 0x4f6343813d0866) (w 0xd8a15fc41b0879 0x103c1d282b30402 0x47c04f85988567 0xacc21e409f834a))) (q (q (w 0x106c126806f01e2 0x4e2159c54d0612 0x1b0c2a94139820a 0x1b1c08d80c28637) (w 0xebc09e411b813a 0xd8e1dc86ae8673 0x9821dec0790499 0x46a1e3c2d70212)) (q (w 0x1aec362411b80f2 0xc2420d81d308ae 0xffe084868c879b 0x154a204c19d0ca9) (w 0x10be2938111013e 0x148a21cc1070d19 0x85e2a2832d042e 0xd0c10980fb04fd)))) (q (q (q (w 0x145407b80790842 0x85c18b8537065a 0x8f41c5834f07ae 0x149c1e7811108ba) (w 0x14dc19682488427 0x10bc2a582130a9e 0x11f2109c54d0396 0xd9c116827f008a)) (q (w 0x108403c80c90602 0x9fe18b8343046e 0x1541f5839b0381 0xd1413883ad0396) (w 0x70618d82f30682 0x2140fd82110af5 0x19dc14183e9042e 0x72c11980f90a1e))) (q (q (w 0xc3418383ad07ae 0x2160e080f30636 0x11341dc805507d1 0xc5c1d6861b0856) (w 0x5b4179833f04e2 0x84c2938085062e 0x3cc2d540858a96 0x63e083818e8383)) (q (w 0x48e20d81230499 0x10f42bb83a5081e 0x84620d82cd07fa 0x16841db81e50e01) (w 0x5640f281f68427 0x143a10bc5a1076e 0x85c2be827b0bca 0x84e0798212842f))))))))) (q (q (q (q (q (q (q (q (w 0x65c32580dd0705 0x84c2bb80f90a1e 0x106c10b834501e6 0x149c108830d05e6) (w 0x3dc28a40dd84b6 0x14240c78248832f 0x15d430185df0ae6 0x48c21e842b062e)) (q (w 0x73420783fd074a 0x10ac18b825b08a2 0x11fa091c41b087a 0x106c18b812301e6) (w 0x14842ef84fe8247 0x3ec04e85028423 0x3ee18b82110186 0x149a108c41b055d))) (q (q (w 0x48e04280dd0246 0x7e2109c701076d 0x4441af41f981e6 0x15d413b8694842f) (w 0xfb421d83a5042e 0x11442e081e30856 0x7340fc4217862e 0xc5c1a0833f042e)) (q (w 0x96c20d812305e6 0x37604280dd0a4e 0x7ea091c0850aa1 0x116408183b90c5a) (w 0xd0413d830f0a02 0xd8c1ef41f9868a 0xa8c0fc81c10302 0xebc135841f0a62)))) (q (q (q (w 0x168416683a505e6 0x106c299853503b2 0x49404986fa8383 0x15e407f80ef0546) (w 0x107c29083b904de 0x764135872f08b2 0x7da0fcc2330a86 0x11641dc83df0302)) (q (w 0xd0418781e583ca 0xc3c0bd81f90732 0x19720bdc4310682 0x7a40d285790126) (w 0x9ac2a1841f066e 0x3cc11981d902c2 0xe9419881e482c3 0xe6420d85a10766))) (q (q (w 0x2140e0817b02c2 0x16841d983b5074a 0x10f418382f301ba 0x3762a9841b0862) (w 0x128a0b0c1d10b8d 0x6c404f417b87de 0x63c282406d80da 0xf4c285409f8836)) (q (w 0x184c07d418f8836 0x1bc0fb86350b72 0x73404f818f0422 0x10ac21a860308a2) (w 0xbcc21e840f0822 0x149c09183410bbe 0xc5c042841b056a 0x68429b408581ba))))) (q (q (q (q (w 0x1cca04fc52700da 0x27c0cb40fb824a 0x2162a5808501ba 0xe2425182b70b39) (w 0x119c042409f8776 0x6ac34f40dd8676 0x48e21381dd0386 0x1cf20c7c3170051)) (q (w 0x16140174197850a 0x65e142847d032e 0x68613b82ff067d 0x154a0d8c2730c4d) (w 0x59c0b041c1862e 0x3ec0b0c7330b8e 0xd0c13984cd096e 0x7420b3c34105ee))) (q (q (w 0x7661f781e30bfe 0xaec15e802d098d 0xb403681d8805b 0x154c26684b702ce) (w 0xbdc2a8827308c2 0x3740c783410686 0x376293833b010a 0x8dc18b872d0ccd)) (q (w 0x37619d808501ba 0x3740b3c46706d1 0x21206ec33b010a 0x14da0ecc33b0ce6) (w 0x5ee07d860302f6 0xf6c0f2c0df067d 0x48c29b41e98e6e 0x7a4160809300da)))) (q (q (q (w 0x1a6422684ab098a 0x14140d083ef0526 0x1b60bd854f01f2 0x68417b81b10059) (w 0x73406880ea8363 0xb417085c102ea 0xcec15a833f04e6 0x6c2068c2bd0126)) (q (w 0x5ec03680d105e6 0x68423080f30836 0x21429381d90052 0x2140c780dd0676) (w 0x59c042406d8676 0x83a036c06d0676 0x78c34a40858516 0x119c0e540d18b82))) (q (q (w 0x3ae233819281bb 0x64c036416780da 0xd0417b863882eb 0xa40ba417b8686) (w 0x15d40418454831f 0x13b426c840c8363 0x133c0cb8083095a 0x110c0d2842102f6)) (q (w 0xd040d881cb846e 0x6c60d2802f050a 0x18e40f983bb0de5 0x15320ecc33f0996) (w 0x37c0ec81970106 0x6c42a881a5005e 0xbe0ba818f02ce 0xd720cbc5df0a09)))))) (q (q (q (q (q (w 0x20c226820907b2 0xb41fb83ef07e6 0xd0c21084a7097a 0x14dc2a6809f046e) (w 0x7d2016c4430aa2 0x14340ee809f8336 0x6c6079865f01f2 0x4dc399809f0a15)) (q (w 0x2ac0ee81fd023a 0x6c429b80f301f2 0x1b40068175005a 0xb60178167031e) (w 0x14dc28280ab0595 0x27e23386b6805f 0xa20bac3a1075a 0x5d42a881930396))) (q (q (w 0x1b4016834304e2 0x5d413881e48053 0x64e014802d00da 0x66c0fa81cd01a1) (w 0x90428281a10aa6 0x3cc07c81930aa2 0xaf2014c06d0052 0x32c04985cd010a)) (q (w 0x52c08b81da810b 0x22c005813503e2 0x41c0cd8085011a 0x5d4374850500a6) (w 0xa429b82710836 0xb41a1834105e6 0x2dc27a402d80da 0xb407c8537005e)))) (q (q (q (w 0xea2014c06d0052 0xb61ce80530336 0x1b2017c41b0b1d 0xc5c0c7408586a2) (w 0xbdc33040298052 0xd0411b82c104a6 0x9e4395408d8686 0x120c025808d0e0a)) (q (w 0x3c038847308e2 0x4fc06180c70e1e 0x1b428a80f7013a 0xa428a400f8052) (w 0x1b433380a280e3 0x27606e80e4811b 0x4741b881a30285 0x118401781768147))) (q (q (w 0x1f4240402f8492 0xaf406180c7052a 0xdd2063c2c10432 0xfc41fa80a30416) (w 0x32424080110366 0x4fc15b807905ee 0x7bc04b809b0126 0xa4c24b812c8147)) (q (w 0x31c05182bb07e6 0xbc139827b0a6e 0xd0c1a0823705e6 0x1c4007806d027e) (w 0x110c13f402f8052 0x1c4017808d0147 0x31c051857c818f 0x12aa063c071005e))))) (q (q (q (q (w 0x5841dd84b50de6 0x66c08181f481a3 0x9ec068864b0a1e 0xd0c11b80c704e6) (w 0xbe017800f00da 0x150403684610139 0x9242a7409d801e 0xbe0178029018f)) (q (w 0x346230818b0a85 0x1c9c00884dd0259 0x1e406180c90572 0xc54382822d0942) (w 0x344072c72d0622 0x3c036813f01ba 0x2342be40d180e2 0x4fc06880e5011b))) (q (q (w 0xc5c038800f00da 0x2742bd400f805e 0x9240178317001e 0x8541bc400f8052) (w 0x1c407b800e8053 0xbe0b38514801f 0x3c017838f0aa1 0x276124851e80e3)) (q (w 0x272042c071010a 0x1544068c06d01d6 0xb40cb40e580e2 0xb64007806d0dce) (w 0x34404e800f01ca 0x1c604281c100e2 0x3c06e872f0afd 0x21603880bd008e)))) (q (q (q (w 0x236007838f0119 0xe3c04683170145 0x2160428071001e 0x2142a0807902f9) (w 0x2f4023806d027e 0xb64007404780e2 0x216373800e80e3 0xba046c2fb001d)) (q (w 0x1c4017c04701ee 0x3c01786e6813b 0x3e40168504805f 0x1b404e802f0492) (w 0xc34143402d808e 0x10e41f38263027a 0xeb40ce8467013e 0xe1c036833b011a))) (q (q (w 0xbba017c02d001e 0x27c1f3829b0486 0xb741d6819d08ce 0xad4017808d070e) (w 0xbe007806d0676 0x2bc005819d0df9 0x2a409b838700d2 0xbc00782b50492)) (q (w 0x1c4017c06d005a 0x1a60178084808f 0x9240f881e701b5 0xd4c133821d0446) (w 0x11c03487070d9e 0x3c1c3802d005e 0x149a007c2b500da 0x152a016c4650566))))))) (q (q (q (q (q (q (w 0x101c016402f801e 0xbc18486c1005e 0x8cc1d28384805b 0xd34138824307ba) (w 0xeec08483c705ae 0x106c2a985510a2a 0x11e27e830906d2 0x1ccc0b0812102a5)) (q (w 0xf741d280f080d3 0x1a4187834904e2 0x15441dd826d020a 0xda427e80470aa6) (w 0xbc016854f0612 0xb601784690a4e 0x11e28a8149005d 0xc2408d849d057d))) (q (q (w 0x5fc29b406988d2 0x11c016802f00d2 0xbe35e8338805b 0x3e016800f0141) (w 0xb6118826901b1 0x151a023c3cb0c5d 0x1b60068069801e 0xbc407182c90a91)) (q (w 0x1b412283fb0802 0x1c618283470866 0x158a042c419076d 0xb6a046c56706b2) (w 0x2762a48071001e 0x151a01fc205007d 0x1644038809d05a2 0x1c204ec0710676)))) (q (q (q (w 0x28604e800d0b26 0x1c2051c0250191 0x27405082a105b6 0x4140ee821280e3) (w 0xc1411783fd0762 0xc14219815705f2 0x1c603885c301ae 0x2e4167803f0391)) (q (w 0x100c20083fb03d6 0x2a60f581c2807f 0xfc05480e30cf5 0xfec200840305e2) (w 0xa8418284330462 0x10f403880a1013a 0x149a01fc3050866 0xfa038c5050d72))) (q (q (w 0x1c6201fc4690646 0xbe42b140a187f6 0x232054c079049a 0x272046c399072e) (w 0x234054409d864a 0x11a421983050a56 0x165423482f4811b 0x75419d808d0a32)) (q (w 0xfe082803f08d2 0x11a401f800d0139 0x4441cb8144807f 0x141c29485590092) (w 0x654078408d8a2e 0x71408e808d0dda 0x1c2348429016a 0xe5c1de4007835a))))) (q (q (q (q (w 0x14ac2b18309011b 0x11a400385550a32 0x662003c5ad00d2 0x145c2838049072e) (w 0x2e42ac85290222 0xfec201841b0aaa 0x76a054c5ad00d2 0x7140df84110cfe)) (q (w 0x61c0a2855d023a 0x12408883970172 0x141c29485590852 0x1a423485550a2e) (w 0x18aa024c0a90b5a 0xa641688021011e 0x14ac0468562811f 0x124184808f0a32))) (q (q (w 0x1e0348469000e 0xf34193829f0589 0x10a414c82d10042 0x151c234803f0a92) (w 0x1e0bf8069000e 0x1c010c00d0a91 0x1a608885e08093 0x236293854d00f6)) (q (w 0x21c28880690a39 0xbcc0bf8007011a 0x1a4043824c80d3 0x11a40bf8007051a) (w 0x1a60bf85270a9a 0x23606485c90a4d 0x4140ee80b902f1 0x23e034804908d2)))) (q (q (q (w 0x6d40628641028d 0xcac11940a98302 0xa440fd80a90b92 0x7742f0810f054e) (w 0xfc23485270172 0x21c18582f30092 0x1c006817f011e 0xda40118406807f)) (q (w 0x42c046404988d2 0x12428a803f01e6 0x5fc1508069010e 0x5cc02b4007800e) (w 0x11a41ff81d50b5a 0x155201fc0070212 0xc24024c3bf0042 0x18340044057807e))) (q (q (w 0x15c16a80b3019a 0xfc18481d50b5a 0x1e23480070212 0xd2c38e825f0465) (w 0xc2c182810908d2 0xc9c119400985aa 0x26182830b0012 0xd1a01fc1a50375)) (q (w 0xb5408480090652 0xc14119400988d2 0xc641e0845280af 0x324012820280d3) (w 0x165a046c67d0186 0x3429c408f83ba 0x13bc1d540a98a76 0x9dc31e40af895e)))))) (q (q (q (q (q (w 0x3460d58190819b 0xc7a06cc3ad0261 0x22400240db8b1a 0xa9a002c1a500ee) (w 0x11dc0c440dd8522 0x39617e85e081c7 0x3ea013c0270189 0x87c02340eb8722)) (q (w 0x3c60c681b8808f 0x7da01cc2690071 0x109402340d181a2 0x2e421482ce808f) (w 0x156233805481f7 0x40e20a81bd059d 0x1aaa023c39b008d 0x2d40e241078442))) (q (q (w 0x1a0a05ac429035a 0x892084c2ad041a 0x4dc0d581ad005a 0x7f40ee80b7011e) (w 0x1f40088598805b 0x88409d40b78bf2 0x2d4005410b884e 0x46e0078548822f)) (q (w 0xd92090c0bb0c3d 0x1b62096c41d03a6 0x2e4047413180f2 0x2fe23380be811f) (w 0x48a09dc4610811 0x18c430d40ab8156 0x48e20c8467075a 0x1594006800f0ab5)))) (q (q (q (w 0x27c233802e827b 0x67417d8387075a 0x1662017c2d9080e 0x1c140bd407580ea) (w 0x1b3424880a4813f 0xfdc1478291045a 0x50e20c8692827f 0x51e0ab8437082d)) (q (w 0xf820a4c4030881 0x95c36640e381c6 0xa3c11a81e3089a 0x21c2ed82ab07de) (w 0x5120a5c2fd067e 0x2c408340c18182 0x127c06085988163 0x4940d480950132))) (q (q (w 0x4ac0b281708183 0x41e0e78169078a 0x5c2092c0b70c6d 0x26438a412b89b2) (w 0xa441478013046a 0x17cc06183450192 0xbf403d85f10b3e 0x17b4046414581ee)) (q (w 0x54e33a808e811b 0x6fa01dc0d10075 0xa02018c0330062 0x1542019c55108d6) (w 0x2e401640d1865a 0xb40cf8070805b 0x119c14c80fb00f2 0x1c84164402d8a2a))))) (q (q (q (q (w 0xb42a382df0102 0xc5c2a484290172 0x77407b8341061e 0xea016c54b0a2a) (w 0x154c21183c90276 0xb623381dd005a 0x5b41fe836f0a99 0x119c2d384670a4e)) (q (w 0xb4179807903ba 0xcc2a880d10a2a 0xce05380c4805b 0x1a6a01dc2fd0119) (w 0x9242a4407183be 0xf2c10f837e811b 0x6dc015800481a3 0x194a002c1a50372))) (q (q (w 0x1914239413b815a 0xee07b803a82c3 0x10f20b2c3290ac5 0xab2042c3fd010a) (w 0x2b4356416783a6 0x5c623386de82db 0x5ce10385c50c09 0x4415483f70bd5)) (q (w 0x47c39141758026 0x5de08781a50376 0x152c0bcc0070a6d 0x1184038417d839e) (w 0xaac11e813e80e3 0x119c305413f854e 0x5ac0b785d682ff 0x5be13d86e482d7)))) (q (q (q (w 0x120c0c16b089d 0xe407740058102 0x73c09485d68073 0x175c015858681df) (w 0x22604481728057 0x982094c30b0b75 0x5ce2348309020a 0x5ce0b982d10235)) (q (w 0x14540b980090091 0x141423485e4830f 0x80a0c5c18701ea 0x25431b843f0e2e) (w 0x324352802502ea 0x166419a85530316 0x2040108251034a 0x5ce0c381730a8e))) (q (q (w 0x8ca094c4690251 0xf94314409d813a 0x15c0b883fd0692 0x5cc23481050652) (w 0x11a4094809d0042 0x11a409c405782e6 0x13a094c41b0612 0x3a41678065006a)) (q (w 0xa740ae821301ce 0xd606a80d70c6a 0x1122027c0b7087d 0x10cc1fe808502b2) (w 0x5cc2348233060a 0x594364406580ae 0xc2c1fe83b3048e 0x19615a846900ca)))))))) (q (q (q (q (q (q (q (w 0x216185831d07f9 0xd241fd80350511 0xc142e1837b07fa 0x41419480850466) (w 0xd54125852708d2 0x5cc0d2808100ca 0x21201ac51500ae 0xd404e81050652)) (q (w 0x151c010817308d2 0x4042a340358252 0xd400480210dc2 0xe9c258403582e6) (w 0x4e1b0835f0026 0x15a2032c1cf0301 0x14ea006c55f001a 0x12a042c035000e))) (q (q (w 0x17204ec0a70006 0x544293405d81fa 0x35e016853681ab 0x149a073c2fd0a8d) (w 0x5f4152404d809a 0x14ec00780a881d3 0x40620581028153 0x5d2081c4670875)) (q (w 0x66c293407f80fe 0x4a60ce8526820b 0x149a09cc39d0a4d 0x14c2934151873e) (w 0x146028852680a7 0x149a099c1330a4d 0x4642934137826e 0x4d609a85268233)))) (q (q (q (w 0x149a0a6c14d0a4d 0x1ec01d414f829e 0x1ce04a80728077 0xe0203dc129029d) (w 0x6ca0a7c427026e 0x4603e80c50022 0x185a00dc01b022d 0xf425d407d826e)) (q (w 0xf60a781db0446 0xc606780310015 0x6fa062c1190299 0xb1a05dc1350176) (w 0x542cc40398072 0x21c0724015802e 0x89c10d40cf8222 0x183c34884c506ee))) (q (q (w 0xaac06e847107e6 0x21c2f0810f0bb6 0x1c2a040e58726 0x45e01a81788223) (w 0x46601a80070a71 0x13602680510015 0x1460ac815b01a9 0x1cfa06ac1450a29)) (q (w 0x494061413585ca 0x49607b872c8187 0x3b42098071028d 0x4dc03e81ed0142) (w 0x82038c46103be 0x372010c547066a 0x116c13e407780ee 0xc6306803080fb))))) (q (q (q (q (w 0x3ea050c02d0a81 0x18dc01f40dd844a 0x195c2db800a81db 0x51e17e855e81f7) (w 0x56609b81dd0e35 0x19c02c80d301c1 0x14c07e8495020a 0x1dc28282710c72)) (q (w 0x39c043816f068a 0x154c2a885150c92 0x54a02cc3350a8e 0xc4c31b85370852) (w 0xcec05e82df061e 0x2f604983350aa6 0x2f42ef824f0685 0x1924064807f004a))) (q (q (w 0x154404081c70c02 0x16419a85470aa6 0x1fe0ee80ba80b3 0xd7205dc0b30195) (w 0x3fc0bf40bd8642 0x32c06a85368197 0x1641eb8547005a 0x73c0b5845280b3)) (q (w 0xaac00a847081ab 0xac05280050912 0x7d2002c077034a 0x143c325802b820a) (w 0x296079833501f2 0x1414145805d01b9 0x2b40ac81dd00fe 0x14dc28a80f90bb6)))) (q (q (q (w 0x16a202ec059061e 0xa9c04881e3035a 0x2ec033806f003e 0x41421480b300a6) (w 0x9c428a80f90a0a 0x17429b82fd067e 0x3dc02c80a501e6 0x734015401f80b2)) (q (w 0x51c07c80050a1e 0xae0798335056a 0x1542029c0df00b1 0x112c07c80cb01c6) (w 0x14c19e8005039e 0xad402c801f0056 0x16400f802b0296 0x151c02c80f70a2a))) (q (q (w 0x14e19a85528057 0x1664100810d00bd 0xd4c17e80870556 0x1661c382d90dce) (w 0x7c02c80cb0a29 0x151c00f81450056 0xfcc0938374803f 0x153c2ed80e50776)) (q (w 0x154c1aa80e70aa2 0xae19a801f056a 0x7c01580cf0a99 0x1c0c07b82e68057) (w 0xdac05583a50a2a 0x43408783530832 0xfbc14785050402 0x5bc15585e10a9a)))))) (q (q (q (q (q (w 0x14dc2a880cf0bb6 0xac2a980e7010e 0x48a015c01f066a 0x17842a68201021a) (w 0x39c04380cf0556 0x1542015c01f0056 0x4fc11a812307ba 0x112c340810d0402)) (q (w 0xaac2a680050632 0x5140a584ad0b32 0x39c043811f019e 0xcd415a802b0aa6) (w 0x10440a44005803e 0x1660ed85e28057 0x55a02ec18507c1 0x10440d581330286))) (q (q (w 0x77405c808f037e 0x6400e866880bf 0xe8c02c802b00a2 0x6fc07d81370266) (w 0x77405c808f00fe 0x31200cc4290836 0xdf410f800b0d96 0x4dc0a7810b016a)) (q (w 0x2e09c842906a6 0x73c0b486eb0255 0x6602f8018803b 0x99435f83af02cd) (w 0xebc084402b8532 0x2b414c813b058e 0x5b4045804c80a3 0xf2026c0ad03c2)))) (q (q (q (w 0x4bc1be815507a2 0xd4c09c8427026e 0x4dc09c837c807b 0x11cc04f405986a6) (w 0x1cb404d80970e4e 0x12a439880ec80bf 0x10341d380da80cf 0x35426c82eb0e76)) (q (w 0x72037c06701d2 0x16200ec1a502d6 0x2c01e4059884e 0x47401481008017) (w 0x2e437781bf061e 0xa61dd81dd011e 0x157201ec0050abd 0xcd408d407f800a))) (q (q (w 0xd40038544810f 0x24623385e48117 0x25e2bd83350ac9 0x26e29d83350a89) (w 0x6c08584130241 0x544094807b029a 0x142ad401b826e 0x474068823280f7)) (q (w 0x2fc0db830d060e 0x27e20d815f039e 0x117c0d281350be9 0x6241f186390b82) (w 0x12b405786810d66 0x129425984af09aa 0x1f41f140a5824a 0x7fc071407d815e))))) (q (q (q (q (w 0x8a414b83f9088e 0xaac39885d700fa 0xc00080150312 0x30c08a80f501be) (w 0x136c0d280790b32 0x129425984af09aa 0x15aa00ac4a90936 0x10b4331407d800e)) (q (w 0xf7c0c482750b4a 0x12d425980af07ba 0xc7c22940ab894a 0x1c2b640b583a2) (w 0x1f629b807d00b2 0x2ac11382290169 0x12d400a807d0772 0x29425784a509ca))) (q (q (w 0xf7c13b84ec802b 0x136400e842d0632 0x2961e1806501aa 0x14dc2a780590a99) (w 0x122c13d809c80b3 0x94426886f1090a 0x941eb805907aa 0x1a9c09284210192)) (q (w 0x294222807901ee 0x9600a83c302be 0xf7c39d823901b5 0x761e184d9003a) (w 0xc00080a70021 0x139424c8491022a 0x1e40d9831f09c2 0x7403e83d504a2)))) (q (q (q (w 0x5f41f8842d08a6 0x57c1e1802501d2 0x4622283d7002a 0x69435380830e45) (w 0x12b4340817a802b 0x9607b8125095e 0x1bc04c8027007d 0x9e0d280790106)) (q (w 0x2241fa80130065 0xc00086050226 0x38403584728003 0x4c407a80410d4a) (w 0x8fc11a83e30312 0xc7c05e80790476 0x12bc27285a50e3e 0xe25484a50966))) (q (q (w 0x4e03c80a30d49 0xd82019c3570365 0xf8c01983f5035e 0xf8a01fc27d0312) (w 0x18403181a70066 0x3d402080e108e6 0xbb4104803f0262 0x114435082e905c6)) (q (w 0x40018229085a 0x12bc26d84c30952 0x129425984ad08f6 0x1582000c45f00f2) (w 0xf040004003810a 0xce0128011004e 0x11cc181806b01c1 0x10403086a50552))))))) (q (q (q (q (q (q (w 0xf7409880f506b6 0x95404181b30312 0x114c1f883ef0e76 0x117c1158227089e) (w 0x129425484df0966 0x155a000c001095e 0x1e4000403f8232 0x4401280270066)) (q (w 0x18140b083128003 0x69406a81cf01de 0xce13d805c804f 0xfc424386050095) (w 0x12e03482a5045a 0x18e424384910139 0x4c025816307c2 0x3dc35384210192))) (q (q (w 0xf0c06680270066 0x6429b402780f2 0xd6c154803f075e 0xf5c128825507ba) (w 0x19e41ee40198006 0x6406d403f874e 0xfc03c80110366 0xfbc2168453003a)) (q (w 0x3a40be83f107da 0x4400083c3004e 0x96412e817a8003 0x622008c0f7095e) (w 0xf741ef84b304f6 0x6609280af094a 0x6200ec0710aa5 0x5404d40118022)))) (q (q (q (w 0x4604b8011003a 0xc19a808b0ae1 0x32405b84808033 0x26404a80f7004f) (w 0x6940b5803301e2 0x4404b801d0136 0x600080790032 0x462bb83350ac5)) (q (w 0x4c05b8073087d 0x16640d280f7002a 0xbfc02d80e0803b 0x9c249831301a6) (w 0x10b432280f70186 0x19406a81cf01de 0x14da00ec079003a 0xb429d401b8036))) (q (q (w 0x153c2a8801d0036 0x5c1b9401d8002 0x4c2f0834500ee 0x3dc01d82fd0b3e) (w 0x15c2a540178102 0x9c00d80a0804f 0x42a8801d0006 0xe00b855e8003)) (q (w 0x600080530a91 0x10fa00ec0350221 0x166405b807301de 0x69403c80f7004a) (w 0xcd427c800b0a6e 0x19a005c39507ae 0x141409880450082 0x6c0d2809f0122))))) (q (q (q (q (w 0x14e200dc387003e 0x6c2a84027805a 0x62a780010016 0x4005c1170a95) (w 0x62a483350aa6 0x200dc08d0279 0x3dc2b64001818e 0x5dc0a0801d0192)) (q (w 0xad404b80790b32 0x3640128550803b 0xe0c2cc854d021a 0x1e408f80350a96) (w 0x400e83350aa6 0x69c12584ec803b 0x10341f0863f04e6 0x108433581830786))) (q (q (w 0x3dc012872d0026 0xad4012c3990d4e 0x14dc003854b005a 0x600e800100f2) (w 0x14a002c0050a8d 0x17a000c01b0002 0x1e35380f70cd6 0x4c03a8095009d)) (q (w 0x41c00a86a701ee 0x4e1b6802f034a 0x4c29b80290059 0x7c19a802f0aa6) (w 0x1b4000836d0a92 0xe4c06085528027 0x6e03c8024802b 0x40098087002a)))) (q (q (q (w 0x21c00a80d7001e 0x21c2a980010026 0xe4c0608002801f 0xad400d40158042) (w 0x4009800f002a 0x7400b8026803b 0x4009800f002a 0x1c00a801a802f)) (q (w 0x8400b8002800f 0x1c0164003801e 0x5400180a9001a 0x4009800f0042) (w 0x10a000c5150016 0xe07581a90ce2 0x122003c2d30099 0x1c00f400d8236))) (q (q (w 0x1e0058001001a 0x1a007c2d30009 0xda001c3bb0006 0x106c233800101fe) (w 0x75c1d881028027 0xccc1328039080a 0xa6420d8013075e 0x4e00080ff015a)) (q (w 0x142b5805503f5 0x3fc385838d039a 0x4c23380010012 0x1ec2b64015800e) (w 0x40098009002a 0x5600285948027 0xad4000801305a6 0xc34106869c8027)))))) (q (q (q (w 0xcbc2b7823300fe 0xe420c80090666 0xe3400181cd0aea 0x3fc05680070e16) (w 0xe009854f0002 0x416982b50029 0xb0c01540038006 0x106416980510072)) (q (w 0xcd415a8019007a 0x734008800101fe 0x6a4385838d0126 0xcd415a80030af6) (w 0xac2001c537000e 0x1afc13282330836 0x2c427a8425015a 0x416980030532))) (q (q (w 0xc2001c00b000a 0x3fc04781ad001e 0xc0ee80010166 0x77437f859b0a96) (w 0xe00080030852 0x8c169829b0259 0x11c1a98467075a 0xe1c2e9861909ce)) (w 0x3400380030002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2505799 : (runProg 5 (evenMask 217) (s2505799,get4 s2505799 0) p2505799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h26 h28 h30 h36 h44 h58 h59 h60 h64 h79 h92 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u30 (R u26 (R u14 Z1506 14) 26) 30)
  have u32 := (R u30 (R u26 (R u14 Z1512 14) 26) 30)
  have u22 := (R u30 (R u26 (R u14 Z1517 14) 26) 30)
  have u62 := (R u30 (R u26 (R u14 Z1519 14) 26) 30)
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u96 := (R (R (R Z4067 u32 32) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u126 := (R (R (R Z4112 u36 36) u62 62) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505799 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1712,(R u121 Z2933 121),(R u1 Z3 1)⟩,⟨(R u26 Z475 26),Z2045,Z3351,(R u26 Z475 26)⟩,⟨(R u79 Z810 79),(R u14 Z2347 14),Z3900,(R u79 Z810 79)⟩,⟨Z1182,Z2644,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z70 65),Z1811,(R u121 Z3037 121),(R u65 Z70 65)⟩,⟨Z532,Z2117,Z3501,Z532⟩,⟨Z943,(R Z2406 u15 15),Z3936,Z943⟩,⟨Z1231,Z2686,Z1231,Z1231⟩⟩,⟨⟨Z146,(R u37 Z1913 37),(R u126 (R Z3209 u94 94) 126),Z146⟩,⟨Z567,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3639,Z567⟩,⟨Z992,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4058,Z992⟩,⟨(R Z1389 u92 92),Z2814,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z365,(R u101 Z1986 101),(R u126 (R u96 Z3294 96) 126),Z365⟩,⟨(R (R u14 Z693 14) u142 142),Z2276,Z3752,(R (R u14 Z693 14) u142 142)⟩,⟨(R u21 Z1130 21),(R (R Z2565 u58 58) u178 178),Z4124,(R u21 Z1130 21)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z2884 u64 64) u184 184),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1734 u33 33) u36 36),(R u121 Z2937 121),(R u65 Z25 65)⟩,⟨(R u26 Z479 26),(R Z2060 u100 100),Z3424,(R u26 Z479 26)⟩,⟨(R u96 Z822 96),(R u126 Z2367 126),Z3910,(R u96 Z822 96)⟩,⟨(R (R Z1203 u22 22) u32 32),Z2648,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1875 37),(R u121 Z3041 121),(R u1 Z92 1)⟩,⟨Z541,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521,Z541⟩,⟨Z953,(R u79 Z2415 79),Z4023,Z953⟩,⟨(R u57 Z1251 57),(R (R (R Z2777 u22 22) u53 53) u62 62),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z158,(R u101 Z1936 101),Z3227,Z158⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2219,Z3649,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2485,(R (R Z4104 u36 36) u100 100),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1393,Z2837,Z1393,Z1393⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1997 101),(R u126 (R u96 Z3306 96) 126),(R u1 Z408 1)⟩,⟨(R u79 Z764 79),(R u37 Z2287 37),Z3773,(R u79 Z764 79)⟩,⟨(R u21 Z1141 21),Z2591,Z4132,(R u21 Z1141 21)⟩,⟨(R u79 Z1595 79),Z2909,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1760 u97 97) u100 100),(R u121 Z2941 121),(R u1 Z38 1)⟩,⟨(R (R Z510 u78 78) u90 90),(R u57 Z2074 57),Z3430,(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z898 26),Z2383,Z3922,(R u26 Z898 26)⟩,⟨(R u96 Z1217 96),Z2654,(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1895 101),(R u126 (R u121 Z3132 121) 126),(R u65 Z116 65)⟩,⟨Z547,Z2167,Z3545,Z547⟩,⟨(R Z962 u17 17),(R u79 Z2424 79),Z4027,(R Z962 u17 17)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u126 Z2794 126),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩⟩,⟨⟨Z181,Z1958,(R (R (R Z3234 u59 59) u64 64) u191 191),Z181⟩,⟨Z618,Z2250,Z3665,Z618⟩,⟨(R Z1041 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4110 u36 36) u100 100),(R Z1041 u92 92)⟩,⟨(R (R (R Z1574 u15 15) u29 29) u32 32),Z2851,(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩⟩,⟨⟨(R u14 Z460 14),Z2011,Z3319,(R u14 Z460 14)⟩,⟨(R u79 Z776 79),Z2325,Z3823,(R u79 Z776 79)⟩,⟨(R Z1154 u151 151),Z2610,Z4140,(R Z1154 u151 151)⟩,⟨(R u79 Z1599 79),(R u57 Z2925 57),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1785,(R u126 (R u121 Z2977 121) 126),(R u65 Z63 65)⟩,⟨Z520,(R u121 Z2093 121),Z3489,Z520⟩,⟨Z925,Z2390,Z3930,Z925⟩,⟨(R u96 Z1223 96),(R u60 Z2665 60),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1908 37),(R u126 Z3205 126),(R u65 Z127 65)⟩,⟨(R u79 Z557 79),Z2188,Z3611,(R u79 Z557 79)⟩,⟨Z980,Z2429,Z4054,Z980⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2806,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z247,(R u37 Z1969 37),Z3261,Z247⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z2270 u100 100) u124 124),Z3690,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1106 85),Z2551,Z4116,(R u85 Z1106 85)⟩,⟨(R u96 Z1583 96),Z2862,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z2026,Z3325,(R u26 (R u14 Z471 14) 26)⟩,⟨(R u14 Z792 14),(R u14 Z2336 14),Z3866,(R u14 Z792 14)⟩,⟨(R u85 Z1166 85),(R (R Z2619 u59 59) u179 179),Z4150,(R u85 Z1166 85)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1729,(R u121 Z2934 121),(R u1 Z5 1)⟩,⟨(R u26 (R u14 Z476 14) 26),Z2047,Z3352,(R u26 (R u14 Z476 14) 26)⟩,⟨(R u96 (R u79 Z811 79) 96),(R Z2350 u62 62),Z3902,(R u96 (R u79 Z811 79) 96)⟩,⟨Z1189,Z2645,Z1189,Z1189⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1813 u97 97) u100 100),(R u121 Z3038 121),(R u65 Z71 65)⟩,⟨(R Z533 u15 15),Z2135,Z3505,(R Z533 u15 15)⟩,⟨Z944,Z2409,Z3939,Z944⟩,⟨Z1235,(R (R Z2694 u100 100) u124 124),Z1235,Z1235⟩⟩,⟨⟨Z149,(R u101 Z1932 101),(R u126 (R Z3210 u94 94) 126),Z149⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2213,Z3641,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4061,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1390 u92 92),Z2815,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z366,(R u101 Z1987 101),Z3298,Z366⟩,⟨(R u79 Z751 79),(R u37 Z2278 37),Z3756,(R u79 Z751 79)⟩,⟨(R u21 Z1131 21),(R (R Z2567 u58 58) u178 178),Z4125,(R u21 Z1131 21)⟩,⟨(R u96 Z1588 96),(R (R Z2885 u64 64) u184 184),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1735 u33 33) u36 36),(R u121 Z2938 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z489,Z2064,Z3425,Z489⟩,⟨(R u96 Z823 96),(R u126 Z2369 126),Z3911,(R u96 Z823 96)⟩,⟨(R u96 Z1213 96),(R u60 Z2649 60),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1879 37),Z3105,(R u1 Z102 1)⟩,⟨(R u79 Z544 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3522,(R u79 Z544 79)⟩,⟨Z954,(R u79 Z2417 79),Z4024,Z954⟩,⟨(R u121 Z1274 121),(R (R (R Z2778 u22 22) u53 53) u62 62),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z164 u36 36),(R u101 Z1937 101),Z3231,(R Z164 u36 36)⟩,⟨(R Z612 u92 92),Z2220,Z3651,(R Z612 u92 92)⟩,⟨(R Z1036 u92 92),Z2486,(R (R Z4105 u36 36) u100 100),(R Z1036 u92 92)⟩,⟨(R Z1496 u94 94),Z2838,(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z1998 101),(R u96 Z3310 96),(R u1 Z417 1)⟩,⟨(R u79 Z771 79),(R u37 Z2290 37),Z3774,(R u79 Z771 79)⟩,⟨(R u21 Z1142 21),Z2592,Z4133,(R u21 Z1142 21)⟩,⟨(R u79 Z1596 79),Z2911,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1761 u97 97) u100 100),(R u121 Z2943 121),(R u1 Z39 1)⟩,⟨Z512,(R u57 Z2076 57),Z3445,Z512⟩,⟨(R u26 Z903 26),Z2385,Z3924,(R u26 Z903 26)⟩,⟨(R u96 Z1219 96),(R u60 Z2656 60),(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 (R u121 Z3137 121) 126),(R u65 Z117 65)⟩,⟨Z548,Z2168,Z3546,Z548⟩,⟨Z967,(R u79 Z2426 79),Z4030,Z967⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u126 Z2796 126),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z184,(R u37 Z1959 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z184⟩,⟨(R (R (R Z644 u5 5) u15 15) u29 29),Z2253,Z3666,(R (R (R Z644 u5 5) u15 15) u29 29)⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53),(R u121 Z2516 121),(R (R Z4113 u36 36) u100 100),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53)⟩,⟨(R (R (R Z1577 u15 15) u29 29) u32 32),(R Z2855 u117 117),(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R (R Z1577 u15 15) u29 29) u32 32)⟩⟩,⟨⟨(R u26 Z462 26),Z2019,Z3321,(R u26 Z462 26)⟩,⟨Z777,Z2329,Z3825,Z777⟩,⟨(R u85 Z1156 85),(R (R Z2615 u59 59) u179 179),Z4141,(R u85 Z1156 85)⟩,⟨(R u96 Z1641 96),(R u57 Z2926 57),(R u96 Z1641 96),(R u96 Z1641 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1787 u33 33) u36 36),(R u126 (R u121 Z2978 121) 126),(R u65 Z64 65)⟩,⟨Z521,(R u121 Z2096 121),Z3491,Z521⟩,⟨(R (R Z930 u81 81) u90 90),Z2394,Z3931,(R (R Z930 u81 81) u90 90)⟩,⟨(R u96 Z1225 96),Z2674,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1910 37),(R u126 (R Z3206 u94 94) 126),(R u65 Z128 65)⟩,⟨Z558,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3613,Z558⟩,⟨Z982,Z2435,Z4055,Z982⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2811,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u14 Z262 14),(R u37 Z1970 37),Z3262,(R u14 Z262 14)⟩,⟨(R u30 (R u14 Z681 14) 30),(R (R Z2273 u100 100) u124 124),Z3696,(R u30 (R u14 Z681 14) 30)⟩,⟨(R u85 Z1109 85),Z2560,Z4117,(R u85 Z1109 85)⟩,⟨(R u96 Z1584 96),Z2869,(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨(R u14 Z472 14),Z2031,Z3326,(R u14 Z472 14)⟩,⟨Z795,Z2340,Z3868,Z795⟩,⟨(R u85 Z1167 85),Z2641,Z4153,(R u85 Z1167 85)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R u121 Z2930 121),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1730,(R u121 Z2935 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z477 14),Z2051,Z3353,(R u14 Z477 14)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u126 Z2358 126),(R (R Z3906 u36 36) u100 100),(R u96 (R u79 Z813 79) 96)⟩,⟨Z1192,Z2646,Z1192,Z1192⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1814 u97 97) u100 100),(R u121 Z3039 121),(R u1 Z90 1)⟩,⟨(R Z534 u15 15),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517,(R Z534 u15 15)⟩,⟨Z945,(R u79 Z2412 79),Z4018,Z945⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2753,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z152,(R u101 Z1933 101),Z3211,Z152⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2217,Z3644,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4064,(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1391 u92 92),Z2824,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z400,(R u101 Z1995 101),(R u126 Z3304 126),Z400⟩,⟨(R u79 Z757 79),(R u37 Z2281 37),Z3757,(R u79 Z757 79)⟩,⟨(R u21 Z1133 21),Z2588,Z4126,(R u21 Z1133 21)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z2901,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩⟩⟩,⟨⟨⟨Z35,Z1755,(R u121 Z2939 121),Z35⟩,⟨Z500,(R u57 Z2067 57),Z3427,Z500⟩,⟨Z883,(R u126 Z2372 126),Z3914,Z883⟩,⟨Z1215,Z2651,Z1215,Z1215⟩⟩,⟨⟨(R u1 Z103 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3117 57),(R u1 Z103 1)⟩,⟨(R u79 Z545 79),Z2164,Z3524,(R u79 Z545 79)⟩,⟨(R Z957 u17 17),(R u79 Z2418 79),Z4025,(R Z957 u17 17)⟩,⟨(R u121 Z1277 121),(R u126 Z2790 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z175,(R u101 Z1939 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z175⟩,⟨(R Z614 u92 92),Z2221,Z3661,(R Z614 u92 92)⟩,⟨(R Z1037 u92 92),Z2487,(R (R Z4106 u36 36) u100 100),(R Z1037 u92 92)⟩,⟨Z1553,Z2840,Z1553,Z1553⟩⟩,⟨⟨(R Z429 u137 137),(R u101 Z1999 101),Z3317,(R Z429 u137 137)⟩,⟨(R u79 Z773 79),(R u37 Z2291 37),Z3816,(R u79 Z773 79)⟩,⟨(R u21 Z1143 21),Z2594,Z4134,(R u21 Z1143 21)⟩,⟨Z1597,(R u57 Z2923 57),Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1765,(R u121 Z2944 121),(R u1 Z44 1)⟩,⟨Z515,(R u57 Z2080 57),Z3449,Z515⟩,⟨(R (R Z906 u17 17) u22 22),Z2387,(R (R Z3928 u36 36) u100 100),(R (R Z906 u17 17) u22 22)⟩,⟨Z1221,(R u60 Z2658 60),Z1221,Z1221⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1906 37),(R u126 (R u121 Z3138 121) 126),(R u65 Z118 65)⟩,⟨Z554,Z2170,Z3608,Z554⟩,⟨Z970,(R u79 Z2427 79),Z4033,Z970⟩,⟨Z1341,(R u126 Z2797 126),Z1341,Z1341⟩⟩,⟨⟨(R Z189 u100 100),(R u37 Z1960 37),Z3259,(R Z189 u100 100)⟩,⟨(R u79 Z657 79),Z2256,Z3668,(R u79 Z657 79)⟩,⟨(R u85 Z1060 85),Z2541,Z4114,(R u85 Z1060 85)⟩,⟨(R u96 Z1580 96),(R Z2856 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z2021,Z3322,(R u26 (R u14 Z465 14) 26)⟩,⟨(R u14 Z788 14),Z2330,Z3854,(R u14 Z788 14)⟩,⟨(R u85 Z1157 85),(R (R Z2616 u59 59) u179 179),Z4144,(R u85 Z1157 85)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z2927 57),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1788 u33 33) u36 36),(R u121 Z2980 121),(R u65 Z65 65)⟩,⟨Z522,(R u121 Z2102 121),Z3495,Z522⟩,⟨Z936,Z2399,Z3932,Z936⟩,⟨(R u96 Z1226 96),Z2677,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1911 37),(R u126 (R Z3207 u94 94) 126),(R u65 Z129 65)⟩,⟨Z565,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3632,Z565⟩,⟨(R Z985 u81 81),Z2444,Z4056,(R Z985 u81 81)⟩,⟨Z1381,Z2812,Z1381,Z1381⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1972 37),(R u126 Z3292 126),(R u79 Z335 79)⟩,⟨(R u30 (R u14 Z683 14) 30),(R (R Z2274 u100 100) u124 124),Z3706,(R u30 (R u14 Z683 14) 30)⟩,⟨(R u85 Z1112 85),(R (R Z2562 u58 58) u178 178),Z4120,(R u85 Z1112 85)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z2880 u64 64) u184 184),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩⟩,⟨⟨(R u26 Z473 26),(R Z2033 u36 36),Z3327,(R u26 Z473 26)⟩,⟨(R u79 Z808 79),(R u14 Z2342 14),Z3872,(R u79 Z808 79)⟩,⟨(R u85 Z1170 85),Z2642,Z4164,(R u85 Z1170 85)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R u121 Z2931 121),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1732,(R u121 Z2936 121),(R u65 Z21 65)⟩,⟨(R u26 (R u14 Z478 14) 26),(R Z2059 u100 100),Z3359,(R u26 (R u14 Z478 14) 26)⟩,⟨(R u96 Z820 96),(R u126 Z2361 126),Z3907,(R u96 Z820 96)⟩,⟨Z1201,Z2647,Z1201,Z1201⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1873 37),(R u121 Z3040 121),(R u1 Z91 1)⟩,⟨(R Z538 u15 15),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519,(R Z538 u15 15)⟩,⟨Z946,Z2413,(R (R Z4022 u36 36) u100 100),Z946⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2765,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z155,(R u101 Z1934 101),Z3226,Z155⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2218,Z3645,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2484,(R (R Z4103 u36 36) u100 100),(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1392 u92 92),(R Z2832 u53 53),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z405,(R u101 Z1996 101),(R u126 (R u96 Z3305 96) 126),Z405⟩,⟨(R u79 Z762 79),(R u37 Z2284 37),Z3769,(R u79 Z762 79)⟩,⟨(R u21 Z1140 21),Z2589,Z4129,(R u21 Z1140 21)⟩,⟨Z1592,Z2907,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1758,(R u121 Z2940 121),(R u1 Z37 1)⟩,⟨(R (R Z506 u78 78) u90 90),(R u57 Z2070 57),Z3428,(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z897 26),Z2382,Z3917,(R u26 Z897 26)⟩,⟨(R u96 Z1216 96),(R u60 Z2652 60),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1891 101),(R (R (R Z3129 u29 29) u53 53) u62 62),(R u1 Z104 1)⟩,⟨Z546,Z2166,Z3525,Z546⟩,⟨(R Z959 u17 17),(R u79 Z2421 79),Z4026,(R Z959 u17 17)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R u126 Z2793 126),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨Z179,(R u101 Z1941 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z179⟩,⟨(R Z616 u92 92),Z2222,Z3663,(R Z616 u92 92)⟩,⟨(R Z1040 u92 92),(R u57 Z2490 57),(R (R Z4107 u36 36) u100 100),(R Z1040 u92 92)⟩,⟨Z1571,Z2850,Z1571,Z1571⟩⟩,⟨⟨Z459,(R u101 Z2000 101),Z3318,Z459⟩,⟨(R u79 Z775 79),(R Z2299 u173 173),Z3817,(R u79 Z775 79)⟩,⟨(R u21 Z1144 21),Z2600,Z4137,(R u21 Z1144 21)⟩,⟨(R u79 Z1598 79),(R u57 Z2924 57),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1782,(R u121 Z2945 121),(R u1 Z45 1)⟩,⟨Z516,(R Z2086 u33 33),Z3488,Z516⟩,⟨Z922,Z2388,Z3929,Z922⟩,⟨(R u96 Z1222 96),(R u60 Z2662 60),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1907 37),(R u121 Z3144 121),(R u65 Z126 65)⟩,⟨(R u79 Z555 79),Z2185,Z3610,(R u79 Z555 79)⟩,⟨Z971,(R u79 Z2428 79),(R (R Z4053 u36 36) u100 100),Z971⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2802 u117 117),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z190 u100 100),(R u37 Z1961 37),Z3260,(R Z190 u100 100)⟩,⟨(R u79 Z660 79),Z2262,Z3670,(R u79 Z660 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2548,Z4115,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z2859,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩⟩,⟨⟨(R u26 Z469 26),Z2025,Z3323,(R u26 Z469 26)⟩,⟨(R u14 Z790 14),(R u14 Z2333 14),Z3865,(R u14 Z790 14)⟩,⟨(R u85 Z1159 85),(R (R Z2618 u59 59) u179 179),Z4147,(R u85 Z1159 85)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u57 Z2928 57),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1808,(R u121 Z3036 121),(R u65 Z66 65)⟩,⟨Z528,(R u121 Z2106 121),Z3500,Z528⟩,⟨Z941,(R Z2404 u15 15),Z3933,Z941⟩,⟨(R u96 Z1228 96),Z2680,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1912 37),(R u126 (R Z3208 u94 94) 126),(R u65 Z130 65)⟩,⟨Z566,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635,Z566⟩,⟨Z989,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4057,Z989⟩,⟨(R Z1388 u92 92),Z2813,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1985 101),(R u126 Z3293 126),(R Z349 u69 69)⟩,⟨(R u30 (R u14 Z687 14) 30),(R (R Z2275 u100 100) u124 124),Z3749,(R u30 (R u14 Z687 14) 30)⟩,⟨Z1129,(R (R Z2563 u58 58) u178 178),Z4123,Z1129⟩,⟨(R u96 Z1586 96),(R (R Z2881 u64 64) u184 184),(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨Z474,(R Z2034 u36 36),Z3328,Z474⟩,⟨(R u96 (R u79 Z809 79) 96),(R u14 Z2344 14),Z3895,(R u96 (R u79 Z809 79) 96)⟩,⟨(R u85 Z1171 85),Z2643,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u121 Z2932 121),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2505799 ok2505799)
