import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2715209 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3277119)) (node (lf 29139004465157) (lf 11953940561512599404548) (lf 62129856897103) (lf 1925144)) (node (lf 11745435815) (lf 14966972615) (lf 16712114405) (lf 131954281152576)) (node (lf 35737416605713) (lf 6376104027) (lf 141304358904001) (lf 139653412798566))) (node (node (lf 11074084997) (lf 12953575611) (lf 1062975421309026468) (lf 3293515)) (node (lf 14698373275) (lf 126457663250626) (lf 140203773255855) (lf 876572)) (node (lf 876589) (lf 16174948559) (lf 141303956283609) (lf 1925315)) (node (lf 132504104607913) (lf 53332555767837) (lf 3195139) (lf 132504104607913))) (node (node (lf 92918464454789) (lf 1581121) (lf 9076870067985174806694) (lf 3285391)) (node (lf 53330676293661) (lf 1695949) (lf 141303419347153) (lf 1376342)) (node (lf 4094009381) (lf 5839151123) (lf 141304224653501) (lf 136353669906516)) (node (lf 32988906012692) (lf 69825498701915) (lf 3211535) (lf 32988906012692))) (node (node (lf 7674566190327676371080) (lf 1153027620231151776) (lf 62129722662957) (lf 136349106503696)) (node (lf 10773132750418740527108) (lf 3984911095072614285324) (lf 2056437) (lf 126455917625396)) (node (lf 3288719375) (lf 9003002018649834406036) (lf 141304358887647) (lf 131956428636256)) (node (lf 4228341787) (lf 53332690051153) (lf 3195179) (lf 4228341787)))) (node (node (node (lf 1597573) (lf 139101174472885) (lf 59930162520133) (lf 3227973)) (node (lf 117110136283269) (lf 15369674949) (lf 69826438291535) (lf 17046683672)) (node (lf 126455515512999) (lf 16040714383) (lf 16980549845) (lf 14227767363)) (node (lf 11216124826914795126800) (lf 6376087579) (lf 141304224751809) (lf 16644923512))) (node (node (lf 13221666949) (lf 1581247) (lf 1892455) (lf 3162451)) (node (lf 3394471143134332092428) (lf 14027366537) (lf 9372022478413690945710) (lf 2064412)) (node (lf 10994736881380318609442) (lf 16174948557) (lf 136905708437720) (lf 16644595832)) (node (lf 8855301943827497320592) (lf 12839352759550854397980) (lf 3293443) (lf 8855301943827497320592))) (node (node (lf 15944059559941) (lf 35738289143856) (lf 66528037642341) (lf 3219847)) (node (lf 53330676293649) (lf 1794255) (lf 1085498367919390896) (lf 1376363)) (node (lf 12685025453) (lf 1744981) (lf 9445872513900345131196) (lf 15301640278)) (node (lf 99517816152213) (lf 69825364451415) (lf 3178789) (lf 99517816152213))) (node (node (lf 369322658980069395) (lf 565315) (lf 139104396091621) (lf 286744)) (node (lf 125905692598437) (lf 15906611405) (lf 2056439) (lf 136351522422836)) (node (lf 4228243471) (lf 52232641470535) (lf 9445881521099733975230) (lf 126459138850916)) (node (lf 12685107379) (lf 53332622934048) (lf 3326251) (lf 12685107379)))) (node (node (node (lf 1409359877) (lf 1135012671898730676) (lf 59930162274341) (lf 3211591)) (node (lf 17593863929864) (lf 8412670172895966150788) (lf 132507192058063) (lf 12885426204)) (node (lf 792726454291169416) (lf 53331750412305) (lf 16443416757) (lf 15033172035)) (node (lf 106114751783057) (lf 14832853147) (lf 141303956250849) (lf 17047576702))) (node (node (lf 2617319431) (lf 17114341567) (lf 495453140528414758) (lf 3277149)) (node (lf 1269903) (lf 972891882010476680) (lf 62129722499121) (lf 12885426211)) (node (lf 1532079) (lf 16175079633) (lf 8523833435) (lf 17047249022)) (node (lf 11289668610479358230546) (lf 123709890928845) (lf 3211529) (lf 11289668610479358230546))) (node (node (lf 112161729912964) (lf 35738154827808) (lf 876643) (lf 98965710602256)) (node (lf 303139) (lf 1053962173398220994) (lf 1007715) (lf 2064552)) (node (lf 11611185293) (lf 46734747664404) (lf 9445872510601273245884) (lf 16107044950)) (node (lf 1098981675319574676) (lf 140202833862875) (lf 3326245) (lf 1098981675319574676))) (node (node (lf 46730922074131) (lf 1614019) (lf 139104396091565) (lf 548888)) (node (lf 125906229502117) (lf 6376005711) (lf 2056419) (lf 13087801408)) (node (lf 12819243183) (lf 6308945990) (lf 141304359002361) (lf 136354743648356)) (node (lf 1548349) (lf 9445746397716005191888) (lf 3309873) (lf 1548349)))) (node (node (node (lf 4630683653) (lf 69823350956091) (lf 486445941139210276) (lf 3162443)) (node (lf 2147688456) (lf 12027736550504854511682) (lf 132507191861423) (lf 704540)) (node (lf 96768366002312) (lf 62128917192721) (lf 17114783975) (lf 15436636262)) (node (lf 132503030833321) (lf 1810525) (lf 9482770506747171569856) (lf 16913465464))) (node (node (lf 1122313) (lf 1564847) (lf 1108016365720846502) (lf 3162467)) (node (lf 35736342732825) (lf 118761216049288) (lf 508966138500743216) (lf 12886278208)) (node (lf 1417261) (lf 8855446076609906966672) (lf 16980598971) (lf 126458065109076)) (node (lf 1482805) (lf 1008927827197329612) (lf 3178765) (lf 1482805))) (node (node (lf 113811198713999) (lf 106115557105825) (lf 1925347) (lf 9664380944)) (node (lf 1351717) (lf 7315529805) (lf 811059) (lf 116560312827956)) (node (lf 15906218125) (lf 121510330785941) (lf 69827176546398) (lf 125359358771296)) (node (lf 135252682358950) (lf 17114603743) (lf 3260711) (lf 135252682358950))) (node (node (lf 46731190542357) (lf 1613893) (lf 9298240007368015970476) (lf 15033171992)) (node (lf 1026919682631049348) (lf 7449862223) (lf 1859763) (lf 125357211287616)) (node (lf 16040452239) (lf 16711885013) (lf 141304358969585) (lf 15772467302)) (node (lf 35738221977645) (lf 9445746397715736690848) (lf 3277117) (lf 35738221977645))))) (node (node (node (node (lf 155653) (lf 139101174472891) (lf 15504023779) (lf 3326271)) (node (lf 46731190509573) (lf 14295867589) (lf 62129856897071) (lf 16107044888)) (node (lf 127005338443943) (lf 16040714439) (lf 16712114389) (lf 136352327729216)) (node (lf 62126769446957) (lf 6241869907) (lf 141304358772929) (lf 16107044971))) (node (node (lf 10000375941) (lf 12953575611) (lf 1099004218327990436) (lf 3342667)) (node (lf 2213753419977885646860) (lf 14564335815) (lf 9372026984762366017710) (lf 1925148)) (node (lf 483375) (lf 132506252353743) (lf 1153058410315284696) (lf 16107044931)) (node (lf 132503030800529) (lf 53332555702301) (lf 3227907) (lf 132503030800529))) (node (node (lf 9731907717) (lf 35738356260913) (lf 62129454243941) (lf 3309935)) (node (lf 35736342700049) (lf 1679555) (lf 141303419117745) (lf 15033761888)) (node (lf 7315234853) (lf 102157552558725185994768402) (lf 141304224522429) (lf 16913170516)) (node (lf 29140413874196) (lf 53332690001999) (lf 3277077) (lf 29140413874196))) (node (node (lf 7674638256168252850316) (lf 9445602264933595480224) (lf 62129722466349) (lf 16912613392)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 2007267) (lf 12080472116)) (node (lf 7449485359) (lf 9002984002601856041108) (lf 141304358887615) (lf 136354475212896)) (node (lf 8254906427) (lf 53332690051105) (lf 3244331) (lf 8254906427)))) (node (node (node (lf 1589380) (lf 139101174472877) (lf 59930162520101) (lf 3293509)) (node (lf 12080816260) (lf 14295801989) (lf 69826438291503) (lf 286748)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 16980549813) (lf 14228676692)) (node (lf 106114751783081) (lf 4501428942933745877018) (lf 141304224686305) (lf 2064491))) (node (node (lf 13221798021) (lf 17114341567) (lf 61029942616135) (lf 3227987)) (node (lf 1319067) (lf 14564237449) (lf 1974385) (lf 17046683676)) (node (lf 1433773) (lf 14027432081) (lf 140754200477912) (lf 2064451)) (node (lf 1466419) (lf 123709890978005) (lf 3326211) (lf 1466419))) (node (node (lf 42333143965709) (lf 35738289143840) (lf 1925227) (lf 9663873040)) (node (lf 12953329809) (lf 1925327) (lf 9445818464107209818288) (lf 1925288)) (node (lf 11879686285) (lf 51132995510293) (lf 9445872513900345000124) (lf 15435874390)) (node (lf 103915996881045) (lf 69825364418639) (lf 3227941) (lf 103915996881045))) (node (node (lf 1220629) (lf 581699) (lf 132507057823949) (lf 1376280)) (node (lf 99517145063557) (lf 14832738445) (lf 2023651) (lf 16912908340)) (node (lf 7449600047) (lf 51682885648454) (lf 9445881521099197104318) (lf 15301697636)) (node (lf 12685107355) (lf 53332622835744) (lf 3178801) (lf 12685107355)))) (node (node (node (lf 2483101701) (lf 1135012671898730668) (lf 486445941139456068) (lf 3227975)) (node (lf 17593863929864) (lf 1630279) (lf 132507192058031) (lf 548892)) (node (lf 96768366002340) (lf 62127843434513) (lf 17114800375) (lf 15033983072)) (node (lf 132504104607919) (lf 14967070931) (lf 141303956250817) (lf 136355548954736))) (node (node (lf 4764803079) (lf 1564859) (lf 468430992672604198) (lf 3211615)) (node (lf 999903581619568782) (lf 114362498449544) (lf 508967238281003088) (lf 1597475)) (node (lf 1925295) (lf 15101206673) (lf 8523833403) (lf 14227783764)) (node (lf 1482931) (lf 139103322218709) (lf 3227913) (lf 1482931))) (node (node (lf 1216014783430656015) (lf 106115691421873) (lf 1007723) (lf 105562780467216)) (node (lf 319523) (lf 1679437) (lf 1007699) (lf 17047027838)) (node (lf 15906218149) (lf 50583239688212) (lf 2089087) (lf 16643981398)) (node (lf 1098977826827436180) (lf 15101321435) (lf 3162407) (lf 1098977826827436180))) (node (node (lf 29139004465171) (lf 1630403) (lf 139104127590605) (lf 1597464)) (node (lf 125906229436549) (lf 7449747535) (lf 2056403) (lf 116561118134336)) (node (lf 16040468655) (lf 51682885648454) (lf 141304359002353) (lf 16913301604)) (node (lf 35738222026805) (lf 8302034753247350751392) (lf 3326257) (lf 35738222026805)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 130307497681061) (lf 3195211)) (node (lf 17593863929864) (lf 12027664488512300269574) (lf 140203773452495) (lf 15033171996)) (node (lf 96768365985928) (lf 12396644407632502292496) (lf 2089207) (lf 876611)) (node (lf 106114751766673) (lf 53332555817045) (lf 9482770504547611443392) (lf 139654620758136))) (node (node (lf 13745036271623) (lf 17114325167) (lf 1071983720075411622) (lf 3178861)) (node (lf 53328528777241) (lf 647245) (lf 132507192107217) (lf 1376323)) (node (lf 3288703013) (lf 1728595) (lf 17114816731) (lf 14227955796)) (node (lf 29140480991253) (lf 1135030266232520908) (lf 3195149) (lf 29140480991253))) (node (node (lf 13892968591) (lf 141300197728433) (lf 2056427) (lf 123154966773776)) (node (lf 29140078338053) (lf 6241755205) (lf 679987) (lf 12080300084)) (node (lf 1433647) (lf 121510599237781) (lf 69827176546366) (lf 126458870415456)) (node (lf 4228358203) (lf 17114587355) (lf 3309863) (lf 4228358203))) (node (node (lf 29138736029701) (lf 55531042086981) (lf 9298226494919463764140) (lf 15301640216)) (node (lf 1368103) (lf 14027448519) (lf 1728691) (lf 126456722931776)) (node (lf 8781505959783715618958) (lf 16711950553) (lf 141304358969569) (lf 131956831289446)) (node (lf 35738221977629) (lf 9445746396616225063072) (lf 3309885) (lf 35738221977629))))) (node (node (node (node (lf 155655) (lf 139100906021045) (lf 1053968771944571074) (lf 3350935)) (node (lf 46732801187861) (lf 15369609413) (lf 69826572574799) (lf 16643981336)) (node (lf 15503532199) (lf 13893165199) (lf 16712114357) (lf 16913006656)) (node (lf 62126769446929) (lf 8255152219) (lf 141304224751857) (lf 16108052592))) (node (node (lf 11074117765) (lf 140200686117051) (lf 9003074083391570215076) (lf 3178833)) (node (lf 3394471143134332141588) (lf 14027382921) (lf 8855513644349823500462) (lf 16107044892)) (node (lf 876591) (lf 123709085573265) (lf 140754200477940) (lf 16107724912)) (node (lf 7084346957107568115856) (lf 51132995575837) (lf 3252619) (lf 7084346957107568115856))) (node (node (lf 11342520453) (lf 35738356260897) (lf 66527500755045) (lf 3252619)) (node (lf 53328528744465) (lf 1925325) (lf 1153054011731837136) (lf 15302197348)) (node (lf 7315365933) (lf 14698586323) (lf 139104127525053) (lf 139652204838996)) (node (lf 32988905898004) (lf 69825498701911) (lf 3162395) (lf 32988905898004))) (node (node (lf 7674638256168252850312) (lf 1153027620231053472) (lf 13429734148749316948012) (lf 139647641436176)) (node (lf 99517413531813) (lf 15906513101) (lf 2007251) (lf 15772057652)) (node (lf 4228243495) (lf 9003002017000365523092) (lf 9445881521099734106334) (lf 16913268832)) (node (lf 4501284810151336230938) (lf 53332689952801) (lf 3260715) (lf 4501284810151336230938)))) (node (node (node (lf 1089541) (lf 139100905971885) (lf 55531981545509) (lf 3342661)) (node (lf 14228299908) (lf 15369543813) (lf 110620845065368920025317422) (lf 1376284)) (node (lf 97318121824393) (lf 1712209) (lf 16443547861) (lf 704579)) (node (lf 97318524493969) (lf 14967087323) (lf 141304224686273) (lf 2064619))) (node (node (lf 7231862348606289805445) (lf 12953575599) (lf 61029808136231) (lf 3277139)) (node (lf 1319055) (lf 14564335753) (lf 62129856946257) (lf 1376291)) (node (lf 1532077) (lf 132506252353741) (lf 140754200461528) (lf 2064579)) (node (lf 3959857203) (lf 139103322218715) (lf 3350935) (lf 3959857203))) (node (node (lf 9887652997286160605188) (lf 292768064666468384) (lf 893035) (lf 9663905808)) (node (lf 15100813457) (lf 1794243) (lf 1153054011731607728) (lf 16107503728)) (node (lf 15906250925) (lf 50583239802948) (lf 9445872513899808129212) (lf 876630)) (node (lf 846776247694688404) (lf 12913153249393756520526) (lf 3260709) (lf 846776247694688404))) (node (node (lf 15944596496403) (lf 680003) (lf 132507057823917) (lf 12080021528)) (node (lf 125906229469349) (lf 15906480269) (lf 2023635) (lf 139650057355316)) (node (lf 4058562945784431820814) (lf 6308946002) (lf 9445881518900173848766) (lf 15772450916)) (node (lf 16845873339) (lf 53332488618016) (lf 3211569) (lf 16845873339)))) (node (node (node (lf 4630585349) (lf 1135012671898681516) (lf 486445941139456036) (lf 3293511)) (node (lf 2147688468) (lf 56630687948871) (lf 140203907735759) (lf 1597468)) (node (lf 792726454291169416) (lf 62128917192781) (lf 16712130791) (lf 15302418532)) (node (lf 106114751766697) (lf 14698569883) (lf 141303956119745) (lf 16913399920))) (node (node (lf 4765048839) (lf 17114325179) (lf 495453140528185382) (lf 3244383)) (node (lf 1318945) (lf 118760544960648) (lf 508967238281003056) (lf 2064419)) (node (lf 1925307) (lf 16174948497) (lf 17114833147) (lf 123159530176596)) (node (lf 12550840499) (lf 139103322218701) (lf 3293449) (lf 12550840499))) (node (node (lf 11745239183) (lf 106115691421857) (lf 1941739) (lf 13087408144)) (node (lf 417827) (lf 5436448837) (lf 1007667) (lf 105565196386356)) (node (lf 12684992653) (lf 121510599237843) (lf 69827243532351) (lf 2064470)) (node (lf 1098981675319459988) (lf 140202833862863) (lf 3211559) (lf 1098981675319459988))) (node (node (lf 15944596496389) (lf 1728707) (lf 139104127590573) (lf 14227767320)) (node (lf 810742502202318980) (lf 6375989319) (lf 2056371) (lf 12885606464)) (node (lf 16040452263) (lf 15101272277) (lf 141304359002337) (lf 139653278580836)) (node (lf 35738222026781) (lf 9445746397716005191840) (lf 3277107) (lf 35738222026781)))) (node (node (node (lf 9463472261) (lf 1432179870104240174) (lf 1099008066820260036) (lf 3244363)) (node (lf 1270064574820999186) (lf 12027736546106338197510) (lf 140203773452463) (lf 15301640220)) (node (lf 385069) (lf 12396716465226540220432) (lf 2023655) (lf 1925187)) (node (lf 132504104607917) (lf 53332555816989) (lf 3162371) (lf 17047715966))) (node (node (lf 13745036271621) (lf 2089151) (lf 1108012517094375590) (lf 3309933)) (node (lf 35736342732817) (lf 745549) (lf 132507192107185) (lf 1597608)) (node (lf 4094042157) (lf 5839167571) (lf 17114816699) (lf 15772319828)) (node (lf 33538661720085) (lf 1826911) (lf 3326221) (lf 33538661720085))) (node (node (lf 44533509529617) (lf 869299194305052832) (lf 1941613) (lf 126453501706256)) (node (lf 55528894341157) (lf 7315497029) (lf 67076786634802) (lf 123157382692916)) (node (lf 3288719399) (lf 9003002018649834406084) (lf 69827176415294) (lf 15033262176)) (node (lf 4094124059) (lf 17114587343) (lf 3326247) (lf 4094124059))) (node (node (lf 46730922074117) (lf 55531042021381) (lf 1957999) (lf 15435874328)) (node (lf 1324083581831888902) (lf 14966989007) (lf 9224480056518695862450) (lf 12885778496)) (node (lf 1450033) (lf 136354476007636) (lf 141304358969537) (lf 136354877866086)) (node (lf 35738221912093) (lf 1859683) (lf 3326269) (lf 35738221912093))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115557138605) (lf 1876069) (lf 3178821)) (node (lf 83418980840616371454885892) (lf 13758931077) (lf 69826572574767) (lf 2064408)) (node (lf 15503581351) (lf 16040845519) (lf 16980549861) (lf 139650862661696)) (node (lf 11215908654132681342992) (lf 6376087635) (lf 141304224751841) (lf 16643981419))) (node (node (lf 11074183301) (lf 12953575599) (lf 1099008066820014244) (lf 3211601)) (node (lf 3394471143134332141580) (lf 14564253833) (lf 9372026984762365821102) (lf 16643981340)) (node (lf 876603) (lf 15101206733) (lf 1153058410315284696) (lf 16643981379)) (node (lf 8855301943827497320616) (lf 12839366271999406604316) (lf 3260675) (lf 8855301943827497320616))) (node (node (lf 11342585993) (lf 35738356162593) (lf 66528037642343) (lf 3187075)) (node (lf 53330676293657) (lf 1695939) (lf 1153054011731837104) (lf 15436415078)) (node (lf 11879686309) (lf 119860996235458) (lf 9445872513900345131228) (lf 15033172054)) (node (lf 103915996995733) (lf 69825498701903) (lf 3277083) (lf 103915996995733))) (node (node (lf 5570207763) (lf 1153027620096835744) (lf 13429720636300764741676) (lf 229400)) (node (lf 95119098552453) (lf 15906480325) (lf 2007219) (lf 131953475846196)) (node (lf 7449468967) (lf 9003002018649834291348) (lf 9445881521099734106302) (lf 139653010145376)) (node (lf 12819341499) (lf 53332622934096) (lf 3309867) (lf 12819341499)))) (node (node (node (lf 872488965) (lf 864795044787683500) (lf 57731139018789) (lf 3162439)) (node (lf 18143619751945) (lf 125908377182341) (lf 140203907735783) (lf 12080021532)) (node (lf 97318121808009) (lf 62128917192783) (lf 16443547829) (lf 1597526)) (node (lf 132503030849705) (lf 16846135515) (lf 141304224555201) (lf 17046683755))) (node (node (lf 1006706695) (lf 140200686117039) (lf 495453140528414790) (lf 3178845)) (node (lf 1826977) (lf 118761216065732) (lf 62129856716849) (lf 12080021539)) (node (lf 1925293) (lf 123709085556881) (lf 2056315) (lf 17046683715)) (node (lf 3557187603) (lf 139103053766869) (lf 3178761) (lf 3557187603))) (node (node (lf 9887797121270329483268) (lf 35738289045536) (lf 909419) (lf 11275468816)) (node (lf 15101075617) (lf 1925339) (lf 1153054011597390000) (lf 16644374648)) (node (lf 12684992677) (lf 50583239802900) (lf 9335178535360133824700) (lf 1925206)) (node (lf 1098981675319574692) (lf 12913288357932669026382) (lf 3309861) (lf 1098981675319574692))) (node (node (lf 29138736029715) (lf 811075) (lf 139104396091597) (lf 12885426200)) (node (lf 125905424130181) (lf 5436465223) (lf 2023603) (lf 12885450816)) (node (lf 11879702695) (lf 5839142982) (lf 9408965512754617893054) (lf 131956697071716)) (node (lf 9224227824150620029082) (lf 141302345474257) (lf 3260721) (lf 9224227824150620029082)))) (node (node (node (lf 2483200005) (lf 1564735) (lf 468429893160960036) (lf 3342663)) (node (lf 1677885448) (lf 56630687883271) (lf 140203907735727) (lf 14227767324)) (node (lf 92919873962120) (lf 53331750395921) (lf 2040055) (lf 15435874371)) (node (lf 97318390276241) (lf 9224371956933029675162) (lf 141303419248833) (lf 139654083887216))) (node (node (lf 315272865576452103) (lf 17114325179) (lf 1108016365720846534) (lf 3318163)) (node (lf 18143888220177) (lf 118761216065672) (lf 508967238012370992) (lf 12080971828)) (node (lf 128655344124076) (lf 132506252353681) (lf 16980599003) (lf 125358553464916)) (node (lf 1532083) (lf 139103053717709) (lf 3326217) (lf 1532083))) (node (node (lf 13892722831) (lf 141300197744817) (lf 1958123) (lf 116557896908816)) (node (lf 811043) (lf 6241787981) (lf 811091) (lf 13087703092)) (node (lf 15906349229) (lf 119311307530389) (lf 69826438225983) (lf 17046683734)) (node (lf 1564839) (lf 15101321423) (lf 3227943) (lf 1564839))) (node (node (lf 29139004497941) (lf 1859779) (lf 8855504637150434525356) (lf 704536)) (node (lf 1026915284316102788) (lf 7449731143) (lf 1859795) (lf 123158187999296)) (node (lf 16040583343) (lf 136904298930389) (lf 141304359002305) (lf 15435915366)) (node (lf 33539064504349) (lf 9445746397716005126304) (lf 3309875) (lf 33539064504349)))) (node (node (node (lf 10000343173) (lf 1432213954964701230) (lf 1099008066820260004) (lf 3260747)) (node (lf 1270064576834273307) (lf 15503843527) (lf 131407143362735) (lf 15435874332)) (node (lf 483373) (lf 15101206735) (lf 2039929) (lf 1597547)) (node (lf 106114751733905) (lf 53332555767885) (lf 3187075) (lf 106114751733905))) (node (node (lf 1188959098322862084) (lf 17114325167) (lf 1108016365720617126) (lf 3342701)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 132507191877809) (lf 14228455508)) (node (lf 7315267629) (lf 6107619411) (lf 141304224653533) (lf 131955623329876)) (node (lf 32988906012708) (lf 53332690034775) (lf 3162383) (lf 32988906012708))) (node (node (lf 6493974569610265067656) (lf 1153027620231151792) (lf 62129722662989) (lf 15771762704)) (node (lf 55528894275589) (lf 7315628109) (lf 2023669) (lf 125356405981236)) (node (lf 4228259887) (lf 8117540287063797563540) (lf 69826371108926) (lf 15772418144)) (node (lf 4228341811) (lf 1843297) (lf 3162411) (lf 4228341811))) (node (node (lf 46732801155093) (lf 11953868503918561476612) (lf 69826572574823) (lf 876568)) (node (lf 1324114368627269666) (lf 16040730831) (lf 16980582645) (lf 15772155968)) (node (lf 62126769446959) (lf 1794139) (lf 141304358904033) (lf 16913317990)) (node (lf 11658630518499585654812) (lf 6913040483) (lf 3211583) (lf 11658630518499585654812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7e14a83c306d5 0x7523d0c1fb0d4d 0xdb20e6c1cd09ce 0x8bc09b47a3867a) (w 0x134c2ae4225844a 0x143c28882908f4b 0x1544270854c8f4f 0x154603f81c08a9b)) (q (w 0x109a3d4c07f0129 0x38a210c42109c6 0x1c2ce859f0b92 0x13bc27c8438884f) (w 0x1eb623f855a8f57 0xd7a3d7c4db06d9 0xd821afc36709ca 0xd9e284854709e6))) (q (q (w 0x1ec628485350a8d 0xd8a3d9c33d069d 0x7023dac0890516 0x1ede26d81fb00ee) (w 0x1e622ecc6410bb1 0x1bda3dcc5050a16 0x1c123ddc5890b0e 0x1ef63dd87650b2a)) (q (w 0x1efe3b280cf0e09 0x88e111822d026d 0x1b62116c3ff085d 0x19d23e0c6e906f2) (w 0x19e23e1c68506f2 0x152a3e2c68506f6 0x1c0a3e3c5350aee 0x1c123e4c763019e)))) (q (q (q (w 0x1c1a2bec57d0ae2 0x15f62be879d0b12 0x14ae29684df0a55 0x1f1a296c5350a95) (w 0x148a3e5c2090a16 0x8342a547cd89fe 0x12da3e7c5750a6a 0x8c42b447d1888e)) (q (w 0x1f5626b836a8fa7 0x1e643cd85770e05 0x134c2ac47d78afa 0x1f6e141835c8fb3) (w 0x15223eec33d06a1 0x1db409b47df8a6a 0x14b23f0c0e501da 0x11143ac47e38aea))) (q (q (w 0x1f9e07281368fcb 0x99a3f4c195026d 0x11742a747eb8342 0x156410f47ed8732) (w 0x1baa3f7c4d5035a 0x14a23f8c50509fe 0x1fd63f887f38a2e 0x15223fbc4690a99)) (q (w 0x1d023fcc4e709ea 0x1b623fdc4ff0a12 0x18823fec50b0a12 0x4a415f85e70c6e) (w 0x200624b81368fff 0x80c105880388ae 0x142c27f86e8900b 0x20260d0825e900f))))) (q (q (q (q (w 0x142c405c2090a95 0x4a42d685e8901b 0x203e29c81368bd3 0x742408c47f0abd) (w 0x51c09b48138366 0x1ca6394800a902b 0x205e34184490cf5 0x149211ac235026d)) (q (w 0x157240cc5130ae2 0x179c094481b8a62 0x207628985268bcf 0x133a40fc3030951) (w 0xdb2410c4710332 0x68408c48238f4a 0x209e2818528904b 0x20a618680390571))) (q (q (w 0x199a415c2890845 0xde4294482d83f6 0x702418c503105f 0x1454417483389b6) (w 0x14d42b2482f8a06 0x178c32285a2906b 0x54c08d4837800e 0x4da41cc479029a)) (q (w 0x74a41dc205041a 0x191430e47e78fce 0x20fe0d981d2907b 0xfb2420c3c506d5) (w 0x11cc20f48438192 0x16ae2d685aa908b 0x16b61a684d70825 0x1072423c1b709f9)))) (q (q (q (w 0x199a424c34d04f2 0x2141a7484b8182 0x213e333884d8742 0x1492428c5050a49) (w 0x13fc29248538a2a 0x215e06383e890ab 0x4da291c3790a45 0xc641f548598a7a)) (q (w 0x217603c868e90b7 0x1a42fc30d07d9 0xfb22d1c5a50b46 0x73a2d2c0c50632) (w 0x40c09b48618366 0x20de41b812890c7 0xafa2f1c5e30251 0x80409b461d8c3a))) (q (q (w 0x13d40f687e690cb 0x15c43ba47e788b6 0x15e43ca48678ee6 0x16143cb48698ae2) (w 0x1a92434c8690f3a 0x9c0e8486b80f2 0x21be0a781d090db 0x2172438c07f0385)) (q (w 0x11d420f485d80fe 0x21d613c835090e7 0x21de06380bb0d21 0x16762cf859d000d) (w 0x1aa22cfc3a1069d 0x1e435448798176 0x21f61d083e890f7 0x97242cc45b10b1)))))) (q (q (q (q (q (w 0x1e4348487f8196 0x220e08286b89103 0x252442c1b703dd 0x14d42b3488780d6) (w 0x222e26a85589113 0x108a446c5150a51 0x8f42b7488f851e 0x224e03d809a9123)) (q (w 0x1b4a2e2c6470b89 0x15ba44ac6c1078a 0xe843d94237846e 0x14f411b4897810a) (w 0x226644b8690846f 0x14a244dc18504a1 0x81c432489d8a0a 0x21960a78212840f))) (q (q (w 0x846108812d0429 0x12d210ac27906bd 0x1dc34d489f88ba 0x1c841a384fc9143) (w 0x228e22d82cf08b2 0xdbc452c4d7085d 0x13d40a381ce914f 0x192454c14d0a92)) (q (w 0x11fc2ac48ab80aa 0x21b64368860915b 0x1e3410348af8366 0xf642b448b18412) (w 0x22d61ff84309167 0x73a45bc37b0a51 0x4b609681b501ee 0x10e245cc303094d)))) (q (q (q (w 0x11fc45a48bb8806 0x22fe19383fa917b 0x72c21248c1876a 0x99c0ce82229187) (w 0xa4c22048c584c2 0x140429448c788fa 0x7440f388648a53 0x66c111486583a6)) (q (w 0x762464c26104ce 0x8ac0ec48cb820e 0x9e420b48cd8a36 0x23462348548919f) (w 0x7540da81711029 0x73a0eac26703a2 0x133240ac4e309f2 0x16ac00348d38662))) (q (q (w 0x23560c982068b57 0x99c1328227040d 0x8d611d8234840f 0x74a46bc331099d) (w 0x159a46cc50f01e6 0x5d40ec48db88fa 0x14d411d856711bb 0x21bc0e948df8a36)) (q (w 0x238623f84b490df 0x10ca471c47d0add 0x237c41d48e587fe 0x21642b348e78366) (w 0x23ae19882b691d3 0x1072476c3b306c1 0x4da477c46b050a 0x2222478c20b0406))))) (q (q (q (q (w 0x159a479c8f102e6 0xdec29548f589ea 0x15a424b885891ef 0x20f430448f98ada) (w 0x23ee140883d857e 0x81e10388d51189 0x23562a384f10849 0x75427a84550a91)) (q (w 0x756104826103a2 0x15ae2b584e90ad9 0xa82254c4570951 0x115c25242a184e6) (w 0x128e22b84a2894b 0xd1a202c2770809 0x9c4148434784ea 0x15b613887a68523))) (q (q (w 0x11da253c457094d 0x115423c447788aa 0x11ee22a847a88f3 0x21823d3c457103d) (w 0x141441f481f8a0a 0x23f628b8850907f 0x23da45cc4571171 0x113423348ff8b22)) (q (w 0x1196226846488cf 0x3fa07ec0d301f9 0x3540d840d381a6 0x6c6136834281ff) (w 0xa6a140c2690501 0x9ac14c429b84d6 0xa76135829c8533 0x9fa070c0d101c1)))) (q (q (q (w 0x113c246427f84d2 0x100622884008687 0x1f3a071c0d101c5 0x141c422448d8a16) (w 0x2116286882a8f9f 0x223a439c50710e5 0x141c46a488f8a1a 0x22a610688a891ab)) (q (w 0x20e23f3c4e10fcd 0x32c464483988aa 0x22f622188bc9193 0x109a479c25b11e5) (w 0x16a4003442781a2 0x16862d080068b53 0x4a2003c5a7000d 0x178409445a78bbe))) (q (q (w 0x4a62f281288bbf 0x3fa2f0c5f501fd 0x186415f40ff8bee 0x17d630d82be8bcb) (w 0xafa2fbc61f057d 0x188c15f46198c42 0x186e31581b0857f 0x6c230fc62d0361)) (q (w 0x18e420041b18c52 0x16fe32385be8803 0x183a2e9c6470ba5 0x191c2d3460f8c8e) (w 0x179632385e48b4f 0x10020d8c6470361 0x19242dd44018c8e 0x168632485a08b77))))))) (q (q (q (q (q (q (w 0x17d22efc6490bbd 0x19142d945f58c92 0x172e32285ca8b67 0x18222ebc6450bad) (w 0x191430946098c8a 0x186e322861a8c27 0x17ba2e6c6410b99 0x190400345ef8c82)) (q (w 0x4a63208128800f 0x16d22fbc6410bed 0x18dc30545b58c6e 0x185631b86148c17) (w 0x18622d4c6370b51 0x181430146198c6e 0x174630285d08c07 0x16da2eec6050bb9))) (q (q (w 0x18142fe45b78c0a 0x16f630285bc8bfb 0x2a2f9c6050be5 0xb1c00546058e42) (w 0x9d613a800a858f 0x2a138c2710015 0x1c7c00546218d66 0x9ce139800a8c47)) (q (w 0x2a13bc2770015 0xb3400542c38586 0x18a635e800a859b 0x2a315c7150015) (w 0x1bc4005462d8e16 0x18e6396800a8c6f 0x2a320c7310015 0x1c3c00546458e4a)))) (q (q (q (w 0x192638c800a8c8f 0x2a339c6730015 0x1b5c00546b38e26 0x195632a800a8d7b) (w 0xb42005c6950015 0x141445740098012 0x35e06b840085a3 0x23ca200c50b1151)) (q (w 0xa2c13a425384a6 0x14241d9836106be 0x1b5e0fd86a88d2b 0x1bc60d781ad106d) (w 0x1c2e19882890571 0x1c3e3c480090e51 0x10f2389c1fb04a1 0x1c6608287158a3a))) (q (q (w 0x152a38fc86503b1 0x1c9623b872182ae 0xd841af82e709e6 0xb9e1d983670a12) (w 0x14f4437821303a1 0x614127421389ea 0x14f607581d286cf 0x1b7a396c50b0366)) (q (w 0x1e5a398c6e70892 0x1e5241bc7750892 0x84a432c7730892 0x11243bd421389c2) (w 0x1c942a348a9888a 0x22be08284388e4b 0x23c4129822f04c9 0x23ce113826484a7))))) (q (q (q (q (w 0x94c13049018322 0x110423e855a84a7 0x73a481c4f10a5e 0x4b609681b5004e) (w 0x11da482c60704fd 0x152c0e782e902a6 0x241e27484ef0a92 0x15342a5814d101d)) (q (w 0x242629a8568901f 0x744013815301ed 0x15342a584f5039e 0x6d409681d09217) (w 0x66c0c88136825b 0x206e1e0881a921b 0x243e1878315057d 0x12ca488c5310ab1))) (q (q (w 0xf04488491388be 0xfb43f684b89223 0x186431e84668fdb 0x245e05a8094922b) (w 0x11da48cc3c107d1 0x14e42a5491b85d2 0x247e02b8062923b 0x24622e1c0070b85)) (q (w 0xedc3ed4919873a 0x248e03685a89243 0xffc492c47f085d 0x24a60048636924f) (w 0xd3a495c5771211 0x1174259492d8732 0x24c61188262925f 0x12ca499c22904b9)))) (q (q (q (w 0x1ed249ac44d089e 0x58c2ad47b58a22 0x9a41a6493782be 0x58c2af493984da) (w 0x15dc3ef493b82be 0x179431d8464927b 0x1794312493f889a 0x119218ec31d0c4b)) (q (w 0x16ac3064465827e 0x1836134801904fe 0x10524a0c23d1211 0x5d441d494388a2) (w 0x170c043494588ae 0x58c0ae88b4810f 0x251e1ff84148b87 0x252617a82f9085d))) (q (q (w 0x204a4a5c2090d51 0x9fa4a6c50b0412 0xb64232494f85aa 0x254e1ff841292a3) (w 0x2556285820910c1 0x10624abc22b04bd 0xea24acc2db05be 0x168c318807100da)) (q (w 0x18fa4adc61d0bee 0x119622684650bd2 0x2576229844f0ab1 0x257e10c85330ab9) (w 0x25862b985770e01 0x2584383858d0f2d 0x1c142c0879c92c7 0x104a4b1c9630f2a)))))) (q (q (q (q (q (w 0x14443a1496585be 0x25a622e854692cf 0xf1c1f582f30ab1 0x250e226894292d7) (w 0x9c24b6c40b09b9 0x24315496f8056 0x25ce16a834c92e3 0x18e24b3c50b12cd)) (q (w 0x1bfc49449758112 0xb5416c85ac9253 0x25de299855a8b5b 0x1f7a4bcc4951069) (w 0x25ee285820d08e2 0x10e2296c5730a59 0x25ea4bec493020e 0x24323497f8ae6))) (q (q (w 0x8a412f49818e9e 0x2616278856e9307 0x15cc4bd82350ad1 0x257c3ff49878a6a) (w 0x160411288f89313 0x64c11288e89317 0x1c3a474c581033a 0xeea4c6c3210652)) (q (w 0x14e42a4498f8592 0x264e249843e9323 0x26561e383c10c31 0x6760ce8193026d) (w 0x2a4bdc97b0449 0x116420249978112 0x11bc1db87b0880b 0x266e02a80629333)))) (q (q (q (w 0x129a465c2391195 0x170c127499d85fe 0x25264a483ea933f 0x10ba4d0c0350535) (w 0x2524179c2f305de 0x19400e80629293 0x26960c082509347 0xd4a4d3c10103b1)) (q (w 0x14aa4d4c27d00fa 0x7402849ab86f2 0x21f200ec06300ca 0xc7c1fc49ad8182) (w 0x161c3e649af87ae 0x20762bd881c8f9b 0x52c01182eb00a1 0xa82011c06100ca))) (q (q (w 0x142c0ea40518602 0x146c444414b8b1e 0xbae2c5854683ab 0x94a4d8c4690a8d) (w 0x23ca129c22b0a36 0x231410188f1033a 0x146424788e8918b 0x26ce23584ce91d3)) (q (w 0x26d636284490d99 0x23c412f84bd1279 0x94a25ec889092e 0x15dc44442538aee) (w 0x23162c688c4936f 0x107a4dcc4470d99 0x5dc46e49bb8806 0x26f6044862891bb))))) (q (q (q (q (w 0x23324dfc5850a49 0x2706083849d11ea 0xd3a4e1c17d0969 0x12142ac49c580fe) (w 0x27260a6825e938f 0x216242ac58910a9 0x8d42b5856911ba 0x17e012805e9397)) (q (w 0x27361ba828906b9 0x273e1ff84430829 0x27461c08387069d 0xd861ae802906c1) (w 0x2ec4e9c0770129 0x275e063809493ab 0x202a4d6c3c51359 0x125c2b5480b8b12))) (q (q (w 0x9a4136835093b3 0x276c042869293b7 0x276e06683f28d27 0x7324eec29f086d) (w 0x123c2b249df81da 0x9ac42049e18a32 0x7ec0e049e384da 0xd8a4f3c08513cb)) (q (w 0x54c07a49e98512 0x27b61ec856a93d7 0x12544f7c3dd0ad5 0x14d4105854893e3) (w 0xd4223ac4750a0e 0x100c42249f380f2 0x23b628488ec93eb 0x92a4fbc37506c1)))) (q (q (q (w 0x33c13049f983f6 0x3640be811493f7 0x27fe28281d093fb 0xfc2500c469083d) (w 0xa2420e4a0387ae 0x27a628689e8940b 0x216a490c5091241 0x141c4d84a07818a)) (q (w 0x28260d084ce9363 0xd7a505c1730989 0x11a44c84a0d8512 0x283e0ac84789323) (w 0xfca508c4030845 0x141c4684a1387ae 0x2856279854691a3 0xdaa50bc15708f1))) (q (q (w 0x133250cc26d04d6 0x287624c8a1b8642 0xfb250fc2ff098d 0xaba414c09b1052) (w 0x12642634a218512 0x9a422284129447 0x13dc20e4a2584de 0x108c4f5841c944f)) (q (w 0xae24f5c4e509ee 0x41408b4a298662 0x14a628b85289457 0x151a516c58b0fed) (w 0x141c29a84690ae6 0x28c628d8890945f 0xef423e8a338a6a 0x28de11e81d8946b)))))))) (q (q (q (q (q (q (q (w 0xdba413c517104d 0x26fa51cc26d04d6 0x14241ae49bf89fe 0x15d43d84a3b8766) (w 0x5f41244a3d8766 0x6ac0e04a3f842e 0x27264e487de9483 0x290e0d9850f03a5)) (q (w 0x24924bcc3d512f1 0x3d2492c26f04d6 0x28e4386415182a2 0x29160768a429473) (w 0x18b2523c045022d 0x129a524c73d0012 0x6d40e74a4b82e6 0x62c3f44a4d81da))) (q (q (w 0x293e28e81d88fd3 0xafa528c33d06dd 0x211a529c2df0702 0xac07a48478a3a) (w 0x10cc0b380fc8057 0x100c38c4a55885e 0x1a04004867294af 0x13b42ba88b294b3)) (q (w 0x230c2a74a5b89e6 0x230e27b84e509e6 0x4da0eac23503a9 0x152c2a3815703ce) (w 0x1e14004864494bb 0x9c00f811094bf 0x1bc637881c094c3 0x10407381970229)))) (q (q (q (w 0x65e1d887da8083 0x5e60bc83090949 0x20723edc3c50f45 0x524530481d86f6) (w 0x149e1bd852694c7 0x269a532c2170495 0x22429e4a67844e 0x14744654a698a22)) (q (w 0x29ae28586b49197 0x29b6075801f022d 0x1ad2537c0b90129 0x1a2c53786b112aa) (w 0x1ac334862101d6 0x1ad60b881128d63 0x29ac0e980eb0c41 0xdb2310c6b10366))) (q (q (w 0x29ae2b786b1877a 0x1ab245dc1071175 0x1f641b646218c42 0xed423b85488d5b) (w 0x3c607888728fb3 0x2222538c4f71089 0x153a539c48f0a32 0xe6453ac45d03e2)) (q (w 0x3241f684b904a2 0x187a53bc1850632 0xddc2954a798bee 0x16562ca88f694f7) (w 0x2932081c1031325 0x26a4c9c50f0402 0x145c4184a7d816e 0x1434144836494ff))))) (q (q (q (q (w 0x1a2e03b868a9503 0x46a50dc4951435 0x6dc0ec4a8381ce 0x34406a81c2950b) (w 0x1492068c6210d5e 0x1ac0e240d58a2e 0x852544c1f1150f 0x125c478421580d6)) (q (w 0x22ae0c688aa9517 0xea2546c3c507d1 0xf1442b4a8f85ae 0xcc41ba83fa90af) (w 0xbbc269884087f7 0x147445d496b92d6 0x146c11589b69177 0xdc446386ac9523))) (q (q (w 0xf1428e81d909f2 0x133c17f84a8918f 0xcb426742ff898e 0x1a2c334432d88de) (w 0x34606886210d5e 0x283a06bc26f01ad 0x12c44a8462185da 0x11d62bb84748cd3)) (q (w 0x1c2a345c57314e5 0x111447246af86ea 0x239622288b48e17 0x26424a8c50d1399) (w 0x141440549918a0e 0x27362268a529017 0x1a52507c50f1499 0x110c493469586ea)))) (q (q (q (w 0x84e29a8212924f 0x241a4a3c445128d 0x113448a490789be 0x261e28d8986922b) (w 0x25ea485c50b1215 0x14744e0497b8b02 0x240e27489029383 0x272a4c7c2c1131d)) (q (w 0x15dc25e49cb8a36 0x10ec275843e897b 0x10fe16b85ac8877 0x255211dc23b1381) (w 0xe7c15f45ad81ca 0x1d449149c18736 0x37c0e1492381a2 0x294e2ba8834949b))) (q (q (w 0x26aa539c92d0a8d 0xcc41fb4a938b0a 0x250628d8940952b 0x25c254bc1731339) (w 0x146c27e49718eda 0x8342a64a998a6a 0xed44b84a9b88e2 0x297447c4a9d875a)) (q (w 0xf4441a849702ae 0x1f8c2a3846f12e2 0x14d43b68979153a 0xcc41ba83f092f3) (w 0x2a7e01880fc953b 0xefc550c33f06d9 0x9fc30385e51547 0x17d431983ce954b)))))) (q (q (q (q (q (w 0x18ce0448272879f 0x2a9e32f80090ca9 0x2aa61c1838707cd 0x59e0ae8167096d) (w 0x23324e3c4d3138d 0x4fc48a4aab820a 0x2692556c4b3096e 0x11843ff49a58186)) (q (w 0x34420b841505ba 0x14c41e48558955f 0x185e30b829c9563 0x3441e483cb0ffd) (w 0x15460d685509567 0xc9619783250011 0xd92197c5751281 0xfa255ac4e309ee))) (q (q (w 0x167255bc3eb05ae 0x344003459d81a2 0x168606885a0800f 0x168a2d5c0d10b55) (w 0x3442d445a381a2 0x179e06885e68b53 0x178a2f4c0d10bd1 0x3442d345e381a2)) (q (w 0x177e06885de8b4f 0x2622094c0d10251 0x3443ff498981a2 0x256e068895a8fff) (w 0x1832043c0d1010d 0x344232460d81a2 0x34606886f088cb 0x2a3c378c5f70c61)))) (q (q (q (w 0x16a42ed80fc951f 0xc740c087fe9573 0x2aee28b89be8303 0x192a55ec403115d) (w 0x51c2644abf808e 0x16742d7415382a6 0x175c07e459d807e 0x2435945af8bc6)) (q (w 0xca42624ac18ebe 0x16ac15f4ac388de 0x25ec404866a958b 0x2b1e10485770d02) (w 0x242424d838d14b1 0xba42bb8519136e 0x824285893d0f96 0x1e7c18a88fa9593))) (q (q (w 0x101c05a83ed069a 0x1ecc23b82630106 0x1a0c252812b02e6 0xdfc33e867f0ce2) (w 0x19e433a833d14b2 0x29641d683af0cce 0x20e17483990412 0x11dc09b89930cd5)) (q (w 0x128412f8681029a 0x24f417485770106 0x1f2c33b82090a16 0x2962041cac9158e) (w 0x20c2b5838d07ba 0x24f43e582e90aee 0x20e11882090a16 0xdfe1988469099d))))) (q (q (q (q (w 0x44a3cfca8b136d 0x1a5a3e5c1190042 0x2a2e03f893d80ee 0x6fc0e08017084d) (w 0x4ac098820e884f 0xf0c1df861c8263 0x2b2611a856e958f 0xa2c1af801f0561)) (q (w 0x2b2e08284408563 0x2b363c281a10d95 0x2b3e1cc854d0f19 0x115422b83310989) (w 0x2b4e28e8abc95a3 0x2812567c455159d 0x116422a8a058a1a 0x1816436860495ab))) (q (q (w 0x1b2a56bc50b0f19 0x184c14e4ad9820a 0x13bc4364adb8c3a 0x111c5664add89be) (w 0x2b7e03f8096959b 0xf2c16c86250635 0x1ab425b8ab1078a 0x1c74225847f11c2)) (q (w 0x2b8622b89ec8c4b 0x762571c06f0c19 0x22f43c24ae58212 0x2b9e03f87dc917b) (w 0x2ba613c873d0e9e 0x1e34575c4571521 0x1dc44581c095db 0x7c445886e50d46)))) (q (q (q (w 0x1154099845b0a92 0xc4c3ff488b8f1a 0x14c40b2845f08c2 0x157c47087d10a66) (w 0x141c4b888b50ab2 0x112c16782cb058a 0xfb2577c47f0e3a 0xe642d24af1818a)) (q (w 0x96c2c7854f1582 0x116c0be8aef1116 0xb2c0cf8aa708aa 0x1e3423f82c5059e) (w 0x1b2c0d08785159a 0x1f4212dcaed0f22 0x5f42c78ac10632 0xb3c165819f154e))) (q (q (w 0x6843c2847f058a 0x222e57687910d96 0x10bc30e80350b45 0x1241c483130862) (w 0x1f4426c81af0096 0x2dc0e080a9014a 0xe6437286a300ee 0x15242a381f11162)) (q (w 0x1154225813308b6 0x762024c78d0e3a 0x25c445a804b81f6 0x12426f84e70a0e) (w 0x8a40be825b1116 0xb3c165819f154e 0x2b343c6847f058a 0x1e4436581a10f0a))))))) (q (q (q (q (q (q (w 0xee2024c68115da 0xb3c162837b06f2 0x16242a3852b014b 0x1e34024878909fe) (w 0x10e2024c45508b6 0x115c22c851d15b2 0x12602487790153 0xdc212dc5ab0c2d)) (q (w 0x147422082cb8526 0x115c22c88ae8627 0x107230bc51d0713 0x26da015c41f0056) (w 0xe641f6488b8a32 0xadc19981a8915f 0x116c1de8890954f 0x304351489188ae))) (q (q (w 0x116c2848546959b 0x1f8420f4ad988aa 0x115409a81330eda 0x7ec351413588b2) (w 0x2b2a576c2490fc3 0x2b2e22c84570a3a 0x1a8a475c8eb154d 0x111c3124aa7817a)) (q (w 0x5f432f81a30f0a 0x93a312c0a90ef2 0x12437f817d154e 0x1a8a553c74f0c4a) (w 0x1bfc3408aef8172 0x1bfc0be82510092 0x221c0e84af38092 0x7c412287e10dca)))) (q (q (q (w 0x1bfc553868115e6 0x2a9e27784df0092 0xd32467c8cf06c9 0x146c3c84af38732) (w 0x141c3c64aa7954e 0x130c25c878495eb 0x1bfa57bc17d061a 0x210a57cc0490fc2)) (q (w 0x68c262865f061a 0x12437f845508ae 0x94406186249087 0x1bfc0be86810fc2) (w 0xf642b746258092 0x85c312879115f7 0x5f4576845708b6 0x942312c0490dfe))) (q (q (w 0x2be657c8aed959a 0x5f43a786250ebe 0x189655380490dfe 0x28fe0248a3f0dfd) (w 0x2a9c51f81b303b1 0x4d251fc6250dca 0x1b9209ac76d0a1e 0x6cc3024aa795ae)) (q (w 0x1b9451f8aa703e2 0x51420a46058c4a 0x5ac3ff46258282 0x14140d988a2947f) (w 0xdec3c448a38a2e 0x1ea43724aa78c0a 0x1d7c06388a39146 0x2a9c39e80490dfe))))) (q (q (q (q (w 0xde434086050f12 0x1e32553c6050f12 0x2a9c3f98ad789fe 0x762302c6050f12) (w 0x15b43724aa789ce 0xa443ee841f00fe 0x116422a82c50e7a 0x15fc262456d84f2)) (q (w 0xcde22a8457066e 0x93a302c6050d95 0x8f44594afd818e 0x85c4f648b38a36) (w 0x13bc0e749ed88ae 0x43408444ef89be 0x1154085841e8213 0x1592086c60508b2))) (q (q (w 0x143408645658a36 0x1c2c14988ea95ff 0x3ec024812f06ea 0x1de430281330212) (w 0x1b2c57f876d0152 0x1b94288886091d7 0x31c12881f10fc2 0x1bfc085817d0d02)) (q (w 0x1d7c30286cb0092 0x42c21047e191d6 0x2bd657a810c91d7 0x15b43404aff8eda) (w 0x42c475828d0e9e 0x115422286cb0eda 0x1f8430280a90ef2 0x1d3c57386809603)))) (q (q (q (w 0x1a8a573c73d04f2 0x12437f817d0e26 0x1b9444381cc9607 0x5f41288b0303e2) (w 0x197c34080c30216 0x22d423f87850346 0x2c0430280fb15fe 0x2a43bc80490dfe)) (q (w 0x2bd4365465f8d96 0x23ac146856c95eb 0x1f8430284550216 0x69419b81a68adb) (w 0x124099812f0ada 0x1d3c340865f0f22 0xcde2bf8ad0834b 0x2b9c014872d0dc9))) (q (q (w 0xccc159878d0522 0xa4c19b81a9034e 0x4bc0d2876d0e16 0x181408480fb058a) (w 0x1f8405487790266 0x1243af865f0f22 0x1e145678842825f 0x11140be84b915ee)) (q (w 0x2a43bc8af50eda 0x1ffa0d2c30d025e 0x1c74225893f0906 0x4bc0be8af8834f) (w 0x4ba148c0490dfe 0xb1602486ff159a 0x18940ed839b034d 0xb14128824f07da)))))) (q (q (q (q (q (w 0xb7413c82b3061a 0x4240be8947082e 0xffc3f0873d0266 0x1c2c14988b505ee) (w 0x12437f812f088a 0x2a43bc8af50eda 0xaca0d3c60501f6 0x42413c8411034a)) (q (w 0x1db438582930266 0x3ec054877915ea 0x1f743a741098c0a 0x69c3f0873d0212) (w 0xa4437281cd00d6 0x2bb2084c6050216 0x4bc0be810903e2 0x42636580490dfe))) (q (q (w 0x20fc27e8357068d 0x116c28b87f30366 0x14140858459059e 0x42e30281090f12) (w 0x3540848ad70f11 0x1b92097c1090f12 0xcf4340810b138a 0x7c4128410b8e9e)) (q (w 0xe643c6854f0267 0x5f422a845b0216 0x4bc08487890a42 0x1a0402486ff018e) (w 0x1241bc873c8093 0x1e42024c1090f12 0x1d7c40e8591117a 0x1484086876d0092)))) (q (q (q (w 0x1e2407d80a90ef2 0x12609786050212 0x12408487f30f11 0x1b2c084878915ae) (w 0x13fc05285468093 0x14ac22a845b0f1a 0x2942c4878c814b 0x42e00d8aa48213)) (q (w 0x145c41888a30e79 0x42437f8681018e 0x1e3405285870ebe 0x4262d485da814b) (w 0x1ffa086c0d90389 0x131a097c46108be 0x1e14024845508ae 0x69e1148264834b))) (q (q (w 0x1e32148c02701e9 0x6943c286ff0b1a 0xfac1e2874e834b 0x115422b84c9061a) (w 0x31c2b987910092 0x1e143c6858b0ebe 0x115c3c281a5098e 0x696340804908aa)) (q (w 0x12e2162c21912ed 0xdaa167c45f087e 0x243a19bc2ef138e 0x8f457d439b8bd2) (w 0x10fe28d845708b6 0x2b2a290c6170ef1 0x15b61b587790526 0x1482302c1fd0d45))))) (q (q (q (q (w 0x15d44f64617888e 0x1e9423f856c8cbf 0x15b636581a50abe 0x10fe2b6843f0f21) (w 0x119a2b6c3b315b1 0x185c3c4478585b2 0x185e36581a5014a 0x14843f0c47f0d59)) (q (w 0x1e44290c6cb034a 0x1d3c3c6843f0cbe 0x14843a7443f8ebe 0x197e13c87dc8a43) (w 0x104a40ec7a30e9d 0x112c4a383ff0216 0x1db405287890e3a 0x7c412884b115aa))) (q (q (w 0x207439e85090a9e 0x2adc22a845b0e9e 0xfac18783e90732 0x10fc0d28681018e) (w 0x1bfc1c487790217 0x14843c8851b136e 0x185c10b86cb08ae 0x2bac3c843898f1a)) (q (w 0x1de408586ff1022 0x6941c4878d0152 0x1e435140a98c2e 0x1bfc2c782648217) (w 0x1a0402480b50172 0x17dc31883a7012a 0x1c7422583cb0792 0x1a043af878d0152)))) (q (q (q (w 0x15d4570404985b6 0x1d7c08580490f22 0x2aca024c6810f1a 0x93c30281f502fe) (w 0xe9c37f80b90496 0xf2c2fb86310452 0x694340871d0896 0x15921c4c2170152)) (q (w 0x10fe22b845b0aea 0x1ecc16d83890091 0xf24340810b0fba 0x1e343af843f0f22) (w 0x92a024c0a9077a 0xdd41f9410b95de 0x2d412384b7061a 0xecc05483bd034a))) (q (q (w 0x91e2b6858f0dfe 0x2541c4c06b0d29 0x1e443408557048e 0x42c05483bd087e) (w 0x153c2c781f10dfe 0x1cf41d985090ada 0x1e3422a845b0092 0x1263a786810ebe)) (q (w 0xf143c8851b1121 0x12602480a90e9e 0x2b5420e8ae90dc9 0x11243b681350a0e) (w 0x116422a878d0092 0x69434080a50f12 0xb5c25c40498d96 0x86c10c85e6814b))))))))) (q (q (q (q (q (q (q (q (w 0x42e2ee80fc8153 0x22b409ac4d10861 0x5ac21841a588fe 0x136c426424782ca) (w 0xbc425b42d793ce 0x30c1b3443f85f2 0x112e0fe80a886cf 0x252197c3d9065d)) (q (w 0x115e05c845580f2 0xdba22cc66b0d1a 0xd3222dc5ab052e 0x1372290c27b12ca) (w 0x159622981270bc2 0x1dd4285851b12f1 0x13722b6c7590ee6 0x30c01f4385870a))) (q (q (w 0x17dc31883a68bc3 0x19418282a08c0b 0xcc41be40658566 0x25a182c2b50566) (w 0xa4c18286178072 0x1a0611e868a8c63 0x1a322b2c4510ac9 0x82434846a380f2)) (q (w 0x1bdc19787068d97 0x2554013808c8dcb 0xbd42f246ff929a 0x27441d38a510c5e) (w 0xcf41a7835105b6 0xd3c1f18094874f 0xf2c372462f867a 0x8242c7890a8e3b)))) (q (q (q (w 0xe6431786c30da2 0x1ae4203833d069e 0x116635187a308b2 0x23ea39ec0b90d19) (w 0xdbc04b82f5002a 0x1d7e3d189d10e9f 0xb6c36486bb08b2 0x116619e834f06a2)) (q (w 0xd3c1a882db0ebd 0x25cc1f6475f867a 0x116635184588edb 0x1bac36e832f0dd9) (w 0x7fc09485f88ef3 0x3fe2d480fe8253 0x7122fcc0c707d9 0x1b423c4c1f901ba))) (q (q (w 0x1e46369878d865e 0x25c04a80330bc1 0x1e422f0c5b706de 0x9f42f082bf0796) (w 0xd4416d86c90d76 0x2744361833d069e 0x1adc03f86b90f46 0x1b2435d875f08b2)) (q (w 0x1e4622c86b700fe 0xcc01f80b7074d 0x16dc1b78097012a 0xd3c16d83cb057e) (w 0x1fc1a8827d13a2 0x24ac36845b7867a 0x16dc369851b0456 0x116435b86c90d76))))) (q (q (q (q (w 0x1d7c3c887a3077a 0x1adc03f86c90d76 0x2134346479188b2 0x116435b8791067a) (w 0x1e4619882ae88b3 0x2076104858f04cd 0x1a22421c3a10ccd 0x20e33686870106)) (q (w 0x2246229845109b9 0x228e29981db0ab9 0x22f63ac832f0ee9 0x8d20eac04903a9) (w 0x11a421042358092 0x1bac51786e6927f 0x1d824b2c6ed0dbe 0x25024b9c5750ae6))) (q (q (w 0x43446a49798ae6 0x7c408649b783e2 0x11a44db87f6938f 0x20d40f38800936f) (w 0x10740a784eb11f2 0x23442348507127e 0x1bda400c0490a6a 0x29247cc58b0b1a)) (q (w 0x1d9a052c60505be 0x940a849d19282 0x10fc1c080a4804b 0x146c115892a814b) (w 0x10fe2c7876682a3 0x24ae2bb85750ded 0x10fe495843f0e0d 0x1b72495c51b0fa5)))) (q (q (q (w 0x27b63b286f712aa 0xf2c3b2843f13a1 0x24aa4e8c3bd0786 0x24ae37686d50a6a) (w 0x1072552c4f10839 0x15dc4954acb89d6 0x294a495c6ed0daa 0x1072529c519093a)) (q (w 0x1241124acd8806 0x4de0248136844b 0x81a111c0490445 0x12446442078092) (w 0x23c602488f09193 0x239a41dc0491075 0x12400448e78092 0x203e024880e8013))) (q (q (w 0x261a486c0491219 0x1244c549878092 0x12f602484bc9317 0x25ea0cec0490339) (w 0x124474497b8092 0x231602488c491d3 0x272a129c04904a5 0x12452e49cb8092)) (q (w 0x1fa602487e894bb 0x2b22192c0490649 0x1244314ac98092 0x126024879e90c7) (w 0x81a3cfc0cf0cf1 0x2435e42078b2e 0x2b4646e8ac8959f 0x1a22495c92b0dd5)))))) (q (q (q (q (q (w 0x237441d4ad5865e 0x2b5e43781d11592 0x123428d82350ad1 0x1a1c246c5750a6a) (w 0x2b6633686790d12 0x19aa570c0090c91 0x116c15f445988b2 0xd3449c807104f6)) (q (w 0x26a619e89a9069e 0x1c143bf81b31555 0x1a1c1df83c31352 0x69a4d4c79d08b2) (w 0x1e435541a78342 0x1fa2573c7b31557 0x160c13282610402 0x19e43cf8ae98462))) (q (q (w 0xd3a575c66f0d12 0x2bac43dc33d10f6 0xdba4d4c4591352 0x2143334aeb8526) (w 0xd3c03f86ea95db 0x26a64d4833d0d0e 0x252a435c86b0d05 0x1dcc34389df00f2)) (q (w 0xcf41a7845900d6 0x33c34d494b9352 0x19e403c869a9353 0x2aae555868893bf) (w 0x19b2577c1011161 0x2bde42e8af595da 0x252c42e894b15e9 0x11b4210494b8f66)))) (q (q (q (w 0x252c3824af581d2 0x2bb24a5c3bd02a2 0x8a44fd4aed80fe 0x252c573868893f7) (w 0x25ee4bd88089297 0x25ea573c0090c51 0x1f624bdc2090aee 0x1fa440789930a72)) (q (w 0x20743f5818b0802 0x1fa23ecc50b0412 0x98613382610442 0x80c47887e911e5) (w 0x19ba40ec26104cf 0x252c3d988f39102 0x142c47388129297 0x6dc05581ee95f3))) (q (q (w 0xcc1b74afb826e 0x31c03880990b56 0xb5415f4aff867a 0x6449c85f915fe) (w 0xb563d9833d069a 0x179a2fcc0090c71 0x1b7249cc1f303f2 0x1a1a57fc67900fe)) (q (w 0xefc16a487b90f6 0x1ac56b42d58786 0x1a2429a851b0f66 0x272a56bc1b30a16) (w 0x21bc34d86ab0aea 0xb541a7806b00f2 0xef419e81b315ae 0xb5643d850b1296))))) (q (q (q (q (w 0x2b4243dc3ff082d 0x20024a5c5350a36 0x1fc37348018ae6 0x1fc33d4ad18d06) (w 0x11f42b54ad78dbe 0x2c0e57b87b29603 0x18bc33342d585aa 0x21bc4a5883a960b)) (q (w 0x252e28581b31026 0x1aa44a5806b1609 0x2c1616a83a1077a 0x2842583c1a30231) (w 0x10d43ad4b0981da 0xbe40ec80fb020a 0x146c1e7823d05ea 0xe0434d83a50e22))) (q (q (w 0x2c1436181b305aa 0x10d611a89a685f3 0x1f8a246c48d0da1 0x1aa4285857511ce) (w 0x2ba453787049617 0x2c2c03c832f122e 0x2c1417c848d15b2 0xbe61de82d50732)) (q (w 0xb54246c3a10d1d 0xec04c4ad985f2 0xbe456c877895d3 0x63c0cc813685f3) (w 0x2aba582c11515b3 0x10240bf81c3035a 0x2ab425984b70822 0x15cc23e866f0d06)))) (q (q (q (w 0x250411e856f0aee 0xd4431786870a6a 0x1a4c1e183bd067a 0xf841cf8af70a36) (w 0xbe40dc82d50702 0x102638883a6873f 0x1c441e78a6f13a1 0x2bfc1a882db0812)) (q (w 0xe0419e839f0cf2 0xe7e17c81b905aa 0xf7c17c807f074d 0x2b5434343a7873e) (w 0x102434983a68813 0xdba1d3c39f05f2 0xcf434983cf05ea 0xbe41cf83df0702))) (q (q (w 0xb5616a83a7074a 0xbe636881510d71 0x143c1cfc0ed10c1 0x8e41198136874b) (w 0xd2437f86ec8467 0x99a1d3c7070f3a 0xf3e4fd8267819e 0x1fc3178767087e)) (q (w 0x1e743698707074e 0x1aaa1d3c2d50d12 0xb5434483a708ae 0x20e041866e85ab) (w 0x2bea16ac2d50f45 0x8ac12f818b032a 0x133c0b9883a874f 0x11bc1948ac30a92))))))) (q (q (q (q (q (q (w 0xf7449444098a16 0x125c265462f87b6 0xb8c102883b15b2 0x14d423785470a92) (w 0x2400549d18a16 0xf6c1ee8ac093f7 0x7e406e81be9587 0x123c0cc84c695ab)) (q (w 0x2bee3ed82d48333 0x293a585c7190c91 0x52c3544b0d820a 0x52a587c9a90d36) (w 0x1e433c86870f3e 0x23ce479806b161e 0x1f62587c94d0f7d 0x19e434387d98b1e))) (q (q (w 0x25364a687649623 0x734075814b0c71 0x137c29e86388297 0x89c08081b303b2) (w 0x25340a582091162 0xd2437f414b961e 0x3ac359453d8f7e 0x2b74025494d93da)) (q (w 0x2b6c23f808d11ca 0x2dc049836f0076 0x67c33182cf014a 0x8a449987b302fa) (w 0x81c39587730f2a 0xf2419e83490fb2 0x6cc58882d50796 0x298431c404b874a)))) (q (q (q (w 0x80445887e90202 0x14f44a687d90096 0x116457d88f30296 0x29639686368097) (w 0x6cc1a4886d0119 0x806536808c8297 0xd240a5883b0202 0x12c38280a50a16)) (q (w 0x163c1e7404b88b2 0x1b7436a86eb014b 0x1e8c57d84590096 0x52e4d6868c8097) (w 0xcf41a5827d0bc1 0x9dc58542078e9e 0x14f638c869e859f 0x1786343872d0ce5))) (q (q (w 0xb3a479c72d0d51 0x23cc038833d08b6 0xffc29e42cf80f2 0xb3c15f852107fa) (w 0x178403c869d00fa 0xb541e583c9067a 0xb3e522829304d6 0x1ecc16d8207057d)) (q (w 0x9ac1e583c906a2 0x81e19e82d506de 0x178410382cf08b1 0x1164025833d06de) (w 0x239423f8682859f 0x56c08080fd160a 0x7c43682051076 0x6cc14e808d01d6))))) (q (q (q (q (w 0x414100429d8a16 0x176c14e88fa8403 0x9a42fa86110c32 0xd24006808c853b) (w 0x80414b867c8a43 0xdbc1e583c9053a 0x1a1c290833d0692 0xf143028a6f05aa)) (q (w 0xf2c1e487b305b6 0xcf4035835104d2 0x116402582cf05aa 0xa76243855a8403) (w 0xd42100c2010f45 0x2af2167c33d15ee 0x148628e8a571172 0x19b4103820115ed))) (q (q (w 0x12e3d182010096 0xb3a100c143037d 0x19ba103c04b0372 0x1c12167c687014a) (w 0x9222edc5970b16 0x1e240548ab3126e 0x184624384b48bc3 0x6b400d85e10501)) (q (w 0x7ec4f381c509aa 0x181c30c834b0096 0xf241e582db0bca 0x1d7a00dc26905aa) (w 0xd2c1e2804b0b6e 0x19e2140c26905aa 0x181400d8281059e 0xf2c1e483c505b6)))) (q (q (q (w 0x2c0c103826905aa 0x1e8c22c804b0372 0x12e46286a48037 0x26c423485071549) (w 0xa0605b8652840f 0x1e543df85db034d 0x17fc10e42cf87be 0x3e408942d58bbe)) (q (w 0x163412f434b8f96 0x18722edc1a10b6f 0x188a2f0c0fd0bae 0x1c6c09380ff001a) (w 0x25405c86a081ff 0x295c3bb412780e2 0x250c14982970ed6 0x173400080e106de))) (q (q (w 0x1b24090856501fe 0x29409386fc81ff 0x1d7433f80ff0f16 0xcf426e8559078a) (w 0x1b24228844f08a6 0x10c43bb40ff8036 0x114422780fb020a 0x146c3648a370243)) (q (w 0x1b8c0d980ff0f1e 0x21435040ff8036 0x422093c01b01fe 0xa5c04b8a9f002a) (w 0x293c3bb842f0862 0xcbc3c7855b042e 0x113c09284530cfe 0x1b24090871b08a2)))))) (q (q (q (q (q (w 0x1e3c28d8a368213 0x4243ae4125878a 0x6bc0938351024a 0x6ac36481210f16) (w 0x3fc228845309ba 0x6e3d1801b067a 0x10e207fc1b30e3d 0x1e434241099172)) (q (w 0x141445b41258d4e 0x6c57b81250a2e 0x22da093c3c513be 0xb2425245658a2e) (w 0x101427e856f068e 0x3fc2bc88dd020a 0x252c11a89cb1592 0x14144378aab0426))) (q (q (w 0x6cc52281250a2e 0x904035801b0692 0x3fe0938af7077a 0x762093c0b510f9) (w 0x8e641d81010472 0x13f207fc0ff0f45 0x18da164c40504ea 0x6cc11981d915de)) (q (w 0x20fc0e8886f01d6 0x49428b85050af3 0x173657b81b300d6 0x1732350ca671161) (w 0x181207fc01b01fe 0x1cb43cc45cd85b6 0x29b2302c01b0e52 0x1ca4436883b0202)))) (q (q (q (w 0x6c3cc87b90366 0x21bc11946058c0a 0x1c6e30285050366 0x40408287e70591) (w 0x3ac38d81d90593 0x6cc522883f03a2 0x1c6e30285050a2e 0x75e0eb8a630465)) (q (w 0x1aa44d688b70ec9 0x75c0ec81011076 0xd2438d808d05a2 0x181428285170366) (w 0x76411a86408e37 0x20fc07581b310de 0x145c16485170a0a 0x6cc28281d1148a))) (q (q (w 0x232164c83f01d6 0x39411a471f83ae 0xb4440f86410e5b 0x145c0d981d90e3e) (w 0x1ece1a4808c8e3f 0x1aa445b859f0ec9 0x141428b833d1076 0x3fc164871f0202)) (q (w 0x1c7e1a486050e36 0x1c7c3d9c2d10f65 0xb26302871b0592 0x1c0c1a486ff0f31) (w 0x6cc2bc46058036 0x1c122bcc5050a2e 0x75c0ec81011076 0xd242bc808d05a2))))) (q (q (q (q (w 0x75e30285170366 0x21bc4588223134d 0x141428b81b313fe 0x1a860d986a08af3) (w 0x145c0eb85790f66 0x291a0ebc2c90c0a 0x1fc437442c981ce 0x167c36e45798036)) (q (w 0x1a3c28b833d116e 0x75c2bc801b0dd2 0x219c47e40ff81fe 0x15e615082b283af) (w 0x6a423c82c10656 0x46c475883b0292 0x1140148101020a 0x21a4255808d14da))) (q (q (w 0x291407683a511fa 0x3a443941a983ae 0xcae0238b0683af 0x132a1ebc3d70e1d) (w 0x20ec2a2818f0932 0x12661d086a688f3 0x1c0c3b187c90fb1 0x2d424c83e88c0b)) (q (w 0x16343cd87eb078a 0x1f4a24cc20912f6 0x1e6c3eb8535120e 0x12643d183bd078a) (w 0x18143818209080e 0x162c4d844998f32 0x1bfe43981368c0b 0x1bfa1b9c29306e5)))) (q (q (q (w 0x5bc41d8a0f102a 0x2b1a37fc1170236 0x3b437f471b8b46 0x1c7e4d686668dff) (w 0x144e289857110a1 0x7340da80e5026d 0x2e434d41b583a2 0x202c27485248f67)) (q (w 0xe8434885050b12 0xa1450b47b98732 0x13ac2778423083e 0x3b428288b711fe) (w 0x1f4e2c388f689df 0x1a3a3ecc4ff1031 0xc8c23c47e7935a 0x11ac142842088f3))) (q (q (w 0x6ee0dd84168fe3 0x1842405c01b0f31 0x232c084481582fe 0x207e08288198e32) (w 0xad415c82fb0541 0x1141a8827905f7 0x138c273881f0c72 0x15ec2c8833d116e)) (q (w 0x1a1c03f837b0a2e 0x108240fc0ff1016 0x108a428c0ef051a 0x1aa2433c4df09d6) (w 0x3fc434c33d109a 0x1a1240fc81f0eca 0xaac210487d938a 0x1fa412b8a848557)))))))) (q (q (q (q (q (q (q (w 0xcf442686a684af 0x202c40f88f69163 0x207e1de87a29017 0x462465c0dd0ffd) (w 0x23760828719054e 0x3fc40588690ec9 0xa5c14a8ac49017 0x27c2e285c890d3)) (q (w 0x171600d8684813f 0x7040e181f901c5 0x23de2d480a891e7 0x280247dc32f0ec5) (w 0x1816283860509e2 0x3fa47ec8210465 0x6c35380b90f52 0x29bc35347a98b8a))) (q (q (w 0x1c0c052880a9297 0xe5a3d4c01b0f52 0x4a24a6c54b09ca 0x1d8a0a0c1db0282) (w 0x97a3d4c01b0f52 0x6844bdc4710446 0x207429a83a6934f 0x1ea42cf86a6874f)) (q (w 0x6c19e85c500fe 0x17341a8459f81fe 0xf241e58711067a 0x15c43b381b915fe) (w 0x3fc405859f0b0e 0x6e457f833d069e 0x167c405858701fe 0x1736023811a8b8b)))) (q (q (q (w 0x2bfc33c8a6f0b89 0x161c3de80ff0372 0x17163d1859f1016 0x167c2c4866f0e3e) (w 0x202c2b886891016 0x1fc4eb47a98b3e 0x3fc2e287a90f7b 0x19602380648f53)) (q (w 0x162407f88990b89 0x17162cf87a91016 0x1d823d4c4ff01a9 0x13fc55d8517116e) (w 0x202c3d4859e916f 0xa5c45345c58b8a 0x27160c185ae9017 0x1aaa427c33d109d))) (q (q (w 0x33c13049cb8fb2 0x11d623a822484c3 0x14d42b383071211 0x1c9429b892893cf) (w 0x27fe248843a93db 0x19ba507c4710449 0x215444c4a1790aa 0x1ee443b83e8946f)) (q (w 0x285c51b86d5078a 0x15f43d447b990aa 0x1eec292457d8f72 0x15222bec4ff0afa) (w 0x145c2be47b992f6 0x1eee24884cc8afb 0x15f400d859f0d9d 0x1a2c50784c690ab))))) (q (q (q (q (w 0x108a345c8e9091e 0x1a12474c28d01e6 0xf3c33c497b8afa 0xf3e3358667112e) (w 0x25be20f896f0839 0x283e26683310d85 0x108a500c5071401 0x1f74086c279021a)) (q (w 0x285e0db8a4e8847 0x25ba51bc7e90231 0x11a428388d109e2 0x222e24e888a92df) (w 0x29863b084490eb1 0x2a32531c49d0871 0xeb440648439086 0x124c09b8a590a72))) (q (q (w 0xcb446988210922 0x2d442186790662 0xf3c33681a10fd6 0x218c08947eb8cd6) (w 0x264c07681d70fd2 0x19b440b88438806 0x19ac1e7897b0fd6 0x82433647eb90aa)) (q (w 0x20c33e83cf0fd6 0x1f6c3614083879e 0x15dc369858f079f 0x3bc50847eb8106) (w 0x213c336428d851a 0x210c041858f0cf2 0x20c2c6897b102e 0x20e33e88550fd6)))) (q (q (q (w 0x1d8a3f5c1730949 0x21562c7884f9162 0x25bc33d49938dd2 0x16343414a118d06) (w 0x6c22384451422 0x1d8a508c08312f6 0x19e2536c58f109a 0x1fa423488d7112e)) (q (w 0x19ac341867b0cce 0x1b141bf86c2953f 0x28441018a9e9567 0x25ec00d8445088e) (w 0x2844104866d0106 0x1b9c4268760953f 0x2a7c2c6858f0d4a 0x8244bd801b088e))) (q (q (w 0x20e041833d1422 0x23441cc84f11091 0x212628384690fee 0x10f24bdc1731175) (w 0x1f2440e41098212 0x1b3c458c57d1162 0x88c5274a118afa 0x2a7e0d981050b5a)) (q (w 0x1df450886e90d9e 0x8944454a118afa 0x1dc2445c8f10416 0x215437488430932) (w 0x1df4508857d0d9e 0x16b411144998afa 0x21560d0825f0b5b 0xe7c3b884430f26)))))) (q (q (q (q (q (w 0x167c45888070dd2 0x264c403c57d0d9e 0x1dc2458c57d0932 0x1b3c2cf839f0886) (w 0x16343c988b10a16 0xe7e2be8499100e 0x8243748267109d 0x245c40e42678afa)) (q (w 0xe7c13386ce8933 0x1a9c3748a6d0afa 0x15f419e839f0412 0x6742498a0e84cf) (w 0x167e19e892c873f 0x1d82403c1a11305 0x18a2130c6cd04c2 0x1b14363840311d2))) (q (q (w 0x1114363484f8a16 0x245e4b787749163 0x1e024c9c3a70f2d 0xfda421c8371086) (w 0x1b0c19880cf125a 0x283e1e283bd067a 0x28463d1885d100e 0x284442a86a3141d)) (q (w 0x1e8c1e282610f46 0x25ec496880e84c3 0x141c067822904c6 0x203e36286c70d86) (w 0x203a42ac0a50eb1 0xf1419e885d0932 0x6c22484470f46 0xe9442a480f84c2)))) (q (q (q (w 0x111c224880f109e 0x1e8c1e2801b04c2 0xef417c86d284c3 0x20c13382610f46) (w 0x11244038992901f 0x20c13382610036 0x62c2904807901e 0xe9c41b878104be)) (q (w 0x245c3cb48559012 0x14843ba4917874e 0x21541d382270f02 0x201c48b84ab088e) (w 0x20c13382610036 0x111c4214227901e 0x21341cf42618f2e 0x1adc34689b50d8e))) (q (q (w 0xd2a1cfc445080e 0xe7c3f4834b8202 0xe7e00d833d080e 0x4323f4c19d1565) (w 0x1b1c3ee810d8806 0x21343f486cd088e 0x1adc362868d0a0e 0x81a3f4c01b067a)) (q (w 0xcf43ee8279125a 0xe7c24c87e8900f 0x80c10581f111e2 0x99c113820910ba) (w 0x41446342278106 0x22a43b0839f8452 0x295a3f4c01b0892 0x1b84407c28d04e6))))) (q (q (q (q (w 0x2b5c421c4470a0e 0x1d3a42ac07f15a2 0x1e8c1e283c90eba 0x1a4c3ee834f05b6) (w 0x210c373474f867a 0x6c42a874f0e62 0x20c1e787e9079e 0x89c2c7858d04ce)) (q (w 0x22a454f89b4879f 0x1634133801b080e 0x213a3a7c3cf044e 0x1da23f4c6cd088e) (w 0x2a7c3b4c76f088e 0xf3c3a787e9074a 0x89c2c682670036 0x1dbe03f875e8e9f))) (q (q (w 0x1cbc22482610dda 0x20c4b186d30f1e 0x15dc2c682670036 0x8243a74083844e) (w 0x672041c083079e 0x20c33742279322 0x99e14f89fe84c3 0xf3e1d683b51251)) (q (w 0x2ac49485371299 0xf3c2a68a9508de 0x1bdc3d183bd04ce 0x111437d88830fb6) (w 0x20c2be87030036 0x1d3c40386f88e9f 0x20c36a826100fe 0x1bec283880e8e9f)))) (q (q (q (w 0x1c0422484470df2 0x6c35c874f101f 0x1d3e041857d0e06 0x7ac23783971251) (w 0x138c27b81370a8e 0xef438c810309e2 0x20841b787a30526 0x1f6c37b8331079e)) (q (w 0x1bec441851d04ce 0xcf422484450e02 0x15f4381801b0d72 0x1bea133c0830e9e) (w 0x1c0422387dd021a 0x141c130807f100e 0x6c36a82670df2 0x7c4041857d0e06))) (q (q (w 0x11c40cc410d8e9e 0x1bec0ccc48f03aa 0x43438386b9088a 0x20c2be87030036) (w 0x141c2348a7284cf 0x98403f82670df2 0x1c1c29a86d5067a 0x298a086c083021a)) (q (w 0x98628c813710c6 0x203a133c28d0c6d 0x1c0c00d86b9021a 0x1eea086c57d0106) (w 0x11bc267428d8642 0x2b6414689290652 0x152a146c5370a72 0x142c33788810b3e))))))) (q (q (q (q (q (q (w 0x1ae422286fb051a 0x15f4381801b021a 0x1f6c37b43cf8106 0x20ec249818f11a6) (w 0x1bec35c810d079e 0x15f4381801b088a 0x18bc4f043cf8106 0xa3420483cf0e0e)) (q (w 0x6c22286b90df6 0x4342be80830e06 0x25141548b04851b 0x8140c784c7099e) (w 0x107c27888d11076 0x11a435c80ed127e 0x142c041828d0df2 0x127c21c428d821a))) (q (q (w 0x14e4494813710c6 0x152a154c4e90a6e 0x142c584827915e6 0x3b43e788730552) (w 0x27cc36542a98806 0x2c2413c866f0552 0x111c35c86f90df6 0x142c14687010892)) (q (w 0x1c0c00d833d021a 0x23e2086c57d0106 0x1c04146c9630fb6 0x15f4381801b0892) (w 0x1b52154c083021a 0x20c08688f91132 0x111c13386fa879f 0x141c1e787010d72)))) (q (q (q (w 0x1c0c00d82a90df2 0xa32133c57d0106 0xe92146c10d0956 0x3b4201841f0a82) (w 0x112422386f90df6 0x142c35c828d0e02 0x1c0c00d810d04ce 0x4da041c57d0106)) (q (w 0x25f42a6810d88e2 0x99e2a584f10a72 0x131a146c49113b9 0x22220b7c17502de) (w 0xef44a04175894a 0xf3e1e98ae68553 0x29ca20fc31f1405 0x2b0c4a0449188e6))) (q (q (w 0x15f61ed8ae689d3 0x20a2cfc9d70105 0xb6448a474f8296 0x1d3e3a786c28f77) (w 0x1ffa308c45d0c21 0xb9439247cf835a 0x5d64f38174900f 0x83a407c39914b9)) (q (w 0x201c2a3484383ce 0x213e0bf8938900f 0xd1a24ec49d1175 0x6dc42381ef072a) (w 0xe560d98a68868f 0x149a196c58b0659 0x143c47445278a02 0xdfe2c5837e90ab))))) (q (q (q (q (w 0x2382232c13f08c9 0x146c564485d888e 0x96e135825a90c7 0x274238ec3c30e39) (w 0x1f4c27748738ae6 0x1a2e2c0868a89df 0xb3a274c32f09d1 0x113409742cf8482)) (q (w 0x21a61358868825f 0xe9a440c58d134d 0x162c23c43a78aee 0xcde178833688f3) (w 0x29ea441c943155d 0x1f6436948998b0e 0x24245298a5c9177 0x234e1bd87cc918f))) (q (q (w 0x26b434f48e18eb6 0xeb41f848e98eb6 0x52c361491787a6 0x20c28b88d30297) (w 0x1eec25b48bb9176 0x1d9c42689ca8f77 0xcf43ec86ed0fa6 0x153429c810c909b)) (q (w 0x127c525410d8a96 0x293c0db87ab026e 0x291c3e580e70466 0x1aca24fc1050d66) (w 0x196c023811b01de 0x7ec128817d030a 0x110c3ac869b0172 0x22dc2e2849f0eb6)))) (q (q (q (w 0x154c2cf875d1576 0x161c06a454d8106 0x31c24683e88b0f 0x1f4c2a686dd078a) (w 0x1c7c041448d8106 0x1f143f9454d891a 0x13fc246854d0b3f 0x28aa246c84d1176)) (q (w 0x24c01c823301ca 0x110c3c0810503b2 0x6a428b81b3018e 0x2aec3b380ff0f2e) (w 0x144c0dc82410692 0xaaa049c0830fa6 0xe9437f80ed0a82 0x110c24f88e08353))) (q (q (w 0x22dc07f81a90eb2 0x35455d85170fe6 0x6e427f80930fb6 0x1a22049c7d30a26) (w 0x24c2cf85130e3e 0x22ec246808309fe 0x1a144a580828127 0xf4c1eb40938126)) (q (w 0x3fe575871881ab 0x13c42a741a9867a 0x9e4552854e8557 0x2e435343d78732) (w 0xd1a24fc685091b 0x20ec11981370a72 0x5160a284b4868f 0x144e06080c70ccd)))))) (q (q (q (q (q (w 0x2642a6c0390565 0x142c102812c8b3f 0x24c351866a840b 0x5c41c6856a8d47) (w 0x11a420484c70772 0x234441d84971362 0x1a7a1dcc5730a6a 0x24a204c6e1010a)) (q (w 0x6cc11c44c795ee 0x1ac27f85171026 0x8e635184c70126 0x131e33e80790d3d) (w 0x24a0dac83b0369 0x1b12049c239024a 0xf5c1a741259162 0x294211cc33d0fba))) (q (q (w 0x124c21d83d78526 0xf141b646a3820e 0x1f1648b89708e3f 0xcc441d84970989) (w 0x14d42b983b911a2 0x7ec21143b988d2 0xfd2211c68d010a 0x284a1e9c3ad07a6)) (q (w 0x207c4f0484d863e 0x6c09285350ae6 0x7ec346481f8126 0x1fc3ee840f038a) (w 0x6c35b866b0d8a 0x133a458c0930106 0x1a8c09b84710802 0x162c09288b1040a)))) (q (q (q (w 0x207c369874f0662 0x2002102c0930036 0xe641a682790d62 0x81419e86d3145e) (w 0x52e041814b069b 0x100c4dd814f0055 0x2d40f580b28057 0x94409b8307042e)) (q (w 0x5cc25483090492 0xdfc262817d0292 0x11a4283802b0662 0xae0f885530b16) (w 0x20ec1988a0b06fd 0x162c1a688490056 0xcf410284690296 0x108c041402b8106))) (q (q (w 0x1b1c4da84030a0e 0x24c015801b1372 0xf5c21e40b38d6e 0xd1c201851d020e) (w 0x2cc07885070692 0x26d44dc86c70806 0xae049801b0056 0x1e02059c5730331)) (q (w 0x1b82078c775088a 0x1d6a0a5c6df088a 0x18c452841998fca 0xd2403f87dd04f2) (w 0x2bdc32f41eb8a3e 0x9dc1498045060a 0x147c1a481a914a2 0x19f20d4c0930056))))) (q (q (q (q (w 0x6a40a5844503d6 0x19ea0f5c0930036 0x7ac3b58ad70ebe 0x6c0d4814b0d26) (w 0x1ef404141a98126 0x12420f5c8970cce 0x14d42b984e913be 0x141c19e81eb0ece)) (q (w 0x2bdc04a41eb8352 0x217c26742058cda 0x1a3c060825102fa 0x15cc3ef839903e2) (w 0x7ac37689650dba 0x11a428384070106 0x1dba0f5c4ab0352 0x24fa124c693080e))) (q (q (w 0x7c413c81c501b2 0x141c19e823906a2 0x10ac1b5423988d2 0x1d741248678860b) (w 0x9260f581a90fb6 0x20c0f587e70db9 0x2bb411c41eb8492 0x2f410242398352)) (q (w 0xdfc0d186510d1e 0x20c0d481eb0472 0x2aac04a41a38056 0xcac33280c90d12) (w 0x32608280b30ece 0x754183839315c1 0x25fc2b9898710e6 0xc1c1c989708353)))) (q (q (q (w 0x11144c3887303aa 0x2a642b9897f0352 0x6cc064840501e2 0x142c0da40c98a16) (w 0x19ec222867c836b 0x20c064801a83d7 0x3260d1802b0126 0x196c33c80c30129)) (q (w 0x20c06487db0656 0x40a102c02b020a 0x81403581b507ae 0x8160d1802b0a3a) (w 0x23a411cc4450d39 0x6c0cc8083135a 0x1e411c42498126 0x322184c1eb098e))) (q (q (w 0x232064c2050492 0x3b449f8a450052 0x68c01583490192 0x293c19888fc8053) (w 0xac014858b020a 0x2a62046c1a30366 0x142c20280f10352 0x15b4222808d0366)) (q (w 0x68c01483df0b16 0x23601580930036 0x40c481880f069d 0x142c19e8a510526) (w 0x85c28e80290b16 0x68c08281b3149e 0x40c0da40c98056 0x2944064829300d6)))))))))) (q (q (q (q (w 0x23401581a30a3a 0x20ec48e8136811b 0x185c08c40c98a16 0x324080818f0207) (w 0xd3c1cc858b1536 0xcf404681eb0612 0xac0d180290036 0x8e434f408d8126)) (q (w 0x6d600482768353 0xed427888d108f2 0x3b43028a01075a 0x68c014858b011a) (w 0x112434e40298056 0x275c046c07910d6 0xa400d88170106 0x22a43b440838126))) (q (q (w 0x298419788368347 0x24c014801b0106 0x13c4271854a840b 0x9a43b5875e8473) (w 0x96a124c33d06a2 0xdb452880330796 0x9f443881af012e 0x10a41028249081e)) (q (w 0x6c40b83510346 0x816049833d0052 0x25c0bb899d0a99 0xcbc52882930876) (w 0x81439881b3149e 0xcf4082835104f2 0x20c53088170056 0x24c00d80290346)))) (q (q (q (w 0x20c04688168107 0x20e049801b0052 0x293c27c81b704c1 0x295a046c105046a) (w 0x816041802b07ae 0x92637384470dc1 0x47e08f81f3084d 0x1a4c04184070ebd)) (q (w 0x1a0c014878304c3 0x6c01482050492 0x1ddc13042798126 0x19f4049801b088e) (w 0x8141248279088e 0x986049801b0052 0x21435284470811 0x6c102824904c2))) (q (w 0x1a92014c0290126 0x1ad40ec4085888e 0x15042a280c90202 0x6cc076842110ce) (w 0x21d4049c3a5041a 0xa4041802b067a 0x40b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(4,119860593524869),(5,1081372),(13,66527433515093),(14,62871669684270893737582734),(17,66800826099900788803485832),(18,98967322140813),(20,139100301221973),(21,139099495915605),(32,779215655408902277),(36,77078356160951919358492861),(37,1139516819335151644),(40,15436865735),(47,53198824209243672341971077),(50,69520909356178136049647761),(65,139103522447445),(66,1080930438069674012),(67,207993875794555023565875363844),(70,140203236098217),(73,1139536612960936105),(79,1319604172735348763),(82,139103321989289),(84,14905541226988472623148),(89,1148557009375518889),(100,9445872497403442348204),(104,2150098844208105591415719610859524),(105,161635054764071),(106,1117016417612955768),(107,213861857525859),(112,1315079681447600132),(113,1315106069726666756),(120,9371981942711529709673),(126,161631296610310),(127,1040455770078634066),(129,792726454290030612),(132,76775866424604137023193254),(133,224853215207430),(134,77380587606848379209351342),(143,247607957531442167461877792774),(144,92919940604008),(146,1035953269896061033),(147,725132872629526557),(148,32038895677780574146494492),(150,9003038032051945513128),(151,279807395833728110513388732462),(152,105565801316527),(153,103908211294240),(154,554003234286264358),(155,12483674284),(160,32038895686789422668619804),(162,4169459613796068098093),(165,8486529193585601749044),(168,140204712902849),(169,1085498366040055973),(179,508963937866604583),(183,1153054011597119655),(186,633902378470275652120437309614),(188,131957436235919),(192,152464114477142015958780054190553332850734),(203,9003024536647971258573),(204,8486529217774857560160),(206,132504104681649),(209,1080990369707925609),(210,4685981958661636603942),(211,1153054008711389344),(212,1035953266741813276),(216,14351972260597132320786),(218,124809201172684),(221,31435797993673398306627605),(230,103366241058964),(234,1153061709319880876),(235,1139536614974136489),(245,1035953266741813272),(256,490925348289396781),(258,139094060081172),(259,9445872508951536042180),(264,138551351550132),(265,1148555906575147156),(266,990910679572062229),(273,12953575596),(274,140200686117036),(275,77380587593330981445533873),(278,495453140528439366),(281,1564844),(282,17114325164),(283,1148553160883421371),(284,1153060608063275196),(285,1153061707843117231),(291,468430992672546863),(292,8855473082259047522356),(297,140204712665248),(299,9482734445509794406566),(301,3763487110841554223108),(307,633901773749102421124484661436),(312,1613956),(313,1630340),(314,1728644),(315,1859716),(319,1459212463857246212),(320,7084198277837396090905),(326,1108018014988288207),(328,810742502202318997),(332,1468229559387799623),(333,1468220762757849094),(334,572024230469156911),(336,15436726471),(340,140754603188319),(341,9335151509363719110844),(344,8117540287063663362181),(351,15053020595190753755202),(353,1679492),(354,69826370871355),(355,1695876),(356,95119098560645),(357,13355434071),(358,1794180),(359,1135030814108885104),(360,136901815607429),(362,3910998008641085620268),(363,436895897461628957),(371,633901773527669425848832401556),(373,76473782561672966145056988),(377,468430992672694351),(380,140202632085568),(381,126458334314632),(383,77380624486822979638263982),(386,4095650118955552137298),(393,8781690634855623934039),(398,277330608654923736974124138512),(402,1013429776952729733),(406,1139543211977056432),(407,17114833121),(411,572019280922157135),(417,13503521126143398363182),(421,8412526042313250930857),(431,990910679573102740),(432,9003002018649834406021),(435,508942496181723153),(441,109407715909714),(450,441403896880578610),(452,139103322152981),(458,117110136447109),(461,2292174757820739162940200808988716),(463,8523265049699151519831),(466,125906699329705),(467,1148557006153941161),(476,9408979020804116873397),(487,1013432525530955944),(489,9445872500154771898528),(509,9445818456959310536864),(512,1153060604975915181),(514,15436906723),(527,1153045214430691535),(528,129757741613220),(531,247607957346947703477347958790),(538,9408947460968484798633),(541,130857387475110),(543,1157564200911634496),(549,122106193731489567728967709),(554,46731391901721),(555,46733606494233),(556,11275001941),(557,123616465476733269268643844),(562,4132561606655657517102),(563,1639370194458083372),(570,1148557008569901247),(571,1080994217999302828),(572,626470505961064443005818544297),(573,1135037413527748780),(582,1116958682647896089),(588,9445872482559228846100),(590,140203236565167),(591,136347495440417),(593,1144046262788341934),(594,1080995317645164718),(595,1144046262788145326),(606,77078356160953571847184574),(628,1153061709319602272),(631,1121522216397611177),(649,6510092321),(656,9372026980363983503529),(657,1153058410315284693),(659,1153058410315161825),(660,16711983320),(661,17181909208),(662,9408979022454189686972),(670,1017922378779115548),(680,382838957635182617),(690,16712106209),(693,1153061708313116862),(700,1035942277330534536),(702,1148540514352070824),(707,139104933019873),(714,16711950529),(718,2435051291319650533380),(719,936857587297812505),(720,1769950938648330244),(721,1787965337157812228),(722,508960090381033489),(723,1751958533056086060),(724,1823994134176776196),(725,1842008532686258180),(726,1139516821416091817),(727,3910970977696532979718),(729,3252489),(730,3318025),(731,9335137974922853712048),(733,3219725),(734,3350797),(735,3186959),(737,468430992873758767),(738,761166618121920597),(741,3252517),(742,96768365985937),(744,3350821),(745,3186983),(747,3252519),(748,3285287),(749,9335137974922853712041),(750,3350823),(751,1769972931565568044),(752,262470492037476332792386478086),(753,1783483730447679532),(754,14352044320389790793794),(755,1819512527466643500),(756,1842030525603495980),(759,3285297),(761,3350833),(762,14499618272979467206722),(763,14794766178158820032578),(764,138553096519884),(766,3350845),(769,3350847),(772,3252549),(773,3318085),(774,3099395315889445421062),(775,3187015),(776,8744328710220390203439),(777,3252551),(778,3318087),(780,14942340130748496445506),(781,14647120165776485146642),(782,14610298737421724516418),(783,14757800630218742456338),(784,138554573168781),(785,1081451),(786,468429893160902701),(788,1376388),(789,15301902436),(790,14228160596),(791,1148540514217754688),(793,117111344504981),(795,12885983296),(796,2064516),(800,17046732926),(802,16107208816),(803,1081430),(804,15436120166),(810,9664757776),(820,200118431785009),(825,1081368),(832,140204713058535),(837,1148557009375518913),(842,139103322153108),(848,1107991623890280617),(854,69826371108951),(855,1085493419378909320),(857,15033466976),(862,12080676916),(869,1139514621720789020),(875,138542827675701),(882,1139516267297505344),(888,12876304794493026664514),(895,1139536611954204808),(901,544992186539229222),(903,1117012568181407864),(905,292763116058705949),(906,127008761233574),(908,127008761233577),(909,2150175607069896720337864199553028),(910,9334917244658129690688),(911,69825498636370),(912,77380587633871627382128813),(914,633901773896676373164203933900),(916,16644079736),(918,1148522920488018085),(926,92363339079705),(950,3579082728200118837280),(956,98964503003188),(962,1639370194458124332),(964,454899300049461268),(966,17114603688),(968,1085491219751551172),(975,106113677393944),(976,1116958682648125493),(977,6308946005),(978,69825297276990),(979,1144045712428294318),(980,17181942009),(981,130857387319462),(982,572024230469492798),(983,6308945971),(984,9445881522748330311893),(985,1008859097451470873),(986,972894631594729605),(987,373834506756661273),(988,633901773896676373711610675376),(989,18777576775420702713789970804409499692),(991,138549270413376),(992,977380083239649332),(993,119305065365528),(994,5192923325111779756708510089969764),(995,9408979022452780179644),(996,1116981226327769152),(997,96768366002309),(998,1139547611433017560),(999,2150158270771006118239079124811820),(1000,4464621033075656753200),(1001,16980582625),(1002,54432134520902),(1003,141295700869184),(1004,17114833145),(1007,9445881522748867313852),(1008,572019281996005463),(1009,9408979022453115945148),(1012,76473413343024575536767076),(1013,1080995317645164721),(1014,42041906573270440252408935167459459104),(1015,96113661366432238636785710),(1016,132506520756388),(1017,16712106200),(1018,16711876660),(1019,9445872508951536042172),(1020,1153060608666992819),(1021,139104663568468),(1022,139104663273524),(1023,262470492037476332793191841836),(1024,9408979020804116955332),(1025,1148550412171165868),(1026,9408979020804787806397),(1027,633901773896676373164203933905),(1028,9445818439365111021737),(1029,495453140528324615),(1030,9445872513898734166197),(1032,572019281996005438),(1033,134153036538004),(1034,4685981960860726730799),(1035,1080989263015518232),(1036,628947897750357090494267596966),(1037,69825498669118),(1038,1153060605781156000),(1040,9445872508950126370985),(1041,69825297309758),(1042,1085473624411127944),(1043,16711876821),(1044,65289225819766613115871252),(1045,1099004218328129700),(1046,35738221977624),(1047,16711999701),(1048,16712122581),(1049,45633759518740),(1050,9445881522749001547998),(1052,9298240007366002417800),(1053,139100905971886),(1054,11990861078954968186946),(1055,136901345706132),(1056,572010484829143110),(1057,864796144500637868),(1058,125909249728676),(1059,9224471042172615540923),(1061,53330676293656),(1062,1013430876934627488),(1063,122105677222655503727239217),(1064,129757741392005),(1065,140754200461543),(1066,125909249466501),(1067,4685909894469454929945),(1068,140204578291884),(1069,508960090515308561),(1070,4686017992406793510960),(1072,134153036538020),(1073,1148555359906676908),(1074,1135039062794510441),(1075,135805055565988),(1076,262474421489161483201370275844),(1078,1098981675319574661),(1079,1098977826827509908),(1083,105559626096665),(1084,138544974929945),(1085,468430992873914404),(1086,9150125543098461863989),(1087,869299194305052817),(1088,9335137999112310849705),(1089,18777455061154226417482989511427604516),(1090,1126004373065261210),(1091,9999482905),(1092,9445881522749001547966),(1093,1148557008704118973),(1094,136905574113496),(1095,1031448573777313925),(1096,7181320242),(1097,238708374114467845),(1098,139649251811423),(1100,139104932864213),(1101,508942496047562769),(1102,136905708208309),(1103,1067415241476603952),(1104,1008859096646098965),(1105,69825297096763),(1106,495453140528291910),(1107,495453140528324678),(1109,7674633757517434462344),(1110,572024230469492830),(1111,121502545084448),(1113,140754603163873),(1114,495453140528439334),(1116,1144046262788087982),(1118,1139536058506838112),(1119,9445746396616225038496),(1120,9445872500154570481824),(1121,626468994951359375908892221589),(1122,139104395731104),(1123,42540468506039465927905355483297071324),(1124,140750441906321),(1125,17614319690372888063741565640496234533),(1126,140200686010534),(1127,4949452701291341344343972727504932),(1128,9445872513900143747260),(1130,77380587570812985120686244),(1131,1153054011597529264),(1132,1031423832416747653),(1133,9445881521099733713007),(1134,1040455773300588713),(1135,1153061709319389359),(1137,9408965512753543889007),(1138,544996034964398118),(1139,1153061709319479477),(1141,8707894634869595381927),(1142,9335065929974743187604),(1143,1099010815599329485),(1144,139101174472878),(1145,88255274473445787856699396),(1146,9445881518900173586611),(1147,2576128482901765028581510140182532),(1148,1157564208629153856),(1149,1148557009844371552),(1151,16712081633),(1152,1153027619224289425),(1154,1747442840008957956),(1155,77380587620358628872519861),(1156,9445881522749001416894),(1157,77380587534779238151790760),(1158,106115355779217),(1159,123314603042287727034376258),(1160,69826371133531),(1161,4169459613798752714829),(1162,32946918338680239438708780),(1163,9445872500154771898576),(1164,572010485097168925),(1165,1080994217999442092),(1167,7674777876553801015436),(1168,1139529467276443853),(1169,14942159953224739758086),(1170,572019282063188035),(1171,572019281996062790),(1172,981897982156210240),(1173,999898081778991156),(1175,1067415241476603984),(1176,9445881489759759892640),(1177,106115489988768),(1178,62129588469840),(1179,69827176046639),(1180,14905446628856040955950),(1181,69825296998447),(1182,954809304047886357),(1183,1139543212245418148),(1184,140754603188446),(1185,58830852235300),(1187,544994935452770340),(1188,3837386691975785865248),(1191,1459212464192790532),(1192,1031448024491663570),(1193,486445941273698372),(1194,139101174407332),(1195,1153061705292939440),(1196,468429892825489444),(1197,17614157431096058850378155918396276740),(1198,8523702366),(1199,69825297129531),(1200,1157565308946219072),(1201,141295700803648),(1203,16443154516),(1204,9445872513900345000045),(1205,4685909891720273322016),(1206,4501496501875354517541),(1207,1153060609002873020),(1209,1157565308946219104),(1210,138552760770709),(1211,69826370846779),(1212,140204713058526),(1216,119860593524822),(1217,140750441906352),(1218,9408947493957323702462),(1220,21103644601263457654040081686669410348),(1221,9408947495606255362220),(1222,1117025213370474616),(1223,138553499295951),(1226,122408425186410819356295234),(1227,117110136283164),(1228,9445881522748665798861),(1229,7674638264415596716172),(1231,31435871794158843363450912),(1232,1468220762757849127),(1233,7674638256168252850309),(1234,292766964148019217),(1236,106113677393948),(1237,17181909205),(1239,1153045214162182304),(1240,9445872513900143747292),(1241,9445818459157528420528),(1242,1080989266169765993),(1243,633901773564567414845756317716),(1244,1080956277666685031),(1246,117110136438933),(1247,139104933036273),(1248,123314344747336099095494722),(1249,797199263834407016),(1250,279806487811053695102083194886),(1251,103914922221588),(1252,633902378470266619079974944941),(1254,15053034108739421585474),(1255,508966138433806372),(1257,29139205857305),(1258,53329870954521),(1259,53330676228116),(1260,9445881516150320775343),(1261,8302034753247350751377),(1265,69825498636355),(1266,292763116192899092),(1267,9445881522749001294014),(1268,1031443076219551892),(1269,8449559153044570308740),(1270,42540427918934314938687739277767868480),(1271,1153061708312993982),(1272,1153061708514320574),(1274,127008962683044),(1275,9003024538846994514053),(1276,292768064196575261),(1277,119860593524764),(1278,761199605617926181),(1281,9445746396616225063119),(1282,129757741859029),(1283,508960090515251217),(1284,9445818463005819019433),(1286,1031445275444158612),(1290,9445872510601273245907),(1291,127006345224358),(1292,6308945987),(1293,1153061708514320560),(1294,1153054009650970799),(1295,9445818463005886242992),(1296,1031443076219535558),(1297,9445818463005751771311),(1298,544994935452770371),(1299,1099008066820137156),(1300,1085491219751534728),(1301,127004935749768),(1302,9335137994716412084412),(1303,1148557009375502556),(1304,140204511707358),(1305,140204713033950),(1306,140204711993439),(1307,869296994006646920),(1308,67),(1309,9335065929974743187652),(1310,1148557009039925461),(1311,2251609936497372893390938420232236),(1312,98410317651988),(1313,125906229428372),(1314,125906229469332),(1316,981901280825409620),(1317,1144046262788145329),(1318,454892702778163205),(1319,127006345150630),(1322,10847153946333888954374),(1323,127008962560169),(1324,119860593524760),(1325,1148557008301613246),(1326,77380587633871626241040558),(1327,1080983771162443888),(1330,105007723020320),(1331,1107991623152033961),(1333,77078245480485827631571026),(1335,35736074264596),(1336,125908377297060),(1338,9335178535359059173437),(1339,626473226744648405331644784657),(1340,2150158273189152981948456065581074),(1342,130618134431408136),(1343,2040021),(1344,1031445275242807444),(1345,792728653515522181),(1346,135252682432678),(1347,81917643235364),(1348,103913848479780),(1349,116551789518869),(1350,572010485164728352),(1351,2150165702038314504837535380291612),(1352,140204713033921),(1353,139104932995285),(1355,1144046262788169905),(1356,9408979022453182972082),(1357,9445872508950931742893),(1358,9445818456959444811989),(1360,6308978775),(1361,6510305367),(1363,135256373444774),(1364,53332421533776),(1366,2292184663457042605729569818902594),(1368,69826371084375),(1370,1022438075987951764),(1371,53332622811168),(1372,2435177404754204606468),(1373,16980582641),(1375,92917926658064),(1376,1008926177124515936),(1379,119687567288493311217205314),(1381,1112523264218669252),(1382,1099008066954502340),(1383,981897982156111924),(1385,130857387729065),(1386,454899300049502253),(1388,132503634845865),(1391,46732801155080),(1393,25390246427783929545269254),(1394,9076834016644946051240),(1395,119860593524904),(1396,17593863905287),(1397,13355376722),(1400,436899746758729745),(1402,1085493417432424617),(1404,1153061709319413908),(1406,436884902143983641),(1408,1153061707239112815),(1414,127006345150633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715209,get4 s2715209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4102806b1489 0x1afc014c02b0106 0x20e0d781c28057 0x1e240e280df01a1) (w 0x18641c1836c81a3 0x2b9a130c30f040b 0x279a13cc3af076e 0x544344427d8456)) (q (w 0x1f1a184c3bd078a 0x124c266432b9116 0x223c013835e868f 0x9641a3434d851e) (w 0xcc41fd826711e2 0x9662c783b30a3a 0x1f2446080d507e9 0xdd438187630b1e))) (q (q (w 0x1b4a1a3c7630766 0xdfe1f483518552 0x142429a87210f61 0xf5e05d868c8727) (w 0x27e43764409812a 0x103e10b823d0e0e 0x28fa211c96b07d5 0x1ab419f87a505ee)) (q (w 0x257c55b836d06e2 0x102433542f7878a 0x162c2b987668813 0x92c427824e8857) (w 0x1cf435c443d8152 0x10243614491812a 0x152c27989f68813 0x12a62c783b30a12)))) (q (q (q (w 0xbd412dc03304b5 0x136c0d787af06de 0x12a4263c1f10382 0x25c2148629001a) (w 0x124401584090d6e 0xedc387402b8cd6 0x292c08a4409875e 0x5c60b881368923)) (q (w 0x2a72254c9fd0389 0x9ca283c3fb015e 0x13e427d871906c2 0x68444084ce86c3) (w 0x8e427a88188a83 0x1536082851d0a96 0x279a2b6c1830151 0x24a43488877081e))) (q (q (w 0x103e2a983af076e 0x181653789d70d35 0x185e20180ef111d 0x156423e82cb0875) (w 0xb2e1e2871f09a6 0x1bdc269c8770129 0xecc34b46058c0a 0x36418184908c63)) (q (w 0x13e43d581c30e32 0xfda248c1050356 0xdc41de83f50546 0x18c411c87190526) (w 0x12fc54b42a38052 0xa4c08a83f70876 0x1ebc1b78039077a 0x3641fbc4db012e))))) (q (q (q (q (w 0xa8c0f881c1038a 0xa40828a6f0c62 0x10ee53786968547 0x124438c804504e5) (w 0x9cc38c449189f2 0xbb403044bf84ee 0x2840588477064a 0x2c629c81ef0a9e)) (q (w 0x63402a805f0229 0x10402fc0b1026e 0x41425f86170c9a 0x8cc0738a2a8163) (w 0x2c434b418d897e 0x34263818d0c62 0xa404b8039097e 0x162c2488a6f0852))) (q (q (w 0x25405a80c30546 0x162c28340b1865e 0x2c4537868e83df 0x25405a83f68163) (w 0x7c40e081c501b2 0x41428e858b04ce 0x17c3294267865e 0x2d41d98691016e)) (q (w 0x1a44020828080bf 0x1c7412d404180be 0x136c0d787af06de 0x185c02081f10382) (w 0x18dc01c800d031a 0x99c2488095012e 0xecc0828429065e 0x2c436a80290de6)))) (q (q (q (w 0x1bca020c6050056 0xa402085090876 0x17e49c80d08083 0x86c058c24501a1) (w 0x7041228094831b 0x7d40fe85e6848b 0x92c2b6825083eb 0x126412b810284cf)) (q (w 0xe9a081c1050a3a 0x40c02042579116 0x5420b40418056 0x248427982ea8207) (w 0xf64463428188de 0xa8e29a85190aea 0x10f4133811d1271 0x136c41681c085d7))) (q (q (w 0xadc1de8372864b 0x192c199804707e6 0xecc1928667017a 0xa433a8375016a) (w 0x36455f8114817b 0x9440e2817d030a 0x2f43418105105a 0x7bc01580410cda)) (q (w 0x10401486750766 0xb2a05ec0410cde 0x6b40e041ef820a 0x20b42548250864b) (w 0x205c53b864b008e 0x1a0c29a8509020a 0x185c33940b38166 0x1a2442580b306e7)))))) (q (q (q (q (q (w 0x19e4014867503de 0x19b4015866f017a 0x9540ec40b38082 0x2f62a6881d06c2) (w 0x85c22084f9149d 0x1ab43d2829308fa 0x95628e836d06e2 0xecc12c83750179)) (q (w 0x1424082851d0b1e 0x2f41658678817b 0x1a2408280290cea 0xac02080b304ae) (w 0xac41886848057 0xa402086750a3a 0xecc045835e8057 0x942020c28906ea))) (q (q (w 0x2ce0fc81c50276 0x148a05ec0bb0d4d 0x230452c42598a2a 0xf7c3cf89af07a6) (w 0x15c412c43618b1e 0xb9e1ba82e684b3 0xb9c1d3c3751419 0x1ac1d98a9d0766)) (q (w 0x1dc34d83bd0056 0x41412a42e78056 0x1dc34642e785ce 0x9c21fbc02b07a7) (w 0xb9c1fb428f851e 0xac03b80290d2e 0x98613082ea85cf 0x982173c1ef05cd)))) (q (q (q (w 0xf140638ab712ba 0x31c1e2885707d6 0x10ee063824a84c3 0xac03b82e70d19) (w 0x154c1c4859a85cf 0x24f221ec2e70056 0x10f401584418052 0x10f42c5869a887b)) (q (w 0x10f6173802b00ee 0xac21e81ef07a5 0x163c450802a887b 0x1a32173c43d05ce) (w 0xdb21cfc077073e 0xe7c173446f8676 0x1b62173c43d0056 0xb9c01580290712))) (q (q (w 0x1b740f786b6873f 0x20bc173c2e7073e 0x4141658734873f 0x13fc014839f0b0e) (w 0x1fd21cfc3f705ce 0xa428f83f78f82 0x1a6a173c39f05ce 0xa8a1cfc6ab065e)) (q (w 0x5ac44f42a38766 0x1dc17386aa887b 0x2bac29e44918056 0xa2c1b28ab50676) (w 0x1ac1e984290016 0x28c2005c0770a12 0x27ec24cc49b07ba 0x1dc00583af076e))))) (q (q (q (q (w 0xf0c12d400b8a6a 0x124212dc36d06de 0xac220802b0016 0x2ad419d80fe8017) (w 0x3fe35e828b06ca 0x1ada220c47d1461 0x1ff4015806b01fe 0x3fe00580290db2)) (q (w 0xebc1db8499159d 0x14d401486d901fe 0x3fe173800b0dda 0xaa12dc25b0131) (w 0x3fc33a86790712 0x7bc33542e78052 0xb9e07f868905ce 0x3fc33a85090545))) (q (q (w 0x9fa151c2e70052 0x10542f382dd0c16 0x6fc26c81ad082e 0x57c0c1811501b2) (w 0x304128824b02fa 0x11c333808103f6 0x205c3378a770c96 0xdcc12b81050cf6)) (q (w 0xa433a85090cfe 0xac33586830a6a 0xb9c15186790cda 0xb9c34080ff0d0a) (w 0xac12c82e68057 0x3fc01486750a12 0x3fe0c2864e8057 0x45628d822b0979)))) (q (q (q (w 0x27a212bc51b04f9 0x14242348289144e 0xebc1a2835c84b3 0x2bc0a8427d8a12) (w 0x1c0436682a3903a 0x1f1c402856a86e7 0x1424573827907b6 0x8c611889f11332)) (q (w 0xe4c2a580a1041d 0x24a427683af072e 0x18bc28489f10ad2 0x452107c5351332) (w 0x13ec0ec41158a12 0x1f2c320441789da 0x260c248c8f10202 0x135c46744998342))) (q (q (w 0x3940e744a98676 0x20243dc822309ea 0x3da25ec2090342 0x260c4368401044e) (w 0x82425e89550366 0x82c11280488803 0x11c40a484ca8093 0x22c1b2422585fa)) (q (w 0x11cc147800904ea 0x8fc52e42fd8a12 0xa3c103423f8a6a 0x131e279835c840f) (w 0x14241b2806b136d 0x109414883648997 0x136e4cc84e88523 0x146c0ea82251069))))))) (q (q (q (q (q (q (w 0x21b407b4225892a 0x3de10481b312aa 0xfec47680b5110d 0x432274c3b306ea) (w 0x6841a5410d91e2 0x12f4284810d0256 0x136c3b344bd8a12 0xebc1db8ac089b7)) (q (w 0x4da283c20709f7 0x14e40eb8ad91446 0x1d9a0ebc46909e2 0x148e36186f70546) (w 0x203407684f5039d 0x154c372453d8412 0xdd418f83f08a9b 0x210c252856a8adb))) (q (q (w 0xc9c1f844a58262 0x404478457186ea 0xc8e1918a028b0f 0xa3c17e8a151475) (w 0x5d2147c3b30a12 0x2a6c06442fd8262 0x181656a85ae8193 0x185e34f80bb0cf9)) (q (w 0x142435b84010d71 0x18be1d183ec8803 0x8c635c82310da5 0xafc18e803d0b55) (w 0x19ac4e9868c8c63 0xf5c33546538d6e 0x194c05a88c487af 0x6e420046538d72)))) (q (q (q (w 0x27c42be44018ca6 0x1b4c4cc823d1282 0x251c4a488ca8afb 0x154c173465387fe) (w 0x49432986c68cbf 0x94410d84650cbe 0x278c0fd89190496 0x12ac0dc895f12ba)) (q (w 0x49634683c5156e 0x494232c0c10d19 0x194e23283e8824b 0x1ffc32fc1fd1349) (w 0x19ac340c96b063a 0x2adc1cc80c902b6 0x30448c83eb07d2 0x278c25586b70d1a))) (q (q (w 0x4941e2895f12ba 0x1a02064c4010afa 0x257c1f58ab71232 0x3243624125878a) (w 0xa2414840c98d86 0x13c4279820b0412 0x11a428489b10fee 0xfa405d866a8523)) (q (w 0x8c41e282910732 0x8c606486b90d1a 0x55603181550039 0x26c427982890995) (w 0x23540e583648523 0x11a435b82890a12 0xa443fb89b109e6 0x30453289f08523))))) (q (q (q (q (w 0x7c436982790d1a 0x1f7c36944018522 0x100623485090802 0xe6420083c50ca5) (w 0x1b0c06482310522 0x253c1ce883c8193 0xbe41de83e907d6 0x251c4a4841301be)) (q (w 0xcac34686c707fe 0x1b2435c86d30d6e 0x142401486bb0d8a 0x11dc169845d136a) (w 0x24344cd423182ae 0x23c434680bf0c9e 0xa4605a86b90406 0x11dc17682e50462))) (q (q (w 0x32c031423182ae 0x193c48680550803 0x1ae442d820311e2 0xbb417283c50d9a) (w 0xa44118815708ee 0x55c23b82e505da 0x22b417386c68463 0x14bc36983c50d9a)) (q (w 0x142411887b10a8e 0x8c410486b88463 0x12844f742318192 0x16400e422f845e) (w 0x2fc186864f121a 0x22541f483e7016a 0x80c10588f1045e 0xe6435c82790d1a)))) (q (q (q (w 0x166118801d876e 0x247a101c0b51261 0xc3418c864f0196 0x5340ac820307da) (w 0xba41cc827908ee 0x1b3428487df0f8e 0x1b1c48582e6829b 0x14242a5852f115a)) (q (w 0x53444a86d30d9a 0x2fc464864e82b3 0x5641cc83e90d1a 0x16435c814d112a) (w 0x2b8c20940598192 0x8b414b83ff01a2 0x12bc335802b0d8e 0x1b2436686b70962))) (q (q (w 0x57c01486bb0d8a 0xfac55b824b04a2 0x146c2b440d1936a 0x1b4c0688535077a) (w 0x18a068c24b042e 0xbb44a08055015e 0x3fc29a87b10e4a 0x142436686d31076)) (q (w 0x9441f5830d02fa 0x32402c81f101a2 0x18e02c846506a2 0x18c1cc846506fd) (w 0x2ac430c406380b2 0x94413384af015f 0x2adc4b586cd01a3 0xf144ae89e307d6)))))) (q (q (q (q (q (w 0x1640f8806308ca 0xf744a040638192 0x53629a854b04f2 0x4e417b41598a12) (w 0x1b1c1898107026e 0x14e42ac88ad08fa 0xe642a582390a5e 0x8be36486bb07d2)) (q (w 0x564369889508ca 0x12d20acc5090d9a 0x18c0ac423182d6 0xd9202cc0c900b2) (w 0x61c1a2813b150e 0x11f425084b515ce 0x243c14485f303aa 0xfa41f5839d0632))) (q (q (w 0x56c36486bb0a12 0x18e3d8847308ba 0x7403183bd05f1 0x1a3435b86c71372) (w 0x23c410582091116 0x7c436686b90da6 0x1b4a031c0590192 0x18c05a86b904a6)) (q (w 0x11f44e1826280c7 0xef4327856b0196 0x5661f683e90632 0x5f425a83dd1601) (w 0x1b1c4dc81590406 0xe6413c89e70a32 0x11d43ef87c708ba 0x142436686b90da6)))) (q (q (q (w 0x18e02c80c900c6 0x268c23980f511a9 0x64402a80cb02aa 0x216c186864f0512) (w 0x82c47883c507d6 0x7635c8209003a 0x2d405f89010c9d 0x1ae4478868d003a)) (q (w 0x78c10e401d8d9a 0x25a202ac811115a 0x32400e40bf8a5e 0x193a00ec06300b2) (w 0xf1436688c910b6 0x7600e80630192 0x16628484c70a95 0x7635c83d70039))) (q (q (w 0xbf2031c0c90d99 0xac12582170a36 0x1b4c47381f10482 0x1ada064c01d0192) (w 0x55633586bb04c2 0xfac48c81830735 0x1a340ad825112be 0x3241e281551076)) (q (w 0x7c400e86bb0d92 0x1e1425b40c980c6 0x3220aac47f10ba 0x1b4a064c01d08ca) (w 0x5360648509029a 0x11941e28509045d 0x740648063029a 0x22b405f885c803b))))) (q (q (q (q (w 0x7600e86c280c7 0x24ca05fc9d50cd5 0x193c06580f70336 0x82436680bb10b6) (w 0x142405f86b70cd6 0x1ae42c68577112a 0x180205fc3df003a 0x59402a80fd0bb2)) (q (w 0x249c4728811052e 0x2fc34640c988fe 0x9442258afc817f 0x24ec57e40f78182) (w 0x1b4c44a81250436 0x1b2435d84ab0ae6 0x10f42a7414d8182 0x94457e81f103ea))) (q (q (w 0xf4c0e041598182 0x26c00780a28323 0x253c20c400f80ea 0x7840c8800f01c2) (w 0x7d42f3824b03be 0x5640bf81830962 0x186430e85d10c12 0xfac1ce830f121e)) (q (w 0x1aec0148ab707d2 0x1d636680c10d92 0x7c430c83150fd9 0x28e060825102b2) (w 0x64633583d314dd 0x256c01984a906dd 0x384537809900d6 0x1ffc2e581e1001e)))) (q (q (q (w 0xf0c06083a3158e 0x3c02740e1877e 0x16f4027c1e1014e 0xfb418a890f0ffe) (w 0x1aec125819101c2 0x1b3433580c10d92 0x18ba053c3bf0786 0xe6403a4191862a)) (q (w 0x29a03ac0c107d2 0x28c0bf818303ea 0x1aec1e1861914ee 0xefc06086cd0322) (w 0x9042cd853500ea 0xf7c00e814d0a3e 0x28e36485090cd6 0x22d4518849b0d8d))) (q (q (w 0x2bf40fa816b02ca 0x29e06086c904a2 0x1ffc0fa804f0495 0x9e4053817f0306) (w 0xafc2de80a30732 0xef41e183bf0c32 0x14d453b819100ea 0x5342cd89b50d9a)) (q (w 0x147c28480c10cd6 0x1b2435d83df003a 0x1a3405f82410d8a 0x28e37883a880eb) (w 0x29e24082950459 0x108a05fc95d0f1d 0x59402a419b878a 0x18a202ac1a51022)))))))) (q (q (q (q (q (q (q (w 0x1b1c01589f501e6 0x24642fb860100aa 0x1b2435d80750846 0x1b342bb88950da6) (w 0xf7c00e86b90b1a 0x1b1c3f4802a834b 0x163420381a51372 0x1d41ef801d0d72)) (q (w 0x15dc44a8ab70d1a 0x6961ef801d0d72 0x6920eac4f70849 0xe741f441a587ae) (w 0x24541184203877e 0x19aa117c1fd03ea 0xf7c00e86cd029a 0xa4c2cf4231834a))) (q (q (w 0xdc4019895a8473 0x7840078a6f0132 0x60c0fa87ff0876 0x19ac30c815902fe) (w 0x28640c882030d92 0xfac18783e90732 0x14d42208aac801f 0x10ea0acc1910d76)) (q (w 0x60c0fa87ff009e 0x17942dc861902fe 0x8bc57e404f8322 0x5641f0804f04a2) (w 0x1aec364866b0c32 0xef429a8a770322 0x166c29a800f0786 0x142410182310956)))) (q (q (q (w 0x101c1ef801d0a3e 0x1a340d2824100ea 0x1a32007c1a508ca 0x740d2866b029a) (w 0x724540414d87be 0x215429f827509fa 0x14644fa802b083a 0x1b1c14485350806)) (q (w 0x14240a689b90b36 0x1d41ef801d0a3e 0x3e00781a50482 0xfac1f4839d121d) (w 0x1d623f8ab0803b 0x6020a6c19f0b99 0x7ec389824b02be 0x163450441599232))) (q (q (w 0xc3445782068303 0x696234858d0302 0x14242b9823f041d 0x83e1de89788393) (w 0x23c20e4c1150391 0xb7c051422f9156 0x1bc2d542318966 0xe744ad426380f6)) (q (w 0xfa455b837105de 0xc5c317426787d6 0x16c401f8267158e 0x4403685a30b42) (w 0x8c611883ec84cf 0x3c38389630931 0xa462bb82a284f3 0xbde33782df801e))))) (q (q (q (q (w 0x68408688210695 0x43628481a50b1a 0x4340d2c7e10d05 0xfac1f4830d0732) (w 0xc240dc82e70cfa 0x3c17b86890cde 0xbf61ca867285f3 0x692189c00f0cda)) (q (w 0xb9c05a867d118a 0x1a2418981b905f2 0x696337830905ee 0x210c52c83db1211) (w 0x26642968393044a 0x89628d85090ae6 0x1cc0408869114d 0x5fc2f381ad0382))) (q (q (w 0x7ec30c84af0306 0xc3c33882030e26 0x20614482b280e7 0x1cc173caa1151d) (w 0xa41128683061e 0x19f4120867f0ce2 0xfac55b81b90056 0x1ce0d283e90732)) (q (w 0xfac338815905cd 0x257c2118ab707d2 0xbac23f80ae82b3 0x1cc344842302b2) (w 0x6e4015867d156e 0x69433f86710052 0x83421a883a80e7 0x293a057c51b0366)))) (q (q (q (w 0x1cc1894159846a 0x135c1b4842e80e7 0x59c08589cc844b 0x93a085c3ed0966) (w 0x177407e817f02ca 0x1072085c10b121e 0x204144830d125e 0x22d4218867b07fa)) (q (w 0x19c414982970216 0xdbc1df83c30cfe 0x29dc3258047044a 0x3c284802b0cfa) (w 0x14d4518847d034a 0xef44a085730d06 0xbf403983c50d12 0x1ce0d2884b001e))) (q (q (w 0x42e4b081c906e5 0xd040d2c07b0b39 0x28641b680950132 0x1a420e4c371052e) (w 0xc640e442eb84a6 0xfac1f483990216 0xa4436a410b80e6 0x256a085c00f0216)) (q (w 0xdb404a833f00f6 0xa4655b83e91432 0x9e421189d305cd 0x2fc1f583e9156e) (w 0x1cc08580291432 0xb9c4e986a485cf 0x2ac42fa42e780e6 0x15602a847f0bfe)))))) (q (q (q (q (q (w 0x67c065849104b9 0x1c1c11482f78cca 0xb9c187831900aa 0x286405f83eb156e) (w 0x43202ac10b001e 0xfac1f4830d0732 0x1f8437342e7801e 0x15437686d505ce)) (q (w 0xb7c37d40558216 0x3c08686fa8217 0xfa41cc83eb061a 0x972086c0550056) (w 0x11c11480cb045e 0x1dec42d865d033e 0x1bec1f5830d021a 0x156015800f00aa))) (q (q (w 0x13f4086c00904e9 0x125c09b81e907b6 0x85c484856713ce 0xe4c0f884050876) (w 0x15cc4cc852d145e 0x14d4039802b0a12 0xcc14841e98a36 0x72404c83710622)) (q (w 0x7a43c1822f87d6 0x1cc02a83e90732 0xa4453b81c88523 0x14d403980550a12) (w 0x99c1a080868393 0xdb41b880110066 0x21e50c8099012a 0x1cc01481c90dc6)))) (q (q (q (w 0x224c06f81028393 0x1cc05f822e8207 0x70430187ee845f 0x74257817f0876) (w 0xfac38981fb00ee 0x186449d80f684cf 0x2adc50c8203024a 0x18a07bc68f0336)) (q (w 0x344408859b0486 0x1bb40cd80f70956 0x14240e480bf045e 0x286412083df0a3e) (w 0xfa41cc8ab707d6 0x1a7a031c07300aa 0x28640f4877b04ce 0x1cc02a83e90732))) (q (q (w 0xac03186e10eee 0x2ac410d834281a3 0x274c3218a8f1036 0x1e040cd8261040a) (w 0x18c3bb86e101a2 0x28641f583e9156e 0xac039802900aa 0x18e4b082a880ab)) (q (w 0xf0c068c9d30145 0x8c40c880f7877e 0x4961df83c307da 0x25403d806f08b5) (w 0xefc48781248393 0x1bf2092c2250392 0x9bc21741c982a2 0x11f40e4812504d6))))) (q (q (q (q (w 0xef401480631466 0x9e43cb406380e6 0x3dc0c886aa8393 0x1cbc3c7802907da) (w 0xc6417b41e9878a 0x1c1c11481c903d2 0x1cc007892b00c6 0x18e02a83c5077a)) (q (w 0x274c352820f00a9 0xe8c35541c980e6 0x7244e986aa83d3 0x7260398055078a) (w 0x1540e48a350249 0x942102c02900e6 0xc5425786191272 0x2640d28094841f))) (q (q (w 0x10bc4488297035e 0x8142278451044a 0x154284853514ee 0x6960e4807300c6) (w 0x1e3c1f681e901ed 0x120c10783c50052 0xa40d2878f024a 0x1541df83c3078a)) (q (w 0x3de0e4807300c6 0x8f4217853511c5 0x9ac137872f0a36 0x7d4070843a824b) (w 0x60c0bf8619155a 0x8c43e883990322 0x3861df83c307da 0x7f423383ff048d)))) (q (q (q (w 0x2bf412884b503ea 0x179431d8619009e 0x3841f083150d1e 0x15cc23e86e714ee) (w 0x8f44a085350ade 0x3dc37686e30a36 0x14240148063024a 0xf0c1e283bd00e6)) (q (w 0x702031c055077e 0x6440c1817f0f9e 0x8c425b81fb00ee 0x1a7c027871281c3) (w 0x1dec53b80e107c2 0x42c2b7857308fa 0x146c11e89410a6a 0x1ddc37087170f02))) (q (q (w 0xf141e183bf00c6 0xa40158055077a 0x21a027c0730a12 0x1cc02781b90052) (w 0x764396886080ab 0x484057851b0366 0x13c007850900aa 0x8242d685da80ab)) (q (w 0x15405f808680c7 0x13c0dc80730052 0x3861ca864080ab 0x142405788871025) (w 0x384039800f009e 0x13c0078055078a 0x15605a82ea809f 0x1cc02780bb018e))))))) (q (q (q (q (q (q (w 0x1a4405a804a81ef 0x1cc02780bb018e 0x12c3f086aa8097 0x1cc02780bb01ee) (w 0xf1402a86aa8097 0x154025861680ab 0x13c05d80c70056 0x265c409404b80e6)) (q (w 0x31c05d804b0d96 0x12e2848073009e 0x2ac2027c16f1049 0xc3405184cd08fa) (w 0xfac1f48ab713a6 0x1561e28423017e 0x1a0a039c3c5010d 0x1be2043c67d088e))) (q (q (w 0x1a7a05fc6fb088a 0x286402a4085810a 0x52c07880b5078a 0x6842c68115118a) (w 0xa405f81eb00c6 0x25ba02ac04b001e 0x163411181d90b0e 0x15cc2078a2e80c7)) (q (w 0xcfc1828ab0817f 0xfa455b80d081ef 0x3dc43b83c50846 0x19bc05f8707078a) (w 0x1bbc37e86fb0daa 0x107427584f900c6 0x11a41448af50126 0x3c284802900aa)))) (q (q (q (w 0xe5425f40558096 0x15405fc02b00c7 0x1dc5374055801e 0x274c0d4804a81a3) (w 0x12c0f5814b018e 0xd642a540f780aa 0x15cc0578a9915f2 0x42e0d985090a6a)) (q (w 0x1ca08ac3950c55 0x3c408a84450eee 0x31c07b81b90216 0x3c014840503d6) (w 0x153a02ac0550096 0x13c42848ab51512 0x214413b841c80e7 0x15423485090512))) (q (q (w 0x18c0158055801e 0x21202ac00f00aa 0xa24049824913aa 0x12c02a80870346) (w 0x88450b404b801e 0x2fc0254055946e 0x12e361800f801e 0x2a741de846f09d1)) (q (w 0x33c35c40638766 0xecc2848280810b 0x245c573408786ea 0x2962049c58b0646) (w 0x21c04940bf922e 0x12c1d983750662 0x1b1449386d28127 0x248c0fa40f18d9a))))) (q (q (q (q (w 0xef404283f481ef 0x1e3436286d30192 0x1ae42c783b30d9a 0xa3a042c00f0d86) (w 0x9f402c8209083e 0x1ae42c780850512 0x3c36183750766 0x189c1b3831a80b3)) (q (w 0x117c30c85f50152 0x21625a84b708c2 0xfcc4268283079d 0x3fc19980cd055e) (w 0x11fc1498ab1010a 0x29c3c686d301e2 0x1b3436486bb0d8a 0x3c36183750766))) (q (q (w 0x24c02c89b90cd6 0x15d411f8a5a81e3 0x153c4e386b68217 0x13dc27988c3084a) (w 0x334426412180d6 0x11cc42e8ae701fe 0x42c369812108ba 0xa244a883a704fa)) (q (w 0xecc1ba805901e2 0x3c28486c30d9a 0x19e202cc6c70126 0x33c1fd4093801e) (w 0x19bc1ba836081e3 0x15142a040ff8126 0x12f427d8321099e 0x23e402c86f70342)))) (q (q (q (w 0x23e4078410b801e 0x48608583b3001e 0xdd448b841f1251 0x23e41d980870662) (w 0x42e0858121001e 0x48605a89d31351 0x6cc2d6890703b1 0x3ec09086dd0412)) (q (w 0xa8c3b3847f116a 0x1d643b08059103a 0x42c0d180ff001e 0x17540d785a0824b) (w 0x91c2aa80fd09ba 0x16bc0be86108297 0x7c4312825d0a9e 0x8a43ae88a10382))) (q (q (w 0x25405b865a82df 0x1a6c12e8077033e 0x1354297816f0a86 0x4840a589770ab6) (w 0x1acc00683950dba 0x22d41b482970452 0x10fc23f80c9124e 0x1d643b083ff024a)) (q (w 0x16400785090e22 0x29408581a301fe 0x3c2a640ff80b2 0x15b42b889ec8243) (w 0x48438380c9077a 0x1bdc1d987010a12 0x1782064c6f9001e 0x486259816708be)))))) (q (q (q (q (q (w 0x48418682b10c6d 0x2ac4149829706ea 0x10fc23f8927116a 0x1be41d980a70192) (w 0x1bdc37786fd0e02 0x3c08581a301fe 0xcc420f80be8193 0x162c1d9808706ea)) (q (w 0x1c9416084a4817f 0x15d43f1839307b2 0x3fe1d985090a6a 0x4c205fc0bf0125) (w 0xe4c11a8175015e 0x1a242ba851b0fc6 0x32412080590a12 0x42e05f80930766))) (q (q (w 0x16bc44180dd0cd9 0x19c410c821b05fa 0x29d442e41258cfe 0x3343258185049a) (w 0x14bc1de83f3016a 0xc3409287ad1022 0x22d455882970242 0x19c42848927014e)) (q (w 0x11fc1ff867f0766 0x4bc0c1885c8243 0x22d455882970b5e 0x86423f8927014e) (w 0xdd409041258436 0x2fc085867b0d06 0x7ac04980c900b2 0x3c21584da817f)))) (q (q (q (w 0x8b414b814a8217 0x1c441b68557116a 0x1edc34d412187fe 0x1812006c00d0242) (w 0x8b42ac829709aa 0x48610d8219116a 0x1e220b7c42d06e1 0xa5c0a585af00f6)) (q (w 0x155c45a822d044a 0x69610d821907fe 0x1aca006c00d0d65 0x3436e41a9872a) (w 0x27e2006c00f0352 0x3c34d81c98172 0x6a436e800d03d3 0x3600787590216))) (q (q (w 0x1ebc1a08ad511ed 0x5bc219829706da 0x42e1ff895d0242 0x486081807b0319) (w 0x164006858b00c5 0x1f12006c0c9017e 0xdd40438331083e 0x664222858b0766)) (q (w 0x29aa006c00f001a 0xa5c55c40638682 0x13720b7c8b5045a 0x87c19f81e303be) (w 0x1c2d186010c3a 0x63614b8370800f 0x18c56082d3000d 0x1c442b083dd07b6))))) (q (q (q (q (w 0x1d9c28d82170eba 0x6661a0836c80c7 0x1c44031844102dd 0x18e1ff82470ece) (w 0x2c6081807b0161 0x29c0c6819900c6 0x1c443ae83ff048e 0x6bc037824480c7)) (q (w 0x40c058816e8207 0xffc123822d052e 0x15bc1de806282df 0x146c0b7847d1112) (w 0x1d9c29a875d0e22 0x6a436e4063842e 0x18e007806303bf 0x1d8403181e903bd))) (q (q (w 0x25cc46d4063801e 0x1e0c3cb816f0a36 0x90407f416f842e 0x6e400680c901ff) (w 0x17c10a895283d3 0xffc00385a908be 0xffc12383750206 0x25a003c78f014e)) (q (w 0xa5c38580310712 0x17c058800680bf 0x91c1d981e90f1e 0x340d1806307fe) (w 0x1e05f80590192 0x1c3cb853502dd 0x2fc00681a3001e 0x117451e40078192)))) (q (q (q (w 0x1de202fc72f144a 0xecc28487e3015e 0x38437640af801e 0x17c00380af0163) (w 0x340d1805900c6 0x1aaa003c0c9017e 0x18c0dc81c901fe 0x2fc00681a300b2)) (q (w 0xe7a02fc0070192 0x1f8c0f8824b0172 0x17c05883b30a12 0x1640078063000e) (w 0x340d180c9017e 0x1c00788bc800f 0x42c0c68120800f 0x17e1ff8783034a))) (q (q (w 0xa5c06f83690295 0x249c45a894312ba 0xffc02f847f024a 0x18e492872280bf) (w 0x18c02f81c90d49 0x2142e185ae815f 0xa5c26a845315aa 0x249c3d688b512ee)) (q (w 0xf2c1e480af08fe 0x18c007805f1046 0x1b9c1ca864480bf 0x1b8c1ca8622815f) (w 0x2c603180af024a 0x114c04285c31389 0x2ac445a8977052e 0x11fc05389270f5a))))))))) (q (q (q (q (q (q (q (q (w 0x3c02f80b1015e 0x34434e405f80c6 0x324003805900be 0x21605f800d0346) (w 0x17c04281150dbd 0x2fc00681a3000e 0x81a003c0590192 0x2172006c58b0766)) (q (w 0x17540c185f508c6 0x22a02fc0fd0b5e 0x25441d384f7069a 0x1c04983b306ea) (w 0x163c29e40858372 0x2c65388950814f 0xecc33680bf81da 0x1c02c80850126))) (q (q (w 0x60450f8506810b 0x1bdc23488f90342 0x3c21f85228127 0x37e42886b28193) (w 0x8e4023805d0cb5 0x2174259830d0102 0x229c14980df08ba 0x1d84064847f0512)) (q (w 0x1a6a02ec00f0126 0x17400780c981a2 0x1b7202ec00f03be 0xa2449f80ed0192) (w 0x17422387610126 0x3bc058405d801e 0x6e41d980418082 0x2fc36a409380ba)))) (q (q (q (w 0x32405380408193 0x1741d985090126 0x10602c8007010a 0xe7a049c1ad023d) (w 0x10404280d1001e 0x18ec1218154814f 0x32604985a7084e 0x60c0fc820110b9)) (q (w 0x136426887ad0192 0x11fc049805f0862 0x23cc0ee809e80bf 0x6bc03780690382) (w 0x1eec40a40038006 0x2882034c11d02fe 0x17c49a830d06ea 0xa541b4800300d2))) (q (q (w 0x34445386ad0526 0x11fc558880b080e 0x34405380630d4a 0x164003805d001a) (w 0x1de2001c0850082 0x1741d9800f017e 0x1944199808080bf 0xa4c01c80c3017e)) (q (w 0x1ac4538097012a 0x17c057847f074e 0x17400683b30006 0x2140208059000e) (w 0x2c407786448007 0xecc0068003088e 0x164003808500ba 0x162003c67d0007))))) (q (q (q (q (w 0xc007875b014a 0x1a7c1c48a6e801b 0xc3ad800d0df6 0xac003c007001e) (w 0x3c0d4804a801b 0x26f434a400f801a 0x12fa020c00f001a 0x3402086950112)) (q (w 0x17aa003c00f000e 0xd3a006c1890b4e 0x16443ca400f9066 0xbc43ea40418eca) (w 0x165c0d3404b85e6 0xcc44a8880680b3 0x1fec1a283ad0a6e 0xa43a9405d8e82))) (q (q (w 0xeb41f8805d00bf 0x201c28b852680bb 0x14dc1d684ff0662 0x1761d683f100ba) (w 0x1ff2031c1330a95 0x1cfc0c280630e26 0x1a5c37986570662 0xeb429b8029000e)) (q (w 0xcc444d875080c7 0x152c0f886f50cb2 0x33c02e80630a6e 0xfc41fa80cd016a) (w 0x2ac1cb405d875a 0xfd429b805d09ca 0x1c37a405d875a 0xa436d40638de6)))) (q (q (q (w 0x2a9a042c6d900d3 0x1c35f409389be 0x18b2053c029013f 0x1b02055c0070052) (w 0x207436740a7814e 0x2c640e86be815f 0x2bc28b87cd06ee 0x163c05840af8b1e)) (q (w 0x2c400380ae8163 0x2be05286c1019e 0x2bc058c0290d81 0x2c435f40a5814a) (w 0x26040148a48815f 0xf1c242855e8163 0x2640088094817f 0xc401984328023))) (q (q (w 0x6c37a40c98132 0x17a431f8466819b 0x38618a891281bf 0x1cd202cc0cf00b1) (w 0x21207ec029000e 0x7fa042c6db000e 0xec445f40ff8bfa 0x177c2f681868207)) (q (w 0x10c44d0842e8217 0x6140618250822b 0x4860188096823f 0x18e2092c51106b9) (w 0xde4055c7290156 0xb0c16382cd1302 0x52e28486388267 0xabc15a80470671)))))) (q (q (q (q (q (w 0x9c4045836282ab 0x4cc0a581b904ea 0x52e05886388267 0xb0c16382cd0266) (w 0x18b422185c48267 0x192427781250c56 0x2234157815507de 0x9c431184ab0a56)) (q (w 0xb344c0827504e6 0x1af428282c3058e 0xde40a541338266 0xb0c16382cd0266) (w 0xb1c16689810156 0x172055c6290586 0x1bc2d0405d8aea 0xffc123899e8267))) (q (q (w 0x297c00480aa8297 0x1d120b7c32702ab 0x26ba0bfc79b14fe 0x53c11140cf819e) (w 0x32c464819f04ca 0x53e20187148197 0x1d143ab80070f39 0x4ec0e2417f82fe)) (q (w 0x9c1394183827a 0xfdc03486ea830b 0x4ec4e740698a3e 0x97a0c4c46110ba) (w 0x26ca0d1c5670fd6 0x23c411341a58652 0x11ac56641a78326 0x726062809a8353)))) (q (q (q (w 0x2b320eec51b1315 0x51c04641df88da 0x1a404286e8811b 0x2162c681a680d3) (w 0x16ba0d3c47513cd 0x19c53c4035806a 0x1a43754067870e 0x7a62b9899880d3)) (q (w 0x129a0f5c80310c5 0x1ec099417782ee 0x12e177804a8267 0x5260f3814902e1) (w 0x1dc34c41718222 0x5413f41e78cee 0x1cac0038708802b 0x8060bb843883fb))) (q (q (w 0x3cc055c0ab0c89 0x1b02102c50f1056 0xa433b4207800e 0x17c3a0420f8cea) (w 0x143414481de80bf 0x85603b8a7c83bf 0x87e1d583b10e1d 0xa110c57704ad)) (q (w 0xf4402e40038852 0x65e1ba819680bb 0x37a112c0a5059d 0x4ac1a540df889a) (w 0x20e0378082844f 0x1dca064c4450191 0x1dfa116c77f088a 0x295a117c795088e))))) (q (q (q (q (w 0x6c432822f15d6 0x8c622c8029067a 0x6a211cc0290d0d 0x89438241a9850a) (w 0x1aa211fc0290956 0xa4368823f08ae 0x2a12118c2390462 0xa439b4239846a)) (q (w 0x1052121c749047f 0x1c39c413b8276 0xc35442458052 0x27c36840038d2e) (w 0x110c020852a813f 0x1dcc1ef878b0b8a 0xdec28187430a02 0x802020c6d10eaa))) (q (q (w 0x414586857b0b22 0x1c6414f837b0a56 0x1dfc27384e309be 0x1062b286d10082) (w 0x8061a283ab12a1 0x2a0a123c0c50cc5 0x8c43cc4249808a 0x116c12d424d8082)) (q (w 0x1db415f4257867a 0xf0c1df82571382 0x25403e80710f46 0x1d9419e872b0f16) (w 0x9343b28879049a 0x3bc08d40718d0e 0x82e10589c880fb 0x276a02ac10500a9)))) (q (q (q (w 0x1794482424d8666 0x27ac010884484af 0x165c078425b89ee 0x4dc42c884681e3) (w 0xcd4023808084c3 0x1f6022807c808f 0x12cc25b813f0215 0x214096819c8103)) (q (w 0x2160d082090a16 0x42e1d683b51301 0x2602096c20900d1 0x18e20cec3d107aa) (w 0x95a132c007072a 0x1c11f40198032 0x7b60f68136847f 0x1e52109c21300d1))) (q (q (w 0x1c43a142678b12 0xa4038426b8eaa 0x1d44137c73f00e3 0x99e133852b06f2) (w 0x9e634c80290d2d 0x133c17f82ad009d 0x2aec135404f8342 0x99e13385931356)) (q (w 0x1e5400380290e7d 0x1e4a141c7510503 0xa0c3c942818502 0x8c435f428384ce) (w 0x1542bc42858d82 0xa1414382c1008a 0xec407840558662 0x7c514405580aa))))))) (q (q (q (q (q (q (w 0xdd400483ab06be 0x165c1ba80cf0516 0x92403e847a819f 0x165c05281a111ae) (w 0xa0c02a80cf050a 0x33e052826a80ab 0x3c634c82310d2d 0xdd413882730f21)) (q (w 0x15602a8283019e 0x1d5413582650da1 0x2144c1424980d2 0x1a4124858d0412) (w 0x2adc05140858506 0x996122874a8413 0x29a138c0fd0e8d 0xa0c114858d1012))) (q (q (w 0x41c056817a850b 0x8fc3a440ad8926 0x2c616680b0820f 0x694027808b04b2) (w 0x89c05687cb08d2 0x29c40e8101143a 0x6e414288f10326 0x8a4141858d010a)) (q (w 0x21ec16e8014809f 0x7cc2a84015928e 0x7040378426810b 0x2b61bc8528814f) (w 0x28aa0bdc0410ec9 0xc0c1538a4b011a 0x145438c843911ba 0xb2413b408d820a)))) (q (q (q (w 0x13e45868233020a 0x5da0c9c7f3011a 0x234181852b0ac6 0x138c04987190872) (w 0x23608285150326 0x1b420bbc22b0415 0x236046882f015e 0x214c27f850304d5)) (q (w 0x1614417826a815f 0x28a046c08d015e 0x1bd2057c3eb0702 0x1cca0c9c6f30052) (w 0x2ec04a420b86f2 0xebc1db8154844f 0x8fe3e9804082ab 0x37623080dd139d))) (q (q (w 0x1cea142c2d100d1 0x2172143c78b000e 0x1dc05941438286 0x394034428b8172) (w 0x73e0e7806881cb 0x1a20e9c1d300d1 0x73403441d183a2 0x22e0dc808a839b)) (q (w 0x1a2044c08900d1 0x1444034428f8a16 0x3ae07580688523 0x1a20d9c1b300d1) (w 0x3b403441c7838e 0x3ce079806881db 0x3e207ac1b901e9 0x6e410840f98372))))) (q (q (q (q (w 0x72e0e580688423 0x1a2106c20d00d1 0x20fc034429790c2 0xa8e44e8068853f) (w 0x1a2154c86f00d1 0x239c03442ad9076 0xb0646c80688563 0x1a2164c96700d1)) (q (w 0x1ed403442cf92aa 0xb76522806885a3 0x1a216fca4300d1 0x6e409842e78c66) (w 0xbae35080688263 0x1a2177c3a500d1 0x11e403442f38dfe 0xbe642a806885ef))) (q (q (w 0x1a2005c1b90015 0x6e442142fd8772 0xae0dc802a85ff 0x92092c12500d1) (w 0x81403440258372 0x6e60dc825a840b 0x1ce2034c97500d1 0x1d5212dc741011a)) (q (w 0x32c0a643058b12 0x32c2d286588197 0xc14295820b0742 0x32e13386c10d32) (w 0x32e06585950e8d 0x1d2a0a6c1050211 0x5ba105c25b0052 0x18840ea416f863e)))) (q (q (q (w 0x224016836303ab 0x2622016c72901e6 0xa0c38040f3956e 0x4ee09f813a860b) (w 0x3f4031c0a500c5 0x1d54031874681fb 0x53209fc09f00c7 0x1dfc28e8b0d09f2)) (q (w 0xcdc16c891511ca 0x4fc55884b5096e 0x3f40fe85530956 0x89404f413f80c6) (w 0x3f43828765027e 0x1484432409f80c6 0x27c3688059045e 0x18c07e87650e0a))) (q (q (w 0xd2413540598aa6 0x1c4052874680c7 0x18c0c9805900c6 0x5940b580590692) (w 0x56c08e821b02be 0x15dc0bb4059842e 0x6842c08956813f 0x4760fd869881fb)) (q (w 0x3b4210413f8dea 0x5ae4788754829b 0x5ac24b88f514cd 0x8ac28d86c101fa) (w 0x3f63a886f50b02 0xeec0da84691409 0x199c578864c82d7 0x198c10a868682ef)))))) (q (q (q (q (q (w 0x196c10a8678844b 0xe411242158d36 0x5ac1d7821502ee 0xb8c19883350642) (w 0xad41578039061a 0x27a20bbc3990512 0x6a41dd8345030a 0x1c4c782a113ea)) (q (w 0x6161ef81770a1a 0x1a6433b80bb1051 0xe64144818503ce 0x6a61d98270830b) (w 0x5da0c2c1850eca 0x6e44f4421584e6 0x8541448045003e 0x3d20c2c1850d5e))) (q (q (w 0x6143cc41b9821e 0x54c0dc84c8842b 0x2634013830305f6 0x96423484090016) (w 0x5dc144821504fa 0x6e60c287530d0a 0x6e410ac93f0f31 0x13120c2c1850512)) (q (w 0x8fc4c784690b0a 0xbec15082a50606 0xa240bb8185011a 0x13dc1a6808a82ef) (w 0x14340bb835d06be 0xcc40b5408b8512 0xb1c13a82af024a 0xa2404582730586)))) (q (q (q (w 0xbe427b82d0824b 0xb34045812502ef 0x1b42045c08b02ee 0x12ec5654125840e) (w 0x5de2c0856b1316 0x5aa0c2c2470d0d 0x31432c416b875e 0x6e60c280070cee)) (q (w 0x53420e80d900e5 0xa242868469127e 0x2764260814c844b 0x284382813701a2) (w 0x8d41cb86a902ee 0x17e41e2879d0a76 0xef411287550d0e 0x14341f683eb0732))) (q (q (w 0x2bd41908329061a 0xcd40dc8289024a 0x4361a2810c82ef 0x5dc0dcc2710ec9) (w 0xdd41948321021a 0xdd40dc41778116 0xc0443142258116 0x692123c4950566)) (q (w 0x4da0d2c1a10b02 0xf74185823700b6 0x60409f405b892a 0xc1c0b5413f8eaa) (w 0x20042b98a2f098a 0xdd4144846903d2 0x13ac4c2416b8116 0x7ac1088884846f))))) (q (q (q (q (w 0x14ec1c6839103ba 0x1c34341dd846a 0x1940c242118cee 0xf140f783e9016a) (w 0x1902032c1a10eaa 0x8940bb806500fa 0x17e2032c1a10512 0x16040d28a1b03ba)) (q (w 0xa2457a839900ca 0x11a40c040658342 0x712032c17700ca 0x1c06c813f03ce) (w 0x5dc1448469127e 0x63c3d382b280fb 0x166426784c5021e 0x4fe47581d8821f))) (q (q (w 0xbc418e803b0e35 0xfb404c801107d2 0x1d5443b8aa30106 0x132424a81b505a6) (w 0x43c11a81dd027e 0x13ac27c80d90f16 0x143420e8acd0842 0xe640bb83750956)) (q (w 0x28e4108828915ea 0xde4032822500fa 0xe3c1dd40838116 0x1dc36b8690821f) (w 0x13f40d581bf0386 0x364087841b0a1a 0x194041846b06aa 0x22c1ba821100fa)))) (q (q (q (w 0x1d5442b8704821f 0xd24087851b02fe 0x89403e82110732 0xa9c02d410f80ca) (w 0x13c40ee81b5048e 0xfa41e2879c80b7 0xe6402d875510ee 0x11ac0878867108a)) (q (w 0x844032807d0106 0x5dc045828915ea 0x196368805b844a 0x19203ec56315c9) (w 0x49202dc05b040e 0x16c045835b05ba 0x5dc0b5863880b7 0xe5c05081ea80cb))) (q (q (w 0x8da041c53b07b6 0xacc0048051092a 0x7c4fa87f1108a 0xa240418065004e) (w 0x22c1ab805b02ee 0x1f42674065847a 0x108427c814702a6 0x2bd40ef846d083a)) (q (w 0x5dc144850d0256 0x1952032c0650a36 0x11c01c86730392 0x1ac0bb82730566) (w 0x107423680f5044a 0x2114013850d0512 0x3640398754804f 0x9c20d805b0512)))))))) (q (q (q (q (q (q (q (w 0x11c1e287ae808f 0x5fc06c806b0386 0x11e112834900ca 0xa24023893f0d0d) (w 0x2adc31883ea80fb 0x2ec48c809b0336 0x1aa4041c3c50332 0x1e743bf83c5031a)) (q (w 0x1f403587550f16 0x100c023893f1472 0x12ac1448065004e 0x21043604027844a) (w 0x144181886302fe 0xa3401082b30526 0x43413a80ef08da 0x23bc27684f30676))) (q (q (w 0x2ad45408845083a 0xa242868349004e 0x8602d822502ee 0x2ad454082f904e9) (w 0x9e010828900b6 0x11e013802100d1 0x24fc20e81cb0555 0x16c144850d08d2)) (q (w 0x8602380270042 0x1b3a013ca8d0f35 0xa243cc8469029a 0x11e04583790042) (w 0x1a9c0b580bb004d 0xd243e184090642 0x843a983750ec6 0x1e641cc808b06f2)))) (q (q (q (w 0x9e04583790042 0x1e6423480730839 0xde401082890a1a 0x36401380470116) (w 0xde40108214804f 0x8614480270116 0x9e342848d0e05 0xd7427b834d0e51)) (q (w 0x1d8c1ba82890a1a 0x27a401281d4808f 0xb40118061033e 0xa2428680431346) (w 0x9c1208347016a 0x84100816f06ea 0x1d8c023821f00ae 0x1a1435380b70cc2))) (q (q (w 0x1a1405e80210156 0x1b3c02287288047 0xb9c55a8204804b 0x20e2013c0210512) (w 0xa240a682f305ca 0xa2415986cf0042 0x20e2013c027004a 0x1b3c0a682f305d2)) (q (w 0x940108289004e 0x8040b782b8804f 0x84144876306ea 0x22941b54025804a) (w 0xb61e18481052a 0x1c0c0cf822910fd 0x19840e281f103f6 0x1ec04d8013007a))))) (q (q (q (q (w 0x9c34286a70d9e 0x1dc35340438046 0x1461e287e0808f 0x9402881510f35) (w 0x2c3be80210f26 0x1d4c3428799004e 0x1c0c06886a680af 0x15e342802700ae)) (q (w 0x6642d5801d0d4d 0x8c3c38727031a 0x843c980250086 0x1e64013800b0efa) (w 0x15c1de87530d0a 0x4941bc86ce8017 0x8e09286cf104e 0x742012c1f30649))) (q (q (w 0x57409a404380d6 0x1c435f4057926e 0x62c011c6c10046 0x18602a875280b7) (w 0x14d40ba81310a95 0x152448d854a80cb 0x1ce0b881d880d3 0x1f63438007041d)) (q (w 0x8a045c0e90045 0x41401140a185de 0x2f603e8676816b 0x3a63a280290ead) (w 0x3d655d82850155 0x1ca082c0eb0c8d 0x145c08080ab003e 0xab4082829f038e)))) (q (q (q (w 0x7e0118abb01ea 0x20c439983a1001d 0x1ce28b867700ee 0x1a62065c0cb0ced) (w 0x7c11f874700e6 0x7c06586f5023a 0x1ce5698022803f 0x32e29a85750a8d)) (q (w 0x1e4360800f05ed 0x42c1cc81f10cee 0x3e1d987330d32 0x75c56c832d1301) (w 0x26c429b85390d82 0x8a007c58b001e 0x28b4468810b03ae 0x8a007c58b001e))) (q (q (w 0x46c01140eb81d6 0x396072802281eb 0x8a076c0ed0045 0x13d40e841058222) (w 0x2c3b8410b89c2 0x43e1758022821b 0x8a088c4470035 0x20940114117822e)) (q (w 0x4760ed89768237 0x19e202cc0590539 0x1a62092c5130f66 0x1c078412b80e2) (w 0x2e409286a90d32 0x4d607282968263 0x127a05ec1310179 0x2f609280bd047e)))))) (q (q (q (q (q (w 0x2ac0038a930e1d 0x18e416182cd058e 0x7c452041258c8e 0xb0c05886388263) (w 0x7f2058c125058e 0x1c4143412580e2 0x51e198816e827f 0xa0a6c2650415)) (q (w 0xdd4081400380e2 0x54e01082fc8207 0x95a033c26d00cd 0x9a400c415d84d2) (w 0x15e0b180568033 0x42a064c3ff0191 0x13d427082a903da 0x58e0ca80228217))) (q (q (w 0x8a073c0e70045 0x684011416b833e 0x406080802282df 0x8a077c0ef0045) (w 0x44c0114045808a 0x8e08c80228227 0x10da03cc079044d 0x9dc055848f04e6)) (q (w 0x3208cc5190c82 0x464320400d926e 0x25c00981c28233 0x2d4082401380f6) (w 0x293c0738222820b 0xc456f40e7822e 0x5de05a88cc82e3 0x9520c0c02b0489)))) (q (q (q (w 0xcc04b4185816a 0x4dc0db80e68067 0x45c0b1805b01f2 0x1cd2073c0b50046) (w 0x3b416f40f980e2 0x8e05a8022822f 0x53a0b1c51b0471 0x524089414f816a)) (q (w 0xf140c6414983b2 0x6360b789568317 0x1bca010c0210459 0x24058418f814a) (w 0xfd41d581468013 0x220cac37507f2 0x40c0ca83d507a2 0xa3c10681348013))) (q (q (w 0x33606686f28207 0xac408180a100d1 0xe12034c535051e 0x34435441358706) (w 0x1a5a0ccc687032b 0x2e434b419f93a6 0x69603887508343 0x694223814d0efd)) (q (w 0x6e416b812a829b 0x4ac197826a8257 0x4ac0c9826a8257 0x67e0d0819e8257) (w 0x68609586f30cea 0x40404a82ad0085 0xa3c081823503b2 0x19dc13581b30a36))))) (q (q (q (q (w 0x6c06681a1017a 0x10e2ba80688037 0x26c0be803901e9 0x45c0f8806b04a2) (w 0x6a034c0ed0142 0x11143a440cd829a 0x9ac014826502a6 0x6e00d81a1019a)) (q (w 0x1cda014c0c10405 0x1b416085a30192 0x134c00880ab00d6 0xb4014861d0366) (w 0x2e4384873b0322 0x1cfc22386970de6 0x1cd402187428023 0x1ce40d086750022))) (q (q (w 0x1a2008c01b0e66 0x130c2b3402d817a 0xa4c23e80f5056e 0x22d4085803901d6) (w 0x40404c80b10866 0xdf411e81d901f6 0xffc0d9851b0a3e 0x1cdc222809500d6)) (q (w 0xb633a802d017a 0xb42bf82131165 0x19d405e809500d6 0x6c37987390022) (w 0x4443a340118342 0x4c446f401b8eb6 0x14d411081750346 0xb6115851b0aee)))) (q (q (q (w 0x9e412983bd024d 0xa0c00d826b02a2 0x6e00880cf0022 0x10e28d810f0141) (w 0xb6545802d0e85 0x19d2034c18f0e85 0xb600d8011005a 0x1d0a036c0bb0321)) (q (w 0x3ec472847d1522 0x10c39b81b3119a 0x4400d8739005a 0x90403880fc8037) (w 0xb600d84ab0022 0x146c0c680490e85 0x4400d8581005a 0x13e404f82608023))) (q (q (w 0x5dc11d8093082e 0x6e2bb822b016a 0xb6095801104d6 0x562021c0450231) (w 0x1260d980b50206 0xb6016801104d6 0x1ccc00884290301 0x1240168743005a)) (q (w 0x4601687430022 0x3d2016c22b0e09 0xfb2024c04501de 0x474094409f815e) (w 0x7040a081c2815f 0x1df4221810c8183 0x33e14a8926819b 0x42402d80490155))))))) (q (q (w 0x12628e80b50806 0x1c0c05280510ec5 0xac3be87530f32 0x1e6c3c987530f32) (w 0xecc1ba824c80b7 0x20441de83c50ec6 0x1864054811f0cc2 0x1dc406e87870e4e)) (w 0x1d4c3cd805f0016 0x2c3b880cf0f42 0x2ae3a9879b00be 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527366406172),(3,139102516093015),(4,1153061707440627872),(5,136354811519096),(6,314473646348532921974772826128),(7,1139543212245655638),(8,17114497145),(9,29140413784069),(10,802221719300356454291347898377),(12,32039855012066195602448405),(13,140204712976577),(14,1010193228122421062063626649629),(15,16980582486),(16,9298244507117942677609),(17,15503589512),(18,35738087759892),(19,1117018615964434484),(20,436899197473005597),(21,139103723774005),(22,140204645539904),(25,39034340671495),(26,3911029531088892821543),(32,16913473761),(33,15503270014),(34,1122437),(35,1116958681842524181),(36,1144046262251462849),(37,468430991934496847),(39,1144053406526021744),(40,572019281996030039),(42,123708011126896),(43,572014334193311791),(44,4686022500404802879535),(45,9372063014101489025077),(46,1148557008301678808),(47,139104865648760),(48,1117016415598936150),(49,2064469),(50,348491518001465400756475900810715731574837),(51,262472003489934794403223273493),(52,123709285892160),(54,508960089374433305),(56,712789),(57,15973802213),(58,572019281995980887),(60,53332018438169),(62,8120885272),(64,2292184664061653044444680373518352),(65,21103766325433756459092414555660386310),(66,382841706414252057),(67,1139543211977121997),(68,117107988668468),(69,15369347237),(70,2040039),(73,16443228326),(79,2150175603745092470993302069706780),(80,15369470004),(81,262471399174598936929398964252),(82,16980385985),(83,247607957346947703477348016134),(84,14905541226988472623148),(85,345768926657374898314266779212062598275097),(86,16711983317),(87,314470019349523999667450642460),(88,132),(89,292763115857379348),(90,1892519),(94,532513),(95,572019281593229374),(96,262462633466142923903941705748),(100,4464575992126815543303),(101,9408979022453854183644),(102,9150621005580275163241),(104,35737684910105),(105,161635054764071),(106,1117016417612955768),(107,213861857525859),(111,4021840609816753848364),(112,4169459613798752854093),(113,1315106069726666756),(114,11611185204),(115,1040456871201275957),(116,139654957006974),(117,11074052148),(118,15369281588),(120,123709286195228),(121,172881056634407381060016889311419118747680),(123,2150098845719558013830939430526982),(124,123159530176599),(126,140195249438784),(127,15089724916209562255388),(128,1433767),(129,16979959860),(130,127005405511816),(131,139103522725988),(137,11812520100),(138,98531513050719486512644174),(139,15369142324),(141,132504104517768),(143,508942496047505425),(144,21442154627079),(146,8120885315),(148,32038895677780574146494492),(150,139101174472756),(151,279807395833728110513388732462),(153,14499438108649850052614),(154,53882311630898),(155,12483674284),(157,468429893160804397),(159,8121049175),(161,38387859393793699971702821),(162,4169459613796068098093),(163,15101280465),(164,1107989424128704676),(165,3837386693622905561120),(167,15504023750),(170,1139542661952872654),(174,32039855012066195602448388),(177,140200283308198),(179,508963937866604583),(181,12953460881),(183,16174817457),(184,382835108002078727),(186,633902378470275652120437309614),(188,131957436235919),(189,16913473632),(191,17046683732),(192,1139477233024032821),(193,29140346839060),(194,127002116603991),(196,4686017992406457950253),(197,572013784035155975),(201,139102449565760),(202,138542827610137),(203,1099002018432434381),(204,16911966261),(205,572010484829118496),(206,1148541615004549206),(207,954809304853422105),(211,77380661434359820077097153),(212,1139532216054784096),(216,14351972260597132320786),(217,1466420),(220,15033376864),(221,31435797993673398306627605),(230,103365100077108),(231,1098981675118133300),(233,1098976176620339252),(244,1148557009375371469),(250,14905446628856040898589),(260,17614238570642527759756376763237924892),(272,140204712779969),(273,12953575596),(279,1135039062928728169),(280,123703179010133),(281,1564844),(287,2040033),(289,139103523471460),(292,16912425012),(301,116556286443604),(304,77078024051996352979517612),(305,15089733919008555704326),(306,139103656943718),(307,16711688304),(309,2064596),(311,131955623329879),(312,139103254290528),(316,16980279324),(319,1459212463857246212),(320,136355548889175),(325,292763115857354777),(327,16980549684),(328,16443416628),(331,134153036398644),(332,1468229559387799623),(333,1468220762757849094),(334,572024230469156911),(337,136905708208180),(342,139100905914420),(351,15053020595190753755202),(354,69826370871355),(356,16442359860),(357,1040422781911310423),(359,139101174267956),(362,3910998008641085620268),(383,864796144500572213),(386,16107044928),(398,277330608654923736974124138512),(405,9408979022453518598337),(512,7674714826158011170956),(516,9335169515514951745656),(523,14161526950),(554,46731391901721),(590,140203236565167),(593,1144046262788341934),(680,382838957635182617),(718,2435051291319650533380),(721,1787965337157812228),(722,508960090381033489),(723,1751958533056086060),(724,1823994134176776196),(729,3252489),(730,3318025),(731,9335137974922853712048),(733,3219725),(735,3186959),(744,3350821),(745,3186983),(747,3252519),(751,1769972931565568044),(753,1783483730447679532),(754,14352044320389790793794),(755,1819512527466643500),(756,1842030525603495980),(759,3285297),(762,14499618272979467206722),(763,14794766178158820032578),(773,3318085),(774,3099395315889445421062),(775,3187015),(777,3252551),(778,3318087),(780,14942340130748496445506),(781,14647120165776485146642),(782,14610298737421724516418),(783,14757800630218742456338),(796,2064516),(803,1081430),(815,292758716737069073),(820,200118431785009),(837,1148557009375518913),(842,139103322153108),(901,544992186539229222),(905,292763116058705949),(914,633901773896676373164203933900),(916,16644079736),(964,454899300049461268),(976,1116958682648125493),(980,17181942009),(984,9445881522748330311893),(991,138549270413376),(1003,141295700869184),(1004,17114833145),(1008,572019281996005463),(1009,9408979022453115945148),(1020,1153060608666992819),(1021,139104663568468),(1023,262470492037476332793191841836),(1027,633901773896676373164203933905),(1037,69825498669118),(1075,135805055565988),(1086,9150125543098461863989),(1100,139104932864213),(1105,69825297096763),(1116,1144046262788087982),(1144,139101174472878),(1145,88255274473445787856699396),(1149,1148557009844371552),(1151,16712081633),(1159,123314603042287727034376258),(1160,69826371133531),(1169,14942159953224739758086),(1196,468429892825489444),(1206,4501496501875354517541),(1226,122408425186410819356295234),(1247,139104933036273),(1254,15053034108739421585474),(1258,53329870954521),(1261,8302034753247350751377),(1266,292763116192899092),(1274,127008962683044),(1283,508960090515251217),(1318,454892702778163205),(1319,127006345150630),(1322,10847153946333888954374),(1343,2040021),(1352,140204713033921),(1358,9445818456959444811989),(1364,53332421533776),(1371,53332622811168),(1373,16980582641),(1396,17593863905287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x198419980d513b5 0x1d8c1d98375023e 0x1dc4169868501c2 0x33405587a10016) (w 0x1e6c23f805f0d0a 0x1e643a9802b0efa 0x1df403a805b0f26 0x1e6c3c987990056)) (q (w 0xac3cc405b8ea6 0x39a03ac7530efa 0x1982021c5530086 0xbb425983190802) (w 0x11f40bc817308ba 0x33439288070ec6 0x2a440ba87b10016 0x17c3fd8535014a))) (q (q (w 0x1d4c3cc80710fae 0x1c0c11585530f26 0x10a41cc800b8a36 0x1022055c05b00ea) (w 0x1c0c3cc800b0442 0x2e02d80750852 0x1d0419e80ab10f9 0x252005c7530016)) (q (w 0x1a14023c0c7008e 0x2e02d88fb0016 0x1e6202dc08b04c1 0x314574400b8016) (w 0x404022811a80eb 0x1e6438188f10e52 0x1c0c0b7822904be 0x22c2c687988117)))) (q (q (q (w 0x2a72045c7030016 0x2ae02f83b30b16 0x11e34280470115 0x17c055808701a9) (w 0x11c3b1800b010f 0x122c2af400b8f32 0x168c2d485e30152 0x1d5201dc03b007a)) (q (w 0xf6005801f803e 0x1cfc3a280510e71 0x2c038808d14fe 0x29fc3ec8742808f) (w 0x1c400580470117 0x29fc07c4047807a 0x2c0238747011b 0x11c11f800a808f))) (q (q (w 0x2a610483e8808f 0x1d0a055c0450161 0x145c4df85250a06 0xf4038800b008e) (w 0x161453f826a807b 0x2e0058047007a 0x6c201ec13d0289 0x172406b84dd1552)) (q (w 0xf1c2ac404781c6 0x1cc34e40cd890a 0x9943bf40cf8d3e 0x1aa4003869881ab) (w 0x3be05286f481bb 0x2c0c181430389 0x10bc01a843081eb 0x3be0778754806b))))) (q (q (q (q (w 0xf623f803d01e9 0x135426c80590069 0x3f43ab405988fe 0x35405a82ca81eb) (w 0xb5440d40f98016 0x281c0c384b9121e 0x17a42f380df132a 0x169206fc5df0bda)) (q (w 0x2042af84b3139a 0x3f623e80ce81f7 0xc5403682d501f6 0x37e2f480df0576) (w 0xfa407dc08f006d 0x26540698299026a 0x183c06b890f00a6 0xc6418a85bf0ba6))) (q (q (w 0x11c2e485cf0ba2 0x29c00b806f01c6 0x6b42a881bf0382 0x2ba00bc533019a) (w 0x37c00b81f701fa 0x1d640528772802f 0x1dfc052875a808f 0x1d1a039c04700e6)) (q (w 0x5e00b80a581de 0x33c45c814f0d39 0x154c25589d50d3e 0x11a053c01702b6) (w 0x1cc25188b9029e 0x12ac00b815b014e 0x243c25c40178aa6 0x7dc0e04047825e)))) (q (q (q (w 0x265400e4073835a 0x1b403985e90bce 0x169200ec0770176 0x11c209818705b6) (w 0x17b42f487ff025e 0x87440d406d8bbe 0x70426c806d014f 0x742ef81290bfe)) (q (w 0x1401f809680db 0xd4c002c4dd0c3e 0x61c25c84110816 0x25406283e307ca) (w 0x17942fb85b30bd6 0xfe0e18a4d0c3a 0x2ee04d80390209 0xb8413d840d0009))) (q (q (w 0x17bc2dd85b5009a 0xf8c0c385ed0be2 0x12e40be80bb018a 0x206c01f831508be) (w 0x30434f88a301b2 0x14cc52681c10386 0x7400b806d035a 0x1d40c34005890a)) (q (w 0x177c2f685e9008e 0x177c2d485ff014e 0x6f40f2403f8bce 0x171c256809d0832) (w 0x6b42fb815d013e 0x36405a8112808f 0xfb425c895902fa 0x11e023831508be)))))) (q (q (q (q (q (w 0x34c14c8053006d 0x184c2d185c1009b 0x14e30e85f50bae 0x16fc2e9860f0099) (w 0x17b42f58133009b 0x1d622f84b9030e 0x23c06283e500a6 0x14cc03f855d008e)) (q (w 0x1ec037803f0d3e 0x7400b8485000a 0x14c18a8074808f 0x155c50380a9011e) (w 0x1bc03f801d008e 0x5c242800500f6 0x2d428e8438808f 0x181a029c13507fa))) (q (q (w 0x104c13f860d009a 0xe2c04784ad09ae 0x78402983e907ce 0xaf41e0881b140e) (w 0x6b4299869f008e 0x1fc03d806f007e 0x5c23e8485000a 0x3340364005803a)) (q (w 0x11e0e084d5035a 0x16940c3840b0969 0x19c05185f109ba 0x6fc2ac83c1132a) (w 0x38401f81ad0a66 0x11c037807b00fe 0x20200ec01d015e 0x2fc0668a0703c6)))) (q (q (q (w 0x1400e83c7061e 0x25b40df4005802e 0xfe26c81ba803b 0x702002c0050149) (w 0x186426a85fb03fe 0x48c05f829d1036 0x1361f28094808f 0x14c40e080ff121d)) (q (w 0x12dc026855909aa 0x48c4ea804702be 0x5b2023c48701c2 0x19a404c8031005e) (w 0x58401b402f813e 0x23c1f28167096e 0x98c3098299005e 0xafc30e84130c7a))) (q (q (w 0x157c00c84d10c32 0x38405f829d1036 0xbe03b807f090e 0x742aa80fb0151) (w 0x186c01f81ff0532 0x642fd82630c26 0x1fc30c82bf0c3a 0xc3c488806f00ee)) (q (w 0x5a40af84b5096e 0x384023802f02ca 0x1405284870246 0x6c3ab4005802e) (w 0x1bd400287550e96 0x5e0688698800b 0x13c37a4005800a 0x1400585530033))))) (q (q (q (q (w 0x5c00280f50eaa 0x13c37940058e9a 0x11240248748803b 0x1437a80190956) (w 0x154c3aa874b0e1a 0x1d22017c0170016 0xcac2248155034e 0x1bd407a868b0aee)) (q (w 0x1d5c00885090a32 0x1d54017800b002e 0x1638680050e96 0x12407380450c71) (w 0x154c38280550956 0x2c06a80f90372 0xc606880dc805f 0xbe005826b005e))) (q (q (w 0x100c24e805b13e9 0x2d402184170126 0x1e741358705005a 0x140c080d5005e) (w 0x60413580310016 0x39a002c00b000a 0x6425580490156 0x154c00b800b0dea)) (q (w 0x5c37a40198056 0xac00c87570036 0x4da00cc00b01aa 0x2d40218163093a) (w 0x6c0cc87048037 0x643aa802f0f3a 0x2c002813901aa 0x664ea8698800b)))) (q (q (q (w 0x3a41e287e10039 0x6403880070022 0x1d3200cc00b000a 0x1c00b401b827e) (w 0x34413c40178016 0x3a200bc019002e 0x5c438540198022 0xae005807f0066)) (q (w 0x294118800700d1 0xbe005802d84e2 0xd42ab803b0121 0x6bc02c8057001a) (w 0x1c4c12584d509b2 0x2e414589e500e6 0x2c3a6807703f6 0x2954244829a801b))) (q (q (w 0x4c26c8031806a 0x17542f386150002 0x63a680250bbe 0x4e01981210865) (w 0x23cc26c81af0b52 0x179c2d385c90002 0x25a000c0250e9a 0x6bc06d80130b3a)) (q (w 0x30c0e081c509b2 0x600080b303f2 0x17542f386150061 0x184c31a40138bbe) (w 0x10bc17a8115079a 0x156c2af84d10a62 0x4a012c48b0436 0x41ff802b0f12))))))) (q (q (q (q (q (q (w 0x3434c4001810a 0x1c0cf400d805e 0x36005802f001a 0x8c403f80250001) (w 0x2c00d8271001a 0x60028017005e 0x3c2006c00f0ea1 0x41c006800701a2)) (q (w 0x4222844704e2 0x1400b802f0016 0x2c092870c8003 0xbfc03240018002) (w 0x6740f4819709da 0x15d40ab814707e2 0x1d5c06587e300ba 0x1c28481a906ea))) (q (q (w 0x904005801904e2 0x5c0008429005e 0x1441824001800a 0x1aa403b8082801b) (w 0x1e2c395800d0956 0x1400087550316 0x1aa2006c001032a 0x2dc04a400f93aa)) (q (w 0x7c412e816b0cc6 0x8a401e80590382 0x1cc3b2878b00aa 0x8ba009c00b00ee) (w 0x1efc00940178042 0x1c140058429002e 0x143a181950d52 0x40318001001a)))) (q (q (q (w 0x36000800e800b 0x1c142c187bf0011 0x6543b2800b0022 0x4002879d001a) (w 0x1600887448003 0x261e1804b07d5 0x363a380610de9 0x403e80010ced)) (q (w 0x2e12480018016 0x3b414488670291 0x40400080a10366 0x400580a1055a) (w 0x3e0568001004e 0x73a009c071003d 0x40e940198002 0x8600081cc803f))) (q (q (w 0xa3a012c0010111 0x414840278002 0xbe00081b28057 0xa5a018c0010259) (w 0x415640338002 0xee00082c8806f 0x3b201ec001059d 0x4075403f8002)) (q (w 0x11600080e48087 0x40a023c001022d 0x415140498002 0x12e0bd87988003) (w 0x1d5a002c0050e81 0x19d2008c7530022 0x2f4023806b012a 0x25433b404d801e))))) (q (q (q (q (w 0x2f4023806b00e2 0xf40c94047809a 0x9ac023803f001e 0xa4079400f801e) (w 0x2c201ec3c50336 0x10c00f403f804a 0x191c00fc02b004a 0x1a62015c02f0e66)) (q (w 0xac3a3867700f2 0xc40b785b68057 0x940218020808f 0x1fe400c40218162) (w 0x11c111804508e2 0x9601880270b1a 0x9e015807d0d09 0xa401e865f0639))) (q (q (w 0x2adc1f580dd0053 0x1dcc06380090296 0xf1400380170e0a 0x5e0078429024a) (w 0x2adc1f5802904f1 0x111406380090296 0x5c13582430de6 0x3c0928071078a)) (q (w 0x5e0c280d48013 0x261e2801b0012 0x6e08080370041 0x86017801f0e51) (w 0x8cc527402980be 0xa43cc40318efa 0x2601580270012 0x2aec39f402794fe)))) (q (q (q (w 0x24009802704d6 0x2e00587988013 0x2c00380250f25 0x1d02012c02b0012) (w 0x154c038826b003a 0x9401580090482 0x1dca004c00904ce 0x760078771020e)) (q (w 0x1e6400bc7e1002d 0x1240288030804b 0xf1401280070036 0x1e015802f0012) (w 0x1c400380170e81 0x1e004802b078a 0x14412d401794fe 0x24003851f0026))) (q (q (w 0x1d8a003c0170056 0x1c01581b9011a 0x7444c8242800f 0x2600780070ee6) (w 0x1a52006c2410019 0x1154399400f807e 0x1c05e8699001e 0x1bd4007c6770eaa)) (q (w 0xe40be8022802f 0x85c05e8099049e 0xbc28e80b503b2 0xf7c00680168037) (w 0x1d4a006c51f000e 0xf7c025858b0f52 0x363a8800d000e 0x5200bc68500fa)))))) (q (q (q (q (w 0xcc305809b01b2 0x2f40f881f501ee 0x248c04a4015888a 0x94410c813b0bce) (w 0x8c400a80090496 0x52c06483ff000e 0x240068445017a 0xec00d80d50006)) (q (w 0x1c118813f024a 0xb40054003801a 0x1c001800987be 0x21c0254003802e) (w 0x23fc001800707be 0xa040064003800e 0x1c44c800b8006 0x9bc00580070082))) (q (q (w 0x2001c00d0006 0xb1401a400186f6 0x11fc1ff814b0312 0x3c077400b8006) (w 0x2f4005400d800e 0x147c00e8449027e 0x1c004800d0006 0x11411940038a3e)) (q (w 0x85c12581f10032 0x2d40048a4f017a 0x147c00382310076 0x3400180d5005e) (w 0x1c401087408007 0x1a001c00d0006 0x600185170002 0x2c2001c0710009)))) (q (w 0x44002c02f003e 0x1400140078002 0x4c001c001000e 0x22c000817e800b) (w 0x50006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h62 h64 h75 h78 h79 h81 h91 h92 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2715209 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1527,Z2511,Z3610⟩,⟨Z476,(R Z1735 u36 36),Z2812,(R Z3935 u76 76)⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),(R u121 Z2974 121),Z4075⟩,⟨Z1196,(R u37 Z2278 37),Z3299,Z4153⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1580 91),(R Z2590 u116 116),Z3668⟩,⟨(R u79 Z660 79),(R (R Z1817 u67 67) u107 107),Z2852,(R Z3955 u78 78)⟩,⟨(R u21 Z1048 21),(R u100 Z2043 100),Z3090,Z4094⟩,⟨Z1226,Z2342,Z3319,Z1226⟩⟩,⟨⟨Z179,Z1606,Z2646,Z3823⟩,⟨Z793,(R u101 Z1889 101),Z2899,(R (R Z4024 u20 20) u107 107)⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3199,Z4121⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,Z3384,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,(R Z1655 u92 92),Z2766,Z3915⟩,⟨(R Z904 u20 20),(R Z1931 u166 166),(R u121 Z2931 121),Z4043⟩,⟨(R u21 Z1132 21),Z2166,Z3245,Z4137⟩,⟨(R u21 Z1461 21),Z2437,Z3519,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1539,Z2547,Z3635⟩,⟨Z505,(R u100 Z1752 100),Z2823,(R Z3939 u76 76)⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z2000 101),(R u121 Z2978 121),Z4081⟩,⟨(R Z1205 u20 20),(R u37 Z2291 37),Z3303,Z4157⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u79 Z1585 79) 91),Z2594,Z3697⟩,⟨(R Z697 u142 142),(R u100 Z1857 100),Z2858,(R (R Z3959 u62 62) u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2049 100),(R (R Z3102 u92 92) u116 116),Z4098⟩,⟨Z1232,(R Z2354 u62 62),Z3325,Z1232⟩⟩,⟨⟨Z258,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2658,Z3868⟩,⟨Z797,(R u101 Z1895 101),(R Z2908 u116 116),(R Z4028 u20 20)⟩,⟨(R u85 Z1104 85),Z2117,Z3206,(R Z4125 u107 107)⟩,⟨Z1322,Z2394,Z3488,Z1322⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u37 (R u1 Z1666 1) 37),Z2790,(R Z3920 u76 76)⟩,⟨Z922,(R u101 Z1939 101),(R u121 Z2935 121),Z4047⟩,⟨(R u21 Z1143 21),Z2181,Z3260,Z4141⟩,⟨(R u85 Z1478 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1549 u78 78),Z2560,Z3644⟩,⟨(R (R (R Z586 u11 11) u28 28) u140 140),Z1763,Z2838,(R Z3946 u78 78)⟩,⟨(R Z1036 u92 92),Z2020,(R u121 Z2982 121),Z4085⟩,⟨Z1216,(R u101 Z2311 101),Z3307,Z4161⟩⟩,⟨⟨(R u1 Z91 1),(R u79 Z1589 79),(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨(R u79 (R u75 Z761 75) 79),(R u100 Z1866 100),Z2875,Z3987⟩,⟨(R u85 Z1066 85),(R u100 Z2054 100),(R u57 Z3117 57),Z4102⟩,⟨(R Z1256 u27 27),Z2366,Z3352,(R Z1256 u27 27)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R (R Z4032 u20 20) u62 62)⟩,⟨(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3210,(R Z4129 u107 107)⟩,⟨(R Z1337 u92 92),Z2411,Z3496,(R Z1337 u92 92)⟩⟩,⟨⟨Z463,(R u101 (R u65 Z1692 65) 101),Z2794,(R Z3926 u76 76)⟩,⟨Z927,(R u37 Z1960 37),(R u121 Z2939 121),Z4066⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3291,Z4145⟩,⟨Z1500,Z2482,Z3550,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1557,(R (R Z2567 u58 58) u178 178),Z3661⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R Z1786 u36 36),Z2842,(R (R Z3951 u78 78) u107 107)⟩,⟨(R (R Z1040 u92 92) u116 116),Z2031,(R u121 Z3036 121),Z4090⟩,⟨Z1221,Z2329,Z3313,(R Z4165 u62 62)⟩⟩,⟨⟨Z141,(R u91 (R u79 Z1596 79) 91),(R Z2642 u116 116),Z3765⟩,⟨Z789,(R (R u100 Z1870 100) u116 116),(R (R Z2885 u64 64) u184 184),(R Z4019 u20 20)⟩,⟨Z1076,Z2061,(R u121 Z3138 121),Z4117⟩,⟨Z1288,(R Z2377 u78 78),Z3372,Z1288⟩⟩,⟨⟨Z336,Z1646,(R u101 (R u85 Z2745 85) 101),(R Z3908 u107 107)⟩,⟨Z883,(R u37 Z1908 37),(R u57 Z2927 57),Z4039⟩,⟨(R u85 Z1112 85),Z2150,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4133⟩,⟨(R (R u91 Z1389 91) u92 92),(R u79 Z2418 79),Z3503,(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨Z472,Z1712,Z2803,(R Z3931 u76 76)⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R u121 Z2943 121),Z4071⟩,⟨(R u85 Z1171 85),(R u100 Z2263 100),Z3295,Z4149⟩,⟨Z1511,Z2486,Z3602,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1530,(R u121 Z2516 121),Z3612⟩,⟨Z477,(R u100 Z1749 100),Z2813,(R Z3936 u76 76)⟩,⟨Z969,(R u101 Z1996 101),(R u121 Z2975 121),Z4076⟩,⟨Z1197,(R u37 Z2281 37),Z3300,Z4154⟩⟩,⟨⟨(R u65 Z66 65),(R u79 Z1582 79),(R Z2591 u116 116),Z3670⟩,⟨(R Z692 u142 142),(R u100 Z1849 100),Z2854,(R Z3956 u78 78)⟩,⟨(R u21 Z1050 21),Z2045,(R Z3099 u116 116),Z4095⟩,⟨Z1227,Z2344,Z3321,Z1227⟩⟩,⟨⟨(R u100 Z180 100),Z1608,Z2648,Z3824⟩,⟨Z794,(R u101 Z1890 101),Z2905,(R Z4025 u20 20)⟩,⟨(R u21 Z1083 21),Z2086,Z3200,(R Z4122 u62 62)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2387,Z3417,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z403,Z1656,Z2769,(R Z3916 u62 62)⟩,⟨(R Z906 u20 20),(R u101 Z1933 101),(R u121 Z2932 121),Z4044⟩,⟨(R u21 Z1133 21),Z2167,Z3246,Z4138⟩,⟨(R u21 Z1462 21),Z2439,Z3521,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z1541,Z2548,Z3639⟩,⟨(R (R (R Z506 u73 73) u76 76) u78 78),(R u100 Z1753 100),Z2824,(R Z3941 u78 78)⟩,⟨Z1016,Z2009,(R u121 Z2979 121),Z4082⟩,⟨Z1213,(R Z2299 u173 173),Z3304,(R Z4158 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1586 91),Z2600,Z3701⟩,⟨(R u79 (R u75 Z751 75) 79),(R u100 Z1859 100),Z2859,(R Z3960 u78 78)⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),(R (R Z3103 u92 92) u116 116),(R Z4099 u62 62)⟩,⟨Z1235,Z2356,Z3327,Z1235⟩⟩,⟨⟨Z262,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2700,(R Z3895 u76 76)⟩,⟨(R u79 Z811 79),(R u101 Z1896 101),Z2909,(R Z4029 u20 20)⟩,⟨(R u85 Z1105 85),Z2135,Z3207,(R Z4126 u107 107)⟩,⟨Z1331,Z2399,Z3491,Z1331⟩⟩,⟨⟨Z459,(R u37 (R u1 Z1672 1) 37),Z2791,(R (R Z3922 u20 20) u76 76)⟩,⟨Z923,(R u101 Z1940 101),(R u121 Z2936 121),(R Z4048 u62 62)⟩,⟨(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261,Z4142⟩,⟨(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1550 u78 78),(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z1765,Z2839,(R Z3947 u78 78)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2021,(R u121 Z3026 121),Z4086⟩,⟨Z1217,(R u101 Z2313 101),Z3308,Z4162⟩⟩,⟨⟨(R u1 Z92 1),(R u91 (R u79 Z1591 79) 91),(R (R Z2618 u59 59) u179 179),Z3752⟩,⟨(R u79 Z774 79),(R (R u100 Z1867 100) u116 116),(R (R Z2880 u64 64) u184 184),Z3990⟩,⟨(R u85 Z1068 85),(R u100 Z2055 100),(R u57 Z3118 57),(R Z4114 u107 107)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2367,Z3353,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z1634,(R u37 (R u21 Z2720 21) 37),Z3903⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u57 Z2924 57),(R Z4033 u20 20)⟩,⟨(R u85 Z1109 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211,(R Z4130 u107 107)⟩,⟨(R Z1338 u92 92),(R u79 Z2412 79),Z3498,(R Z1338 u92 92)⟩⟩,⟨⟨Z465,(R u101 (R u65 Z1698 65) 101),Z2796,(R Z3927 u76 76)⟩,⟨Z929,(R u37 Z1961 37),(R u121 Z2940 121),Z4068⟩,⟨(R u85 Z1159 85),(R (R (R Z2196 u11 11) u59 59) u171 171),Z3292,(R Z4146 u62 62)⟩,⟨Z1501,Z2483,Z3551,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,Z2574,Z3663⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1787 u36 36),Z2849,(R Z3952 u78 78)⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z2033 u36 36),(R u121 (R u91 Z3038 91) 121),Z4091⟩,⟨Z1222,Z2330,Z3315,Z4166⟩⟩,⟨⟨Z146,(R u91 Z1597 91),(R Z2643 u116 116),Z3810⟩,⟨Z790,(R u37 Z1873 37),Z2888,(R Z4020 u20 20)⟩,⟨(R u21 Z1077 21),Z2064,(R u121 Z3143 121),Z4118⟩,⟨Z1296,(R Z2379 u78 78),Z3373,Z1296⟩⟩,⟨⟨(R u79 Z346 79),Z1647,(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨Z900,(R u37 Z1910 37),(R u57 Z2928 57),(R Z4040 u107 107)⟩,⟨Z1129,Z2156,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4134⟩,⟨(R u21 Z1449 21),(R u79 Z2424 79),Z3505,(R u21 Z1449 21)⟩⟩,⟨⟨Z473,Z1729,Z2804,(R Z3932 u76 76)⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2944 121),Z4072⟩,⟨Z1180,(R u100 Z2266 100),Z3296,Z4150⟩,⟨Z1512,Z2487,Z3603,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1533,(R Z2537 u81 81),Z3613⟩,⟨Z478,(R u100 Z1750 100),Z2814,(R Z3937 u76 76)⟩,⟨(R u91 Z971 91),(R u101 Z1997 101),(R u121 Z2976 121),(R Z4077 u62 62)⟩,⟨Z1202,(R u37 Z2284 37),Z3301,Z4155⟩⟩,⟨⟨(R u65 Z67 65),Z1583,Z2592,Z3689⟩,⟨(R Z694 u142 142),(R u100 Z1851 100),Z2855,(R Z3957 u78 78)⟩,⟨(R u21 Z1052 21),Z2046,(R (R Z3100 u92 92) u116 116),Z4096⟩,⟨Z1229,Z2347,Z3322,Z1229⟩⟩,⟨⟨(R u100 Z183 100),Z1609,Z2649,Z3854⟩,⟨Z795,(R u101 Z1892 101),(R Z2906 u116 116),(R Z4026 u20 20)⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),Z3204,Z4123⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2388,Z3441,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z404,(R Z1657 u92 92),(R Z2777 u62 62),Z3917⟩,⟨Z920,(R u101 Z1934 101),(R u121 Z2933 121),Z4045⟩,⟨(R u21 Z1140 21),Z2168,Z3258,(R Z4139 u62 62)⟩,⟨(R Z1470 u157 157),Z2444,Z3522,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨Z35,Z1544,Z2551,Z3641⟩,⟨(R (R (R Z507 u73 73) u76 76) u78 78),(R u100 Z1754 100),Z2829,(R (R Z3943 u20 20) u78 78)⟩,⟨Z1021,Z2011,(R u121 Z2980 121),(R Z4083 u107 107)⟩,⟨Z1214,(R u101 Z2304 101),Z3305,(R Z4159 u62 62)⟩⟩,⟨⟨Z87,(R u79 Z1587 79),Z2613,Z3703⟩,⟨(R u79 (R u75 Z755 75) 79),(R u100 Z1862 100),Z2862,(R Z3981 u20 20)⟩,⟨(R u85 Z1062 85),Z2051,(R (R Z3104 u92 92) u116 116),(R Z4100 u62 62)⟩,⟨(R u57 Z1242 57),Z2358,Z3328,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z1630 u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),(R Z3896 u78 78)⟩,⟨(R u79 Z812 79),(R u101 Z1898 101),(R Z2910 u116 116),(R Z4030 u20 20)⟩,⟨(R u85 Z1106 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3208,(R Z4127 u107 107)⟩,⟨(R Z1335 u92 92),(R Z2404 u15 15),Z3493,(R Z1335 u92 92)⟩⟩,⟨⟨Z460,(R u37 (R u1 Z1677 1) 37),Z2792,(R Z3923 u76 76)⟩,⟨Z924,(R u101 Z1941 101),(R u121 Z2937 121),Z4049⟩,⟨(R Z1154 u151 151),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3262,Z4143⟩,⟨(R u85 Z1482 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1552 u78 78),(R (R Z2563 u58 58) u178 178),Z3649⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1782,Z2840,(R Z3948 u78 78)⟩,⟨(R Z1038 u116 116),Z2025,(R u121 Z3027 121),Z4088⟩,⟨Z1219,(R u101 Z2320 101),Z3309,(R Z4163 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1592 91),(R (R Z2619 u59 59) u179 179),Z3753⟩,⟨Z777,(R (R u100 Z1868 100) u116 116),(R (R Z2881 u64 64) u184 184),(R Z4013 u62 62)⟩,⟨(R u85 Z1073 85),(R u100 Z2056 100),(R u121 Z3132 121),Z4115⟩,⟨(R u121 Z1268 121),Z2369,Z3357,(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z334 79),Z1635,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u57 Z2925 57),Z4035⟩,⟨(R u85 Z1110 85),Z2144,Z3227,(R (R Z4131 u62 62) u107 107)⟩,⟨(R Z1340 u92 92),Z2416,Z3500,(R Z1340 u92 92)⟩⟩,⟨⟨Z470,(R u101 (R u65 Z1703 65) 101),Z2797,(R Z3929 u76 76)⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),(R u121 Z2941 121),(R Z4069 u107 107)⟩,⟨(R u85 Z1168 85),(R u100 Z2260 100),Z3293,Z4147⟩,⟨Z1503,Z2484,Z3559,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1574 u15 15) u27 27),(R Z2588 u116 116),Z3665⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1788 u36 36),Z2850,(R Z3953 u78 78)⟩,⟨(R u21 Z1044 21),(R Z2034 u36 36),(R u121 (R u91 Z3040 91) 121),Z4092⟩,⟨Z1223,Z2333,Z3317,(R Z4167 u62 62)⟩⟩,⟨⟨Z152,(R u91 (R u79 Z1598 79) 91),(R Z2644 u116 116),Z3816⟩,⟨Z791,(R u37 Z1875 37),Z2889,(R Z4021 u20 20)⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),(R u121 Z3144 121),Z4119⟩,⟨Z1305,Z2382,Z3380,Z1305⟩⟩,⟨⟨Z373,(R Z1653 u92 92),Z2753,Z3911⟩,⟨Z901,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4041⟩,⟨(R u21 Z1130 21),Z2164,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4135⟩,⟨(R u21 Z1455 21),(R u79 Z2428 79),Z3506,(R u21 Z1455 21)⟩⟩,⟨⟨Z474,Z1732,Z2806,(R Z3933 u76 76)⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1986 101),(R u121 Z2945 121),Z4073⟩,⟨Z1182,(R (R Z2272 u76 76) u107 107),Z3297,Z4151⟩,⟨Z1514,Z2488,Z3604,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1537,Z2541,Z3632⟩,⟨Z484,(R u100 Z1751 100),Z2815,(R (R Z3938 u62 62) u76 76)⟩,⟨(R u91 Z980 91),(R u101 Z1998 101),(R u121 Z2977 121),Z4078⟩,⟨(R Z1203 u20 20),(R u37 Z2287 37),Z3302,Z4156⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1584 91),(R Z2593 u116 116),Z3690⟩,⟨(R Z695 u142 142),(R u100 Z1853 100),Z2856,(R Z3958 u78 78)⟩,⟨(R u21 Z1057 21),(R u100 Z2048 100),(R Z3101 u92 92),Z4097⟩,⟨Z1230,(R Z2353 u62 62),Z3323,Z1230⟩⟩,⟨⟨(R u100 Z186 100),Z1614,Z2652,Z3866⟩,⟨Z796,(R u101 Z1894 101),(R Z2907 u116 116),(R Z4027 u20 20)⟩,⟨(R u85 Z1103 85),(R (R Z2112 u73 73) u107 107),Z3205,(R Z4124 u107 107)⟩,⟨Z1320,Z2390,Z3446,Z1320⟩⟩,⟨⟨(R u1 Z415 1),(R Z1658 u92 92),(R Z2778 u62 62),(R (R Z3918 u76 76) u78 78)⟩,⟨Z921,(R u101 Z1937 101),(R u121 Z2934 121),Z4046⟩,⟨(R u21 Z1142 21),Z2169,Z3259,Z4140⟩,⟨(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1547 u78 78),Z2557,Z3642⟩,⟨Z576,Z1758,Z2837,(R Z3944 u78 78)⟩,⟨Z1027,Z2019,(R u121 Z2981 121),(R Z4084 u107 107)⟩,⟨Z1215,(R u101 Z2310 101),Z3306,Z4160⟩⟩,⟨⟨(R u1 Z89 1),Z1588,(R (R Z2615 u59 59) u179 179),Z3742⟩,⟨(R u79 (R u75 Z757 75) 79),(R (R u100 Z1865 100) u116 116),Z2869,Z3983⟩,⟨(R u85 Z1064 85),Z2052,Z3105,Z4101⟩,⟨(R u57 Z1245 57),Z2361,Z3351,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),(R Z3900 u20 20)⟩,⟨(R u79 Z813 79),(R u101 Z1901 101),(R Z2911 u116 116),(R Z4031 u20 20)⟩,⟨(R u85 Z1107 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3209,(R Z4128 u107 107)⟩,⟨(R Z1336 u92 92),(R Z2406 u15 15),Z3495,(R Z1336 u92 92)⟩⟩,⟨⟨Z462,(R u37 (R u1 Z1678 1) 37),Z2793,(R Z3925 u76 76)⟩,⟨Z925,(R u37 Z1959 37),(R u121 Z2938 121),Z4065⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3263,Z4144⟩,⟨Z1496,Z2475,Z3548,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1553,(R (R Z2565 u58 58) u178 178),Z3651⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1785,Z2841,(R Z3950 u78 78)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2026,(R u121 (R u91 Z3029 91) 121),Z4089⟩,⟨Z1220,Z2325,Z3310,Z4164⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),(R u79 Z1595 79),(R Z2641 u116 116),Z3756⟩,⟨Z788,(R (R u100 Z1869 100) u116 116),(R (R Z2884 u64 64) u184 184),(R Z4017 u20 20)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2057,(R u121 Z3137 121),Z4116⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2372,Z3359,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u79 Z335 79),Z1641,(R u101 (R u85 Z2742 85) 101),Z3907⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u57 Z2926 57),Z4037⟩,⟨(R u85 Z1111 85),Z2147,Z3231,(R Z4132 u107 107)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R u79 Z2417 79),Z3501,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z471,(R u101 (R u65 Z1704 65) 101),Z2802,(R (R Z3930 u76 76) u107 107)⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),(R u121 Z2942 121),Z4070⟩,⟨(R u85 Z1170 85),Z2261,Z3294,Z4148⟩,⟨Z1506,Z2485,Z3560,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1579 u15 15) u27 27),(R Z2589 u116 116),Z3666⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1797 100),Z2851,(R Z3954 u78 78)⟩,⟨(R u21 Z1046 21),(R u100 Z2042 100),Z3052,Z4093⟩,⟨Z1225,Z2340,Z3318,Z1225⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u79 Z1599 79),(R Z2645 u116 116),Z3817⟩,⟨Z792,(R u37 (R Z1888 u5 5) 37),Z2895,(R Z4023 u20 20)⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),Z3198,Z4120⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3382,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,(R Z1654 u92 92),Z2765,Z3913⟩,⟨Z903,(R u37 Z1913 37),(R u121 Z2930 121),Z4042⟩,⟨(R u21 Z1131 21),Z2165,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4136⟩,⟨(R u21 Z1458 21),Z2435,Z3517,(R u21 Z1458 21)⟩⟩,⟨⟨Z475,(R Z1734 u36 36),Z2811,(R Z3934 u76 76)⟩,⟨(R (R Z958 u20 20) u27 27),(R u101 Z1987 101),(R u121 Z2973 121),Z4074⟩,⟨Z1191,Z2276,Z3298,(R Z4152 u62 62)⟩,⟨(R Z1524 u62 62),(R u57 Z2490 57),Z3608,(R Z1524 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
