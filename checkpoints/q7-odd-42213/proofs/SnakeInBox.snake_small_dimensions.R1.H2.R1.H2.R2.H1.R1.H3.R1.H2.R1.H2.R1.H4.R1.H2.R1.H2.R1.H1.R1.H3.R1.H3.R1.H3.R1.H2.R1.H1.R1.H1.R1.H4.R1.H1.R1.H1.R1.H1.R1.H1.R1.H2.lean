import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136352327729216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 8781650092566125265038) (lf 3195139)) (node (lf 113810124972175) (lf 12953460881) (lf 14967070875) (lf 3260747)) (node (lf 47832447000599) (lf 106115557187741) (lf 9076870068535266394278) (lf 3441023)) (node (lf 85837127663781805736230924) (lf 6778691653) (lf 811091) (lf 10604077086))) (node (node (node (lf 13221568645) (lf 1032259) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 14430150867) (lf 3277079)) (node (lf 14161191059) (lf 1387141674136125476) (lf 69825364418591) (lf 3178845)) (node (lf 100615985488019) (lf 9298023808194401632412) (lf 16712016101) (lf 126453501706256)) (node (lf 855771350710796430) (lf 56630687948871) (lf 16712130775) (lf 1032227))) (node (node (node (lf 10134560903) (lf 14362329174) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 972894631594852500) (lf 3162407)) (node (lf 46730922074117) (lf 1396149973036613654) (lf 6913040483) (lf 3408231)) (node (lf 84122774184073) (lf 96114251527134608856825886) (lf 16980484325) (lf 126454038577176)) (node (lf 417827) (lf 647245) (lf 16980599003) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 1032299) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 9076798002144061472918) (lf 3473719)) (node (lf 117110136316053) (lf 16845873339) (lf 1044961022799544484) (lf 3252619)) (node (lf 120407060603027) (lf 12953567420) (lf 16040714415) (lf 125354795368476)) (node (lf 1026915284316102788) (lf 7315496973) (lf 139105000063164) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 1712335) (lf 3293443)) (node (lf 927837190414786694) (lf 3557187603) (lf 68725718605909) (lf 3375445)) (node (lf 47832447049751) (lf 139100906021021) (lf 9076870067985174806694) (lf 83572547584016)) (node (lf 103364630364308) (lf 55531042021381) (lf 2056439) (lf 1376291))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 128655344124076) (lf 14430134419) (lf 3490073)) (node (lf 14161240211) (lf 1387141674136010772) (lf 14967038159) (lf 3211615)) (node (lf 118208171532423) (lf 35738356244511) (lf 893035) (lf 85772107743256)) (node (lf 18144022470681) (lf 127008023044231) (lf 16577650871) (lf 1376323))) (node (node (node (lf 13355835527) (lf 136354743648356) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 52232641372183) (lf 3326247)) (node (lf 46732801122309) (lf 855784546461073558) (lf 1876069) (lf 3178861)) (node (lf 118757524684948) (lf 106115691372703) (lf 16980484269) (lf 138548666662936)) (node (lf 55528894275589) (lf 1679555) (lf 2072701) (lf 117659824472116))) (node (node (node (lf 756683911430455428) (lf 16912466044) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 16711885015) (lf 3277119)) (node (lf 117110136283269) (lf 16845856923) (lf 61029942616163) (lf 3473785)) (node (lf 981871590655615122) (lf 1597507) (lf 16040960177) (lf 10470015004)) (node (lf 56628540137479) (lf 1695823) (lf 8523735135) (lf 15772074038)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 14027432081) (lf 3547567)) (node (lf 936828446616682632) (lf 12550840499) (lf 51132995575837) (lf 3490133)) (node (lf 100615582834835) (lf 106115557073053) (lf 8121032807) (lf 98965710602256)) (node (lf 18144022454295) (lf 954875284410613892) (lf 2056419) (lf 1597475))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 12544200348022960848916) (lf 3326235)) (node (lf 29138736029715) (lf 99517749035156) (lf 1004422578034032798) (lf 3342691)) (node (lf 7896026205551422750854) (lf 69823350956087) (lf 1941739) (lf 98966247473176)) (node (lf 35736342749209) (lf 4765294601) (lf 136905708339416) (lf 15302197348))) (node (node (node (lf 7305658333200028598407) (lf 15772467302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468943) (lf 1540282755446259734) (lf 3375413)) (node (lf 99516339626131) (lf 1107989974220062870) (lf 13134568226422340206660) (lf 3244399)) (node (lf 17044376608787) (lf 864796144299262110) (lf 9298226494919463764140) (lf 11275567132)) (node (lf 125905692598437) (lf 1794243) (lf 68727732019293) (lf 15772057652))) (node (node (lf 86321394720901) (lf 106114751766697) (lf 14564368537) (lf 3547567)) (node (lf 1237015) (lf 35738221977645) (lf 61029808365607) (lf 3219847)) (node (lf 1286173) (lf 811075) (lf 130857723297968) (lf 100066161770526)) (node (lf 96218610196615) (lf 6375989319) (lf 14093884496544365527102) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 6107603027) (lf 3391763)) (node (lf 1543675923) (lf 837769598330101906) (lf 69825364451415) (lf 3424599)) (node (lf 118208171548823) (lf 139100905971885) (lf 128108608659625) (lf 13087408144)) (node (lf 86441664369572614550765582) (lf 6912860231) (lf 1859763) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 14362173526) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1531274456545656852) (lf 3490079)) (node (lf 15944596496389) (lf 34638307581975) (lf 1818832) (lf 3457381)) (node (lf 1261025489527685140) (lf 69823216705591) (lf 1941613) (lf 13087473688)) (node (lf 35736342732817) (lf 1477224662940811272) (lf 2056315) (lf 16644374648))) (node (node (node (lf 1677860873) (lf 16643981419) (lf 1677860873) (lf 1677860873)) (lf 11745419407) (lf 9076798002144061571270) (lf 3506485)) (node (lf 99516339658901) (lf 4094124083) (lf 130307766132933) (lf 3359091)) (node (lf 10404369013426501148690) (lf 4362575905) (lf 13503516619794991923246) (lf 10469531676)) (node (lf 99517413499013) (lf 6241787981) (lf 14020088513050138345532) (lf 105565330604086))) (node (node (lf 918828891648401540) (lf 11879686289) (lf 1794139) (lf 3490121)) (node (lf 30238650343447) (lf 68723570810925) (lf 13208364209916567142438) (lf 3506557)) (node (lf 51129505521685) (lf 1859779) (lf 129757943038128) (lf 116558836432926)) (node (lf 127004935774343) (lf 14966972615) (lf 8389599297) (lf 125357211287616))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 819750800968704134) (lf 1712209) (lf 3227907)) (node (lf 96217938911367) (lf 1466419) (lf 14698569883) (lf 3293515)) (node (lf 47830836371475) (lf 139101174472891) (lf 8781695141208057757862) (lf 3506559)) (node (lf 103914386186389) (lf 5704818693) (lf 811059) (lf 136350046027806))) (node (node (node (lf 10000375941) (lf 1597566) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 14698586323) (lf 3375385)) (node (lf 10403111059) (lf 1387141674136125460) (lf 12913288357382577569822) (lf 3244381)) (node (lf 118208171532435) (lf 9298010295745849426076) (lf 15638241449) (lf 136349106503696)) (node (lf 999886538786652302) (lf 56630687883271) (lf 16712130743) (lf 12080971828))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 117112082825364) (lf 3211559)) (node (lf 46732801155093) (lf 11437260579116744491030) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 119307280507017) (lf 106115691405495) (lf 15906676941) (lf 10201423896)) (node (lf 811043) (lf 745551) (lf 16980598971) (lf 12080144436))) (node (node (node (lf 92919001325701) (lf 1925246) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3506487)) (node (lf 99516339626117) (lf 12819325083) (lf 1062975421309026468) (lf 3375481)) (node (lf 120407194820755) (lf 106115624304816) (lf 1076488969238724782) (lf 126454307012636)) (node (lf 1026919682631049348) (lf 14027432133) (lf 16980476092) (lf 125356540198966)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 14027448465) (lf 3326211)) (node (lf 927837191354310790) (lf 3959873587) (lf 51133398294557) (lf 3391829)) (node (lf 47832446984199) (lf 106115557138605) (lf 1908841) (lf 85771570872336)) (node (lf 103364630364300) (lf 125908377247941) (lf 2023651) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 1744981) (lf 3522841)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 14967038111) (lf 3318163)) (node (lf 118209782210711) (lf 69823350956091) (lf 909419) (lf 86871619387416)) (node (lf 18144022470673) (lf 1035945575865442498) (lf 1117028512710705334) (lf 1597608))) (node (node (node (lf 11208417415) (lf 138553766936676) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 1540282755446358086) (lf 3244331)) (node (lf 86321931657363) (lf 1107989974220161190) (lf 59930162520101) (lf 3342701)) (node (lf 118757524684936) (lf 106115691307167) (lf 139104127590605) (lf 10201579544)) (node (lf 10773132750418740527108) (lf 1794253) (lf 8389615725) (lf 125356405981236))) (node (node (lf 756688309476966532) (lf 106114751783057) (lf 14564384921) (lf 3350935)) (node (lf 6641530511650192507012) (lf 1548349) (lf 57731273482279) (lf 3506553)) (node (lf 981886983952629915) (lf 565315) (lf 15906709713) (lf 10603487262)) (node (lf 10846928735012479320070) (lf 5436465223) (lf 8523735103) (lf 136351656640566)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 1712273) (lf 3383707)) (node (lf 936845489248256140) (lf 12148170899) (lf 68725718556701) (lf 3539285)) (node (lf 118207768879251) (lf 139101174472877) (lf 8121032805) (lf 100065222246416)) (node (lf 34636831121435) (lf 1026932878448541828) (lf 2056403) (lf 14227767331))) (node (node (node (lf 2617319431) (lf 14228111444) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 1531274456545771540) (lf 3440925)) (node (lf 46730922074131) (lf 846776247694688404) (lf 14967054545) (lf 3375461)) (node (lf 1253401) (lf 35738356146207) (lf 1958123) (lf 100065759117336)) (node (lf 35736342749201) (lf 7047012361) (lf 16712122600) (lf 15436415078))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 135804653084887) (lf 3391797)) (node (lf 117108525670547) (lf 9076653868811560468630) (lf 13134568226422340206628) (lf 3285391)) (node (lf 50029859676187) (lf 860289795624386718) (lf 1957999) (lf 98966515908636)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 8389501021) (lf 136351522422836))) (node (node (lf 95118293082253) (lf 11879686313) (lf 136903762026649) (lf 3375433)) (node (lf 17044108140563) (lf 35738221977629) (lf 13208364209916567371846) (lf 3391869)) (node (lf 51129505521691) (lf 1614019) (lf 1071986469257216176) (lf 105563719991326)) (node (lf 127005338443943) (lf 7449862223) (lf 8523849849) (lf 13087801408)))) (node (node (node (node (lf 9463472261) (lf 16644595832) (lf 9463472261) (lf 9463472261)) (lf 483375) (lf 5704933395) (lf 3490067)) (node (lf 82814444134824463330082835) (lf 1482805) (lf 52232909938719) (lf 3473751)) (node (lf 100615582834823) (lf 139100905971869) (lf 16712016103) (lf 116557896908816)) (node (lf 86441664369572064459407374) (lf 6912925767) (lf 1728691) (lf 1925155))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 119311307415701) (lf 3522847)) (node (lf 29139004497941) (lf 1396149973036711974) (lf 14899937488) (lf 3506533)) (node (lf 1261021641035644936) (lf 69823216672815) (lf 68726792429645) (lf 116558433779736)) (node (lf 35736342700049) (lf 1477237857080344584) (lf 8523849851) (lf 16912810108))) (node (node (node (lf 9739988966106397196292) (lf 16644923512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452263) (lf 8191327264458147414166) (lf 3522869)) (node (lf 117108525703317) (lf 4228341787) (lf 130307766132901) (lf 3391859)) (node (lf 87421711769747) (lf 11806208975238779502624) (lf 13503584176538449985582) (lf 13087506460)) (node (lf 125906229502117) (lf 7315529805) (lf 16980590828) (lf 12214362166))) (node (node (lf 1171471) (lf 106114751733905) (lf 6376104027) (lf 3162443)) (node (lf 47830836387863) (lf 68723570810909) (lf 131407277777095) (lf 3539325)) (node (lf 51131384602653) (lf 1613893) (lf 1007715) (lf 117658348077086)) (node (lf 100617059360903) (lf 16040714439) (lf 211114689265728) (lf 126456722931776))))) (node (node (node (node (node (lf 1204357) (lf 12885934144) (lf 1204357) (lf 1204357)) (lf 1035923583082487942) (lf 5436448785) (lf 3252619)) (node (lf 113810124955783) (lf 3691421747) (lf 16846119067) (lf 3342667)) (node (lf 47832446984211) (lf 103916399665309) (lf 9076843046387410583718) (lf 3539327)) (node (lf 846763051944411276) (lf 6778560517) (lf 679987) (lf 138549069316126))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 14295916691) (lf 3408153)) (node (lf 14161207443) (lf 1387137825643986964) (lf 14967070935) (lf 3277149)) (node (lf 118209782145171) (lf 1564735) (lf 136904835899561) (lf 138548129792016)) (node (lf 999903581552459926) (lf 127008023109831) (lf 16577781975) (lf 12215189558))) (node (node (node (lf 13355786375) (lf 15301697636) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 118761551593620) (lf 3227943)) (node (lf 46731190509573) (lf 105015642742935) (lf 15504023779) (lf 3506535)) (node (lf 119307280490633) (lf 106115691405471) (lf 15906676909) (lf 15771828248)) (node (lf 1351717) (lf 12175328519692063703106) (lf 16846119099) (lf 13087703092))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 14564384981) (lf 3522871)) (node (lf 117108525670533) (lf 16845889723) (lf 1062977070777794724) (lf 3408249)) (node (lf 120409073901723) (lf 12953567408) (lf 16040960233) (lf 136349911810076)) (node (lf 1368103) (lf 15906513101) (lf 8523833455) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 1712333) (lf 3350935)) (node (lf 26939175854089) (lf 3691405331) (lf 68725718605853) (lf 3424597)) (node (lf 84022336846697872777953286) (lf 106115557138589) (lf 66527500755045) (lf 86871082516496)) (node (lf 103364630315148) (lf 125907840311429) (lf 2023635) (lf 12214255651))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 51132995510293) (lf 3244315)) (node (lf 1220629) (lf 103366241173668) (lf 14966972575) (lf 3342687)) (node (lf 118209782145159) (lf 35738356211759) (lf 876643) (lf 10200834072)) (node (lf 35736342749213) (lf 963883583311200390) (lf 2039929) (lf 14228455508))) (node (node (node (lf 13355901063) (lf 15301853284) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 1540282755446358038) (lf 3260715)) (node (lf 99516071190675) (lf 1107989974220161174) (lf 55531981545509) (lf 3162479)) (node (lf 118757524668552) (lf 105015911309471) (lf 139104127590573) (lf 86871887822876)) (node (lf 10773348923200854310916) (lf 1695939) (lf 8389615709) (lf 126455917625396))) (node (node (lf 1155085) (lf 12953460911) (lf 136903762043033) (lf 3506497)) (node (lf 7822122132367603810436) (lf 35738222026805) (lf 61029942616103) (lf 3539321)) (node (lf 981886983818403986) (lf 581699) (lf 15906513073) (lf 11275583518)) (node (lf 10847144907794593103878) (lf 6376005711) (lf 8523604031) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 1728595) (lf 3178761)) (node (lf 936845489248256136) (lf 12550856883) (lf 12839492372788972978204) (lf 3359063)) (node (lf 87421443301511) (lf 139101174472861) (lf 15638257893) (lf 105562780467216)) (node (lf 52231030448159) (lf 1630279) (lf 2056371) (lf 14362001443))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 1531270608053633044) (lf 3522845)) (node (lf 46731190509587) (lf 103366241058964) (lf 14899937488) (lf 3391845)) (node (lf 18143619751945) (lf 69823350956079) (lf 1925347) (lf 105563317338136)) (node (lf 18143888220177) (lf 7046995977) (lf 16712122584) (lf 1376363))) (node (node (node (lf 1677795335) (lf 138553901154406) (lf 1677795335) (lf 1677795335)) (lf 12819243183) (lf 122610110881943) (lf 3424565)) (node (lf 117110136283283) (lf 1531963) (lf 13134550210374361710628) (lf 3342703)) (node (lf 10404369013426501156891) (lf 1581121) (lf 69826438291535) (lf 100066027552796)) (node (lf 125906229469349) (lf 1679437) (lf 8389369917) (lf 138550545711156))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 16711884953) (lf 3408201)) (node (lf 30238247673875) (lf 68723839311925) (lf 13208364209916567371814) (lf 3416479)) (node (lf 51129237069845) (lf 1630403) (lf 130857723101360) (lf 10603749406)) (node (lf 100616656707719) (lf 14027448519) (lf 8523849793) (lf 116561118134336)))) (node (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 6107619411) (lf 3522835)) (node (lf 10134659219) (lf 29140480991253) (lf 69825364418639) (lf 3490135)) (node (lf 118207768879239) (lf 139100905906333) (lf 15638257833) (lf 117657408552976)) (node (lf 87421577519247) (lf 5839052807) (lf 1126035161941164210) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 118761551708356) (lf 3178789)) (node (lf 46731190542357) (lf 1396149973036711958) (lf 1769680) (lf 3539301)) (node (lf 1261025489527685128) (lf 69823216672799) (lf 68726792429613) (lf 117657945423896)) (node (lf 303139) (lf 1477237857751449608) (lf 8389615707) (lf 1376382))) (node (node (node (lf 84122371432583) (lf 16912449643) (lf 84122371432583) (lf 84122371432583)) (lf 12819226767) (lf 9076798002144061571222) (lf 3359031)) (node (lf 99516071190661) (lf 12819341499) (lf 1062977070778040516) (lf 3506547)) (node (lf 102815008792731) (lf 106115624304816) (lf 16040911055) (lf 116558702215196)) (node (lf 125906229436549) (lf 6241755205) (lf 139105000063164) (lf 13087719478))) (node (node (lf 87420906365063) (lf 12953460905) (lf 6241869851) (lf 3195211)) (node (lf 30238247673863) (lf 95509714830349899919622172) (lf 131407143297191) (lf 3359103)) (node (lf 85835946946058649289785356) (lf 5704884293) (lf 1007699) (lf 125354929586206)) (node (lf 127005875364007) (lf 16040845519) (lf 3162371) (lf 12885778496))))) (node (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (lf 1035927981531652230) (lf 1513254010252525584) (lf 3260675)) (node (lf 113811198828687) (lf 3959857203) (lf 1126021967331868826) (lf 3178833)) (node (lf 47830836371463) (lf 139100906021045) (lf 9076870068535266164902) (lf 3178881)) (node (lf 86321998758028) (lf 55531042086981) (lf 1666398938913718322) (lf 10604232734))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 14698602707) (lf 3473689)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 14967070879) (lf 3342685)) (node (lf 100615985488007) (lf 35738356244535) (lf 16712016041) (lf 9664708624)) (node (lf 999903581552427150) (lf 118211393151111) (lf 16577781943) (lf 12886278208))) (node (node (node (lf 11208351879) (lf 15772450916) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 1761367) (lf 3309863)) (node (lf 46732801187861) (lf 135801968320663) (lf 1053968771944571074) (lf 3539303)) (node (lf 84122707067016) (lf 106115691372719) (lf 16980484301) (lf 136349643374616)) (node (lf 55528894341157) (lf 1695949) (lf 1135045110511911098) (lf 116560312827956))) (node (node (node (lf 684626317392527492) (lf 16644030584) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751783081) (lf 136903762043093) (lf 3277117)) (node (lf 117110136348821) (lf 12550824091) (lf 1892455) (lf 3449251)) (node (lf 837756402579759250) (lf 12953551024) (lf 16040960209) (lf 138548935098396)) (node (lf 56628540203047) (lf 15906480325) (lf 8523833439) (lf 12214689846)))) (node (node (node (node (lf 106662426886276) (lf 15301640259) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 14027432081) (lf 3416479)) (node (lf 26939175837705) (lf 12282405043) (lf 68725718556749) (lf 3473749)) (node (lf 87421443301523) (lf 139101174472885) (lf 7047274597) (lf 11275468816)) (node (lf 1302559) (lf 125908377182341) (lf 2023603) (lf 12885426211))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (lf 3020201997) (lf 1531274456545771588) (lf 3277083)) (node (lf 15944596496403) (lf 103366241173652) (lf 122610245099679) (lf 3514795)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 1007723) (lf 11275534360)) (node (lf 18144022437905) (lf 1035941177349128326) (lf 25233924200) (lf 14362673238))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 1540278906820018198) (lf 3309867)) (node (lf 117108257235091) (lf 1107986125593821334) (lf 59930162274341) (lf 3211631)) (node (lf 1269787) (lf 105015642808479) (lf 139104127393965) (lf 10469269532)) (node (lf 99517413531813) (lf 1794255) (lf 8389615677) (lf 12080472116))) (node (node (lf 9887797121270329483268) (lf 11879702673) (lf 16711885013) (lf 3522881)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 57731273252903) (lf 3187075)) (node (lf 981886983952621714) (lf 680003) (lf 130857723298000) (lf 98966650126366)) (node (lf 100617059377319) (lf 7449747535) (lf 69826438225983) (lf 12214845494)))) (node (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 5839167571) (lf 3244301)) (node (lf 936845489248239752) (lf 12282388627) (lf 1826911) (lf 3408215)) (node (lf 100615985504407) (lf 103915996946589) (lf 136904835916005) (lf 9664225296)) (node (lf 86441664369572614550798358) (lf 5839118407) (lf 1859795) (lf 15301640227))) (node (node (node (lf 2617368583) (lf 126458199326806) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 12544200348022960848916) (lf 3440927)) (node (lf 46732801122323) (lf 1499191) (lf 1818840) (lf 3424613)) (node (lf 10330320810210796666888) (lf 69823350956063) (lf 2056427) (lf 10201096216)) (node (lf 35736342732825) (lf 1477237857751449668) (lf 16712007896) (lf 1925288))) (node (node (node (lf 1677795333) (lf 15436071014) (lf 1677795333) (lf 1677795333)) (lf 12819226791) (lf 122609976533143) (lf 3473717)) (node (lf 86321931657349) (lf 4228358203) (lf 13134568226422339960868) (lf 3482023)) (node (lf 10404369013426366930962) (lf 35738356260897) (lf 69826438291503) (lf 105563585773596)) (node (lf 125905424130181) (lf 5436448837) (lf 68726792364093) (lf 12080627764))) (node (node (lf 112711552868493) (lf 12953460909) (lf 1117012018962530456) (lf 3457353)) (node (lf 47830433718291) (lf 33538661785629) (lf 13208337187768711561254) (lf 3441021)) (node (lf 51131384569883) (lf 1728707) (lf 130857454665904) (lf 13087522846)) (node (lf 127005875314855) (lf 14966989007) (lf 8523817025) (lf 117660629778496)))) (node (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 5839151123) (lf 3211543)) (node (lf 10403094675) (lf 33538661720085) (lf 52232641437727) (lf 3539287)) (node (lf 118209782161559) (lf 7084401006900703232156) (lf 136904835915945) (lf 125353990062096)) (node (lf 122608365592731) (lf 6912794631) (lf 16712130791) (lf 16912449571))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 118761551708308) (lf 3309861)) (node (lf 29138736029701) (lf 1396146124410372118) (lf 1859683) (lf 3359079)) (node (lf 1261025489527668744) (lf 69823216607263) (lf 13429788191944845393964) (lf 125354526933016)) (node (lf 319523) (lf 1477237857751433224) (lf 8523833435) (lf 100067638165556))) (node (node (node (lf 92919001325703) (lf 16913358972) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 9076770979996205891734) (lf 3408183)) (node (lf 117108257235077) (lf 12685107355) (lf 1062977070778040484) (lf 3539315)) (node (lf 120407194837147) (lf 106115624304816) (lf 16040911023) (lf 117658213859356)) (node (lf 810742502202318980) (lf 7315628109) (lf 16980590780) (lf 116560447045686))) (node (node (lf 96217938927759) (lf 11879653521) (lf 6376087635) (lf 3244363)) (node (lf 47830433718279) (lf 106115557187765) (lf 9076870068535266394310) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 6778626117) (lf 1007667) (lf 126454441230366)) (node (lf 127005338427527) (lf 16040714383) (lf 3187075) (lf 15772155968))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb26164858f05a1 0x38c0ec83170569 0xb4614782cc83b3 0x21ae07181d30569) (w 0x1ad2436c4170899 0x1a54228486f8dea 0x4f4438c6230c26 0xa1406182a290e7)) (q (w 0x21de37f869490eb 0x1bfc32e48798ce6 0x21ee15e86230cbb 0x30c43ec2850272) (w 0x1bce37a86f290ff 0x17f42ff863d0399 0x166428048818002 0x40409c48838b1e))) (q (q (w 0x15040158392910b 0x17042ed843d087e 0x21dc31148878846 0x4f4445c44d1113) (w 0x1614226488d80b2 0x176c2c9843e911f 0x224e14282bc9123 0x105c21948958212)) (q (w 0x1bf637f86fc912f 0x226620b8109089d 0x116e22d858d08c1 0xbcc230c0bb0545) (w 0x15043e5489b8b0a 0x1504413489d8faa 0x16242ed489f9062 0xd141a582289143)))) (q (q (q (w 0x228e26084f2868b 0x1a22452c0e1087d 0x10c4453c6950dfe 0x10d2218c4170896) (w 0x105c22588a9914e 0x184c36c85869157 0x195637386548c27 0x1b0c36cc6d70d35)) (q (w 0x22be32e8650915b 0x160426a48b18576 0x22d637a868a9167 0x1e9c40085250ff1) (w 0x1a36373868c916f 0x18ce0c084370c66 0x8a245cc4ab08b9 0x22ee0e781d5108e))) (q (q (w 0x8a230fc61f0219 0x9f41b348bd84e2 0x230614282a4917f 0x20ba461c5a11081) (w 0x178a462c7d301c2 0x1aac34148c78a82 0x232610e83c50c9e 0xb3a465c5a10b69)) (q (w 0x168c2da48cd83ea 0x234614982ae919f 0x9f41af48d381aa 0x235e18785de91ab) (w 0x1b92458c8b11181 0x10fa46cc6530dea 0xa1445848db8842 0x23760fa82c89163))))) (q (q (q (q (w 0x1352028c1f500a1 0xc6c2ef48df8b06 0x238e2e1822891c3 0x194a472c2370451) (w 0x206c00748e78dea 0x23a62a385e29037 0x23ae34886af0cb1 0xa14476c435054a)) (q (w 0x1ae436b868e91df 0x23ce26a843511e3 0x23d60fb85a70a0d 0xb2247bc31b055d) (w 0x1abc34848f983de 0x75413e82188d23 0x23f629c85e291f7 0x10d447fc8b50dc9))) (q (q (w 0x240e11d82289203 0x1afa482c4ab08b5 0x241e35986bf8dfe 0x24262c6859b059d) (w 0x10d2485c5410ae1 0x193c10e490d8b0a 0xb7412b83528c9f 0x244613e8364921f)) (q (w 0x244e2a482730af1 0x197a48ac5890bbd 0xa1432982bd0c1e 0x1ddc00749179182) (w 0x24662d482ce8eef 0x3a47bc28f11ed 0x208c3f7811b0222 0x247618a83669237)))) (q (q (q (w 0x1bda32ac6550ded 0xcc415d491f8dce 0x17162e2859c9243 0x1a62491c5850545) (w 0x180a380c7010dce 0x432589258dc2 0xc1c18c8228924f 0x4492867e9253)) (q (w 0xa141504925878a 0x24b614782b09257 0x24be34586f50ce9 0x57c2434931876e) (w 0x24d614282ba9267 0x24de184831d0451 0x1342305c60d0c15 0x1ad4217860d8b02))) (q (q (w 0x8a2307c60f0d16 0xac4157834d047a 0x1a7235ac28f05a2 0x24ee33189398d5e) (w 0x23da468c0d111a1 0xa54114493d81a2 0x250607188f6927f 0x16724a1c3311269)) (q (w 0x167c2d949458b82 0x25261a18360928f 0xd8a4a5c3810ff1 0x105c225494d85d6) (w 0x16c623385b0929f 0xafa4a8c93b08a1 0x1abc33c49539276 0x18ae308862a8cf3)))))) (q (q (q (q (q (w 0xd9c1b283110689 0xd14180836092ab 0x255e4aa82710452 0x1d4a4acc381085d) (w 0x1a3437b495b817a 0x181430180008d1b 0x1816312813e8c07 0x1bde12b825306bd)) (q (w 0x257615285850865 0x15424afc4030add 0x15462b8857707ca 0x17124b0c15d0349) (w 0xe043e545c5884e 0x25961c087e292c7 0x24fe0fe893f0599 0x16724b3c28f0559))) (q (q (w 0x1844332496985ca 0x25ae0f982288ccb 0x196a4b6c0c31181 0x9ec1ae46118c22) (w 0x249e493821c8cb7 0x8724b7c1db12cd 0x19fc1e2464b8c96 0x25c617f82288cff)) (q (w 0xc1618b83050451 0x18924b9c053027d 0x19d2329c6530dea 0xa4157497590de) (w 0x25e611e82ae92ef 0x21fa4bdc0c30549 0x19da4bec0f9067a 0x2606313897f8dae)))) (q (q (q (w 0xa624adc0c312b5 0x24bc21a40a7814e 0x261602c870e9307 0x18924c3c54d09bd) (w 0x17f40004989916a 0x21dc32845fd8bfe 0x2214444844e8bff 0x113a4c5c4170202)) (q (w 0x2624219495392a6 0x6f40e0897a931b 0x264619782c0931f 0xee24c9c0fb0ee1) (w 0x13824cac44306f6 0x16142274997871e 0x266e05f813e9333 0x24a4c0c9810279))) (q (q (w 0xe3c222427984f2 0x267e0ad80aa933b 0x19404a49a181a6 0x26960af81889347) (w 0x51a4d3c0530779 0x24ec22749a980a6 0xc2c4b8493b8586 0x26ae11e832092e3)) (q (w 0x16da4d1c27f1345 0x22bc15149ad88ea 0x2f40db898a935f 0x26ce37f86b29363) (w 0x26d619e81091275 0x26de2bb83e50ae1 0x26e6279857b0be1 0x26ee1cd84a108a1))))) (q (q (q (q (w 0x26f6227858109e5 0x225a4dfc0bd0ea9 0x270e05e89c18926 0x11bc2da858d0879) (w 0x177426d82ac938b 0x16dc2da85890b1e 0x232e23488ca89b7 0x17742ca82370559)) (q (w 0x222409b49c78476 0x124c21948899376 0x272e4c481369393 0x1c0643687010be1) (w 0x16ca4e6c46f0b69 0x27462cf89cf8a36 0x274e10f822106a1 0x167c28b84c50a09))) (q (q (w 0x14001812e8a2f 0xd9411c8360825f 0x24be49783be93ab 0x6a405e89cb0869) (w 0x1ade48f86b69397 0x247e147897712cd 0x25de21384a508b1 0x219a4ebc42908bd)) (q (w 0x229c21949d98942 0x217c4b849db90da 0xc4411449dd861e 0x263409b43018602) (w 0x277e4a58434931b 0x88414881e10559 0x19dc36c844e93c3 0x1b6637a86c08cef)))) (q (q (q (w 0x278e026804f059d 0x23224f2c9750775 0x7822abc5550aae 0x19dc1dd49e7805a) (w 0x21e643c83ba8cef 0x19de20b894b0ced 0x113a4f4c0430295 0x105c1cd8897114e)) (q (w 0x53400f82b0912f 0x1b1427b49eb81ba 0x1a7634e85830d5e 0xd941b383470601) (w 0x8a4180894893db 0x25264f6827704da 0x1a76227869d1275 0x10dc346c68d0bb1))) (q (q (w 0x27c635786ba93df 0xd12478c8f109a1 0x27ce1b0836704ee 0x225a361c6d70d85) (w 0x1b6434549f58926 0x105c4b184348d17 0x102425484ba8db3 0x124c453842e93ef)) (q (w 0x21a4250878493f3 0x1b5c35c49fb907e 0x52c00e81488d73 0x27f628d85b68daf) (w 0xac415782dd1355 0x27fe12983649357 0x177c500c595055d 0x8a2501c435015a))))))) (q (q (q (q (q (q (w 0xd9c1a1834704ee 0x21dc3714a0586c2 0x28261a18228940f 0x282e00e801f0569) (w 0x10ca506c15d0311 0x15042ee48ff91fe 0x2846235814a941f 0x1a52509c5f31061)) (q (w 0xe0422784d51366 0x23924d9c4c10736 0x11428248e584aa 0xad414888e4942b) (w 0x69a50bc367055e 0xd4c1ae4a198106 0x28762cc82ac9437 0x12f250fc5990561))) (q (q (w 0x182c0004a2187ca 0x288e252845a8c17 0xbac512c32506c1 0x28a61368970944f) (w 0xb3a515c5f30fdd 0xd1c4b84a2d8402 0x1a72517c36706ca 0x1fc0d34a318736)) (q (w 0xd4616e83509467 0x65a51ac1dd0561 0x18dc21a842f02ea 0x1a6437f86e70d12) (w 0x105c1c0844d0d2a 0x18de12d82ca82eb 0xa3c1688257059d 0x16242e182290d2b)))) (q (q (q (w 0x1b9e26084f48d33 0xd4237fc5a705a1 0xac21a8c2d10d2a 0x260c1dd497992f2) (w 0x19be338866e9307 0xd3c1648259034d 0x28e612982c8946f 0x13da51dc0250319)) (q (w 0xd4251ec39b0982 0xa3c15786950d6a 0x27d605e89f48d6b 0xd924f8c9f10c51) (w 0xc0c1144a3f868a 0x31c4e44a418626 0x291626284fe9487 0x28e61a38a3906c9))) (q (q (w 0x11024edc41713b5 0xe6c2254a478042 0x292e1a482c89493 0xac231dc6710c75) (w 0x166c2a4854113ce 0x11c445284451122 0x4243f649e781c2 0x28a45024a4d8f0a)) (q (w 0x9dc1b34a29945e 0x16442714a2f8616 0x14c42ee44e38bb6 0xd841578a170b2a) (w 0xe044254a17861e 0x9411f81e0949f 0x8fe29b85c6804b 0xeaa2b1c5330ac5))))) (q (q (q (q (w 0xdd41d743ab86ea 0x131e1bc84c6875f 0xe421d6c3750759 0xdcc1c9439186e6) (w 0x171e2d182d08727 0x29a2d8c5a10b61 0x168c2d940a785ce 0x14fe294853e94a3)) (q (w 0x7b20f5c1bf03d5 0x6f40e541ed837e 0x156e295855a8397 0x130a2acc52b0ab1) (w 0x6f40e644c38a5a 0x28f62878a3c839b 0x26424ddc0fb1375 0xc644e349918212))) (q (q (w 0x24fe2d3893e938f 0x155a443c3d1110d 0x6f444045578a56 0x182630480009103) (w 0x2300c6010001 0x186404d40018c0e 0x186630d809a8c0f 0x87204dc61d0135)) (q (w 0x19ec1e2421d8c9a 0x187633e83c48c37 0xf12326c6810789 0x1a141e2467b8d06) (w 0x130e35884c2878b 0x161a33ec6db0b0d 0x1b742c346818dbe 0x181e37a86068b0f)))) (q (q (q (w 0x18a233ec6f50cf9 0x1abc31c46298d5e 0x186635786188c73 0x26a31ac6710c69) (w 0x1bbc320409b8ce2 0x19c637786cc8c83 0x180230dc6ef0c35 0x1bc430e46018de2)) (q (w 0x191637086448c3b 0x872000c6d30001 0x1b4c326421d8da6 0x182635586088c9b) (w 0x18c233dc6ab0cf5 0x19ac32446318cd6 0xf361e6800e8c93 0x3a1bbc377001d))) (q (q (w 0x1e44007437386e6 0xda61b4800e8cd7 0x3a1bac375001d 0xf24007437986f2) (w 0xf461e8800e8793 0x3a341c7ab001d 0x202400746859022 0x1abe3f9800e8d57)) (q (w 0x3a358c81f001d 0x203400746cd9046 0x1b6e3ee800e8da7 0x3a36ec815001d) (w 0x1f1400746df8e72 0x1bbe38c800e8dc3 0xf4a007c75b001d 0x1c1e9400d801a)))))) (q (q (q (q (q (w 0x2e00583d2800f 0xb221e9c1c30985 0xf2c44344c3927e 0x1bd628789b28de3) (w 0x1c6608d81110d5d 0x1ce61448287124d 0xac44bc801f03c1 0x2c006881a8eb7)) (q (w 0xdca3c8c85b000e 0x206a3d5c11b0222 0xaf23e2c11b0222 0x14123eec32f0212) (w 0x20260fb87f38b4e 0xc7a406c6650579 0x176c2bc85c304e6 0x204629185410bc6))) (q (q (w 0x137c14885450641 0x75450f82b50562 0xcf444a43218a46 0x207e46c82a2902b) (w 0x208e0ea82930561 0x1f32443c9010b5d 0xe7430149018736 0x249e2268451083e)) (q (w 0xac249fc3811099 0x294e14789b383a6 0x1df252ac5131099 0x144c3f14a578a26) (w 0x296e289882694b3 0x17e452ec5f710d1 0x24240fa837694bf 0x298e212837294c3)))) (q (q (q (w 0x212a532c5130f95 0x9d45044a678a26 0x29a61b3836104d6 0x9ac535c34706c9) (w 0xab2536ca691482 0x27841488a6f8052 0x271c12a822913c3 0x29c650b836706c2)) (q (w 0x2492539c0250319 0x10e253ac41b0832 0x262421c4a77817a 0xa8a53dc13f14f3) (w 0x243647388b5121a 0x178c2ef823b11c5 0x168423385b48477 0x29c61878a7091c7))) (q (q (w 0xabc014824103c1 0x178c2ef8595055a 0xa444f082ae94fb 0x9d4135822893c3) (w 0x9d607a860284d7 0x24ca53fc59308bd 0x12be2e084af084e 0xa4c21481230155)) (q (w 0xaf2055c0d102b6 0x2a0e07a8a81851a 0x1e1a542c0190871 0x4e2543c7ef0692) (w 0xaf2079c0b301e6 0x19742198a898b0a 0x4e43128623116a 0x170c2ef4a8b81f2))))) (q (q (q (q (w 0x3540748368951b 0x2c00686ae951f 0x2c3664a91800e 0xd72549c863000e) (w 0x134c3cb4a958692 0x9d254bc1bd0386 0x3e415e427581fa 0xd0410e86689533)) (q (w 0xc941b1434185ae 0x2a6e01383928cd3 0x2a761b7836b085d 0x1b2630d86c90a7d) (w 0x8ae294822b07b6 0x2a364c5290d91 0x186c34343a7874e 0x2a7e14782ae8d0f))) (q (q (w 0x2a8609681250d61 0x1ba2551c03b09ed 0x13042d784d30d72 0xc3c186876689a7) (w 0x2a961878a9e8dd3 0x1bb2551c0391545 0x16bc09e8aa78c56 0x2aae26084d09553)) (q (w 0x1b22556c30f12cd 0xf7c26b4aaf87be 0xf7c2684ab187ba 0x2ace2608aa287bf) (w 0xdca55ac5390bb5 0x15240f04ab7805a 0x2aee07486b09573 0x2a4255ec6790dd5)))) (q (q (q (w 0x14b42684a918ffe 0xc6c15a4abf8a52 0x157c0fe85009583 0x1c00586d29587) (w 0xd7a562c83b001a 0x10642174ac7868e 0x2b2e2e185e09593 0x2b3618680e7153d)) (q (w 0x8a2567c5c10f21 0x170c28284ff04b6 0x178c2ef85490b22 0x2b4e06a843e95a3) (w 0x7864b3891f03c1 0x177256ac55f0a0d 0x2b5e11489290a92 0x171c1a889d303c1))) (q (q (w 0x171e0058ab686a3 0x1b1a56cc0070725 0x22d421a46c78cca 0x218c0068a9295b7) (w 0x1084233843e9527 0x2b764378abe88cf 0x9de13b826d0451 0x2b7e23185970a09)) (q (w 0xd9a570c86f09a1 0x14d42634ae38502 0x29be53782ae898f 0x24a572c42906ed) (w 0xaba137c26f00fe 0x1dea573c0e7060a 0x2ae41564ae981f2 0x16242c785dd14de)))))))) (q (q (q (q (q (q (q (w 0x2bae05e89c89573 0x2bb61bf853b09a1 0x2bbe07c832f0579 0xee2578c3e70725) (w 0x1a442174af3872a 0x79c15d4af58d76 0x7a415f42bb865a 0x192c3048275065b)) (q (w 0xfac27942758c9e 0x1b3c2ad43ef87de 0xdb41b583b695ef 0x25400d809295f3) (w 0x2bee0f782ca8037 0xeba57ec2310395 0xeb227dc4fb07f6 0x115e02683f908ae))) (q (q (w 0x8fa57fc0a302dd 0x11b42da423f85ca 0x14843d8446d8b42 0x4310810c9603) (w 0x2c1606c82ae9607 0x6940d1825d0111 0x1772583c3cf094e 0x8a4584c54105ca)) (q (w 0xc3c1b38255138e 0x17dc3de4b0b8f6e 0x233e23a88ce961b 0x29aa587c5410bb5) (w 0x28141818a4104ee 0x29c458583609623 0x532538c7b7061e 0x169c5164b0b8eb6)))) (q (q (q (w 0x2c4e23a85b4945b 0x27ba58ac8cf0f49 0x10da4f7c57b0b02 0x13442be86bb0d22) (w 0x52221bc9ef0bb2 0xfd41d64b17823e 0x2c6e2f987ba9633 0x176258ec8cb0f5d)) (q (w 0xe041dd453b8a76 0x12a402283ae963f 0x2852590c45d08be 0x31c3a84a158086) (w 0x71430882a69647 0x7ee0fd82c8964b 0x117a593c0610299 0x21b2484c11f1212))) (q (q (w 0x14443d94b298212 0x524020814c9657 0x2cbe50f84e0965b 0x2cc612c85a70409) (w 0x137a044c089034d 0x21b2599c54503b6 0x15043d84b3590ee 0xefc05689a8966f)) (q (w 0x131426f4b39886a 0x2cf629085b29677 0x117a31bc25f0c6d 0x3443414b3f8842) (w 0x29de1c08a769683 0x8125a1c39b08a1 0x8c43644b458096 0x3dc07f860a8d93))))) (q (q (q (q (w 0x2d1e33f83c5124e 0x2d2622888ad09e5 0x2d2e2a088a11679 0x23ca5a6c8ad09ed) (w 0x13042878b4f8702 0x2d4e23288da96a3 0x26f643b86bf1379 0x23925aacb350c45)) (q (w 0x10d25abc9670686 0xc5c4b74b5991e2 0x25be4e887b2862f 0x2d0259fc12d167d) (w 0x11fc2194b4181c6 0x4042274b5b88f6 0xee402c871696bb 0xdac1b684030826))) (q (q (w 0xd7c5638a088e2f 0xd8417188e49413 0x19743714b5f86ce 0x2d8e2ef881c96c3) (w 0x2d9621e802b087d 0x12da5b3ca790271 0x2dae2348b698902 0x10fa5b6c0bb0271)) (q (w 0x12e2547c46f151e 0x2dc61dc8b6f8806 0x10d25b9c36b06da 0x22d41b58b73026a) (w 0x2d7434d897f0d2e 0x1fc209ac36d06de 0xac4186828315de 0x1dd41b481d310d6)))) (q (q (q (w 0x2f43ac815f02c2 0x2a3c40387a90272 0x142c2d94b738906 0x2dde056843496eb) (w 0x2a3c403813516e6 0x404240848306d6 0x22d434f862b0cca 0xdb41b78b5d0d2e)) (q (w 0x2a3e237843e826b 0x2b40618b73900e 0x11bc21a880696f3 0x4d43e18b79096e) (w 0xdb45ae8697116a 0x1204241836b06de 0x27c1b441359016 0x2dee29387a896f3))) (q (q (w 0x11d439b4b7d8b66 0x2da43ed8b6b026a 0xdbc1b68b5c826b 0x2dae23a84b696d3) (w 0xa8a54ec4931539 0x37c5bc48eb91d6 0x253c2f3882096f3 0xdbc1b688770c26)) (q (w 0x4c40a34b7f86e2 0x31c3ac815f02c2 0xee421a8053015a 0x100c5bf86730d12) (w 0x11c440588070972 0xdb414284b708d6 0x1f6c240836b06de 0x1ea447d880e82c3)))))) (q (q (q (q (q (w 0xee4285851300a6 0x23ee1b5836d076e 0x57c40e8a9d0eb1 0x22640568775142e) (w 0x19cc45a8877086a 0x202c40388fb0cea 0x12dc201846b08e2 0xdac1b7836d0972)) (q (w 0x11c445248fb8902 0x58447d87c2914b 0x5863ed81351032 0x207447dc5f31041) (w 0x2a2e0d48a8a953b 0x121447d88d71039 0x2e0623284b696ff 0x21dc5c1c6e30b5d))) (q (q (w 0x4d447d8818970b 0x2e26289880e970f 0x21d45c5c2eb0bbd 0x10d43498b8d8c22) (w 0x2e3e1b5836f0186 0x10f404f802b01d5 0x202a241c483087e 0x21dc241846516ba)) (q (w 0x1d6405d82a30ca2 0x201c2ef82eb062a 0xdb45c3881d171e 0x1f0c142848506de) (w 0x1f6c0b0873716fe 0x1d620b0c1351032 0xbac18a82a30176 0x1342241c81d0bbe)))) (q (q (q (w 0x15044078b7f8a26 0x2e1e1b8836b0a72 0x12e25c7c5f71041 0x2e3c40c4b918826) (w 0x5843f881351727 0x5860ea82b4826b 0x20725cac38f15b1 0x12ac25b4b978bf2)) (q (w 0xda406b81691733 0x18c3d44b9b813e 0x2e7e5c787f0973b 0x2e86006800706d1) (w 0xb8c1b04ba38812 0x2e9e0b682df174b 0xa8a5afcb5f0569 0xc340b64ba9818e))) (q (q (w 0x2af42d74bab85be 0x2eb618a85e2957b 0x125c0a3805316e1 0x202c227844b01e2) (w 0x21dc1b5836f06da 0x2dc637586790dc6 0x2dc25d7c27d1239 0x201c21a80ad08d6)) (q (w 0x1b9445a836b06de 0x3c40a44b7188e2 0x21dc1b7836d089e 0x202a5d8cb790dc6) (w 0x2dc45bc8bb111b6 0x28c5ce836891b7 0x177a5cec149029a 0x2dc45ce4bb1862a))))) (q (q (q (q (w 0x22d446d880716ee 0x236e1b5836f0dca 0x4d42358b9b1739 0xb7c46a87a896ef) (w 0xfdc5d04b9b85c6 0x12f425b844507c6 0x2de65bc881708e2 0x5bc2a183fd0019)) (q (w 0x12cc0cf85790aee 0x10345d1419f85c6 0xd940cf84b91743 0x144c3d4880f04fa) (w 0x22aa0cfc50b102e 0x12dc5ce8497015a 0x201c1b5836d033e 0x2ddc40585af16f2))) (q (q (w 0x67e5cf813511b6 0x25c40b58267147d 0x2d7c16f830d0616 0x2e145ae48db902e) (w 0x4d446d87a896ef 0x5b41738a6e96f3 0x27c1b48bab01c6 0x2d8a5bcc13516f2)) (q (w 0x184c15185b90b9e 0x10d434986890c22 0xdbc0c180e5100e 0x2e9c056837106d6) (w 0x1f6c04f87c3050a 0x2de409a809f06d2 0x2d8e18a8a9c8307 0x1194405851316ed)))) (q (q (q (w 0x184c3598b86973b 0x20742ef85e30b72 0xdc41b78b6311f6 0xdbc1b68b9c91f7) (w 0x1af4308848296c7 0x224421f8b870b26 0x203c2e4828516c6 0x1ae42e58b7e8907)) (q (w 0xa8c32886570c26 0x2ec241881d05f6 0xdac1b788fb0eb2 0xa140cf873706e2) (w 0x203c5bc87c30fb6 0x144c2d741838306 0x30c21a88b50dca 0xdbc4078183100e))) (q (q (w 0x1f0c0cf873706d6 0x28fc0b5418396f2 0xb7c18a831304ee 0x20842f9881d118e) (w 0x60e09a8183102e 0x67e04f80e506d1 0x2e7a241c80d0d3d 0x119421f41838306)) (q (w 0x203620684bc8caf 0x2e5247dc6110545 0x12f422284ad07ca 0x5bc0b6819f096e) (w 0x164c2ef85db05be 0xda440b846f16ca 0xdbc2dc8612833f 0xf940034b6386e2))))))) (q (q (q (q (q (q (w 0x2dac5bcc4bd095a 0x1a4421a4b7f88ea 0xdbc06188750cb2 0x10340034b9586d6) (w 0x11d45b584bd095a 0xc6c3e18b950e6e 0xbac16f816f02da 0x2de425b4b6b902e)) (q (w 0x2b451d82b296f3 0xaf414284350f86 0x1a7c34b8665116a 0x11a4405810116d2) (w 0x5bc5bf873716f2 0x177c41085c30662 0xdac1b788170bc6 0xba42ef4a3b96d6))) (q (q (w 0x201c5b58a3b02da 0x206409a87db033e 0x67e3f883690306 0x5b418d886b0f51) (w 0x4d40cf80a705ce 0x255c3d440a786d2 0xd84171825502de 0x4d418a881706ce)) (q (w 0x184435e419f814e 0x67c5cd816c85cf 0x117a053c135014e 0x5220cfc45d07f2) (w 0x95448142e988ea 0x21ae40b836106ce 0x240e1b7836d089d 0xa8a435cba510d5)))) (q (q (q (w 0x2df24abc6130ca2 0x11a445c4a3b8b12 0x2dae1428a989173 0x51a51dca3b0bbd) (w 0x27c1744b7980ca 0x22e40b54b7f8146 0x18e432c4b958b42 0x3e40d88875032e)) (q (w 0xc6c3ba87c3065e 0x119c4038b9502b6 0x27c0a7845d092e 0xb7c17580a30152) (w 0x1d620a7c4690b42 0x21d43e1831b1362 0xdb45b4869f0c22 0x53c4058b7305d6))) (q (q (w 0x1a5a0a7c0a9013e 0x2a3c4038b69121a 0x22e2233c0bb06d6 0x1f0c233880b0b42) (w 0xc54187875902d6 0x2dfc39b814f0fe2 0x28c51d82eb05be 0x1f6c053809f0152)) (q (w 0x28e0c18819026a 0x2e82053c27f042d 0x25fc1dd40a9902e 0x5ae5bd85b6829f) (w 0x26b2233c32506c9 0x236c3f8477596f6 0x17d43e180ad0f52 0x19f445a8285086a))))) (q (q (q (q (w 0x202c403844b0d2e 0x2dec2db846908de 0xdc41b5836f06da 0x2a425c84970b76) (w 0x2064051881d026a 0x2daa051c7db0306 0x11bc2db4135867a 0x28e05188208307)) (q (w 0x22e622c804d08b9 0x198a46dc5a10b65 0x2dec46d4a3b8c72 0x2dce1fb800a951f) (w 0x2df25bdc54109bd 0x30c21a4b7d8b3e 0x203a5bfc36b06de 0xac40e281d50dea))) (q (q (w 0x2b429385b30b1e 0x4041b5836f086a 0x22d45bf87c30f52 0x11bc4038b690d2e) (w 0x16da5b4c4750e6e 0x2da40b54b958a42 0x15042a3839282d7 0x5ae0b5881296d3)) (q (w 0x202a5cdc0590279 0x1f6c5478b7d02d6 0x2a3e14282a282d7 0x8a25bec05f042d) (w 0x286640b83451432 0x2e762e1848502d9 0x2e4a5d0c05f028d 0x2ec47d4b9382d6)))) (q (q (q (w 0x45448187370d3e 0x20c24081a701e2 0xa140b681670696 0x1f0c17582df1482) (w 0x2e4c3f888d70bbe 0x2e743ac87db102e 0x178a041c0a30012 0x2e4c3f8831510d6)) (q (w 0xf9c5b940838106 0x177a435c4bd096e 0xf941d348fb8b26 0x12ac09484b908c6) (w 0x164c2e1848502de 0x178c2ef80090b12 0x5a20b7c817062a 0xd8a0b4c4810956))) (q (q (w 0xb8c25c85e30ada 0x177a1d3c16d05be 0x4a40b28a190626 0x59c16f85de82cb) (w 0x5a45ce83a702ca 0x202c5cf816f0012 0x28c0b588190106 0x65c51d82bc8107)) (q (w 0x59651085e28147 0x19f20b4c46b096d 0x4740a5416f850a 0x20c54e8818874f) (w 0xc340c4408382d6 0x2b405e87c30eb2 0xdac1b7843516fe 0x9f42bc4485900e)))))) (q (q (q (q (q (w 0x16bc28587a9170e 0x1ae437287178e2e 0x1d6634788b512fe 0x21bc4bf86e30e2d) (w 0x2d7434b869b10ee 0x1d6424284651016 0x1f6c041836f06da 0x121654e8b8f0fe2)) (q (w 0x290238bc30f117d 0x15c41b3836504be 0x203c3d4854104fa 0x205c2d7850b0a26) (w 0x2dba3acca9d16e2 0x253c481caf9092e 0x1b8c37588770cf2 0x11ac405836d0b5e))) (q (q (w 0x121439b8471100e 0x9c0c38320900f 0xf9c2a0839101ba 0xc860ea84e109be) (w 0x7145b186510541 0x150417584df0bb6 0x142c5cb8285118e 0x203c2888813098a)) (q (w 0x1d643f888070a26 0x1f6e3ed84850e6e 0x20c3ed83210f85 0x1ea4285875908e2) (w 0x203c2888813098a 0x121439b88070a26 0x102400580a88107 0x176c25e85c1081a)))) (q (q (q (w 0x20c54e88170a82 0x2be420184bc8153 0x144c2d786eb0cf2 0x20e04180a9101e) (w 0x9a4108825706c9 0xc862a08aca8153 0x10d2242c4c509c1 0x164c2ed475991d6)) (q (w 0xf8c1f287c3887a 0x1f6e19882bc87cb 0x2062403c5270b6d 0xa82041c08302d6) (w 0x1d404b416b85ea 0x4ea50cc4111027 0xc6c4634a219312 0x2a7629385b29477))) (q (q (w 0x15c257cc1c50431 0x18c1b44b638ac2 0x3640c44b6f80be 0x2dce213845c96e3) (w 0x10a416781f71641 0x47c2d48b6f052e 0x281c2274b218106 0x281e1b7836d0b5e)) (q (w 0x1fc25b7c5a31679 0x17cc2fb881d1622 0x205e4108083102e 0x205c40c8b6f0105) (w 0x2dfe55a84d0902f 0x2e225c3c29d0cf9 0x2e263ba8819102e 0x47c3d48b210295))))) (q (q (q (q (w 0x2af41dd4b218106 0x20641b5836d00a6 0x2af60a58b890eea 0x202c55e80f1140d) (w 0x1dd440c8b891642 0x19e4481844a940f 0xdb437186eb10ee 0x144c235880b06de)) (q (w 0x203c3ba8819140e 0x206428985af102e 0x1dd640b880f0eea 0x2422405c1f7059d) (w 0x203e2d48043008a 0xb3a40bc5a31399 0x33415849038b32 0x754496490983aa))) (q (q (w 0x2af644782be940f 0x2c003800d0d55 0x3743554b21905a 0xea45724b89819a) (w 0x11762d2845b08ba 0x2b960ea82910559 0x15c245ec2671179 0x178c49b855f04d2)) (q (w 0x7cc1348216971f 0x2e5e2d382ca9727 0x140428185a50759 0x2e7e01681de973b) (w 0x7aa5d1c31b0ead 0x2e9627984f7049e 0x2b2a5d3c4c51011 0x182a5d5c229126e)))) (q (q (q (w 0x1b7a5d9c0b70192 0x1d14003800b001a 0x5b6171816c976b 0x4045dbc88f0579) (w 0x8a25dcc8770cba 0x176c1228bbb85ba 0x6a45b64bbd8bbe 0xa400e820e96db)) (q (w 0x1ce639c82a2977f 0x2c0a0b6c16d0345 0xaa414282890032 0x2e9a581c42d0546) (w 0xf42274ba78a32 0x1b8c3328877057e 0x2d725e0c10b0dda 0x1cb43c98939082e))) (q (q (w 0xe6c23a846f0cc6 0x167c3d087991242 0x5aa5e1c1c1037e 0x21b20b5c1bd0382) (w 0x225408486631272 0x2f1e55385ae978b 0x105c37a4bc98272 0x28f445684508deb)) (q (w 0x8e41074bcb8736 0x2f3e2d18a9c979b 0xd1c57d4bd18f12 0x6fc1cd84f695f7) (w 0x47c22f4bd38386 0x2cfc074866a97ab 0x11062d48ad30882 0x233259fc0e91365))))))))) (q (q (q (q (q (q (q (q (w 0x17cc3ce412d825a 0x2f5e1c084d4919b 0x1e725ecc1c3037a 0x2f6e2858bd10b5e) (w 0xe5421084650881 0x13dc1bd87930f2a 0x1e6426a8bd9147a 0x6fc291851d0f2e)) (q (w 0x21bc28581c3037a 0x2f6c37186bf0dca 0x37452944418f12 0x2f762fb87a097b7) (w 0x2f7e08d81110cd5 0x2d5c5f0c5f70f1d 0xb2410b82150556 0x37433581f500be))) (q (q (w 0x2f443ce879b019a 0x1e7a5f1c7a10882 0x17dc2f9878f154a 0x1e845e8879d17c6) (w 0x2f7c06e89b297c7 0x1e3a4d9c28f17c6 0x2f7e4b8879f0bf2 0x2f8e06680dd0cd5)) (q (w 0x75411484c712d1 0xab24b4c79b039e 0x1e825f2c28f05ba 0x2a9c09f4be78be6) (w 0xab418c8bde954f 0x2844b48be50452 0x7dc16886950f36 0x2f443ce828f059e)))) (q (q (q (w 0x8a411c8a6e92d3 0x74c00e821917ca 0xb440fa89690cd6 0xa3c3cd82cf0d2a) (w 0x7410a49698882 0x2f743c74bdf83a6 0x85c1558b5717cb 0x2f7c3358041042a)) (q (w 0x2f443ce879b058a 0x1e7a162c09d0882 0x1e5c27285410bf2 0x2d5e0db8bc90a1a) (w 0x2d5c5f4c27d0f1d 0x38c00e874f0432 0x19ac3cc81d30056 0xb14165804b03ee))) (q (q (w 0xa3c4b480f1013a 0x1cb42208bd10f3a 0x2fa200ec0ad1366 0x19ac02082170bee) (w 0x110404e82c717be 0x2f443ce801d0f42 0x73c13e8a08803b 0x23e2162c79b0556)) (q (w 0xab44b882c7868e 0x74147879b058a 0x2f443ce87a117c2 0xb162fb879c803b) (w 0x2f44220cbdd0f39 0x26ce5f3879e92d3 0x744b4878f154a 0x763c48bd10f3a))))) (q (q (q (q (w 0x2782407c80f0295 0x52c114805f1612 0x2f8c4e38255023a 0xc3c50b836706c2) (w 0x11b43ce49698f36 0x7542a08b3a938f 0x144c28887970f32 0x28263c489e18a16)) (q (w 0x7040df89210f41 0x2a9632e8b829243 0x1e3c50489219242 0x271c00e878d12d2) (w 0x271e2858bd292d3 0x279c3cb8bd90f25 0x21bc28585270a42 0x167c3cc89c70d82))) (q (q (w 0x25a43ca85b50b6e 0x271e078814a92d3 0x6fc2d78b61057d 0x2f8c0a449e78382) (w 0x271e07889c700be 0x1e7400e89e70f19 0x271e3c489c712d2 0x1e724f3c7170f1d)) (q (w 0x1e244e3896913c2 0x2c006866a92d3 0x24844f349c7800e 0x743c6878913c2) (w 0x25a423a879d1243 0x278645f878892d3 0x105c192839b1275 0x11bc080879306c2)))) (q (q (q (w 0x167c2db87950f32 0x6fc18785b30b42 0x1cb400e878d0382 0x279e490879d12d2) (w 0x16dc2d98bc30f29 0x279e4f3878f1196 0x1e7400e878d0a16 0x279c3c64a099242)) (q (w 0x279e490879d003a 0x2712584c101057d 0x105c26a879306f6 0x1b14437893916ba) (w 0x1e5451e839b0d82 0x147c46587970f32 0x28244f387890a4a 0x25a439689210f3a))) (q (q (w 0x1e340e181bd037e 0x7545bd4921803a 0x27161f3839092d3 0x16cc4f3c5270f11) (w 0x2d725abc5a11413 0x16ec20b867d0d2e 0x1cb423787a10f26 0x70c0e089ad0b6e)) (q (w 0x24843cf801d0f1a 0x1e544e887990736 0x2b5200ec9e716ae 0xfd45ce4ad583e6) (w 0xbfc5724b578a06 0x2f0e0da813e973b 0x743ce89211365 0x14041fd83ac803b)))))) (q (q (q (q (q (w 0x26ce08d8ba09243 0xa8417589e10f1d 0x1e2c47381bd02d6 0x20220b5c1c1003a) (w 0x167c50449219242 0x5ac3608bd30f32 0x2c224f0cbe70f3a 0x1e32504c1c1037e)) (q (w 0x5ac32f8a0914a2 0x27842858be70f3a 0x1cb423985b682d7 0x1e744f0850b02d6) (w 0x2f620b5c79317ce 0x1e6451e8473920e 0x6fc290851b0f2e 0x279c4d649078a16))) (q (q (w 0x27845f3879c93c3 0x2c2629389ac93c3 0x6f44b688af1411 0x10ca457c01d0f16) (w 0x196430986910b9a 0x1cb4061898f0ca2 0x7040b5841713c2 0x5ae00e878b0386)) (q (w 0x16e43cf8b0f0f2d 0x283c47e8a9693c3 0x184443782a105d6 0x7042d786ed0dca) (w 0x1e2c0b5879f037a 0x1e6c5884ba1803a 0x2e8428989e097a3 0x70430985b902d6)))) (q (q (q (w 0x70e3ce84170386 0x24741b082e31179 0x27863cd81890f12 0x1e3a5d0c5130f2d) (w 0x1d3c5ee80ad13c2 0xa9415080c705d6 0x6f40e081c30ca2 0x743c5816b0f3e)) (q (w 0x11cc5e941c38f3a 0x147c29287990f2e 0x1e242d185b30a16 0x2e2c15044738f1a) (w 0x743c581bd0382 0x11d448385b68f33 0x11cc457872d0386 0x60c3c941c38386))) (q (q (w 0x164c22144738386 0x11ce4f38472915f 0xf9425684a7138d 0x1e6c23884bd096e) (w 0x70c3c9816b0f3e 0x6fc15f81090ed6 0x10fa3b5c72d0382 0xbac47dc47111f6)) (q (w 0x239c46082a1015a 0x6f40e0876b0cbe 0x5ac3cf81c30f26 0x1dae396801d0f16) (w 0xfde25b83f70979 0x1704335886b0879 0x177c06f80cf0b26 0x1e6c17588fb0bc6))))) (q (q (q (q (w 0x2f445f2466b88e2 0x11cc3ce816b0f3e 0x19f23b5c76b0f1a 0x11cc162486b8b7e) (w 0x2824588878c858b 0x1e7c3cd86510cba 0x110a239c76b02d6 0x23a40c685931536)) (q (w 0xbac3a785df118e 0xa9415080ad0176 0x1e2c0de81c108e6 0x70c3c9876b003a) (w 0xb143c7816b0f3e 0x149c46d416b8f42 0x1e240b587950387 0x11ce031814c858b))) (q (q (w 0x1e323b5c79b138d 0x6fc078811f057e 0x23ee0b587950382 0x22c2483c0ad0291) (w 0x6fc13e890708ce 0x1e3400e878b037a 0x11020dfc78917a2 0x6fe0df878f058a)) (q (w 0x17043a78aff0311 0x1e4c3cc80c70b86 0xa8405682eb0cd6 0x23ec32f88e7054a) (w 0x6f40e081bf0232 0x743c5816b0f2a 0x6fe0b5879508d6 0x1daa220c02d0721)))) (q (q (q (w 0x15c42bc856107c6 0x137401681df04d2 0x170418e893709be 0x150458788c70b22) (w 0x2a5a0efc01d0f36 0x77c29c87970a26 0x1e742fb878f175a 0x195a0efc7a1058a)) (q (w 0x1e6405687930b26 0x1af430882a5131e 0x1e540de81c103be 0x1e2c0df872d02d6) (w 0x10342bc41df803a 0x158411446578a8e 0x10242bc85770a92 0x1e3c13b86570ed6))) (q (q (w 0xb143ce879b0bee 0x2e82335c5c10b86 0x1b942d7866b161e 0x6f40e082a511ce) (w 0x1cb40ef874f0176 0x1e7400e878b037e 0x1e520dfc7a1058a 0x1e4a0b4c16b02d2)) (q (w 0xa944c780ad16a6 0x5ac3ca81bd0382 0x1cb400ec01d0f16 0x1b942d7416982d2) (w 0x5a40e0c8e7037b 0x6fc28582c50f3a 0x1e740e0801c82d3 0x760df850b058a))))))) (q (q (q (q (q (q (w 0x1daa0dfc31511d1 0x11ac25484a5101a 0x1e7c0b4801d0e5a 0x233200ec16b0f2a) (w 0x763d0801d058a 0x1cda0b4c2eb06cd 0xdc41e9416b8eea 0x77e0708b888383)) (q (w 0x4b2162c50d1565 0x14745c9412d8b52 0xf4e1868b7086e3 0x134a335c51d15a9) (w 0x14745c744d38a1a 0x140c2c585068a1b 0x141e14989088a07 0xd42396c42515a5))) (q (q (w 0x2744eb43518b46 0x1d3e0e78aac8e6f 0x23822e3c00d0b8d 0x39c3b5c31b1402) (w 0x1e265c384348eeb 0x1e2e2d7890d0dc9 0xa923c6c81f0b5d 0x24bc217478f8392)) (q (w 0x1e5620b83810f27 0x29f23cbc5c111c1 0x23844638589153a 0x149c3d347998636) (w 0x1e76263859c8f37 0x178a345c68b1479 0x100c1de479f87ce 0x197443b8abc8f43)))) (q (q (q (w 0x22c63cd8182903f 0x1a5c45a896913bd 0x1fdc1cd841716ba 0x162c2cf85a10ff6) (w 0x1e6c52887d90b66 0x1d5c45887f5017a 0x26b43d387350f32 0x3dc22747998f36)) (q (w 0x13523cdc39b083e 0x12da173c2a505ce 0x2d5409c48b188ee 0x23ee0808896919b) (w 0x1304483c39b09e5 0x25a6080813a9213 0x263e2a483190bc5 0x3ba4e3c0f70899))) (q (q (w 0x24924ebc0090006 0x21b422580f70742 0x1aa42514925803a 0x208443086a98c3a) (w 0x279e1cd844e93c3 0x280651e86c7057d 0x2826082828d057d 0x52254bc0dd164d)) (q (w 0x21b2556c113019a 0x11c40a64ab3970a 0x2b4e1c98442957b 0x12e256ac1f1041d) (w 0x119421e4aff881a 0x9741218bba964f 0x6940d181870312 0x3ec24d844c8347))))) (q (q (q (q (w 0x126424e88c8834b 0x102c0034b55803a 0x6c409e4b71881e 0x183c3724b8581f6) (w 0x155e00e85568c1f 0x22fec01d0bf9 0x743004001803a 0x29d600e8a748c03)) (q (w 0x180a305c01d0c15 0x743044603803a 0x193e00e864e8c13 0x872325c01d0c95) (w 0x74493421d803a 0x232600e88c8924f 0x9d21a0c01d0681 0x745a34275803a))) (q (q (w 0x2c0e00e8b02968f 0x2eca39cc01d0e71 0x100c2bc401d803a 0x17c0fa8216970f) (w 0x147c29288429713 0x2e4e5e78732971f 0x32e06580d71035 0x2e86304864703d9)) (q (w 0x7aa47ac51d11e9 0x7325d9c6090c8e 0x14642804bbb8c7a 0x15ca5e8c4c503ee) (w 0x7bc1674bd38ac6 0x17845d585890b2a 0xb3c0f782288bc3 0x2eae2c485950b86)))) (q (q (q (w 0x1fba5ecc6090c7d 0x19140f54bdd94a2 0x13045a746458c96 0x2f7e2cf8856969f) (w 0xf125f0c1011199 0xc041b34be38c16 0xa9c26589ee97cb 0x160c27a49ef8b06)) (q (w 0x1b8c33286bf057e 0x7c10844f58dda 0x16542ed4be7842e 0x2fae0d4897c97d3) (w 0x2fb606180bb0eb9 0x11ac25e4bef8f1a 0x91c122818c97e3 0x2fce4b58502848f))) (q (q (w 0x116a4f2c9e509a1 0x112a22dc45d075e 0x7025fac49d072e 0x2fde1cd839d003a) (w 0x233230fc6010c3d 0xc7a5fcc1b101f6 0x2ea25fdc21f0446 0xdf45f14bfd85e6)) (q (w 0x202e2d3880a97ff 0x300614281010579 0x300e25080fb0899 0x2572602c27d0f6d) (w 0x1bb43728611116a 0x217e2f9885e92bb 0xeb25e8c5a717a1 0x93c0f64c07808a)))))) (q (q (q (q (q (w 0x52c04e814c9813 0x3036061813a9817 0x241a607c62b0275 0x2d141664c118b06) (w 0x17bc1604b458596 0x2af606f8abc9827 0x196460ac62916d9 0x306606f814c982f)) (q (w 0x2d7260dc101103d 0x137260ec2bf0b0a 0x51a60fc4df173e 0x4142264c2181ae) (w 0x12e02589e89847 0x176a4f4c5f710c5 0x137a29bc5310a6e 0x89c11288471176))) (q (q (w 0x2d72112c5350a62 0x1bb433281011512 0x1ffa113c6e310ee 0x251a29acc0513d2) (w 0x14d442d851f8a3e 0x108459348478f6e 0x27a62108b649177 0x52a544c5f710b5)) (q (w 0x45c1644b27822e 0x309e14f8438984b 0x30a629a8a5110b5 0x143c1c0895f076d) (w 0x25fc60087d1044a 0x2d7434f869b0cca 0xe6c61487e90662 0x20b43a2883b082e)))) (q (q (q (w 0x14cc237847508d2 0x216c60287ff0a62 0x211c42888630a6a 0x1edc29a885b0b6e) (w 0x89429387b6844b 0x14d62c782ac844b 0x1ffc43182251511 0xe6c4d84225980a)) (q (w 0x14c429985708e8b 0x21dc4f34225844a 0x2e9430486468a63 0x1f460e282a88a67) (w 0x8923f4c0c31219 0x25d41db42258a4e 0x8943db47ff89a2 0x1ede17582a2844b))) (q (q (w 0x2be2416c0f50271 0x20ee1df84d500a6 0x211e26a8afd09a1 0x214606183811219) (w 0x25d61c084891591 0x2e92203c687080d 0x130416284490202 0xa5c09089a0858b)) (q (w 0x30c3c54687884a 0x3dc07f860a8f17 0x26c617585e29343 0x3072544c04d0759) (w 0x2be608080350066 0x55257ec03d0c15 0xcac32742db85b6 0xd241b2432b866a))))) (q (q (q (q (w 0x396072899c866b 0x89442d853710bd 0x14de2018792844b 0x218a3c9c4130ae9) (w 0x18c6104225844a 0x8ae11584d090b7 0x83a42fc0210721 0x22ca431c1e5038a)) (q (w 0xa5c4cf48b38702 0x267e0f18212933b 0x30160d880fb1791 0x268430583a3089d) (w 0x19343528494983b 0x2d6c35384948c9b 0x21dc227844b1342 0x10d41ee836b0dc6))) (q (q (w 0x1b9445a84170866 0xf0e1e184948d4b 0x105c610c3810869 0x16bc37288b51853) (w 0x30b62568a909857 0x186a5d1c30f1745 0x125435286a107e2 0x10cc21a83dd16b6)) (q (w 0x1a9637288b5082e 0x29f25adc8d70f75 0x2d7c0c24c2f861e 0x132418682b5004a) (w 0x2b405e8751044a 0x30ae58687a71856 0x30c622783b10275 0x11c114815d0341)))) (q (q (q (w 0xb2418b8b4104a6 0x1db454f8349152a 0x3c408080fb0f4a 0x10d20d0c225061a) (w 0x2d6a54ac4171862 0x1d4416889c90b12 0x1e943b681a10692 0x2a54078810101f6)) (q (w 0x1ec420b8b0d0f4e 0x22d4376862b1856 0x16bc37188770dca 0x2d0658687a69393) (w 0x1d4461587b10342 0x1a0a0d0c9c9017a 0x16b445849c983ba 0x4cc5adc4470856))) (q (q (w 0x21dc0d0886d092e 0xaa20d0c5af0dc6 0x8743334c2b8bae 0x5ec15442fd85fa) (w 0x26841cb83c48ccf 0x71c1544c3186da 0x30c6104c3385e2 0x22d420b87a3186b)) (q (w 0x30de0d085af0dca 0x1eec61cc5411759 0x30c424584890ea2 0x30ee3d883dd0f6a) (w 0x162411d86f705a5 0x1bde11285df06c6 0xbac37b85d50f75 0x644bd82a90506)))))))) (q (q (q (q (q (q (q (w 0x2d041a48c371876 0x40407d87a50eda 0x1844559844b01e2 0x10d437188770dda) (w 0x105c3d180c30866 0x6842d786e5116a 0x1bde24b88b08343 0x4cc223842b0342)) (q (w 0x36447b41a18b5a 0xe0c1cb8be2986f 0x1da461b87ee9877 0x1a661128698987b) (w 0x8a261fc2010a09 0x8941668343068e 0x122c2488be29883 0x100c1df40c5818a))) (q (q (w 0x14b43094c438972 0x16fc3094c458a5e 0xe041be8c3b17ee 0x1f8a623c0b7082e) (w 0x31264638225140a 0x312e1128b110fc5 0x2c3c5f485891881 0xc5418987550a82)) (q (w 0x200a624cc4b1892 0x186a626c5f70be6 0xf7424a86a1072e 0x1d5418a87d88c37) (w 0x123c244867e989f 0xca4199864a98a3 0xcce1e083c28653 0xe044ac8abf0189)))) (q (q (q (w 0x1fe21e1c417072e 0x25243f74c4b9896 0x1e2629c2250ed2 0x1f442714c558006) (w 0x138e2a088c705d6 0xdf61be839d1875 0x176c20485c11525 0x20123e8caff0972)) (q (w 0x30e43a64c3b98a6 0x312261cc7730efa 0x17046278a91022e 0x2c3c463840d0812) (w 0x30e44588c4b0972 0x3126144860a9873 0x113a30cc1050c31 0x18841f8849f021a))) (q (q (w 0x105c00e8001078a 0x43605b80c902d6 0x263c58786990fdd 0x11e0238b308c43) (w 0x312598c59109b9 0x145426e40b5816a 0x2a060828a8098af 0x31663eb8a171009)) (q (w 0x8a262bc4c518ad 0x8941a24229844a 0x130e11284c2868b 0x15424aac22512a9) (w 0x89449b4551844a 0xc161128304926f 0xc024b8c22512e1 0x8944f64301844a))))) (q (q (q (q (w 0x27ce11289f293db 0x2392514c2251451 0x89450248e5844a 0x28fe1128a3e940b) (w 0x24a2520c2251481 0x89435a4929844a 0x1e11280068d6b 0x8ea534c22514d1)) (q (w 0x894135423b844a 0x2e112800a84d7 0x2b42006c2250019 0x89456b4ad1844a) (w 0x2b661128ad895af 0x9da573c22515cd 0x8945884277844a 0x252611289489623))) (q (q (w 0x29b25afc22516bd 0x8945de4a6d844a 0x22f611288bc977b 0x2dc2286c2250a19) (w 0x8940d14b71844a 0x171e11285c68347 0x17825f2c22517c9 0x8945f945e1844a)) (q (w 0x25ae112896a97e7 0x187a112c2251755 0x1b8204cc16b0132 0x11c0d3461f800e) (w 0x45c1a482c9059a 0x49c1644047851e 0x316e19d8b549757 0x1b6a62ec0b50869)))) (q (q (q (w 0x1c4a62fc007001a 0x343584c619722 0x3400586dc98c7 0x6843974c65800e) (w 0x2e0e35f8b8298cf 0x22fa634c27d0669 0x54404d4c6b861a 0x31b621588b08137)) (q (w 0x16ba5adc49716b5 0x31be06188ff91fe 0x6f2638c2670601 0xa145e04c73916a) (w 0x31d645a89589783 0x31de20b85af0dca 0x31e61f883ed076d 0x28fa63dcbc10039))) (q (q (w 0x279a63ec27d145e 0x147442b48a7914e 0x97c43b89e70aa2 0x1fbc4b886890212) (w 0x22fc517895906ca 0x132420b827d1452 0x148c5974c7f8f7a 0x2c30f4b2f83aa)) (q (w 0x151426f461f801a 0x2cba640c52303a2 0x15142724c8386f6 0x25c2642c52303a2) (w 0x2252643c1d50152 0x16bc3c386ed0cca 0x31c3b48c3b12aa 0xd9c1928c870fae)))))) (q (q (q (q (q (w 0x213413e852306ca 0x14da644c7bd18ee 0x8642bc837b00a6 0x322447f4537990a) (w 0x86247fc805082e 0xd82644c39100c6 0xc0c45e4c8b950e 0x1c0068682991b)) (q (w 0x62417188bc991f 0x1da418a891d06c2 0x31660568c59018e 0xd9c1b083431179) (w 0x290445e8a6a9923 0x324e6488a6b8606 0x454042816d034d 0x1efc0618732810b))) (q (q (w 0x31ee20b8c7a82db 0x113a5d2caa31749 0x2e143058c95806a 0x325e20b80b301f6) (w 0x26445408afd089d 0x1aa41e2832f0212 0x121628c84849323 0x2bf6003800b18c5)) (q (w 0x24a247fca5f11fd 0x15042724c638492 0x1da264dc5231933 0x327605680bd11ee) (w 0x135264fc39d089d 0x100c4d34ca18982 0x328e49f842e934f 0x1a3c35c893f09a9)))) (q (q (q (w 0x71442684c11946 0x215c20b82b1140e 0x1cc2651c28f1016 0x256e4ad8729018e) (w 0x32963e580c30e7d 0x1f42653c10b193d 0x1b9463a884d0a82 0x23fc24b84170b5e)) (q (w 0x23fe20b8b768fa3 0x3cc0608af90c15 0x3ce0848885027a 0xf430180c11529) (w 0x3cc0ca8a810582 0x199431588b510ee 0x16bc37686e50dc6 0x2d7a079c10911fe))) (q (q (w 0xf4e06c83d3061a 0x1aa2242c1d50909 0x123c62883c501e6 0x23fc1f887d108f6) (w 0x2d41c1843481e7 0x105c653847b1322 0x30464b48ff8922 0x11ec1e286a9180a)) (q (w 0x46c46e49918fa2 0x9a4139822891bb 0x2a0416d861896bf 0xa9421a80190c06) (w 0x105c5e0828518f6 0x1bb430886650dd6 0xb6e31886e5116a 0xd6609f83590551))))) (q (q (q (q (w 0x10d230cc0fb16d9 0x128c1ee86ad003a 0x1a8a251c47b0d52 0x128c19986a705b6) (w 0x22d420b8bc108f6 0x6a45e442db8dca 0xd4251433381f6 0x22d463c83bf076e)) (q (w 0x128e37586790dca 0x3122318c107193d 0x43421a82a30706 0x127c1e284170c62) (w 0xbe45dd46a382d6 0xe0c58188c10bfa 0x1844251842d0702 0x1aa41f685af0dda))) (q (q (w 0x123c23d82b70106 0x1a9e1f8844f020a 0xf142ea8c7b0545 0x20c142847b093e) (w 0x16bc3768611056e 0x7544b346ad891e 0xd3c1a682289607 0x2134164831716db)) (q (w 0x215c27c88a303ca 0x113c3c380f11016 0xa3c1f883f3093e 0x2dde2fc8804862f) (w 0xe545ddcba710ad 0x180c081844f13ce 0x18c44108383127e 0x124c6294c49882e)))) (q (q (q (w 0x1a9a5bbcb770fa2 0x1ab437186a910ee 0xf4c3eb85af1782 0x123c23d8417100a) (w 0x1d2c3e884930ed2 0x17e44108b7701e6 0x21a438b87d681e7 0xc5464843d3900a)) (q (w 0x1ab664683348d4f 0x1da419987871916 0x20141e980c30d4e 0x1fbc07988690f7a) (w 0xf7421a43d38e96 0x23dc18b80ad0c9a 0x1f4423d841702e2 0x3cc43488210f7a))) (q (q (w 0x7ac6318b02862f 0x190c16284f9109a 0x5c405860110ae 0xfcc07880ff01ee) (w 0x10d45e4813f07e2 0x124405e81b71322 0x105c14783170ed2 0x1fbc07988690f7a)) (q (w 0x1b9445a86ed0c56 0x16bc37186bf10ee 0x1f44410874b07a6 0x5c00c835883d7) (w 0x184431580f30d4a 0x30c21a88210dda 0x16bc37288b5082e 0x8bc047806e858b))))))) (q (q (q (q (q (q (w 0x564192817d06b6 0x7dc30b862d05a6 0x5c42b86030b4e 0xa1c09f82a909e6) (w 0x6dc17982830b06 0x3fc07b82c517fa 0xfc41f9844f01e2 0x301421a83dd1322)) (q (w 0x1afc0f587d70186 0x184431a88b510ee 0x1b94371866f0c56 0x1d2c1e985af0dda) (w 0x1ef43e8847b082e 0x2012047c7ef1042 0x2d20bec7ef1926 0x7ae41084170c62))) (q (q (w 0x312420189310869 0x1aa40f584b90736 0x11ec24b84170cfe 0x1f4461e84911042) (w 0x2f6c48d880b10ae 0xa3c04780f310d2 0x24a20f5c7ef0f7a 0x7945818c25069e)) (q (w 0x8be45184f9109a 0x19e4310893f18f1 0x127c3c3822f0d8a 0x202c42b83f107e6) (w 0x1ef41478bdb1236 0x2c3c49f422f8fde 0xe6c2018225076e 0x1a6c4bf84b9131e)))) (q (q (q (w 0x202c42b822f03d6 0x125c1478bdb1236 0x3cc434808f0fde 0x9941ad41eb8f7a) (w 0xa7c19481b3041e 0x2ac40e3805b038a 0x180c2fe884d0c2a 0x215c05b81f7174e)) (q (w 0x279c3188435077e 0x11ec32683d907ba 0x1bb433781331042 0x19e4372886f116a) (w 0x246c03180110dd6 0xe543f781170f0e 0x1b8c43b80f1089e 0x5f40f587d70b5e))) (q (q (w 0x1ef40798869011e 0x1a8a117c4170fa2 0x8bc132c49105e6 0x1fbc23d81170f0e) (w 0x22d437686110266 0x16bc37188770dca 0x23c0be81eb0fae 0x1f443de80f310d2)) (q (w 0xf641ee84a2845f 0xa7e410847b13c2 0x19341ec83dd1671 0x8bc14f82651042) (w 0x1844099847b082e 0x21dc37288b50dda 0x16bc37586790dc6 0x23c0be81eb0fae))))) (q (q (q (q (w 0x1f443de80f310d2 0xdec21684e2811f 0x184441084a3127e 0x23c24f83ed0dda) (w 0x21a40f587d70b5e 0x23e20b87d101e6 0xc6c582859511c1 0x7ae38b880482fb)) (q (w 0x5f43b4882111fd 0x22d437686650fa2 0x16bc37188770dca 0x3cc4348b5b03d6) (w 0x326a117c08f0f7a 0xdec49f826583aa 0x1bac33c822f18f2 0x3cc43487bd0b5e))) (q (q (w 0x31643db8360845f 0x22543ee8325100a 0xbac4f9429f850a 0x2ff41518805058b) (w 0xa7c3c382db018e 0xa1437686650c22 0x23c11787d70b5e 0x1ef441080f310d2)) (q (w 0x32404c408f8fa2 0x3ce0808ab28133 0x1cca117c9370311 0x2c0c4ef429f937e) (w 0x2cbc4ac87f885b7 0x83a18bc42f06f6 0x24a415581f104d2 0x56e0ad81a28653)))) (q (q (q (w 0x277c22583c30eae 0x19cc45a886f10ee 0x1fe44a58c430cea 0x18c02f86af0a0e) (w 0x5ac20b814700a6 0x38c36f43598266 0x31721e1c72901a2 0x122c20b839706fa)) (q (w 0x26e144809a87a7 0xbc41f8c1c70541 0x293c5d3885488f7 0x2fdc2de867c8947) (w 0x16f614b880a89e7 0x10ba310c6af0ff6 0x105c1cb837d18a2 0x1a8e3358bbc8c63))) (q (q (w 0x7b432783271269 0x1a960058c8e864f 0x1fb2354c00b18bd 0xd0c11444a38946) (w 0x10bc641884c8d8b 0x27042498c7f015a 0x31f445a87690f0e 0x105c436869718d6)) (q (w 0x1e1a3dbc8690f7a 0x28a43f7810918fa 0x23c3eb81eb0f6e 0x30ea0f5c8050f7a) (w 0x147440447b79486 0x215c3e8c80b0b32 0x23fe3de83950736 0x112c34b88b50f6d)))))) (q (q (q (q (q (w 0x1ede20b87ef11fe 0x31443188c7709e5 0xa1441080c90c06 0x1b9445a81051782) (w 0x1b8c43b844b072e 0x3c420b87b70b5e 0x13ce04781eb1566 0x10d4219848906f9)) (q (w 0x22d443b844b09e6 0x16bc08286e50dc6 0x3c441084170f6e 0x13ce04781eb1566) (w 0x18c66488a391481 0x6411683811101 0x22d446082a3086a 0x41437686e50c22))) (q (q (w 0x1fbc14285af1782 0x13cc4348c590c62 0x20140f58ab301e2 0x20843de808f082e) (w 0x2492279c5f903d7 0x14e42f047b7802e 0x21340e281cf09a6 0x215c18d8b03055a)) (q (w 0x4fa269c28f1016 0x1da40db848b0f6e 0x10d421983dd09a6 0x215c2798869193a) (w 0x105c3eb828f1016 0x3cc3f788210f7a 0x23c55980ff01e2 0x1b9445a86ed0c56)))) (q (q (q (w 0x7ac2d786e310ee 0xe6c5dd893e89a7 0x30c21a85e1872a 0x22d443b844b09a6) (w 0x1fbc2d786e50dc6 0x23c20b874b01e6 0xa3c40544d38f7a 0xdec242893e8f6f)) (q (w 0x215c37288b5085e 0x21dc22587bd0736 0x23c20b85af0dc6 0x2d40be876891ff) (w 0x21dc225839711fe 0x16bc55986e30216 0x134c410808f082e 0x328a0bec4f310d2))) (q (q (w 0x1fbc5ed891b015a 0x13ce0be84d30f7a 0x23fe35988771491 0x1304279842d09aa) (w 0x246c0e287b710ae 0x281c5ed82b1109a 0x2b40be87ef051e 0x1ef4269808f082e)) (q (w 0x24fc242885682fb 0x10d4225837b0736 0x1b9437188b510ee 0x1ef404784170b5e) (w 0x2834114417d82fa 0xc9c12484f3926e 0x15242a0884d08f6 0x215c14287bd0a1a))))) (q (q (q (q (w 0x1e1c1cd85f910d2 0x1bb430886650212 0x18240638769015a 0xec06486010c86) (w 0x16bc37188770896 0x23c0f58ab3082e 0x5f43eb80b71042 0x215c2de86cc83d7)) (q (w 0x26cc0a3839b00c6 0x1ef405681eb0fde 0x112c55980f109a6 0x105c2d786e310ee) (w 0x71427041eb811e 0x1fbc28c84c51182 0xe6c2f0893f10ae 0x112c0f5843506f6))) (q (q (w 0x1b8c30888b510ee 0x1f5c2d786ed0dca 0x105c04787bd02fa 0x5f612681ec811f) (w 0x2c6a0f5ca091502 0x7b604780ad142e 0x182c08289e703d5 0x11c32387a5194e)) (q (w 0x12643b6867b078a 0x11e3d484970942 0x1d443dd80d9142d 0x4141be83d30912) (w 0x112c01d8a290f4a 0xf741c180471566 0x2fd40f684350866 0x1b8c33288b510ee)))) (q (q (q (w 0x1e8c2d786ed0dca 0x105c3d48c670f4e 0x23dc3ab4047811e 0x2e5a0f5c7d91006) (w 0x17cc04741ed83ee 0x11ee21586f6864f 0x1fb2269c7170e91 0x11c1938a290e2e)) (q (w 0x178609086ae8b7b 0x7bc1a782c9024e 0x17e65298a9f1252 0x324233dc1f51755) (w 0x3cc26946ad8d5a 0x2d6c02383270b7a 0x2f42f981ea89a7 0x8920f5c0f3015a))) (q (q (w 0x29bc2ef86af013a 0x2efc2f045bd851e 0x24a40f782690592 0x263c5b6867b0b7a) (w 0x2db447c45bd8bf2 0x277a2f0c3191252 0x83a37bc7d9140e 0x9a409b88f780a6)) (q (w 0x24a415581a903de 0x22d437b82db1746 0x21b434f86970c56 0x200c2de877301f6) (w 0x3cc3ec81eb064e 0x23c20b84d30e6a 0x1f520f5cb5b008e 0x1f044ad85f30d4e)))))))))) (q (w 0xb6e39880f30f7e 0x1a7c3158059026d 0x1ab43b780fb10da 0x1a9c3888753036a) (w 0xb6c19387d514da 0x1f0439880f30f7e 0x11c0478b5b03d6 0x3d7)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(13,936845489248256133),(14,15089819494550180372486),(18,125355601207437),(35,415984427117109280720772661300),(37,118758464233607),(40,59848580340445931772117127),(65,1491011),(66,549711271537546043973914738823),(68,549707644132965457223742521478),(71,4649124500410815144021),(76,210466129132569437224426446854),(77,1072080858955935917306779172883),(81,232751467765222564116929134614),(83,1044928033423761544),(84,1044941228167471268),(85,968373436358566035),(90,262471398990104467994314973190),(98,2150165700526935801809428260470790),(101,9150292209824074612856),(114,1031443076219117701),(121,36573843389496063554936857),(134,3813571724458719117348580249998586405498036230),(150,968374537145360519),(151,963857191877664901),(154,11437553313092724842521),(167,1914087020935282696),(173,8191070527389523148947),(176,1031427680908943508),(178,139102718107836),(180,12953452605),(181,548888),(182,6715425574331791884309),(183,15385134050509878386741),(186,2048756128993477166661839752503318),(190,1324114369768120326),(193,16712007893),(207,9076770979996205965462),(208,6198651001501764984857),(209,8191070527389791600788),(210,12617982821817683009561),(222,27918278760),(223,139101979811997),(224,224307217989731),(225,16711868585),(229,1315079681447600132),(230,1315106069726666756),(236,99517413433477),(239,815235655193903188),(240,8412562074958963245224),(245,376370345859977111924000686132),(246,1040435979809603753),(253,855784546259615879),(270,1806001728584532012),(274,9335183005420361162902),(275,13909236883231651323929),(276,12483674284),(277,484582695638971730457588180224453869322289),(279,1139506373773705364),(285,139100838830254),(287,138555311210687),(291,130303739011220),(306,1139536612960936105),(309,106115355779217),(311,936844940431990924),(314,3456759802610970293228846808983953707041439748),(315,12953534641),(316,936843839980814476),(335,6715317487940734992405),(349,11437445232199360462895),(354,12953313341),(355,869295345141883030),(356,104465886920854),(360,1107989974220185750),(371,257522057164172478927826354196),(372,136899466543252),(382,307041168638452088749129302044),(384,106115557081245),(386,103915996954781),(395,6896494688926782533809838775484480),(400,139103590383803),(403,4612231012263396040789),(404,76471531775129608797618311),(405,14905541226988472623148),(406,11437445226701466550279),(409,36573843357940076079423508),(410,106115154444447),(416,311992928795602618697247981598),(418,106115691282591),(424,616563055420211393316076634262),(428,1360999728280987385022808244842065848530656559904072024070),(436,80273342496835),(440,127005338443912),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(446,262470492369558261266127536146),(456,116561924366468),(457,125358017388676),(467,972895727280783495),(469,126458200178887),(470,117661570228358),(471,126457663250566),(481,6678405983748827086872),(482,15053020595190753755202),(484,112709740839044),(486,113809252466820),(488,120406322233476),(489,56494339986560056255400372176335028230),(495,107598235323386772811522116),(498,1139529467276435661),(503,13208337187768711651407),(504,11363649245956354228269),(507,1769679),(515,32039854998555396720312336),(536,28413151353713249686683668),(539,63140865368410444705342629295335899156),(544,116561924366501),(555,14966907031),(557,67103352950438941372235908),(558,8523395679932774531204),(560,11363464594523139842073),(563,12953452607),(566,16711868569),(569,972870438513442949),(573,1117010365533380693),(577,1544768760739938326),(578,1040457421158785193),(593,623981627863460582041726787638),(599,1139531116677685405),(609,1040435979809554582),(611,15436906723),(621,9335174023512826806453),(625,11364333886018043682836),(633,9334836222200867168404),(634,113945317250806005604073494),(637,131407277514886),(641,1071984270166769830),(643,1031423831812808851),(646,1139540463600345245),(651,1121523316177813670),(655,16711999657),(664,1860043276791988246),(665,59485062437019034444379789088444694532),(666,135802303979684),(667,321265106630351278492078257238167660437586),(669,114852565098902885036040252),(671,1639378441399271468),(680,9298230997419579277484),(683,314470321470415540720478142508),(684,1648378493358686254),(685,1648386740299874350),(689,131407076245678),(707,1927607717301207090),(728,136904768676053),(738,9076816018191838306482),(739,981897982156251301),(752,76471531784143406464491670),(764,626455695070067496728996773952),(766,1751936540138848260),(767,2810165),(768,1769950938648330244),(769,1787965337157812228),(770,1873515038850056200),(771,126033542186047456325828627),(772,1823994134176776196),(773,1842008532686258180),(774,13134568226422340083780),(775,113945243463828613737652292),(776,3547445),(777,1860053722890649650),(780,10330568523584068886553),(781,2515281262251981745013338680082460),(782,14499618272979467206722),(783,981897982156111924),(784,475424289677508505380078796864),(788,3514649),(789,3547417),(792,1139516820879122582),(793,1866192158128120523177374324523020),(794,3547421),(795,1108016912255041711),(796,3514655),(797,3547423),(800,3186983),(802,32038674285319895036256262),(804,3350823),(805,1783483730447679532),(806,307041169708493860410606764060),(807,1819512527466643500),(809,2531609),(810,3121461),(811,139103791849648),(813,869299194304995473),(814,3383607),(818,3547447),(819,93090719443434730103742484),(820,106115489988671),(821,1108012515215138985),(823,3547457),(824,3187055),(827,4624864790042947868979174089867272),(828,3514697),(829,855784545857036423),(830,1878068121400131634),(831,14610298737421724516418),(832,1945622115810689074),(833,92368775725188),(834,1026900988382969956),(835,959367336615452819),(837,1535784104560877606),(838,12581242475300793319484),(840,3514709),(842,1107986125795221654),(844,9335183005420965167254),(846,2109625640725028670359478737354774),(849,76473782570674665291243689),(850,119860593524904),(851,1139516820879122589),(852,981897982156128310),(853,954843394345042004),(854,1139516820879122591),(855,864771401797632064),(856,1134987379439861884),(858,9076662876011016405140),(859,3121509),(860,3481957),(863,3383655),(865,3481959),(866,869299743725306028),(867,2941239),(868,37480722203628425615786021),(870,80273342496894),(873,963850593599782998),(875,118757524684933),(876,102767107193236858792738836),(877,819735405523927094),(878,1035908187637710950),(879,684627416702812184),(880,810728206269186100),(883,13208364209916567396390),(884,869298644079050780),(887,657604719426961424),(888,139102919524565),(889,3416445),(890,3800484190580992409622),(894,3383679),(895,1040435979809628310),(896,314473646274691918429740843030),(907,139101174407337),(908,7084373967159050666048),(918,118761551470739),(923,9076770979995400183955),(924,51177427936563469212387987540404125700),(930,31133049971387232856285209),(935,9334921796642577686697),(940,25692699239116721896177684),(941,8412530547011919970441),(949,139100368904340),(954,139102516584605),(955,711649014467035166),(964,8458606640825314068308624958464037),(965,36573843348953219870400537),(966,4464580473187864035348),(967,11363649242107861958661),(968,1117012568181407864),(969,130857722839185),(970,31435797966662248050589704),(971,139102919237789),(972,1139547607808778304),(973,1540287703248216083),(974,9224480048822248685746),(975,139101979844796),(976,1477295583722520584),(981,887309742174822532),(987,1040432131384615062),(993,1139540462594072772),(994,9150409303414520447096),(1000,1040440377856041110),(1005,11437553318590417354774),(1006,11437373174605322534943),(1012,15384967400829514850329),(1017,8560329705973257527462),(1023,32644834507279763107266628),(1027,16711876777),(1028,8560329705973257527465),(1029,1040432131183288470),(1030,1769677),(1031,7969961814377993781383),(1032,76473007636265341965115548),(1033,7674768869354344947848),(1034,11437553330685045284895),(1035,16711852215),(1037,1116972980930379896),(1039,15237433991081509568534),(1041,1031423831812767891),(1046,10330424396850718212115),(1053,59157299017236131292065886924767363140),(1059,881501563393400308432514744324),(1064,15385039467769401614361),(1069,761194658957279365),(1071,116561924366473),(1073,792726452276879397),(1077,15385156568508619440178),(1078,1540282755446382614),(1079,3416421),(1080,1265563178176659478),(1081,28412966809682178847457288),(1082,11363577188362450542617),(1083,3383639),(1084,1544791851490902024),(1085,1265545583842967574),(1086,18740379584583234373206036),(1087,25691961310803128658108438),(1088,30225580658762184805892100),(1089,1071984270166614182),(1090,10330568524683647590420),(1091,4464580486933705687060),(1092,2576121061607172240042165914468360),(1093,1265563178176757782),(1094,28412966863725374375903249),(1095,1540282755446104086),(1096,1139540462594072724),(1097,1396149973036736534),(1098,11437373172956055117855),(1099,3800443658184345960468),(1100,12617964806318856790047),(1101,11363568183911840456729),(1102,1067452076055625780),(1103,1067469668241670228),(1104,16980566252),(1105,13208364209916567396422),(1106,117112082702489),(1107,1535784103621312534),(1108,1544781406935744532),(1109,3468379745758919294996),(1110,2941271),(1111,138003005079700),(1112,1117014767741599896),(1113,13134550210373489418276),(1114,3416405),(1115,1049444274347475008),(1116,9076798002144061571207),(1117,14430150852),(1118,106115355779241),(1119,12953551017),(1120,1387138925356941332),(1121,136905774579798),(1122,9150274193224595308596),(1123,16980418748),(1124,262470492037476332793191841836),(1125,2040023),(1126,28412966877236173258014740),(1127,16711606425),(1128,103366241001619),(1129,117110606307475),(1130,106115624304809),(1131,139104999710901),(1132,3088693),(1133,16712007895),(1134,855784545856987271),(1135,13134550210372348305444),(1136,139104999612573),(1137,16711868629),(1138,105015844151461),(1139,3416373),(1140,16980222140),(1141,1535760461839351828),(1142,25692699239112873404039188),(1143,25692699239113973116993556),(1144,12581165904211053658180),(1145,257522057164249056065618214932),(1146,1071983718196240553),(1147,792726454291169289),(1148,855784546259771542),(1149,31133234447846164322787348),(1150,16980082797),(1151,1607841698129043538),(1152,1035926876180766772),(1153,1108010315185176726),(1154,972895730300870806),(1155,13208364209916567371863),(1156,13208364209916567396439),(1157,1139541563179573424),(1158,15384967400829514850324),(1159,860291444891771038),(1160,12953567401),(1161,1139538263033618601),(1162,16980566204),(1163,2287643992258964013076),(1164,968374537145335958),(1165,689133764974985270),(1166,139101174366365),(1167,103366375415941),(1168,4990047236500344315675665480597638),(1169,1387154318989631508),(1171,119998505593084561080893444),(1172,139100905971886),(1173,1387141674270367780),(1174,100617461989524),(1175,1535784652907249672),(1177,9224371956382669463709),(1178,1396149973036736550),(1179,139100905914525),(1180,3514711),(1181,215426352397781691466688806934),(1182,1139511323186667667),(1183,125352781979717),(1184,1139511323186667653),(1185,11437553318590417379366),(1186,9335160511064878760114),(1187,16712007911),(1188,12953510045),(1189,1026926273861558336),(1190,106115624206397),(1191,1540282755446382662),(1192,1400671166997774358),(1193,26297162157928486757777430),(1194,106114684543133),(1195,36875853429412795251048468),(1196,1531279404817883218),(1197,810733705034899477),(1198,13909259409475521249300),(1199,130857723297873),(1200,8191210155471250104470),(1201,1026919676791791668),(1202,1026920776303419446),(1203,103366375415972),(1204,10330568524683177787400),(1205,1040433780048076967),(1206,11363577185613537116185),(1207,16711483494),(1208,106115557138606),(1209,1261083214357930004),(1210,1531292599561445461),(1211,1108005919353659590),(1212,99517749108884),(1213,11363577184513824161817),(1214,38386530966984125631946777),(1215,3481929),(1216,1481701871268839432),(1217,31435207625806546081054728),(1218,92368640614409),(1219,9335097462319832473764),(1220,2793753),(1221,26297272838392927807021076),(1222,227806659927586938473215590408),(1223,16980025517),(1225,6715326459403781218327),(1226,99139776467212283572437000),(1227,8560320698775009263749),(1228,1540278906014556182),(1229,10330415389651463372805),(1230,63475357754257671850197139),(1231,4706083583113257583045430704406660),(1232,15089828501747556081668),(1233,936841641494454414),(1234,986391683158745236),(1235,1477295585937391686),(1236,84122707066889),(1237,76169411045732989051043988),(1238,16712007833),(1239,1400652473018236948),(1240,16980475965),(1241,824251650810216583),(1242,314463067140644518311135330335),(1243,130857454641328),(1244,7748766872050519959116362566647870),(1245,12618144960200696913945),(1246,124825649627337670324174870),(1249,12544348967910376710169),(1250,130306356584580),(1251,12617996332616565071891),(1252,8449424029661579591814),(1253,210474592166713568188476604424),(1254,16712122581),(1255,16712122599),(1256,2040039),(1257,105565935476894),(1258,12953567405),(1259,954862087519248519),(1260,1116958684661604383),(1261,3468402264857574031380),(1262,869298644079460476),(1263,102767107247278954608328724),(1265,1107994922022486151),(1266,32644834507279762436161544),(1267,1540287703248683030),(1268,118761685950597),(1269,972877037260972165),(1270,106115154444445),(1271,51177813389013529809865595747207389204),(1272,2924825),(1273,12953551007),(1274,37782732284096244648976406),(1275,14497276111),(1276,12655029431252921384989),(1277,1135024764445753439),(1278,16711999704),(1279,106115624198311),(1280,31133566489222998084861974),(1281,102768029566521018336034884),(1282,12953551031),(1283,1031424932129874068),(1285,103366240837765),(1287,139105000005820),(1288,118207768871048),(1289,1135023662853726292),(1290,9076843046387410083975),(1291,139101174407316),(1292,923334691171475592),(1293,58337607609947170532606110),(1294,124807187701924),(1295,124806717800596),(1296,1535741218305245192),(1297,986407080079966358),(1298,12953550911),(1299,12952526909),(1300,12953510069),(1301,100063947726902),(1302,1040432131183132807),(1303,12953493677),(1304,257522661221316971963724644374),(1305,8191210148874180280465),(1306,1031423832416747653),(1307,999899734335545494),(1308,106115154436246),(1309,139103590326429),(1310,1612345298226176038),(1311,106114684649631),(1312,139101174472878),(1313,12544348966810663952413),(1314,9076870068535266418886),(1315,7969952822021810364549),(1316,1540287703718486098),(1317,869295344537821334),(1318,9297978755151536250903),(1319,1135032458745126981),(1320,16712007863),(1321,824258248953725061),(1322,125352782274665),(1323,1026907584580100126),(1324,1026920778719633462),(1325,1026937271394050132),(1326,138546787590209),(1327,16912425025),(1328,7785350250756039655556),(1329,959382732328190084),(1330,1026919679208005684),(1331,1135032458745421929),(1332,106115490046097),(1333,1139516821281890473),(1334,139101174423697),(1335,103366241173637),(1336,139101174407336),(1337,8412562066711552172180),(1338,262468981064678267941168398340),(1339,12544240884268098887705),(1340,1265562078530797588),(1341,27808430103891370167140360),(1342,1139536062668251304),(1343,9261373529272213880982),(1344,1396163717401862163),(1345,1396149973036507155),(1346,12544200348019940556805),(1347,869299739899117598),(1348,117661570228375),(1349,227806659189820761615267733524),(1350,16980082875),(1351,1387141674270367764),(1352,981897982156210240),(1353,119860593524862),(1354,846853755896435892686703214612),(1355,972877035583185029),(1356,11437260579116744433689),(1357,125358017388685),(1358,16712122537),(1359,103366375415956),(1360,9298127387684947132540),(1361,13208337187768711176199),(1362,20871848040),(1363,1697874653382606856),(1364,4464580457792821968904),(1365,13134568226422474448964),(1366,972895729159970963),(1367,37480722217145821701881900),(1368,13134550210374026240036),(1369,4464580491881843695638),(1370,16980590701),(1371,108312969494662),(1372,9335165015761937146024),(1373,76170185763930494244798588),(1374,117108257128581),(1375,1603340298196131908),(1376,1139510222534189204),(1377,9076843046387410460847),(1378,981902380337037398),(1379,869298094457880751),(1380,1531274456948449348),(1381,139104060145851),(1382,959372835784401053),(1383,9335183041156771053688),(1384,9335160514364218851516),(1385,8412674679794597789828),(1386,6494042136800291520647),(1387,1139548157161939118),(1388,1026940575633998021),(1389,1878047779361161236),(1390,1878059875465732164),(1391,609136625549340423124380074134),(1392,15385071003414905503812),(1393,12953550993),(1394,1031427681311695017),(1395,959366238379032733),(1396,7895918079571503816727),(1397,12544348966810663755801),(1398,13134644787616005505101),(1399,11437274089915626545177),(1400,130307430326404),(1401,1477290084553752584),(1402,1607835650211070020),(1403,1765480330611507246),(1404,103374594950219900188172295),(1405,9076667379610442653865),(1406,1135026966690889852),(1407,1818829),(1408,136904835399780),(1409,1031427681043259561),(1411,8080390061297998364806),(1412,16711491737),(1413,68916741526723105849024660),(1414,11275280449),(1415,16980590821),(1416,16980123831),(1417,16712122521),(1418,136900473200694),(1419,972895729294188692),(1420,117661771554950),(1421,138549740429433),(1422,16711483478),(1423,12101532542245754421256),(1424,981901280825409620),(1425,756690505009897493),(1426,15975623494759893843988),(1427,972878135497531528),(1428,12617996332616766644255),(1429,126455112474729),(1430,118757524668551),(1432,1130533264413204676),(1433,1044961022799421613),(1434,1860038328989687830),(1435,139104127090788),(1437,1062977070912282788),(1438,16712122597),(1439,959366238378991749),(1440,12886278265),(1441,1540287703718486038),(1442,74357424264358147099312296),(1443,56826646987983072070380302455355416580),(1444,272378244514564324466885181462),(1445,16980582629),(1446,12654934865557425012774),(1447,31435871794169839821815828),(1448,3800484189481279455252),(1449,14430150804),(1450,2576128491667288936085707345477676),(1451,71939646596776409890603142),(1452,267426484283635822124312592404),(1453,684613670189850709),(1454,12617964804669589348377),(1455,12483698857),(1456,3088695),(1457,1062977069301235887),(1458,118761551708293),(1459,27808430103891370167156756),(1460,139104127328388),(1461,11437260579116945760281),(1462,105015642783903),(1463,16711983287),(1464,119860794368133),(1465,9076798003793396162710),(1466,16712122473),(1468,761192459732680849),(1469,1139538264443338916),(1470,8560081976655523029127),(1471,107603733124160381808033860),(1472,14899929301),(1473,24093073512),(1474,10330568530181138620424),(1475,129757942775889),(1476,8560113505701406646407),(1477,16980590653),(1478,130875555151731544973287449),(1479,1121524411662123108),(1480,1818769),(1481,1121489226148790296),(1482,16711983320),(1484,14497276063),(1485,1261025489527685137),(1486,1031430430090764457),(1487,887308094182588581),(1488,30830043577577798159613956),(1489,1139514621720789020),(1490,886453928013460644046087569431),(1491,1040457421293019305),(1492,11363577188362316300317),(1494,139104060186781),(1495,139101174309021),(1496,139104999710877),(1497,19949268479188366558019588),(1498,981897982155882520),(1499,103374594981762692249214998),(1500,15237433991081979469849),(1502,139104999694510),(1503,792726454291046533),(1504,13909236889828251312135),(1505,10330307299411780313096),(1506,28412966877252667945951263),(1507,18858582120),(1508,4464580457792821968916),(1509,3800484194429417340950),(1510,6973648475517619568776),(1511,16711606441),(1512,1071983720276615337),(1513,71335183682455599869984942),(1514,74356907868128918665355417),(1515,13134550210374361849892),(1516,1319590975911280644),(1517,824258248953766021),(1518,136904767946806),(1519,136905774579814),(1520,28412966877248818111520788),(1521,262470492037476332790507159556),(1522,106114684666013),(1523,1044931881915957381),(1524,16980476083),(1525,38386530966984125564821529),(1526,954848886466486293),(1527,524933729228546680282906247193),(1528,14430109849),(1529,71939646596761015184359593),(1530,1540300897388216399),(1532,28412966877254315602550804),(1533,864795044384989340),(1534,11363577191111095369757),(1535,2150158272886700103058918511525892),(1536,11437373172956055117849),(1537,12618144951404268347417),(1539,117661570228361),(1540,1324119320187691014),(1541,118757524660360),(1542,10330559516384411435016),(1543,1950072384023330824),(1544,13208364209916567281715),(1545,93696436993080272397582358),(1546,15827545123067422515222),(1547,11400326545377130127382),(1548,972894627769155717),(1549,15237433991081509568537),(1550,8296352310013454361379438493581316),(1551,71335183677961894102401192),(1552,1531279404348096532),(1553,12617996332616565317651),(1554,855784545655709849),(1555,102762089250996398223433765),(1556,1531279404482338836),(1557,93091900287288364071419924),(1558,8228229753756299026496),(1559,1139536063003795624),(1560,262470492369517728866528059396),(1561,11363649248705133256724),(1562,12544240880419607060505),(1563,1139511323186667673),(1564,42041865953989732890776144319325913116),(1567,74357498236005667501957255),(1568,9076667379610442629270),(1569,1477302730548084744),(1570,227056332455986),(1571,4605276764553005239723485886665544237253304326),(1573,1139536056761712694),(1574,138551351042169),(1575,9334903781686459678748),(1576,119688268305299409180672066),(1578,918828891648401543),(1579,129757876101316),(1581,21103644603738430964414117323737587756),(1584,122058004938768),(1586,1035947774888738918),(1587,6198790622437203173461),(1588,106115154387103),(1589,106115020169373),(1590,1117014767741108309),(1591,36573843380487764587225113),(1592,869298643810984093),(1593,22885113960),(1597,1012748896604056054748563283989),(1598,106115020169375),(1600,125909249401001),(1602,125907236135081),(1603,8560320680631456932009),(1604,574468258824014910867908100249),(1608,106115490046121),(1609,139101174423721),(1610,12617964804666367746055),(1612,1139538264443093156),(1616,13134550211474074664996),(1618,8412526029114077519893),(1619,1540278906819895303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c38b8c7d13f5 0x134e023832705b7 0x16f602f8115028d 0x1aba0adc10f02b5) (w 0xad415781d30526 0x15e429c84d68def 0x1e5434784030d72 0x19da18bc417062e)) (q (w 0xc5c05a810b073a 0xac4029820b038a 0xa4c0a387f91296 0x4cc0b5810f0a0e) (w 0x17e43ec8ba304d2 0x16f437b8929093a 0x200c04784a10ee6 0x7945184317864e))) (q (q (w 0xdc410780f10ff6 0x9a403181d3028e 0x1a3c4bf8c428cef 0x51c4a589df00a6) (w 0x1abc0878507062e 0x1bdc49485ed0cee 0x105c2de85f90fb2 0x23c2508773092e)) (q (w 0x252a18bc3271006 0x8a2132c37b04ca 0x14e41b885dd0b86 0x1fe448484d70ff6) (w 0x17e60e281cf03aa 0xa4456b8b5f15a9 0xca42fc82ad0b2a 0x1a2434786bf0d72)))) (q (q (q (w 0x17c2f48265086a 0x2b406680dd0d5e 0x134c1938803062e 0x23c0f58047082e) (w 0xd9c1388344862f 0x22f451f427186c2 0x134e18983030653 0x17cc3ea45f984e2)) (q (w 0x1f043b785f90cef 0x11c04784a1062e 0xd1e1a386c4862f 0x75442a86f51095) (w 0x1b161078371038a 0x212c03185070d61 0x17c39281ab02ea 0x1e1452686c500ca))) (q (q (w 0xd9451f832504ae 0xbfc4ee88bd1452 0x22fc18786e90616 0x11c0f58317064e) (w 0x1a5c45a8a028357 0x16f43ec87731652 0x58437b8a9f1296 0x14e44f246c5882e)) (q (w 0x1fec2b8839b0982 0x1edc12f80530416 0x1c643fc82c9028e 0x2f6c50381ef0562) (w 0x129c61646f7851e 0xac4105865706b2 0x18c02f86af0526 0x42c08281470ee6))))) (q (q (q (q (w 0x1f6455980f10212 0x24a41328b5f0dee 0xc9c40186c5060e 0x11c0f583170356) (w 0x2d7c2b48aca86b3 0x14742818929042e 0xe6c3fd81f906e2 0x17c13288ab072a)) (q (w 0x37419386af1006 0x6ac1ac80ad019a 0x6ae18b81eb008e 0x83c10b852303c5) (w 0x2274291857083d7 0x5e436c42658f96 0x994264895902ea 0x4245948697116a))) (q (q (w 0x1d4c520832504be 0x24741b383650f7e 0x17e413e8b110ede 0x1f0420b85f30faa) (w 0x23c02383170356 0x10d400983ba808f 0xe0c5ff40138706 0x2cc060860a82eb)) (q (w 0x113c01883ba82f3 0x19e43718877073a 0x24a454f40318dd6 0x9965b68c248357) (w 0x83a18bc34f11f1 0x4a1acc92904aa 0x1bac33c86e5116a 0x1b160e0886a8027)))) (q (q (q (w 0x11e04785f7008d 0x1b663c28b110ee5 0x215237bcc4b1095 0x313238cc7fb0d5a) (w 0x292c6128595177a 0x28dc38c81f71016 0x1e5608b85f30bee 0x10d427c80390131)) (q (w 0x19cc45a86bf137a 0xe6c20183b70cea 0x17a436c87950972 0x105c09985f70be6) (w 0x23c2508497008e 0x2662b385028073 0x1fb2492c5f90fb1 0x17dc2f987d90bf2))) (q (q (w 0x12845ad80390ee2 0x1f4438c4039811e 0x51a498c3950736 0x1ab439a4991815a) (w 0x270639589bf8e92 0x12e24f0c16d110d 0x26a41df49e58812 0x2b4018810d07b2)) (q (w 0x21dc33c8435085e 0x1b9437186eb116a 0x1e943b685af022e 0x105c01c81a118ce) (w 0x23c24c84a1008e 0x2db44b082288063 0x4362fb808e8073 0x51c4eb8b6d0111)))))) (q (q (q (q (q (w 0x102420983bd00a6 0x28dc64284b90806 0x45c49886f7022e 0xe6c5d387188113) (w 0x1ab452741a1872a 0x321411449619296 0x13e40f28c25069a 0x19cc35f85e90f2a)) (q (w 0x125c08b8a370112 0x4344b080898342 0xe04193864d02e2 0xdec023829b0856) (w 0x23c24e849907ba 0x1b620d0c03106d6 0x23c2508327021a 0x252462641a18342))) (q (q (w 0x10ac0638c390112 0x11c14d85ad088e 0x12842fb896106f6 0xe040478327092e) (w 0x13e438c40898062 0x2db413284c303ca 0x1a2435f8117190a 0x258449880890866)) (q (w 0xdec20b85f70bd2 0xc40d08117064e 0x17dc36c4089811e 0x128404483270343) (w 0x9f44aa4089811e 0x1fb42fb8924869b 0x12840448771064e 0x199c4cd4089811e)))) (q (q (q (w 0x2a544d080170032 0xf741e2842d008e 0xdac047849d0932 0x22d437686110c56) (w 0x16bc37188770dca 0x193408689c1002f 0x127424c84a107ba 0x224018836b011e)) (q (w 0x17dc4df4667864e 0x31bc04784a10e56 0x22420b80470cce 0x17cc3264667864e) (w 0x1ccc637801707ba 0x11c20b80890cce 0xdac047849d0932 0x29041b040178062))) (q (q (w 0x1e9c51b83490063 0x1eec08687a5022e 0x5c633876d064e 0x5e04784970942) (w 0x1d8c3fd86a710a9 0x21e4225408983ee 0x1d5c28687fa821b 0x2aca333c5f7189a)) (q (w 0x1d9a339c0f1002e 0x249631887959292 0xe6c08649618c42 0x14c0318961021b) (w 0x31c4d98673028e 0x5c0238417015a 0x19ce04785f7064e 0x274c11285a70d45))))) (q (q (q (q (w 0x1a8e2fb8c4d0ff6 0x17dc04482c9124a 0x1a8c46e86208113 0x1f4442a46218bee) (w 0x180c00886210c62 0x224248848b0cfe 0xe5c1cd86d90206 0x17dc099816b1262)) (q (w 0x4601d80f1072a 0x22ac344887710da 0x23c20b8673086a 0x140a01dc327002e) (w 0xe541cd87e50a3a 0x95c063825f1156 0xd9c1b287551482 0x17dc3ec827d123a))) (q (q (w 0x1fb400b8047011e 0x1cd201dc3270076 0x30c4ad87490d4e 0x105c2fb88870536) (w 0xec1938047011e 0xa6c20b803b13c2 0x1a9c3fd403b808e 0x2266258ba70ec6)) (q (w 0x26c0d081171261 0xe6c251808907a6 0xdac20b8381073a 0x2261ca85f7085a) (w 0x2220d0cb110f29 0x21b434f8697116a 0x150459840118022 0x277c044cb0f0a46)))) (q (q (q (w 0xc8a251c5f7189a 0x9f464283650686 0x32440d0817114d6 0xdec1c084a30dee) (w 0x112c34b88b50bee 0xa6c04784170022 0x10b41938017008e 0x31a43c240118076)) (q (w 0x128e63984a28c43 0x19ce55980f11249 0x1a8e3a480890e7d 0x2acc43b8c310895) (w 0x122c35185af0dc6 0xe0c1c084a30ce6 0xf74216837b082e 0xc9c00b8011011e))) (q (q (w 0x2244b240118076 0x443f6803b06f6 0x2ebc3f64011864e 0x1f443fd403b8fb2) (w 0x6840448c4c87bb 0x31c2fb83810dee 0x31cc217843306f6 0x11c0088327011e)) (q (w 0x14745f941a1882e 0x112c1cd83950fca 0x10cc12f868910ee 0x31c18983031482) (w 0x9f43aa836706ca 0x1fb42fb87d90076 0x105c19380110342 0x4600b8047011e))))))) (q (q (q (q (q (q (w 0x1eea00bc22d0399 0x17dc2f987a71622 0x4604780110f4a 0xe040ba860b0d89) (w 0xf641e2403b8706 0x5d400983b70c16 0x20c5e086eb0cf2 0x105c24e8499056e)) (q (w 0x17b415e84491502 0x1bb43328285011e 0x4e02380110b5e 0x2a040098175085d) (w 0x2f0424c849d0bda 0x22d415b8083082e 0x16bc37686650dca 0x4e0478011008e))) (q (q (w 0x68649a8c090be1 0x68419d83390c95 0x134426b857b038e 0x199c29c85410ff2) (w 0xfc20e6c5f7189a 0xce41b0864b05d6 0x6840e083250676 0xf6432685bf0cfa)) (q (w 0x7344c88053077e 0x10b430186010c86 0x184414280c918f6 0x1bac33c86fd10de) (w 0xe6c5fa80f10be6 0x253c37288b507a6 0x105c5e086e310ee 0x20c0098ab3020a)))) (q (q (q (w 0x16bc3768665056e 0x7360088047011e 0x12b425381bf1769 0x1cd44ad874918da) (w 0xd8a193c29b0e56 0xd140ae83f184ee 0xc545d685490312 0x1db43d387bb0ea2)) (q (w 0x10d40568327039a 0x2fd41cd83d30076 0x2f0414285ad088e 0x22d415b8083082e) (w 0x1bb433288150dca 0x3cc04785f30bee 0x16bc3718877129e 0x11c0098ab3020a))) (q (q (w 0x311c219403b8022 0x4c4a7803b085e 0x1b9437188b510ee 0xa142d78bc10106) (w 0x23c0238011056e 0x1c5c42e4011882e 0x1ed42fb85f30ffa 0x218400887cf0022)) (q (w 0x31c44f640138022 0x3114371403b9922 0x2182023c2850b5e 0x2172047c0110bee) (w 0x1a32079c5f31622 0x576521849305f6 0x23c3fe80f310c1 0x4c20b80470fce))))) (q (q (q (q (w 0x82c0a640118022 0x11e08b81488027 0x23e09381211035 0x3ce4f388ad1479) (w 0x1d1a0e6c6750775 0x1412193c765017a 0x310435a43d393c6 0x25c2216c28f12f2)) (q (w 0x2f3429a44a395f6 0xaac1ac464b839e 0x199e0ba843486b3 0x274001811b01d9) (w 0xabc49489aa8ce7 0x128e14784a28d1b 0x1b16293826917cd 0x199a36ccc07042d))) (q (q (w 0x7444c34667916a 0x43c08a881a8def 0x71405688f28f2b 0x140240ac2ad055e) (w 0x288421a48878abe 0x102c2078790915b 0x249602983ba8817 0x104c25e493192fe)) (q (w 0x10d44c4888492c3 0x2d345ae4885882e 0x1e4449488e89313 0x268c25684a700fe) (w 0x1e424cdcb910826 0xe1c32649a3895a 0x1bd443180f2870f 0x9a420b837110a6)))) (q (q (q (w 0x2fcc58c857690c7 0x82c37a88530abe 0xa4c06682b1038a 0x218c031805f1036) (w 0x111c494830704d2 0x26ae25689e49353 0x178c2e085470f22 0x26fe4c789a90bbe)) (q (w 0x3741558ad51035 0x2c1a4e0c147019a 0x82c32b49e182c6 0x3344f082b10f22) (w 0x18c02f881b0526 0x219449482691382 0x17042a387909383 0x26ac4e085df0bc6))) (q (q (w 0x266e432899b10ca 0x229e20b88a712b1 0x206a4e0c33110cd 0x24e454a49e18086) (w 0x198c45a862913db 0x18c40d4a098cbe 0x137a506c5bd028e 0x8a2510c5410a46)) (q (w 0x261c1144a318a9a 0x94c4948ae5143a 0x262a4c3c2150432 0x149c5ee4a378736) (w 0x293602f86cc9497 0x29ae031805f0d61 0x1352559c9c509bd 0x7544c34acb95ea)))))) (q (q (q (q (q (w 0x2b560f28214930f 0x24241db855312bd 0x197c15e495f8736 0x2b96607869e95af) (w 0x6dc10c862b12e5 0x1f645af81c50d26 0xc3c1838b4f086a 0x238440a829f0eaa)) (q (w 0x149c54e85890b1e 0x13043998381082e 0x221240ac51f0fca 0x1d8257ac0bd036e) (w 0x2bee05680bd0ed6 0x754158858f1539 0x137c01589c4960b 0x163c158802b89c2))) (q (q (w 0x7a434e49c58b16 0x73c114469d8746 0x2c6615782b50522 0x2cbe51f823d06cd) (w 0x279a598c00303c5 0x21e63e6890110f2 0x1bd407981c515a9 0x23c421740f3882e)) (q (w 0x1d4c18a87c091e3 0x2ce6008886695ab 0xf8c5a6c1d70721 0x176c2c884dd09be) (w 0x25fc1de4b5b8a4a 0xe5428b890096ef 0x21dc1608b5d03ca 0x40434986890cca)))) (q (q (q (w 0x2e5e2fa88008a2f 0x124c3b288670076 0x1b0c38189b89757 0x1554225869b1272) (w 0x2d625ddc3a1093a 0x40c08380c502ea 0x14e442484c11352 0x1a642ef85db161e)) (q (w 0x2eec4cd898f0f06 0x122c3db885310ce 0x30dc5ed87650f8a 0x4420b8bab10ca) (w 0x2ef62fa88669757 0x28a44004bcd8022 0x2b2a5fac011179a 0x21240e284c10702))) (q (q (w 0x2b2e1478a070562 0x128442483810861 0x9941ac87831606 0x7d402f82cf0c96) (w 0x2b4066881b11ba 0xa3c20b839b1596 0x2f6c3e287b710a6 0x2fd443288670022)) (q (w 0x443f587471756 0x2c245c9435982d6 0x23e406681aa8863 0x21945ed87c51036) (w 0xd6419288dd17ea 0x4421887eb0e8e 0x3c402088628357 0x170c34c88490452))))) (q (q (q (q (w 0x24f44708a3b1036 0x188a1acc98f1282 0x147409b88530a62 0x192e107821100a6) (w 0x214c25f85a7110d 0x218c5a788f30416 0x7140ea88490702 0x24a45af81ef0c96)) (q (w 0x82e0088417060e 0x177c076809d0d31 0x192e1478a9f14de 0x3c407d85e10f05) (w 0x192c008820b10c7 0xd643b28327036e 0x2194099842b131e 0x1a9c325420b8022))) (q (q (w 0x20021acc30f0e9e 0x4cc21583590416 0x1fac5fa801110ca 0xd665e7820b8022) (w 0x1dc2325c5f51495 0x124c44b80fb18fa 0x4cc635829f0eaa 0xd643f2864b0fb2)) (q (w 0x16ca1acc20b0a3e 0x192e29281d5138a 0x2f3c3f688150fc6 0x6ac099820b06b2) (w 0x174c57041ab8856 0x257c29c88f08417 0x1a2435f83810982 0x105c4ac868f12fe)))) (q (q (q (w 0x21242918c8686b3 0x21b434b88b512b2 0x219c3c184a10212 0x124c20b88bf18fa) (w 0x2f344008c6b0eca 0x26a2353c0110356 0x1a5c45a8a030632 0x26fc3c184a110da)) (q (w 0x266c3c1474f882e 0x20563a780f10212 0x4443288dd8702 0x18c02f837891e3) (w 0x141c29189871442 0x23c4433450783aa 0x4443285071092 0x23a41fb879091e3))) (q (q (w 0x2bd43b2831b0f2e 0x2c3a3cbc0110702 0x754479ca210b22 0x11dc3cb8849127b) (w 0x111c21588f10e8e 0x20023cbc01110ca 0x1a9c43287970e2e 0xaa353c0110356)) (q (w 0x3ca0b0c161143a 0xe6c4258a4f124a 0x105c4f3869b12fe 0x7540158b048f2f) (w 0x149c2c5879711e3 0x1d2442a8a9d0202 0x2c2428f842b0bea 0x13042e984d0924b)))))))) (q (q (q (q (q (q (q (w 0x23c4426893f12b2 0x279c34b88b510de 0x2f7c3a588690202 0x105c21585b30b16) (w 0x82e10586968ba7 0x2c2449285270ba5 0x249658486a691e3 0x1a7434b80b515b5)) (q (w 0x1ca45dd835913ce 0xadc04184170e82 0x24c434d40b58702 0x1d8c1cd89e701e6) (w 0xcc420b80b515ea 0x2ad45ac40b58702 0x2eec2608359018a 0x41408587410e52))) (q (q (w 0x105c1c080b50202 0x147c19882b70106 0x2a742c488e10a4e 0x210c3a28760816b) (w 0x147c47080b50e7e 0x288205aca9d0b12 0x2a742c580b503aa 0x6ac35388f1124a)) (q (w 0x3160db8a36816b 0x1d2c47087450ed1 0x2a74492858917be 0x2d40d586a711e2) (w 0x128463e877e816b 0x1d8c24980bd13b6 0x21543fd810118d6 0x31ac39447458e82)))) (q (q (q (w 0x23c63a487350926 0x4045ae820b0f2d 0xe6c260835911e2 0x1d1620b83810e8a) (w 0x31ac08089f50ec1 0x212c3fc873f1086 0x147c215864b0e8a 0x149c58485d30a4e)) (q (w 0x6ae05a86a70356 0x2d40d587170f31 0x1644e540b58d4e 0x445e787d28357) (w 0x21e402980f28ba7 0x258c3e584170f9a 0x7ac4d3857681e7 0x87c12f82570d8a))) (q (q (w 0x270c3a98be506ca 0x1a5c34d88b512fe 0x147c3e6890113ce 0x1cc42e987bf0202) (w 0x1f0413e8527135a 0x443e984170bea 0x174e05a87d50fae 0x1304453820b13cd)) (q (w 0x1b1602c83bc8417 0x1cc45a5810101e5 0x1efc293851f1612 0x3ce00887d3179e) (w 0xe5420184bf0ffd 0x157c3358577110e 0xc2449b8b5f12d6 0x221a184c59f0a4e))))) (q (q (q (q (w 0x16442e1822912d6 0x1b0c60882bc8e8b 0x279c34f869b0cca 0x2d407985d28f2f) (w 0xd842a68344816b 0x134e26980f38bba 0x1bd434b88b50f11 0x13041c0841713ce)) (q (w 0x10d414e84d48a9b 0xa7645a886f0cfa 0xa5c5c48be71035 0x45c132880b04e6) (w 0x2d7c36c426583ee 0x1f4414a888307f6 0x23ba26ac1f71016 0x15409d45d38392))) (q (q (w 0x2d223c4c0ff0db3 0x28321d0c49d0742 0x1a4454a415b82b6 0x194432c88770c52) (w 0x404441c87510f3 0x24962c584e091e3 0x43e08a810f0d99 0x7940fb8a3d10a5)) (q (w 0x24c64f18374822b 0x4324a0c253040d 0x49c358498780a6 0x1994600499b8242) (w 0x123c24488c8934f 0x133626684348913 0x2192464c2971035 0x26fe00889a98bea)))) (q (q (q (w 0x153445385d109a1 0x1a5c43784c10702 0x219a2e8c41713ce 0x26fe0088801137e) (w 0x1e424e5c40d0721 0x68c25c815f0812 0x148c29b41a395fe 0x184415384cb1092)) (q (w 0xa1434986890c26 0x31c521849302ba 0x2cbc3b287eb048a 0xbac1a68335147e) (w 0x214a19ac27d06ce 0x112c1ca839b0fa2 0x276c43b80f10a6f 0x31c52184930d12))) (q (q (w 0x1f4620b89490eca 0x2fcc2bb8409180d 0x13c4429851d06e2 0x19f438182c30be2) (w 0x1a7c34b89390cca 0x42410f825f10da 0x1f443f58353050a 0x16ec19a87830942)) (q (w 0x4420b844710ce 0xd94192836705ba 0x4443280b504fa 0x20343c842c3937e) (w 0xcd625b84a7095a 0xb0a3e8c5ed134d 0x17d439a49bf979e 0x300462d886c93c7)))))) (q (q (q (q (q (w 0x199443b82ef05f2 0x252c34986890eb2 0xa14061841713be 0xdec4c349f58202) (w 0x7944928b55042a 0xbbc17c81c50676 0x25b460082bf0ff6 0x282454e851f10ea)) (q (w 0x149c20b89f510f2 0x2d414280c30586 0x1f444ed49878202 0x261c24784330d26) (w 0x105c2fa87d90202 0x278c05a80c30106 0x123e4df82c31612 0x1f4606182f511e1))) (q (q (w 0x123c3a588050fde 0xb0c58480b5137e 0x23c63608906891f 0x220e08080c31105) (w 0x2d624c3c1b10271 0x26fe260895f0a72 0xcc44faca091801 0x21a45e787ed0202)) (q (w 0xb0c58487490186 0x2e443924a03816a 0x123c5018802941b 0x280e0af8186891f) (w 0x22143498357134d 0x105c1c08883086a 0xcbc43f49a78186 0x149c4af432f8362)))) (q (q (q (w 0x257e29285b290ff 0xd6251bcb090e81 0xec39484930a4e 0x147c51b4a3b919e) (w 0x154251dca3b146f 0x14c4c14a9584be 0x11d4174814b015a 0xd342498728956b)) (q (w 0x424395852706b2 0x28ec20b8ab50e66 0x1744078839b0702 0xb0c24780b5146e) (w 0x174629c8b8686b3 0xbec0ae89ef1076 0x25fc34986110926 0xe0421a868f0d72))) (q (q (w 0x147c01d87629077 0xd9410f8a9493df 0x147c3b14a3797ca 0x30c20b85bb1076) (w 0x2a7241dc52704fa 0x26fc41d8a3b97be 0x1324293827d146e 0x1a3c4bf86890d7e)) (q (w 0x30c20b8381086a 0x26fe5f381e29077 0xd64161883b091d 0x2c2439f4359816a) (w 0x14c2018b769077 0x28de10b85770d36 0x1cac12b825f1132 0x9f41a68be506ca))))) (q (q (q (q (w 0x137c0e282a6952b 0x57434985390c22 0x256c3948a4305f6 0x1d04142839b152a) (w 0xa6c20b8b090e66 0x16cc2c5851f179e 0x26b43a54a958a4e 0x149c41d8a950b76)) (q (w 0xd64161848f016a 0x2b2e4d6873e952b 0x28244418a270579 0x1f8c56dc2850202) (w 0x26ea570c0c3179e 0x1dc412b825f146e 0x9f41a68be506ca 0x2cbc3b84a378736))) (q (q (w 0x225c29c80fb09be 0x28dc3aa849302ba 0x16ec06184170fca 0x19a46004a3784fa) (w 0x4044418a0905d6 0x30c13e8a370cd3 0x28946004a37816a 0x28da512ca0905d6)) (q (w 0x2f3c28f85b30b16 0xb0c2478ae10a4a 0x28de05a8a9506b2 0x220a570c0c30cd1) (w 0x2b6c5ee4a25944a 0x28dc061884d0a4a 0xd64161848f016a 0x2c243a44359952a)))) (q (q (q (w 0x188251bc3590586 0x188628f88551376 0x1fb46008a2710e9 0x199430888770c42) (w 0x25ea310c6930d12 0xa1408081c510f2 0x2f3c2d987ed124a 0x10d41bd8a4f0a4a)) (q (w 0xb0c24784170c42 0x2d451b80c306b2 0x202a161c35910d2 0xeea1acc85b1192) (w 0xbc44bf8881002a 0x23bc21a87590d1e 0xcc1de42f1850a 0xe7434d895312fe))) (q (q (w 0xe1c219448f994e 0x239c45a8bfd086a 0x10cc30d844e870f 0x22d449c8bfd086a) (w 0xaf432f866311ce 0x174a30dc285082e 0x120c43645d38712 0x1a5c64a813a8c43)) (q (w 0x56a440c0ff0c4a 0x219c2508783022e 0x27643c1415b892e 0x214c28e82651193) (w 0x10d4344887713ce 0x2b5a51bc4170702 0x127424c8331070e 0x8ba54ac285082e))))))) (q (q (q (q (q (q (w 0x1e440a1837102be 0xf544f281a310a6 0x179c1e287830a9a 0x2ce424e84a10932) (w 0x100c142848f003a 0x56c25c84b70fd6 0x105c05680c70eca 0x1d1c40c82c3016a)) (q (w 0x1d1a117c011092e 0x123e1178011146e 0x123c3f58a9510cd 0xb0c2e480b5045e) (w 0x2322117c0111032 0x1e0a247c8010bf2 0x56c3f581090346 0x4405680c70eca))) (q (q (w 0xeda0adc0f1092e 0x1a3c4bf84b90806 0x11240ad8381086a 0x2d420b848f045e) (w 0x125c00887470586 0x7a41d1895282b7 0xe8e08b8990845f 0xd6a2f3c2850fb5)) (q (w 0x23423e815705da 0xcdc0d98199032e 0x179c3f583a30f06 0x430a862f00b6) (w 0xefc1ce80530bfa 0x22d44bf8959076e 0x1a6c33786650c76 0x219c436869f0d2e)))) (q (q (q (w 0x2dc0ad8819082e 0xe0425c84030192 0x443a380b5018e 0xd640868852811b) (w 0x15a428140b780a6 0x14343e2845717ce 0x1532086c3590a3a 0x13041cd8b490bca)) (q (w 0x26cc08a810d10a6 0x199436185e70fd6 0x219c436869f0d36 0x31c3b282c3015a) (w 0x1d1c0468011016a 0x3082046c01102b6 0x105c4368697116a 0x1d92046c15b011a))) (q (q (w 0x308408ac0c7175e 0x20044368697116a 0xb0c05a8417011a 0x51a046c01102b6) (w 0x1a5a05bc9b3016e 0x2eec4a783c510d6 0x143442984c10736 0x129c3c883d50a8e)) (q (w 0x1e0c00e89ab0346 0xa1408483310216 0x105c43380b70fd6 0xb0c056815b1032) (w 0x3c41c080c70eca 0x4405a8747011a 0xd6408a880086b3 0x45600882c3016a))))) (q (q (q (q (w 0x10d434488770a6d 0x3c41acc4170702 0x15ec0d043a38022 0x190c29c82bb16b2) (w 0x180430485e30c9e 0xbac17686650dfa 0x1a4c34481c70392 0xa1421a88ef0eb2)) (q (w 0x41440c83810662 0x219c1d187eb0216 0x56c16180b5082e 0x45608a808d0022) (w 0x178c0adc5490451 0x1e0c08487ea8343 0x45440085f90c62 0x44161808d01e2))) (q (q (w 0x1264198861a811b 0xbb61bd8088822b 0x1a5c45a83a3886a 0x2c3c2068ace88af) (w 0x212425c85379356 0x219c25087830022 0xb0c0468011092e 0x1f140eb88f28af7)) (q (w 0x443a387eb0bcb 0x1d9417680b68c03 0x1fac20b80ad018e 0x1a5c45a83a30022) (w 0x1d1c300841710da 0x74411240b78022 0x18062a085db11e6 0x443f580b701e2)))) (q (q (q (w 0xa144e08620816f 0x15e42e18b5e8c37 0x148c2a08537161e 0x186c08487830a6f) (w 0x212405a857b016e 0x2de00882c3011a 0x2ebc3b280c70745 0x2d40468849082e)) (q (w 0x4244368697116a 0x17e43c18c930fd6 0xb0c05b848f1002 0x11dc19a408d8022) (w 0x4cc05bc4470856 0x2fe21d1c011011a 0x111c23d44778942 0x164302447b8266))) (q (q (w 0xbcc06183810fd2 0x221c114457b836e 0x2db41698599052a 0x11dc43345998b4e) (w 0x30c1d186058f06 0xe8e00880b5011a 0x1704204840d0b8d 0x2c3c47988110112)) (q (w 0x1a7c30888748b8f 0x2f84436862106ae 0x186e08082850186 0xe8c4008c930585) (w 0xc944a646318022 0xbf611682fc8c87 0x25b4126817b05ae 0x199430882bf10ea)))))) (q (q (q (q (q (w 0x21b44ed86210d3e 0xa14080847b17c2 0xb0c2e486310fd6 0xe8c05a808d0186) (w 0x40408a408d8022 0x55e0ab819a82f7 0x2b420cdcb090e65 0x167c335847b926e)) (q (w 0x149c4d687290e82 0x24e422789e7072a 0x31c20b85e70cc6 0x18c60618bcf0336) (w 0x31523edc0ad05d1 0x177c5838187063a 0x2e445da85c102be 0x1f6c394872b1356))) (q (q (w 0x42c00e83c507aa 0x31c056863101e2 0x1274250849702d6 0xb0c5e7819b0932) (w 0x7604680b50186 0x177a25dc4750975 0x20ec5da83090b82 0x14e412385410a8e)) (q (w 0x21ac32642478a1a 0xedc4dc83d909e2 0x1b0c3818943085e 0x24e433288b512fe) (w 0x253c34f86970d36 0x91c3a0839b1776 0x5ac05685c9082e 0x1f6c394872b1356)))) (q (q (q (w 0xcc431080f10212 0x2f3c0cd8285003a 0x30c06382c3011a 0xe043514247816a) (w 0x1f6c2e4824706f6 0x74198862101e2 0x30c5e7819b050a 0x7605a82c3011a)) (q (w 0x91e2938a510fc9 0xeec1db840500b5 0x182c33a8615078a 0xbc42e983870bfa) (w 0x16e142816b02ea 0x45408581050892 0x2d420b849d0932 0x5ac00e82c30b92))) (q (q (w 0x17c4278894285e3 0x16fc33287030cfa 0x16c34f86971272 0xc261cd8bbb129e) (w 0x66a1c3cb090119 0xbc60468bcf05e2 0x4ec1ecc05918c1 0xdec2718964880b)) (q (w 0x185647388b5086a 0x11240ba83d90775 0x19d4440840501ee 0x294404186150c4a) (w 0xb0c04684170a4e 0x126424e8497003a 0x20a1ecc0b505e2 0x5ec1ec4405979e))))) (q (q (q (q (w 0x742e480b505e2 0x5ee161808d080a 0xbc63ac82eb15a1 0x172402d8175072a) (w 0x182c0e0405b850a 0x1d644ab83830702 0x23a44d58bb487b3 0x11e42df83d905d6)) (q (w 0x642fe86a087b3 0xa9421a8433092a 0x1a5c30888b517fa 0xf041cb894f0d3e) (w 0x1d042cf83d900b6 0x7416185c9082e 0x414085808d0a4e 0x2f1439582850c42))) (q (q (w 0x41418480b50662 0xa1419886210216 0x2d420b8bcf0336 0x234202801d0b92) (w 0x660bd83870586 0x2d1c248815902fd 0x1a4c31a82f1050e 0xe5c1ca837d086a)) (q (w 0x431782f30896 0x18940db813f00ae 0x1a5c43680f71102 0x620b861b0c2a) (w 0x122c1d8806d0c65 0x9fc20980970002 0x4fc02980590e26 0x11ec3aa82f3036e)))) (q (q (q (w 0x1a5c22583950cd6 0x29442cf86150c4a 0x101420b8527048e 0x2f3c30a40018c36) (w 0x41cd844b0d2e 0x5ec00c861b08ee 0x23416180b5082e 0x21bc5bf4001803a)) (q (w 0x279c2a686970b72 0x662608381082e 0x21bc14e85b916fd 0x1b043238ba4803b) (w 0x7407b80ff0c12 0xe0426080190392 0xe6c0618417169e 0x1b607d898680b7))) (q (q (w 0x5660008a4b0119 0x5ee5ef8b130e95 0x21fa0bfcb090e95 0x2d6433a86c10a72) (w 0x105c2608381003a 0x234000817e8337 0x13841bd888482ff 0x177c0e283570b22)) (q (w 0xbac292896d1802 0x220c42688791412 0x5fc08080c3134e 0xb0c05a800102b2) (w 0xe0400e4001811a 0xd141b0401d8982 0x122c04d866682b3 0x1a745dd869f0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x42419e8899112e 0x257c2c484d30e56 0x1ca44ad819b0e7e 0x5ac05a829b082e) (w 0x1d2c28f87410736 0x2c242188735175e 0xd8429289de8137 0x14c17581c5042a)) (q (w 0x4ec43a896d03ca 0x18ac30888b5057e 0x1a7c34b83250cca 0x30c20b844d0c42) (w 0x1a7a0bfc101050a 0x91e20b844d171a 0xa7608080c31449 0x24544af42c3816a))) (q (q (w 0x66c44187f905d6 0x2d404d80c30586 0x1dfc25088568337 0x1fec44182eb04e2) (w 0x2d404d817f0336 0x2f3c3b8417f8a3e 0xb0e5a587e28337 0x112c34b801d1926)) (q (w 0x2a72178c4170736 0x17e40cd43098b12 0x2d40bf82f10942 0x294402d88b68337) (w 0x16b40cd87d90fe2 0x66e04d80b502fe 0x1c8407d83810355 0x2944536877f171e)))) (q (q (q (w 0x1fec3f2871913de 0x6ae28f85c9082e 0x5fc0d5819b1495 0x42c117409b8136) (w 0xe040788ab482ff 0x2c041cd84170032 0x8ea0cdc72f135a 0x26c0cd41ab84aa)) (q (w 0x66c04d896e8337 0x251c2d187e48337 0x28e4018422f8b66 0x8ee18787a28063) (w 0x16245078ab90f45 0x2cf461787a285e3 0x26c11d82f106af 0x66e04d87a70336))) (q (q (w 0xb3a11dc26b06c5 0xdf610282f1813a 0x7021c3cae510d9 0x2b944f341c18c92) (w 0x170c192823a8763 0x1642ef8c010e1e 0x220c1d882eb1412 0x105c3d987a50202)) (q (w 0xe1a11dc9cf0186 0xc21e0c0fb0942 0xdac0ba40318692 0x3c4018876c82eb) (w 0x1c3c02c83b10782 0x273c11d87b314da 0x26c1ab84170186 0x6a446640318336))))) (q (q (q (q (w 0x6211dc0fb0942 0xbac07940198202 0x1db400c87b11106 0x1ecc08082470942) (w 0x16240cd809b0f4a 0x6601885a30b3e 0x1882123c30f1571 0x1db21abc4a1067a)) (q (w 0x1d4405680f30476 0xc3c47082af048e 0x16242c780190f46 0x1ef40cd809b0062) (w 0x6604d87a70136 0x2114018c38116b1 0x14a420b8b3d0137 0x2c4c3a180c30a5a))) (q (q (w 0x66e0568a1681e7 0xc4422864b0f69 0x14a420b842b0336 0x3cc3e7419b8a5a) (w 0x3ce00c87fd0336 0x14bc20b816f11e1 0x30ba0cdc52d0a56 0xc3c23a871709b6)) (q (w 0x128419e8700848f 0x1d0c08081590f02 0x14d42ee8241048e 0x1f9c0cd87cf061e) (w 0x167c2d18861109e 0x14ac3fe80f30b12 0x2dd400cc0190a5e 0x4ec1d98b5c81e7)))) (q (q (q (w 0x66e329813a82b3 0x1d02123c31303c5 0x64285850f135a 0x2b2a1b5c0f30b3e) (w 0x64285836b1696 0x18ac43b815886d7 0xe0421a86930d12 0x4045d88763017a)) (q (w 0x162400c84170fca 0xdac07985a30b3e 0xb0a0acc0190a1e 0xdac0ac85a3053a) (w 0xc3c507429d81e6 0xdae2c487b10f46 0xdac5a587170f95 0x5660798159053a))) (q (q (w 0x6214ec7990f81 0x3cc2cf87fb0a1e 0x2d2c3fc401982b2 0xd5a00cc1590032) (w 0xc4c3cf40f38212 0x137c0168b9f0722 0x13142a0851509ba 0x56614280f2805b)) (q (w 0x64008808d0f71 0x2a4592869e86af 0xbac520886d018e 0x24741b381090eca) (w 0x17e4247827d0f06 0x2c443f582850f72 0xdae1ab80190a16 0x7741e0c79f0721)))))) (q (q (q (q (q (w 0x1f4c38b87b887b3 0x10c600c836b080b 0x137c26e830f07b1 0x1ec42628541005a) (w 0x13721ecc50b1656 0x28842a081d70782 0x142c52a83c1898a 0x11ee45f83d88893)) (q (w 0xeb2247c42b0a26 0x15041fa873f16fa 0x157c2bb857117e6 0xc4c4b5827d1482) (w 0xd921fac4470606 0x29042a0857104be 0x123c1fa884304fa 0x142c215851307b2))) (q (q (w 0xf021abc43106ae 0x144c3da884507ea 0x216442780110a16 0xd5e00c842b06ae) (w 0xfd600c88bf0f71 0xd94424825f1215 0x23445e850b0a1e 0xfd41818a410f72)) (q (w 0xfd600c885906ae 0xd5c1fa85110021 0xdae42c836a86af 0xd243c143f58032) (w 0x641fa84048863 0xfc61a283f087eb 0x2b02202c04100cd 0x5c43a448f94e6)))) (q (q (q (w 0x194c154401792da 0x641b587d2892b 0xed41d988aa86d7 0xe1e0808011070e) (w 0x30c1c385ed13e9 0x157c52043878202 0xf061e084d38ae2 0x29943e6889d04fa)) (q (w 0xf0226dc50b0b92 0x9f43f187e50a82 0x142c21583c19926 0x144c1ec85110022) (w 0x136c1c3842b0022 0x44289851107b2 0xdae1ab842b06d6 0x582190c32104ed))) (q (q (w 0x1c5c1b5416183aa 0x11ea1c3c0190f72 0x44289830f0856 0x215a1b5c36b070e) (w 0x144c1ec85110892 0x10ac1b583f50022 0xbac44183c0870f 0x142c1ab84db070e)) (q (w 0x4428983d90a22 0x21321abc42b07ea 0xf641ab830f02c2 0xfd400885130a16) (w 0x15e20b0c42b06d6 0x1434408435784fe 0x13740eb839107c6 0x15041b5c4c51442))))) (q (q (q (q (w 0x144c28887f90ff6 0x200400887a70a16 0xe1e0b0842b0032 0x421e0c5470af1) (w 0x640b088010a26 0x131428887fa87b3 0x15043d381d509be 0x4428583d90ff2)) (q (w 0xe1c00c81611002 0x164437b82248033 0x8962ae8a9282c3 0x16442e18ac30341) (w 0x49c1d641a18bbe 0x7f44d585030b32 0x94c2b84387926e 0xfd62a38a9287b3))) (q (q (w 0x137a1ecc25b07b1 0x162c5078c1f047a 0x2cf429085410b12 0x14e41ca87fe8893) (w 0x2b0c114447b8806 0xc742af838689b7 0x1e7c220431d926e 0x283c2c884dd09be)) (q (w 0x17c21c3c5210a82 0xcac24b835b0496 0x1c3c30487391722 0x6dc2bf82890392) (w 0x1d443ac82a90af6 0x111c0d0831d05d6 0x1bf433787a90f6a 0x1db43088c330d12)))) (q (q (q (w 0x18ac03687bd1102 0x10d445a80190d26 0x68620b83810186 0x68202dc50f00b5) (w 0x1cbc02d87b30a36 0x1ea415b85a3119e 0x100c24b84ba80b7 0x19d434b83b70896)) (q (w 0x1ecc287839b003a 0x1e944d3872f13a2 0x6420b838100b6 0x11243d8401d8f46) (w 0x145459d401d803a 0x7600e87b880b7 0x176a0d0c5c31461 0x6842f1424b8a96))) (q (q (w 0xc7a0d0c9370bbe 0xa145fe431d85ba 0x11265dc86228657 0x27a225dc28f167d) (w 0x169c561451b88ca 0x15ee1b78a748a9b 0x2b7a0d2c41d0349 0x2404245998b4a)) (q (w 0xcbe07c832e810b 0xcca2dcc10b0d39 0x147426a45bf8176 0x13645b2839289ab) (w 0x163421e83e70b6e 0x27342c485db08de 0x1856287890889b3 0x8ea042c3cf0109))))))) (q (q (q (q (q (q (w 0x1a2c610423b817a 0xc6c53e4621882e 0x87c004837c8c63 0x247c15781e101da) (w 0xb2a076c28f0b46 0x3b40f2831916da 0x10ac3d886310c42 0x233c3d9828f0b46)) (q (w 0x1cbc23b876d1696 0x643d289d1119e 0x308459b85e281db 0x1a5c3a888b50636) (w 0x105c4c58b5d036e 0x1ecc1cd801901da 0x2f640e541e193a2 0xc433282311502))) (q (q (w 0x13044c18693002a 0xe6c1c08c2116a2 0x1ec2018c4170b72 0x16dc28580311696) (w 0x1ecc0f0872f08ea 0x1ea4076833113a2 0x6400e829b0f7a 0x178c2e1815a8063)) (q (w 0x56e49b80ed8bbe 0x177c47485c10d51 0x14bc29686808397 0x186c60081150cca) (w 0x20c1988417050a 0x1cca08ac101056e 0x14b404d41e194a2 0x204dc0010a52)))) (q (q (q (w 0x2d741d9837d957e 0x1a2434788770d72 0x105c1c08c21115a 0x143c0bd44778202) (w 0x5ee00c87430002 0x218451d850f0001 0x2132294c0310032 0x4fa294c5291696)) (q (w 0x8ba296c1bb00b2 0x64000852f8a1e 0x2d6c13485788b73 0xd5e20983568c37) (w 0xb0e2dc8a510585 0xb0e1618a510fcd 0x105c28585250135 0x16e628685c68137))) (q (q (w 0x105c1d883b50869 0x22742dc43b18202 0xec43e687cb0b92 0x1f3c05a87cb0a2e) (w 0xb0c08a84770662 0x26c1aa84170b92 0x26c29741158032 0x11d40f042c38032)) (q (w 0x45400c809b100e 0x145e4e887cc8763 0x2e84394824902b5 0xa142e9810517fa) (w 0x1cc42f38943194e 0x26b4332861110ee 0x308428786930d12 0x5ac00c809b082e))))) (q (q (q (q (w 0x1d62082c3b1022a 0xa141c382eb05da 0x105c21587310e7e 0x26b43a18001020a) (w 0x26c29481150762 0x1d02082c0190062 0x64161850f08ee 0x308434786b906fa)) (q (w 0x45600c84170702 0x1cfc42180c50ec1 0x162447081150fc6 0x16cc52889ad0a3e) (w 0xc404d81050c96 0xb4a018c42b0032 0x268a04dc5890b2a 0xc405b40c5894e))) (q (q (w 0xc43a380190c0a 0x143c1328852816f 0x58458741058a16 0x2dc08b81051092) (w 0x6400e83a30a16 0x62a082c03110b2 0x2e440af80d700f2 0x3143c885490346)) (q (w 0x179c47485e301e2 0xbcc33289ab0eca 0x30843ac869305d6 0xa1400c80b70702) (w 0xc43e981050fd6 0x4160188867082e 0x7408285371091 0x3c459a41058062)))) (q (q (q (w 0x105c61083590d12 0x128400e87eb022b 0xc4082878310ce 0x13541fd8a8882c3) (w 0x29220b5cbd1174e 0x111c0b5885308ae 0x743f584a1082e 0x219c0ac81611092)) (q (w 0xc43e981050f06 0x58601887b8820b 0x7bc1348be7011d 0x29bc0d1c9290bc2) (w 0x12843db8783011e 0x142c287811510a6 0x219c00c88590746 0x1ee4082828f0062))) (q (q (w 0x58208ac0310fd6 0x41408a8849127a 0x28cc01c41158062 0x141c3dc403996da) (w 0x157c49441619092 0xe44206879f0ade 0x131402d84dd03ba 0x1ee2132c5410a2a)) (q (w 0x4142e48381102a 0xc405b811510ce 0xc405b810502c2 0x2de36384f68063) (w 0x172428388dd1091 0x4560db8138820b 0x254a0b0c0bd0ea1 0xb0e08089890b06)))))) (q (q (q (q (q (w 0x123a176cafb0e7d 0x163c58543598636 0x1cba1bec4750b6a 0xd641be816182c2) (w 0x2d2c00e8031015a 0xd6606284b8803b 0x145a00ec01d0f71 0x1f3c05a8ca50a1e)) (q (w 0xdf601880c3003a 0x10ac2e4889d0c35 0xdf44ad81a10992 0x30c3e780b50a16) (w 0x2ed21bec031003a 0x16442cb84b31266 0x1cac44385771356 0x167c4fe81f30abe))) (q (q (w 0x56c286854704d2 0x143c0bd874102b2 0x29440b6873112b6 0x643a180010a16) (w 0x5ee1be8031003a 0x1cfc0d085410c35 0x1d0c000850b02f6 0x74215801906fa)) (q (w 0x74584803112b6 0x1d0405e876282f7 0x408087428343 0x684176850f0dea) (w 0x2384158829f038a 0x16cc52885890b1e 0x6401880ad135a 0x5ec28f842b0c96)))) (q (q (q (w 0x2b7436041a1803a 0x213c42286150702 0x68428580010a56 0x10ac00c864b0a3e) (w 0x12e20bdc01d02f6 0x1f140868be70ada 0x43628684d503ee 0x143c42485e50c01)) (q (w 0x142c4d9810d10a6 0x88c2af8bf2821b 0x214c286854909e6 0x16f442483ad0a1e) (w 0x68628585371356 0x6843c1815910cd 0x234223810d0fd6 0x74063876510b2))) (q (q (w 0xc40618747015a 0x4360bd87d302f6 0x43401880ad0ed5 0x1fac07887b68343) (w 0xe0443381050e9e 0x2164046850f10a6 0xc9c00e85071092 0x5ec08680310342)) (q (w 0xc628987b0803b 0x41600e8b0d0031 0x43600e8a550021 0x5ee28985111085) (w 0x7400c85f70219 0x6862fb87d6821b 0x44285842b06d5 0x41400e801906aa))))) (q (q (q (q (w 0x215a14fc10d0a82 0x4414f82ed8a22 0x7400c85f7003a 0xa7e28887cc8033) (w 0xdae4948a8d0451 0x157c1b88c0717e5 0x24f408643718446 0x177a00cc1050032)) (q (w 0x3ec44541058b22 0x643d6406d80da 0xdf64388138821b 0x10fa1c3c5c10bb5) (w 0x34e06983a3884a 0xd8a1d8c55f0aed 0x115e18a815b04da 0x242135c26b0125))) (q (q (w 0x6760af819d16e2 0x2062568081034d 0x69e1b081ab06cd 0x8445f3824103c5) (w 0x95612a82288357 0x11de0fb85a71241 0x123e1bc83751011 0x56c13f84130761)) (q (w 0x676038819c8763 0x7243c7838511bd 0x13de1f1839289e7 0x2e82283c2870545) (w 0x207c226833b083e 0xadc04188771772 0x301c281450d8202 0x27942b685670426)))) (q (q (q (w 0xeb228bc51d0972 0x2644f285171662 0xdca04cc51d0972 0xe3c1c5800b001a) (w 0x341bb84428717 0xe3e005800715b2 0x145e02a839d10e5 0x24ca1ebc3d70775)) (q (w 0x14be2e085298846 0x12e420189951161 0xf420a8451092e 0x111c5d08bc10066) (w 0x1b8c43b82b70106 0x40415f86eb0cf2 0x1994600833b050a 0xc540d3433b8dda))) (q (q (w 0x143401e8450882b 0x143643b8101103e 0xec229bc1bb1735 0x1643de87270a3a) (w 0x15be08089928763 0x16560ad834b08ad 0x41e3018107124d 0x2422cbc41f1845)) (q (w 0xdcc21e459f80fa 0x1c00685b986ee 0xfdc378840d0016 0x130a2dec471097a) (w 0x15241f844c3868e 0xfc62ef85e30b86 0xbdc1a045c78f06 0x1894473889a85ef)))))))) (q (q (q (q (q (q (w 0x1b605d861900da 0x174e09c8653151d 0xa8a2f0c0ad151d 0x188c4738877111e) (w 0x2ec2f2c1390c4a 0x166c165460181f6 0x15040d546058b1a 0x186628e896b0ae2)) (q (w 0x4246008c150cc5 0x4244a888948c37 0x25443ee4621867a 0x2eda318c2850212) (w 0x1bb4371866510ee 0x13d42d746338b5e 0xab60e782ac89eb 0xd4a323c0590e45))) (q (q (w 0x15d2324c21f0442 0x1caa326c5490472 0x110a333c1090202 0x1c005837701d6) (w 0x152e2a5838b001a 0x4fa30dc33d0c35 0x91c2ee4495892a 0x91e0d5821117ce)) (q (w 0xe2a2eec9810779 0x19be58780890b82 0x2da340c5c1161d 0x2de4a982bf0b02) (w 0xdf402b80b11765 0x2da1bec51710e6 0x1e1a05bc2c30b0a 0x1ce2161c7690b7e)))) (q (q (q (w 0x6a430045178f12 0x28fc3b686018942 0xbac189830304ee 0x1cbc20a8751034e) (w 0x2d043de87a30b7a 0xcf431941a78f72 0x1caa084c1090942 0xfc43bb468b9356)) (q (w 0x1a760058007001a 0x1ee45a08c2f034d 0x231c1878b408d43 0x69e3dc81a70d42) (w 0x3002076ca4101d9 0x2d8c11446a18bd6 0x16442e186f716be 0x2902351c5230a82))) (q (q (w 0x1e32360c27d16c6 0x177c3b482eb0176 0xbdc3c646c79762 0x6fc3b480bb0b7e) (w 0x300436385c11526 0xd542d786ed0cca 0xa142de874b10c2 0x1ab401d82c285ef)) (q (w 0x3b412482f70fde 0xfd2161c5bd0e96 0xc3c46b85e30b82 0xb0e52a82c30fae) (w 0x215c17bcb830c29 0x15dc285851d109a 0xfa420485610ab6 0x17ec38386710586))))) (q (q (q (q (w 0x92413e83550b92 0x7cc28142c381da 0xeb42ce85ab0a3a 0x1400184bf0532) (w 0x110c1bd839309a2 0x14e417582a3015a 0x170421185db0bbe 0x3aa14cc2230796)) (q (w 0x1c006869d062a 0x15d21fac5bd071e 0xa641fa8547081a 0x15940d5429984fa) (w 0x1d020d5c5c10bb6 0x9d419d45658c2a 0x159460080b10672 0x71c221837b157e))) (q (q (w 0xa8c15080ad0392 0x178c2ed82eb0b26 0x96c0d583f50a8e 0x1afc14c85530abe) (w 0x1b8c332861110de 0xa142d786ed0dca 0x16f413e84470212 0xadc04180ed0492)) (q (w 0xa860da8b9a8533 0xce608485f90edd 0xbac19dc0bb151d 0xd2c22b83f10ec2) (w 0x1bb439f877d0c22 0xce408485af0532 0x72a14cc0ed0b7a 0x13cc28b41cb989e)))) (q (q (q (w 0xfc417582a9038e 0x72c05d85bf0ee2 0x1b94315861110de 0x1ccc3f385af0dda) (w 0x9242de83550106 0x10140f541cb81da 0xd1c0f788f9025e 0x87c13e86ad14da)) (q (w 0x1efc0e587e2825f 0x16f4076812f0532 0xdc40bd41cb888e 0x72c223850b043e) (w 0x72e0d382c301da 0xdd4084866b02f5 0x3a4354800b0d3a 0x16242e0854701aa))) (q (q (w 0x235c2f18ac7142e 0x3b413e81cb061e 0x1dfa0e5c1a70586 0x11340438581120e) (w 0x17b42f581e504c6 0x1afc60082bf064a 0x1b8c080866510ee 0x16bc142868b0dda)) (q (w 0x142c2de83390212 0x9f420485770a3a 0x1dc2043c0ed0ac2 0x1b8c43b89bb1356) (w 0x21c39987e50b5e 0x142c1618447025e 0x158420485770a3a 0x1c5c2de827d01da)))))) (q (w 0x1882043c1a70396 0x18a415041cb8942 0x1fc15187230cb2 0xbac3b282630176) (w 0x1e0c2e385950696 0x28041cd81e50396 0xa66142810101da 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530689),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,66527433515093),(9,8597155608787969843348),(11,762659319474357768217977626628),(12,16979255381),(13,936845489248256133),(14,139096274690133),(18,125355601207437),(21,8560320698774942154901),(22,76473081517828224966885544),(24,125355600846953),(28,67102135271649454511538321),(29,106115154387101),(35,972878135497531540),(37,118758464233607),(40,59848580340445931772117127),(45,129757876101284),(54,28412966787175725985407001),(64,932349587141869713),(65,1491011),(66,8191286701271551254663),(67,76473708702623681219600471),(68,139103590449321),(70,9150346227178059522133),(71,9150409306713055330424),(76,4807503073280558772434379797242022),(77,1130507972356915350),(81,232751467765222564116929134614),(83,1044928033423761544),(84,1044941228167471268),(85,968373436358566035),(90,6235476935654773530676),(91,257522661221262924918764544022),(98,1117015316825890936),(101,9150292209824074612856),(105,118761551274131),(114,1031443076219117701),(118,16980123822),(121,4685864854622742921247),(130,16980402364),(131,983027757818548724375283187716),(132,4686017987457581506591),(134,139102449369175),(135,716156463525953662),(138,10330469431197724491796),(150,968374537145360519),(151,626462344531019271911291297944),(154,11437553313092724842521),(167,1914087020935282696),(171,389329884951174371177438964367626783047694),(172,4685864854622742945823),(173,16979968157),(174,37783433354946641343717405),(176,756690509506453525),(178,139102718107836),(180,12953452605),(181,1040457422366761129),(182,6715425574331791884309),(183,15385134050509878386741),(186,32039855016569794759639046),(188,15089819494548301324294),(189,126459139006569),(190,1324114369768120326),(191,3800421137435417001991),(193,16712007893),(205,1391626030229389320),(206,48060594305461619596001413),(207,9076770979996205965462),(208,98964167204916),(209,5132063718108029397041607838261368),(210,1540281106178498585),(211,1139547059462144087),(213,626469901608826078089954271398),(222,27918278760),(223,139101979811997),(224,162184811020387),(225,16711868585),(229,4685864846376405737503),(230,1873554624288948232),(236,99517413433477),(239,815235655193903188),(240,1121523860765065240),(245,54408155911284314405404804),(246,1040435979809603753),(253,855784546259615879),(261,2535558723118196651330078335598614),(270,1806001728584532012),(274,1076487319165960318),(275,13909236883231651323929),(276,12483674284),(277,484582695638971730457588180224453869322289),(279,136904767750198),(285,4685864854621132136473),(287,138555311210687),(291,5132068669869625429635903767519398),(293,139105000005837),(298,105015844151468),(306,1139537714687410357),(309,7674714831655569309836),(311,936844940431990924),(312,106115489931423),(314,3456759802610970293228846808983953707041439748),(315,12953534641),(316,936843839980814476),(332,23112760256680404695515608443206018099503599886361),(334,1139547607807819828),(335,1035926878462746676),(336,1261023840260243473),(342,846776247694762153),(349,11437445232199360462895),(354,12953313341),(355,869295345141883030),(356,104465886920854),(360,1107989974220185750),(365,7121258456901495808087),(371,257522057164172478927826354196),(372,136899466543252),(374,126452293902441),(376,9076622340864584360083),(379,4464607518978239930455),(382,307041168638452088749129244700),(384,106115557081245),(386,103915996954781),(388,16846364841),(395,824254950418931862),(398,7084410015749225414812),(400,1139536612759666865),(403,9150287705672744869909),(404,869296994207998111),(405,11363577191111229612061),(406,11437445226701466550279),(407,3136239256746529644569),(409,36573843357940076079423508),(410,136353938661496),(413,11363464595622852796441),(416,311992928795602618697247981598),(418,106115691282591),(419,106115691372716),(422,106114214781085),(424,616563055420211393316076634262),(427,129757942718609),(428,1117007070488682616),(436,80273342496835),(437,139100369043628),(440,70126220897294127646212265),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(446,127960626736659119885603408025052225150998),(451,16980476123),(453,1031444175731146949),(455,8412697199442136760468),(456,116561924366468),(457,125358017388676),(464,314470019275912684101796749334),(465,118761551200403),(467,972895727280783495),(469,126458200178887),(470,117661570228358),(471,126457663250566),(472,9335092919131074404361),(480,1139538263033880752),(481,6678405983748827086872),(482,15053020595190753755202),(484,112709740839044),(486,113809252466820),(488,120406322233476),(489,609136625549358419929361334407),(491,12101532531250101272584),(492,129757942767783),(494,59848912444900099224289344),(495,107598235323386772811522116),(498,1139529467276435661),(503,13208337187768711651407),(507,1769679),(515,32039854998555396720312336),(517,1117012568382251128),(522,16980123805),(534,1107986125795016852),(536,9150454360303662465054),(539,63140865368410444705342629295335899156),(544,116561924366501),(548,10367493555622657843225),(557,67103352950438941372235908),(558,8523395679932774531204),(560,11363464594523139842073),(563,12953452607),(566,16711868569),(569,972870438513442949),(571,70126220951341721758015622),(573,71636566447463096424087620),(577,1544768760739938326),(578,1040457421158785193),(580,2535563671855448907461402672087084),(583,70126220757662196286144644),(586,18135842811238431282331656),(593,9076667382909313130665),(599,1139531116677685405),(605,959367338091946117),(609,1040437629076996246),(611,15436906723),(614,102762421355449467036540948),(617,76473265998790206305050800),(618,1040449173949063318),(620,16980582613),(621,74357498236005666696650924),(625,11364333886018043682836),(634,36574064795469738422878230),(635,125358352932996),(637,131407277514886),(641,1071984270166769830),(643,1387141674538803220),(646,1022576859608056048777141886980),(653,14430150789),(655,16711999657),(660,9224371956382870790301),(662,1261043631469527057),(663,9335052420825128099997),(664,1860043276791988246),(665,59485062437019034444379789088444694532),(666,135802303979684),(667,1261043631469543441),(669,114852565098902885036040252),(671,1639378441399271468),(677,5132036482521540800242596785127576),(678,1044962122311065775),(680,9298230997419579277484),(683,314470321470415540720478142508),(684,1648378493358686254),(685,1648386740299874350),(689,131407076245678),(695,819741999438700567),(701,32039670540121858879045636),(707,1927607717301207090),(715,1540282755446136851),(716,70126220933327874010955926),(719,7674561686727914750087),(728,136904768676053),(732,972894627299377284),(734,16980287641),(735,36573843357952170841579545),(738,9076816018191838306482),(744,127555160875089),(745,18135916674775919785852948),(750,31435023104301719850500104),(752,1387190602873364533),(754,232759023736076107084845989908),(755,11437553318590417379350),(764,139101174309023),(766,1751936540138848260),(767,2810165),(768,38386604776478418539880473),(769,1787965337157812228),(770,116011228913830),(771,126033542186047456325828627),(772,1823994134176776196),(773,1842008532686258180),(774,13134568226422340083780),(775,113945243463828613737652292),(776,3547445),(777,1860053722890649650),(778,1612349146651205719),(780,626469599487903020087214702761),(781,38386604753960420403027993),(782,14499618272979467206722),(783,981897982156111924),(788,3514649),(789,3547417),(792,28412966809700322802835487),(793,36573843389496062011432982),(794,3547421),(795,1108016912255041711),(796,3514655),(797,3547423),(800,3186983),(801,106114683756605),(802,32038674285319895036256262),(803,1116971880478351369),(804,105015575683230),(805,1121522215525195945),(806,1139541561568633005),(807,1819512527466643500),(809,2531609),(810,3121461),(811,139103791849648),(813,869299194304995473),(814,3383607),(818,3547447),(819,711652309847171095),(820,477898051110336134828664234004),(821,1108012515215138985),(823,1139536614101991593),(825,7822243731756700311687),(827,1135006070667681844),(828,3514697),(829,855784545857036423),(830,1878068121400131634),(831,14610298737421724516418),(832,16980418779),(833,92368775725188),(834,1026900988382969956),(835,959367336615452819),(838,58035486812987758201766036),(840,3514709),(842,1107986125795221654),(844,9335183005420965167254),(848,93696436993075874351194137),(849,1139548709803647145),(850,119860593524904),(851,74960079298628309811388501),(852,981897982156128310),(853,954843394345042004),(854,1139516820879122591),(855,864771401797632064),(856,1134987379439861884),(858,9076662876011016405140),(859,3121509),(860,3481957),(863,3383655),(864,76473265998777012165517481),(865,3481959),(866,12101532530699875328017),(868,37480722203628425615786021),(870,80273342496894),(873,963850593599782998),(875,118757524684933),(876,1261021641035644935),(877,819735405523927094),(878,1035908187637710950),(879,684627416702812184),(880,810728206269186100),(883,13208364209916567396390),(884,869298644079050780),(887,657604719426961424),(888,139102919524565),(889,3416445),(890,3800484190580992409622),(894,3383679),(895,1040435979809628310),(907,139101174407337),(918,118761551470739),(923,9076770979995400183955),(930,76473819464163364680597673),(941,8412530547011919970441),(954,139102516584605),(955,711649014467035166),(965,36573843348953219870400537),(966,4464580473187864035348),(968,1117012568181407864),(969,130857722839185),(970,9150301217023463555192),(971,272378244514514778272236494870),(973,1540287703248216083),(974,9224480048822248685746),(976,1477295583722520584),(981,887309742174822532),(993,1139540462594072772),(1000,37782141979267693317365785),(1012,15384967400829514850329),(1017,8560329705973257527462),(1027,16711876777),(1029,1040432131183288470),(1030,1769677),(1031,7969961814377993781383),(1033,7674768869354344947848),(1035,16711852215),(1037,1116972980930379896),(1039,15237433991081509568534),(1041,1031423831812767891),(1046,10330424396850718212115),(1059,881501563393400308432514744324),(1064,15385039467769401614361),(1069,761194658957279365),(1071,116561924366473),(1073,42041865872276319979451679392716234775),(1079,3416421),(1081,28412966809682178847457288),(1082,11363577188362450542617),(1083,3383639),(1085,1265545583842967574),(1086,18740379584583234373206036),(1089,3210116307782828728345),(1091,9076843046387410395302),(1092,2576121061607172240042165914468360),(1094,28412966863725374375903249),(1095,1540282755446104086),(1096,1139540462594072724),(1097,1396149973036736534),(1099,3800443658184345960468),(1103,1067469668241670228),(1104,16980566252),(1105,13208364209916567396422),(1106,117112082702489),(1107,3800484193329906098198),(1108,1544781406935744532),(1111,138003005079700),(1113,13134550210373489418276),(1114,3416405),(1116,9076798002144061571207),(1117,14430150852),(1118,106115355779241),(1119,12953551017),(1120,1387138925356941332),(1121,136905774579798),(1122,9150274193224595308596),(1123,16980418748),(1125,2040023),(1127,16711606425),(1128,103366241001619),(1129,117110606307475),(1130,106115624304809),(1131,139104999710901),(1132,3088693),(1133,16712007895),(1136,139104999612573),(1137,16711868629),(1138,105015844151461),(1139,3416373),(1140,16980222140),(1141,1535760461839351828),(1142,25692699239112873404039188),(1146,1071983718196240553),(1147,792726454291169289),(1149,31133234447846164322787348),(1150,16980082797),(1151,1607841698129043538),(1152,1035926876180766772),(1153,1108010315185176726),(1154,972895730300870806),(1158,15384967400829514850324),(1159,860291444891771038),(1160,12953567401),(1161,1139538263033618601),(1163,2287643992258964013076),(1164,968374537145335958),(1165,689133764974985270),(1166,139101174366365),(1169,1387154318989631508),(1170,1112516666678870180),(1171,119998505593084561080893444),(1172,139100905971886),(1173,1387141674270367780),(1174,100617461989524),(1175,1535784652907249672),(1176,9076694401208206639236),(1177,9224371956382669463709),(1178,1396149973036736550),(1180,3514711),(1181,215426352397781691466688806934),(1183,125352781979717),(1184,1035927981732978822),(1186,9335160511064878760114),(1188,12953510045),(1189,1026926273861558336),(1193,26297162157928486757777430),(1194,106114684543133),(1197,810733705034899477),(1198,13909259409475521249300),(1199,136905708314793),(1200,1769617),(1201,1026919676791791668),(1202,1026920776303419446),(1203,103366375415972),(1204,10330568524683177787400),(1205,1040433780048076967),(1206,11363577185613537116185),(1208,106115557138606),(1209,1261083214357930004),(1210,1531292599561445461),(1211,1108005919353659590),(1212,99517749108884),(1213,11363577184513824161817),(1214,38386530966984125631946777),(1215,3481929),(1218,92368640614409),(1221,26297272838392927807021076),(1222,227806659927586938473215590408),(1223,16980025517),(1227,8560320698775009263749),(1228,1540278906014556182),(1229,9297983259302731743356),(1230,63475357754257671850197139),(1231,4706083583113257583045430704406660),(1232,15089828501747556081668),(1234,986391683158745236),(1236,1135043454063018049),(1237,1695903),(1238,16712007833),(1239,1400652473018236948),(1240,16980475965),(1241,824251650810216583),(1242,314463067140644518311135330335),(1243,130857454641328),(1244,7748766872050519959116362566647870),(1245,12618144960200696913945),(1246,124825649627337670324174870),(1247,574473093641755076055350427813),(1249,12544348967910376710169),(1250,9113736533434378395812),(1251,12617996332616565071891),(1252,8449424029661579591814),(1253,116562259910788),(1254,16712122581),(1256,2040039),(1257,105565935476894),(1258,12953567405),(1259,954862087519248519),(1260,1116958684661604383),(1261,3468402264857574031380),(1262,869298644079460476),(1263,102767107247278954608328724),(1264,9150337241971252297848),(1265,864774699862695960),(1266,1818831),(1267,1540287703248683030),(1269,972877037260972165),(1270,1062255322732092060519150829588),(1272,2924825),(1273,12953551007),(1275,14497276111),(1276,12655029431252921384989),(1277,1135024764445753439),(1279,106115624198311),(1280,31133566489222998084861974),(1281,986375740105851020),(1282,12953551031),(1283,1031424932129874068),(1284,11474266673745844420628),(1285,103366240837765),(1286,138553364283408),(1288,118207768871048),(1289,1135023662853726292),(1290,9076843046387410083975),(1291,139101174407316),(1292,923334691171475592),(1293,58337607609947170532606110),(1294,124807187701924),(1295,124806717800596),(1297,986407080079966358),(1298,477871152436927623944476999700),(1299,12952526909),(1300,12953510069),(1301,100063947726902),(1302,1040432131183132807),(1303,12953493677),(1306,1031423832416747653),(1308,106115154436246),(1310,1612345298226176038),(1311,106114684649631),(1312,139101174472878),(1313,12544348966810663952413),(1314,9076870068535266418886),(1315,7969952822021810364549),(1316,1540287703718486098),(1318,6235688627930359955582),(1319,1135032458745126981),(1320,16712007863),(1321,824258248953725061),(1322,125352782274665),(1323,1026907584580100126),(1324,1026920778719633462),(1325,1026937271394050132),(1326,138546787590209),(1327,16912425025),(1328,7785350250756039655556),(1329,959382732328190084),(1330,1026919679208005684),(1331,1135032458745421929),(1332,106115490046097),(1333,9297920205609078169724),(1335,103366241173637),(1336,139101174407336),(1339,12544240884268098887705),(1340,1265562078530797588),(1341,27808430103891370167140360),(1343,9261373529272213880982),(1345,1396149973036507155),(1346,12544200348019940556805),(1347,869299739899117598),(1349,227806659189820761615267733524),(1351,1387141674270367764),(1352,981897982156210240),(1353,119860593524862),(1355,972877035583185029),(1356,11437260579116744433689),(1357,125358017388685),(1358,16712122537),(1359,103366375415956),(1360,9298127387684947132540),(1361,13208337187768711176199),(1362,20871848040),(1363,1697874653382606856),(1364,4464580457792821968904),(1365,13134568226422474448964),(1366,972895729159970963),(1367,37480722217145821701881900),(1368,13134550210374026240036),(1369,70126147164364328347664516),(1371,108312969494662),(1373,76170185763930494244798588),(1374,117108257128581),(1375,1603340298196131908),(1378,981902380337037398),(1380,1531274456948449348),(1382,959372835784401053),(1385,8412674679794597789828),(1386,9334903780586948034588),(1388,1026940575633998021),(1392,58337164442179703958577177),(1393,12953550993),(1395,959366238379032733),(1396,7895918079571503816727),(1397,12544348966810663755801),(1398,13134644787616005505101),(1399,11437274089915626545177),(1400,130307430326404),(1401,1477290084553752584),(1403,1765480330611507246),(1404,103374594950219900188172295),(1406,1135026966690889852),(1407,1818829),(1409,1031427681043259561),(1412,16711491737),(1413,68916741526723105849024660),(1415,16980590821),(1416,16980123831),(1418,136900473200694),(1419,972895729294188692),(1420,846776247426293908),(1421,138549740429433),(1422,16711483478),(1423,12101532542245754421256),(1424,981901280825409620),(1425,756690505009897493),(1427,972878135497531528),(1428,12617996332616766644255),(1429,126455112474729),(1430,118757524668551),(1431,106114684592287),(1433,1044961022799421613),(1438,16712122597),(1439,959366238378991749),(1441,1540287703718486038),(1442,74357424264358147099312296),(1444,272378244514564324466885181462),(1445,16980582629),(1446,8449563661043385049253),(1449,14430150804),(1451,71939646596776409890603142),(1454,12617964804669589348377),(1455,12483698857),(1456,3088695),(1458,118761551708293),(1459,27808430103891370167156756),(1460,139104127328388),(1461,11437260579116945760281),(1462,105015642783903),(1463,16711983287),(1465,9076798003793396162710),(1468,761192459732680849),(1469,1139538264443338916),(1470,8560081976655523029127),(1472,14899929301),(1474,10330568530181138620424),(1477,16980590653),(1480,1818769),(1482,16711983320),(1483,1116998269227999352),(1484,14497276063),(1486,1031430430090764457),(1488,30830043577577798159613956),(1489,1139514621720789020),(1491,1040457421293019305),(1492,11363577188362316300317),(1494,139104060186781),(1496,139104999710877),(1498,981897982155882520),(1500,15237433991081979469849),(1501,38387232159450403762200638),(1502,136347831435329),(1503,792726454291046533),(1505,10330307299411780313096),(1507,18858582120),(1508,4464580457792821968916),(1509,3800484194429417340950),(1511,16711606441),(1513,71335183682455599869984942),(1514,74356907868128918665355417),(1515,13134550210374361849892),(1518,136904767946806),(1521,262470492037476332790507159556),(1522,106114684666013),(1524,16980476083),(1525,38386530966984125564821529),(1526,954848886466486293),(1527,524933729228546680282906247193),(1528,14430109849),(1529,71939646596761015184359593),(1533,864795044384989340),(1534,11363577191111095369757),(1536,11437373172956055117849),(1537,12618144951404268347417),(1539,117661570228361),(1541,118757524660360),(1542,10330559516384411435016),(1545,93696436993080272397582358),(1547,11400326545377130127382),(1548,972894627769155717),(1549,15237433991081509568537),(1550,8296352310013454361379438493581316),(1551,71335183677961894102401192),(1552,1531279404348096532),(1555,102762089250996398223433765),(1556,1531279404482338836),(1557,93091900287288364071419924),(1559,1139536063003795624),(1562,12544240880419607060505),(1563,1139511323186667673),(1567,74357498236005667501957255),(1568,9076667379610442629270),(1574,138551351042169),(1576,119688268305299409180672066),(1579,129757876101316),(1586,1035947774888738918),(1600,125909249401001),(1602,125907236135081),(1604,574468258824014910867908100249),(1608,106115490046121),(1612,1139538264443093156),(1616,13134550211474074664996),(1619,1540278906819895303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb46038003133d 0x214c28e81f30a06 0x212413e84470532 0xb0e3e980ed043e) (w 0x2d243c8849715fd 0x214c0d584c10736 0xb0c2a9855f04b6 0x1fac080884904fa)) (q (w 0x1d1c22380ed025e 0x12e20d5c8670b7a 0x31416183398ace 0x176c3b2861b0f06) (w 0x195c3c885c11762 0x9f443381ab0a16 0x3b409787eb0e8e 0x6ae3e984470b7a))) (q (q (w 0x219c28e829910a5 0x6ac20485610aee 0x111c09787d30fd6 0x16f43a3884904fa) (w 0x69c043871701da 0x22442a3838e810f 0x16f43a5412f8de2 0xa6620684b48357)) (q (w 0x215a161c0591709 0x1da422883b10736 0x16fc07d834b970a 0x18ac24b84a70f0e) (w 0x16bc37188770dda 0x1e1c1618726871f 0xb7c18f815f1722 0x177c2a4838f090e)))) (q (q (q (w 0x20142e084230bb6 0x16bc376862b0fae 0x154c30a88568587 0xe3e32b85750a3a) (w 0x10342ed85c316be 0x1afc1618a930a8e 0x213452a85af0dc6 0x35456941ab8356)) (q (w 0x4ba161c167000a 0xafa097c47101c2 0x13442c184c11742 0x2bc57c844306f6) (w 0x2f2409e80ad0172 0x1bb431586650202 0x1b8c43b86e510de 0x23dc09f43b18b5e))) (q (q (w 0xe4c22180ad0556 0xec43f784bb03de 0x108c2ed85df0a72 0x9a412483cb0b82) (w 0x18ac3ba87691042 0x213452a85af0dda 0x151c206838e87e3 0x1b8c35f83f11526)) (q (w 0x4bc3a581b70b5e 0x21344028a550ed2 0x263c1b582690eea 0x14bc3ab41ab8356) (w 0x2a3c3b980bb094e 0x16bc37686110212 0xfc62d3866a871f 0x1d5c3fd839502b6))))) (q (q (q (q (w 0x3ec30089bb08a2 0xbac24b84a70ee6 0x1fea1fac5c10bbe 0x57c04c87731376) (w 0xb7c114831f03de 0xe3c3ec83f5090e 0x176c2ef854905d6 0x21dc22385c10846)) (q (w 0x144c3e085af0dc6 0x18543fd40998ff2 0x195c2ba851d0aa6 0x10342ed85c316be) (w 0x1afc04c8a910a8e 0x16f439a85af0dc6 0xf7204cc7f90a26 0x11402980411112))) (q (q (w 0x35415586af041e 0x7bc1c98443015a 0x6a408487d90976 0x57e3fc851301f6) (w 0xaae0da8b910e29 0x12ec5b6867b0d5d 0x58c15583b10fb2 0x57c3b984a7090e)) (q (w 0x108c2ed85df0a72 0x1d5c3f883cb0b82 0xdac13482490eea 0x57e3fc8513131e) (w 0x14742a982f70ff5 0x151c20686570aea 0x1cd4289815f1522 0xdac13487f9025e)))) (q (q (q (w 0x6ac2fb8099131e 0x3ec036834a8133 0x279424b84ad0f0e 0x1bb4371862b10ee) (w 0x201452a87d70b5e 0xe4a097c5bd0e96 0x384222859b167e 0x249a0afc471114a)) (q (w 0x18744d08c1d08fe 0x156c36786d50da2 0x1e6c451838506fe 0x21bc43b86bf09a2) (w 0xe6c2d786e50dc6 0x20843a588570982 0x142c28e884d10c2 0x15842ba85770a72))) (q (q (w 0xfa41b5824904d2 0x4bc0af898f0812 0x23d43fd412f878e 0x1dcc08489bb0fb2) (w 0x21dc25683fd07f2 0x1cd44f285af0dc6 0x1fe4289812f0b7a 0x54c0a88be282c7)) (q (w 0x65c1c2837f006e 0x21bc2f584d10332 0x1a5c5e58b490c76 0x26ec07d81a90d3e) (w 0xde1cd84c10942 0x26409785f702c5 0x12c414c87908133 0x4be23883350de2)))))) (q (q (q (q (q (w 0x2b42218a9b030d 0x12043b28b8b0bca 0x1b41e585c10846 0x1e0c25881b101f6) (w 0x125c223812f0e8e 0x40404d87ea82a3 0x97c12d8b4901e2 0x214c2b184c10736)) (q (w 0x15e42a9850b0a3a 0x176c2e18b5f0aea 0x5440628547081a 0x4bc3a38849092e) (w 0xfc43f5409b888e 0xe541cd8bb910a6 0x1645c288730c46 0x1d940ad8b910e46))) (q (q (w 0x128419b80fb00da 0x152418f41518362 0x121c2ed85df05be 0x158a0a9c5c10846) (w 0x8a4489864d0a3a 0x178c2ed8bfb0b86 0x54c3c88547081a 0x58e57f879082a7)) (q (w 0x5443c181530a5e 0x219c40087d30136 0x26e223812f0e8e 0xe6c5a48555006d) (w 0x142c28e88530982 0x3ec3b288591032 0x5461cd8b48806f 0x157c42984c10a1e)))) (q (q (q (w 0x14e401b85770aa6 0x170437885db0966 0x21243c184b101f6 0x111c097874710ce) (w 0x263c1b582690eea 0x69c04380990136 0x218c3f54153892e 0x13041cd8b490202)) (q (w 0x142c28e855310a6 0x103432b85e30aea 0x125c0a980c50a8e 0x111c09787471092) (w 0x26c4c7836b04d2 0x54e0d380870132 0x170421182c3090d 0x13040a841878f22))) (q (q (w 0x142c28e855310a6 0x151c20686570aea 0x1e0c25080fb030e 0x9a411187751092) (w 0x17720a8c98f06d6 0x68c02c87eb0202 0x100c209856b0e46 0xe6c5f98852830f)) (q (w 0xdc44294197872a 0x15ac0cb81870a1e 0xdac11184470972 0x176c2ef8339131e) (w 0x1dd43b281b70b82 0x26c0a9815102c6 0x111c433812f0e8e 0x69c04c88011092))))) (q (q (q (q (w 0x18c41be409b810e 0x1474429839b1796 0x56c12482690aee 0x3ec0d8806d0eca) (w 0xff43c185bd0e8e 0x212440c8497095a 0x27943e984091002 0x69c04380990136)) (q (w 0x12b401b878280db 0x219c4f28747092e 0x15842bb85750a72 0x263c0af836b04d2) (w 0x264424806d0eea 0x10241e38087034e 0x1a8c33740378136 0x69c01b806d961e))) (q (q (w 0x21e08080b6806f 0x300204cc09d01d5 0x17a4228409b935e 0x1984361839b0c2a) (w 0x1f0a05bc6631272 0xdda097c38b0a96 0x3942c9824b0016 0xe2c097843d01a6)) (q (w 0xde26c803681a7 0x17e43bc40e5821a 0x17dc3fa8109021b 0x144c00c80371066) (w 0x17dc58887f48213 0xdc08487df1066 0x209c41780e50032 0xdaa084c019006e)))) (q (q (q (w 0x1624123412f931e 0x546293827d153a 0x5443fa80b70bcd 0xa6c4138a0103ca) (w 0x645e787df050a 0x27444144151806e 0x404419815102a7 0x2f3c58487df0e76)) (q (w 0x1c6a0a8c019006e 0x21cc4468053014e 0xaf42c287970bd2 0x1c5c3fa8331036e) (w 0x238405b81e50eba 0x20cc2c48101010e 0x2c2454e87df0e76 0xe6c2878527179e))) (q (q (w 0xdc00c851f1052 0xdc41381510f8e 0x29e08480e50032 0xb205bcb4b105d) (w 0xe1c590402d84ca 0x9f432b85790812 0x29c00c85410a46 0x20ca072c03701ca)) (q (w 0x5463fa81098bee 0x2dc01b801901ca 0xde01b8019014e 0x307a053c26d1481) (w 0x231c2c88313061e 0x112a05bc541161e 0x2b52072c36d06de 0x40c083415f9746))))))) (q (q (q (q (q (q (w 0x18544274103924e 0x93c57b41078a56 0x41c30a8a3d0c3a 0x207c2778450820f) (w 0x1c1bb416390ee 0x65e0678a4c830f 0x271a0d1c6d70296 0x1e6c29941a7883e)) (q (w 0xae427c41ab8736 0x4f2123c6bf137a 0x88c097424b8352 0x21dc35f81aa84b7) (w 0x9962f9885c8357 0x9942fb8b110ff9 0x11a440387b484cb 0xae631b85748557))) (q (q (w 0x2162161caa70b5d 0x2afa132c2ab04ca 0x157452242ab8702 0x20e4132886085ef) (w 0x248c21942658fce 0x1be1f0806e866b 0x140427f804f0405 0xa8c32a85d88407)) (q (w 0xcde17d80c70926 0x9da19cc4a11651 0x28bc4f98a3f05fe 0x13a40b787d28697) (w 0x2a42a8885303aa 0xd4c122840906e2 0x142c16e85710aee 0x9f4046836506ce)))) (q (q (q (w 0x1c0c2f885530f72 0x17d434b89391002 0x1e0c19e84a10672 0x16ec223841710b2) (w 0x7600e88650fd6 0x236314869113d9 0xdae06388eb1485 0x2f2212bc25713fd)) (q (w 0x2c243d7436d81f2 0xdc412436f907a 0xdfe01b87f686fb 0x17042ef831502a1) (w 0xe165878a5a82a3 0xdfc1c3c5f71081 0x54401b84651762 0x2bc20a8c4b70b82))) (q (q (w 0x1404f8443161e 0x177c16f85db02ce 0x144c5878834800b 0x1f8435687ae813f) (w 0x1404f878d050a 0xbac16f8245063e 0x2ec2ef85db090e 0x1d7c39e87c90846)) (q (w 0xdc0a885c1104a 0xdfc01b8386800b 0x162e0800511ae 0x16404fcb910e35) (w 0x235c3e380bb0586 0x4261c281090fea 0x1d7408481b5013d 0x54400284650e76))))) (q (q (q (q (w 0xdf2002c4b70b82 0x12dc002847108d6 0x6ec0d8870c800b 0x13e02782d2813f) (w 0x2792084c3130bc5 0xe0455541518952 0xb7e00c87ae82cf 0x178c21a85390c19)) (q (w 0x1e218fc8b510de 0x8e0c581890046 0x1eb2016c02d1655 0x16a45ea418b85be) (w 0x2b1400c8b2085bf 0xe165b0893486ff 0xbac18a8b23151d 0xe1c0b286a4870f))) (q (q (w 0xfdc2d786ed0c22 0x594016803082cb 0x12dc252846d0f72 0x2c443d287ad08d6) (w 0x22ea016c42b0f46 0x16f43d6416586e6 0xc3c190402d805a 0x29c40164387985e)) (q (w 0xebc511800c805b 0x18644eb80ef0282 0x1c5c23585bd03d6 0x247412b8223043e) (w 0xb4133836504be 0x5042068bf08283 0x31c4738a8e8283 0xa1415e86ab0cbe)))) (q (q (q (w 0xddc00786e1087e 0x2cb407881130db6 0x11ac58881410292 0xd9c175891d0e2e) (w 0xb41338365064a 0x5045df84728283 0xb4235826704ae 0x88e25284b68283)) (q (w 0xb40a08a41117d 0x29fa016c46b13ee 0xcea0a0c5db0b12 0x23fc0b3433b85f6) (w 0xc4c1a2438f882e 0xe4e1c5843c8627 0x265a1d8c51d0e89 0x2d4a1eec1dd143e))) (q (q (w 0xddc22c43e181ce 0x17dc36643e986ea 0x1f8400c87de87e3 0xfe6253800487eb) (w 0x1eb21fec9031429 0x11fc0834405979e 0x21dc35f8aed13ce 0x189431183ed10de)) (q (w 0x139c439813d0bba 0x41e1cd850f0982 0x2f4a1f6c30106c1 0x26a1f1c3c707c6) (w 0x25c458c409b850a 0x113601b87c88897 0xeda22bc54100b5 0x10ca1ccc3ef0732)))))) (q (q (q (q (q (w 0x17fc5ae43ef8836 0x116647e84d08867 0x11fe61082eb0b02 0x120623581191209) (w 0x2ce05980c10c11 0x3061b088e506cd 0x212222c4710889 0x129445c4085895a)) (q (w 0x12ce01b88648963 0x1b4a25ac1f5041d 0x1b4a274c0cd01ba 0x51a277c1110236) (w 0x18c36944f381b2 0x10cc43a44f980be 0xbec1b54433882e 0x21bc459842e86d7))) (q (q (w 0x1540d5442f916a 0x11bc41941ab80ae 0xbda28bc867100e 0x145c3de42f7874a) (w 0x147e2a184dc8a2f 0x43c0a581970291 0x37c00f814c821f 0x8f450d410f821e)) (q (w 0x2cba0cbc21f0442 0x11bc403452b84f6 0x310414a82288a5f 0x230407c8c168a67) (w 0x88c54945498176 0x158e4fb854b901a 0x158a2b2ca5f1009 0x5222b1c83308ca)))) (q (q (q (w 0x13143f941a38346 0xd1c48887bc8acf 0x32443de456b847a 0xccc3b4456b8ad6) (w 0xa0c15780ad01ce 0x16bc3768665057a 0xd143c38a550202 0x210428b88d5064a)) (q (w 0x20cc2b587ef0ac6 0x15422c9c1cf03aa 0x2ac429d45958a16 0x182c15e83c50afe) (w 0x199443786f3006a 0x127c24d80b9015e 0x2aa437686e5044e 0x16542d786330666))) (q (q (w 0xd1412f87870352 0x21a44108861064a 0xd94175884d0202 0x25c4133830d0ed2) (w 0x1fbc0ea81cf0b26 0x158c42080370ad6 0x24aa01ac1c50a2e 0x19943088c010c86)) (q (w 0x104c03c40af84fa 0x8a42af8577136e 0x2b40c6818905c6 0x1da41b18325122e) (w 0x15da0c6c2eb05f6 0xbc2af833396ae 0x2fc3b48ba10602 0x79441080bb0162))))) (q (q (q (q (w 0x2e8420f8b5c8937 0x4ec57c80570766 0xc9412683630936 0x19743148c01057e) (w 0x63449586510cb2 0x20841768511098a 0xa14080803710d2 0x9f4057869f0a16)) (q (w 0x29540e881d7038a 0x65422840af8fae 0x2e8457c803d1552 0xbe4177834104ea) (w 0x24ac12680b1017e 0x21dc60082bf1182 0x1bb437186650c22 0x1f5c14280af0b5e))) (q (q (w 0x7144108861006a 0x4041aa803710d2 0x15ac3f785631082 0xdc2b287bd0a2e) (w 0xd628b85631082 0x158c420803714bd 0xa423940af8a2e 0x2c648d81a28053)) (q (w 0x43c59683a30261 0x11c401480b1056e 0x74413e81ea831b 0x65a0cac4710052) (w 0x6340a44197846e 0x6540f1418d88e2 0x1b3402f804b01c2 0xadc0cb818d019e)))) (q (q (q (w 0x11c408780290162 0x2bc40285631066 0xa63de80350e96 0x22d4437847f0fd1) (w 0x115c5a68c56806b 0x2c62528b72815f 0x1112087c27d0421 0x16140ae418d81b6)) (q (w 0x15f419b41958afe 0x116a0cac19506d6 0x2c243dd41978956 0x10fc0108a628347) (w 0x78e0c68b2d029a 0x8de2a185230af1 0x22a19bcb090f45 0x17d43eb426184c2))) (q (q (w 0xdae16e83528683 0x1f521d1c25f0451 0x10441e04445806e 0x11140e187c88783) (w 0x4a409183e8888b 0xc075412388ba 0xfa622287a28253 0x88c4fb880d0c3d)) (q (w 0x1024206861e888b 0x70e0e187a288b7 0x5d222ec5270f45 0x19c23c828d005e) (w 0x104c22d89b50772 0x14c27685550806 0x75c0f585f10aee 0x95c19e84a104be)))))))) (q (q (q (q (q (q (q (w 0x1dbc1b2821f0152 0x270c3a9834d17ca 0x22d44bf870304fa 0x1a5c34d89390f96) (w 0x105c05a8b5d0a1e 0x16dc3df846f0f8e 0x1f343e78a511202 0xcdc39883e90b76)) (q (w 0x1e8c22e81c30f92 0x15dc12283a2805f 0x19da0e1c2dd0af2 0x119422241eb889a) (w 0xa361cf83ba84bf 0xbe3eb89d1005d 0xc0219bc30106c5 0xd364aa89f304da))) (q (q (w 0xc82017c02f0fa5 0xbda190c26d1482 0x16a423142f78b4a 0xffc130439f8256) (w 0x15c02a860284c3 0xcb6551832c8747 0xbda1dcc03d0c89 0x49416742f78a2a)) (q (w 0x1e4a1ffc5a9052e 0x37c523445d8502 0x8b611684d681bf 0x187a094c0090251) (w 0x1aaa231c4a50952 0x95223cc11b0222 0x4ea11cc2dd0472 0x2ec3af4255930a)))) (q (q (q (w 0x127e3e4849b8e7a 0x2bf226bc2a10e21 0x160417344ed894e 0x14ee16e8a9e8a2f) (w 0x28429d80a50dfd 0x2a7c04e86fe8143 0x2842ce82e105ca 0x27614784c50b4e)) (q (w 0x13140fe8b330451 0xa3c17840a1813a 0xaca052c5a70142 0xace0ed84df048a) (w 0x29415986370451 0x169c04e80a10a02 0x28d204ec28f098a 0x20ca050c1dd0056))) (q (q (w 0x17dc40140a58be6 0x76c01582b285e3 0xf4a0edc28f098a 0xa3c26285a70402) (w 0xacc24786828567 0xa3c26280a1013a 0xe2c28f800a8143 0xb4c172859d0846)) (q (w 0xa3c27e83ad009a 0x13142a68b330452 0xace2ae85a70142 0xb4e270899706e5) (w 0xb4c0ee8ba70d05 0x27415985050402 0xace2d380a1098a 0x8041ba81dd05a5))))) (q (q (q (q (w 0x274262850109fe 0x28615985a70142 0x27416981d51391 0xea461f4201898a) (w 0x157400342b38b4e 0x1382169c373071a 0x8a42e282d31392 0x2e9c27f81fd03b6)) (q (w 0x27414785a70a0a 0x131405082b30402 0x1c2e284da83fb 0xdd40ee84e1071a) (w 0x27414785a703b6 0xe9426282b30402 0x27628a80a103fa 0x1cf2050c4271289))) (q (q (w 0x20f20edc73b0032 0x2f0a0fec82f0032 0x153c08442018176 0xaf40be82be8213) (w 0x2cc20d8c2082fb 0x15c31e863f0bfa 0xebc22f42b380aa 0xb4e09685a91016)) (q (w 0x1ba1d4c475164d 0x47c277406f846a 0xab618582ac846b 0x12c21e9c0e907b9) (w 0x144c58f43dd884e 0xec62c483b088bf 0x70a091c5a50245 0x46c40741c38472)))) (q (q (q (w 0xe862aa83a0891f 0x2ba1f1c3e707c5 0xe0421740af8a82 0xdc610f8370885f) (w 0xd2072c0e50205 0x144442a40358186 0x7446448c848207 0x136e28887e48963)) (q (w 0x137e3a480c30fa9 0x7545ce896b021d 0x1d2a277c4c51666 0x1fb227ec7490be6) (w 0xd1c0f645058be6 0x1404129820283db 0x75408742038ae6 0x12140ea8ab2821f))) (q (q (w 0x5ac3f74485898a 0x111c0b5451f888e 0x5ae00c851f0a0a 0x2df426f86690e91) (w 0x642f98c4d04fa 0x142c001848503f2 0x14160b5842b0022 0x9f45be8ae10e95)) (q (w 0x4428580190aca 0x5ae0fc816b0a0a 0x5ac282c6770fad 0x142c00c842b090a) (w 0x2c6c001c0030022 0xe00187bd0032 0x5ae53385f314a9 0xe00880190006)))))) (q (q (q (q (q (w 0x5ae00c816b0021 0x329c14283250905 0x1fbc3eb83650216 0x1ef423b84ef04fa) (w 0x111c52f85f3100a 0x4428584170032 0x120e0b584c50006 0x173c0be81c10b0d)) (q (w 0x220c1428a09011a 0x1fbc3eb81010186 0x20143de847709de 0x642238a5f0be6) (w 0x139c008850b082e 0x5ac26284c90006 0x12c411441c18906 0xb74204840d06e2))) (q (q (w 0x9f41b383650386 0x17cc402874b0f7a 0x111c0e0850b14be 0x5ac00c80110856) (w 0x70c20684b08383 0x1d241388365147e 0x1f540ac878515c2 0x1fb462684ef04fa)) (q (w 0x70443487bb08ee 0x111c001816b098a 0x4428580190856 0xbb42f981028007) (w 0x4400c800302d7 0x4613e80308007 0xdd41bb82df0db5 0x20d400c88268383)))) (q (q (q (w 0x4f407e817884e3 0x5e441642df827e 0xb7c02b80550c16 0x1fd400187f680ab) (w 0xbec23042df9002 0xb6416b82bc85db 0x7544e5820285af 0x16c26285a503ba)) (q (w 0x236a0eec51518ae 0x2b412a42038a42 0x52c022819684ab 0x464240846b0dae) (w 0x65e01b87668233 0xb664188003107d 0xa8a1b8c47108d6 0xdd614282bd144e))) (q (q (w 0xa32230c4a7096d 0xe6433f857b0746 0x279a146c4190836 0x1fb220dc4171152) (w 0x26b43a4810114a2 0x11de3dd8527107e 0x137c20d83b50275 0x1d24287884b0c96)) (q (w 0x105c4f3869f0c56 0x30c1ba44819062 0x120400080b51006 0x279c34f86650c22) (w 0x2f3c4e887ed10aa 0x20c420b81a30e92 0x11dc41f87bb10ba 0x646587bb0a5e))))) (q (q (q (q (w 0x43a05ac0590e49 0x297440141a38a46 0xdd413d836486eb 0x9ee16585a310ca) (w 0x29ac3968aad05b1 0xc43242d986e2 0x95c18043758002 0x98a23bc21706ce)) (q (w 0x14540ff85030092 0x37c2cd89ea8093 0x7fe4ee896681bf 0x120608e81130d61) (w 0x21943dd82d90299 0xb66070800108e2 0x20fc0a68aad14d5 0x11ac16c883106ea))) (q (q (w 0xb644188375107e 0x12045358a108907 0x20fc24180dd019a 0xb6616c883106ea) (w 0x1eea240c28f1231 0x10425a448385b2 0x982163c2c70d62 0xfe0498097007e)) (q (w 0x18741d183d70779 0x24e2ad86cf0da2 0x197443b89990579 0x1f041a083e884c3) (w 0x9e2017c5ad005e 0x1604423407380e6 0x4fc61080570566 0xbc0d087d284f3)))) (q (q (q (w 0x1f4c58885048567 0xace15987c1005e 0xd06226846b0889 0x81a13cc1b704f1) (w 0x6843e042078086 0x1d4a0d0c02f0fa6 0x6fc2a9845d09ae 0x15fc3ea85f10a8e)) (q (w 0xcf407c8a990be6 0x125c25584630ede 0x199431586fd0972 0x6842d786ed0dc6) (w 0x1f4c3eb82b30f7e 0x1f4c3eb81eb005e 0x12940f542b3805e 0x258a1ebc02f0fa6))) (q (q (w 0x1f4c00285c1161e 0x19e41df8677005e 0x1641eb85af0dd6 0x100c209845b0e22) (w 0x1f5c01787d30566 0xace2068236800b 0xbc3e981eb0fad 0x97c057867683d7)) (q (w 0x1e8c13e82b303d6 0x1f4c0d0829f14ca 0x1600287d7005e 0x14120d0c0fd0db1) (w 0x1f4c00287310682 0x6bc5544005805e 0x304c60d402f80b2 0x40437686650dc6))))))) (q (q (q (q (q (q (w 0x97e13e838683d7 0x16ba14fc9710009 0x1a045624341870a 0x150429182b30d82) (w 0x2092159c30304ee 0xa6c24f80c70b7a 0x144c41a43858ebe 0x1b942d787af0566)) (q (w 0xc541c28a8f11ce 0xace58887e105d6 0xace15988bf0f5d 0xacc00287170f5d) (w 0x17dc2f987f7107e 0xc3c00242b39082 0x7fc06a82c6870b 0x2e7445e8a070976))) (q (q (w 0xb042f6886883ff 0x1b8c08081e51836 0x1d240d186ed0cca 0x68e01b85af05b2) (w 0x10c35880d51045 0x142c1e9810f0432 0x7545ce88bd0346 0x234c55d41a3806e)) (q (w 0x1fb2163c9710896 0xdc0ea81a303fe 0x277403d82628347 0x18ec46a827d0332) (w 0x2d2434f85530bd6 0x1e144fd81b51376 0x9ec078899b0e4a 0x65c43483470592)))) (q (q (q (w 0xa3c25d8acd055a 0x40c16c8749088e 0x68c42584c10736 0x24a03dc03710aa) (w 0x1e6c1f985ef083a 0x26f433c8451089e 0x1b8c375822710ee 0x40404385af03ce)) (q (w 0x40c1cd807b0fda 0x1d2440e885d10aa 0x43a03dc03705b2 0x299c2d740938a32) (w 0x24e049807a821f 0x65e0fc81f3058d 0x66614782ad03d9 0x196c16d83250c65))) (q (q (w 0x1d9c5e481b50e4a 0x25c422580ad01ce 0x4040cb809314ce 0x120c3a481990fda) (w 0x15c4b441ed806e 0x2e841ae86e90172 0x306c2cb8325007a 0x139c40e863308a2)) (q (w 0x21dc24187490202 0x7b4124826705b6 0x43c37686e30c56 0x24c53381990fda) (w 0x21a201ec037032e 0x299c08784f503d6 0x1d2408081e510aa 0xf403d80370906))))) (q (q (q (q (w 0x7d416340938346 0x1ec04987ed03de 0x2cca01ec037007a 0x88a03dc4c50a2a) (w 0x163435a409388ca 0x37e0a180de8173 0x43e41f83751061 0x65e187825f06cd)) (q (w 0x66617686530401 0x1d520d1c0c313b5 0x6441941eb8926 0x24ca0f6ca9d1186) (w 0x93417e41f9894e 0x7fe15f82bd05ae 0x20ca113c0c312b9 0x17cc124c8410006))) (q (q (w 0x1d72131c10f04bf 0x1213dc75f0006 0x10416442ad9452 0xa0404a42c78086) (w 0xb6611e834685af 0x20fc087803d0f75 0xb6e2418748807b 0x20d217ec0370565)) (q (w 0xdc3f0435d806e 0xe361c68006870f 0x18340b689650869 0x18920b6c7e312ca) (w 0x2c2a18fc13f063e 0x643af43d781b2 0x17d400043e98eba 0x7cc133821087e7)))) (q (q (q (w 0x42c1ce8450883b 0xe7615780048217 0x1eb2222c35d1095 0x404574444b8702) (w 0x1fd400c87f6889b 0x61e0058186889f 0x4ea22dc51711d9 0x107222ec6630c52)) (q (w 0x87c0f98267137e 0x2ec0cd82ec883b 0x118e0d485d28337 0x121600c87d106e9) (w 0x25da24fc0c71851 0xd343b644b18b42 0x1ef42fa81cb0f4e 0x1ecc1cd80190002))) (q (q (w 0xf5a25acb1513a2 0x142da858f172a 0x14ca1ebc475096a 0x168c1a48a3913aa) (w 0x23ec44b87a501e2 0xc3400244b58186 0x2d9427b843c8977 0x27342c6843d897a)) (q (w 0x1e92264c46f172a 0x252433e84890516 0x229c5a483a1049e 0x16ec3a8853d0d2e) (w 0xe3c4dd80fb1796 0x1eec250823b082e 0x232c3d7818b0736 0x142c3de87b50f52)))))) (q (q (q (q (q (w 0x27443d984c10b6e 0x13243d68b950f62 0x1d444fc8a48849f 0x1eec1eb84a1082e) (w 0xe044e887b30032 0x1ef4127872f163a 0x13243d68b950f62 0x1ebc4fb8118849f)) (q (w 0xa8c32c8691093e 0xbac46787a5050a 0xd343a880c713e6 0x93c3b6834b000a) (w 0x13243d68b950f62 0xe3e24984b48517 0x232c3d7818b0f76 0x1d44002828b0e5e))) (q (q (w 0x93c3b6834d0696 0x13243d689d10f66 0x1d441c78004849f 0x27443d9834d0696) (w 0x1ebc3dd84750e5e 0x1eb412784690316 0x954157418b8992 0x14141830d15c6)) (q (w 0x18ac3d2815901e6 0x3ec3a8869f1292 0x27443d9823b1376 0x1cbc26487ad0f7a) (w 0x93c23487af08ea 0x3cc0c5876c81e7 0x182431f801681e7 0xe240e482e682b3)))) (q (q (q (w 0x93e14088128317 0x4ea12aca6f0009 0xba145c057017e 0x29c1b0402f81f2) (w 0xc4403c40a786ca 0x1e61e589a51406 0x160c2c084cd12f5 0x1b9445a86ed0c22)) (q (w 0x6c03542af8186 0xe8c3d0401b812a 0x2561f0800480d7 0x1a92073c0e70009) (w 0x1ef2173c9f7101a 0x1ebc01b87bb0bea 0x3ce46580f30f4e 0x195a173c22305cd))) (q (q (w 0x9dc142878d0a16 0xbac1878303000a 0x6fc2a381610bc6 0x11620b0cb110f4a) (w 0x1e3437282eb10de 0x30c2d782af0896 0x143d88031050a 0x1a942e088d7161e)) (q (w 0x2c443d2816102a2 0x11ac39785f70f4e 0x1ee417384650f5a 0x1ef2018c7bd01e6) (w 0xc43d741618be6 0x1ee40b087bb006e 0x364002403181e6 0x3ce149800481b3))))) (q (q (q (q (w 0x120b0c1cf0009 0x76400241cf8562 0x9de168800483b3 0x12149c2ff0009) (w 0x38400242b18616 0xad615a800481c3 0x12075c29b01d5 0xa6c07740e381c6)) (q (w 0x346068800481df 0x12066c0cd0009 0x37400240d581aa 0x3a6074800481bb) (w 0x120e9c1d30009 0xa6c191428f851e 0xa46148800485a3 0x12173c3070009))) (q (q (w 0xc6c00241d583aa 0xc0e18c800485ff 0x12183c9670009 0x24b40024305860a) (w 0xc3651780048617 0x12187ca0b0009 0x24a4002431192f2 0xc6e34a80048633)) (q (w 0x12191ca350009 0x2ac0024361943a 0xe2652980048157 0x121c7c75b0009) (w 0x2b9c00243a18dd2 0xf5e47080048797 0x121a8c3510009 0x77c00243e191ae)))) (q (q (q (w 0x112e503800483bf 0x1222ccaad0009 0x1cb40024489952e 0x12d629a8004893f) (w 0x12266c6990009 0x10b400244d7986e 0x13be37f8004885b 0x256a251c4a30009)) (q (w 0xf0c00244f58536 0x13de34680048787 0x12282c8d10009 0x285c00245179606) (w 0x147e35380048a33 0x12297c9c50009 0xa6c18e45338c96 0x34e14d80d2863b))) (q (q (w 0x1212dc25b0009 0xf4c002412f825e 0xd2e1a5800487a7 0x1204cc29b0131) (w 0xa6c26f44f389e6 0x14d635a800489bf 0x12094c29b0251 0x774002409d813a)) (q (w 0x1206240800483bb 0x12241c4830009 0x65c00242db85b6 0x13a62748004832f) (w 0x1201ec03d0009 0x37c00240b98172 0x1603d800481bf 0x107203dc29b02d9))))))))) (q (q (q (q (q (q (q (q (w 0xacc41e416d8536 0x54e0a9882e8537 0x7641e801d10cd 0x80220ec2851751) (w 0x117415f420180b2 0x17e45f5877a88bb 0x24d419289108a77 0x14f6328865d0f5e)) (q (w 0x804108852b0e39 0x196429e862903ca 0x14ae3d7852704fa 0x14ac17685f9107d) (w 0x14ae3af87af050a 0x113419e81a910f9 0x1d7c24d852b0ef6 0x11da24dc8c30266))) (q (q (w 0x209223bc13b00a6 0x18a423b80c308de 0x11342db81350cc6 0xd34293827d0ef6) (w 0x11de461849b0f5e 0x10543af853b0f5d 0x14ae4e688251082 0x14ee3bc80190ef5)) (q (w 0x14f60a98019106d 0xe4e23284210725 0x10da0f1c47103c5 0x219a21bcaab0d6e) (w 0x70436f454d9352 0x153e51587ec8383 0xafa2aac5f30d99 0x2da445d42bf850a)))) (q (q (q (w 0xdd22adc5e30a36 0x163c0e7455d8032 0x15ae05681ce8ac7 0x1ee213dc27b0ec9) (w 0x111c4ed80f109aa 0x214c2ae8493018e 0x290c34488771492 0x15744a48765082e)) (q (w 0xc3f582ad13b2 0x103c03b826a89ab 0x22c169879100d2 0x11ac058814b033e) (w 0x3104110821f0852 0x47c2d4881b052e 0x26cc3dc4069831e 0x24215817101de))) (q (q (w 0x1d9401d87b88013 0x2603480090077 0x2408f846b0dad 0x6e209801a8013) (w 0x1a647388b50669 0x13543f580091079 0x6440c982bc8013 0x29c18989f280ef)) (q (w 0x29e2b185b48117 0xbac17a85e3107d 0x646159836e8163 0x1fb20c9c57b1869) (w 0x15920cfc75505f6 0x11343f04221989a 0x108c0c3426b8ade 0x4042e94187884a))))) (q (q (q (q (w 0x136026804e852f 0x20f2027c0d5039d 0x22405b42bd806e 0x2de061852c8113) (w 0x18440618c2b044d 0xf741d742278dda 0xb4e2d084690962 0xb4a189c5f50ab9)) (q (w 0x8b2169c9d1079e 0x309c217422d8466 0x541464233916a 0x178a19ac4350276) (w 0x175c21c43cf85fe 0x103e308841c87bb 0x230213cc0bd04f1 0x7fa211c5af11b2))) (q (q (w 0x1e3437681a90cca 0x3e42d7842306da 0x6415941ff850a 0x109600c836f06db) (w 0xaf2217c4770a55 0x99c018443585fa 0x11bc23282bc84cf 0xfdc23282fd07ee)) (q (w 0x11365a1883c87ef 0x107217ec02d05f9 0xe0439484f508fe 0xbf40a881da883b) (w 0x232c3a3447f87ee 0x11fc1fb81db0963 0xb401b836e89ab 0x1e0a23fc47f09aa)))) (q (q (q (w 0x232c42444d58116 0xfdc0a881fc8a57 0x64465842e8a5b 0xfdc30d8832885f) (w 0x105441283e908fe 0x14b41fb842f1196 0x22c3bc456588fe 0x14b421785650117)) (q (w 0x432217c47f07ee 0x20ca086c03107ee 0x1994086852d826a 0x11fc28985af0dda) (w 0x2eb2086c3f7085e 0xfdc08685c9113e 0x71422b88288acb 0x1d740ff85490a22))) (q (q (w 0xd542e4856517da 0x209c415842f08fe 0xfdc04583f7021a 0x2afc1ef81928117) (w 0xe0415781c90466 0x436372886f116a 0x10bc045815106d9 0x4600886568117)) (q (w 0xc40b6c16d01d9 0x9f432b80af0a16 0x3192057c50b0062 0x195c057817b0d02) (w 0x1444285808b04fa 0x1b41ae40af8062 0x34c0088ad882f7 0xb445d84650446)))))) (q (q (q (q (q (w 0x144c01880af02f6 0xc2008c50b0116 0x143c2ed88530762 0x1e444248af10212) (w 0x11942d8822301a6 0xb428588bb0a36 0x1e444e88c64815f 0xb4c0b6885281a7)) (q (w 0x22c008850f01a6 0x426285827d0cae 0xc20b6c8db1091 0x44285816d0212) (w 0x195c1c683908213 0x176c19080890b82 0x2bc28581090a82 0x126a044c08b0022))) (q (q (w 0xfa40f6853b0c36 0x17e420a8a9d03b6 0x22428589ad09b2 0xc40088089057a) (w 0x1cf423b8a9c8023 0xdc018883d06de 0x2be25287908113 0x1d9439181bf1722)) (q (w 0x22c4be81a9035e 0x2240168747105e 0x502084c86709aa 0x151c32b857509f6) (w 0x1e44094809907ca 0x88c21f831504da 0x1084232855b01da 0xb404581090a36)))) (q (q (q (w 0x22604488cb0112 0x1bb439d840f0e51 0x26614285af17de 0x2a3c5f684f50e75) (w 0x151c0df85e305d6 0x442d786ed0c22 0x14b43bc40ed8112 0x426590873b07f2)) (q (w 0x1df41c082af09a1 0x2112094c6e510de 0x4a40ff81418556 0x17242f188c70a72) (w 0x30c372886f06aa 0x1bb4308887505d6 0x4a604480110b5e 0x178c25c856d06cd))) (q (q (w 0x21d417581290956 0x442d786ed0c22 0x2ec420e41298112 0x2ed42e08b0f0e7e) (w 0x1bb4308808b0252 0x16bc372886f116a 0x4241b680890022 0x16bc376866501da)) (q (w 0xbf404480110116 0x3407540118112 0x24c21f880d062a 0x146c21084650ab6) (w 0x4401b82b30b7a 0x20f2008c08b0112 0xdf2044c03709b2 0xb4212851901c2))))) (q (q (q (q (w 0x440cb408b8022 0x24e19888408023 0x3ae21a83090bbd 0x308402b84910519) (w 0x19e4348813f14ee 0x1acc35d862b0d7e 0xe04260850f0d7a 0xf6410840ed817a)) (q (w 0x14e40e28b5f0a4e 0x1304076816717ae 0x136441b88250a1e 0x20e415b808313a2) (w 0xa6c00887f7036e 0x20d43af873d0632 0x3ac17f82e7006e 0x2002075c0370322))) (q (q (w 0x2b12084c44f09b2 0x2e441e089ab094e 0x2dc16a871d16be 0x189415d8a8304ea) (w 0xadc04180350cbe 0x1dec260818b1072 0xe0422d81c7065e 0x24c061850f050a)) (q (w 0x149c0ed8037104a 0x7f44e8853d1612 0x44084808904e2 0xe64086408981d6) (w 0x1b941c0885112da 0xcb437586790c22 0xa1426086ed0cca 0x222049c6e30d7e)))) (q (q (q (w 0x1cf2044c0370566 0x22401840eb86de 0x141412a881a8213 0x19ec1478317060a) (w 0x23c0718388821b 0x17dc3a5410d821a 0xc20b6c7350253 0x2a74018417b83a2)) (q (w 0x131464080308327 0x6fe2918030832f 0xc20e4c5170061 0x143c0b341d183ee) (w 0x3d407e85fc82cf 0x3034019817c81eb 0x18f432080f5057e 0xc3f04033802e))) (q (q (w 0x11ac23940f58fbe 0x5f6290810881fb 0x18a405b83570e39 0x14cc05888750cb2) (w 0x2242a0806d104a 0x440be87f70062 0x1b62d6836f0e7a 0x1f84044cbcf0061)) (q (w 0x2c614d806d80da 0xc20bec51d0061 0x86401841d383a6 0x37407e803083b7) (w 0x17cc24140fd8322 0x232c40d802d03db 0x1164366846b08b2 0x12ec15a41f788d6))))))) (q (q (q (q (q (q (w 0x5860b0803083fb 0x3f60c880fd03ed 0x52c02fc05f0061 0x7560ea803083ef) (w 0x7da0ffc8bf0061 0x64407e811d08d6 0x33407981ce81fb 0x8ce24487228433)) (q (w 0x476089811d1035 0xc2107c20f0061 0x111c12f41f383e6 0x9b400e882e84db) (w 0xa441ce426d888e 0x72060c2b50182 0x20ba00ec4470006 0xca400e40a5814a))) (q (q (w 0x9c607e82930562 0x26b423a8013014d 0x4c424f80a48027 0xac42238209147e) (w 0x29e054829e814b 0x111c098849f04d9 0xd141c2848301fa 0x294053820d06ca)) (q (w 0x3f4596814d0292 0x9c41c284830562 0x29606080310026 0x11c445e8a3f04d9) (w 0xa4c15880fd014a 0x4c06083850906 0x128c01840138062 0x4e1568012814b)))) (q (q (q (w 0xab43ef808b03d9 0x4c07080fd0006 0x4c07084470492 0x2c24018408b81fa) (w 0x2a64038030814f 0x23141a582ad0039 0x22c00980fd014e 0x22e29380308027)) (q (w 0x1dc2060c9110061 0x13ac4dc40fd869a 0x5bc361870309e2 0x4c634b869b1272) (w 0x8da06dc0db03c5 0xc20f1c03104fa 0x7bc18241ed842a 0x1c32104c28f0596))) (q (q (w 0x1e0a106c1b9035a 0x8563bd87790006 0x11e2119c2331035 0x46c00787ab031a) (w 0x6b43bb418d8222 0x8de06e80cd001e 0x9b63bc80030ef5 0x11ac13d81ad0429)) (q (w 0x1c3210ac47108ea 0x1d343bb81b900c2 0x3c030870a84e3 0x44413881ad0366) (w 0x3e0a48b2d029a 0x1742d1820d04f5 0x12c0a582cf0902 0x3c07082370ce6))))) (q (q (q (q (w 0x1c6a007c28f042a 0x6b638e87230006 0x13dc070827b0372 0x10c1a782cf0b46) (w 0x45c147805d058e 0x3c04283550232 0x1f4028803080bb 0x38413d81b9035a)) (q (w 0xeac02e81470752 0xa3c0428a2d0232 0x13a2028c00f022e 0x77c235881b0006) (w 0x52c1d480dd019a 0x1e4202ec117028e 0xf4446784e90006 0x77c1e483cd0382))) (q (q (w 0xadc06e80cd028a 0x2de401840858266 0x11ac13d81b9035a 0x214023847108ea) (w 0x3c08b805100ba 0xc4d986aa801f 0x13cc01884f910b6 0x2674023846b08e2)) (q (w 0x45c06c83550172 0xc445b64047801e 0x9da028c28f058e 0x76400f8b6d0ac6) (w 0x267402380511036 0x45c17484f30172 0x11e00780d906aa 0x1de43bd8a570a3d)))) (q (q (q (w 0x6b40d987810f06 0xba4023844b00ca 0x3640a4846b08e2 0x8ca028c031001e) (w 0x63202ec7830366 0x9b2032c2350006 0x18406f81ad0366 0x50c467805d00ca)) (q (w 0x14408f811b0222 0x11e023800f02e2 0x2ef400784d714bd 0x120c023814d08ea) (w 0x3e00784d701b2 0xc2023c5a30859 0x3c0944051825a 0xa3c028405d8362))) (q (q (w 0x1742fb878680a3 0x2adc09381fa80bb 0x1a1c2218563069e 0x163414780e70796) (w 0x1962fb824880c3 0x1862d4805d00c2 0x1c4187819d0309 0x2e6021859e810b)) (q (w 0xe741a782090061 0xa3c03280e70796 0xc2032c06100ba 0x764498839f14c2) (w 0x12ac055827716da 0x17403080650256 0x94c00d405d851e 0x6e03f812703de)))))) (q (q (q (q (q (w 0xc8c038838f0121 0x23c205810d01c6 0x18142c485a303f2 0xd3c03f801b0596) (w 0x38c042401b851e 0xdfc11f8b4480c3 0x27442d18bcf0b3a 0xddc1e483cd06f2)) (q (w 0xc14030808f07a2 0x49c095828f0796 0x1d1a00dc01b0242 0x224030c7830362) (w 0x6e007805d0036 0xf0c36f83890061 0x6cc39581270242 0x6c0b8800f0e12))) (q (q (w 0x273437a840480cb 0xc8c185871f038a 0x1c74377872101c6 0x49c09089d10b46) (w 0x6ec04f87230256 0xa3c078801b00ca 0x7d4018401b80ba 0x38c06886ef00cb)) (q (w 0x1c8c2d18047059e 0x6c02e828f0376 0xb3c03283c280e3 0x11e3a385a3008e) (w 0x5c4007828f00e2 0x11a038c01b00ba 0x1740b8800f051e 0x9405c40478036)))) (q (q (q (w 0x2f3c59e820506a2 0xc6c18283070826 0xa3c4e885a3059e 0x96038801b06aa) (w 0xb1c06280750b3d 0x1f40398b6d0072 0x1d43c840398826 0x163410281f904de)) (q (w 0xb24040810d0b12 0xe4209827709de 0x764282881a80e7 0x1cc1a78b6d060a) (w 0x6c401287830072 0x17400d8071008e 0x1d940db87468037 0x6dc2fb8768804b))) (q (q (w 0x3c1aa816d0036 0x11e0b083068073 0x6c01c80890049 0x2a945b5400f801e) (w 0x101a01cc7ef0037 0x17641db820107b6 0x126424e85bb02ea 0x3dc07d8a49150e)) (q (w 0x21dc4bf86f901fe 0x1a3c34888970c56 0x270c24986930d12 0x1f9c0418755033e) (w 0x30c1ba84170736 0x15dc144806a80bb 0x31442a982a704fa 0x12845dd89b90baa))))) (q (q (q (q (w 0x1c0c4928bdd038a 0x257c308897f0d86 0x24e41bd89650a4a 0x106c018869f0d36) (w 0x3f407d89e7112e 0xc943f3808300ba 0x105c4e887e50736 0x15da02ec0c306ea)) (q (w 0x154c389806b8826 0x1c0c09b85f1035e 0x1a7c49c83b50c56 0x9ac25089bb0836) (w 0x32042dd8a3f0ee2 0x257c13e8bdd0b16 0x142c28787e30062 0x1f7c1ba80c300ba))) (q (q (w 0x1f9439987e107ea 0x274423a846908de 0xe1c2a7405d864a 0x192202ec05d0fd6) (w 0x1b6a038c47108c2 0xc2039cb110022 0xdc35840758426 0x1f40b286d280fb)) (q (w 0x1cc1f886ae80fb 0x232c3c840738d62 0xf4403e837f00e6 0x1ce1e683c90d62) (w 0x157203ec03700d9 0x104c16b407f9386 0x216208824e8103 0x62a024c55f0091)))) (q (q (q (w 0x17cc039408f8192 0x143c20b820a8123 0xc204fc3810aba 0x9f401840ab84e6) (w 0x32613f80308173 0xc2066c2690061 0x7bc018406380c6 0x3660f8803081a3)) (q (w 0xc206ec1d70061 0x85c01840df8422 0x3860ea84e08063 0x206a071c55500e5) (w 0x3de0df80e311b6 0x38207ec0b90061 0x29c40d40e1837e 0x144c34240ff81c6))) (q (q (w 0x45e07b85af021b 0xe040b383dd10a1 0x46643788b50186 0x89c26783dd0f15) (w 0x48637288b50186 0x21bc090838109a1 0x43408b86e5055e 0x1a1407f86df00e6)) (q (w 0x232c40d40f781ee 0x238c35540f781ee 0x24440d40f781ee 0x302048c6cd01ee) (w 0x38c40d40f78692 0x10ca086c5b908de 0xe6c52886db02d2 0x1aac04886d30172)))))))) (q (q (q (q (q (q (w 0x22c07f86df021a 0x10ca08bc9d10dba 0x1b4c4e886dd0736 0x43435582f50122) (w 0x48603980ff0dbe 0xe6c34481ab0399 0x30a426083810232 0x168c59e86850a1e)) (q (w 0x45c35781210db6 0x1cc1b489d10dba 0x1b4c08686ab0186 0x1ce07f86df0122) (w 0x1aac04880030da5 0x1cc40d4091821a 0x40404f40738122 0x294434286db0123))) (q (q (w 0xde41b9808b01c2 0x1b7403980ff0dbe 0x90406f40e193a2 0x154c0f285710aa2) (w 0x38426486aa81ff 0x232c36940e19036 0x386071881b01c2 0x22ba071c4ad09d9)) (q (w 0x7e403c8a03004e 0xa8409d8767015a 0x61c57e872500b2 0x12e4204840d0826) (w 0x43650987851006 0x157424b84a1178e 0x20fc080800110ca 0x1574071810c822f)))) (q (q (q (w 0xa92071c785107e 0x5605f813b002a 0x11445d0839b107d 0x223c00a81a7103a) (w 0x1bb430886e310ee 0x5641f8bc70b5e 0x2fe0e8817d00e9 0x43653385670205)) (q (w 0x1d208cc0b905e1 0xbc2090c0ab02f6 0x8a414a804d068e 0x11443488870242) (w 0x40c08685a7098a 0xb3a026c06514ce 0x221c0908229052a 0x1d2032c5a7098a))) (q (q (w 0x19455080dd0232 0x15a406f406590d2 0x2a8400f802109ca 0x130c0bd80de81bb) (w 0xffc07041198172 0x4641104121803e 0xfec1d6806501ba 0x4342d384c50a02)) (q (w 0x1360268a670206 0x19605983ef0c11 0x2ce05580cd0451 0x3762498381086d) (w 0x15e2057c4a9015d 0x78a081c0b9037e 0x964284410d881a 0x39e07381fc8233))))) (q (q (q (q (w 0x2af2093c0cf0291 0x46c070412980c6 0x49a08dcc0b0296 0x17c07041118222) (w 0xe9a093c1290236 0x33c070412b80be 0x46e60c811a819f 0x4b60ed894103d9)) (q (w 0x50e0e8817d0061 0x37a0a2c2ef0a0d 0xd1a0a3c2cb0472 0xe64364414b82c2) (w 0x59626081671942 0x10c114816103b5 0x134c463404381b2 0x58619085150a82))) (q (q (w 0x2a4c11283a509fd 0x5f40f9888682db 0x2c00680e082e3 0x195c2204007800e) (w 0x164405984dd16f6 0x15044638b0f05c2 0x122c564400b837e 0x21bc35f867902ca)) (q (w 0x1b9437186eb116a 0xacc235854a801b 0xf3a0bac5f7006e 0x9e40b387690a72) (w 0x18ac45a886f006a 0x20842d786ed0dca 0x5d20c2c5f710ae 0x5d63a5846b13ee)))) (q (q (q (w 0x17dc01b82b3030a 0x17dc52a893f109a 0x61e01a81bc830b 0x12fc2b8847b0aed) (w 0x157c0b880cd0a06 0x5d20c5c17d03e6 0x17dc0c5812f030e 0x61401b82b30b4a)) (q (w 0x17dc426893f14aa 0x5d62fb88330016 0x1fd40088b110fbd 0x12f42068a90830b) (w 0xb4111818d93ee 0x5d401b82b308d6 0xbac1bd878a833b 0x67e06188c709c6))) (q (q (w 0x10641cc822d155d 0x130442881670872 0x67c3fc894b13be 0x22d443786bf0cf2) (w 0x1b9437186eb0c22 0x172406185af0dda 0x2a420d6c5110fe2 0x22845f483d50142)) (q (w 0x1b2c29c82310a7e 0x21bc02a816717ae 0x16bc37686e50c56 0x14443f885c90fb2) (w 0x33415c40558982 0xa3c0508a910a8e 0xdc15980550b52 0x1560978175030a)))))) (q (q (q (q (q (w 0x2a440d4815f11d1 0x12e425584a50ee6 0x5d401b82b300aa 0x19d4437816680ab) (w 0x1642ed83bf0a72 0x104c54887150b82 0x61402a8403081a 0x15d202ac51102ea)) (q (w 0x21bc0de40a18166 0x1584050853902ce 0x1fe44a580550812 0x4bc12d800b098e) (w 0x1fec39a8511035a 0x1560ce8175030a 0x1f8c29c89b110a1 0x22d4437819f00f6))) (q (q (w 0x16bc37686e50c22 0x544354407b8e66 0xf841c285c111d2 0x4458884db00f6) (w 0xdc159819d00aa 0x63202ac175030a 0xacc235822302ea 0x144c0c340b3806e)) (q (w 0x61400587f91296 0x2ce0ba80b30e6a 0x2762a0809d03b9 0x1fe44a585130315) (w 0x2cc097855f013a 0x1542d28175030a 0x100204ec0370566 0x12a420483a50232)))) (q (q (q (w 0x17042af88e90d52 0xf8409783850b22 0x2c440b08a5900f6 0x61404e8011005a) (w 0xacc02a85a502ea 0xe2c21e4055806e 0x88c45d842113ee 0xacc02a807b88ca)) (q (w 0x2ac2bc4055806e 0x12da04ec1bf0a8a 0x2d41de40b388e2 0x88205ac4030826) (w 0x6c3c2411980aa 0x5200dc7490fda 0x93437188770216 0x199408082bf1802))) (q (q (w 0x46200ac5af0dda 0xe642bd410b86ca 0x199435f8679065a 0x1b9437186eb02de) (w 0xe04260808f0dda 0x1ccc39f82850b5e 0x23e3a1873b0e82 0x183a0a8c0c10231)) (q (w 0x16bc2e685cb0702 0x23e39d808f0e7e 0x5aa021c04301bd 0x97c1b8415f80aa) (w 0x98a0b0c05508d6 0x284c419416b80aa 0x58425b416f80aa 0x1541a6801a82eb))))) (q (q (q (q (w 0x544192815f0232 0x17545428274830b 0x21d40f3814505f2 0xd0454180c312da) (w 0x1fbc42b874b050a 0x51604185f310c2 0x6c0c282c50131 0x184445a81450fda)) (q (w 0x16bc37686e50cca 0x57c08c805502ea 0x2660a8832502de 0x1fbc42b80931099) (w 0x6c2d785f3011e 0x46402a810d17e2 0x12ac192816f02be 0x1c20683d502a2))) (q (q (w 0x5ac04c84a9094a 0x1d241cd80b4811f 0xe6c362409390aa 0x17cc42b874b0e4e) (w 0x119420182b30126 0x19e425b84b91722 0x57c02a85af0dd6 0x15427e4093811e)) (q (w 0x129440680068133 0x1a0a2c4650952 0x11945cc418593ee 0x17cc01c8786830f) (w 0x2640af80550036 0x1fb42f98a868037 0x63c0c382b31802 0x16bc37686650036)))) (q (q (q (w 0x57c08c80550132 0x52200dc325011e 0x1bb407886110bc2 0x153a01cc5af0c66) (w 0x2cc049418780aa 0xbac01c4093811e 0x51415980b906ce 0x544192801b08e2)) (q (w 0x4640478093092e 0x1c9200dc18702be 0xd2c5c88785005e 0x4c04c815f00aa) (w 0xbe00d8119030e 0x2bac1b384bb0ed1 0xd2c3c38a990b0a 0x5bc05c802f0be6))) (q (q (w 0x1b9445a86ed0cca 0x4c04c815f0b5e 0xc940c381190036 0xe841b3402f82a2) (w 0x21544258a4f001a 0x1542d7816f0106 0x6c05c83d502be 0x12940038119021a)) (w 0x360b5802f0952 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16913473660),(1,8120885333),(2,127008962355252),(3,14631420108),(4,614076595801589187450920935455),(5,16980418772),(6,1035944474742587513),(7,100609676443681),(8,16980123703),(9,12953264180),(10,41875022609925735040104451347130523673),(11,762659319474357768217977626628),(12,16979255381),(13,126456051998773),(14,1116992773749923925),(17,7527118353371980054672),(18,9150287705672744706081),(20,11073994836),(21,8560320698774942154901),(22,139102650900633),(23,1035949974314467449),(24,127555161342088),(25,3457034780173342088990351197754152400674037764),(26,1032518461159475452188928942105),(27,2072663),(29,1116998822741868572),(30,9298122889581065871412),(31,8818480512723286368396),(33,8560127016499953066036),(35,103366375350324),(36,8523427190833897922695),(37,118758464233607),(38,76170886749221838834835561),(39,959364588171845684),(40,118209782014004),(42,2072697),(45,129757876101284),(46,65592121789856924073115701),(47,10268778631),(48,9150296712871999447073),(49,10268778629),(50,1002834193910409017964586123268),(52,15384998935372755279892),(53,130857454403729),(54,139104932773974),(55,1207024624592855044),(56,8080633276020989206681),(57,80273342496821),(58,1044931881714614408),(59,11437229051169432920091),(60,66195809783272061550067844),(61,1761493),(62,16980582614),(63,1531271707766267929),(64,106112604029064),(65,1491011),(66,923344037020311688),(67,31435871731111196889497625),(68,2039991),(69,2040041),(70,15827698275141298602004),(72,3800484190580992565273),(74,118211795460148),(76,10201538584),(77,26296424243129542303227924),(78,15369633965),(79,463926292795531286),(80,130857723101370),(81,232751467765222564116929134614),(82,1107991623890296884),(83,2039961),(84,2040024),(85,1450157),(87,1117015317564457080),(88,16980295766),(89,14899912857),(90,99141215308733240761171993),(91,10330559522983360274449),(92,1581233),(95,1040432131049029768),(96,1581246),(98,1117015316825890936),(100,1450129),(101,9150292209824074612856),(102,1450159),(103,959350843269759108),(104,12282355879),(105,981897982155620454),(106,117107988783156),(108,11745419399),(109,14295474329),(110,2535568626940816239302622966947860),(111,127555161342116),(112,9798992004),(113,381158125974259077034432046388347408687126),(114,14648255077280829923332),(115,959372834509135924),(116,117107988668468),(117,117655797940248),(118,7241082702925541322189292259483673),(119,7822122130718134927413),(121,12013690932),(122,963886880704634934),(123,12953510047),(126,127556302192776),(127,9298203973619301605415),(129,129757741711553),(130,16980402364),(131,20937876489859058136802284616439480328),(132,139103523487799),(133,12752126073),(134,15369609409),(135,138552828133500),(136,972894629782560915),(138,10330469431197724491796),(139,5111697096845005123313712759234585),(140,1572985),(141,972894629782560904),(142,9150553418602596302968),(144,7932924201697455186054),(145,8523395679932774604932),(147,972894629782560914),(148,14295441541),(149,118761685459079),(150,8560325178182092259462),(151,16979968052),(152,466888511384669673117611231649598252949543),(154,11437553313092724842521),(160,1603406818850963541),(161,127005875372168),(163,74357498046830842310082724),(165,869299743725232180),(167,1914087020935282696),(168,1556601),(169,116556286443604),(171,389329884951174371177438964367626783047694),(172,51177306289149382257757807293560307716),(173,16979968157),(174,37783433354946641343717405),(175,15436030057),(176,119311239946361),(177,124825465155388385798840342),(178,3992318007128340062201930750295545948561506370),(179,1603340847884836949),(180,12953452605),(181,14363033721),(182,609136625549358439173298159742),(183,14228070484),(184,135255434215599),(186,122060019015801),(188,15089819494548301324294),(189,15369347237),(190,1908967),(191,3800421137435417001991),(193,16712007893),(194,119861264703692),(195,12214804534),(197,9076838511993269559364),(200,14362550358),(201,2040054),(202,563009332753899549),(203,15504023725),(204,37780887443024900887027720),(205,37780887443024900887068680),(208,1261038133911388167),(209,28413151353713248545480726),(210,1540281106178498585),(211,1540282755445891091),(213,8376892688969767052951997208797193),(223,1908965),(225,127557309030589),(228,125906699345972),(229,4685864846376405737503),(231,97867541938228),(232,15503646887),(233,11074052148),(234,15369281588),(237,127555161325704),(240,1121523860765065240),(245,6715317473097865142326),(246,127554490237064),(249,15503581351),(251,118757524684935),(255,1581244),(256,1261037034668236817),(257,16711983319),(259,1035927981531652233),(263,96768164659336),(268,90170222338100),(270,1806001728584532012),(273,14698610903),(276,12483674284),(277,484582695638971730457588180224453869322289),(279,136904767750198),(285,4685864854621132136473),(291,1022571721747150195295640870967),(293,10330316308810393894920),(298,103366039478324),(299,12953444519),(304,15237402456538739040278),(306,7181353014),(307,12953460911),(317,1117010369560412188),(325,1261037034399776773),(327,12282388532),(328,12550823988),(331,26296350433634148407255060),(332,14899937485),(334,1139547607807819828),(335,106115557081140),(342,12953509940),(345,14362288214),(346,103365100077108),(350,139104865665144),(351,1396146124611698710),(353,4464580457792821952520),(360,9298010295745312423989),(364,869299744128032933),(365,138546787024920),(367,1117010369560707136),(371,139100906020916),(374,11363757328498918924313),(379,127008962699471),(383,139100905775156),(384,106115557081245),(385,139100905906228),(387,103366375276596),(390,12953428020),(393,69824827531329),(396,139100905914420),(397,1107986125392363572),(398,7084410015748688412725),(399,42040648717225507679179721829435736072),(403,9150287705672744869909),(405,11363577191111229612061),(409,71939646596776407676010630),(410,17979703809547347744009941635106730834743445386827967748030484),(411,869299193499730077),(412,12618144951404469870623),(413,11363757329598631878681),(416,4464580474287509905446),(418,106115691282591),(419,106115691372716),(421,12953313332),(422,12953313437),(428,1117007070488682616),(432,124807187562548),(437,860291444891828382),(440,1135026413377650809),(456,116561924366468),(457,1031444175865422030),(460,108210962388052657274740804),(465,1787965337627672585),(471,126457663250566),(476,32039153918684608174850087),(482,15053020595190753755202),(487,139104059891764),(489,1044961021926613044),(491,139104999415860),(497,8560325190828690899118),(502,106115624190109),(505,138555176247361),(510,609136625549164755797656281223),(511,118209782268051),(514,136903426236500),(525,3800421139085556629524),(529,4464580470439084851220),(536,9150454360303662465054),(537,26297272838395678129823769),(546,125358687879268),(548,10367493555622657843225),(550,103372308125947652242915350),(558,16624574865259053319356424),(559,12101609103439419719688),(560,14698610847),(561,148569429399759833485304578068),(563,12953452607),(566,16711868569),(578,3210116310531607797785),(583,972895729294188679),(586,18135842811238431282331656),(599,1139531116677685405),(600,118207701516312),(601,136347764326487),(602,135802303840308),(605,106115556941876),(612,2040021),(614,9335183005420361007156),(620,16980582613),(623,9297843628468399939605),(634,702645110458195989),(641,1071984270166769830),(646,1022576859608056048777141886980),(660,9224371956382870790301),(661,125358754955364),(663,9113736533434378256436),(664,1860043276791988246),(666,9076662876008936013876),(667,1261043631469543441),(678,138555109081153),(680,9298230997419579277484),(683,314470321470415540720478142508),(684,1648378493358686254),(686,8322211925),(689,135800693096500),(693,97867541151765),(695,819741999438700567),(716,70126220933327874010955926),(728,136904768676053),(734,16980287641),(735,36573843357952170841579545),(738,9076816018191838306482),(744,127555160875089),(768,38386604776478418539880473),(771,126033542186047456325828627),(772,1823994134176776196),(776,3547445),(777,1860053722890649650),(788,3514649),(789,3547417),(794,3547421),(796,3514655),(801,106114683756605),(803,1116971880478351369),(804,105015575683230),(807,1819512527466643500),(814,3383607),(818,3547447),(819,711652309847171095),(828,3514697),(840,3514709),(848,93696436993075874351194137),(860,3481957),(863,3383655),(875,118757524684933),(883,13208364209916567396390),(894,3383679),(923,9076770979995400183955),(966,4464580473187864035348),(968,1117012568181407864),(970,9150301217023463555192),(974,9224480048822248685746),(1030,1769677),(1035,16711852215),(1064,15385039467769401614361),(1071,116561924366473),(1079,3416421),(1082,11363577188362450542617),(1083,3383639),(1085,1265545583842967574),(1097,1396149973036736534),(1104,16980566252),(1105,13208364209916567396422),(1111,138003005079700),(1114,3416405),(1117,14430150852),(1125,2040023),(1133,16712007895),(1139,3416373),(1140,16980222140),(1149,31133234447846164322787348),(1158,15384967400829514850324),(1159,860291444891771038),(1175,1535784652907249672),(1180,3514711),(1181,215426352397781691466688806934),(1183,125352781979717),(1188,12953510045),(1189,1026926273861558336),(1193,26297162157928486757777430),(1194,106114684543133),(1200,1769617),(1209,1261083214357930004),(1210,1531292599561445461),(1214,38386530966984125631946777),(1215,3481929),(1221,26297272838392927807021076),(1222,227806659927586938473215590408),(1236,1135043454063018049),(1245,12618144960200696913945),(1256,2040039),(1257,105565935476894),(1263,102767107247278954608328724),(1264,9150337241971252297848),(1265,864774699862695960),(1266,1818831),(1267,1540287703248683030),(1272,2924825),(1275,14497276111),(1281,986375740105851020),(1282,12953551031),(1286,138553364283408),(1292,923334691171475592),(1298,477871152436927623944476999700),(1311,106114684649631),(1313,12544348966810663952413),(1320,16712007863),(1322,125352782274665),(1331,1135032458745421929),(1332,106115490046097),(1339,12544240884268098887705),(1340,1265562078530797588),(1341,27808430103891370167140360),(1347,869299739899117598),(1349,227806659189820761615267733524),(1351,1387141674270367764),(1356,11437260579116744433689),(1365,13134568226422474448964),(1392,58337164442179703958577177),(1399,11437274089915626545177),(1401,1477290084553752584),(1407,1818829),(1415,16980590821),(1416,16980123831),(1419,972895729294188692),(1431,106114684592287),(1438,16712122597),(1444,272378244514564324466885181462),(1451,71939646596776409890603142),(1458,118761551708293),(1459,27808430103891370167156756),(1463,16711983287),(1469,1139538264443338916),(1472,14899929301),(1480,1818769),(1482,16711983320),(1483,1116998269227999352),(1500,15237433991081979469849),(1502,136347831435329),(1507,18858582120),(1509,3800484194429417340950),(1524,16980476083),(1526,954848886466486293),(1534,11363577191111095369757),(1536,11437373172956055117849),(1537,12618144951404268347417),(1552,1531279404348096532),(1612,1139538264443093156),(1616,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xcd41e281e902f1 0x25d465083990582 0x213449f80f90982 0x342f988570f0e) (w 0x54408683250282 0x1294255800707aa 0x1afc33c802f0952 0x199431588b510de)) (q (w 0x1bb437286e30dd6 0x57c0b5816f0b5e 0x6c00980990106 0x10fa006c1870232) (w 0x6a45e38139015a 0x2543c2876701f2 0xf41a5842108ca 0x464009809900aa))) (q (q (w 0xa0c2b58138805f 0x1da454c80f90352 0x39c332862b0f0e 0x16bc01486ed0696) (w 0x544192802f0be6 0x4c04c800d0856 0x57c08c81870036 0xebc39b80ee801b)) (q (w 0x123c4fb8b170dae 0x5ac2d48161023e 0x6e00681191292 0x104c5348243012d) (w 0xb0c02980590e4a 0x1d9c3c280c70352 0x4644a4815f00aa 0x124c034402f801a)))) (q (q (q (w 0x13d42f9876905f6 0x2642d786e5005e 0x42c1a383490036 0x57c08c80b91292) (w 0x49a00dc16f001a 0x1d24017c4710222 0xe602a801b001a 0x914121803f0141)) (q (w 0xd941a183470692 0x1c9401ec41314d2 0x2e44a487670402 0xe42d786ed0c56) (w 0x340af811900aa 0x34017874a8073 0xfe01c85f30036 0xd9415985bf150d))) (q (q (w 0x2e44a4876900f6 0x6c00682b70232 0xfc0af80390be6 0x6c156800c8037) (w 0x52c183400d8232 0x6e05c80a506be 0x103400384a502e9 0x2e41b383650386)) (q (w 0x5ac006811902fa 0xdc40b5803993ee 0xb4201fc09900aa 0x1024003807101b6) (w 0xbc1b282dd0386 0x340be80b906ce 0x46402a8371101a 0x1184256800680e3))))) (q (q (q (q (w 0x264038803e811f 0x5ac0b08038807f 0x243c1b240398132 0x2e41b3802f01be) (w 0x2cc406808f02fa 0xe4215802908e2 0x46404c803f0be6 0x2744254039801a)) (q (w 0x14c1ca80b508be 0x79407880750b32 0xd0444984ab068a 0xd8c09a83250f0a) (w 0xbac0e286650cf2 0x1e3421186ed0dd6 0x137c0b588690b5e 0xe4099805502de))) (q (q (w 0x46405c800d02fa 0x804506403f850a 0x1d9c43a86590c52 0x4641b1833705d6) (w 0x2832038c03900aa 0x76a047c97d035e 0x8627283910042 0x24e1a2817b0a8a)) (q (w 0x1294038808f0f0a 0x131417b800702e2 0xe401f8a67021a 0x16940b7805510d2) (w 0x2e4006817d02d6 0xb6406f403f8232 0x1fb40e88a0506ca 0x340be8055007e)))) (q (q (q (w 0x5201fc1190172 0x21a408c8355022e 0x5601c82b300aa 0xcdc2af81f30a05) (w 0x18040e58767072a 0x5f402a88690072 0x1c608c80b9001a 0x157c0f980490665)) (q (w 0x38a024c4c502fa 0x2ec54786590c52 0x1c402483370ece 0x341aa836305d6) (w 0xacc08080b910d2 0x54533810d0072 0x46402a803f00f6 0x154c035872480e3))) (q (q (w 0x15f409e85f1035e 0x72c2508c030766 0x198c49c86290202 0x1ae60086650e0a) (w 0x1ac3c281970689 0x545338071064a 0x21a401c807b0566 0x340be803f00aa)) (q (w 0xb0a00ac1190172 0x2cbc05d87850352 0x37c02680530ece 0x1fb40e881431292) (w 0x4640be80b9002a 0x5602a8039001a 0x10e41c083830065 0x19943158611116a)))))) (q (q (q (q (q (w 0x1e3437686e50baa 0x208400684e70b5e 0x61c14280150be6 0x1da2019c0390186) (w 0xd8c19b82eb08c6 0xb8c243403f81f2 0x63c01f835305ca 0xfe0c385f30232)) (q (w 0x40c10084130e4d 0x65432c85390c52 0xcdc175876910ea 0x542f9803906c6) (w 0x1e1c04981190172 0x5c42528427007e 0x295408684c502da 0x5bc2d280c30066))) (q (q (w 0x542f9803902d6 0x46405c800d02fa 0x119c6004033830e 0xafa01fc0b90cca) (w 0x14c32e807503ca 0xa1419d819b0ca2 0x2e40248336809b 0x140c022820e8093)) (q (w 0x157c0f9857716ae 0x46405c800d02fa 0x8c21d896080d7 0x8a418082e30312) (w 0x1343b4804900d6 0x131402d84e10a8a 0x1bb42d78a55021a 0xa41598101007e)))) (q (q (q (w 0xe4019842b00f6 0x340be80150be6 0x8e0c381190172 0x2ec3c381a90929) (w 0x1da40e28b2f05f6 0x3f44a480df00a6 0x5f405c802303a2 0x17cc01c800d0232)) (q (w 0x13142a84015802a 0xd9c14f855f02e2 0x8e05c817d061a 0x2d5c28180450061) (w 0x70c2c5855f03e6 0xd941b38023053e 0x3402a80b902fa 0x1ca006c119002a))) (q (q (w 0x11a00ac05f00c6 0x99c1f640238606 0xa440e7403386ca 0x7540b8802b0452) (w 0x160be84c5000a 0x5f406681f30061 0xe614885c48063 0x326201fc0f90495)) (q (w 0x21241bd81c5037e 0x30c428890d0552 0x1ec417404591ce 0x1a024c8cb008f) (w 0x1e2558aff13ca 0x2bc50c806112e5 0x1c8c5c880c90956 0x1363a380c3016e))))) (q (q (q (q (w 0x214c2d2817102b5 0xd4175850f020a 0xe040268625008a 0x10ac3a3800b1092) (w 0x232c4d488cb0092 0x2ba01ac8cb10ce 0x12625e84b7081a 0x232c01a805588d6)) (q (w 0xb344e9831c806b 0x2fa4417897d0fd6 0x23a403d845308aa 0x219c05780490a8e) (w 0x15343a384ab0f06 0x612024c02506aa 0x11a030c2990446 0x124030406b8926))) (q (q (w 0x1c8a038c8cb006a 0x11431280b71722 0x1194417849310ca 0x1d943a382f300e2) (w 0x15446580350092 0x5dc15140359196 0xcf432f80a311ce 0x2ec142813501f2)) (q (w 0x14c0428646808b 0x4458887ea8093 0x1294254839280e3 0x2194035876480e7) (w 0x1ae01a880100e2 0x1e0a03ac1af12f9 0x25243f5807512aa 0x2e4403d8723105e)))) (q (q (q (w 0x200405c874700d6 0xee2035c867006a 0x1b9c45185f1067e 0xa1c35f86fd0aae) (w 0x4fc0cc81c70c46 0xbec05d85bb092a 0x206442c80450352 0x6a424683d5092e)) (q (w 0x191c39184ab0f06 0x124c417846512c2 0x1d1c03888650eca 0x2124429850f10ce) (w 0x200403580af021a 0xf9c45d4045806a 0x20bc022817d0af2 0x1c443287650926))) (q (q (w 0x103401a88010172 0x2432022c06b015e 0x30c1c0865f0baa 0x1ec3f5882f026a) (w 0x43442480451292 0x1ac25580af0f06 0x1c4432874710ce 0x11646580351002)) (q (w 0x5340a481130029 0x4a4067406b808a 0x216235812b00eb 0x35c065811d03ed) (w 0x21441784930eca 0xb4432846b00d6 0x11b401a8801008a 0x104c081402d808a))))))) (q (q (q (q (q (q (w 0x29dc10088490e46 0x176429c807b105e 0x18a417d802d0b76 0x184437d86590d22) (w 0x1c4432828505da 0xd643387471002 0xd4022c34d0ec9 0xe0400b40359002)) (q (w 0x68403284390c7e 0x21ec14588e7116a 0x4d407c833d0cbe 0xb443380350f06) (w 0x20bc06182851032 0x80200bc74700f6 0x1ec41780690c4a 0xbec3a380bb005a))) (q (q (w 0x1c443289490eca 0x5c3f5803d0e46 0x18200bc8010172 0x2c01ac46500e6) (w 0x2aaa005c0170a9a 0x185c429806f0a1e 0xa240e283a3017e 0xaa40c080c90fd6)) (q (w 0x15c02c832b17fa 0x18d435c80530c8e 0x1a4c3478a7b0c22 0x2ec40c8a770702) (w 0x212402382f30e8e 0xb43b280250016 0x29e40264047802e 0x1ec41780c30702)))) (q (q (q (w 0x212400b8747005a 0x2e02a80470016 0x217a00bc92f0871 0x5ec0ed84e507c6) (w 0xb610f80ab0a8a 0x76a005c8cb0015 0x4da023c0df040e 0x1363918647036a)) (q (w 0x18600584b31079 0x14c2032c0bb08c5 0xaf2034c6230b0a 0x190c547406b8016) (w 0x189431188e704c2 0x10241ac406f8276 0x1a40cd4073878e 0x2c41e8647009a))) (q (q (w 0xa0401e40698176 0x1fac01d874700d2 0x17b40b182468077 0xbb404d86510bd6) (w 0x1a614280bb05f6 0x191c02480c51721 0x19943508b488093 0x212434f84c10a1e)) (q (w 0xd6424b810d089a 0x20f43a3839b0972 0x9c03c40858016 0x280c29488af0826) (w 0x21420680c50f22 0x1cc024806f015a 0x1d1c05c80690eca 0xec005883d0736))))) (q (q (q (q (w 0x1ac432880110ce 0x17b4286402790a6 0x66c04d865100ae 0xee14282fb05da) (w 0x157c6008325066d 0x79431185030cba 0x1bc22e813b072a 0x5f401d87650092)) (q (w 0xdc43284e70172 0x1fac142800b107a 0x2ec022403b8e8e 0xec43340458e8e) (w 0x200401380f7008a 0x200451287ea804f 0x2c41e87470186 0x2004013882f01ee))) (q (q (w 0x40407b87ea804f 0x2c41e8747004e 0xbec03240279002 0x1e0c0e588668077) (w 0x2c41e839b004e 0x21dc4dd8866808b 0x1d9405d804d0c46 0x1143f58949007a)) (q (w 0x9c3c180fb10a6 0x2e43a3800b107a 0x9440ab40459002 0x18b436885590436) (w 0x6940d385f101ca 0x18e449c87050516 0x2ee433186650c46 0xec19e8135072e)))) (q (q (q (w 0x12842dd80fb0396 0x19c02083fc8077 0x50c01e80df003e 0xec3f585a703a2) (w 0x114273817d10ce 0x1d1c005883d0172 0x1c443280270f06 0x2ef4030401f9002)) (q (w 0x191a00fc01f004f 0x11f40aa403b9722 0x182420f860702e6 0x10610e864f0c5e) (w 0x1e540fb80750291 0x82022c12908e2 0x132c424810d037e 0x1a243088613054e))) (q (q (w 0x31c0ae8a430d26 0x16ec022882f082e 0x2c41e88670c92 0xbac43287eb050a) (w 0xb4411e82450eca 0xd9c038836505ba 0x86400801f0172 0x36c1a6801d105d)) (q (w 0x2c41e88010042 0x10c200ec027003e 0xbc41780c10012 0x2600e82b7003e) (w 0x7c00e84710235 0x8408880148043 0x5600f801d08e2 0x20bc2ae8009172d)))))) (q (q (q (q (q (w 0x219c005883d002a 0x24005807c8013 0x76053874a802b 0x20fa00fc0a70e75) (w 0x1324004402180da 0xbe0058825004f 0x2cbc51f821f008d 0x197409a877b008b)) (q (w 0x274415b88750ca2 0x1fdc05c88410116 0x5a4017800b0012 0x2c3fb80b90fc2) (w 0x1642e880168093 0x143c17d80dd0926 0x20d43af871d0702 0x1245b78949007a))) (q (q (w 0x274441b87f70172 0xbc061800b0042 0x842fa80090116 0x2c42080090016) (w 0x86233809a802f 0x1de4010834d17d9 0xe6c05c81cb02d2 0x2400b89d11052)) (q (w 0x11bc20287df1066 0x1fd2010c0090152 0x2404580210306 0x68c01981ea8043) (w 0x1dc42b784a100ba 0x157404589d1008a 0x24570800b0152 0x22c52880170172)))) (q (q (q (w 0x2b843f7402f8012 0x22c05c802f14a2 0x102017c0170012 0xe0c17782f903ce) (w 0x10cc4c589530d2e 0xe6c47d89e70836 0x5fc08080c30aba 0x1fec3f88417050a)) (q (w 0x1f643fe800913a2 0x181c0ac4033802e 0x198c32c838300ee 0x27c20d898b0d2e) (w 0x30c1cd89e7011a 0x105c142817f0202 0x1fc400b87d90066 0xbc00489d10ff6))) (q (q (w 0x6ac0a740338042 0x143c344868f0736 0x1fe44a589df0982 0xcc15b85a3167a) (w 0x274401787f10ff6 0x8406184170012 0x16445bd4021802e 0x22842d9402f961e)) (q (w 0x22c00581090a82 0x258439340338012 0x10fc05682970376 0x11bc2d9858d0bea) (w 0xbd400b80090116 0x17d4419403d8042 0x840198001007a 0x541f940338012))))) (q (q (q (q (w 0xcc00487ef0042 0x56004808b14a2 0x540108313002d 0xcc24287ee8067) (w 0x294400a8021002e 0x1f7a00ac0090116 0x5e2ae800109b2 0x540048027003d)) (q (w 0xce4098893a803f 0x199c14284a1067a 0x28fc39985bb0e56 0x10ac0168b6f003a) (w 0x22c00f84170aba 0x3ac4e887410736 0x2c05387350172 0x199a00ec0150012))) (q (q (w 0x784010c2b7008a 0x2e400e873f013e 0x22c00f80eb0e6a 0x274400580a70e82) (w 0x1d2a00ec0150012 0x7400480a70626 0x2c00a80eb003e 0x32406f4009801a)) (q (w 0x1e25780068017 0x2e0f2800b0e4d 0xba00ac0090071 0x7600481d5037e) (w 0x3443280350579 0x1f2013c001003f 0x7e013801f006a 0x1d1a013c1910e79)))) (q (q (q (w 0x100c579402d801a 0x3cc027402f8a06 0x278406f40338012 0x6fc05c83d303b6) (w 0x200400481d50066 0x345de801e8067 0xfa00fc00d0066 0xce19e84a10892)) (q (w 0x7a01ac0090559 0x7e00f846f172a 0xe607080630259 0x12ec15a83610055) (w 0x240df81d5003e 0xf623a8b948057 0x20ba01fc01f0e76 0xfe00f803f001a))) (q (q (w 0x352020c009039d 0x2407440458012 0x136004828e8093 0xbfa027c00905cd) (w 0x2414f40578012 0x186004831880bb 0x952031c0090635 0x2414e40658012)) (q (w 0x1a600484b480cf 0xf5a035c0090999 0x24297406f8012 0x1d6004812e80e7) (w 0xb6a03bc0090a69 0x2425d40798012 0x216004834a80fb 0x752046c0090ac5)))))))) (q (q (q (q (q (q (w 0x24009408f8012 0x24e00483ce8027 0x3a04ac00903a5 0x2410c400f8012) (w 0x26600481c8812f 0x10a011c0090045 0x2400d40438012 0x14600480508037)) (q (w 0x1204dc0090149 0x7403c40058012 0x7b4235804a8013 0x23c04b803900be) (w 0xb7c0018bbc8073 0x4c0538039004e 0x9e0df84e7003e 0x9c0df88db0059))) (q (q (w 0x2cf201cc03f0012 0xc3a3804b80e6 0x6fc01380390e7a 0x2401f801f011e) (w 0x2401e8bbc8007 0x3401e8801001a 0x274401640098026 0xe00180090e82)) (q (w 0x2600f801d1061 0x80c00e800d10c9 0x34433401d8bea 0x76101801d004f) (w 0x8a42a1801501a5 0xbdc2d2817100b6 0x23c42984c5032e 0x2c400c8008802b)))) (q (q (q (w 0x262fa801f021e 0x6fc047801f0095 0x2600e80088033 0x34004801910cd) (w 0x37c12b80468013 0x200400a80b909ce 0x2404781bf001a 0xcf454540158406)) (q (w 0x7c00c82de803b 0x124c0d4898c805b 0xc9c20b878300a6 0x21401081db04f6) (w 0x2e4015883d105e 0x4cc04781bf0032 0x8600f8011021e 0x5400684e7005a))) (q (q (w 0xb7a015c0030012 0x12016c7fb13a2 0x23c0df802100e6 0x7c015802d003e) (w 0xc0048015001a 0x3d400c87ea8007 0xe001801f002a 0x2002002c00110c9)) (q (w 0x34406f4015801a 0x52010c0b900ba 0x2642d4809b0406 0xb7a00ac0090006) (w 0x7c0df80190042 0x240018099011e 0x1240704003802a 0x2540204009808a))))) (q (q (q (q (w 0x49403b40158092 0x14400a80e1008a 0x59200ac5a9009a 0x6635f897f0a1e) (w 0x2d2200fc5f500f1 0x13042878bcb01fe 0x1112010c0030736 0x34295402b8006)) (q (w 0xaa01cc003106a 0xae2fa8039088e 0xf600180a70e7d 0x1d8401fc07d03fd) (w 0x1df426488270476 0xf401587f9010a 0xc00688490072 0x12c446580548057))) (q (q (w 0x1e7201cc00d01d6 0x4941ff806b03a2 0x8c03280e10852 0xc02685a900a2) (w 0x12ac5b281228047 0x14da01ec4650842 0x214c391816713e2 0x14e405781711722)) (q (w 0x23a40ad81050b12 0x232c02b806f0126 0x16145774041800a 0x188c45a865d1842) (w 0x1d9419381150c4a 0x3e403d882f0082 0xea020c8cb0266 0x8aa01dc4ab1196)))) (q (q (q (w 0xefc1dd858107d6 0x25fc336835b1842 0xbac24588b510de 0x29ec31286270c52) (w 0xe0401d813f063e 0x1d94012882f017a 0x1e0c25580071702 0x1409988cb0082)) (q (w 0xac19882b70106 0x2002022c00d0072 0x44022804980ce 0x62008c00d000a) (w 0x189c245849101da 0x4545b388530c46 0xc9c1c080f10316 0x15c41780630eca))) (q (q (w 0x3c011801500c2 0x232c40c87eb0b52 0xd5400281330056 0x1244658070801f) (w 0xe40088265001e 0x20f2007c00d000a 0xbc2bb401180da 0x1d4066855f03e6)) (q (w 0xe0409f862712fe 0xec4178025064e 0x214c3c1803d000e 0x2004099850f0082) (w 0x142c46d800500e2 0x7440908146800f 0x14442980610062 0x1342d4850f0046)))))) (q (q (q (q (q (w 0x142c46d80070fd6 0xac0028011001e 0x17d4003c00d0072 0xc9c249801c801f) (w 0x1e0c3b2807b105e 0x20040998085007e 0x1c0068039001e 0xd440040119196)) (q (w 0x1c00687eb0bea 0x1fda008c8cb0022 0x3e008800f007e 0x5604285f50fed) (w 0x209424980bd0039 0x1c3bd80a908de 0x3441e80890fc2 0x44007875f0072))) (q (q (w 0x1e0088007002a 0x4c40085bd003d 0xc4c417400f8e8e 0x1d1c0098801001e) (w 0x12007c007001a 0x1c00685f5006e 0xd9c12e836a800b 0x14c323808106ca)) (q (w 0x1e0c05c82b70066 0x4601f8765010a 0x200400880350fd5 0x1c007800d000a) (w 0x199c04289e2801b 0x1cec399809f0aba 0x2744003802b0e82 0x2944054846f014e)))) (q (q (q (w 0x2007c00d0116 0x294422380170212 0x1f7a000c0030116 0x46528822f013e) (w 0x54c3fa80b90041 0x1fec01f87628027 0x1a24009809f00fe 0x27c3bf40139772)) (q (w 0xcf400940158ef2 0x442fa80150942 0x16b44e8802b0ade 0x22c52880a908de) (w 0x3400085c9001e 0x2443ec4001800e 0x214002802d0fea 0x2944237800f0002))) (q (q (w 0x111c015808b0152 0x9c000c00d000e 0x6ec02c8106800b 0x29c00240078002) (w 0x10a006c0010e96 0x24030804f019a 0x22c0c9808d00d2 0x3e000800510d2)) (q (w 0xe6c04380070015 0x16c442081010a1e 0x274442b80830116 0x343f7884d000a) (w 0x44198029001e 0xc42640078006 0x24442040038002 0x44e888571196))))) (q (q (w 0xe00087ef0006 0x224002800d000e 0x1e0008805000a 0x11c06f80d90011) (w 0x22c0c980b9011a 0xa4003800513a2 0x20cc40b80011066 0x6a000c001000a)) (q (w 0x1c00280030b46 0x1001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h64 h80 h81 h92 h100 h110 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4076,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z2009,Z3319⟩,⟨Z335,(R u120 Z1228 120),(R u101 Z2317 101),Z3666⟩,⟨Z522,Z1529,Z2642,Z3883⟩,⟨Z697,(R u36 Z1726 36),(R u57 Z2926 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4101 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u121 Z2093 121),Z3427⟩,⟨(R u65 Z441 65),(R (R Z1310 u28 28) u58 58),Z2401,Z3742⟩,⟨Z550,Z1550,(R u120 Z2684 120),Z3911⟩,⟨(R Z771 u80 80),Z1782,(R u121 Z3028 121),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4132 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R Z2167 u122 122),Z3498⟩,⟨Z474,(R (R Z1366 u28 28) u59 59),(R u57 Z2490 57),Z3786⟩,⟨Z593,Z1577,(R u120 Z2790 120),Z3933⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R u121 Z3137 121),Z4035⟩⟩,⟨⟨⟨Z178,(R Z4160 u127 127),Z178,Z178⟩,(R u85 Z1171 85),Z2221,Z3577⟩,⟨Z501,(R u85 Z1482 85),(R Z2591 u122 122),Z3854⟩,⟨Z651,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 Z2842 120),Z3953⟩,⟨(R Z932 u81 81),(R u37 Z1915 37),(R (R Z3209 u110 110) u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u120 (R u112 Z2045 112) 120),Z3325⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),Z2335,Z3707⟩,⟨Z531,Z1536,Z2646,Z3895⟩,⟨(R (R Z720 u80 80) u110 110),Z1732,(R u121 Z2935 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2106 121),Z3437⟩,⟨(R u65 Z450 65),(R (R Z1314 u28 28) u58 58),(R u112 Z2413 112),Z3752⟩,⟨Z556,Z1556,(R u37 (R u21 Z2710 21) 37),Z3918⟩,⟨Z778,Z1811,(R u121 Z3041 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2188,Z3506⟩,⟨Z479,(R Z1388 u92 92),Z2541,Z3810⟩,⟨(R (R Z614 u80 80) u92 92),Z1585,(R u120 Z2794 120),Z3938⟩,⟨Z903,(R u101 Z1890 101),Z3158,Z4040⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4167 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u120 Z1215 120),(R u112 Z2255 112),Z3610⟩,⟨Z505,(R u85 Z1493 85),Z2595,Z3862⟩,⟨(R Z666 u69 69),Z1659,(R u120 Z2889 120),(R Z3960 u127 127)⟩,⟨Z956,Z1958,(R u64 Z3219 64),Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R Z1037 u92 92),(R u120 Z2053 120),Z3339⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),Z2347,Z3713⟩,⟨Z541,Z1540,(R u36 Z2655 36),Z3901⟩,⟨Z725,(R Z1760 u100 100),(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R Z2139 u44 44),Z3449⟩,⟨Z462,(R (R Z1338 u92 92) u122 122),(R Z2434 u127 127),Z3774⟩,⟨Z564,Z1560,(R u101 (R u85 Z2736 85) 101),Z3923⟩,⟨Z783,(R u36 Z1822 36),(R (R Z3099 u122 122) u128 128),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,(R u21 Z1145 21),(R (R Z2195 u44 44) u59 59),Z3563⟩,⟨Z491,(R Z1392 u92 92),(R Z2562 u58 58),Z3821⟩,⟨Z619,(R Z1603 u127 127),Z2804,(R Z3943 u20 20)⟩,⟨Z922,(R u101 Z1898 101),Z3166,Z4045⟩⟩,⟨⟨Z284,Z1219,(R u112 Z2262 112),Z3620⟩,⟨Z512,Z1511,Z2607,Z3868⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2907 120) u128 128),Z3965⟩,⟨Z968,(R u37 Z1969 37),(R Z3237 u59 59),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u57 Z2070 57),Z3403⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),Z2394,Z3719⟩,⟨Z545,Z1544,Z2677,Z3905⟩,⟨Z749,(R u36 Z1771 36),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R (R Z2143 u44 44) u58 58),Z3465⟩,⟨Z470,Z1358,(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3780⟩,⟨(R (R Z588 u28 28) u44 44),Z1566,Z2753,Z3927⟩,⟨Z791,(R (R u36 Z1840 36) u44 44),Z3105,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4156,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1167 85),Z2217,Z3569⟩,⟨Z497,(R u21 Z1452 21),Z2579,Z3833⟩,⟨(R Z644 u5 5),(R u64 Z1622 64),(R Z2829 u56 56),Z3947⟩,⟨Z926,(R u37 Z1907 37),(R Z3183 u58 58),Z4050⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1224 120),Z2276,Z3658⟩,⟨Z518,Z1518,(R Z2619 u59 59),Z3878⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2911 120) u128 128),Z3970⟩,⟨Z972,(R u101 Z1995 101),(R u64 Z3277 64),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u81 81),Z2011,Z3321⟩,⟨Z343,Z1235,(R u101 Z2320 101),Z3668⟩,⟨Z525,Z1530,Z2643,Z3885⟩,⟨Z703,(R u36 Z1727 36),(R u57 Z2927 57),Z3978⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4102 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),(R u121 Z2096 121),Z3432⟩,⟨(R u65 Z443 65),(R (R Z1311 u28 28) u58 58),(R Z2406 u48 48),Z3745⟩,⟨Z551,Z1551,(R u120 Z2686 120),Z3915⟩,⟨(R Z772 u80 80),Z1785,(R u121 Z3029 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R (R Z2168 u110 110) u122 122),Z3500⟩,⟨Z475,(R Z1367 u59 59),Z2511,Z3789⟩,⟨Z600,Z1580,(R u120 Z2791 120),Z3934⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R u121 Z3138 121),Z4036⟩⟩,⟨⟨⟨Z181,(R Z4161 u127 127),Z181,Z181⟩,Z1180,Z2222,Z3578⟩,⟨Z502,(R u85 Z1487 85),(R Z2592 u122 122),Z3858⟩,⟨Z657,(R (R Z1656 u80 80) u128 128),(R Z2858 u127 127),Z3954⟩,⟨(R Z934 u81 81),(R u101 Z1932 101),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R u112 Z2046 112),Z3327⟩,⟨(R Z352 u69 69),(R u57 Z1248 57),Z2336,Z3708⟩,⟨Z532,Z1537,Z2647,Z3896⟩,⟨(R (R Z721 u80 80) u110 110),Z1755,(R u121 Z2936 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),Z2117,Z3439⟩,⟨Z455,Z1331,(R u112 Z2415 112),Z3756⟩,⟨Z557,Z1557,(R u37 (R u21 Z2716 21) 37),Z3919⟩,⟨Z779,(R Z1812 u100 100),(R Z3050 u127 127),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨Z486,(R Z1389 u92 92),Z2548,Z3817⟩,⟨(R (R Z616 u80 80) u92 92),Z1587,Z2796,(R Z3939 u127 127)⟩,⟨(R Z904 u20 20),(R u101 Z1891 101),(R u64 Z3160 64),Z4042⟩⟩,⟨⟨(R Z191 u100 100),Z1216,(R u112 Z2256 112),Z3613⟩,⟨Z506,Z1500,Z2598,Z3863⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1666 1) 37),(R u120 Z2897 120),Z3961⟩,⟨(R Z957 u20 20),(R u37 Z1959 37),(R u64 Z3220 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u120 (R u112 Z2057 112) 120),Z3341⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),Z2348,Z3715⟩,⟨Z542,Z1541,(R u36 Z2661 36),Z3902⟩,⟨Z727,(R Z1761 u100 100),(R u121 Z2940 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4123 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R (R Z2140 u44 44) u58 58),Z3454⟩,⟨Z463,(R Z1339 u122 122),(R u112 Z2466 112),Z3775⟩,⟨Z565,Z1561,(R u101 (R u85 Z2742 85) 101),Z3924⟩,⟨Z785,(R u36 Z1828 36),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R u85 Z1156 85),Z2202,Z3564⟩,⟨Z492,Z1393,(R Z2563 u58 58),Z3823⟩,⟨Z622,(R Z1605 u127 127),Z2806,Z3944⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u64 Z3172 64),Z4047⟩⟩,⟨⟨Z287,(R u120 Z1221 120),Z2265,Z3652⟩,⟨Z513,Z1512,(R Z2615 u59 59),Z3874⟩,⟨Z675,(R u101 (R u65 Z1692 65) 101),(R u120 Z2908 120),Z3966⟩,⟨Z969,(R u37 Z1972 37),(R u64 Z3265 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4098,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1050 21),(R u57 Z2074 57),Z3408⟩,⟨Z429,Z1288,Z2395,Z3721⟩,⟨Z546,Z1545,(R u120 Z2678 120),Z3907⟩,⟨Z750,(R u36 Z1773 36),(R u121 Z2944 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),Z2158,Z3467⟩,⟨Z471,(R (R Z1363 u28 28) u59 59),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3782⟩,⟨(R (R Z589 u28 28) u44 44),Z1571,Z2770,Z3929⟩,⟨Z794,(R (R u36 Z1842 36) u44 44),(R u57 Z3106 57),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4157,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1168 85),Z2218,Z3570⟩,⟨Z498,(R u21 Z1461 21),Z2580,Z3835⟩,⟨Z645,(R Z1627 u28 28),(R Z2830 u56 56),Z3948⟩,⟨Z927,(R u37 Z1908 37),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4051⟩⟩,⟨⟨Z300,Z1225,(R u37 Z2278 37),Z3661⟩,⟨Z519,Z1519,Z2626,Z3879⟩,⟨Z687,Z1712,(R u57 Z2923 57),Z3971⟩,⟨Z979,(R u101 Z1996 101),(R u64 (R (R Z3288 u48 48) u56 56) 64),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u81 81),(R u36 Z2024 36),Z3322⟩,⟨Z344,(R u57 Z1239 57),(R u101 Z2322 101),Z3670⟩,⟨Z528,Z1532,Z2644,Z3886⟩,⟨(R Z718 u80 80),(R u36 Z1728 36),(R u57 Z2928 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u121 Z2100 121),Z3433⟩,⟨(R u65 Z447 65),(R (R Z1312 u28 28) u58 58),(R u112 Z2409 112),Z3746⟩,⟨Z554,Z1553,Z2688,Z3916⟩,⟨(R Z773 u80 80),Z1808,(R u121 Z3039 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R (R Z2169 u110 110) u122 122),Z3501⟩,⟨Z477,Z1384,(R u121 Z2516 121),Z3791⟩,⟨Z606,Z1582,(R u120 Z2792 120),Z3935⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4037⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,Z1182,(R u112 Z2250 112),Z3579⟩,⟨Z503,(R u85 Z1488 85),(R Z2593 u122 122),Z3859⟩,⟨Z660,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2886 120),Z3958⟩,⟨Z936,(R u101 Z1934 101),(R u64 Z3213 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u120 (R u112 Z2051 112) 120),Z3328⟩,⟨Z359,(R u57 Z1251 57),Z2339,Z3710⟩,⟨Z533,Z1538,Z2649,Z3897⟩,⟨(R (R Z723 u80 80) u110 110),Z1757,(R u121 Z2937 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),Z2135,Z3445⟩,⟨Z459,(R (R Z1336 u92 92) u122 122),(R u112 Z2417 112),Z3757⟩,⟨Z558,Z1558,(R u37 (R u21 Z2719 21) 37),Z3920⟩,⟨Z780,(R Z1813 u100 100),Z3052,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4147 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3522⟩,⟨Z488,(R Z1390 u92 92),Z2551,Z3818⟩,⟨(R (R Z617 u80 80) u92 92),Z1591,Z2797,Z3940⟩,⟨(R Z906 u20 20),(R u101 Z1894 101),(R u64 Z3161 64),Z4043⟩⟩,⟨⟨Z247,(R u120 Z1217 120),Z2259,Z3618⟩,⟨Z507,Z1501,Z2601,Z3864⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),(R u120 Z2901 120),(R Z3963 u20 20)⟩,⟨(R Z959 u20 20),(R u37 Z1960 37),(R u64 Z3221 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),Z2064,Z3351⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),(R Z2353 u48 48),Z3716⟩,⟨Z543,Z1542,(R u120 Z2674 120),Z3903⟩,⟨Z734,Z1765,(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R (R Z2141 u44 44) u58 58),Z3458⟩,⟨Z466,(R (R Z1340 u92 92) u122 122),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3776⟩,⟨Z576,Z1562,(R u101 (R u85 Z2745 85) 101),Z3925⟩,⟨Z788,(R u36 Z1834 36),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4152,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1157 85),Z2203,Z3566⟩,⟨Z495,Z1447,(R Z2565 u58 58),Z3825⟩,⟨(R Z642 u5 5),Z1606,Z2823,Z3945⟩,⟨Z924,Z1905,(R u64 Z3174 64),Z4048⟩⟩,⟨⟨Z288,Z1222,(R u112 Z2268 112),Z3653⟩,⟨Z515,Z1513,(R Z2616 u59 59),Z3875⟩,⟨Z678,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2909 120) u128 128),Z3967⟩,⟨Z970,(R u101 Z1985 101),(R u64 Z3268 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3410⟩,⟨(R u65 Z434 65),Z1296,Z2399,Z3722⟩,⟨Z547,Z1546,(R u120 Z2680 120),Z3908⟩,⟨Z761,(R u36 Z1774 36),(R (R u121 Z2945 121) u122 122),Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R (R Z2164 u110 110) u122 122),Z3488⟩,⟨Z472,(R (R Z1364 u28 28) u59 59),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3783⟩,⟨(R (R Z590 u28 28) u44 44),Z1572,Z2771,Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1843 36) u44 44),(R u57 Z3111 57),(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨⟨Z172,Z4158,Z172,Z172⟩,(R u85 Z1169 85),Z2219,Z3572⟩,⟨Z499,(R u85 Z1475 85),(R Z2588 u122 122),Z3840⟩,⟨Z647,(R (R Z1653 u80 80) u92 92),(R u120 Z2838 120),Z3950⟩,⟨Z929,(R u37 Z1910 37),(R (R Z3206 u122 122) u128 128),Z4052⟩⟩,⟨⟨Z331,(R u120 Z1226 120),(R u37 Z2285 37),Z3663⟩,⟨Z520,Z1524,Z2639,Z3880⟩,⟨Z692,(R u36 Z1723 36),(R u57 Z2924 57),Z3973⟩,⟨Z980,(R u101 Z1998 101),Z3317,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z988 u81 81),(R (R Z2035 u48 48) u56 56),Z3323⟩,⟨Z346,(R u57 Z1242 57),(R Z2325 u110 110),Z3689⟩,⟨Z530,Z1533,Z2645,Z3887⟩,⟨(R (R Z719 u80 80) u110 110),Z1729,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),(R u121 Z2102 121),Z3436⟩,⟨(R u65 Z449 65),(R Z1313 u58 58),(R u112 Z2412 112),Z3749⟩,⟨Z555,Z1554,(R u120 Z2691 120),(R Z3917 u127 127)⟩,⟨(R Z775 u80 80),Z1809,(R u121 Z3040 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),Z2170,Z3505⟩,⟨Z478,Z1387,(R Z2537 u81 81),Z3792⟩,⟨(R (R Z612 u80 80) u92 92),Z1584,(R u120 Z2793 120),Z3937⟩,⟨Z901,(R u101 Z1889 101),(R Z3155 u127 127),Z4039⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4166 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1213,Z2252,Z3602⟩,⟨Z504,(R u85 Z1490 85),Z2594,Z3861⟩,⟨(R Z665 u69 69),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2888 120),Z3959⟩,⟨Z954,(R u101 Z1937 101),(R u64 Z3214 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4087,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1036 u92 92),(R u112 Z2052 112),Z3331⟩,⟨Z365,(R u121 Z1265 121),Z2346,Z3712⟩,⟨Z539,Z1539,(R u36 Z2650 36),(R Z3900 u20 20)⟩,⟨Z724,Z1758,(R u121 Z2938 121),Z3987⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,(R u21 Z1082 21),(R (R Z2138 u44 44) u58 58),Z3446⟩,⟨Z460,(R (R Z1337 u92 92) u122 122),Z2421,Z3763⟩,⟨Z560,Z1559,(R u37 (R u21 Z2720 21) 37),(R Z3922 u20 20)⟩,⟨Z782,(R Z1814 u100 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3524⟩,⟨Z489,(R Z1391 u92 92),Z2560,Z3820⟩,⟨Z618,Z1596,Z2799,Z3941⟩,⟨Z920,(R u101 Z1895 101),(R u64 Z3162 64),Z4044⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1218 120),(R u112 Z2261 112),Z3619⟩,⟨Z510,Z1507,Z2604,Z3866⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2906 120) u128 128),Z3964⟩,⟨Z967,(R u37 Z1961 37),Z3231,(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u57 Z2067 57),Z3375⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),Z2382,Z3718⟩,⟨Z544,Z1543,Z2675,Z3904⟩,⟨Z747,(R u36 Z1770 36),(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),(R Z2142 u58 58),Z3463⟩,⟨Z469,Z1341,(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3778⟩,⟨(R Z587 u44 44),Z1563,(R u101 (R u85 Z2746 85) 101),Z3926⟩,⟨Z789,(R (R u36 Z1839 36) u44 44),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4153 u127 127),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1166 85),Z2214,Z3568⟩,⟨Z496,(R u21 Z1449 21),(R Z2567 u58 58),Z3830⟩,⟨(R Z643 u5 5),Z1609,Z2824,Z3946⟩,⟨Z925,(R u37 Z1906 37),Z3178,(R Z4049 u127 127)⟩⟩,⟨⟨Z289,(R u120 Z1223 120),(R Z2273 u100 100),Z3656⟩,⟨Z516,Z1517,(R Z2618 u59 59),Z3876⟩,⟨Z681,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2910 120) u128 128),Z3968⟩,⟨Z971,(R u101 Z1986 101),(R u64 Z3271 64),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u57 Z2080 57),Z3424⟩,⟨(R u65 Z437 65),Z1305,Z2400,Z3724⟩,⟨Z548,Z1547,Z2682,Z3910⟩,⟨Z766,(R u36 Z1775 36),(R u121 Z3027 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R (R Z2166 u110 110) u122 122),Z3495⟩,⟨Z473,(R (R Z1365 u28 28) u59 59),Z2488,Z3784⟩,⟨(R (R Z591 u28 28) u44 44),Z1573,(R Z2777 u56 56),Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1844 36) u44 44),(R u57 Z3117 57),Z4034⟩⟩,⟨⟨⟨Z175,Z4159,Z175,Z175⟩,(R u85 Z1170 85),Z2220,Z3574⟩,⟨Z500,(R u85 Z1481 85),(R Z2589 u122 122),Z3841⟩,⟨Z648,(R (R Z1654 u92 92) u128 128),(R u120 Z2839 120),Z3951⟩,⟨(R Z930 u81 81),(R u37 Z1913 37),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4054⟩⟩,⟨⟨Z334,(R u120 Z1227 120),(R u37 Z2287 37),Z3665⟩,⟨Z521,Z1527,Z2641,Z3881⟩,⟨Z694,(R u36 Z1724 36),(R u57 Z2925 57),Z3974⟩,⟨Z981,(R u101 Z2000 101),Z3318,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
