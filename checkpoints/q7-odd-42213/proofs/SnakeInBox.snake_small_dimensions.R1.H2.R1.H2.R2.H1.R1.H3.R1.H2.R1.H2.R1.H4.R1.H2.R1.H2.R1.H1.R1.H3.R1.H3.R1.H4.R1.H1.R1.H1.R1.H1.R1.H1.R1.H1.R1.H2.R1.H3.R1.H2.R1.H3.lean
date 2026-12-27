import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 11879702671) (lf 14765555860) (lf 1139548160517701820)) (node (lf 9887797121270329483268) (lf 69823216705591) (lf 69825364451415) (lf 3277117)) (node (lf 10404369013426501148690) (lf 118211393151111) (lf 9076870068535266394278) (lf 10469425180)) (node (lf 125355399856260) (lf 5302181903) (lf 140203773452463) (lf 13422362664))) (node (node (node (lf 4630585349) (lf 15301697636) (lf 4630585349) (lf 4630585349)) (lf 11879686289) (lf 1108007568553853078) (lf 141304359002353)) (node (lf 6493974569610265067656) (lf 1548449) (lf 1008928926708973774) (lf 3260747)) (node (lf 3394471143134332141580) (lf 110514274869385) (lf 876643) (lf 426014)) (node (lf 26940786647049) (lf 53331750412361) (lf 9445818464107210014896) (lf 15301640244))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 32988905898004) (lf 53332555816989) (lf 3293443)) (node (lf 12013723795) (lf 55530505183301) (lf 1013431976714698912) (lf 3309933)) (node (lf 53328528777233) (lf 1794253) (lf 110016824881924623630434348) (lf 426019)) (node (lf 1433763) (lf 114912858284177) (lf 2056403) (lf 16107044918))) (node (node (lf 22541129293831) (lf 33539064504349) (lf 139103322218701) (lf 3227941)) (node (lf 30238650327047) (lf 56630151028807) (lf 125909316706469) (lf 9664225296)) (node (lf 1351843) (lf 14027432133) (lf 62129856897103) (lf 15435874339)) (node (lf 11611185293) (lf 1728595) (lf 17114816731) (lf 1925315)))) (node (node (node (node (lf 1106053) (lf 15772336214) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 47834326425623) (lf 69827243532351)) (node (lf 95118293082253) (lf 69823216672799) (lf 52232641437727) (lf 3326271)) (node (lf 119859250946194) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 117658213859356)) (node (lf 30239321546759) (lf 14027448519) (lf 9372026984762365821102) (lf 15435874344))) (node (node (node (lf 2508919334607006007301) (lf 139653278580836) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3959857203) (lf 6241869907) (lf 17249067249)) (node (lf 7674638256168252850312) (lf 2105505) (lf 53332690051153) (lf 3293521)) (node (lf 8117414157133615939732) (lf 1044949476249747652) (lf 1925347) (lf 13422362654)) (node (lf 26391030824968) (lf 53331750395977) (lf 1007715) (lf 16107044916))) (node (node (lf 2617434119) (lf 34088551858214) (lf 68725987057693) (lf 3178765)) (node (lf 29139004465157) (lf 11953940561512599404548) (lf 1153045214430625952) (lf 3285391)) (node (lf 15100813469) (lf 1925327) (lf 132507057823917) (lf 548899)) (node (lf 1925307) (lf 123709085556937) (lf 17114783959) (lf 13423370312))) (node (node (lf 40134925950981) (lf 68723570810925) (lf 16980353181) (lf 3309863)) (node (lf 10256632915856606773254) (lf 56630687948871) (lf 1062977070778040484) (lf 123154966773776)) (node (lf 1351717) (lf 15906480325) (lf 69826438291535) (lf 1335403)) (node (lf 15906218125) (lf 1761491) (lf 68727732019261) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 47834259308566) (lf 69827176415294)) (node (lf 918828892453707908) (lf 17114325179) (lf 105785658228184424664121374) (lf 3293509)) (node (lf 51129237069845) (lf 44535120437257) (lf 132506789388489) (lf 10469859356)) (node (lf 56628540137479) (lf 14966972615) (lf 62129722499121) (lf 16912449576))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 102266595197074) (lf 14967087323) (lf 17249050849)) (node (lf 3422724115) (lf 581699) (lf 436900847076114464) (lf 3342685)) (node (lf 52229017165847) (lf 1044949476249747592) (lf 62129722662989) (lf 15435874334)) (node (lf 876591) (lf 62128917192777) (lf 811059) (lf 1597494))) (node (node (lf 11208302727) (lf 4228358203) (lf 15101305051) (lf 3277079)) (node (lf 10537312389) (lf 13490495621) (lf 15504023779) (lf 3187075)) (node (lf 1319057) (lf 1679437) (lf 139104127590605) (lf 13422362659)) (node (lf 4094042157) (lf 132505178579089) (lf 8389615707) (lf 15033983072))) (node (node (lf 13490004103) (lf 11658900734477227884572) (lf 69825498701915) (lf 3244331)) (node (lf 117657878806662) (lf 98531217821735768159698950) (lf 1892455) (lf 131951059927056)) (node (lf 55528894308389) (lf 15906480269) (lf 110621361578709332567638062) (lf 16912449571)) (node (lf 4228259887) (lf 14430134419) (lf 68727664902204) (lf 123158724870216)))) (node (node (node (node (lf 873787397950718084) (lf 131956428636256) (lf 873787397950718084) (lf 873787397950718084)) (lf 11215841098488869093392) (lf 1108007568553951430) (lf 9445881521099733975230)) (node (lf 113811198713999) (lf 1564833) (lf 140202833862871) (lf 3293511)) (node (lf 51131384602653) (lf 43985364631560) (lf 131957033566408) (lf 139648446742556)) (node (lf 95668720124038) (lf 14966972559) (lf 62129655382064) (lf 1597492))) (node (node (node (lf 11074183301) (lf 16912449643) (lf 11074183301) (lf 11074183301)) (lf 32988906012708) (lf 14967070875) (lf 3195139)) (node (lf 10134659219) (lf 1630403) (lf 53332488618016) (lf 3228003)) (node (lf 2287540397372235497486) (lf 876635) (lf 62129722466349) (lf 16912449566)) (node (lf 1433773) (lf 101553901283135817486237712) (lf 2023651) (lf 15301640246))) (node (node (lf 11208417415) (lf 4501284810151336230938) (lf 14832853149) (lf 3211553)) (node (lf 1237015) (lf 15369543813) (lf 59380406698052) (lf 10939924496)) (node (lf 303139) (lf 6241755205) (lf 9298240007368015970476) (lf 15033172003)) (node (lf 7315365933) (lf 132506252353681) (lf 8255135803) (lf 15436636262))) (node (node (lf 13490069641) (lf 16980091053) (lf 53332690001951) (lf 3178801)) (node (lf 1220745) (lf 127008023060679) (lf 60480052543526) (lf 10469269532)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 140203907735759) (lf 426024)) (node (lf 7449468967) (lf 14765670596) (lf 139104127525053) (lf 15772221512))))) (node (node (node (node (node (lf 286725) (lf 125358687682646) (lf 286725) (lf 286725)) (lf 16040468655) (lf 1761367) (lf 1153060608667254972)) (node (lf 86321394720901) (lf 69823216705567) (lf 52232909938719) (lf 3162431)) (node (lf 120407060603027) (lf 127008023044231) (lf 8781695141208057757862) (lf 10469531676)) (node (lf 1368103) (lf 7449862223) (lf 140203773255855) (lf 14362001448))) (node (node (node (lf 2483200005) (lf 15772450916) (lf 2483200005) (lf 2483200005)) (lf 16174686381) (lf 9076798001593970114710) (lf 141304359002337)) (node (lf 7674566190327676371080) (lf 2105533) (lf 1144037465621479630) (lf 3293515)) (node (lf 88521223397525) (lf 128107132035271) (lf 1007723) (lf 442398)) (node (lf 26391030841380) (lf 62127843434569) (lf 8892402629997261095088) (lf 15435874356))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 34638307680295) (lf 68725718605853) (lf 3326211)) (node (lf 7748434236364146507923) (lf 42336097181701) (lf 1153045214564941984) (lf 3342701)) (node (lf 1297054836638056464) (lf 1925325) (lf 110016824868412175078228012) (lf 1335348)) (node (lf 1532079) (lf 132506252353743) (lf 1859795) (lf 16912449590))) (node (node (lf 40134925950983) (lf 68723570860085) (lf 123709890863261) (lf 3309861)) (node (lf 47830836371463) (lf 43435608825863) (lf 128108474179749) (lf 13087408144)) (node (lf 1368227) (lf 14832771277) (lf 62129856897071) (lf 15436374118)) (node (lf 15906218149) (lf 6107619411) (lf 17114816699) (lf 16107044931)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 52232641372183) (lf 69826438225983)) (node (lf 112710479126669) (lf 69823216607263) (lf 69825364418591) (lf 3350935)) (node (lf 1286173) (lf 1646665) (lf 132506789404901) (lf 123155772080156)) (node (lf 56628540153895) (lf 14966989007) (lf 1974385) (lf 876584))) (node (node (node (lf 9463472261) (lf 15435915366) (lf 9463472261) (lf 9463472261)) (lf 3557187603) (lf 8255152219) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 1153025970829394080) (lf 53332689952801) (lf 3277139)) (node (lf 8117414157133615890572) (lf 936859236700815496) (lf 2056427) (lf 14362001438)) (node (lf 385069) (lf 62127843418185) (lf 1007699) (lf 16912449588))) (node (node (lf 4764917767) (lf 34088551858198) (lf 68725718491165) (lf 3178773)) (node (lf 1243008891726479364) (lf 13758963909) (lf 1859683) (lf 3309935)) (node (lf 10805813393) (lf 1794243) (lf 139104396091597) (lf 1597475)) (node (lf 1053944579064430754) (lf 114912724066449) (lf 16577781975) (lf 14362001475))) (node (node (lf 40134926016521) (lf 68723570810909) (lf 9298167940976811278492) (lf 3326247)) (node (lf 10256777031044682629126) (lf 56630687883271) (lf 1044961022799544484) (lf 125353990062096)) (node (lf 29140078370853) (lf 13758931085) (lf 69826438291503) (lf 1925283)) (node (lf 8707709976289488437388) (lf 1794259) (lf 68727731888189) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 26941055115281) (lf 51682885550102) (lf 69826371108926)) (node (lf 1171471) (lf 17114325167) (lf 123710025195735) (lf 3342661)) (node (lf 33537319477269) (lf 43985364631620) (lf 131957033582820) (lf 15771861020)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 62129789829200) (lf 17046683688))) (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (lf 33538661834789) (lf 16846135515) (lf 17248952545)) (node (lf 5570207763) (lf 680003) (lf 53332622934048) (lf 3211615)) (node (lf 52231030448159) (lf 1044949476249731208) (lf 62129722662957) (lf 876574)) (node (lf 483363) (lf 53331750363153) (lf 679987) (lf 13422362678))) (node (node (lf 13355786375) (lf 4094124083) (lf 139103322218715) (lf 3326231)) (node (lf 1286293) (lf 125907571875973) (lf 8634112179769926238370) (lf 3219847)) (node (lf 1843361) (lf 5436448837) (lf 139104127590573) (lf 13423108168)) (node (lf 7315267629) (lf 132506252353737) (lf 8389615675) (lf 15301640259))) (node (node (lf 9731907717) (lf 12685107357) (lf 53332690034719) (lf 3260715)) (node (lf 10134659209) (lf 118211393167559) (lf 61029808365607) (lf 138548129792016)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 110621361574202983892762670) (lf 16912769148)) (node (lf 7449485359) (lf 14698569875) (lf 68727664771132) (lf 125357748158536)))) (node (node (node (node (lf 1089541) (lf 138553498501216) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 999917328870719638) (lf 9445881521099197104318)) (node (lf 113261375774854) (lf 2105535) (lf 140202833862863) (lf 3162443)) (node (lf 51131384569877) (lf 43985364615176) (lf 1925227) (lf 286750)) (node (lf 26940786663461) (lf 16040714383) (lf 132507192107217) (lf 13422362676))) (node (node (node (lf 13221666949) (lf 16913358972) (lf 13221666949) (lf 13221666949)) (lf 32988906012692) (lf 9224371956933029675162) (lf 3227907)) (node (lf 10403094675) (lf 1728707) (lf 141302345474257) (lf 3309923)) (node (lf 1318945) (lf 12175328519692063703106) (lf 68726792429645) (lf 17046683678)) (node (lf 1417379) (lf 101553901350691461298487312) (lf 2023635) (lf 15435874358))) (node (node (lf 13355901063) (lf 12819341499) (lf 15101305037) (lf 3244321)) (node (lf 30238650327059) (lf 8412634141899923931268) (lf 59380406698020) (lf 9664004112)) (node (lf 319523) (lf 7315497029) (lf 9298226494919463764140) (lf 15033720928)) (node (lf 11879686285) (lf 8855446076609906966728) (lf 17114833147) (lf 876611))) (node (node (lf 900799099506311300) (lf 16980091037) (lf 69825498701903) (lf 3326257)) (node (lf 87970997764232) (lf 118210990497927) (lf 56631426072614) (lf 10940022812)) (node (lf 88255274414894044026257412) (lf 7449747535) (lf 140203907735727) (lf 442408)) (node (lf 4228243471) (lf 14765670548) (lf 1153060609606910172) (lf 131954818023496))))) (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 12819226791) (lf 52232641470535) (lf 2089087)) (node (lf 95117487743109) (lf 34638307647519) (lf 69825364451359) (lf 3211583)) (node (lf 102265051635858) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 13087506460)) (node (lf 30239724216359) (lf 7449731087) (lf 9372026984762366017742) (lf 15033172008))) (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (lf 16174686353) (lf 1794139) (lf 17249067261)) (node (lf 7674638247921714299016) (lf 1450145) (lf 1144036915530088654) (lf 3342667)) (node (lf 121506572181645) (lf 114912455614601) (lf 1941739) (lf 548894)) (node (lf 22542538801160) (lf 62128917192783) (lf 9445818464107209818288) (lf 876596))) (node (node (node (lf 2617319431) (lf 139654889193596) (lf 2617319431) (lf 2617319431)) (lf 34638307680279) (lf 68725987057741) (lf 3350935)) (node (lf 1220629) (lf 55530236715013) (lf 9445746397716005126304) (lf 3211631)) (node (lf 10805813393) (lf 1695939) (lf 139104396091621) (lf 442403)) (node (lf 1925295) (lf 123709085573265) (lf 1126035161941164210) (lf 17046683702))) (node (node (lf 22541129293829) (lf 68723570860061) (lf 16980353229) (lf 3211559)) (node (lf 47832447049751) (lf 56630687899719) (lf 130307497435301) (lf 109960827043856)) (node (lf 1466531) (lf 15906513101) (lf 69826572574799) (lf 876579)) (node (lf 12684992653) (lf 5839151123) (lf 9372081034554964132026) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 51682885648454) (lf 69827176546398)) (node (lf 112711552966797) (lf 11732412989545260630046) (lf 69825364353055) (lf 3178821)) (node (lf 18143888236565) (lf 44535120453701) (lf 128108608659657) (lf 125354795368476)) (node (lf 56627600613383) (lf 16040730831) (lf 62129856946257) (lf 1925160))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 3959873587) (lf 6241869851) (lf 141304224686305)) (node (lf 1543675923) (lf 1597507) (lf 53332555735073) (lf 3178845)) (node (lf 34636831121435) (lf 8560226109437932765320) (lf 1941613) (lf 15033171998)) (node (lf 368675) (lf 44535388905489) (lf 1007667) (lf 17046683700))) (node (node (lf 4765048839) (lf 30239925518358) (lf 12839366271999406604316) (lf 3227925)) (node (lf 10537312403) (lf 125907840344261) (lf 6913040483) (lf 3342703)) (node (lf 123705863938193) (lf 1925339) (lf 139104396091565) (lf 1335363)) (node (lf 1417261) (lf 132506252353741) (lf 2056315) (lf 14362894422))) (node (node (lf 9740205138888510980100) (lf 68723570745373) (lf 1826911) (lf 3162411)) (node (lf 14429642899) (lf 98530627489893313900199942) (lf 1062975421309026468) (lf 9664552976)) (node (lf 55528357437477) (lf 15906611405) (lf 69826438094895) (lf 16107044899)) (node (lf 1433647) (lf 1728659) (lf 68726792364093) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 423386199232135190) (lf 9445881521099734106334)) (node (lf 96216999387271) (lf 1564861) (lf 140202833862875) (lf 3211591)) (node (lf 51129505521685) (lf 360328107062231048) (lf 128108541542600) (lf 131951865233436)) (node (lf 88859811120685952352403462) (lf 13893165199) (lf 62129789829168) (lf 442420))) (node (node (node (lf 11074117765) (lf 16107044971) (lf 11074117765) (lf 11074117765)) (lf 33538661834773) (lf 14832853147) (lf 3162371)) (node (lf 3422740499) (lf 811075) (lf 436900847076114464) (lf 3318163)) (node (lf 34636696870935) (lf 647235) (lf 68727060930637) (lf 1925150)) (node (lf 876603) (lf 62127843385361) (lf 67076786634802) (lf 14362001462))) (node (node (lf 10134610055) (lf 4228341811) (lf 123709890977949) (lf 3277083)) (node (lf 1220741) (lf 15369609413) (lf 1876069) (lf 85771570872336)) (node (lf 15100813457) (lf 6241787981) (lf 139104127393965) (lf 14362001443)) (node (lf 4094009381) (lf 123709085524113) (lf 8523833435) (lf 15302418532))) (node (node (lf 110510650499205) (lf 16980091067) (lf 53332690001999) (lf 3309867)) (node (lf 10805764233) (lf 127007486189767) (lf 56631493189671) (lf 139647641436176)) (node (lf 55528894341157) (lf 1695823) (lf 140203907735783) (lf 17046683683)) (node (lf 4228243495) (lf 14832787605) (lf 68726725247036) (lf 126457259802696)))) (node (node (node (node (lf 1409359877) (lf 139653010145376) (lf 1409359877) (lf 1409359877)) (lf 11879702673) (lf 1108007568553951382) (lf 9445881518900173848766)) (node (lf 1187857) (lf 17248542881) (lf 140202699612375) (lf 3195211)) (node (lf 2213753419977885646860) (lf 114912455614661) (lf 893035) (lf 1335326)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 132507057856689) (lf 14362001460))) (node (node (node (lf 13221798021) (lf 17046683755) (lf 13221798021) (lf 13221798021)) (lf 29140413874196) (lf 1810525) (lf 3252619)) (node (lf 12013707411) (lf 1859779) (lf 123709890896033) (lf 3342691)) (node (lf 53328528793629) (lf 1695949) (lf 68726792429613) (lf 327715)) (node (lf 1532077) (lf 123709085573321) (lf 2023603) (lf 876598))) (node (node (lf 13356032135) (lf 12685107355) (lf 16980386013) (lf 3293473)) (node (lf 47830836371475) (lf 1630279) (lf 55531914428452) (lf 9664102416)) (node (lf 417827) (lf 7315628109) (lf 1957999) (lf 15301640227)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 16980599003) (lf 1925187))) (node (node (lf 1155085) (lf 1564735) (lf 53332689936415) (lf 3178813)) (node (lf 32437673631771) (lf 127007083520135) (lf 60480052314150) (lf 10469310492)) (node (lf 125905692565637) (lf 6375989319) (lf 132507191861423) (lf 548904)) (node (lf 7449600047) (lf 14094467220) (lf 1153060609606910140) (lf 138551887888456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362173526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 52232641470487) (lf 69827243663455)) (node (lf 112709673787525) (lf 69823216672815) (lf 69825364418639) (lf 3277119)) (node (lf 119859250954395) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 109961632350236)) (node (lf 56628003282983) (lf 4058707078566841466894) (lf 8855513644349823500462) (lf 15301640232))) (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 3691421747) (lf 6376104027) (lf 141304358904033)) (node (lf 7674638256168252850316) (lf 2105521) (lf 1843297) (lf 3178833)) (node (lf 6936696433977169445004) (lf 128106595147913) (lf 1958123) (lf 1597470)) (node (lf 26391030841352) (lf 53331750412305) (lf 9445818464106941382832) (lf 1925172))) (node (node (lf 4764803079) (lf 34638307581975) (lf 53332555702301) (lf 3178761)) (node (lf 29139004465171) (lf 11953832472922519257092) (lf 1153045214564843680) (lf 3244399)) (node (lf 1319069) (lf 1794255) (lf 132507057823949) (lf 1335350)) (node (lf 1532067) (lf 132505178595473) (lf 17114783975) (lf 13422362691))) (node (node (lf 40133315338245) (lf 33538661785629) (lf 14832738461) (lf 3227943)) (node (lf 47832446984199) (lf 47833655336967) (lf 1062977070778040516) (lf 117657408552976)) (node (lf 1859747) (lf 14832738501) (lf 69826572574767) (lf 1925155)) (node (lf 15906349229) (lf 12470404365078690807826) (lf 2072701) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 26941189333009) (lf 51682885648406) (lf 69827176546366)) (node (lf 918828891648401540) (lf 11732696719070832476190) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 33537319477275) (lf 44535120453641) (lf 132506789404873) (lf 126454307012636)) (node (lf 56628540203047) (lf 14027448463) (lf 62129856946225) (lf 16107044904))) (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (lf 3691405331) (lf 4501428942933745877018) (lf 17249050865)) (node (lf 1812111379) (lf 565315) (lf 53332622934096) (lf 3277149)) (node (lf 34636831121431) (lf 1044945627757707400) (lf 68727060930661) (lf 15301640222)) (node (lf 483373) (lf 62128917192781) (lf 811091) (lf 548918))) (node (node (lf 10134560903) (lf 34088551759894) (lf 12839492372788972978204) (lf 3211543)) (node (lf 1220755) (lf 15369576645) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 15100813469) (lf 1053962173398220994) (lf 132507057627309) (lf 1597603)) (node (lf 3288703013) (lf 123709085556881) (lf 8523849851) (lf 15033172035))) (node (node (lf 9731907719) (lf 11658617006051033448476) (lf 53332690034775) (lf 3195179)) (node (lf 14429642887) (lf 98531217785703672605851654) (lf 1062977070777794724) (lf 15771762704)) (node (lf 29139809902597) (lf 14832738445) (lf 110620845065368920025317422) (lf 16107462768)) (node (lf 3288719399) (lf 14698602707) (lf 68727664902236) (lf 117661166649416)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 62125695639569) (lf 122609976533143) (lf 9445881521099734106302)) (node (lf 113809185431687) (lf 1564849) (lf 123710025162959) (lf 3227975)) (node (lf 33537319477261) (lf 40136872591368) (lf 131957033582792) (lf 138548935098396)) (node (lf 127005338427527) (lf 16040845519) (lf 62129789599792) (lf 548916))) (node (node (node (lf 13221601413) (lf 16108052592) (lf 13221601413) (lf 13221601413)) (lf 33538661720085) (lf 16846151899) (lf 3187075)) (node (lf 5570224147) (lf 1614019) (lf 53332622835744) (lf 3195235)) (node (lf 52231030431767) (lf 745551) (lf 68727060930605) (lf 16107044894)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 2056439) (lf 15033172022))) (node (node (lf 13355835527) (lf 8254906427) (lf 16980353243) (lf 3178785)) (node (lf 10537312389) (lf 13758931077) (lf 59930162274341) (lf 9663922192)) (node (lf 1335331) (lf 7315529805) (lf 8855504637150434525356) (lf 14362632278)) (node (lf 7315234853) (lf 132505178546321) (lf 8523833403) (lf 15435874371))) (node (node (lf 13490004101) (lf 12684992669) (lf 69825498701911) (lf 3326251)) (node (lf 1319061) (lf 113812943986823) (lf 60480052543558) (lf 10469228572)) (node (lf 55528894275589) (lf 5436465223) (lf 132507192058063) (lf 17046986878)) (node (lf 3154436111) (lf 14832672917) (lf 139105067180221) (lf 13422649416)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 16174686383) (lf 1108003719927611542) (lf 9408965512754617893054)) (node (lf 44532435656713) (lf 1548465) (lf 140202699579599) (lf 3244363)) (node (lf 3394471143134332141588) (lf 128106595147973) (lf 909419) (lf 327710)) (node (lf 26940786663433) (lf 1712209) (lf 9445818464107210014928) (lf 15033172020))) (node (node (node (lf 7231862348606289805445) (lf 17047576702) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 270245118056103956) (lf 68725987057755) (lf 3260675)) (node (lf 10403111059) (lf 1613893) (lf 1153045214564942032) (lf 3178861)) (node (lf 53328528793617) (lf 1679555) (lf 110016382146554406048989228) (lf 1335336)) (node (lf 1925293) (lf 132505178595529) (lf 2056419) (lf 1925174))) (node (node (lf 1122313) (lf 1548349) (lf 15101304989) (lf 3178789)) (node (lf 47832446984211) (lf 47834058006599) (lf 59380406452260) (lf 9664118800)) (node (lf 811043) (lf 3984911095072614285324) (lf 69826572574823) (lf 15302156388)) (node (lf 12684992677) (lf 8855446076609906966672) (lf 16980598971) (lf 1597547))) (node (node (lf 24740957888517) (lf 34638576148511) (lf 69825498701855) (lf 3244349)) (node (lf 50029859676187) (lf 127008023109831) (lf 9076870068535266394310) (lf 10469408796)) (node (lf 94569074278532) (lf 7449731143) (lf 140203773452495) (lf 1597480)) (node (lf 4058562945784431820814) (lf 120960373522580) (lf 1153060609606779068) (lf 139651399532616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1032423c2e50819 0x1842424c2e908ea 0x2136144884b8b9e 0x213e0ef81e1024d) (w 0x214614882930395 0x1322429c5ab0c21 0xdac04748558c56 0x172424f8418811f)) (q (w 0x13ec2d8824c90af 0x216e172841290b3 0x92242ec47f1099 0x5e40db8287030a) (w 0x18dc31e865f0ce2 0x197e00386350c76 0x29242fc55f0c1d 0x25e1a78091012e))) (q (q (w 0x21862dd85c10c29 0xfec2a2803b05b5 0xfac2ee85fb07f2 0x48c05d810490c7) (w 0x48e2d6824a820b 0x16cc20748658c22 0x17ec2e083fa90cf 0x21ae113824a90d3)) (q (w 0x176c2fd486d81ca 0x21c62e4841c90df 0x1082439c5cf0be5 0xbcc20dc41b0b76) (w 0xb441fe4421892e 0x21de2db85fa90eb 0x17fa43cc4cd09ed 0x1a7243dc5db0c4a)))) (q (q (q (w 0x54c396487d8da6 0x220631584c290ff 0x1832441c2f9083d 0x221e20688858b56) (w 0x17f2444c2cb07f1 0x51c37b488b8bb6 0x193e32780e8911b 0x7de0fd81f70491)) (q (w 0x13220fdc2cb0801 0x89c11e488f87a6 0x224e2a286029123 0xcec33a86b50d45) (w 0xe144434895836e 0xbec00c43818702 0x6dc3228676870b 0x221e1f483fa8cef))) (q (q (w 0x72a44bc5b109b9 0x34c37f48998bbe 0x227623483fa9137 0x227e19783610661) (w 0x1e7a329c6450ca5 0xae41c248a182a6 0x228e0a98800870b 0x3ea452c52d0c05)) (q (w 0x175430841498292 0x22a62ee843a914f 0x132233ac675036d 0x157c30948ab887a) (w 0x10c41b3834e915b 0x22be26384c90722 0xfce1f981030875 0x62458c853081d))))) (q (q (q (q (w 0x3b4393c71d0e4e 0x22d639588b381de 0x22de17f82f50fdd 0x112445cc26b0be5) (w 0x22f6113823a9177 0x119c0fd48bf84d6 0x230e03c80fa9183 0xff225ac1410969)) (q (w 0xfa420e48c585b2 0x23260b88238918f 0x902465c2cf09d5 0x16b42f948cd818a) (w 0x234613e8248919f 0x12da469c4770819 0x21f436248d58762 0xc4a46bc56f0676))) (q (q (w 0x89c12448d9857e 0x23762ed861491b7 0x1c33886cf0c75 0x13ac0f1855891bf) (w 0x5c40d148e189ce 0x239621e83fe91c7 0x8e2473c3b10625 0x16a426d48e9844e)) (q (w 0x23b62a884e691d7 0x190a477c17109b9 0x163430646438c8a 0x9f42e686108c8b) (w 0x23ce2ee85c491e3 0x23d63dc852f0f81 0x16841c4854f069d 0x72a47bc2b90b4e)))) (q (q (q (w 0xec418c48f98bc6 0x23f6113824c91f7 0x1a47fc3b7096d 0x156a31dc63d0c76) (w 0x156e2d085a706ca 0x17ba31ec6770d99 0x237c0db490186b6 0x240e29685ee91bf)) (q (w 0x1362338c671036d 0x1a7c19d49058b52 0x241e29785f48d3f 0x24261d883b70dc9) (w 0x1a485c5ad0c21 0x23e231ac6370c6a 0x11b425946378a56 0x24362ed861691f3))) (q (q (w 0x243e20885b30499 0x1042488c2890e6d 0x233c11d49138b66 0x245e06c824c922b) (w 0x12ba48cc26b0475 0x173c45d491b88ee 0x247e16c8400923b 0xffa490c47f1095)) (q (w 0x11dc3c94923818a 0x11e439049258f06 0x24a62d6823a924f 0x24ae0358217034d) (w 0x12ca496c05f0631 0x14bc2f7492f827a 0x14dc13485f09263 0xcec43e86b29267)))))) (q (q (q (q (q (w 0x24d6072841290fb 0x183249bc85d0e41 0xafc20049398ace 0x24f61c484c09277) (w 0x136a49fc3e907f9 0x250e11e89418b62 0x25162d383650b41 0x22524a3c55f0c19)) (q (w 0x4aa07fc0fd01fe 0x16040e549498112 0x253624b84189297 0x253e1f784930831) (w 0x9ce13982770395 0x13e24a8c2bf09d9 0xe4c2c44953899a 0x15a42b5889492ab))) (q (q (w 0x25662d784fa92af 0x157c4adc18b09f9 0x257e2af84f892bb 0x13da4b0c48b1099) (w 0xf2426449638b52 0x17f24b3c46112cb 0x11b426349698a5a 0x25b62e7860c92d7)) (q (w 0x131a4b7c3c3098d 0x130a4b8c3c3092e 0x22aa4b9c49308aa 0x14bc2f84975873e) (w 0x157416e850892ef 0x25ee01883fc92f3 0x10024bec43d0801 0xed418d497f8062)))) (q (q (q (w 0x10424c1c06b1303 0x1174301498592b2 0x262615f84dc930f 0x262e04880a700f5) (w 0x14124c6c5450bf9 0x157c4b6498f80a6 0x14242df86169323 0x172c28449938b8e)) (q (w 0x265e1b284c8932b 0x1402321c643000d 0x124c20d49998b8e 0x26762e785ee9337) (w 0x134428585cb0a09 0x2686035831a933f 0x268e42182170de9 0x1cda4d2c2e50821))) (q (q (w 0x165a4d3c7c101ca 0xbf419849a98abe 0x26b624c88709357 0x3c6005800901e1) (w 0x13ea4d7c55f0b29 0x26ce17289b1899a 0xcc24dac6370c2d 0x1baa4dbc3d30a1e)) (q (w 0xfea4dcc825042e 0x9d40e549bb88ba 0x122c39049bd84f2 0x270626884fe937f) (w 0x183a4e1c55d0a11 0xbf44db49c58b9e 0x18642bd8636936f 0x3943e146378c3a))))) (q (q (q (q (w 0x16fc27649c78e72 0x16dc30e49c98bf6 0x3943dd461b8c36 0xdc047461d8e62) (w 0x8c60b28230811f 0x16122f2c52b0bc9 0xae418445858a4e 0x161e29385868613)) (q (w 0x134a183c2b9060d 0xae418244d3857a 0xb6e15b82da860b 0x16220ccc1630331) (w 0x14942ab45898a4e 0x156629285588aaf 0x6020bfc16102fd 0x149c4aa418182c2))) (q (q (w 0x150e28e854292ab 0x14fa2a0c51d0a81 0x56c0ca453f8a3a 0x64e0ad8192832b) (w 0xb221f3c2b307cd 0xac417642c9855e 0xbc615882f085db 0x15c2177c2b105dd)) (q (w 0xabc16345718a3e 0x15ce28f8572858f 0x133a2b7c51f0add 0x5640bc44cf8a42) (w 0x5ee0ac817a82f3 0x23da457c2b7115d 0xd2c43148f7837e 0xe06243838090c7)))) (q (q (q (w 0x255a4e5c449125d 0x4c04b49578a3e 0x197e0ac865e812f 0x1a320c641000d) (w 0x18fc00346398c72 0x18fe33681b6800f 0x6da336c66f036d 0x1a6c19d41b78ce6)) (q (w 0x19ce34e833a8cdf 0xcea34dc6a10675 0x1a9419d469d8d46 0xf9e35583e68677) (w 0x133a350c6b9099d 0x1adc26746a38d7a 0x133e35d84ce8d4b 0x18fa341c6d10d05))) (q (q (w 0x1b44337463f8da2 0x18e636986388cdf 0x19ca336c6d30cd9 0x1b4c35246738da6) (w 0x1936367864c8d4b 0x199a330c6cf0cc1 0x1b3c34746678d9e 0x1a5e36786968d1f)) (q (w 0x1a350c6cf0d41 0x1b240db40078d92 0x1a6e364869a836f 0x1a4232ec6b50cb9) (w 0x1ad434c46918d6a 0x1aa635a86a88d33 0x1a72320c6b50c81 0x1a2c344469d8d6a))))))) (q (q (q (q (q (q (w 0x19ae345866a8d13 0x6233dc68b0cf5 0xd1400c468b8fc2 0xaee15d8018868b) (w 0x6215bc2b70031 0x1f7c00c46ab8e96 0xab615680188d6b 0x6215cc2b90031)) (q (w 0xcfc00c42bd857a 0xd2e1a58018867f 0x6235bc77f0031 0x1f2400c46b98faa) (w 0x1af63f480188d77 0x62364c7ed0031 0x1f3400c46cf8fca 0x1b4e3d880188da3))) (q (q (w 0x623a5c7d90031 0x1e6400c477f8fa2 0x1b8e37180188f33 0xd3a00cc7050031) (w 0x1d3c1a74017802e 0x3e007834e8e0b 0x1c12009c013069d 0x1dac345434f8ed6)) (q (w 0x134e0b384d28d17 0x1ad2355c1570d55 0x1d3415646b58ed2 0xaf60b382bc855b) (w 0x133a351c15f0d45 0x57c35244cf82be 0x1a860af86a08d4b 0x1ae235bc73f0d6d)))) (q (q (q (w 0x1d4c35d46b98ebe 0x1af63b986bc8d77 0x1b3a364c7770d91 0x1d5c36846cf8ede) (w 0x1b4e3a386d28da3 0x1dfa382c7630e95 0x1d0c3cc474b8eb6 0x1b6636c86e28e9f)) (q (w 0x218a00cc6fb0031 0x2404b46e38682 0x1dfe0b88942812f 0x170c2fa852d09d9) (w 0x1e6620083fd087a 0x8e23d8c17109bd 0x26da3e4c171112e 0xb4415d47cd80e2))) (q (q (w 0x11741fd840107da 0x8ac11488de8fa3 0x90411d816f0fab 0x144416783328fb3) (w 0x250411c47df87a6 0x125424d80128fc3 0x1fa60f385fe8fcb 0xda42e087ed8aae)) (q (w 0x117443483fb0802 0x21a6144886c90c7 0x225e06780d50d6d 0x250e3cd82e50f45) (w 0x104c1f282e70c75 0x120c34e49b7881e 0x157c3d149cd8912 0x1fb42fd49cf8f52))))) (q (q (q (q (w 0x27461fc83690fdb 0x23224e9c2bf07fd 0x17ba4eac9770b5a 0xc6a4ebc4db0b52) (w 0x77444c49d98762 0x237a44cc6030bfe 0x18624edc187031a 0x8740e549dd8bb6)) (q (w 0x11c445349df8442 0xe941d7833a93c3 0x27962e0841e93c7 0x16524f3c18b12a5) (w 0x68a4f4c51d0a3e 0x277a4f5c15b02b2 0x27b636f87bf0e8e 0x27be36f814b0e01))) (q (q (w 0x150a4f8c2f90a11 0x92a2a1c69d0d82 0x11c425949f3845e 0x27de2e489dc93eb) (w 0x1fac26c852d1115 0x27e615782b50fa6 0x27ee2fe836d0aad 0x6a24fec5b30495)) (q (w 0x11044fa49ff80be 0x28061b5809093eb 0x184a501c18b09f5 0xcaa502c28908fe) (w 0x3644324a0785ee 0x282620c841f08da 0x2222505c2f310ad 0x157c27b4a0d88ca)))) (q (q (q (w 0x6241264a0f899a 0x3c00986c89423 0x18944ee4a13907e 0x285e2968592942b) (w 0x1a2634485d70519 0x164a50cc2830c21 0x1d7250dc51d0a3e 0x28760ac815f09b6)) (q (w 0x1f9c50fc52f09b1 0x288615782b50fa6 0x147429185f11071 0x28962e789769447) (w 0x1a1a137c67d04dd 0x19f6128828f036e 0x17ba513c27d0555 0x8b42da4a298a46))) (q (q (w 0x28b62e985f29457 0x172430f4a2f84ca 0x158c0c384f89463 0x7c40f9860e9467) (w 0x28de312888a946b 0x147433786bf0a81 0x86c31f86789473 0x19e601284de8437)) (q (w 0x1062353c66f0d4d 0x1a4a51dc5cb05f2 0xabc01282c70c86 0x28fe31088dc947b) (w 0x136a520c62f13ed 0x7c41244a438a42 0x28a628e8a28948b 0x291e0ad81590349)))))) (q (q (q (q (q (w 0x17ba524c1d10be9 0x292e29d8353120a 0x136a526c04b09f5 0xe0c27b4a4f899a) (w 0x2932529c37d14a3 0xd4c1634a4d8092 0x295e2ba85a694ab 0x19e252cc4cd09b1)) (q (w 0xe8434f467982e6 0x1f0c31787c094b7 0xd641ae84de94bb 0x1f9c31787e294bf) (w 0x148c28f860c94c3 0x29962eb861094c7 0x299e312862f1085 0x299c42086291089))) (q (q (w 0x29a62ba861a94cf 0x143c535c2f909fd 0xfa41ff4a6d8aea 0x29c629685fa94df) (w 0x11ec25b837b0c19 0x290e28e8a4294e7 0x29d629e81d10be1 0x17c253bc2811095)) (q (w 0xe8418c4905920a 0x29ee01e82b694f3 0x29d253ec3b30635 0x69253ac53d11d6) (w 0x4c35c4a7f8046 0x2922540c00f002e 0xfa44414a4983a6 0x2a16236884a9507)))) (q (q (q (w 0x106a53dc16114f5 0x2a1e06c82dd08da 0x2a263e082250dbd 0x183a545c6c70add) (w 0x4040904a8d8bae 0xff41b3846a8203 0x2a3e2a6888a8243 0x2a4636a84690de5)) (q (w 0x14fa549c0170571 0x15ba54ac69d0d82 0x17442f94a978d9a 0x143c2ba85009533) (w 0x3c00986d09537 0x12da54ec809002e 0x16fc30f4a9f8742 0x2a8e165832a9543))) (q (q (w 0x18da552c2bf062d 0x26d2553c62910a2 0x18a4111821f10a2 0x2aa62e083f8936b) (w 0x1372555c2c5062d 0x15d44a24aad899a 0x18a42ba89b50a1e 0x28ee1f48a3a955f)) (q (w 0xb6a558c2dd0835 0x2ace1fd83fd06ce 0x12ca55ac5df0bf9 0x11242594ab788fe) (w 0xd9c00782da9573 0x1a7255dc3fb07fa 0xc6a55ec47b08e2 0x22dc2834abf8752))))) (q (q (q (q (w 0x5c5094ac18aee 0x15cc2ca4a13907e 0x2b161c483da9587 0x2b1e111821f0395) (w 0x149c2958615107d 0x2b2e21e899c9593 0x2a4a566c303083d 0x1b3a549c2f305f6)) (q (w 0x2b3e41b80170026 0x106a568c35309b1 0x23cc1a74ad385f2 0x23ce15e82b902ca) (w 0x134a56ac38b0661 0xc419444d38a52 0xedc2cc4ad78662 0x2b6e0c581a295b3))) (q (q (w 0x165256ec2090b0d 0x2b7e26d89530336 0x4aa570c3f10575 0x1194437408b8116) (w 0x62c2b94ae38a96 0x13342af8ade95cb 0x56c0ae824c95bf 0x63c31e857095cf)) (q (w 0x29461708a508c7b 0xb6a574c2dd0831 0xb841894aeb86d2 0xc5616e831495db) (w 0xbb2529ca53096d 0x6441264aef809a 0xdec1bb84f695e3 0x1362529ca5315e7)))) (q (q (q (w 0x1f1a57ac2af056a 0x2bde15882af0626 0x106257cc47d096d 0x143c27f4afb893a) (w 0x17245364afd8aea 0x2bfe2d585f294db 0x422580c393060d 0x11e438f40bf817e)) (q (w 0x2a401580909607 0x244055402b814e 0xef42634b0580f2 0x2c262af8592960f) (w 0xcc1b781250121 0xce05180a903b6 0x1652092c3910611 0x18b42fd41db8a5e))) (q (q (w 0x2c2e236840c86df 0x17ea586c45d0801 0x15d44da4b0f8a8a 0x1444c749b58b8e) (w 0x263e4e1861280a3 0xaea4e1c6251219 0xe441834b1180e2 0x1e42589c41f083a)) (q (w 0x175c44a4b159096 0x184c308837f0ace 0x11e42574b17881a 0x25664ac88469633) (w 0x13a258dc52f1339 0xe7c2d24b1d89a2 0x9ec234887a963f 0x157410685949643)))))))) (q (q (q (q (q (q (q (w 0x2c962b2860c9647 0xe1a593c1d71471 0x159416f83818702 0x2ca62668a1e870f) (w 0x1c7a595c3e907f1 0xb3c1fc4b2d88fe 0x2cc61e984c6965f 0x2cce0ad815d0491)) (q (w 0x18c43f585cf0fcd 0x2cde2618b358c56 0x2ce61fc803b07f5 0xad415982270b69) (w 0x2cf614487249677 0x2cfe20880e50e49 0x15742ba84f70fad 0x16d42e787eb0c2a))) (q (q (w 0xacc1588a210fc6 0x12fa510c5e7056a 0xac44734b4187a6 0xac459f4b43855e) (w 0x14bc57a4b3f8566 0x2d162e785b495eb 0x1b825a3cb3f0f95 0xbd427f4b4980f2)) (q (w 0x171c2ba86149697 0xacc15888d2969b 0x2d4659f87ae969f 0x24f25a9c39f0981) (w 0xef4260493d892e 0x172c5354b55892e 0xacc158841096af 0x2d6e24d861a96b3)))) (q (q (q (w 0x2d7600b800f0559 0xc5a556c1711559 0x107a5afc2af0562 0xabc4774b618b96) (w 0x78c0bf48ef856a 0x2d96167879896c7 0x220a5b3c27b0c05 0xac450148838b96)) (q (w 0x126459b4b69856a 0x2dae13d85fe966f 0x10041b0838b16b9 0x1f740a984c90986) (w 0x2dbe16783fc96db 0x17f25b8c4690c01 0x92a5b9c5db04f2 0x154c5b94b7584fa))) (q (q (w 0xacc2e685b496e7 0xe4420f4b77856a 0xe442514b79883a 0xd9c1fe4b7b883e) (w 0x4841fd4b7d87f6 0x1f5c5b4877c8243 0x2dfe17f885696d3 0x130a5c0c55d09ed)) (q (w 0x116c2004b8388be 0x2e1e1f48418970b 0x2e2620c805b0839 0x106a5c5c3690aad) (w 0x17a426c4b8d8602 0x2e461c58012971f 0x1f2a5c9c059083d 0xac42064b9596a2))))) (q (q (q (q (w 0x11b425f4b978566 0xe7c1894b99873e 0x185456e86189737 0x2e76062823a95bb) (w 0x22725cfc3e91419 0x2e861f4889d81a6 0x17fa154c2a901f5 0xbf41974ba38b82)) (q (w 0xac458584c285fb 0xda45c84b0b8566 0x2e462fd84c90986 0x130a4cbc9970c05) (w 0x1c0a5d2c63102a6 0x89c11d80d304d6 0x13025d3c0c50f2e 0x117c2624ba98792))) (q (q (w 0x2eae31984c8898b 0x2da25d6c2cf0801 0x54c5d54baf8a16 0x2d760098b5c9757) (w 0x2d7255ac5451569 0x3bc5c64b5d8fba 0x2da62868b68971b 0x3ea5d8c3ed16dd)) (q (w 0xe3430d4bb380be 0x2cdc3e54bb58716 0x2db2585c1531616 0x26ec1f581531722) (w 0x97c11d80c50802 0x1fac2e787e70bfe 0x173411387dd1616 0x1e5c59d8b351676)))) (q (q (q (w 0xef457b4b0b8f5e 0x2cd42634af7873e 0x1fac24d815315ee 0x116c3f38b5d0b9e) (w 0x2cec585845d08a2 0x2d1257bc7970f5e 0x17ea585c2b50566 0xd841b283f90b82)) (q (w 0x2cde03b832a966b 0x2e225a2c153098d 0xac427b4b6d87de 0x2cd25c8c55f056a) (w 0x10f425c4b3586c6 0x2ee61f88882976f 0x22f2326c64d0cfd 0x2cf4504467f818a))) (q (q (w 0xac450787d70b96 0x282c3f582f30f5e 0x2bdc3e78b430f8e 0x1c45b4832e9413) (w 0x2dbc06a80cf068a 0xbcc50487d3059e 0x1ebc3a68b430f8e 0x28261f48af70f9e)) (q (w 0xefc28882cf0651 0x15f42d04a0f85e6 0x29844c689bd043e 0x1f743a6822716ee) (w 0x1ebc3f185450bce 0x2ebc3d74b3d8f2e 0x28243f18b3d175f 0x2826232845716ba)))))) (q (q (q (q (q (w 0x1f4c3be88ef0f2d 0x28265ca8a09167b 0x106c038838b0655 0x3b41564b9581de) (w 0x5d431e4bbb81de 0x13742e989b109ee 0xcd41588b0b0b6a 0xabc3ed87490566)) (q (w 0x1ebc1138af5056a 0x11b43148a20866b 0x171c26a85cd044e 0x2bd43f183350fae) (w 0x1ebc59d85cf0fd6 0x18f6477877c866b 0x8945ae85790b4d 0x1b84314845908ce))) (q (q (w 0x1c9409e813f0e06 0x1f3c25984af073e 0x2312381c43d15ee 0x10745dd872581aa) (w 0x11b45a383e90b92 0x1fac5d787030faf 0x1f9c3d78b3b0b9e 0x1c0e31e87d31412)) (q (w 0x2cec2e787d70fd5 0x2d2419947d78f5e 0x1f5c257839f076e 0x2d0c3e38b69059e) (w 0x18f43e987030fc6 0x1f9c21e8af70f9e 0x18f63cb87af1412 0x1692381c3070831)))) (q (q (q (w 0xfa450547d7976a 0xfa431e83fa8fb7 0x1f9c5d387ae918b 0x1f2c19a840c9413) (w 0xac416787d3118a 0x282431e84010566 0x2aa159c7e70f2e 0x2eec01b8335844a)) (q (w 0x3ec06c8b590f96 0xe7c1d986e102a2 0x2d7c18987e300be 0x100415987c71686) (w 0x1f3c31e82af0562 0x17ea157ca0915ee 0x1e5c1138b7714c2 0x15142f3863d0f5e))) (q (q (w 0xabe1578b3d0fc6 0x1f1c159c2cf1655 0x2bdc3e782af1686 0x18f45a887cb167a) (w 0x18f61f7841c855f 0x139a370c5c309cd 0x170c3d7c4eb16c6 0x1f4e0678bb08f8f)) (q (w 0x176c2a286210bf5 0x282622e83f8918b 0x288622e862310dd 0x5fa530c4990c29) (w 0x1d41954af583c2 0x2bde433824c80eb 0x106c20e830315c1 0x171c27f4ae18b96))))) (q (q (q (q (w 0x140c2e583049617 0x109c19d4b3b8a02 0x172c5414b3d86ba 0x15d42e385069507) (w 0xa0414388949687 0x2d2601e817e968f 0x4a5a8c4e703be 0x92a5acc3bd0792)) (q (w 0x96c0e54b5d90ce 0x72e2ff85fb03ce 0x96e41b800f159d 0x17c401186431679) (w 0x2b3e11c85f30476 0x2cf6233845904b5 0x2bea3eac7d50475 0x17ca57dc5c907de))) (q (q (w 0x4fc25b4b5f84d2 0x116c4444b638766 0x39c50881789113 0x19d433886410cc2) (w 0x2dde0eb85f496d3 0x82e105839b0b0d 0xe6e1348b770471 0x104a5bbc37705dd)) (q (w 0x14b450e4ba785ba 0x57c0ad895e975f 0x2eee29789d692bf 0x103a4c4c98907fd) (w 0x26c43b04885910a 0x2ef60ad82dd05f2 0x1aaa5dfc45d0bf5 0x2f060078013002e)))) (q (q (q (w 0x2dba5e1ca470e79 0x171c4864bc587d2 0xa2438d4bc78aea 0x194e32989e29793) (w 0x2f2e296825f0c01 0x29aa5e6c3f10d55 0xd6c1894a6b89a2 0xf9e34d83e6979f)) (q (w 0x18325e8c46d0c35 0x226a5e9c5cf08ee 0xe5c0094bd58892 0x140c1c48b3a97af) (w 0xf9e21483e697b3 0x34c11f826b0df1 0x1d040ac815d018a 0x3645d98a46847f))) (q (q (w 0x1d140a3873d15ce 0x8fc11c826b0df2 0x8fe0ae874102b2 0x1c6a214c2cf07fd) (w 0x97c452471b88f2 0xdc40f48556914b 0x2f6e34a82ee95cf 0x1d040ac815d0479)) (q (w 0x24ee062893a97bb 0x26ea5efc57b1379 0x32a5d1c45d1746 0x1400182710c9a) (w 0x12ca001c1b3035a 0xc08d81130e36 0x57411c823d047e 0x13220d6c74102b2))))))) (q (q (q (q (q (q (w 0x54c5d281b38716 0x1aac50483690026 0x35406785c10bba 0x97c5d189870bfe) (w 0x193611c845d0ece 0x5640ae81ad0eb2 0x6b63a0823f0ee2 0x6b411f86310ee1)) (q (w 0x1dd423b84b28e37 0xc312811b0226 0x113a11fc23f0ee2 0x8fc11c4be186aa) (w 0x6b438d875917ba 0x6b63a0815902ba 0x29cc1bb85ab11a5 0x1c6e3b38bc0847f))) (q (q (w 0xb4e1698077065d 0x2f5a5dcc0ed1771 0x220c20d889f07de 0x2ee435580ef00a2) (w 0x134417c84ff05a6 0x6b43aa87670b96 0x2bec4af87748d57 0xcc444f838b0026)) (q (w 0x3bc17d80710836 0x1d840d687550ece 0x2f3420f4bc18d56 0x56c27d82dd05a6) (w 0x1dd42e48bc102be 0x1d54355876112be 0x9343a242d3835a 0x56c16986ab81b2)))) (q (q (q (w 0x17c5e142d382ba 0x127c38d889f1783 0x2ef42ae8afb11ba 0xb4c3ae815b12a6) (w 0x1d544af87750b92 0x56c35542d3835a 0xe2c38d46ab82ba 0x1aac441841b07de)) (q (w 0xbe45e08331113e 0xb4c3b081ad0eaa 0x1d040ac864c85a7 0xd641f3464d82ba) (w 0x12bc18985b50aca 0x1dd423682dd0c1a 0x17342ed841d083e 0x140ae85b70b82))) (q (q (w 0x1d543b2874902be 0x24b2002c3b1035a 0x4ec20d80fb05ba 0x10f425784b908da) (w 0x1d641d880050bfe 0x8e4062825f0c9a 0x5640ae86ab047a 0x163a081ad0eaa)) (q (w 0xb4e3b682d30ea2 0x26f438d854b146d 0x27dc2bd8579093a 0x1d543b38157121a) (w 0x2f243ba85c9035a 0x236c0d6875504fa 0xb4c3a0815b0e8a 0xb4e1f4887482af))))) (q (q (q (q (w 0x97c10681470555 0x17044b443e784fa 0x1d442868883143a 0x57411c825f000a) (w 0x1d040d6875502b2 0x16355876d02ae 0xdb424e849f0e35 0x15742ff888b0c2a)) (q (w 0x56c11c84f904be 0x1d040af815902ba 0x176c0d687550b92 0x143b0895f0eea) (w 0x11844cb40058eda 0x26345d785fc82af 0x8e420e825f0b82 0x1d540ac815d0d56))) (q (q (w 0x19360028741035a 0x1d843558ab109f5 0x57c0ad864d0b96 0x12ca0adc1ad0eaa) (w 0x11b4001811b0226 0x1dc411c823d02b6 0xe0ae874102b2 0xf340afc1530991)) (q (w 0x124c38d84610c9b 0x56c0018759092e 0x6b43aa8771000a 0x2ccc1f389ea8007) (w 0x9ac37c873d0e8a 0x1d040ac815d0472 0x1aac15440038006 0x8f40628a4700be)))) (q (q (q (w 0x1d040ae873d0006 0xad4267400382b2 0x56615a86a0800b 0x1a920adc2b50d45) (w 0x18945b9415d856a 0xf9e3108bc6835b 0x150a267c4570dc5 0x171c55745438a3a)) (q (w 0x1a8e0e78a748d43 0x141a1c3c487070d 0x1a82281c5030b72 0xd5452545078686) (w 0xe1e1d183868d43 0x4aa352c1711121 0x1b8e30186ab95ce 0x9440568a4d11bd))) (q (q (w 0x68c11e823903e2 0x62c11388db049a 0x74411c46f98006 0x62c11386f90346) (w 0x1be400e823c8df3 0x1be60d282af044e 0x1c6e0b884cd0316 0xb1a39ec9e70a3e)) (q (w 0x15c23a0c69f0d1e 0x1b1c28f86710a66 0x56c2da47458006 0x37c12286430e93) (w 0x103c42582e705ca 0x91600182af081a 0x9320bbc1770479 0xda430147518316)))))) (q (q (q (q (q (w 0x1d660c589b28eab 0x9223aec18b15ed 0xb6a3b0c25104a6 0x13da271c03d09c6) (w 0x279c3c2476585ca 0x1d923b3c7b71026 0xf844e9476d899a 0x2a023b8c40d0626)) (q (w 0x53c26447759046 0x227e31983d308be 0x237e07780ed0d91 0x124633986b30921) (w 0x16bc160853109b1 0x37c117824c8d67 0x5ee0e7817a925b 0xecc4afc1410971))) (q (q (w 0x4f446a49698892 0x11fc23c880e932f 0x1cac23b873a93cf 0x11242fa49e793ce) (w 0x27de4f384b293d7 0x122c458c2891161 0x23ac4bb4a1d81ca 0x14bc26f48eb8a5e)) (q (w 0x11b430c89e6948f 0x1bda525c5c10b76 0x1b5253ac6d70282 0x29d653a813d027e) (w 0x171c28485271295 0xedc1d987fa9297 0x3c00b86d89503 0x130a557c6ef0026)))) (q (q (q (w 0x7e42cb41b38366 0x16ac5924ab183de 0x165c0e9854295cf 0x14c20d4b338b26) (w 0x14cc44a4b73809e 0xc26e84db06b6 0x172c17c894e975f 0x1d61688074929f)) (q (w 0x2ef62ea84810c19 0xc24084871129 0xf3c1e2800e9783 0x1fb42a985fa9787) (w 0x12dc1aa84b2978f 0x3fe00180fe9793 0x1f624abc00312ad 0xc4ed47d98006))) (q (q (w 0x18d6001863493b7 0x18e2003c003000d 0xc32146398006 0x18ee001863a8c87) (w 0x19d2320c0030c81 0xc33b46758006 0x19c600186708cef 0x19b231fc0030c7d)) (q (w 0xc0db466d8006 0x26de00189b6836f 0x86a44ac0031129 0xc51e421b8006) (w 0x19f6001867c947b 0x2d1a58bc003162d 0xc3ea4b478006 0x2b3e0018ace8fab))))) (q (q (q (q (w 0x1282001c00316d1 0xe8444a4b698862 0x2f5e34d86ae979b 0x10c42514bdd97c2) (w 0x29ae2868a6a97c3 0x1e0a5f1c0e3081d 0x191a5f2c80302e2 0x190433146478c6a)) (q (w 0xec42cb4be782f2 0x3c009874a97d3 0xcea5f5c817002e 0x52c1554bed8c86) (w 0x9342d884f897df 0x1d561b3875497e3 0x270a5f9c1710479 0x2dcc07d4bdf97be))) (q (q (w 0x1ab42264bf581de 0x10b62168bf78cde 0x2fe657083070835 0x8e411d802317cd) (w 0x277c04280a097cf 0x7741554bfb80e6 0x8ec3d64bfd83ce 0x17cc2d685cf17ff)) (q (w 0x18341bc85929803 0xb7c2064c038aca 0x18e43274c05890e 0x11d4237869e8c9f) (w 0x284c2e48ac8980f 0x3542004ac9801e 0xb41954c0985a2 0x217a605c2d10802)))) (q (q (q (w 0x5c40d4485f8b9e 0x149429585fc981b 0x30460c18508981f 0x1a32609c86d0e69) (w 0x8452a81f90c7e 0x6a426f85990b2a 0x2754134826311c6 0x224226fc1710a5e)) (q (w 0x142c2804c15818a 0x1a7c34b82ee982f 0x89c0c582489833 0x3076607883a9837) (w 0xc6a60fc4e91045 0x11fc39a4c2192a2 0x30960c581a69847 0x6a2613c16912a1))) (q (q (w 0x5a43fc8c2980d6 0x83427384ed0a22 0x89455785290a4a 0x30ae1a1834d0692) (w 0x1ac0d3818b0f7d 0x83461582cf0ff2 0xd241128aaf0f1a 0x145a615c343069a)) (q (w 0x149427484ed059e 0x2b6c3df4c2d8a52 0x834616816915b7 0x1e344118c2b09e2) (w 0x30be29b88949857 0x93a618c18b11f9 0x5c456d4c338512 0x1e9c615878d041a))))))))) (q (q (q (q (q (q (q (q (w 0x30ae50e873495b7 0xa61ac5c70c2d 0x30ac41f4c378502 0x3032615c7bf0b8e) (w 0x142c3fc877500d6 0xd341a483430a1e 0x5a40b88c1e981b 0x1ac61cc1a9183f)) (q (w 0x8945578525041a 0xd241a685290f1a 0x149461c4c3b8686 0x2d242734c398a52) (w 0x14940df8b4989d2 0x30ac2804c3d8a52 0x30ec3fc8b571012 0x2b6c41685270a52))) (q (q (w 0x60c60f81a296af 0x1e34292820d16ae 0xc443d84b578a52 0x20ec26f852f0b32) (w 0x8e412f82a70bfa 0x1efc3ba822702e2 0x20dc3c68c39187a 0xd0c295820d16ae)) (q (w 0x149428d834d0692 0xc2c26f8c1c96af 0x1e3428d84d50a32 0xf942da44df8b16) (w 0x19d40ad8641183b 0x8e413482630cee 0x2f0260fc19d00d2 0x2b4122824b0502)))) (q (q (q (w 0x173c3ee851b07ca 0xc5678a76848b 0x21cc2f8835d048a 0x89c3ee851b046e) (w 0x5642da42458b9e 0x197c33883e514ef 0x5bc122823b04c6 0x173c60f81a902d6)) (q (w 0x303c3fc883b070e 0x62426f88230a1a 0x20b43ee851b030a 0x30da122c2270f1a) (w 0x24b40b5816f050e 0x9140d188e30492 0x89c3c687dd0a36 0x19c405b8a76848b))) (q (q (w 0x18c14382810cbe 0x934124816b02de 0x2de11381a3034e 0x137e236884d0e69) (w 0x23ec1cf8817098e 0x2cc2da4a778632 0x19d4338864102b2 0x224411c826904c6)) (q (w 0x62453b819d00d2 0x20ec2e780b7030a 0x1fe428c84d5181e 0x172c28482dd05f2) (w 0x8342c58245153a 0xd341a483430a4e 0x20b43ee85290a36 0x2aba122c2270f1a))))) (q (q (q (q (w 0x91441b8225181a 0xa7c61a87bf107e 0x14ac10682a7054a 0xd341a483430a4e) (w 0x2d5c56d882d052e 0xa2439a42458f1a 0x29de06c824b054b 0x303604182d9007d)) (q (w 0x20fc41d85cf016d 0xa9c14f8c35181e 0x5c4411850d0ff2 0x9140c187bf0346) (w 0x149c295820d0f1a 0x20b414b87dd0a36 0x103a05bcb5715b6 0x171c4e1424581be))) (q (q (w 0x2d5e03581a695b7 0x66205bc0b70f4d 0x2ec15c405980b2 0x33415c403b8076) (w 0x307e0a280fb01a2 0x2822615c90b0491 0xfa459c4c3787d2 0x76426d4c3988ba)) (q (w 0x17245304c3b83aa 0x2562530c5270a56 0x191c036495985ca 0xbac073898480db) (w 0x26160c589588c8f 0x30aa61fc3f70c01 0x1745c94c418316 0x310e33b86cc9727)))) (q (q (q (w 0x2252622c1690471 0x5c45274c478ac6 0x312e2e785f09893 0x902626c43f12ad) (w 0x66c27c4c4f82d2 0x314e4b0873498a3 0x315642385af0ec9 0x137262bc3b11235)) (q (w 0x20fa62cc173058a 0x14c444a4c239846 0xafc4be4c5b8a66 0x20b41528c1a98bb) (w 0x317e02b8306854b 0x5fa630c16909d9 0x10fc2574c638072 0x10fc4ab860c98cb))) (q (q (w 0x8e2633c5cf0952 0x3642074c698452 0x11ec2b4860c98d7 0xf8c240840c98db) (w 0x18fc35f4c6f85ca 0x31ce4ed84fa98e3 0x26c21ddc6a70775 0x2efa353c18d05d6)) (q (w 0x2efe292852b0c62 0x254e4a9819b149d 0x31d633881890c75 0x31de2e884270bdd) (w 0x31e62e982630be1 0x159c3384c7b912a 0x31fe173863a98fb 0x164a640c66d0cc9)))))) (q (q (q (q (q (w 0x320e29a85ef06aa 0x2982642cc810325 0x35c48f4a618c56 0x2efc629883a990f) (w 0x1cc5fc4c538f7e 0x18cc07d832507ba 0x31426184c117ea 0x1dac2f988bd087a)) (q (w 0x106c0a983490686 0x34457082a4864b 0xa961138a770ed6 0xc86193832109dd) (w 0xc845fc803109d9 0x1dac0b481711046 0x106c29485250692 0x32262e588c68643))) (q (q (w 0xc840d2818b105a 0xa945fa80fb00be 0x1e343d3822714ee 0x29dc192826b0e26) (w 0x89c629880909be 0x2efc41d85cf0f7e 0xa9640b87a702a6 0x304a091c1230be5)) (q (w 0x394126432184fa 0x30d441687350316 0x18ac293852b0642 0x1e9c3c687bf044e) (w 0xc86152883f102e 0x20fc1908a611011 0x13e2152c817054a 0x157c4a383218b52)))) (q (q (q (w 0x137e53a84b6864b 0x20fc39a88690f7d 0x2e9c4a548178f4e 0x1dac0df8183048e) (w 0x62c41685290392 0x39457b88670496 0x72639a82a508f2 0x18ea4a5c46f0675)) (q (w 0x7243c64a6181ce 0x32a0e4c8170f7e 0x191a40bc6350c96 0x7f427c41918322) (w 0x3145d9464783ea 0x1bbc09f8734974f 0x2ece09d82a51186 0x13b416e805f1549))) (q (q (w 0x14941f4841f01f6 0x2ecc3fc813b0a52 0x2a960e48809018a 0x162c10d8ba71849) (w 0x20b428b8281050e 0x17242e58c3d107e 0x4ec3c6851b154a 0x72440480c51766)) (q (w 0xecc0358c20954b 0x14945d987f9154a 0x3143c682a50a52 0x20fc1408c66954b) (w 0x20b431786291076 0x149c2d1850b0b4a 0xa9405b87dd0a4a 0x54446145a3873e))))) (q (q (q (q (w 0xec41db87f90dde 0x12dc5e485a3106e 0x3141528aa50966 0x20b420b85088b47) (w 0x20fc0c585c90c3e 0x36402c8a77049a 0x14a40e285270a56 0x208a0e2c7bf0f1a)) (q (w 0x5a40b8816b0b46 0x89c45e81c50472 0x202413e87bf0f4e 0x26c22d1c78d0392) (w 0x23ec41b47dd85ba 0xb7417c850b0ff2 0x172c28485011046 0x60c4168171033a))) (q (q (w 0x89c46d8c1b0472 0x202415285290a4e 0x1e342d187bf0392 0x172c4f845a38f4e) (w 0x149c0c1818b105a 0x144461648c38a52 0x1a940bf88231196 0x14a40df80c501aa)) (q (w 0x1be24f8c78d0f4e 0x2dbc4118171099a 0x20b43df88c313e2 0x20241f4851b1106) (w 0x146e3d3878d0392 0x9ac41d8c3f09d9 0x1a940bf87131046 0x6fc06280d501a6)))) (q (q (q (w 0x97c29485250a56 0x12ba0dfc78d0f4e 0x20dc21e85298762 0x14ac607862f0c02) (w 0x2fe237cc2a50a4a 0x1bc03986290946 0xecc41b86ef0b4a 0x10f4257839f0762)) (q (w 0x1c4c0a383fb01f6 0x6fc37c883b04d6 0x149c28d87f90f7e 0x14941a683490ed6) (w 0x97c15284a7016e 0x20241f487a70b46 0x9f40e240b78392 0x89c3df80d90496))) (q (q (w 0x72440480b70f7e 0x14ac51840b78f4e 0x11b40e488090a4e 0x21c461141bf816e) (w 0x72440482a507d2 0x6fa0e2c0b708da 0x11fc41f8ac90536 0x3bc07687350d16)) (q (w 0x202405b846d038a 0xd341a483430392 0xde42cb40b7854a 0x39c32141bf8706) (w 0x72631189dc838b 0x1034152c37f12d9 0x2ddc2064343890e 0x6a40f781948693))))))) (q (q (q (q (q (q (w 0x1340d2434d834a 0xa3e342828e8a37 0x149630085cd0c19 0x20d2293c5d30be1) (w 0x834155452b8b26 0x188e0e885988b47 0x5ee0d2817b034d 0x9c613881b70d01)) (q (w 0xf4c194468183a2 0x61c44a468b8a1e 0x7453f46ef85d2 0x7401181a88df3) (w 0x148c29085b48e27 0x1cd62878b428a47 0x1dae1bb837f0b25 0x20e2107c20f0ce1))) (q (q (w 0x28623c6c51d133a 0x175419d47a78bae 0x1fe60e981a88f7f 0x1dfc12081d90a81) (w 0x5ac32f480982e2 0x184232fc171044e 0x68a411c5d704a2 0x1344585482d83a2)) (q (w 0x1241bc50b0aea 0xb7c172883b8d3a 0x1600285b4907f 0x19c2461c27b0e01) (w 0x83a4f8c2150422 0x98c634420f8426 0xcec33581949433 0x1c62335c2df05ca)))) (q (q (q (w 0x17e42764a7784f6 0x2a962d685ee94ff 0x224c12f8c4f1391 0x11c28d49c98a8a) (w 0x12402181a48a37 0x2bd228dc51b0822 0x2b262768035806a 0x2bd631286311039)) (q (w 0x2c2e0b582670481 0x1d225a1c22b0c85 0x934125818b0c12 0x1d262ba8c348c13) (w 0x171c2688575182d 0xb9c031831696ef 0x1e7c31687a8974f 0x181c2af80049767))) (q (q (w 0x181e28584e6800b 0x5fa4f9c0df13e5 0x14b46304bbf8aa6 0x181e2688606981f) (w 0x25a428c0b710a1 0x2dc4574097816e 0x156e05b855a915f 0x9ca470c0b711c1)) (q (w 0x2dc4de4273816e 0x3e05b800e937b 0x277a44cc0b71131 0x2dc00949df816e) (w 0x5e05b80168027 0x2aea3f2c0b70fc9 0x2dc5534abb816e 0x2b1e05b8ac6954f))))) (q (q (q (q (w 0x2a4a4dac0b71369 0x2dc0e54a93816e 0x2d6605b8b588397 0x2fea5e1c0b71785) (w 0x2dc5ef4bfb816e 0x2f7e5148838816f 0x304e15780ad0c9d 0x1ddc3b78b770ec5)) (q (w 0x166260bc1630ebe 0x30862c985730422 0x1c2a515c5d31455 0x165a611c14702a6) (w 0x3c3a74c2d93e2 0x7e40fa89c4987b 0x9be31f826e987f 0x313e00780170da5))) (q (q (w 0x1c12629c0170d79 0x319e00780170026 0x31a631586291031 0x30f2645c5d304dd) (w 0xc62646c0170026 0x443694c8f8086 0x1ada648c015001a 0x8e2649c00f002e)) (q (w 0x19dc0ad4c958b5a 0x3c0098c52992f 0x326664a85f298a7 0x186a64dc2e70821) (w 0x39c64d4c9d8aba 0xe441c986149937 0xe5c2504c9f8612 0x62650c9dd121a)))) (q (q (q (w 0x328e00780170026 0x324a652c5d1085d 0x4c6274c938026 0x329e2b18596989f) (w 0xc5a654c5670c1d 0x32ae17384110086 0x1652656c1d70471 0x7d43444caf8ace)) (q (w 0x32c6333869e8d13 0x148a659c3550625 0x944ec4cb5844e 0x4f455b4cb7803a) (w 0x32ee2be85a49973 0x2c3a65ec3570625 0x157c4b14cbf8c5a 0x330e31d8c069983))) (q (q (w 0xd041b284a5097d 0x12963f685fb067a 0x1652662ca35195d 0x63c27c4cc7839e) (w 0x14d461745638ac6 0x11542318016985f 0x332e2d48bae9993 0x183a666c27b0dfd)) (q (w 0xbdc0094ccf83f2 0x114c2308c8c99a3 0x334e16e840c88c3 0x19f266ac5b909d5) (w 0x14fa66bc24d03ea 0x197433a4cd998e2 0xd242574cdb8286 0x33761e684c88693)))))) (q (q (q (q (q (w 0xbae17582e917d9 0x9c266fc4cb0a01 0x338e1288ce183aa 0x197a672c3b30631) (w 0x14b43d8465f82de 0xecc4d04ce78c06 0x6b60d6885099d3 0x160430b4ceb8c32)) (q (w 0x1c3c37d89bd10a2 0x33b62ed827904f6 0x2772677c06b11f5 0x33c62ed8617072e) (w 0xbae4698bbd05d5 0x8842ef89fb1131 0x27ee15589df043a 0x32060c981751901))) (q (q (w 0x3232679cb0b0fb1 0x22943bf4cf58862 0x15dc28148a58482 0x33e62a6885099ef) (w 0x222a67dc1df02fd 0x332a67ec3e719f2 0x184c30885670aca 0x2efc2754ccb8f4e)) (q (w 0x33e42d044eb89ce 0x2efe4da857507ce 0x32822c0c58115b5 0x6b443d89dd0862) (w 0x143c5df49dd8b8e 0x9e4428858095b7 0x16a44a34581937a 0x3c00986ba977f)))) (q (q (q (w 0x2ad45634ca1802e 0xbd617a8cf6956b 0x284a166c2cd11d9 0x2d2a476c5750aee) (w 0x8a46394b4b8aee 0x2c72639c5b10456 0xe9c25b4b1d8a16 0x17ec2df8b48874f)) (q (w 0x33e632f823899ef 0x1fb267fc04b1825 0x311a680c5fb06ca 0x5ac11c4c478ac2) (w 0x341603181a69a07 0x29aa500c0371401 0x42c4464a6b8b96 0xbd628782f49a0f))) (q (q (w 0x2d2a684c3591479 0xabc0364b4b8a1e 0x193e157864e80db 0x2fea676c62519d9) (w 0xac460c4bfb801a 0xad615a883e9833 0x316a41fc51d185d 0x147c6234c2f8a3a)) (q (w 0x19ae173866a988f 0x2eba377c2b10ddd 0x5445fd4baf9486 0xad629082b497f7) (w 0x2fb2158c2b10cd5 0x306a335c3ab00d2 0x114c2524c5b84fa 0x19ac18b4d0b8bba))))) (q (q (q (q (w 0x19b45ed466b8626 0x3436621857297b7 0x30f2687c3b10e29 0x30f624a87e5002e) (w 0x23c0954d118936 0x13445a88b1c811f 0x1ddc2ba899896a3 0xaf24ccc16302ce)) (q (w 0x344e0098017001e 0x229268ac49504b5 0x2ef444a48a582e2 0x65602281949a2f) (w 0x17ea68cc5dd0fd9 0xe45864d1b8bba 0x143416788cb09d6 0x11946494d1d89a2))) (q (q (w 0x11a45b34d1f88ae 0x34862c0887a96cf 0x2262691c0390801 0x21ba10ec2ab043a) (w 0x1bea3f4c5db0fd2 0x8fc25b489988d2 0xd241f189e29a4b 0x16342924d27895e)) (q (w 0x146c32745258a5a 0x34ae0b7834c9a53 0x34b6268850d1195 0x34be2a882d509d9) (w 0x34c622b84651945 0x10ba699c36907f1 0x34d624083e30baa 0x34de13082670ce9)))) (q (q (q (w 0x26dc1f186b30d3d 0xd8416d46b3881e 0x28342e0836e9a73 0x8a411d4d3b8a96) (w 0x34fe50e87209a7b 0x39c126804d0825 0x35061c68508809b 0xada3f0c1710fc1)) (q (w 0xb541a78013002e 0xafc3e44d4385b2 0x26dc1bf8a8a9a8b 0xb22545c413110a) (w 0x7f44294d478d1a 0x2a2e5458885081e 0x5c46a4c16b0005 0x21b26a5c2af044e))) (q (q (w 0xfcc00b4d4d84fa 0x115c2328c8c87e7 0x35461f1840e9a9f 0x33fc2064d538902) (w 0xabc24083e31516 0x205e157881699ff 0x16642cb853918f9 0x14e634f89f10756)) (q (w 0x38e31d80e3136d 0x205c63ec0230471 0x355e00e88169aab 0x296a122c3e50489) (w 0x296e5e484b713ea 0x205c60983e5081d 0x356e08988c89ab3 0xa1c6aec18511b5)))))))) (q (q (q (q (q (q (q (w 0x18ec6ad8a5a9abf 0x89c23b8a8b01ce 0x2252545c0c70192 0x3543a54d61888e) (w 0x26dc29c4d63819e 0x1f126b2c40f07c6 0x24e46a54d6790da 0x17fc0b782450b9a)) (q (w 0x97c13086b708da 0x224445e8631174a 0x1b3c36486b50032 0x25405049398da6) (w 0xa7c50083dd012b 0x2f1c5048d1d137a 0x17741f58d0b0bfe 0x13240d98b350026))) (q (q (w 0x3dc49c80110c62 0x31422e840301f2 0x3de06980d5019e 0x18c443181b31a85) (w 0x26ec1f58b0d08ba 0x1e5207bc0f702a6 0x3dc3d689399a7e 0x18240fa867681ef)) (q (w 0x37c49689f3048a 0x89c352865f07ca 0x75644888bd03aa 0x754304c0e71421) (w 0x190400241d5844e 0x92c4f98189080e 0xa043b08a8d1046 0x2244352816f03aa)))) (q (q (q (w 0x101c0024a11844e 0x175c546824b0c22 0x182432f86410502 0x21a43964005844e) (w 0x1e7c586c81d0f6e 0x31445240f781ee 0x35a612f87c89a3b 0xd3c15d82b71411)) (q (w 0x35ae009800f002e 0x13240d984cf079a 0x18b6316845d111e 0x35be07b8d6d82a6) (w 0x1f824a0c9411191 0x2c3c2fd88110a5a 0x35ce06289d29ae3 0x2fb26bac8a50f92))) (q (q (w 0xb0467f8c050a36 0x9042d9822b004a 0xabc0b888c90f92 0x1f2449d824097db) (w 0x19dc54b493b82e2 0x31c0648640952f 0x35be6b78b0c99ff 0x35bc3cf88a10c59)) (q (w 0xb6c5044d6f81ee 0x35e6072872c9aef 0x34da6bdc86d0e59 0x14b44a84cff99fe) (w 0x34c23486e292a3 0x35f611388c88dc7 0x2dba6bfc52d1891 0x151416785110dc2))))) (q (q (q (q (w 0x5de06481768dc3 0x28f26c0c4570fd9 0xfe26c1c2410456 0x1b3a6c2c45707d6) (w 0x160467e4d87819e 0x36261c585a499fb 0x1e2c3c38ad11129 0x12c417484f507c6)) (q (w 0x104c207818b031e 0x28dc21e852d15ee 0x99c130887b131a 0x13d615785db04be) (w 0x1e040ba86e10f0d 0x1904172878b0cea 0x104c0c5818f04fe 0xabc57b886d0322))) (q (q (w 0x31406380c901ca 0x39427a88bd0472 0x63e1138479027a 0x97c4c6873d0e5d) (w 0x15ec5e8895889eb 0x263437089bd0e52 0x232445e872f018a 0x62c60d827d09ea)) (q (w 0x89c2ed818f0e3e 0x26345f9881e831f 0x13d6415825f19fe 0x22f411c80c91a91) (w 0x61413f84f51192 0x2bdc4368609048a 0x187439884790f12 0x89c2ed818f1056)))) (q (q (q (w 0x1d7437e418f855e 0x1c3c37b847901ca 0x1cfa0c7cb21031e 0x1c7423c80e50eba) (w 0x19fa0c7c18f0ec6 0x2c7c25844f584be 0x2962258c43d0bf2 0xfe43dc852d057e)) (q (w 0x12c625888c510de 0x115c2fc87d70941 0x16ec258461d8c36 0x2144563857b016e) (w 0x12c613c8275137a 0x263451b8d7f0f71 0x11e409e877b0962 0x176c64887230e02))) (q (q (w 0x63e0c787bb1642 0x142428783910609 0x440b181671332 0x176c5a68cfd0963) (w 0x15ee30285c70aea 0x2d42370c18f0806 0x2b462a287d78a16 0x10323aec0e50eb9)) (q (w 0xb943c04b518b5e 0x2f4607284130eba 0xc6267ecd730f61 0x16bc4c44d4980d6) (w 0x1d743bc498987c2 0x100c2bd87a30e42 0x2da6b9c795124e 0x171205bc27910a2)))))) (q (q (q (q (q (w 0x5940b3834f07d6 0x362e1db86ea9aff 0x36363c988690e3d 0x17f26c7c1ef0435) (w 0x11a45b54d9184be 0x2044624881296d7 0x1872624c79f0f0a 0xa5414f8beb0af2)) (q (w 0x231451b8a2108ae 0x18b230ec54515c6 0x187440e89870542 0x35c2150c5450806) (w 0x1ec230ecd750b82 0x14b41ff8987857e 0x97c2ff86030b82 0x187645280c50c3a))) (q (q (w 0x35c611c82270f6d 0x357c448860919fd 0x1f3c6b88d93844e 0x2c7c1894d95902a) (w 0x13b45f582bf0afa 0xb946b881691a5e 0x16fc2ee85110fe2 0x1e7c2a28b0f19ee)) (q (w 0x26f414f827904be 0x2c7e56888130eb6 0x1fc437482e51a91 0x16941cf83bf078e) (w 0x115c2328beb0afa 0xa7c4de8813163e 0x1e143ad854515a2 0xaac62d8812853f)))) (q (q (q (w 0x21a40b4887f163a 0xa7c55a87b71b2a 0x2d9c38587850eb6 0x272214fc79f0a8a) (w 0xffa2bec3ff018a 0x32ea4e4c4ed18c6 0x2c7e13a89bd158e 0x22c2631c4951699)) (q (w 0x28743db48b181ca 0x11945f54cbb8e5a 0x2ce46bb4d7188ae 0x274c3354d7788ba) (w 0x256c49680c50ac2 0x89c0c58609117a 0x20543e787b705ca 0x97c3ad8d211026))) (q (q (w 0xb3c6c249d390f6 0x10944e987f11b2b 0x21bc2a88beb07d6 0x1e1440e8d710f3e) (w 0x89c6bc824c93a7 0x171c409879f0316 0x274c3db878519e2 0x20743ad81ad1032)) (q (w 0x365e0a9885493a7 0x366622e85db1a02 0x366e3c787e11049 0x3c00b82bb1411) (w 0x12543f28d43069e 0x28842a8845d174a 0x288615b83f88fcb 0x33c59a834f0026))))) (q (q (q (q (w 0x132468585c101aa 0x11740a984a510c6 0xd2c0378094894b 0xf7406789df012b) (w 0xfec5008275137a 0x2dac5e38b2f1672 0x17741f58d850bfe 0x132459a876f04b6)) (q (w 0x6ca500c45d02a6 0x342e22e8bc782a6 0x34026ceca1d0e6d 0x176c22e8d970fca) (w 0x1db42ae89c29b3f 0x31c1ff8a3d0b76 0x136445e8191018a 0xef425f4da1899a))) (q (q (w 0x36962dd83fe9b47 0x369e22e8bc70949 0x35da6d4c3c9097d 0x11746808b350b82) (w 0x35de1a782ba9a03 0x293c1608c3b1471 0x13340b88aad1192 0x15ec0c787849b57)) (q (w 0x63c4094dad8806 0x1d126d7c4030af6 0x26cc42381f914a2 0x9451e863b0eda) (w 0x9042d980b10452 0x14b451b825f1192 0x1a9c55684db06b6 0x181447784cd02e2)))) (q (q (q (w 0x2c40c788108163 0x100c2bd8dad1b5e 0x15ec6b9879e8af7 0x211c12388528af7) (w 0x1e4c492895910b6 0x1cf43c284030f02 0x23be50e871e8e8b 0x11a438c49b38f26)) (q (w 0xa142078cff1312 0x2cfc50e886d01ca 0x19e2528c0c51486 0x1bdc40b8b670a5a) (w 0x294439d87291516 0x5c435288c91486 0x279c122804d1366 0x26ce59f82270806))) (q (q (w 0x12bc1d483a10675 0x296c08681151a6a 0x8e401186430c76 0x1341228b3f117a) (w 0x1a043894a8b844e 0x208c1228681902e 0x2cfc23b8d5f1b26 0x26ca69ac2270c12)) (q (w 0x35bc40949b38b16 0x1d163a289b31b5f 0x16cc1f185691b55 0x38a4d9c8470eda) (w 0x10f445280c70192 0x296e09e84b314b6 0x1c0415588f116d5 0x2a2436f81511186))))))) (q (q (q (q (q (q (w 0x162c5b18a5b11e3 0x1f1420189e70e46 0x290c20189e7172e 0x296e3bd87b302e2) (w 0x120419d8b431b55 0x1a9c4d9835b058a 0xdd44098c49155a 0x18746b8881d1ade)) (q (w 0x1f3c40a87850fe2 0x162c2f3874514b6 0x2874397461d8af6 0x187441486a78f72) (w 0x34fc3d6461d8af6 0x18743ca861d0af6 0xea422384b88af7 0x1d16245872c8c3b))) (q (q (w 0x296e56d818f1ae5 0x2c425a1c73f0f26 0x2dae1fd80fb07da 0x2d0c624c8ef0ef5) (w 0x28f421e8ce69687 0x1cea673cbc90966 0x1a940b886e114a2 0x176c5a6873094a3)) (q (w 0x2944236847913ce 0x89c38d88c90c12 0x29460b88a430806 0x21bc12f852d1281) (w 0x25062ed81710bfe 0x2b46738a3d1ad1 0x3144c4840f0a36 0x2f24259843d114a)))) (q (q (q (w 0x1b843e24a3d82e2 0x35cc3d646e194a2 0x15ec5a186e114a3 0x1a9469a88c88dc3) (w 0x11dc53185e7044e 0x30245b54ce782e2 0x3643a3813b16d7 0x22940628989081e)) (q (w 0x4f4391498982e2 0x2742c588f11ad3 0x28f44c4846914ea 0x23c6673830b08ee) (w 0x1e524c4cb431a7e 0x1b844c48b4311e2 0x296c41446e18af6 0x15ec37086a70ebe))) (q (q (w 0x1e7c05888128d4f 0x1d6c2bd8adb0dc3 0x1a9c58688110f0a 0x35ca2bdc6a70f3e) (w 0x2e6a353c7931b5a 0x1e04478cb1f05ca 0x1e2415f82cf1a86 0x177413c8ad11392)) (q (w 0x2c3c44985bf0b82 0x1c7a4c4c73f0a8a 0x296e2598a3d827a 0x1a9c23b8989087a) (w 0x15ec2a28b670dfa 0x350c47887fe8d4f 0x272441982bf059e 0x17042ee827915a2))))) (q (q (q (q (w 0x2c3c44987770b7e 0x63a462c545118a 0x279c23685db169a 0x12cc23c87210806) (w 0x63a478c8c5087a 0x63e2a2888b15a2 0x262638c813d0e75 0x23c44628469031e)) (q (w 0xa0467c418f94a2 0x23161138609048a 0x137a478c747163d 0x2d9c478839f078e) (w 0x2d3c2be8d43118a 0x17742e0854514c6 0x1734308889304be 0x137e0c78477161e))) (q (q (w 0x16943cd89431735 0x27245638511057e 0x9e4568874319ee 0x17042df88930a8a) (w 0x157426f8b0f0bbe 0x11dc58785cd0c1a 0x299432f44df831e 0x91446282390c12)) (q (w 0x313a2beca63044e 0x224e2328457163e 0x224c37d813d0e39 0x2d3c23b825f0afa) (w 0x50436c489388d2 0x5400680110df6 0x15742d28225156a 0x224c4c685cd0c1a)))) (q (q (q (w 0x224e23484770a8a 0x231605381e50055 0x23c63a18b1f1919 0x15742d287431569) (w 0x23c44c685cd0c1a 0x224c23284570a8a 0x10f425984af073e 0x1a9c0c7847709be)) (q (w 0xa7c150418f8af6 0x1dea0c7c18f0af6 0x348437e87891b42 0x1e4c3bc827b10a2) (w 0x14b412f87870e7e 0x79c2ab836906a2 0x270c0628da4853f 0x25043dc8851117a))) (q (q (w 0x1fcc03c80a48543 0x164c2ca83b11372 0x34842ae820b0406 0x1d7c41482a1137a) (w 0x14b412f8d9b0fc2 0x155c1b4837106ca 0x16ec1fc40a583ce 0x1d0c42889c30407)) (q (w 0x254c2ca42a18f5a 0x34843d182a10aba 0x1ea43d087430f5a 0xda4296829f014a) (w 0x1bf2052c1e70aae 0xa8613d829f947a 0x1bfc1b4c13d0e41 0x1ee226fc27b06e3)))))) (q (q (q (q (q (w 0x11dc12f87e10afa 0x6540d1457b969e 0x5b410a8a4f0352 0x298c45887a70cee) (w 0x1a7419d86690e42 0x26f437f81ed13ea 0x1ea43d0874304f6 0x12dc11f8c490af6)) (q (w 0x79c2ab83510a5a 0x29423b8a63169e 0x1c3409e872e814b 0x137c12f87e104f6) (w 0x29629680a50542 0x20a43c98d750f59 0x13fc0cb8304832b 0x65e50685190a02))) (q (q (w 0x324c4a389bd0f12 0x79e201873f0f1e 0x15ec6ba858d1049 0x15ee23b84b704be) (w 0x97c2be8d750f71 0x273c0cb89bc8d4f 0x79c3538c8d0e86 0x11dc5a7860d0aba)) (q (w 0x17042e685dd032a 0x21bc2fd85b70b7e 0x63c12f8403014a 0x2640a8802a814b) (w 0x1b6c1cf819793be 0x1cfc19e88ff096e 0xf0428c84fe83cf 0x277c04c802b0712)))) (q (q (q (w 0x4ec0a086db1127 0x26f43c486fd03ce 0x1e3c4a38b6704f2 0x79e23b833d0e7e) (w 0x9e44de81970db9 0x1d0c1cf83b716ce 0x79c2bd84b70f52 0x65423b860d0aba)) (q (w 0x176c2fb825f0b82 0x16dc2df85cd0bbe 0x1b720cbc33d0fda 0x26f437f81411126) (w 0x1d0c4e78b6704f2 0x79c0cb813b0d4e 0x11dc5a7860d0aba 0x16fc2db825f032a))) (q (q (w 0x176c2ef85cd0b82 0x29419e87ed0bee 0x11b452d40a5831e 0xa4c2c1861b032b) (w 0x277c04c802a832f 0x5041cf86db0133 0x249425984af0276 0x9d413c89bd032e)) (q (w 0x100c39f8d1f0dfa 0x65e2328469087a 0x284c058858118cd 0x2c63ba834f191a) (w 0x26f442885830c35 0x35f43a341e784f2 0x97c0f3875f0e86 0x8a40f68bae8af7))))) (q (q (q (q (w 0x5c446489bd0b62 0x1ddc3f587ad1086 0x97c058857b1052 0x11b423b847508de) (w 0x1d7c6be87428bef 0xac04e89df13da 0x97c2bd839914ea 0xae13c82750276)) (q (w 0x8ac43380c91a51 0x4f412085b3044e 0x1eb438c81711192 0x97c058802b1052) (w 0x1f842d686448057 0x1dd412d8c8d1192 0x146c097864e8163 0x242c1158867004a))) (q (q (w 0x5c446482410b66 0x26f21ccc57d0f92 0x26613c82750132 0x1ea41db86dd0e86) (w 0x2646c5457b873e 0x15ec1cc875f104a 0xe7c0158b4f0162 0x17dc25984af0276)) (q (w 0x115c232819704be 0x63c052843d08d2 0x28f458184b28057 0x2c8443d86fd087a) (w 0x2c60a8821c814b 0x4ec0a086e30df9 0x1cfc05886db11fe 0x1734308827d0f1e)))) (q (q (q (w 0x29449287930bfe 0xa7c259457b8806 0x24942bd843d08d2 0x229214fc403014a) (w 0x17043d6857b99fa 0x180c2ff88290a5a 0xfb41a245f790f6 0x3e416d809b07fa)) (q (w 0x29c039807900de 0x7740f48a750156 0x222c2ab81b90376 0x12bc1cf89890276) (w 0x31c68740f98966 0x146c347864314aa 0xd4c2d78c070676 0x1ec452184db0cf2))) (q (q (w 0x11bc23a81710efe 0x11e4397872103bb 0x100c4f3888b0a5a 0x44c3f0464593f2) (w 0x1cbc39086f70d4a 0x193e445852d0e46 0x1c8c1138d5b0d49 0x193c41487190f5a)) (q (w 0x3e423c86450972 0x17dc2328469087a 0x77425c40f9853e 0x1f843bf81130966) (w 0x23fc05886ea83bb 0x17de23b875f104a 0x1d0c47f80b10db9 0x14b42fb857b0f52)))))))))) (q (q (q (q (q (w 0x184413e85c10c06 0x17de2ff85cd08ee 0x2ff42ab875507f1 0x184413e85f70276) (w 0x17342e0860308ee 0xac07c829f0bfe 0x2ff42ab45f7831e 0x27b469a86a48c8b)) (q (w 0xe640b881a9013e 0x83423b8a63169e 0xedc4fd86dc813f 0x362a1ccc7a90e86) (w 0x27c3af882513f6 0x19142fe85df0732 0x27e09d85e70556 0x5c41a98b170f51))) (q (q (w 0xe6642984db09b2 0xe6441283af162d 0x17f42968557039a 0x278442985cd0b52) (w 0x11dc5318b4f0c22 0xe6413e809e8733 0x119423b84b3095e 0x3e414f85f7087a)) (q (w 0xcaa015c18f0056 0x1e41f0809f99a6 0x248c45e40f9941a 0xa7e486877b0b76) (w 0xfac0e788cd07fd 0x160c2ca8c930432 0xb3c33d829f0aba 0x11041db878113c6)))) (q (q (q (w 0x1df425984b711aa 0x7b439f81ad0f16 0x86643785510a5a 0x8e40638cc717cd) (w 0x89c45e81910aba 0x864236877b0c36 0x1e240cb886f0a5a 0x6b42c086fd0ef2)) (q (w 0x1e3c3c989bd04f6 0x97c26a877d0e7e 0x62c4d3824c832f 0x1ea441787c1044e) (w 0x63c3b788430b02 0x182406486428433 0xa7e1228227117a 0xb3c101c2031219))) (q (q (w 0xa7c3a387b310a2 0x27a42ae82af13c6 0x235425b825f0b2a 0x1104437852d0fd2) (w 0xf8421443998966 0x3144f18cb50fee 0xa7e59f88bd053e 0x1ecc0a88c091609)) (q (w 0x15443f484298dbe 0xa7c085820d10de 0xe7c46a825f0732 0x12cc22084b7076e) (w 0x82c0a888c48733 0x6b42c089df0406 0x1d0c36e8275059e 0x235408583990f36))))) (w 0x154425b83b7073e 0x20390de 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1416251145350842234205020179713939033307627524),(3,1805979735667294212),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,9445872501804373909591),(25,66800826099900788803485832),(26,1351821),(29,7342691439533838475398),(38,423386197420032007),(40,9076843046387410083975),(44,11678310551),(54,2656412220204165152772),(58,936859236700397701),(69,66498484090639526938181777),(71,544753163818933820264635596944),(74,4442283510990026350577335271522436),(75,4422080338314117699579800034803847),(76,5131964675349653623361546652713105),(79,62871559093858648388722770),(82,9408978991658199343144),(88,77380587498733948458254481),(91,9408979023553701060770),(95,119859250946199),(113,982952804159415149939734495236),(120,14362534021),(123,9372085532107075223639),(124,626460531585092781323930288215),(127,2150128559605231334346751075393563),(128,46857153055949163572167315174467977228),(130,102265387180181),(144,9298167939327006572692),(145,4612100383681993433110),(146,1035950524204638342),(164,1013396237888684168),(171,9445872500153832145056),(172,218259904036963),(173,224307217989731),(174,216060880781411),(175,140752589652176),(187,454892702778236933),(188,10773348923201055662084),(189,88255274414892394825711620),(191,11544076420),(192,15302172804),(199,1153060609002831959),(200,56630687752199),(201,10847144907794660253702),(202,1004356049391910941),(203,42540427909027468639131320802789883936),(204,11678310534),(214,1148557008569884834),(217,1153045214430617760),(219,1806001728584532012),(223,62128782958640),(226,123615875086332472095555588),(228,9408979023552627589310),(229,77380587633858430155210914),(234,2576128489248662452534512252690452),(237,563012083211083824),(238,326696994380769061186523018387780777877533),(243,77380661434346624461021346),(251,30239925592079),(253,120960038019220),(257,191585238111952045300034155381514077560459562682941469),(263,14610298719827592028177),(268,633901772937197920671853371433),(269,33853833920188962826453008),(270,633901772789628505770020831377),(280,12483715218),(287,4685909891720273322016),(290,51682885427219),(301,1080983771162443888),(311,32038784983802034472189980),(312,37480611392548597035008028),(313,103915527094429),(327,14462814841979846115358),(335,171378240881411154164271054316500869195100115114991645),(336,1139514616083447841),(338,572025878461669447),(340,141297311711368),(342,80273342496835),(343,67),(344,2150158273491089243907087965470759),(345,125908847091913),(346,30226798351064124178899015),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(355,1459208065542299652),(356,1459221259950268420),(358,9335097462319832735945),(361,118210990080133),(365,1026932878649892996),(373,172881721430969244987477809657993226240004),(374,12027664488512367419398),(375,12027736546106405347334),(376,12027736550504854511622),(378,1085494517682479270),(382,8560329692229227577479),(386,963883583378350214),(387,1035941177416278150),(388,1035945575865442438),(394,896260311211343880),(400,67627347927078),(402,572019281996005414),(410,8892267480221159096456),(413,15053020595190753755202),(415,923326993851793540),(417,572025877991931983),(418,932334193106534532),(420,6612318099878378303702498200322054),(421,986377388634980484),(422,88859811120683203371794438),(423,119860593524899),(436,53329803878429),(439,9335178533710866424028),(440,85768416952353),(448,38387453479846891496267846),(450,7933005284632488460420),(451,572019280922140745),(461,563000534513369133),(467,436900846203306001),(477,2271892347914856037619194541916176),(499,1148557009375518910),(505,75566055071188231870718099),(525,122060220711062),(528,1013428127551529110),(532,4462645157521421040427689637756944),(534,262472305979617089645590052891),(560,1139534415615606836),(584,2555846082366163931527589801771038),(594,633902076238793720267974295758),(600,609139345890729509867723448446),(602,3579091739247529664529),(610,9445746397715199426717),(615,1153060609002791112),(617,15436906723),(623,1139514616083546145),(625,1049450876786745509),(629,9335097462319832662148),(634,103913848496181),(641,1071984270166769830),(643,9408924972109419585698),(653,391858250309730311),(657,7181320242),(658,626464157735029014700755763281),(659,68726724984891),(660,508960090515800137),(661,1080924390957080656),(668,65799361937179488204363274760380432425),(671,13429734148748914294828),(672,13429788193594314162220),(673,307042076661112988414421516332),(683,1080994217999302828),(684,1135039063399170220),(685,633901471333153050184327233708),(689,508963389318815791),(695,13503521126143398363182),(696,13503584177088541343790),(697,13503584176538181550126),(701,633901772789718533778008612905),(702,314465182945278272999891836969),(704,1148557008704086178),(706,1144046262788341966),(707,1080995317645164718),(708,1144046262788145326),(721,1153025970829262897),(754,1144052860663316666),(771,1085497268072390852),(772,391843407506776071),(781,1153061708313116862),(782,436891499951816733),(785,508966136889974829),(790,139104395993248),(794,1751936540138848260),(795,633902378211998707192077582498),(796,1769950938648330244),(797,1787965337157812228),(798,1108007568822427798),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(803,56631426015279),(806,1153054010859290829),(809,84326745359715936150102082),(814,3318049),(815,21103644531929143198848045331077283846),(816,3252517),(819,3252519),(821,153825243944818340661019213899207897399302),(822,1769972931565568044),(823,14352044320389790793794),(824,1783483730447679532),(825,14499618272979467206722),(826,1819512527466643500),(827,1842030525603495980),(828,486444287844851717),(830,38085074311364760144543774),(831,81917643251765),(832,20605184021130399021559871264281214982),(833,3187007),(836,123617351082567947746861086),(837,8892371098750475092164),(839,3252549),(840,3318085),(843,3252551),(844,3318087),(845,14794766178158820032578),(846,14942340130748496445506),(847,14610298737421724516418),(848,68726255394893),(849,68726255132717),(850,454893802491289620),(852,3318097),(853,594282856124500891624589729940),(857,18777495625972224684323762183325532164),(858,80273342496875),(859,80273342496808),(860,1026900988382969956),(861,900800198816596040),(862,1134987379439861884),(868,1143994578694602878),(871,1080944183911415920),(872,963850593599782998),(873,80273342496822),(876,657604719426961424),(880,631425893080145701248558620713),(887,17614360255194815450199064448174727207),(892,22542538678277),(897,609136020754357694537387278470),(898,1035908187637710950),(905,26391030702085),(909,3911173669917072728105),(914,15369650309),(915,80273342496798),(922,9408924972109151125670),(926,463926290647785513),(928,262470492037476336092465086468),(930,1008876141962584151),(932,9445881521099398504638),(933,1008886589873487968),(935,80273342496820),(936,463901001544704022),(938,1153060606586691772),(940,3800484190580187258921),(942,3800452665381587591199),(944,33539064520742),(946,495452590436966473),(947,1035951066980327520),(949,62129655373895),(950,495452590638293065),(952,66496380738436621734060102),(954,1026940575633997924),(959,486444288650321940),(966,138546988802140),(972,8449491581455825870908),(979,69825297080351),(983,1044961022799544452),(984,486444289657053225),(991,123315119627687931564097602),(995,1044961021792911492),(996,454900949786730537),(998,1085494518890438791),(1000,9335065921724982919302),(1001,15369576595),(1002,2150098844208105591415719610859524),(1003,1085497268072390845),(1004,2150098844208105591415721020260358),(1005,140202162643145),(1006,109408320004134),(1007,1085493419378811016),(1008,486444289120182313),(1010,1148557008570163406),(1012,1153061709319733421),(1014,77380587633869427754893516),(1020,490917101146767368),(1028,901257829432690471489281269780),(1035,126112335646474244),(1041,69825297096763),(1046,274744319032999972),(1051,1148550411634647238),(1053,262474119626695511910847709250),(1055,309519165997544756919495245870),(1059,463922444504809545),(1060,463924093772251215),(1061,69827377741886),(1062,572025878461472799),(1063,6383316631413488566420),(1064,140200551743650),(1065,69825297276990),(1066,1148541614803255456),(1067,1148536116574019782),(1068,463909248217432086),(1069,463922444504735766),(1070,572025878662799391),(1071,572025879736934462),(1072,1153061708313116883),(1073,9445872508401713160340),(1074,572008833883758614),(1075,51682885394454),(1076,572004985123282975),(1077,34088551882774),(1078,391847256133115935),(1079,1153061709319864540),(1080,1148539965200285846),(1081,69827377725500),(1082,115462211010693),(1083,1153060609405583580),(1084,60480052568134),(1085,140204712886460),(1086,12950091770787864870978),(1087,10805313566),(1088,1148541614937571488),(1089,1040449725517078678),(1090,572017632124526614),(1091,14765711508),(1092,123709152665801),(1093,1153061709319864508),(1094,10804772892),(1095,9445818456959310438560),(1096,30240126828564),(1098,262470492037476332793191841836),(1099,10000318504),(1100,139103053307932),(1101,9999646748),(1102,16980263069),(1103,132506252288157),(1104,10805313588),(1105,117658549485654),(1107,69825297342526),(1108,9335052421375286984858),(1109,1153045213624926301),(1110,572019281996005438),(1111,9445746390018014355616),(1112,572008835561480223),(1113,118207634505758),(1114,83021986971678),(1115,1040445326731427912),(1116,563017029805056029),(1117,563017030140600349),(1118,32989040254996),(1119,562980193548083220),(1120,112713432014996),(1121,139100904931356),(1123,135254830145686),(1124,454896551270432809),(1125,1044961022799585444),(1127,68725651243059),(1128,105007051849766),(1129,572010484829143110),(1130,508960090515644448),(1131,2271904730338006202848682145497134),(1132,108307264643142),(1133,34088551882790),(1134,9445881522749001547998),(1135,1144032512986611838),(1136,76171182117838041390874820),(1137,454892702644117542),(1138,115461875466333),(1139,508960089106333764),(1140,32989040255012),(1141,563012082606768164),(1142,8892407130847169839230),(1143,69824827285544),(1145,5132058759699407531524040141357188),(1146,1080989263283986486),(1147,633898146676441616215547707565),(1148,122602056810528),(1149,508960089106333704),(1150,30240126844950),(1151,508960090515308561),(1152,563017029805252677),(1153,130300517498972),(1154,563009333827764284),(1155,563012082607030332),(1156,900799097895395409),(1157,69825297104947),(1159,391851654179504150),(1160,1080933737073991735),(1161,47833453846550),(1162,563000534983155732),(1163,83016819294246),(1164,562979093835128852),(1165,572010485164728400),(1166,572025878662783005),(1167,125908846542981),(1168,572025878662856735),(1170,1144031959606616104),(1171,53332690001972),(1172,67623992074260),(1173,508946892819054609),(1174,47832447107091),(1175,436900847075713053),(1176,563017031214735452),(1177,563017031214342189),(1178,423386198426705951),(1179,572025878662799412),(1180,8523538484),(1181,990847447385677865),(1182,8302025743298712887456),(1183,14430011540),(1185,1035937871297044532),(1186,9445818464106941358256),(1187,572024230469492830),(1188,66497856833787026402869393),(1189,1010191112170186332089059213378),(1190,9076811512392852299974),(1191,1040455223679312073),(1192,1031448570488528965),(1193,4058770141607484596265),(1194,1144046262788087982),(1195,314470321470415540720478142508),(1196,463922444504735782),(1197,495452588557656105),(1198,4685981958109665878057),(1199,436899746758762513),(1200,572025877991710751),(1201,67627347927110),(1202,9445746396615486808224),(1203,9445872500153832251552),(1204,563003284634443793),(1205,1153045213624926303),(1206,69827377872990),(1207,9445818456959444705440),(1208,9445818456958974943392),(1209,9445746396066401747101),(1210,1153045210403151953),(1211,563017031214735420),(1212,9076838540034976899143),(1213,115458654150789),(1214,13154549853),(1215,120956212289669),(1216,508946894630821896),(1217,508946894631018513),(1218,3800452665382795665449),(1219,887268506998317097),(1220,1144000075715584033),(1221,283148828649031044570163163281741008912516),(1222,9445872513900143747260),(1223,609136323133309965396133789758),(1224,572025879736934494),(1225,77380661366797577248817318),(1226,8781690634858913120422),(1227,4169401061504159309853),(1228,1085495069048594558),(1229,1013430327111630998),(1230,69827377856604),(1231,8892371100950437871782),(1232,360328106927792145),(1233,9372026932528314458153),(1234,463918595878494230),(1236,572019281995890736),(1237,8560329696077853819015),(1238,1148541614467727510),(1239,572019282331623472),(1240,56631627399206),(1241,172884047701656327421349510412042202685481),(1242,1148550411634221218),(1243,119989355976491107170304004),(1245,139103322128532),(1246,139100905914530),(1247,69825364418612),(1248,9076870068535266418886),(1249,1148557009711120574),(1250,69827377872958),(1251,138546787311639),(1253,563003286043746333),(1254,122407650373614628820762655),(1255,1080990362929848372),(1256,633901773896658357116427010258),(1257,633901773527673928892663201879),(1258,4612194980714644938793),(1259,563009333827960868),(1260,508960089106317320),(1261,2150190453584585897409895756611588),(1262,5192928284427944690305518328578210),(1263,102266460979345),(1264,69825498669118),(1265,123314603042287727034376258),(1266,1130538760830238870),(1267,139652338819167),(1269,563009333559263261),(1270,102266460094480),(1271,88514310144016),(1272,14610330271413866733609),(1273,47832917008403),(1274,572010485097168925),(1275,1144031959606591520),(1278,45633893752854),(1279,75319768064036),(1280,77380587588827383965794416),(1281,463924642386993193),(1282,572017632325591071),(1283,7674777890300112208007),(1284,139103322128580),(1285,1148536116574019785),(1287,1085493418707771593),(1288,21103786607840337021428047131567267860),(1289,1144034165945630846),(1290,1148557009710989502),(1291,130299712094288),(1292,68723436593188),(1293,7584178256),(1294,69824827285535),(1295,563012082607079492),(1296,8117513237424191357060),(1297,16912310332),(1298,572025879736918076),(1299,1153024870512328767),(1300,8389484636),(1301,563003834994483255),(1302,68725651243067),(1303,68725651234845),(1304,9408965508355497582782),(1305,508963389318750249),(1306,69827176046639),(1307,140204713017532),(1308,307042983687519092713074475052),(1309,127008492937417),(1310,53328998572061),(1311,9408979023553701462238),(1312,9408979020803647135934),(1313,7181475876),(1314,247725470584791078),(1315,563012082606833700),(1316,68725651152941),(1317,9445696852070775922783),(1318,56631425687559),(1319,59380540940324),(1321,463924644199129120),(1322,1459210814321369092),(1323,77380661380308928101482672),(1324,59380540940356),(1326,141295566585910),(1327,55531578957860),(1328,119989097627488584571437060),(1329,8523702366),(1331,141295700902000),(1332,9445881516150925017278),(1333,1071983720276877513),(1334,9408924972110828986569),(1335,120960709066900),(1336,1153060609606778989),(1337,572024229395554336),(1338,85771571437601),(1339,1144053406257627164),(1340,436892599463755784),(1341,108312969494662),(1342,436889300592893960),(1343,76473007717346079250292900),(1344,1080973868241920017),(1345,127008023060630),(1346,122604070346814),(1347,118203875909655),(1348,97314295693328),(1349,21103644608692307147599857193922764829),(1350,69826370846779),(1351,9445881522748665594029),(1352,995374690807808016),(1353,65894390187793823386845316),(1354,2271899778577775274351287710793772),(1355,277332120402588641210264829996),(1356,68725651497020),(1357,77078097884011393944461478),(1358,981902380337037398),(1359,436900846203641888),(1360,9408947493957323702462),(1361,936861435925414024),(1362,68726725247027),(1363,9408947495606255190178),(1364,16846127300),(1365,454903699236519941),(1366,463926291520200745),(1367,981897982155816976),(1368,62127776063527),(1369,1026936177184374916),(1370,77380587593330981109899426),(1371,572010485164277791),(1372,563003286043754525),(1373,8412697197792869286036),(1374,122408425186410819356295234),(1375,436891499952111624),(1376,609139345669368572183893950536),(1377,906210194089666827543604756526),(1378,8855446076609772716231),(1379,132503634845858),(1380,1062975421309026445),(1381,121504558719084),(1382,9076838533990616055943),(1383,170161456337575601869779096912309474443270),(1385,1040453574143320214),(1386,8560293666731079549064),(1387,1044949476249747589),(1388,508966138030718993),(1390,633902378359595187678180262094),(1391,4685981960860659916841),(1392,8523395679379461947524),(1393,1153061709319905485),(1394,906210194015744717419274641447),(1395,572019281391935567),(1396,1108007568553951303),(1397,1067478469435760772),(1398,463914747386470468),(1399,12027664488512367419431),(1400,463901001544548359),(1401,56631426162767),(1402,141304223744096),(1403,423386197419933718),(1404,436893149621911583),(1405,140202431144134),(1406,77078097884011393944461510),(1407,68725651431484),(1408,1076486768202145926),(1411,9445746397715132653728),(1412,572019282331623504),(1413,238715522013962260),(1415,9445872513900143747292),(1416,7785431311700773118084),(1417,74357424376962982666748038),(1418,1134976931394469928),(1420,436899747228942367),(1421,572025879736918108),(1422,1085497268072390820),(1423,633901773564598933446817456290),(1424,17114833053),(1425,131403518713964),(1426,572024230469419087),(1427,307042983687519092713074475045),(1428,563012082741321796),(1429,14765711556),(1430,69825498701864),(1431,125908847050953),(1432,9445818456959444656288),(1433,2515298598550835422096582739853378),(1434,140754468610253),(1435,936859236700815493),(1436,14765670533),(1437,589329584920792348176835461254),(1438,1080985420429500528),(1439,5839020087),(1440,9445818456959444811977),(1442,140752589668560),(1443,2576128490155799620174094440783916),(1444,1062977070778040492),(1445,9076883578784056991945),(1446,9445881521099398504670),(1447,69825498636355),(1448,54432134520902),(1449,1013431976714305617),(1450,8302025743298712903840),(1451,328789163828887569),(1452,1013429776953188487),(1453,9445881514501254799550),(1454,423386197889835030),(1455,563017029805056045),(1456,1040449725517054102),(1457,436900845800644625),(1458,8449514099453962723388),(1460,1008928926910300366),(1461,8117472705028484677780),(1462,1108007568822427783),(1463,125908175888532),(1464,1139548160517439645),(1465,122060220211335),(1466,105007051849750),(1467,1148550411634647206),(1468,1108003719927685270),(1469,628947897160025246942979834006),(1470,14094540948),(1471,1148544913002610895),(1472,131398552535110),(1473,1153045214564450461),(1474,123708817047700),(1475,135254830145734),(1476,1108007568553951367),(1477,1080994217999245484),(1478,122060220784775),(1479,4612240016713468903485),(1480,69826572509251),(1481,1108003719927357575),(1482,7933032307332180639879),(1483,6308945987),(1484,1153045214429700177),(1486,81917643235378),(1487,139102650998985),(1488,16980304029),(1489,1153060607928795284),(1490,139103322226908),(1491,391853304319385607),(1492,8302034753246612496544),(1493,132506252443856),(1494,125908846977172),(1495,2292162378722577750530310229311524),(1496,125907571474579),(1497,1157564199972110388),(1498,1153061706366836926),(1499,121502545084448),(1500,127008023060627),(1501,563012082607030308),(1502,69826371084375),(1503,572019281996046430),(1504,2576128491667288936085707345477676),(1505,1013429776952729733),(1506,125908511432852),(1507,140752589652175),(1508,53332622811168),(1509,1139548159443050557),(1510,17614238560735380151456110419145769004),(1511,490936345016475718),(1512,7379161551928325234719),(1513,572025879535558743),(1514,671105070465261620),(1515,12876304794493026664514),(1516,589329584920792349826102902918),(1517,2150187981331801415933833607741446),(1518,2515281262251981717995589676318748),(1519,16912310364),(1520,1144037465621504206),(1521,423386199231815687),(1522,1026938368556441637),(1523,2028404386586195586886435954900998),(1524,508967237542551600),(1525,1008926177124515936),(1526,1416249784221415149939042254214300699915001886),(1527,9445588753034396278929),(1528,495452587550883862),(1529,454892702778335252),(1530,999917325514866823),(1531,262472305979671133941301526556),(1532,549710364806472495737670254724),(1533,837764648178663557),(1535,1143983578611597332),(1536,1143983031003349012),(1537,572024230469533775),(1538,572004986935435337),(1539,119687567288493311217205314),(1540,14765596805),(1541,990906280721301637),(1542,69217054412140212074381445),(1543,1031448572636012581),(1544,9076870067985174806567),(1545,1992383480595245744132),(1546,81917307691044),(1547,734156016010969188),(1548,262474119257666047147497807878),(1549,463904850171043881),(1550,549493036447842323),(1551,60150036978055297937506438),(1552,906210194089666827543739220009),(1553,10805313564),(1554,463901001410486280),(1555,1062975421307985957),(1556,328789163828871185),(1557,572008833883758630),(1558,119687825601463185150787625),(1559,279807395833728110513388732462),(1560,463901001746030614),(1561,571987391796207638),(1562,9445881521099197178046),(1563,139103322169540),(1564,139103322169477),(1565,55531914371117),(1566,9408852910117402279988),(1567,69827377356839),(1568,4685936917165052977193),(1569,1652879341253935148),(1570,90713736257586),(1571,279808000370424893023302664236),(1572,8523538472),(1573,69827377856572),(1574,21104030009139818081447655068085469228),(1575,119860593524790),(1576,4058747620857078947877),(1577,1135026966690889852),(1578,495452590168531017),(1579,4685981954812607651913),(1580,454917443333464069),(1581,860244157368016937),(1582,9932873797),(1583,1035941177416278159),(1584,1062975421309026341),(1585,77380661420846272550281435),(1586,563003286044237904),(1587,1035947774888738918),(1588,141304357847136),(1589,83019436843090),(1590,572024229798355023),(1591,572013783632502857),(1592,1643872141999194156),(1593,2150190454793806905467598824349700),(1594,17613609726801645310645872814238875652),(1595,68726725271643),(1596,68726724976693),(1597,20771378196846996932004104412875571244),(1598,270245118055981061),(1599,119989097659022580941733892),(1600,17614340000011127101951973209923690502),(1601,563017031214809165),(1602,262474118076930293647676858374),(1603,125908846616709),(1604,127008492937366),(1605,309522188201282710365987504156),(1606,119860593524788),(1607,360328107061862407),(1608,1335350),(1609,119860593524776),(1610,67623992074276),(1611,32040297805993102333558828),(1612,563000534983155748),(1613,391858252457369607),(1614,1153061707239112815),(1615,633902378359595182179548192902),(1616,981897982156275784),(1617,981897982155915292),(1618,4612109407376003186714),(1619,508963388110798895),(1620,572024230469156911),(1621,391858252457476103),(1622,490925348289396781),(1623,572019282331172911),(1624,10884056434532395089986),(1625,418877101442646084),(1627,508960089105932293),(1628,572010485164269597),(1629,123153825923159),(1630,490934695480574020),(1631,9335178533710396661980),(1632,572024780225306694),(1633,2150175607069896720337864199553028),(1634,572024230469533743),(1636,1013431426018943123),(1637,21103786607844569294944976898525265951),(1638,139100904914972),(1639,572024227046481959),(1640,981896882443313287),(1642,1112516666678870180),(1643,2555846072391271383468504592400406),(1644,277331515939669825596911108140),(1645,262460819450183661710485979152),(1646,9445818456959310471328),(1647,9076870068535265902691),(1648,37480611392548597034950684),(1649,37480611401557445557133340),(1650,436889300727111688),(1652,436889300593090577),(1653,633902378470293669817414828194),(1654,9408979023550210687004),(1655,4169401049959085973521),(1656,9445881522749001294014),(1657,2150098844208105591414070947512326),(1658,1004424226764587060),(1661,12684927108),(1663,262463237855265752723526688774),(1664,77380587588826834210005192),(1665,270245118056177705),(1666,328789163828887559),(1667,10805813278),(1668,3431418694817707868166),(1669,140754468741327),(1670,311994441502579288907440308268),(1672,1148541615004549172),(1673,124809201172684),(1674,77077876451020516003250288),(1675,21103725760611526509206193100902744108),(1676,77380587588826833874542796),(1677,1153060608667255003),(1678,77380587498711402630520873),(1679,139103053660200),(1680,1148557008704340130),(1681,120959433744517),(1682,4685909895568966672416),(1683,4549795767484207653078654483685065601673871366),(1685,727939572700690847966047551493),(1686,127008962584740),(1687,1139536614974398628),(1688,1139532215585308700),(1689,130306893562061),(1690,172884047579947010286510065418808093605909),(1691,14905446626656480772125),(1692,1026935627428962436),(1693,9335137992517053161673),(1694,32989308690452),(1695,69824827285556),(1696,74357461319990176701268134),(1697,125908712800453),(1698,887264655956156457),(1699,1747451636101980164),(1700,360328107062009873),(1701,17614035657403322253988199937570127876),(1702,860235361274994719),(1703,139103053660212),(1704,51683154124822),(1705,69825095983126),(1706,18135842874286626773811206),(1707,126112335646498822),(1708,232759023514611593209610027012),(1710,279253417023889449),(1711,571987392802971689),(1712,17614238568165740544017971682778382365),(1713,123155302629472),(1714,1416251145350720539751025711291582032141008900),(1715,9371513490830417895455),(1716,53329938096157),(1717,1139534415414280396),(1718,16980517089),(1719,1144053409075953751),(1720,1139533865859792992),(1723,65894242622850078675615876),(1724,1008859098928046103),(1725,8264573738419023700021),(1726,454896551404675113),(1727,1126035160598937763),(1728,77380587633869427754885324),(1729,188188649182051792399852929030),(1730,16980336836),(1731,1080945833178857584),(1732,77380144857966263838302384),(1734,1143962137799335976),(1735,33853833920188962692194320),(1736,1153060609606910013),(1737,21103644583925042921843188816297623581),(1738,139103590637769),(1739,140202833838288),(1740,9445881522748598812897),(1742,1080933737074188343),(1743,9445881522748598788302),(1745,9445746397716005118153),(1747,77380624540868374056149206),(1748,9445746397716005101769),(1751,9372085523302325157975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e4304816f102d 0x97c1228227117a 0x80e10188c3199a 0x1eb4220829f0f89) (w 0x2354101827b0e32 0x80e12f84b3096e 0x157430d871d0359 0x6d4080420b8b26)) (q (w 0x192432a89e30102 0x5ac31a80070c86 0x8e430480c9018e 0xedc1d78227117a) (w 0x82c25487230103 0xabc23c846f04be 0x102c5f8410188da 0x62c30d855d12b6))) (q (q (w 0x14b40808926836b 0x40620189e710de 0x18240c5892d102d 0x171c387420b844e) (w 0x82a1ccc27b19da 0x82e0c588bd0df2 0x333412f83991186 0x864101810114ee)) (q (w 0x4060c7802b032e 0x204101c20b0731 0x11bc25c825f167e 0x313a040c4b308f2) (w 0x3232105c74703ce 0x82c040874303ce 0x12cc4f384b308da 0x10f422b84650806)))) (q (q (q (w 0x63c0cb82190202 0x40615080818056 0x176460d86470ce9 0xf8c2178d270b52) (w 0x12bc1d8829f0672 0x5ac45e810d022a 0x18e434a86430c82 0x8e40b78b3f048a)) (q (w 0x80a0cbc2270c12 0x316c30d429f84be 0x16642ae81f30ae6 0x11d425586cb0b26) (w 0x31c0cb864108da 0x5bc30488bd167e 0x205a0cbc2270472 0x65c10142a1848a))) (q (q (w 0x65e437852d04be 0x219c3ec804b0819 0x2c2c28f81f30b66 0x4542c985990476) (w 0x10a2101cb97095a 0x12bc1cf83b113da 0x14b43f481410406 0x9ec12f88c310de)) (q (w 0x11e4391439984ea 0x15440cb83990853 0x26220cbc4df10de 0x1b5a0cbc19704f6) (w 0xe665b4871d0132 0x350c00b82bd14fd 0x119422b8013001e 0x1d4c16784ec895b))))) (q (q (q (q (w 0xec41cc81e702ce 0x17e42328469073e 0x1c740f34583895a 0x12b42c184af08da) (w 0x8e40a0813d02d2 0x97c2018227053e 0xe620f3c43d0276 0x82c23684af073e)) (q (w 0x4ec2018141027a 0x119422b8469087a 0x137c01581e71186 0xac0cb84691312) (w 0x20608082190102 0x1cda052c0a50f25 0x1e41954101827a 0x1ca41c882cf032f))) (q (q (w 0x5042018b690dae 0x11b4257839f027a 0x11b425783b1087a 0x2c8c30d41e7887a) (w 0x79c38e81ad0556 0x17fc445852d027a 0x1bda0f3c13b0bb6 0x166438784ab0eba)) (q (w 0xaac678820d0b8e 0x34c444c81ad0e02 0x11a4445852d03ce 0x79e09d85db0bfe) (w 0x1f0423c875d105d 0x100c3b7873713ba 0x204015818f014a 0x6b40da87308417)))) (q (q (q (w 0x100c391871d13ba 0x10f4259847908da 0x20405285db0bfe 0x79c10541b58056) (w 0x6d40158081014a 0x79e55485fe836b 0x12cc3ff843d059e 0x1bd2105c47911aa)) (q (w 0x86642189a315b2 0x82e421820b0e75 0x86410e827d1acd 0x1ddc301852d0e76) (w 0x8742348988843b 0x6d410587ad0276 0xac0c78081014a 0x16cc5f1863a8103))) (q (q (w 0x2c2c11c80c9018e 0x7b434f889502d6 0x1dbc38a89bd13ea 0x2f245a7827b04be) (w 0x11403640a588ee 0x6a40d180c9018e 0x22540b582151616 0x2f245318b4f13ea)) (q (w 0x23543d384b7047e 0x328a0dac47711fe 0xb3c07c81510132 0x1b545ee8707084a) (w 0x179c4de81ed036a 0x12cc5318b4f04f6 0x12dc11f839f1792 0x26623b88ff11aa)))))) (q (q (q (q (q (w 0x6d43b1828b1159 0x58437d87531a5a 0x1e9c05288d50132 0x12dc11f8a6304f6) (w 0x95c146409988ee 0x1c8a052c8ad128e 0x97c23b8b4f0afa 0xc943448946836b)) (q (w 0x6d20f6c33b115a 0x22c43ca40998132 0x11dc04c81b58e42 0x4f446140999892) (w 0x150c2d68b248417 0x80c2208b0b0476 0x2d3c23b8447022a 0x15f410587228407))) (q (q (w 0x82e12f8477169e 0x137a10ec5cd14e1 0x20404c8c490416 0x31aa04cc18f0056) (w 0x16ac423420b87c2 0x2cbc5404257928e 0x184413e80b10de2 0x10f42ff85c10b9a)) (q (w 0x11dc3b784b3096e 0x63c01580810132 0x284411b8d34853f 0x11dc5318b4f0afa) (w 0x1d4c05886e48733 0x9f42ff85c1165e 0x10f42ff85cd0c22 0xa7c46a84b311fe)))) (q (q (q (w 0x26404084770056 0x75432f8d348163 0x89c02682451046 0x1cda14fc4770afa) (w 0x12ae23b87c11162 0x11dc3bd88b10e3d 0x137e1068a26895b 0x14b42e685990c22)) (q (w 0x315c21e86030bfe 0x1c022bec4770762 0xb3c0f384691ad2 0xe642be85838f66) (w 0x12b609d85e7095a 0x11dc2c188b10e41 0x12b609d84ad0afa 0x12aa2bec18b0649))) (q (q (w 0x204015818f095a 0x324a015c0b10132 0x361435b832b05ee 0x1f4c604807901f2) (w 0x1e0421e839f059e 0x20646a84b3096e 0x1b8204cc1b70d0d 0x20443c2875b0b02)) (q (w 0xac40e89d30056 0x8744d740b1831e 0x32ec058421d928e 0x63432140b18056) (w 0x2c2c0d180c70192 0xd5c19d854302d6 0x157c4d78bbd0b2e 0x1cb46a68cf08957))))) (q (q (q (q (w 0x293c40985c70f6e 0x274c296881102e2 0x35c4445818f0f0a 0x2c440e85db0bfe) (w 0xac3cf44ad8056 0x15ec3cf44ad895a 0x180c2ff852d0b82 0xac40880b10f0a)) (q (w 0x944ed8dae8af7 0x90429982290456 0x1f3c3f088c90f92 0x14ce0b888e3102a) (w 0x13340c38bbd175d 0x14cc1308daf0abe 0xdd430287cf11c6 0x8a468b453382e2))) (q (q (w 0x1f8446485310b1e 0x1eda2c1c2150422 0x5c429985831b26 0x1e7c1ba88150f9e) (w 0x1e14408857b1ae2 0xac256818f1032 0x204c3a289468a67 0x20642ff85cd1ade)) (q (w 0x1814058818f0056 0xac6b7457b895a 0x1eda2c1c4ad0c0a 0x1ba40a882ab18b6) (w 0x204c255820d042e 0x15ec6b883750b06 0x1e1440a87cf0bce 0x2c40c7802b1032)))) (q (q (q (w 0x14cc3cf84d5095a 0x11a42bd40b18056 0xae01580b10e16 0xac3128d8d0ef5) (w 0x2272058c779094e 0x51c3558b710b82 0x12b613d846901a6 0x31c06480e317d9)) (q (w 0x1a7c4048a8b1366 0x12dc11f869d0d82 0x14ce4fa84771792 0x38e4db80dd01c5) (w 0x1f242bdc0c914a9 0x2f5c22745839012 0x129c317802a889f 0xabc29985828b1f))) (q (q (w 0x1a3c3d488090236 0x8fc34e869f0d82 0x179c41a882514ce 0x90211fc441055e) (w 0x14ce0b887c90af6 0x46c2bdc6a50f89 0x1a7c34787ad0a66 0x2daa2c1c2af107a)) (q (w 0x1dfa105c3fb0416 0x14cc12f811b0a4a 0x298c34f868f036a 0x189421e82af0b06) (w 0x6d41cc87b88237 0x23541d2811b1052 0xac2f38625047e 0x11045e480b1094e))))))) (q (q (q (q (q (q (w 0x46e2c784b70966 0x46c09e858f0e6d 0x46408a8240836b 0x23246c187c8847f) (w 0x10bc329452582e2 0x16cc115886701d2 0x43c5f986a50b5a 0x6a402285250226)) (q (w 0xebc1d8859111c6 0x290c11f84af03ba 0x4f408582af02e2 0x2c408d81b506d2) (w 0x46c09e872f0b1e 0x43e31289e681d3 0xac07481138806 0xe6438040e9894e))) (q (q (w 0x189438c85e70237 0xac25687150dfe 0x3a42c780b1094e 0x2e5c12281c481d3) (w 0x6d4433804c836b 0x6d61228b970c86 0x7161d78447095d 0x2920eeca631079)) (q (w 0x29619288ad03ea 0x3a447f80810db5 0x1e3c2018625124a 0x206253802b0c5e) (w 0x34dc31d8c7d19e5 0x61c02485b307ca 0x8fe4ac884710b6 0x111e30681fd0add)))) (q (q (q (w 0x1cda256c5ab10a6 0xc3c1a6816f01c6 0x8fc256840d05ce 0x179c53382af053e) (w 0x27a11fc7a9106a 0xfe436783e100e2 0x1fec1678c090fa6 0x1a7433286c5047e)) (q (w 0x20d469286730d3e 0x10f415785e714ce 0x12dc1cf84b30882 0x1b24668832a813f) (w 0x1f4c03c80f91b0a 0x1ffc37a82cf1812 0x1c4c0ec811c81f3 0x19d410a807f135e))) (q (q (w 0x175c06e813505d6 0x29444281870b56 0x15f419288ad128e 0x1a6c343869d0abe) (w 0x12cc22084b7074a 0x103c0258c1880ff 0xe643d940dd881a 0x235408ec5e70f36)) (q (w 0x1fc06e83e1165e 0xe9431281dd01f2 0xe7c04f88d5076e 0x12cc25b843d0882) (w 0x1a4164407f855e 0x27e1d888fb0626 0x30842b981ab0a85 0x1a34362809f05ca))))) (q (q (q (q (w 0x2ccc28f866f0ce6 0x44c03f409f8762 0x6ae286833280ff 0x3e204fc2af013d) (w 0x299c46a83b70c4a 0x3e61cf843d0bce 0x3e41d88d9d14b9 0x3a42c784b70966)) (q (w 0x8fe2f384a70056 0xbae069814716d5 0x36438a876f0ff6 0x1434069870e8733) (w 0xb3c1948401095b 0x8fc1cc8947023a 0x1754206840f05ba 0x298c6928bdd07c6))) (q (q (w 0x12dc21e839f01f2 0x1fc2f38b970966 0xac07480810b1e 0x129c0158113094e) (w 0x2060898bc880ff 0x1fa07cc0d30801 0x1fe253802b0102 0x2972040c62f0201)) (q (w 0x179c53387a9053e 0x18940ee862f055e 0x10342d98bfe8203 0x46408a809f05be) (w 0xec425781c50882 0x1a44db86c68227 0xafc1ae89d91842 0xf8c20483ff013e)))) (q (q (q (w 0x1dc417282df07c2 0x8fe1d884af087a 0x50c2da815d0cb1 0x2743e280e5044e) (w 0x14b461381a8853f 0x1bd410c806b1342 0x6d460942199346 0x684034823d01c6)) (q (w 0x16644ec86cd0d8e 0x27c29683591842 0x16b42e6842b0c02 0x8fc2078219053e) (w 0xb9c172883309a2 0x34c3b887ad05be 0x179c089871904f6 0x12bc21e82af09aa))) (q (q (w 0x8545a3409f8762 0x276401381a9069a 0xf94429864300d2 0x1a74334833b04ae) (w 0x1c8408c82028227 0xec425785e7027a 0x1e9c32d8142836b 0x1a42048d650c76)) (q (w 0x2e9c4ec89830626 0xf8c1f2844f06b2 0x69a101c3b1055e 0x18e43368069042a) (w 0x196449581428433 0x91412382810432 0x16d210cc12f055e 0x574341828d04aa)))))) (q (q (q (q (q (w 0x4bc0a186590cae 0x13bc268851682bb 0xafc296816909da 0x1ac4d085990352) (w 0x30aa11fc30b042e 0x38c29c42558432 0x904390429f8f4e 0x304c32c866d1046)) (q (w 0x1a412a829f0286 0x159c10a81a1033e 0xd642c9859913b2 0xb9c157844f06ba) (w 0xe1c101840f081a 0x18940ee83b1095e 0x8640ae42558bce 0x17544f08bbd03fa))) (q (q (w 0x103c173823f04aa 0x95c0da8203081a 0xec4257809f070e 0x13542f381dd0202) (w 0x1894058807f01d2 0x279c253802b0c5e 0x129c01584030c4a 0x2c631a868c813f)) (q (w 0x82a080c62f0f1d 0x1c540aec46901a6 0x18bc3fd876f0102 0x179c53384770276) (w 0x27c03f84a70056 0x28f40ae86fc8103 0x1cfc3c08625124a 0x4ec253802b0806)))) (q (q (q (w 0x6d6312873a82bb 0x8ea101c13d0e51 0x7f406287211a6e 0x214c30683fd0d3a) (w 0x16ac1f083e315ce 0xb3c0e282af0b66 0x21245de81ec8417 0x1cc20f6c55f0afa)) (q (w 0x302459787c70a1a 0x1b5a10cc2cf027a 0x10f4257839f032e 0x103416e81ed0432) (w 0x6d410182cf0416 0x20415781dd038a 0x1894074809f02ba 0x4f40a084a70056))) (q (q (w 0xac201810f00fe 0x11a407c410f894e 0x5063ff8719059e 0x1004069811b1135) (w 0x16ac4a3411b859e 0x143416e870f11a6 0x1e41e083330656 0x46c2348a911a62)) (q (w 0x1f1a08dc2cf0bce 0x30245978401095a 0x12bc2cb843d0abe 0xb3c08d83b7042e) (w 0x1fc0ae8081023a 0xac312810f0282 0x11dc074809f094e 0xac312810f0282))))) (q (q (q (q (w 0x1fe04f80e9094e 0x20608c81151179 0x22f204fc0d51b0d 0xb7c35940e99aaa) (w 0x45665b8816821f 0x14aa08cc0df14c1 0xb2208dc51d0a3e 0x47618c83130042)) (q (w 0x50608e868f180d 0x3a20aec5bf0a11 0x22c441940e9844e 0xaea0dac7bb0e62) (w 0x35b40c741c5801e 0x117469d418f8c5e 0x2bd43a2825683db 0x206403f87f10056))) (q (q (w 0x80e0c7807f1026 0x100c105cd991b4d 0x282210cc203031e 0xc4c42382bf07c2) (w 0x1324261839f08da 0x956172845d02a6 0x346a14fcd0b0fc9 0x2cd42c98ca10a5a)) (q (w 0x54c5e384c9073e 0x9543ff87fb0abe 0x26212ac29f08ba 0x2940c385d7042a) (w 0x2661928947043a 0x54c261846d0369 0x86412a829f08ba 0x80c3188203031e)))) (q (q (q (w 0x6d606a87c6814b 0x11744318d1d0f45 0x36542524203903e 0x2f1c4b38d9f1926) (w 0x100c22e863102a6 0x29403f8785031e 0x2bd42af87668433 0x63c03f802b1032)) (q (w 0x2bca12ac07f1022 0x12ac2cb8487177e 0xe7c04b434d8abe 0x14b42a885530b26) (w 0x1ba4679825f0c02 0xd3410682170422 0x20543e785e70abe 0x2bd4020870b09aa))) (q (q (w 0x1e7c06285c100e2 0x2eb459780f90e96 0x36143e9807f1812 0xe540544097859e) (w 0x1e40a883c10656 0xd3410682170dd2 0x1f3c2f38af50f3e 0x35c4385807f102a)) (q (w 0x1354167809708d2 0xac10c80a504aa 0x25e03f818f1032 0x100c054c6310415) (w 0x165a105c18f012e 0x8762af821d1732 0x9563188d0b1401 0x8721a6cbc71425)))))))) (q (q (q (q (q (q (q (w 0x90411d85b118a2 0xd5408f43998abe 0x2642eb86ef026a 0x251c456840d081e) (w 0x4ec0ee857d064a 0xe7c25f84c908da 0x8542af8bbd0b26 0xd341cc8ccd043a)) (q (w 0x97c2968551053e 0xb3c6c281e70bf6 0x31459783e10b82 0x18c412a845d175a) (w 0x63c10c80970416 0x18c41014097814a 0x25c409818f0f12 0x2f1c633409980fe))) (q (q (w 0x361431885fb0aa2 0x26459785c1059e 0x1fc04b881308ba 0x27f44d24097814a) (w 0x2965c887e28133 0x25a08fc49b1a29 0x1fc015862f01ee 0x104a015c02b0c4a)) (q (w 0x35b405440f7821e 0x2bda054c02b0806 0x2b440b410f8306 0x35bc312829e815b) (w 0xac054809700fe 0x2fcc67f88c88057 0x25e4538cca80ff 0x2a62eb82810c21)))) (q (q (q (w 0x290a09ac4990831 0x231a0c7c82102e2 0xec408d41e78932 0x82e3fb8203906a) (w 0xada10cc5771381 0x61463a421d95ae 0x1a7c221881684ab 0x96214fc2af0c76)) (q (w 0x352c11c40fd81fa 0x6d41fc4325844e 0x1f7c3fe41b58802 0x2d421a6c81b104e) (w 0x6621aacaf306f2 0xe6628084ff00ba 0x26ec21d825d0209 0x17fc22985dd07d6))) (q (q (w 0x41622984c30bba 0x5960b281670b89 0x9762a682790c05 0x1d5a082c4930209) (w 0x125c6d142798056 0x13a40f08b488857 0x113e24b8b0683c3 0x319c15b8a930d15)) (q (w 0x4c00b800f04b6 0xe24009830688a7 0xd3c15b8c36894b 0xf3c5e18013002e) (w 0x18b459a83dc8957 0x130c0d984930956 0x54c318845d02be 0x4d62e4813482bf))))) (q (q (q (q (w 0x113c08289671ad5 0x57e318815302be 0x19f2255c5b713c9 0x14bc5f344ad84da) (w 0x12640e444ff8a6e 0x1e43cd41c98b92 0x1745bb452b8dba 0x116c1fc405d906e)) (q (w 0x340a2a1cd430a67 0xa846ac454d84d2 0x15de21f833a8aa7 0x160e15c82bb0831) (w 0x163e2fa8c8b0bdd 0x20fa11fc3b5047d 0x28bc2f985918ba2 0x174c2c845d98892))) (q (q (w 0x170c63082408b23 0x14b45d68b2f018a 0xb3c2f985f1087a 0x58c0b385048bbf) (w 0x17de3ab85cb05f2 0x17e624f849d1919 0x2ee41948b930439 0x1e7210ec2f90b96)) (q (w 0x39439045fd8056 0x18e622a834e8c07 0x19160b381631329 0x19262ed83e902c9) (w 0x18e2327c5451639 0xd64659463988c6 0x123e43e848e8ca7 0x191232ac5e11afd)))) (q (q (q (w 0x10f42fa464585f2 0x117c095465b8802 0x59c0b084e88ccb 0xafc26b865a8cd3) (w 0x19ee5798aec8cb7 0xd3a341c5c90c91 0x127c1a7468987de 0x18844c6468b893a)) (q (w 0x151427646a78bb6 0x2ea2355c16702c2 0xdf444a46b388c6 0x1b8e48c80188dc3) (w 0x1b8a372c26b0031 0x3400a80c501a6 0x1d4435b46e38022 0x1bae008800d002a))) (q (q (w 0x1bbe113875701ca 0x2f1435c873d0e7d 0x4400680150ea6 0x107c24f83068e8b) (w 0xc2c37580d910e2 0x19243b986e30e8a 0xfa411384f10b92 0x1cfa324c0110dde)) (q (w 0x19243bb82891836 0x1b8e41f85928c93 0x12e2324c6490e39 0xc1a375c4af0266) (w 0xef41a746ef8712 0x130c263845108b6 0x1d9e22d89648e8b 0x1d1424d8495069e)))))) (q (q (q (q (q (w 0x192436947458c56 0x1d0c008800d002a 0x11f623e84ae8c93 0x1f7e3158499098d) (w 0x142417f868911e5 0x58c008800d002a 0x11e438e468982ce 0x1f9623f871c8fc3)) (q (w 0x3da404ca1709d9 0x1dca07bc7690e9a 0x16bc162802b143e 0x308207bc40f01ee) (w 0x1a4089831b12a2 0x1a744db86cb0d6e 0xb7c17384450d3e 0x103c1f18413095e))) (q (q (w 0x1d340b3816110b6 0x5400683b10ed2 0x3de07b875f0022 0x3de07b802b0ee5) (w 0x1ae435b86a50e9d 0x44e008800d002a 0x22f411385eb0b69 0x1dc43a78409056a)) (q (w 0x454069811309aa 0x1124222843f0df6 0xac3b984af087a 0x5407b80e701be) (w 0x32441d88011001a 0x34c040801881ef 0x12bc21e83fb0e9e 0xfa464883b111aa)))) (q (q (q (w 0x5400680f70da2 0x236427640f78022 0x1f843ab411385ba 0x20863f080f6822b) (w 0x214e44a8c790e85 0x106416e83130582 0x208436883e90b92 0xe0c0f987e50eee)) (q (w 0x31dc2cc85930d46 0x3400a86b90a5e 0xec43b4874d0022 0x1f963b980f708da) (w 0x1d342f7844510a5 0x2ba418947698ed2 0x58429684ed057e 0x1b441f4846d02ce))) (q (q (w 0x20860088015001a 0x20842f886230ed1 0x5942e680f70762 0x5400686d107d2) (w 0x188e3b987e50022 0xdd41c18d431011 0x1c723b4c16702c2 0x17843b4862308e6)) (q (w 0x1b442e483e902ca 0x1f940088015001a 0x164a311c3b101ee 0x188c410859903e6) (w 0x1b442e480f70762 0x1f940088015001a 0x14b46a184ec8c47 0x19523b4c5930afe))))) (q (q (q (q (w 0x1da232ac3470682 0x1da60b381610aba 0x188e07b87e10c45 0x271414082870dc5) (w 0x3400a87050abe 0x1ddc3b9874d0022 0x156408985088dc7 0x17941a383410b12)) (q (w 0xfa437185cb02ca 0x11c423b847b0da2 0x162c3f286230eee 0x4400680150376) (w 0x7040b3816302c2 0x3dc64883b1038e 0x1a244aa84188227 0x11b40e0858b0b96))) (q (q (w 0x44c0b381611a5e 0x1ddc23b86d107d2 0x4400a800d01ee 0x71e32487048383) (w 0x4400680150382 0x45634181148383 0x30bc2f2c2811519 0x13342af85630b26)) (q (w 0x32441d8874d0e0a 0x1ae43bb847b08e2 0x3dc08981150382 0x158e008800d002a) (w 0x164c1408287185d 0x146428046238c1e 0x59c0b186230aba 0x11c464883b10e9a)))) (q (q (q (w 0x17340e086b908f6 0xfa42b185cb02ca 0x4543bb84770da2 0x3407b858b0616) (w 0x3de0898011002a 0x71c32283971475 0xac36880f70ea6 0x44e0088015001a)) (q (w 0x1b4c12f88bd0e9d 0xacc06285570c02 0xd3c22b85dd110e 0x6ec2c58b9f0226) (w 0xac36880f70ea6 0x44e0088015001a 0x45627c8aef09ed 0x275c15f843d01f1))) (q (q (w 0x3435b81710f62 0x59629780150022 0x1bea0e0c1611a59 0x1dcc3a7826b02ca) (w 0x1d8c0e086b90226 0x5407b87530c92 0x1d0a0b2c011001a 0x70435c816513aa)) (q (w 0x1d4c32487630d6e 0x4400a800d01ee 0x1d8a07bc1130ee6 0x1002089c6490382) (w 0xa2460d416588be 0x124c22884c28383 0x13de4b0871c838f 0x1ddc369802b0ee6))))))) (q (q (q (q (q (q (w 0x13e600680150022 0x14bc3af86550ed1 0x11441a745578b26 0x126c263456388b6) (w 0x54c3158d970ac6 0x58c1c48d408c47 0x15742ab464582ce 0xe7c32283050a12)) (q (w 0x19243b185c70c46 0x59c0b181530e8a 0x1dcc20180f70eb6 0x59e27c80110056) (w 0x1d8c26186450ac5 0x18ac32481530fbe 0x3dc3ad85c90932 0x5400681670da2))) (q (q (w 0xa2412544f98022 0x3643698557844e 0x1c9a311c727118e 0x188c322c46d109a) (w 0x1d8c3b985cb0da6 0x3dc3ad864902be 0x1ddc0b386d10e9e 0x4400a800d09f2)) (q (w 0x59e29a85ee81ef 0x100c45a82890da5 0x1b4c144872689f3 0x92c06c841a8c47) (w 0xae4369860f0b5a 0x3dc2af88ad08da 0x195631185cb0e0a 0x212c2518c370d79)))) (q (q (q (w 0xadc1a5858308da 0x3dc32a8605068a 0x65c36c46238c46 0xe7c1d883b71942) (w 0xd1415c82b70696 0x328a0cbc0f7067e 0x4f432ac40101a6 0xadc25784b7087a)) (q (w 0x2fac0cb872708da 0xd1431186c90932 0x65e07b834b067e 0x3dc15d82b90832) (w 0x188e31186c90b92 0x6413589290bbd 0x177e5b780c501a6 0x1dfc4eb80c512f9))) (q (q (w 0x177c35c852f02e2 0x177e07b82bb056e 0x1af2344c2170b31 0x188c54e802b0bbe) (w 0x3dc1a5833f068a 0xcfc1a2834b1942 0x5d464a45df81ee 0x2882371c93304d2)) (q (w 0x1ada37dc0f70576 0x2f022efc74f0bbe 0x13f442f8c8303ea 0x9b466288948e8b) (w 0x996225844304ca 0x64e16f8cb10325 0x1d361f18c770819 0x195621e84430ca9))))) (q (q (q (q (w 0x117c3a9c6e50e9d 0x11bc257475f87f2 0x2fac3f0c3b10ed3 0x174432a85f30ebe) (w 0xac35e82bb056e 0xcfc1a28623153a 0x19562ef80f70696 0x20fc1088ab10345)) (q (w 0xad42da82530d6e 0x1a3c0b4811d080a 0x14d423a8c0709da 0x17bc25787750a5a) (w 0x1ad415e89310be6 0xac35e82b7055a 0xcfc1a28623153a 0xec432a80f70696))) (q (q (w 0x34c1ff46558bbe 0x195421e84491946 0xac35e82bb056e 0xcfc1a28623153a) (w 0x17ca1ffc0f70696 0x1bec21e845f0dca 0x1af41ff8beb0e9e 0xd143118a9d0056)) (q (w 0xffe07b834b067e 0x14bc3ba8c4509d9 0x6413585f50a5a 0xac35e82b7057a) (w 0xcfc1a28623153a 0xffc2d680f70696 0x12bc23c87268cab 0x188c54e85df0762)))) (q (q (q (w 0x3dc1a5833f068a 0x177c0b28bea8bbf 0xd1415b865501a6 0x177e07b834b067e) (w 0x166452481f30b1d 0x1d3a2c7c5e90b26 0xaec47285df8bbe 0x1d3c5ce80f7056e)) (q (w 0xffc2d685df0bd6 0x188c54e802b0d7a 0x3dc1a58345067e 0x177e0a9888087ff) (w 0xd940bf802f0659 0x78e47084e703c6 0x19dc41f826d0be1 0x188e06a83fc865b))) (q (q (w 0x2e2407687250579 0x19562e185b9083a 0x2674601826512ed 0xff2132c52f0b9e) (w 0x2322271cb7d09c6 0x32ac66146e5919e 0xec415f8535095e 0x2c743ff84ed1086)) (q (w 0x1fac41e8d2d09a2 0x2d943ff46fb8a5a 0x20cc4ed84fb05ca 0x1e4c0b888290df6) (w 0x16ac2d487eb107a 0x17d40eb81690be6 0x300406280c9018e 0x11241358a2f1932)))))) (q (q (q (q (q (w 0x1d7e16f869c8df7 0x1dd61d484450971 0x348a10cc2ff0431 0xe3c05047e5807a) (w 0x3262050c14b0156 0x5a4448414b84d6 0xf401c83fc8fd7 0x22443e2480987d2)) (q (w 0x1f9421e8c989043 0x14cc509485382d2 0xfa424b84931a86 0x5a441087ac8a67) (w 0x218e5e28821818a 0x1ec15381e1014d 0xe540a980fb098e 0x2b846a184a50602))) (q (q (w 0x1ddc29984510836 0x218c2718b7d07f6 0xf446f84e509c2 0x29e41083e907fa) (w 0xb74421899f1065 0xc5c4ec81830316 0x17c3e28793034a 0x26843c941e181f6)) (q (w 0x7840a886f50766 0xf446f82bf02d2 0x20843ff83e907fa 0xf6053881d10c6) (w 0x107c21883911a85 0x29e2e583e915c2 0x7862338459001d 0xc062e582ff1299)))) (q (q (q (w 0xf6404803d0301 0x13861f4845107f5 0x422271c45b19b9 0x12ca272c12b086a) (w 0x98c12a45339296 0x9b429b85f48deb 0x31412087ac9013 0x335c125482182d2)) (q (w 0x1ffc1d8821a90c7 0x12bc3e98263027e 0x4240f78c990966 0x10d40d481a5087a) (w 0x7340ef884f0256 0x6040bf8719037a 0x5a441e86fb006a 0xac422873b0f26))) (q (q (w 0x3ec02f87ad0213 0x207401e880f13ce 0x11e40c2867c8303 0x205c122892d13e6) (w 0x89c11c854d0c12 0x1eb43e286fb1122 0x5a441e81810036 0x207401588450f26)) (q (w 0x1c620c0c03d101e 0x21143d680d30df6 0x73601e880f0056 0x42412286091aad) (w 0x1f144f38891044e 0x1bec0e6879302d2 0xf4407802b108a 0x6043d6803d01e2))))) (q (q (q (q (w 0x2ae2084c81d039a 0x4ec0a3871913ce 0xac422881d0212 0x1c62084c03d101e) (w 0x1f14474826b0cca 0x21140b4817f03be 0x60601a81530056 0x117c38c826b10a5)) (q (w 0xac42281810fca 0x9ac4104181901e 0x1eb40c080d30e32 0x203c01588450212) (w 0xa7c54c403d807a 0x245c07d41098d3e 0xb220c0c05f033a 0x124c31e41cd86a6))) (q (q (w 0x188e168862283bf 0xfea332c45907f5 0x16a45c746fb81a6 0x59606981649043) (w 0xc22427c45f0981 0x6ae00480770356 0xb406780710e9d 0xcf41a3846a90a7)) (q (w 0x22062368bf890fb 0x221654982f3001d 0xd8c646488b9b0a 0x2e12449c4310716) (w 0x1144646489985aa 0xf3c1e28c8c914b 0x34606880fa914f 0x1d3a458c45b1919)))) (q (q (q (w 0x62c5ab48b581da 0x22d607788b49187 0x1e72462c1ad19e1 0x11fc39048cd9a7e) (w 0xbc603182f0919f 0x23661e183cd1919 0x239626184c90926 0x114447289711161)) (q (w 0x26fc4c848e591ca 0x23ce6a486dc91e3 0x1b7247dc52f15bd 0x11442cb88a7042e) (w 0x11b426384c3073e 0x1e8c3d489cf1322 0x23fe20185fd0f56 0xf643cd894311e5))) (q (q (w 0x25b21ecc39f07a6 0x100c2fe87ab12d6 0x26722cfc59f0aba 0xf642cf852d1156) (w 0x1eac3bc815311fe 0x1e8a1ecc4030bfa 0x100c2fe87ab11e2 0xf661ec86330f52)) (q (w 0xcb441f844d0bdd 0x123c357828b0506 0x123e2e7833b0d36 0x1c822cfc48d0e41) (w 0x1e5c2cf848f090a 0x173c64184a70f4a 0x1e8c1ec8991138a 0x1eaa247c7a9139e))))))))) (q (q (q (q (q (q (q (q (w 0xf643ce848f02be 0x18cc0a988e4891f 0xf643ce848f0b3f 0x11742158c8c87b3) (w 0x1a6e09f8720891f 0x9ba357c22d04a9 0xc62455c281050e 0x1bfa0cfc3b1033e)) (q (w 0x8542cc48f1827a 0x23fe23b884a91e7 0x1f7a486cb750555 0x1b7248bc79f1142) (w 0x26d411287a31186 0x2ad2461c743041a 0x23a491c21f137a 0x9cc0b2845f01a6))) (q (q (w 0x2de42a38cf4811f 0x1d3c66a84ef1712 0x35406788b502fe 0x9ce1f483fd036a) (w 0x29f43cf88a111c9 0x150c64644ef80d6 0x107421b85c48a87 0x171205ec0b9017a)) (q (w 0xff421980a70182 0x172c1f480bd07f6 0x172c10c40a789a2 0x350c2a38606817b) (w 0x249660488b48433 0x8c2005c00b014d 0x14242e285890386 0x2e2418184370bf2)))) (q (q (q (w 0xd042e583e91726 0x70c392874e8387 0x13441f487430016 0xc0c45a841e8017) (w 0x33c0e1c5cb0e9e 0xfe41b684ed0072 0x2c6468d4316fa 0x22d2005c4d107d2)) (q (w 0xfa40058b790e4a 0x350c1fe400b8b96 0xe61f480cf014e 0x22d401c8acd0695) (w 0xfa43a182d91a86 0x152413940398b96 0x2f401c850b0c0e 0x1e7a005c00b0a16))) (q (q (w 0x17e443840398b3e 0x2bec5b68306814f 0x10de4b486dc84e7 0x12e409e84690dfd) (w 0x11743cf843d073e 0x17418244698e42 0x2c64390405d906e 0xef42cfc79f060b)) (q (w 0xd8c21e839f191a 0x1c964498a3b0f3a 0x1e7439284510b3d 0x224c21e839f1476) (w 0x22961b188a48e4b 0x166426b823f0f41 0x85c03581a91302 0xf1436e87a90ef2))))) (q (q (q (q (w 0x1c943cd839f114a 0x10f41cf8304914b 0x2e1a494c8a50f3e 0x24a43ce892b8b96) (w 0xd8c44988a5158a 0x114446c47258e4a 0x18a45a648a58e4a 0x1c8442e87ad11b3)) (q (w 0x2e1a494c4330f2a 0x25062e588930712 0x224c4a089291919 0x22943cf872506c6) (w 0x1e72392c4690f56 0x10f41cf8725060a 0x106a182c8a50f3e 0x35447088b50646))) (q (q (w 0x224c1678bc50caa 0x2e0430f432386c6 0x2bec56e82dd0536 0x133458487ad0b92) (w 0x1ea419187a10a5e 0x11a43d58893073e 0x10cc1a383050f46 0xa244e789c48647)) (q (w 0x271232ac7210f5a 0x2bec32a47258512 0x62c3bc46558f2a 0x4fc25c48a59362) (w 0xf4c36e879f1253 0x49a4a0c39f07ae 0x2504191494b8546 0xd8c3a188850e42)))) (q (q (q (w 0x19546464323887a 0x1c844a08363077a 0x11a43d583050646 0xf046464655887a) (w 0x4fc3d686dd15f6 0x19543cf84b910ba 0xe7c19187950e42 0x11a43d58363087a)) (q (w 0x323422c83708647 0xe7c25c8363078e 0x1a6c36e4371887a 0x10f41cf84b906e2) (w 0x12ec25e88e486e3 0x215a1b8c3710f3e 0x137c2cb43c790c2 0x21cc4e7885f04be))) (q (q (w 0x12941c683c70f5a 0x12ec25e8451191a 0xd8c449843d073e 0x1e8c19183710f52) (w 0x129623487ab060a 0x217c3ca81d91155 0x215c3d688731612 0x2b1443e810b07d2)) (q (w 0xe7c3d284a507b6 0xdc43d48363087a 0x1eac18287a30646 0x1ac3bc432388d2) (w 0x1b743cd89430632 0x114464688a7077a 0xc8c3ce8363073e 0x10f41cf859f060a)))))) (q (q (q (q (q (w 0xf1a182c3230f3a 0x181a191c38d0712 0x1a3c08e43718a92 0xafc52c87a287b7) (w 0x1d419588b51106 0xc2c1f486dd0a56 0x1d41db84b480eb 0x2c9a03ac8cf060a)) (q (w 0xafc26c84dd0b1a 0x2f241bd843d07f2 0x1bfc09e84b70966 0x1e843cb8ba107d2) (w 0x31c2234c7ab0bfa 0x129651c85410ada 0xd4c2578c370f3d 0xafc3d585fd06b2))) (q (q (w 0x30dc1d8879e86a7 0xafc3d585fd058e 0x225434681cf0b32 0x136401383530cde) (w 0x25c2b38565185e 0x184c05487a50f2e 0xa2430885d50b52 0x11a43cf41cf909a)) (q (w 0x17542d48613186e 0x1eac2fe82890c22 0x31043bc42c7909a 0xb1a25dc7a3096b) (w 0x1292163c4d5057e 0xb1c26c84dd03ae 0x184c05487a50f2e 0xa2430885d50b52)))) (q (q (q (w 0xdba163c1cf109a 0xd74257879f08ba 0xd4c26c852d06ae 0x1eac0e787a9058e) (w 0xa2430885a90b9a 0x2c7c23041cf909a 0x173465f898d060a 0x15143a182890c22)) (q (w 0x2bc2163c7950f56 0x17e45a64353949a 0x12f645a8882894b 0x17f43cf8bb30209) (w 0x1506317892289bf 0x15b62fe83050565 0x33aa2cfc5c91189 0xcaa303c6250b92))) (q (q (w 0x2f14167865590a6 0x15b62b685fd05e6 0x17e22cfc6250b3d 0x353c159469b973e) (w 0x14122b6c56d0bfa 0xbe4268850d040e 0x81e2c285890b96 0x29a282c0710655)) (q (w 0x16162fe83e9173e 0x17f22c4c0771621 0x2e7c2fe485387d2 0x22ae0af85fc9127) (w 0x17343f6843d00e9 0x27843088567185e 0x1e843cb80a9140a 0x22ac3cf858b0ada))))) (q (q (q (q (w 0xa242fe8ba10dfe 0x22ac3cf88cf0e42 0x1eb41ba8743110a 0x214c2fe8c8d1416) (w 0x17746c040758f2a 0x1d62c5856d00ea 0x1d2054c8f10965 0x1e5203ac5fd173e)) (q (w 0x73e2b687a1039e 0x1d431287ad08fe 0x1d639088ab0f3e 0x12fa3f6c5c9147d) (w 0x1e7c5d983d308c2 0x22a2230c0750f52 0x2e7c1fc88850076 0x17f417d874307d2))) (q (q (w 0x12cc21e85fd110e 0x13342f384688077 0x21e421287a10f46 0xbcc16e84a70946) (w 0x15b43d082f90f46 0x18142fe846d0e42 0x137c4498884897f 0x17f403a8743097e)) (q (w 0x12fc2c287ac897f 0xea25fc5fd082e 0x15743f687ad08fe 0x1ea42b687a110f2) (w 0xbe43d182dd00ea 0xbcc25f8461027e 0xee36e87210bfa 0x169c2a5831f1115)))) (q (q (q (w 0x1d0c31782250b4a 0x1ea42ae803b07ae 0x15b43d0887900ea 0x17f417c87a305ba) (w 0x137c449848e8077 0x17f43cf80751766 0x1d0c6a781ca863f 0x17f43f68a410412)) (q (w 0x1d43d486210bb6 0x17f43d6869b0f5a 0x73e39081cf08c3 0x73a247c22517dd) (w 0x73e18f8461119e 0x1fb218fc8cf063d 0xc7c3d644618af2 0x1d43d481cf08c2))) (q (q (w 0x172c25d431f8bfa 0x1eb401d82890832 0x1d43d481cf08c2 0x1e54390831f0bfa) (w 0xa2423684ba8077 0x1c8424f87ad0f2a 0xee2fe81cf0076 0x172c287821d1581)) (q (w 0x17f420187430076 0x1ea40e783bf0616 0x127c3f6403b80ea 0xfa401d40758af2) (w 0x142c05e403b8bfa 0x73e2238610817b 0xe84306837f0625 0xda44fa421d88f6))))))) (q (q (q (q (q (q (w 0x19ec26e81d71472 0xd443d184cd14b2 0x226c15f82db0386 0xfec1fc8b39019e) (w 0x1e6c3cb83e91a9e 0x162c2fe87a10076 0x57c3cf41c38bce 0x2b8a0e1c5fd0386)) (q (w 0x70c3d6831f8c42 0x12942fc827286d3 0x172401d8369191a 0x1eb431085db0bfa) (w 0xe8425741c38386 0x794048436988f6 0x131c18284c28123 0xdfe2e48aa683cb))) (q (q (w 0x17241bf80b7151d 0xc0c5b044198c5e 0x1c8414484b4888f 0x106c2e4846d0f5a) (w 0x12f407787a3083e 0xfa400482fb0f2a 0x51c23544618f36 0xec54287aa894b)) (q (w 0xec42587aa896b 0x1144442832a897b 0x1d0c60482d1060a 0x106c2708884897f) (w 0x12fc3a788b5019e 0x11fc3cf88890e86 0xa2425a83e9097a 0xc9c1ec879e897b)))) (q (q (q (w 0x22d4620841b08fe 0x1e8c25e80770ef2 0xc9e14484b51476 0x22840f282a71315) (w 0xfec22f8107037a 0x129c3a780cf0186 0x12f606a897a896b 0xcf41a38395096a)) (q (w 0x16f42e583070dde 0x12d61f4841b083a 0x12d445a80f312f5 0x3cc4bf44b587d2) (w 0x3544bf44bf916a 0x1d3c0678ab289bf 0x150c646845b09be 0xfa425a84970926))) (q (q (w 0x150c28a83d8896b 0x2dcc223899b092e 0xfa425a80ef00a6 0x12d631581e487b3) (w 0x1eb44d6849901ea 0x24a207ac3e907b2 0x10f436e879b0766 0x12fc03980770e42)) (q (w 0x119c05443d9916a 0x1eb443880a708da 0x2a621e83e910ba 0x29c09e8ab70f59) (w 0x1eac5d084650dfe 0x1c8421e83e90152 0x33c443879507b2 0x118403b80a98e9e))))) (q (q (q (q (w 0x11b45b143d98f36 0xf640378b730dba 0xf6425e80a887b3 0xc9c3ca40a987d2) (w 0x3d44d680710f5a 0x1c841f480a90f3e 0x3cc018893e8153 0x1e82018c0a9116a)) (q (w 0x84c00581a902da 0x8bc0c582550f46 0x1e5c125824f045a 0x135c27740a98f4a) (w 0x1ea42f8817b0c52 0x83c10b826f0cc2 0x90c0d381a50426 0x9fc08587a50b5a))) (q (q (w 0x2a414487ad050a 0x22d400d877900d6 0x3ce390879501b2 0x15d44c984170c35) (w 0x14bc34440f58c52 0x1e8407a87a9076a 0x60c0c587a30016 0xa243d680f3049a)) (q (w 0x6c03580a904fa 0x22d406c87210ef2 0xec448b40a98f2a 0x337c26d40f3873e) (w 0x16642c9819b0aba 0x1ea428c852f01e6 0x1e8c00580f50f42 0x1de418581830316)))) (q (q (q (w 0xa243d685c904fa 0x1e8207ac7210f2a 0x9bc1828977190e 0x1e9410682150156) (w 0x1e82107c0830216 0x16640b4852f181a 0x1de4079820f0346 0xa1413f80a90dba)) (q (w 0x9342d682890f5a 0x364390814701ea 0x1e5401888b501aa 0xf442fc863681e7) (w 0x230c15580ab04ee 0x172407987a90c52 0x1d0c13e82890f5a 0xc439081470ef2))) (q (q (w 0x2a436e80830f2a 0x14f426d40a9916a 0x1e8c00587a102da 0x8b4117818b04aa) (w 0x2a4125824f0b62 0x6c3d287970ef2 0x2a606c88b50f2a 0x2c2f8853d0f41)) (q (w 0x62c12a87a304da 0x93c2d6822d045e 0x1e543d287970496 0x54421b88a081e7) (w 0x84e24c84b4841f 0xe84121c4731129 0x17cc25c84b304da 0x1e7c09e84490c3a)))))) (q (q (q (q (q (w 0x1eb412685ad0426 0xa2413f828501ea 0x1bfc107877901e6 0x6c3d287970152) (w 0x36445a87210f2a 0x3ce0a883348153 0x12cc03a847f0f59 0x4f425c83b10f52)) (q (w 0x2ce43cf843d1a9e 0x1eac5d08c390dfe 0x1c8445a83e90152 0xbe445287a28153) (w 0xc143d0832b05ba 0x1e6c4928bc505a2 0x22d406a87950152 0x235423040a98062))) (q (q (w 0x226c0678197027a 0x26b43cf872101aa 0x2a41f4887108da 0x2a41f480a716fa) (w 0x28bc0a386fe81eb 0x17cc2f781d90cda 0x1b1433985d1087e 0x294c3d287970ae2)) (q (w 0x65e1a880fb0276 0x1eac0cb89cb1135 0x7e407a87a90386 0xc426688791362) (w 0x2de43028721014e 0x21c423689ad0f3e 0x2a42e4841f05ba 0x1ea2053c4d507d2)))) (q (q (q (w 0x11241d887ab0386 0x1bfc09e84b3096e 0x1e6c5b186dd183e 0x29c3d182f90606) (w 0x1c84018874309aa 0x1e7c2e48b79083e 0xfa4438846d135a 0x10f449740318152)) (q (w 0x350c1fe83f91136 0x2de439080310f42 0x11b44d6879f0b92 0x2a41f48871093a) (w 0x11a400584ba8063 0x18442ea85a90c26 0x1eb43ca82891096 0x2bac1b7400b8062))) (q (q (w 0x30e422e8c37058e 0xec005879f1766 0x212c30887ab0b9a 0xc43d682890b16) (w 0x34c0a4400b8f2a 0x2c23f8038814f 0x2e01887ad0e42 0x11b44e785cb0839)) (q (w 0x1c84144884d138a 0x1eb405483e90f2a 0x265a01cc00b0062 0x57c3cf872108fe) (w 0x2c3d480310f5a 0x2e8437f803b0f36 0xfea005c0390f56 0x18cc271403197c2))))) (q (q (q (q (w 0xee2f08adc8073 0x2372054c62914d1 0x176c30c81cb0412 0x5261d08af881eb) (w 0x13fa0cbc4511161 0x17cc2fa85a906a6 0x9ac11388bd018e 0x72e1bb83548387)) (q (w 0x8261f183e50cd5 0x310a107cac906e5 0x212c0e7882303fa 0x9b62e78481177a) (w 0x58407b864f0edd 0xffc36741618ee6 0xc9e07b876e858f 0x272a19ac4650c01))) (q (q (w 0x3541a2435388f2 0x116c6494355819e 0xb3c1b8436f88a2 0x11c022890e86e3) (w 0x1ea450f87aa808b 0x16cc64d43738f42 0x27cc08c86410496 0x16bc61d85f086ef)) (q (w 0x26621ecc5ab0a7a 0x10de07b876f0a1e 0x1a2c230c46707f5 0x364135841d0032) (w 0x92c4748773018a 0x5c41f486831122 0x89c436873f0da2 0x1d8c60b87430b8e)))) (q (q (q (w 0x5413e86050c92 0x1c7407b8011001a 0x79a234c8510e8e 0x10fc5e641e78b92) (w 0x11ce5e484b3096e 0x19044ce82c31979 0x15ac4ab86750ca6 0x28ac27982488977)) (q (w 0x120425d8407045a 0x147c42589f30132 0x101e0c882e5055e 0x91442383e30975) (w 0x64420382810c16 0x101e157851f05ca 0xdec29f82c50625 0x12ee28f869d070e))) (q (q (w 0x194c4ce8357179d 0xdec647863a897b 0xf8c1f288950976 0x1b0c4b68413081a) (w 0x19d433b86711782 0x212c0fe896c8977 0x3de07b8c16897f 0x35c226bc6ab064d)) (q (w 0x6f45fd44df88ba 0x13be22d8da889c3 0xc8a279c1530fbd 0x12c41934323893e) (w 0x13e607784f88963 0x2a5a1e3c49f078d 0xd3c22944ff8a3e 0x150e5cb89b688a7)))))))) (q (q (q (q (q (q (w 0x23a071cb9701c5 0x290c04b408f829e 0x152e50d858e812f 0x2ac05182010135) (w 0x18cc0a98b308147 0x189c2f08c628403 0x15c600782c68adb 0x1616291883b0b69)) (q (w 0x1b3419d8481039d 0x75c474458f8f7e 0x26722fcc2691896 0x173c41f832d089a) (w 0xcb633786ad0676 0x68a300c2890e61 0x3bc3a5460b948a 0x12645c4461381da))) (q (q (w 0xdf4152461d8b92 0x59e1ac8166854b 0xde61bd837912d9 0x13f2310c02b0f21) (w 0xc5a0fac1f503fa 0x131a31bc319039a 0x342327c4c306c6 0x62c42c40d180ee)) (q (w 0xfac2288b2e8ca7 0x1a0e14487388cf7 0x112345c16f0c85 0x33fc44840438086) (w 0x18a452b404591d2 0x34b416781e28d37 0x3b435e41e389a2 0x271c5ae46ab81de)))) (q (q (q (w 0x1b3e14488648d5b 0xfc607683f11359 0x1e72377c477097d 0xafc1b9471d8016) (w 0x37407c8bad0b5e 0x112421f86ff1136 0xebc3d587a5087a 0x1ea41d8879b074a)) (q (w 0x16ac2e880dc86e7 0xebc1d283730bde 0x1ea43d285990762 0xfac59743738f56) (w 0xf0418283cb191a 0xebe16780790656 0x1d1e2578bd50ee1 0x189c2718d1103c9))) (q (q (w 0x1e7c45084b483cb 0x1d3e00585fc896b 0x1d04410476f8f56 0x24c42fa81730ba2) (w 0x9ba3a0c52f13ae 0x1dce51282651046 0xc6c3cd83d5109d 0x297c35081670342)) (q (w 0x99424386ff17ee 0x1e5c3d285cf133a 0x14bc63b846d0f3e 0x59e10b86dd0ede) (w 0x12d42608acb0f59 0x1d020d0c79f1142 0x11b40d083b10952 0xe7c29787970f4a))))) (q (q (q (q (w 0x10320d0c76f0d42 0x1d042d58821061a 0x1a8429789310bea 0x5b415f8a46861b) (w 0x208c37f826f02ca 0x1eb45128265195e 0x2284186843d10aa 0xe7c0d083730f3e)) (q (w 0x1e940ed859906f6 0x14bc2f3858b0f2e 0x9320d0c71d0ede 0x174c4f887950232) (w 0x24c455281730336 0x14bc3cb87a513ae 0x1dbc005879d0342 0x136432d84da861b))) (q (q (w 0x226c29785a90bd6 0xdce3b7830d0892 0x94c3ca86030495 0xdcc4bb826f04a2) (w 0x85410887a50892 0x1dbc005879d0342 0x12544534251861a 0x94e0a888550bbe)) (q (w 0x94c3d681670ee5 0xc3421e82510f3e 0x1b740a8800b0f3a 0x68410b8211042a) (w 0x59e3b787970f4a 0x1e7c22480f90dfd 0x296415f843d04a6 0x59c29788fb0f5a)))) (q (q (q (w 0x254c0ed41a18ede 0x1f7419742158a5e 0x16643cd852b0336 0x174c62386a10582) (w 0x2740d089310ba2 0x135427885130f2e 0x5b452c82bf0b16 0x59c10a852f149e)) (q (w 0x14c092416d8ede 0xca419988a10426 0xe7c1da879b096a 0x85c56c85990f3e) (w 0xafc3d6816d0dba 0x13542898a5911f6 0x13c43b7852f0b16 0x1db43d1405382ce))) (q (q (w 0x29e2092c55d0aea 0x30440d2416785be 0x5b662c81730996 0x10020b9c9130495) (w 0xbc46541a185ae 0x280a017c5c30f8e 0x16bc26d42138b62 0x9460348aaa842b)) (q (w 0x94403482dd02d9 0x139c1b688e082db 0x9462fe82cf036a 0xcea129c89b0255) (w 0x112c2fa41cb8396 0x12bc1ab85ee85af 0x18c0bd430d888a 0x1e5c330863b0312)))))) (q (q (q (w 0x9c0d4417b8f2a 0x14dc47940218042 0x474172857286e7 0x301c34e868f0d96) (w 0x1d821bdc47508de 0x1a7429386cb15ca 0xb7c3a343b5912a 0x12bc21e843f076a)) (q (w 0x16642c981f306f6 0xec41b987970f4a 0x914058437b8f2a 0x11d408e804300d2) (w 0x94a021c2df02ce 0xafc276803519f6 0x1a44a189d909a2 0x1a3c0bd811d0036))) (q (w 0x10fc224869f0dfe 0x2354257813b087a 0xc2c3d087a5048a 0x1e543bc83b10086) (w 0xb18f2e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1416251145350842234205020179713939033307627524),(3,1805979735667294212),(5,1761332),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,37936372719621),(21,2072663),(23,8560320690527867011209),(24,9371954918370624258196),(25,66800826099900788803485832),(26,1351821),(28,132506252320928),(29,633902378211994207992644591822),(30,17047003262),(33,16617317556468750890305048907214151721),(34,262463237633904823839481896966),(38,423386197420032007),(40,9076843046387410083975),(41,62129185390633),(44,11678310551),(46,77077913371533560258347208),(54,2656412220204165152772),(58,1148557009375387855),(63,2150185501824244315472405742198790),(64,418865005472260125),(69,66498484090639526938181777),(71,8301818554073333604496),(72,918838238302544004),(74,4442283510990026350577335271522436),(75,314470925859556380640910016543),(76,3800421132488084480022),(79,131951395651696),(80,7637744766371566289032),(81,62871743399174749788635270),(82,131949919002691),(83,123705595445384),(84,1148550411634589886),(86,126113435359428612),(88,39214761456660150312543346039733166132),(91,9408979023553701060770),(94,1085494519158989007),(95,119859250946199),(104,905311496569012357),(110,2150187986168168849249794175631432),(113,14647138180724011819012),(116,2213857015963588902918),(120,14362534021),(121,1085481869137510536),(122,77380661434359819607441570),(123,89618654216292),(124,14765555869),(126,36874525164759746403885085),(127,2150128559605231334346751075393563),(128,141304223629352),(130,1153060607929049303),(132,539028040540329225041730897541738329587716),(135,752152820656300054),(137,15369576611),(138,98531513046213137300832328),(140,14647106643980540108804),(141,16107003984),(142,11953940563712092479558),(143,9408920465212465315952),(144,9298167939327006572692),(145,4612100383681993433110),(146,77077913407491980009218100),(154,1148541614467727558),(160,17614299425299583302691257629165535298),(164,436892599463444511),(165,563000534513254429),(171,9445872500153832145056),(172,218259904036963),(173,224307217989731),(174,9261373541367915528358),(175,16980386007),(176,127008962273404),(178,15101100189),(179,436896997912944648),(182,74357719596865824150069253),(185,391851654649405462),(187,454892702778236933),(188,10773348923201055662084),(191,11544076420),(192,48362493268556455063363593),(199,125351506649129),(200,56630687752199),(201,1182078345683406479799258878105598260983160838),(202,1004356049391910941),(203,123709890871348),(204,11678310534),(207,34155733401264832832151591),(208,120960037585029),(213,567041223198826935265332330629),(214,1148557008569884834),(217,1153045214430617760),(218,127558718554308),(219,1806001728584532012),(223,62128782958640),(224,4685936895723972141087),(225,2535581006038571652189612952322077),(226,65894242622850079749456006),(227,1153045214363574432),(228,1148557008301646014),(229,1010191112391524742975638306882),(230,1459221260285812740),(231,110621398517234025747955790),(234,2576128489248662452534512252690452),(237,563012083211083824),(238,17046528094),(239,1108009218089869462),(240,121509860581509),(241,76171182117839141103804614),(242,1148550411231428660),(243,140202833797270),(246,1139543211977056457),(250,56629546967087),(251,30239925592079),(253,120960038019220),(256,132506252460233),(257,131948576776265),(259,76775645059170552631640265),(260,153825243883983492761725020421144304754694),(261,131954817982561),(263,71335072983983356307415236),(265,463909248217538601),(266,59380406575140),(268,8892371100950639263949),(269,33853833920188962826453008),(270,4686022487208381456452),(280,12483715218),(287,8855468541822558871569),(289,17614238573113873849913672600012554271),(290,51682885427219),(296,72544109497576525559046196),(298,2150098843603716459575852614696964),(299,4685981958111276752969),(301,1080983771162443888),(302,1153060609002799277),(306,38388006967747942472499229),(310,21104030011616605038841566175724806188),(311,32038784983802034472189980),(312,37480611392548597035008028),(313,631423777459952433327421112520),(316,16980295843),(327,14462814841979846115358),(335,2535563671855190644012429787316228),(336,28412966742125985145077764),(338,69827377619015),(340,141297311711368),(342,80273342496835),(343,67),(344,2150158273491089243907087965470759),(345,125908847091913),(346,30226798351064124178899015),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(355,131951194325124),(356,1459221259950268420),(358,9335097462319832735945),(361,118210990080133),(363,563009332217085981),(365,1026932878649892996),(373,990902429813022870),(374,12027664488512367419398),(375,12027736546106405347334),(376,807167736395659413864101257225),(378,1085494517682479270),(382,8560329692229227577479),(384,1040455223410835663),(386,14832771124),(387,1035941177416278150),(388,1035945575865442438),(390,563017030140936269),(394,896260311211343880),(399,140204713058509),(400,67627347927078),(401,1153061706769506511),(402,17614035662355989179312936250324959236),(403,1966243),(406,172884213875445636268416117091897860112430),(410,1139548160517578940),(413,15053020595190753755202),(415,923326993851793540),(417,572025877991931983),(418,932334193106534532),(420,6612318099878378303702498200322054),(421,986377388634980484),(422,76171218578922891765350472),(423,119860593524899),(425,563003285573984285),(426,113810326331526),(436,572010485164662857),(439,123709890871336),(440,1085494519158874285),(441,563012081197359145),(443,1002851420918817042500185153540),(444,69827377635407),(445,171523084407766835383903874747328608239657),(447,9408924967162288111778),(448,38387453479846891496267846),(450,7933005284632488460420),(451,572019280922140745),(460,9076870068535266394286),(461,563000534513369133),(467,436900846203306001),(471,1031434828875178036),(477,2271892347914856037619194541916176),(483,9445881514500583710918),(492,68726255411245),(493,14647165198473687015494),(499,1148557009375518910),(504,140202833797267),(505,75566055071188231870718099),(511,80273342496881),(515,314474553005990649944881946668),(524,9408979020803647135906),(525,122060220711062),(528,1013428127551529110),(532,53332690001974),(533,9445746396616157946057),(534,262472305979617089645590052891),(539,127007083225214),(547,1040449725516660871),(551,9445746393866841956512),(553,557138912068617926376648736870),(560,115462479519892),(564,17114325164),(569,20771337609746077662833545067477958688),(574,436899746759172127),(583,9445818437715709108369),(584,2555846082366163931527589801771038),(594,9298167940976811278497),(597,138003139313814),(598,311998672742772290377430056989),(600,74357719596932903822712958),(602,140202631495732),(605,1416267479403036632131254762764965254745407532),(606,572025877320769606),(607,69827377741871),(610,9445746397715199426717),(615,1153060609002791112),(617,15436906723),(619,139103590449315),(623,139103053660256),(624,95117487751301),(625,1153054010859167904),(626,465521675725580317569332691084),(629,9335097462319832662148),(631,1153045214564819145),(633,140202833797328),(634,103913848496181),(635,734156566639075383),(636,7932780075512048377919),(639,33854018585804027250196524),(641,1071984270166769830),(642,936859236700815495),(643,9408924972109419585698),(653,391858250309730311),(657,7181320242),(658,30528181174660752589791238),(660,508960090515800137),(665,8275485590898055752009130818682912),(668,65799361937179488204363274760380432425),(671,13429734148748914294828),(672,1139543212245262498),(673,14647138180724011745284),(677,309522188459676754380539199516),(678,562979093835259945),(681,28412966629535994460815364),(683,571987392802840598),(684,1135039063399170220),(685,633901471333153050184327233708),(689,123709890871459),(694,1148550411634614491),(695,13503521126143398363182),(696,8855419053362740609158),(699,1010196854899879905402200621122),(701,9371513498526395211796),(702,4685981958111276490793),(704,1148557008704086178),(705,74357129229031411410845828),(706,2474706541639984282934696663859250),(707,1080995317645164718),(708,950370033166598281),(711,8275537588913694137928542201675842),(712,37783470270965980770877486),(719,9408979014206107541666),(721,1153025970829262897),(748,2535581007852144903101537122107421),(751,140202833854684),(754,69826370822199),(763,1044962120633180246),(764,572025875844210733),(766,16980295732),(768,1035897740129198135),(769,47832447221783),(771,77078356178959722744570018),(772,391843407506776071),(773,2029367053930694230052),(777,1008924524165496928),(781,1153061708313116862),(782,1148541614467727495),(784,8322211880),(785,14094508165),(790,139104395993248),(794,1751936540138848260),(795,11953940559863398596612),(796,1013431426018992285),(797,1787965337157812228),(798,1108007568822427798),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(802,67403001496340026037870647),(803,56631426015279),(804,1335399),(806,1153054010859290829),(807,1153045214564819104),(809,463909248217456662),(810,7674750867053080649780),(813,5460799251301416796197),(814,3318049),(815,21103644531929143198848045331077283846),(818,120410617389204),(819,3252519),(820,129757943210147),(821,153825243944818340661019213899207897399302),(822,1769972931565568044),(823,14352044320389790793794),(824,1783483730447679532),(825,14499618272979467206722),(826,1819512527466643500),(827,1842030525603495980),(828,486444287844851717),(829,125909182669001),(830,38085074311364760144543774),(831,81917643251765),(832,20605184021130399021559871264281214982),(833,1134976933407744055),(836,508966136889810961),(837,123615100264526885496700934),(839,3252549),(840,3318085),(843,3252551),(844,3318087),(845,9408924972660920287408),(846,14942340130748496445506),(847,14610298737421724516418),(849,68726255132717),(850,454893802491289620),(851,1148557009375502524),(852,3318097),(853,1135025313731870844),(854,9297717511186293440567),(855,2150098842696874520912291057254404),(857,8302034745000006516893),(858,80273342496875),(859,80273342496808),(860,1026900988382969956),(861,900800198816596040),(862,1134987379439861884),(868,1143994578694602878),(871,572008833413799958),(872,963850593599782998),(873,80273342496822),(876,657604719426961424),(880,2150170653798176453410861072367660),(881,563012082606710829),(882,4612140932571314167849),(885,436899746759041055),(887,572025878663061551),(890,170158797070203461017491916287379673071620),(892,22542538678277),(893,14765670557),(897,609136020754357694537387278470),(898,1035908187637710950),(905,26391030702085),(909,3911173669917072728105),(914,572025879535214623),(915,80273342496798),(922,9408924972109151125670),(926,463926290647785513),(930,11602063208965522711374057272266487247379672547372),(932,9445881521099398504638),(933,1008886589873487968),(934,563009333156831302),(935,2072628),(936,463901001544704022),(937,5756041750219114651709),(938,1153060606586691772),(940,3800484190580187258921),(942,3800452665381587591199),(943,1002763471676183598563062243394),(946,495452590436966473),(947,1153045213423935648),(948,436899747497435216),(949,62129655373895),(952,66496380738436621734060102),(954,563003284903239712),(959,486444288650321940),(966,138546988802140),(972,8449491581455825870908),(979,69825297080351),(983,1044961022799544452),(984,486444289657053225),(995,1044961021792911492),(996,454900949786730537),(998,1085494518890438791),(1000,9335065921724982919302),(1001,15369576595),(1002,2150098844208105591415719610859524),(1003,1085497268072390845),(1004,2150098844208105591415721020260358),(1005,140202162643145),(1008,4169401060405856100425),(1010,14765301893),(1012,1153061709319733421),(1013,90713400713236),(1020,490917101146767368),(1028,563012082002665501),(1035,126112335646474244),(1046,274744319032999972),(1051,1148550411634647238),(1055,309519165997544756919495245870),(1059,463922444504809545),(1060,463924093772251215),(1061,69827377741886),(1062,572025878461472799),(1064,140200551743650),(1066,1148541614803255456),(1067,1148536116574019782),(1069,463922444504735766),(1070,572025878662799391),(1071,572025879736934462),(1072,1153061708313116883),(1073,311992928684886119410523422742),(1075,51682885394454),(1076,572004985123282975),(1077,34088551882774),(1078,391847256133115935),(1079,1153061709319864540),(1080,1148539965200285846),(1081,69827377725500),(1082,115462211010693),(1083,1153060609405583580),(1084,60480052568134),(1085,140204712886460),(1086,1135030266232430748),(1087,10805313566),(1088,532376483951850966704941203551),(1089,1040449725517078678),(1090,8043748802220925706402),(1091,14765711508),(1092,123709152665801),(1094,10804772892),(1095,9445818456959310438560),(1096,30240126828564),(1098,262470492037476332793191841836),(1099,10000318504),(1100,125909182554260),(1102,16980263069),(1103,132506252288157),(1104,10805313588),(1105,117658549485654),(1110,572019281996005438),(1111,9445746390018014355616),(1113,118207634505758),(1115,1040445326731427912),(1116,563017029805056029),(1117,563017030140600349),(1118,32989040254996),(1119,562980193548083220),(1120,112713432014996),(1123,135254830145686),(1124,454896551270432809),(1126,117656267448372),(1128,105007051849766),(1129,572010484829143110),(1130,508960090515644448),(1131,2271904730338006202848682145497134),(1132,1148555360108077278),(1133,34088551882790),(1134,9445881522749001547998),(1135,1144032512986611838),(1136,76171182117838041390874820),(1137,454892702644117542),(1139,508960089106333764),(1140,32989040255012),(1141,563012082606768164),(1142,8892407130847169839230),(1143,69824827285544),(1145,508966136889843753),(1146,1080989263283986486),(1147,633898146676441616215547707565),(1148,122602056810528),(1150,30240126844950),(1151,572025878663061566),(1152,563017029805252677),(1153,130300517498972),(1154,563009333827764284),(1155,563012082607030332),(1156,900799097895395409),(1157,69825297104947),(1158,77378189223829481011429398),(1160,1080933737073991735),(1162,563000534983155732),(1164,562979093835128852),(1165,572010485164728400),(1166,572025878662783005),(1167,125908846542981),(1168,572025878662856735),(1171,53332690001972),(1173,127008492937414),(1174,47832447107091),(1176,563017031214735452),(1177,563017031214342189),(1178,423386198426705951),(1179,572025878662799412),(1180,8523538484),(1181,990847447385677865),(1182,8302025743298712887456),(1183,14430011540),(1185,1035937871297044532),(1186,9445818464106941358256),(1187,572024230469492830),(1188,66497856833787026402869393),(1189,9482347116149087568012),(1191,1040455223679312073),(1195,314470321470415540720478142508),(1196,463922444504735782),(1197,495452588557656105),(1198,4685981958109665878057),(1199,436899746758762513),(1200,572025877991710751),(1201,67627347927110),(1203,9445872500153832251552),(1204,563003284634443793),(1206,69827377872990),(1207,9445818456959444705440),(1208,9445818456958974943392),(1209,9445746396066401747101),(1210,1153045210403151953),(1212,9076838540034976899143),(1218,3800452665382795665449),(1219,887268506998317097),(1220,1144000075715584033),(1222,9445872513900143747260),(1223,609136323133309965396133789758),(1225,77380661366797577248817318),(1229,1013430327111630998),(1230,69827377856604),(1231,8892371100950437871782),(1232,360328106927792145),(1234,463918595878494230),(1236,572019281995890736),(1237,8560329696077853819015),(1242,1148550411634221218),(1245,139103322128532),(1246,139100905914530),(1249,1148557009711120574),(1250,69827377872958),(1251,138546787311639),(1254,122407650373614628820762655),(1256,633901773896658357116427010258),(1258,4612194980714644938793),(1259,563009333827960868),(1260,508960089106317320),(1263,102266460979345),(1264,69825498669118),(1265,123314603042287727034376258),(1267,139652338819167),(1269,563009333559263261),(1271,88514310144016),(1273,47832917008403),(1275,1144031959606591520),(1279,75319768064036),(1281,463924642386993193),(1282,572017632325591071),(1283,7674777890300112208007),(1285,1148536116574019785),(1287,1085493418707771593),(1289,1144034165945630846),(1290,1148557009710989502),(1292,68723436593188),(1293,7584178256),(1294,69824827285535),(1297,16912310332),(1300,8389484636),(1301,563003834994483255),(1302,68725651243067),(1303,68725651234845),(1304,9408965508355497582782),(1305,508963389318750249),(1306,69827176046639),(1307,140204713017532),(1309,127008492937417),(1315,563012082606833700),(1317,9445696852070775922783),(1319,59380540940324),(1324,59380540940356),(1326,141295566585910),(1327,55531578957860),(1329,8523702366),(1331,141295700902000),(1333,1071983720276877513),(1334,9408924972110828986569),(1335,120960709066900),(1337,572024229395554336),(1338,85771571437601),(1341,108312969494662),(1344,1080973868241920017),(1345,127008023060630),(1346,122604070346814),(1347,118203875909655),(1348,97314295693328),(1354,2271899778577775274351287710793772),(1357,77078097884011393944461478),(1358,981902380337037398),(1359,436900846203641888),(1360,9408947493957323702462),(1361,936861435925414024),(1363,9408947495606255190178),(1366,463926291520200745),(1367,981897982155816976),(1368,62127776063527),(1372,563003286043754525),(1373,8412697197792869286036),(1374,122408425186410819356295234),(1375,436891499952111624),(1377,906210194089666827543604756526),(1379,132503634845858),(1383,170161456337575601869779096912309474443270),(1385,1040453574143320214),(1386,8560293666731079549064),(1387,1044949476249747589),(1392,8523395679379461947524),(1397,1067478469435760772),(1403,423386197419933718),(1406,77078097884011393944461510),(1407,68725651431484),(1408,1076486768202145926),(1411,9445746397715132653728),(1413,238715522013962260),(1415,9445872513900143747292),(1417,74357424376962982666748038),(1418,1134976931394469928),(1421,572025879736918108),(1422,1085497268072390820),(1424,17114833053),(1428,563012082741321796),(1429,14765711556),(1430,69825498701864),(1431,125908847050953),(1432,9445818456959444656288),(1434,140754468610253),(1435,936859236700815493),(1436,14765670533),(1437,589329584920792348176835461254),(1438,1080985420429500528),(1440,9445818456959444811977),(1442,140752589668560),(1443,2576128490155799620174094440783916),(1445,9076883578784056991945),(1446,9445881521099398504670),(1449,1013431976714305617),(1450,8302025743298712903840),(1452,1013429776953188487),(1453,9445881514501254799550),(1454,423386197889835030),(1455,563017029805056045),(1457,436900845800644625),(1458,8449514099453962723388),(1460,1008928926910300366),(1463,125908175888532),(1465,122060220211335),(1468,1108003719927685270),(1469,628947897160025246942979834006),(1470,14094540948),(1471,1148544913002610895),(1473,1153045214564450461),(1475,135254830145734),(1476,1108007568553951367),(1477,1080994217999245484),(1478,122060220784775),(1481,1108003719927357575),(1482,7933032307332180639879),(1487,139102650998985),(1488,16980304029),(1489,1153060607928795284),(1490,139103322226908),(1493,132506252443856),(1494,125908846977172),(1496,125907571474579),(1498,1153061706366836926),(1499,121502545084448),(1500,127008023060627),(1501,563012082607030308),(1502,69826371084375),(1506,125908511432852),(1507,140752589652175),(1509,1139548159443050557),(1512,7379161551928325234719),(1513,572025879535558743),(1516,589329584920792349826102902918),(1517,2150187981331801415933833607741446),(1519,16912310364),(1520,1144037465621504206),(1522,1026938368556441637),(1524,508967237542551600),(1525,1008926177124515936),(1529,454892702778335252),(1530,999917325514866823),(1531,262472305979671133941301526556),(1538,572004986935435337),(1539,119687567288493311217205314),(1540,14765596805),(1541,990906280721301637),(1543,1031448572636012581),(1546,81917307691044),(1549,463904850171043881),(1550,549493036447842323),(1552,906210194089666827543739220009),(1553,10805313564),(1554,463901001410486280),(1556,328789163828871185),(1557,572008833883758630),(1558,119687825601463185150787625),(1559,279807395833728110513388732462),(1560,463901001746030614),(1561,571987391796207638),(1562,9445881521099197178046),(1564,139103322169477),(1565,55531914371117),(1566,9408852910117402279988),(1567,69827377356839),(1573,69827377856572),(1574,21104030009139818081447655068085469228),(1577,1135026966690889852),(1578,495452590168531017),(1579,4685981954812607651913),(1582,9932873797),(1583,1035941177416278159),(1586,563003286044237904),(1588,141304357847136),(1590,572024229798355023),(1591,572013783632502857),(1593,2150190454793806905467598824349700),(1595,68726725271643),(1596,68726724976693),(1597,20771378196846996932004104412875571244),(1599,119989097659022580941733892),(1600,17614340000011127101951973209923690502),(1601,563017031214809165),(1602,262474118076930293647676858374),(1604,127008492937366),(1609,119860593524776),(1611,32040297805993102333558828),(1614,1153061707239112815),(1615,633902378359595182179548192902),(1617,981897982155915292),(1618,4612109407376003186714),(1619,508963388110798895),(1620,572024230469156911),(1622,490925348289396781),(1628,572010485164269597),(1629,123153825923159),(1632,572024780225306694),(1636,1013431426018943123),(1639,572024227046481959),(1644,277331515939669825596911108140),(1645,262460819450183661710485979152),(1648,37480611392548597034950684),(1649,37480611401557445557133340),(1650,436889300727111688),(1652,436889300593090577),(1655,4169401049959085973521),(1657,2150098844208105591414070947512326),(1661,12684927108),(1663,262463237855265752723526688774),(1664,77380587588826834210005192),(1666,328789163828887559),(1667,10805813278),(1668,3431418694817707868166),(1669,140754468741327),(1670,311994441502579288907440308268),(1673,124809201172684),(1676,77380587588826833874542796),(1679,139103053660200),(1680,1148557008704340130),(1685,727939572700690847966047551493),(1686,127008962584740),(1689,130306893562061),(1691,14905446626656480772125),(1692,1026935627428962436),(1694,32989308690452),(1697,125908712800453),(1698,887264655956156457),(1699,1747451636101980164),(1701,17614035657403322253988199937570127876),(1704,51683154124822),(1705,69825095983126),(1710,279253417023889449),(1711,571987392802971689),(1712,17614238568165740544017971682778382365),(1713,123155302629472),(1718,16980517089),(1723,65894242622850078675615876),(1724,1008859098928046103),(1725,8264573738419023700021),(1726,454896551404675113),(1730,16980336836),(1732,77380144857966263838302384),(1735,33853833920188962692194320),(1736,1153060609606910013),(1739,140202833838288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6145f481fd049d 0x102c515883f0422 0x1a3c08e8405056a 0x10c058846f180e) (w 0x1e5c3d2837b0a5a 0x10e1d887790f2a 0x12b41af82c306ed 0x84433881170cea)) (q (w 0x166423c85d30a96 0x12e425785ef0bea 0xdcc02184450a6a 0x1e543cb87a50762) (w 0x249c3ce40438ef2 0xb7441b89428163 0x45c3018412822f 0xc2c02187a90162))) (q (q (w 0x2c3ce87ad0f2a 0xc143f240438f42 0x34b44da869b02fe 0x2c6288874306e2) (w 0x1e5408bc6030ca5 0xc1401783f882f7 0xb741678329065e 0x144405887a302f6)) (q (w 0x78a017c79b0ef2 0x134412840b18a1a 0xb7432a417b8a1a 0x2cbc5b78a03060a) (w 0x1de43ca85c30996 0x303c0d141e3859e 0x9461db82170b32 0x1b741d782dd022d)))) (q (q (q (w 0x1e8c0c581e304a2 0xb3c01787a902f6 0x1e543d080430f36 0x2c3ce87ad0ef2) (w 0x1e8c0c18734805f 0x104c3ae8af705ba 0x1c843ca80e508f2 0x14c3d4800b0f3a)) (q (w 0x9fc1ec82548087 0x2d7457b840f048a 0x5b439080e508f2 0x4943ac87a30b8e) (w 0x14c3d480430f36 0x1e94005879d005e 0x1de43ca879f0f2e 0x24dc3ca402f8f5a))) (q (q (w 0x1d3c3d5879f005e 0xe9423a84ae805f 0x14e0f2802e8087 0x1eb43ca800b1199) (w 0xbc25388a100a6 0x177c5e38c3c80a7 0x45e182802f0c56 0x2d74010827f04a9)) (q (w 0x268410b81a706e6 0x1de412280e500d6 0x1b7425a846d0e42 0x45c1e483cf0f36) (w 0x129c3ca87970f4a 0x17f43d5802f0f3a 0x365c1cf80530f52 0x126c25a4021805e))))) (q (q (q (q (w 0xbc2538021032e 0x129c25a40218f5a 0xbc3d680210932 0xbe1a3803a8043) (w 0x2c3ce89390041 0x861ca8c5e8017 0x25ba01dc1850c15 0x142c1cc40538936)) (q (w 0x45e2e3857509a2 0x1144092c4950bbd 0x65e1ac890082f7 0x78e24a849b1539) (w 0x7962e385e10c31 0x175c116828104b1 0xc4c4bc859684a3 0x966660894684a7))) (q (q (w 0x26ec61c80cf058d 0x14bc3d842c387d2 0xd6622d81a0860b 0x1aba1afc0ef088d) (w 0xd0c06e422f845e 0x217439b40dd88ee 0xdde488884a86e3 0x96a1bdc751105d)) (q (w 0xba1cac11f160e 0xc345a34399893a 0xe962e785f91096 0x2e0a1d7c2631459) (w 0x258439b43b5829e 0x1e3c6be882487ab 0x10f437243d9978a 0x2094464878e895b)))) (q (q (q (w 0x8ec0b480c516ca 0x210411387fb11d2 0x17b44c38400896b 0x27341a444e7887a) (w 0x57430f43498d32 0x18241f1834882bb 0x1f6c4054527844e 0x1fec1ba88950a4e)) (q (w 0x149e41a86750fc6 0x202c02085af0691 0xafc51d82c709ba 0x100409484390206) (w 0x149c59e825b1812 0x14ec1b888430e6e 0x1c6c41784e713ae 0x20d40b8803b0cea))) (q (q (w 0x98c12f82270fc6 0x34c3c788c104d2 0x12d41358715028e 0xdea1a4c7fb1082) (w 0x238407d850d01b2 0x2dbc5d885c30b12 0x20921b8c327059e 0x23043c783710692)) (q (w 0x51c11387fb01a6 0x210425a826b0e2a 0xbe428282c68693 0x1c416343719772) (w 0xb1a1bdc0d101f6 0x3bc076809f05a6 0xafc556878e85a7 0x20bc5e2893f104a)))))) (q (q (q (q (q (w 0x22f221cc2d31506 0xfdc4128a591796 0x31441782bf059e 0xcac1c5825a896b) (w 0x106c25584b51b0a 0x10e404f807105f6 0x202c5cf82d31506 0x127431e44398056)) (q (w 0x10e41a444b58b92 0xe6412d43498ff6 0x13cc2e48c690792 0x27c20043999032) (w 0x124c22884c1063a 0xf6218ec2fb02a6 0xdda1ecc26b013e 0xf6438a86b308da))) (q (q (w 0xe64421831d110a 0xbe417982fb1082 0x20640a9832702be 0x21041ea8842863b) (w 0x11442ef43778056 0x31a43b3811f072a 0x54c18e880b06ee 0xb4c4cd411f9032)) (q (w 0x210439b89611016 0x11440928843174a 0xdde4b08840863b 0x124c39b880b0056) (w 0x11440928843063a 0x31a43b38394863b 0x11741bb43959032 0x113c0d9880b0e6e)))) (q (q (q (w 0x202c169842086ef 0x18c4420873712c2 0x27a169c15306ee 0xb2c195840100e2) (w 0xb4c12d83c908b6 0x47c18e83951086 0x1fec1a4881902a6 0x47e22d81fa813f)) (q (w 0x307204fc09f0015 0x27c3e041fb8456 0x143c17c8ad6813f 0xbcc24b839c84b7) (w 0xc761358c4a85a7 0x27121a4c3e91111 0x143c2fb43778aba 0x9dc2728126872b))) (q (q (w 0x312c0eb82408733 0xa2c44a41d784d2 0xb41a2439d8506 0xf560158804805b) (w 0x31321ecc02b1001 0x1a141464439888a 0x12540f2444f8cda 0x1dfc06284e689cb)) (q (w 0x2754273c17113ae 0x15fc17f83c68a0b 0x14ae1e784c88a4f 0x2fda282c52f0a09) (w 0x12b449d453794be 0x152e2d685f0895b 0x3a281c3970a05 0x12ea2b9c46308aa))))) (q (q (q (q (w 0x314352459385be 0x17be2378d508bd7 0x6822fbc26b13d5 0x31ea0d0c00f03c2) (w 0x3bc16345fd9266 0x92c117824e8c07 0x15fc5ad422f855e 0x117468084c88c17)) (q (w 0x180e3018ae08cab 0x1fa330c36f0985 0x89c157803b0c12 0x9a437a407f82e2) (w 0x1a6e11c8685855e 0x180e30180ed15c1 0x23aa332c3eb0cc9 0x196e29789050cb6))) (q (q (w 0xae2028c0511355 0x7122b9c5731992 0x7161e483bd16b2 0x15c2350c00f1aed) (w 0x258439645718026 0x332422a85708d5f 0x5c2b8445588c6 0x14ae0a6852a8ae3)) (q (w 0x1bc21d6c3ad0675 0x11bc63246cb9502 0x1a8600986a088df 0x1b7622b84650ae1) (w 0x1bc619385271a42 0x2ce421d80bb056d 0x141438640bb87f2 0x1bd61e485708877)))) (q (q (q (w 0x1a6e113869b0499 0x15c237fc66f1a8d 0x130c0d9871d892a 0xf3c38e452b8a56) (w 0x5560aa84c90986 0x1c761348cad0be1 0xba390c4931925 0x347c2ff47418b92)) (q (w 0x1d3e6a183f88e8f 0x34623acc9610e3d 0x2caa1a0c4570682 0xe4c46e475d9a86) (w 0x1d862e4849f10ae 0x2dc24e8d431715 0x21bc07a87e907f2 0xfa43b08d1f0e8e))) (q (q (w 0x176c01587830b92 0x302205bc73f0c4a 0x11240ca40f586c6 0x9f409141958f22) (w 0x4841fd84330c32 0x42c253826b112e 0xfa420e80d91712 0x2c3c884490b92)) (q (w 0x241c3c3410b816e 0x225c301893f05b2 0x2c13581c30f12 0x1e44224873f0efa) (w 0x17241f48b89016e 0x65408586290f1e 0x1c7a085c793016e 0x1e44085878306a6))))))) (q (q (q (q (q (q (w 0x1072085c793016e 0x9f4005886b01b2 0x18a41f785e10c32 0x305409541238b92) (w 0x7ac0b481470ef2 0x88c2a78277011a 0x2363c7873f06fe 0x18a42bc88611415)) (q (w 0x16942a48514832b 0xf1c1c482ff11ee 0x2346498579032a 0x88c37e86290246) (w 0x2363c7873f06fe 0x48e1b183231925 0x18542d285cd1205 0x15e42338c92832b))) (q (q (w 0x17243c88123032a 0x18a4590843d0f1e 0x1e3c39f837f0446 0x23637e808d08b2) (w 0x2df2091c0d31181 0x324c1f4819581a6 0x2340e1c49f093a 0x4c4435408d8dfa)) (q (w 0x7ae25784b90dd6 0xf1e3c082778762 0xfa450581e11811 0x10f41e3800a83c3) (w 0xec418982bf0802 0x3b435b81e10f02 0x2e1c5fa887105ba 0x51c2e483e901a6)))) (q (q (q (w 0x1bf4046871f0386 0x64a046c7930216 0x1e2c3be878117a2 0x30ec3b588948327) (w 0x2dbc3c3852f0cb6 0x70e3c5877d01a6 0x2c174871d1129 0x70c3c787350f12)) (q (w 0x9fc142830d0326 0xf842d782dd0306 0x104c57b824b0b56 0x219c026840f0bde) (w 0x1e2c3be847901ca 0x1e0c38f8b210f22 0x1e4c08586fd011a 0x42e2e083fc811b))) (q (q (w 0x1312046c08d0ef5 0x1e140a787930c56 0x115442a4193811a 0x162c3c981930936) (w 0x64e0468785029e 0x126c649836102c9 0x2343c28793092a 0xb9c5588c848387)) (q (w 0x1e4c31583b483c3 0x64c0e1808d0f0a 0x132424d836e8327 0x1e1431581c3898e) (w 0x492173c793011a 0xf241de8c9306de 0x49604687850f26 0xf1e24c83230cc1))))) (q (q (q (q (w 0x3143bc88bf0ef5 0x5541ee83610802 0x18ac0c986fd06de 0x162c3c980b70f22) (w 0xb9c092808d0f0a 0x2640f0824e82ab 0x1c7c3bd80e502e6 0x10f413e8a2f1012)) (q (w 0x1e0c0aa8bc7176a 0x1e440928781078e 0x1e2c173839f016e 0x1e4c04687850c56) (w 0x1e140a981930dfa 0x12542614099811a 0x70c1e1836f1926 0x1e14315815309c6))) (q (q (w 0x2643c78793011a 0x2344778782811b 0x2a143c840998ef6 0x23414481ed09de) (w 0x496319871f0ef6 0xdbc09287211681 0x4e2092c0990c66 0x14f416980ff0126)) (q (w 0x26742ae856b0a76 0x1e1c3c48791138a 0x1df45078a3b08ba 0xf4c38f82890f16) (w 0x125c1ba877b011a 0x364215843d0276 0x25c40a786fd0842 0x24e04c8633024a)))) (q (q (q (w 0x17fc44384f50015 0x173408087830ef6 0x212c30887910c42 0x1dea07fc08d0b16) (w 0x11fc21e80ff0512 0x3fe04680930f0a 0x3ec06c85570ef5 0x1b6c06980790016)) (q (w 0x4ec09e813f0dfa 0x1e1423f80ff0966 0x24e38f808d0126 0x2a0c5dc80ef0d6d) (w 0x1dec426808c81ff 0x49638f808d08fe 0x1e3c046885f0f11 0x324c0278aa28273))) (q (q (w 0x253c1808a8316b2 0xbec38f82890272 0x4943c28093011a 0x324a027c3e90ef6) (w 0x2d5409486b70206 0x10f412f86fd1812 0x14bc4ce8c4b063a 0x47c5e2800b0f0e)) (q (w 0x2340278153112e 0x4943c280930f1e 0x1dec3ac808c809f 0x13e02787830207) (w 0xcb208fc0c5117d 0x17946418487050e 0x173c5de896d138a 0x10ac0828c928253)))))) (q (q (q (q (q (w 0x1e0c5cf845d0c62 0x41602787910c42 0x18843c18897110d 0x32043bc414f809e) (w 0x30ac04b88ad0ace 0x1043bd8289140a 0x1c7c23f87a7029e 0x4143c2878b0efa)) (q (w 0x18843c182b30f0e 0x234049878f009e 0x2e342898ad4812f 0x24c17980ff00e2) (w 0x53e02786210f06 0xa2407f88ad0f11 0xff438f82d108fe 0x24c3c788970ef6))) (q (q (w 0x18843c183e9011a 0x24e02781050f0a 0xb3c07fc2f31729 0x347c0498009029e) (w 0x18843c18791012e 0x2043bd404f809e 0x24e596808c8103 0x235425780810015)) (q (w 0x13c3c083b10126 0x73a040cba10dfa 0xe8425486730d8a 0x25e16781b48127) (w 0x225c23689bb1629 0x92c06c8447083a 0x1c7c144800b044e 0x25c2082c3e90b96)))) (q (q (q (w 0x54c14481390c66 0x26ec38f8791011a 0xdbc1fd413987d2 0x1bf209cc3e90272) (w 0x1de406982271232 0x2a7a09cc139018a 0x112448a414f88ea 0xd1c24e827282ab)) (q (w 0x64e2d9871c82e7 0x165a0dac0d506b1 0x20e20e1c567146a 0x18bc12e41e18056) (w 0xcb41d8837283db 0xeac18d424f912a 0x2d4208425d832e 0x18ec0fa82090b0a))) (q (q (w 0x320c0ed830f0622 0x28d465481c30a72 0xe1c2e781b10ace 0x2d6157806900c6) (w 0xe7c23684c11029 0x1bb40ee820302a2 0x6c6035858b1436 0x19dc3d8815b03f5)) (q (w 0x112c2af88f304de 0x18ec0cb8c830756 0x10f40d88539049e 0x2d441f8c4b133a) (w 0x18c1c385cf0c0a 0xa3205ac2af00d2 0x6dc07181190d0e 0x103c18783730ce2))))) (q (q (q (q (w 0x1204206884b097e 0x1a405a833907c6 0x9ac00540b5855e 0x13cc31583228363) (w 0x70e0778a82836f 0x34120edc1f703fd 0x157c08a41f78422 0x12141ce4115899a)) (q (w 0xa9418c41ff891a 0xa1433a420386f2 0x190432880eb04fe 0x119c2b84007800e) (w 0xa0432f40eb88b2 0x93e06986648413 0xfac005867f07f5 0x228c15181b284df))) (q (q (w 0x6240fb4273894e 0xcec331864302f2 0x174429a85910d3a 0xe6c2f985f5018e) (w 0x117c40681798e12 0xdd4139843d08ba 0x201c26a88990ae2 0x8c062858b0f96)) (q (w 0x1ed445e82270472 0x2034318865483ef 0x162c45188030cb6 0x129c3da88bd018a) (w 0xa363188ba284e7 0x201c21e845f02f1 0x5e601182270f96 0x145c12884f1192d)))) (q (q (q (w 0xa7c2748d5f015e 0x17cc29685350f06 0x173c2fc8c4b0b6a 0x18ac368880f0082) (w 0x6cc1f085c307da 0x1e6416c817907f6 0x15c41ba828d101a 0x9cc26a889903ee)) (q (w 0x31411c81690046 0x228c4038227117a 0xc2c2c584a70f6a 0x114413740af8016) (w 0x15c2057c7b5015e 0x55e31881570366 0x1d020bcc3bd0de9 0x131c5988179129e))) (q (q (w 0x2cdc1b841b38932 0x33ec27641f785f2 0xfe420085c301aa 0xa3606a891e84e7) (w 0xb9e229858b0ae1 0x124c18ec6331681 0x20cc3158740865b 0x364196886b0c02)) (q (w 0x1eec249863d0016 0x1234617432d929e 0x8b44858ca909b2 0x20bc12585ad0b62) (w 0x36418e8289103e 0x2ec17d87310836 0xfe41fd8833057e 0x1d8c19685b70b92)))))))) (q (q (q (q (q (q (q (w 0x10944a784930f76 0x2ee15782b307d2 0x15744e2815f1061 0x15439882d30512) (w 0x1eec1fd80b90e0a 0xc0417988331816 0xfa43ed8421077a 0x2e405d82e68173)) (q (w 0x45205cc3e91112 0x147429886730d2a 0x2ee246848514b2 0x4a08acb291089) (w 0x8b617d84211336 0x19241fc82b701de 0x2e41f48c09019e 0x2e61f483fb0692))) (q (q (w 0x20ba159c26b1229 0x20c4419881f1636 0xa2405d88ac85cf 0x210a05dc7391082) (w 0x1f0a08ac829022a 0xc763dc87c11652 0x114400b80ed0841 0xb2196c0b908b6)) (q (w 0x2dbc016c32b16e6 0xb219cc3e9059e 0x1c94397402d87ee 0x14bc04f4347904e) (w 0x4541a380bb14b2 0x1f6c1858403063a 0xafc1938339055e 0x157417383e907fa)))) (q (q (q (w 0xb44163805505a6 0xc0419c802d07fa 0x22143ed8421092e 0xfa4193857102f2) (w 0x116c228845d087a 0xdda05dc32d0172 0x15439882d30512 0xb41fe82d10e0a)) (q (w 0x20c441987bb0ec6 0xf4c19680b908ba 0xc0421087db0176 0x1561f482f3092e) (w 0xfa401688750689 0x1545c6864905e6 0xf4c19680b9092e 0x6c42f9402d8176))) (q (q (w 0xae409a8a130b9e 0x158c0078c531946 0x117c196802d0026 0x10f422e845108b6) (w 0x4a2016c3e90172 0x84c124405597a6 0x2ee5a389c48173 0x17242f0849d0c29)) (q (w 0x68c0e98c4a822b 0x1ce2094c16b04d2 0x62c05c41358056 0x9f464e895a8173) (w 0x6f41cc41a38172 0x624070824c8363 0x74e0b587f8837b 0x126427983630bbd))))) (q (q (q (q (w 0x1c407780fa8427 0xb9e1ae853e85a7 0x54425c83b30dcd 0x36461842f38276) (w 0xcb6426872a863b 0x7f60fc81fd11b5 0x1c2219cc2110b2e 0xd1e06280d3117e)) (q (w 0xb9a1a4c76b0239 0x6bc50c8c7902e2 0x1be40b5800685cf 0xd7611388bd0472) (w 0x1b9c2a68065000d 0x834112880d184a 0xd7412f82ab0d4e 0x6f439e80db1006))) (q (q (w 0x201c0c58c1b11fa 0x19611386290f96 0x17c45f2852d0fad 0x20342e6825f0472) (w 0x15d41f38c350556 0x1d5c0328805136a 0x1963c182270c52 0xe7c28483150fdd)) (q (w 0x16842d284cb0a1e 0x19e4012852d09ba 0x11440b85c7003a 0x45c4018be517e6) (w 0x36c0c181850aea 0x6f41258249100a 0x9f414b82931836 0x2c113878300ca)))) (q (q (q (w 0x1cac31487cb100e 0x2f9402240658f6a 0xa4c1248117030a 0x1e0c3e5880704fa) (w 0x22ea08bc7b5044e 0xf9c61a880d0b9a 0x18a411381bd022e 0x2c2ba87b50f06)) (q (w 0x51c38488a30e56 0x5bc003411780ca 0xa1406d804502d6 0x89c60d88fd037a) (w 0x45c402818b0016 0x1c2439587cb100e 0x1ed43c18065028e 0x45e234861a80cb))) (q (q (w 0x202a124c25f11d1 0x34c5b7406580ca 0x2014176895c852f 0x1b74696869906ea) (w 0x203402081691a6e 0xd1c368823d117a 0x2cbc3118709018a 0x89c403829716de)) (q (w 0xc562c587d30616 0xcac34b839f1859 0x11ec16e804b05da 0x15f42f284fd11fa) (w 0x12e185855f0316 0xccc1b188b71539 0x20142868097065e 0xc541f585890096)))))) (q (q (q (q (q (w 0x1e0c3ab88071abe 0x12e3e982cf0616 0xfa176c0f10551 0xfe0be84ed03d2) (w 0x1c3a0bec2ed193d 0xec0c4818b008a 0xbb20f4c22711fa 0x2d7c3a242ed87d2)) (q (w 0x10542af85cf1432 0xc563da87bb0f86 0x131440288d31025 0x23f40f4818b028e) (w 0xf84157878d062a 0x54c25241e987d2 0xf40f480d901f6 0xfac2ac84ed02d2))) (q (q (w 0xfe2e1803f087a 0xf643da804b101d 0x27c01f87d10056 0xbb416e830b009e) (w 0x16ec2e083e902fa 0xbdc1aa82b9175a 0x143419e832b0722 0x1f4c2c483330a22)) (q (w 0xfe0058113059e 0x9644ad8a4b0f6d 0x2da430d803d0abe 0xfa4154804f0532) (w 0x20c2025c3f501f6 0x27c025870f0296 0x161c0b4843d0616 0xdb4276817f0372)))) (q (q (q (w 0x1444233846508b6 0xc2402d81ab05ba 0xcac199850d07d2 0x2c0898589059e) (w 0x1f4c1f5803f0d42 0x152c3e1404b8b86 0x1f0a02dc8bd0476 0x23f20a5c70104d6)) (q (w 0x352a0bec18b01ca 0x9840d5c92d03ea 0x20c438b818b0172 0x2e20f4c16f101a) (w 0x9ac387818b0356 0x148c0f4834704c6 0x13c113889102de 0xfa406283e10296))) (q (q (w 0x14b42a880c500b6 0x12c5d6820f01f2 0xb7401f86a10016 0xb3c199832b0a1a) (w 0x44c2c483eb0b86 0xd8c235403f8fa6 0x187c14e81b08097 0xe24007405b8c2a)) (q (w 0x51c078837a8173 0x44c0e2804b07ea 0xfac1b186a1077e 0x3c61f4803f0fa6) (w 0x279c30a829b0c3d 0x16c0bf41ab895e 0x157c276803d006a 0x85c2cc85970a5a))))) (q (q (q (q (w 0x1e1440988190dd2 0xe2c05880f10356 0xefc1c683c10712 0xfd41b1804b0d42) (w 0x17042dd82cf087a 0x7141cf83e90b86 0x1f4c1f58113007e 0x1f642d88a32806b)) (q (w 0x20541358b0b0476 0x1e1440988190e16 0x16c451987d480b7 0x90411d816b02de) (w 0x3c61088ca68163 0x6ae2f68769107d 0x1b541a883c10d41 0x16642378217112a))) (q (q (w 0x1c2442480f10356 0x2c4135826304d2 0x5520f4c39f07c2 0x7a438a415584d6) (w 0x46c0aa870f0dfa 0x1ce20f4c39f00b6 0x35820fac4b9027a 0x9840fa820f8882)) (q (w 0x2c2c42480b101e2 0x1e4441887171036 0x7a441c880d1082 0x314288850d0082) (w 0x2eb404b80f90576 0xabc16780351812 0x7141cf83e907c2 0x1f4c1f58113007e)))) (q (q (q (w 0x1f1c16680b8806b 0xcd204bc5c3065e 0x1a8436e836504e6 0xf205cc3eb0b82) (w 0x85c2cb86250abe 0xf543c1880b0dce 0x170c27683e90056 0x1b9c10b89a8838b)) (q (w 0xac1ea87831016 0x13b40e288dd007a 0xf61f485c30b76 0x1e0c40586890dcd) (w 0xf429681c58056 0x2e41c683c10716 0xd404b85110a1a 0xe7c2c483e9059e))) (q (q (w 0x1f4c1f58113007e 0x157c40740358016 0x85c12f8597146e 0x202c373852d0162) (w 0xac1ea81c50f06 0xd8c08d83df10fa 0x554406403d873e 0x166201fc8010e12)) (q (w 0xedc10b80f10356 0x1bf438a86d50086 0x24540aa82630e1e 0x1c5c1db895e8087) (w 0x10e02188410de6 0x10c02dc05b1035 0xcac17b86dd007e 0xf6020843d007a))))))) (q (q (q (q (q (q (w 0x116c5ac8a070ae1 0x1c459782cf0cf6 0xd431187d3058e 0x25e1e08a068087) (w 0x11e439c81550ded 0xca058c13b0966 0x336a02bc32b00ae 0x1c3c37e871501e2)) (q (w 0x24540aa826304d2 0x12e425784790e72 0x2f7c0588057073e 0x25c36e803f00b6) (w 0x314157803d013a 0xf60388041087a 0x12a01fc50d05f9 0x106c19586dd0862))) (q (q (w 0x1c407782fb01fe 0xfc5b7800b007a 0x1f4c163804300e2 0xd414b8b2f0c46) (w 0x1c415c403d859e 0x12e201fc3330652 0xacc385404394ea 0x4c22b8043069a)) (q (w 0xa5c18584d500e2 0xe7c21e8b6f018a 0xf5c1e98b2f06c6 0x188c288803f077e) (w 0x2c01e81130fa6 0x11aa021c2cf006a 0x10c1a582bd09d6 0x144401f836307a6)))) (q (q (q (w 0xa5c5978623007a 0xb3c08987d3006a 0xfb41f586a0806b 0x10e2dc8aa0807b) (w 0x188202bc065101d 0x41409c405b8206 0x2340af87910ef6 0x11c32140978132)) (q (w 0x26623f87a6808f 0x27604b81250f09 0x1e0a058c4670115 0x2743c8805b1742) (w 0x3bc5bd8b888173 0x21dc5878aea81e3 0x2ce444b80f10b6e 0x2dc1f483fb07f2))) (q (q (w 0x2043c78101099e 0x16c3c180970f0a 0x1c7a02dc09d0f22 0x23402d843d1972) (w 0x25c3c280b90dfa 0x168c2cc404f809e 0x28d40f7832080b7 0x236c024886a8103)) (q (w 0x18b41a085708093 0x259c22e8035178e 0x41a046c63102a6 0x342a04bc0c304ea) (w 0x17740ab409d8c62 0x35b40a986310bfe 0x33c04a40b788ba 0x15c401e89df1376))))) (q (q (q (q (w 0xa3459a83dd0122 0x9ec4de86550992 0x54c22e80b704ea 0x18c404e8d6d064e) (w 0x15442b8403d811a 0x24613f886c811b 0x2561438ccf11b5 0x27634f83bb07b5)) (q (w 0xde42b484870701 0x11cc0a48242816f 0xc4c00e80468173 0x94400140478636) (w 0x22f447480c90222 0x173c43985f9012a 0x1f12001c26b044e 0x22e2061c7c3133a))) (q (q (w 0x6f439540f1887a 0x934063835d01ff 0x89c45e818b1836 0x97c3e588070f6a) (w 0x16041ea827b0e12 0xbcc02d41018eae 0x6b401a87ef0762 0x200403286250eae)) (q (w 0x10f451b852d007a 0x3fc022405b90f6 0x201c02d8be50076 0x89c59087090f96) (w 0xba02dc1010f6a 0xbe2e4837f03ca 0x1bdc380884d0e31 0x406324876281ff)))) (q (q (q (w 0x1b62081c9090d95 0x2c0430f410592d2 0x44635787b6820f 0x124208dc4370201) (w 0x17cc20684430896 0x13ec2b085a90b5e 0x4960c582e512b6 0x1384055838f0135)) (q (w 0x1cc0a881b90442 0x4e6231864c8137 0x17ea0a4c1c10e71 0xb6449f415793a2) (w 0x1ee401a87b28357 0x119422b8012835b 0x28ac092815a8373 0x19aa092c26b0122))) (q (q (w 0x23f41d181cd0812 0x18d434283390d1a 0x18240b781711a96 0x98c1f183e5044e) (w 0x9743af8316838b 0x205c33a8069004a 0x98c0e288910076 0x16ac1f283e301d2)) (q (w 0x89c2a68609055e 0x16d42e8869c81d3 0x291c0ad82df0756 0x940c583170636) (w 0x30820e2c0690df2 0x17442f4869d0756 0x31dc29b41cd8b9e 0x16d40ad852f1262)))))) (q (q (q (q (q (w 0x10444d2837d039a 0x71431d8119048a 0x19c433a86770d9a 0x224401d88e91432) (w 0x716113854d0c12 0x16d42e785911585 0x24b40ac86cd0336 0x89c6a586710cee)) (q (w 0xad20e6c17102de 0x17cc2a98535084e 0x24463c8a2b117a 0x89c30482630ba6) (w 0x84418781a683cb 0x7940e68339030a 0x89c2a682af05ca 0x7960b8816f01d2))) (q (q (w 0x312c63c823703a9 0x20dc58e881d0a5a 0xabc16e82e51026 0x5c44088169102a) (w 0x18a40d1881282d3 0x9f4104881d0152 0x1a3431b819d11b6 0x104423680df0c6a)) (q (w 0x5bc0b88169081a 0x89c3048815055e 0x1d4437c81188347 0x169a0eac2af0316) (w 0x15d402e89b50712 0x1762858629106e 0x12ec4ce874d0899 0x19dc358881d097a)))) (q (q (q (w 0x9f46bd41e9902a 0x1d6c4da86290556 0x56c29d87b083df 0x163c20281970b6a) (w 0x7a42e782df039e 0x75440981ef103a 0x19c438586cd028e 0x2864022867704be)) (q (w 0xabc448803b11d2 0x1534304858b102a 0x17440e415b844e 0x204c0ce88db0412) (w 0x5a43468a030c6e 0x20442d783e50c6a 0x56c0b781710346 0x205415784030c12))) (q (q (w 0x56e18582270eb6 0x2f4285894517d5 0x308c06d890c817b 0x18fc32580cb0e5a) (w 0x5c440a8a1904d6 0x35f412f822717e6 0x7b41b185a48197 0x1d42348beb0aaa)) (q (w 0x1d6c4da85c91386 0x1d62ba8629022a 0x5b401d854d0195 0x1422065c171044e) (w 0xa4c2df842300b2 0xbfc05488d910c2 0x18a42e38575093e 0x1edc065800a80b3))))) (q (q (q (q (w 0x1d440d804f0b8e 0x1fc44da80bd1022 0x45402c8beb0a0e 0x1663ad85750c52) (w 0x1cb413e886d0015 0x1d63db80591002 0x60c3db80e515ed 0x11b41c8872d1326)) (q (w 0x18a42ba80750152 0x2a425080591002 0x171c03a86170bc2 0x16602c86290aea) (w 0x2ac21a8363001d 0xa9c09581270142 0xaaa03ac0830546 0x13fa041c62910a2))) (q (q (w 0x8c05640ab8706 0x1ed205ec049015b 0x17ac1fe40cb8056 0x1ae415b82bb0da6) (w 0x166c58e4127809e 0x172c4cf8501115e 0xb1c080863302a6 0xadc0b18a7b057a)) (q (w 0x5b6285810082d3 0x5a616382b702d2 0xb6c22d8bab058d 0x5a601681691a72) (w 0xf435e84f70da5 0x65e15b81690da2 0xd840cb8d970eed 0x4020cbc2b706ce)))) (q (q (q (w 0xaf4334859b17b2 0xf4c16d82b702c6 0xb6c0b682c7032e 0x65c15b82c707a6) (w 0xadc0b682c68347 0x22bc281856283ab 0x4040a984c9098e 0x18cc15b816303aa)) (q (w 0x1d0a0d1c1a3058e 0x6402786d300fe 0x68c35c82db113e 0x1b4415b86b5058e) (w 0x13a03fc19702d2 0x1d5412f800b0f92 0x1d4a0b4c2bf0c5e 0x5a40a886bd0256))) (q (q (w 0x33a412f80c50db2 0xdac02788c917e6 0x89c35d82db06ce 0x4043a186d3072a) (w 0x1d2c15b82bf058e 0x1b620b4c6b900fe 0x1aec16d8ce90162 0x640a380d304be)) (q (w 0x1fc3a587c904d6 0x1d0c15f86b9009e 0xadc0b4802b0d7a 0x3741a1826c8163) (w 0x16bc058830b0236 0x1ec426e81d90a76 0x5c401586bd0f92 0xffc3248743009e))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c15b82bf0d6a 0x2c60b486b900fe 0xcec2c280b3008d 0x111421f8093046a) (w 0x874296899d1896 0x1d0c07b8b1d0b9e 0xb1c26a86490202 0xafc15686b507fe)) (q (w 0x1d2c08986bb14f6 0x11e15b80b100fe 0xc4c377869705e1 0x24c44a869f0636) (w 0x267463c8445087e 0x173c0eb821d0a5a 0x1d0c07b8b1d009e 0xb1c02386490202))) (q (q (w 0xafc15686b507fe 0x44c35d84d514f6 0x1fc3a580b1056e 0x11c0b08100808f) (w 0x24fa023c0b1056e 0x5c413c86d3182a 0x11c26b86b90e86 0x49c03fc6bd009e)) (q (w 0x1fac27640938016 0x24fc06280930a8a 0x2c01586d10da6 0x1af402382bd058e) (w 0x2c600b86a08127 0x1fa06ec3d302f1 0x12640f1407f802a 0x44e07684f881ef)))) (q (q (q (w 0x86206bc0d70341 0x17240b9411b867a 0x58631c8572824f 0x180a0b4c5db0c0d) (w 0x147c6864173864e 0x65e28e8cd882f3 0x235a04dc0090135 0x147454a41a18a3e)) (q (w 0x5360a6852a8347 0xba040c1f30101 0xba405b402f90a2 0x7560b78d4a816f) (w 0x24a003c2af000d 0xcdc13641d78c8a 0x78e27384ac83b3 0x1b220f4c58b047d))) (q (q (w 0x160c06c80f71866 0xcfc15d82b9083e 0x36444041ed8806 0x11ca0f7cc33109a) (w 0x4bc13f8137050a 0x89c60d88fd0a9a 0x74c62541f38316 0x7cc39341d384d2)) (q (w 0x7d604982ad0d6a 0x7b40f785c90d91 0x24c0fa874b0e4e 0x62c28886bb068a) (w 0x13c28587050da6 0x1eba0f6c00b058e 0x7b60f68047057a 0x1b4a0f7c5c715f9))))) (q (q (q (q (w 0x2c02781f58e7a 0x7bc38280350d72 0x7be15c82bd058e 0x7f423a867d159d) (w 0x7cc2a685a9125a 0x62c4ad89851836 0x89c0c882e51406 0x64082874a8323)) (q (w 0x24c0a3815302a2 0x89461486d8820b 0x13c0b882c7041a 0xecc09f8bb68413) (w 0x594069874b0802 0x2245574219808e 0x8640d8845908ce 0xaac00c852708d2))) (q (q (w 0x7d412f826b0e0a 0x1a9406284ad0802 0xb1c04986290e4e 0x1b44369804f008e) (w 0x86655e81ce8363 0x1b340b2874b06d2 0x14ec33a86770032 0x286439e826b0bda)) (q (w 0x17e401d84ad03c6 0x8240d886c90b9e 0xffc35a82ad02e2 0x89c0278093008e) (w 0x1eba082c6d3020a 0x41435c81ed02da 0x1b4415e8047058e 0x172c5a58be0820b)))) (q (q (q (w 0x1c142008a3b14da 0x1ae45f9873d018a 0x41435d8035005a 0x13c15e8047058e) (w 0x41636886d3044e 0x26120b6c4ad0125 0xab4369819108ee 0x1ebc28587050d6a)) (q (w 0xd435d82bd008e 0x414049804f058e 0x2c2c0b78c728323 0x9ac06282410476) (w 0x1d2c0b2801907fa 0x1c1415d82e50322 0x1aec3d7850b0202 0xb1c35a82ad006a))) (q (q (w 0x13c04982bd008e 0x12b40274101820a 0x6413581010d72 0x646049804702ca) (w 0x13c08081f50d71 0x58c17a834e8363 0x1b241cf891a82c7 0x143c0b181ef007e)) (q (w 0x3e4460843d08b2 0xfe0698047058e 0x142415582050331 0x23b431485c7136a) (w 0xae415e82c70d92 0x682023c34b067e 0x3e64eb853b06d2 0x13fc2f682151809)))))) (q (q (q (q (q (w 0x1bbc5e981d901f2 0x6ec258811681f3 0x11c31485c70aea 0xfc35d80f90d92) (w 0x640a381b10e0a 0x286412f826b04d2 0xab40c8874b02da 0xb1c04983ff0d6a)) (q (w 0x1ae40b881050806 0x66005804f0202 0xfe0eb84990d91 0x6a40d286a31b1d) (w 0x5fc2ce84ec808f 0x146a049c2230f5e 0x3e611c85250b66 0x5c009800f0031))) (q (q (w 0x1eec42d87b2802f 0x31c00141018f6a 0x1cdc1358265117a 0xe50e87390e66) (w 0x1fbc405826b015d 0x4163188633101a 0x9fc1428325009d 0x22f443680c9018e)) (q (w 0x211441e873b04d6 0x2c15781050006 0x41631586330c62 0xdd40c5854d0399) (w 0xfec058804f07c2 0x23a4414889904de 0x18cc42182270cb6 0x18ac41e8631108a)))) (q (q (q (w 0x45e00580d308be 0xdd402781e50389 0xf841f580b10822 0x97c09583fb06d6) (w 0x9fc14288fd022e 0x59422f80d310da 0x20f439d871901ca 0x210c422880f0ffe)) (q (w 0x2c0a982af094e 0x41431586330c62 0x16d426a81588163 0xdac01b83e105b6) (w 0x98c09583fb0ce2 0x2d4027411784be 0x10b418d8251016b 0x312c43985350b1a))) (q (q (w 0xe1c04a855f022e 0x34c2fc8055057e 0x1bdc2e7816508be 0x1ce439987370e52) (w 0x25611384a7143a 0x157c2b385f9022d 0x117c06989c5015e 0x1c242e7828902ca)) (q (w 0x20343f7872b1016 0x4140588095100e 0x18cc0a9800b044e 0x29a058c2af0c62) (w 0x1f406c802900be 0x4ac43382350466 0x34c22f825f022e 0xc6a014c165057e))))) (q (q (q (q (w 0xa4625858d016a 0x54c3de8165057e 0x1ecc499896d04ae 0x1f0c31587c50b9e) (w 0x2c31987c10c62 0x17cc221883e8053 0xa4380814b1896 0x1594499867101c6)) (q (w 0x212c4b6828b0506 0x1c8c2e7800b0916 0x1f0c3de87c50f82 0xabc05887b50f66) (w 0xa631586310c66 0x34aa03ec9330ce1 0x199c071800100d2 0x315c21f83a48003))) (q (q (w 0x341c04a811108ee 0x1ccc39180030dee 0xabc2c5802b0e72 0x175403e4003870e) (w 0x1dec24580010a72 0x77406587c3097e 0xc24588690f4e 0x18141578403070e)) (q (w 0x1ca450e87b28007 0xac3fe40038006 0x1f62af896d04ae 0x1ce439980550e45) (w 0xc2af82af0056 0x154245807c80ab 0x33c00c40038006 0x14456b801880ab)))) (q (q (q (w 0x14342688207071a 0x14617c85cb14d6 0x1f606c85570f6d 0xb7406c86530f6d) (w 0x49c5f5885716f2 0x20042e483e91026 0x119c16a8400812b 0x21ec3b084de814f)) (q (w 0x97c135881b0c4a 0x189437840b187d2 0xb6430984b4816b 0x2754408893f0242) (w 0x16440c80b51036 0xd7c6b1870b0162 0x234451840b187d2 0x256c501855d0b62))) (q (q (w 0xd43f840b58316 0x1f603e872c81c7 0x2e245c681b910ed 0xe5c6c4410587d2) (w 0x15142a081050946 0x1465dc8050820b 0x1cb2088c3e91625 0x2042095c7b7050a)) (q (w 0x21404d40e381c6 0x4ac6ae87b6810b 0x224204dc04f0016 0xa3a013c027004a) (w 0x1b8c63c812b8cda 0x3a40e241638a5e 0x22f413181d482db 0x5b43f8417f9122))))))) (q (q (q (q (q (q (w 0x945238811006a 0x20543e780450d36 0x26c20183d91036 0x18da012c2270c12) (w 0x14d414f87f105be 0x31e451780350d1a 0x6744088635102e 0x940b8816f03aa)) (q (w 0xf6440d88150f9e 0x89c304809b0806 0x794071402591fa 0xf6440d881502e2) (w 0x7145ed40e38806 0x10441be80e31432 0x94063824507ca 0x182404d88150f9e))) (q (q (w 0x100c1ec881b0a9a 0x6fc0e64025844e 0x66c131824507ca 0x9444888bd02fe) (w 0x13c2a68d7911fa 0x26c40a87cf044e 0xf6440d84f10016 0x207402c88190806)) (q (w 0x98c69e40259976 0x10441be840e81c7 0x2864345833a8323 0x1eda0ccc83f0a6a) (w 0x16bc0924025804a 0x56c3218a031032 0x5bc0ea80ad05ca 0xd447488bd0fe2)))) (q (q (q (w 0x37c2a688110cfa 0x306c304873d01ca 0x20543e787b7044e 0x204c005809b1976) (w 0x100c1ec881b004a 0x26c61887b68137 0x13c01288130016 0x25b432386e0804b)) (q (w 0x13344ab860f10f2 0x5d426d409b8b9e 0x18410d41258a7a 0x31c12a88e3034a) (w 0xec1338261008a 0x5dc6be817117e6 0x30c40274061844e 0x5bc37c889082b7))) (q (q (w 0x306c2a68007800e 0x36c07082270316 0x2054396804f01c3 0x56c20180591026) (w 0x16600580591026 0x1eda0adcd4314dd 0x1fa02cc81b00b2 0x1f0a03fc00d0022)) (q (w 0x43a0bac27d0d5a 0xe444c987c3138e 0x30d405485e10942 0x15d4032847902ea) (w 0x5d61f48b92821f 0x16941b1836107f1 0x2d3424f8d130a9e 0x14244c985bf08d2))))) (q (q (q (q (w 0xfa4181811502ea 0x26d42e38575021e 0x1f0a087c73900fe 0x1941728479126a) (w 0x12c04985a480cb 0xfe4265855d01a6 0x280c4ad854716fa 0x1f0c0098d4305ba)) (q (w 0x3bc0938b79083e 0x1ff403285c907d2 0x20c40048827006a 0x1c6c3e14009821e) (w 0x20e4032c00b0027 0x141c08a8c528127 0x20c203fc07f0aea 0x1f6c413807f00ca))) (q (q (w 0x19641c87fd006a 0x2c3e1831d0221 0x1fe2e488310616 0x46c38b8061104d) (w 0x1aac5bf800f01ae 0xfa441c87e70016 0x1c5c0628460801f 0x46c413806117e6)) (q (w 0x2c1138b7918a6 0x3c1f488390fce 0x1fc2ba81150f86 0x280a007c5c900ca) (w 0x13342e4841f05ba 0x19406c88fc80cb 0x169a032c3e90316 0x21ba03fc5790646)))) (q (q (q (w 0x5a436e849d011a 0x1874381408d8b3e 0xba06bc5c90932 0x5cc2b883dd010a) (w 0xc9c0db84f30426 0xe4c06b402f8932 0x12641f48b870c36 0x182c272857081af)) (q (w 0x138c0bd801682d3 0x34cc2d2417582a6 0x12c4563845b079a 0x12642e085e3002e) (w 0x181405487490c16 0x5de2e385750ada 0x211441881490f85 0x5ee27180168293))) (q (q (w 0x130c1e18451002d 0x6760a98b4509c6 0x5ee4b881c702f5 0x25c44b98139002d) (w 0x114406e413982a6 0x126c0ba41a18986 0x6c624d8b44834b 0x5a0d0c1a1098d)) (q (w 0x1d9c0d0849b092a 0x9601288008343 0x22420dbc3a108f9 0x9c4ec801f003a) (w 0x170416e80b4803b 0x3642e4841d0836 0x514045401f9862 0x18c17183188117)))))) (q (q (q (q (q (w 0xa140ed40638746 0x89c0c281fd0422 0x54c0d9802e816b 0xa14338402f8c56) (w 0x2e20a2c22f04fe 0xec02240b98eea 0x38461841b3844e 0x62c06d800681c3)) (q (w 0x89c0de8c1b1862 0x7ac2f6876a800f 0x1a5c4f188e905de 0x19c433b81d501d2) (w 0x30c449a8245081e 0x2d404883530bde 0x153430480e508f2 0x205c0bf41b9844e))) (q (q (w 0x1b20ddc2270c12 0x1c4c0bf406d82de 0xaac0cd8248837f 0x21b4072827d11fa) (w 0x20fc2ca41c5841a 0x12e20bcc48302f2 0x75e188806b0286 0x3e20edc2270a99)) (q (w 0x2e2408340f982e2 0x41e1f485c9170e 0x620f6c457002d 0x3600a800d0022) (w 0xfa43e186250ec1 0x108c06082308023 0x134c14883930b8a 0x167c3128a1511ba)))) (q (q (q (w 0x341f485c90bb6 0x2dfc36e8b38802b 0x572060c3e902e6 0x21ac47e827d0306) (w 0x15fc17f842301b2 0x22520aec3e90b92 0x2cea0f7cbf70736 0x23f413e81830086)) (q (w 0xd7c20e80d90496 0x89c51d83e90b92 0x68c63c404382ba 0x30c4418415d835e) (w 0x107406c80150022 0x2e245c38307009e 0x252a008c3e90b92 0x48405f8037028e))) (q (q (w 0x41c30d85e30216 0x1074076801901aa 0x2e241838393024e 0x562e48b8707d2) (w 0x1f043d98cef0dbd 0x9f4234886b09c2 0x6406c82dd002a 0xfa45c4841d01da)) (q (w 0x17245c38021009e 0xcf404a80110bce 0x2e1c0278403060e 0x188c1f485c91712) (w 0x10745c480ed0032 0x7aa008c3e90b92 0x1ce41d888e718ba 0x563fe87c31082))))) (q (q (q (q (w 0xde3e085050f71 0x14143f9819f17d1 0x1c5407583fa812b 0x157404a882500c2) (w 0xdc47e80430416 0x2dfc06082af002a 0x107406c8b8705ba 0x6ac28c85c907d2)) (q (w 0x28ec027817301aa 0x141440d40158022 0x6ac00a88111032 0x13c060817301aa) (w 0x18c32040118022 0x28bc2ec80c70cea 0x9ac22481550bee 0xc1c28a807e802b))) (q (q (w 0x2dfc08a8aba806f 0x2a9c11180370aea 0x6406a81ab0c52 0x2e1c20e8b8901da) (w 0x3400883e90b92 0x1f0c00f88308023 0x3b43118018803f 0x172400888c71712)) (q (w 0xb0a008c00b07d2 0xfa430e87c30832 0x18ac0bb4037801a 0x9f40e4801f005e) (w 0x364027803710d6 0xed200fc01103ce 0x12b43e0814b0c4e 0x3540d587b90a0a)))) (q (q (q (w 0xfa430e83f10032 0x2a401740378bce 0x21ac13e862b01ae 0xb42e4801f006e) (w 0x13c00881e701b2 0x2340ab40118016 0xb6069808a803f 0xc7c2328625003d)) (q (w 0x7e00683e90bb6 0x2102017c0d50031 0x5c23688d5003e 0xde008849f093a) (w 0x100412f8d45104d 0x10e069802d02b6 0x4f4379871701d6 0x11b400f873916c6))) (q (q (w 0xdc24f849d002e 0x209201bc04f0022 0x56c200825f1a8a 0x10f438a80d3005a) (w 0x12dc2598ab90206 0x127400b846d11aa 0x13c1858011093e 0x3ac37d402d806e)) (q (w 0x18e008849f07d2 0x12bc386843d0e9d 0x1fe38a83b10a0a 0x4f422485290e6d) (w 0xfa4031807e8117 0xb4045849d093e 0x44236804f006e 0x10c00b402d8016)))))))) (q (q (q (q (q (w 0x240498830806f 0x1264533800f021e 0x5c18f87390b16 0x1814008849f093a) (w 0x1bda004c04f005a 0x11cc0c288db050a 0x1afc173870103b6 0xfa40ca87110cde)) (q (w 0x127c24e801706a2 0x12dc1d08ab90b16 0x11b402784b3087e 0x24157802d0022) (w 0x1c3429681e2801f 0x1c3c2ba811b0b4a 0x4f4388870103e6 0x32941d081a28087))) (q (q (w 0x76c03084af15fe 0x11240aa85f7021a 0x1bdc391873304d6 0x29d41e882250086) (w 0xd4423683e9032a 0x4424f849d002e 0xb4314804f0b16 0x2c1578009001e)) (q (w 0xcc010841e8013 0x54430980b100de 0x3540698d630096 0x7a45be83f90dd2) (w 0x206428288111a86 0x172400f881b00b2 0x5c005830b07d2 0x24027849f093a)))) (q (q (q (w 0x1c1a004c0110932 0x3d400c400f9572 0xfa41af8bb903ee 0x4c41840218596) (w 0x209c41c804f0042 0x7c00487fd006a 0x4424f849d002e 0x20c403287c28027)) (q (w 0xd441380130a0e 0x7c02780090ffa 0x4424f849d002e 0x5543834013801a) (w 0xfa45be80c501a6 0x4424f849d002e 0x2ae438640218012 0x5c091846d13aa))) (q (q (w 0xd4008849f093a 0xb4135843a805b 0x27c01080350246 0x127c24e80170012) (w 0x654007402d8022 0x127400b846d07d2 0x3e0048011093e 0x1cbc40f80e10f71)) (q (w 0x1c3a019c4ad1446 0x9ac0a5870d0e7a 0xd409185070066 0x100c009802d001e) (w 0x127400b801f009e 0x3e0068011093e 0x7c00480210ff9 0x4424f849d002e))))) (q (q (q (q (w 0x3ec04380548027 0xcac17d84170146 0x48c53a80790796 0x127400b80130596) (w 0x3c09d8011093e 0x16440c400f8016 0x206c01a88110a0a 0x5c00487f1173e)) (q (w 0x1264007849f093a 0x26005804f0022 0x3e4488ce11179 0x31b42b482e112c5) (w 0x8ec671823c8023 0x1a44164821c8027 0x2324360816f0346 0x31e413182e71432))) (q (q (w 0x11142e781af0452 0x15ec414401f887e 0xf141e780168043 0x124c24b875c805b) (w 0x10e319817a8067 0x5a025c6330271 0x19c202ac46708b2 0x5a02cc26304d2)) (q (w 0xbaa031c42103be 0x340474065801a 0x1fe006838480df 0x172041c00d0105) (w 0x34082405d801a 0x21e06a81aa801b 0x69a021c1530085 0x5a040c1870102)))) (q (q (q (w 0xce24b803308b6 0x2522045c35b1129 0x752046c469052a 0x85c0d481a7030a) (w 0xba047c24500d6 0x18ac0d0402f819e 0x116c1e78d968127 0x132424a802c812b)) (q (w 0x33fc11e40a38986 0x141440140a98472 0x2fe0a686d68163 0x3063ff80351051) (w 0x306a067c4a90281 0x20c2009c2270026 0x79447440d587aa 0x37c0c8841110c6))) (q (q (w 0xce400a81bb01d2 0xabc11381b9003a 0x1f8200ac3b106e6 0xf440640d7887e) (w 0x3d601e883881d7 0xc5a081c02b1089 0x41637f869f18fe 0x113c42580ab1389)) (w 0x157 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052369180830694199088212418568223),(1,900789752046477365),(2,1416251145350842234205020179713939033307627524),(3,262474421341443402777422536735),(4,2089175),(5,52),(6,5192925808548235054426442990018695),(7,307041168417064135518071259156),(8,572013784035090505),(9,2515281265273004868828618842931220),(10,20937876514619370448813888009258049577),(11,14631420108),(12,9798992004),(14,4169401049958079438853),(15,21104030011613884623624963593869893673),(16,9371972879432282349588),(18,15034138720),(19,37936842579973),(20,141302345416904),(21,2072663),(22,123709689569425),(23,1220742),(24,9371954918370624258196),(25,1031448024693031127),(26,1876169),(27,41875144537144497855958980201019777065),(28,132506252320928),(29,247725470450524196),(30,2072801),(31,68010305569533958764396599),(33,16175079639),(34,262463237633904823839481896966),(35,2535578531065519451496867065626632),(36,34088551882759),(37,132506252402845),(38,423386197420032007),(39,40),(40,9372026980363983839433),(41,9445881516150522241184),(42,14832746653),(43,117656200806486),(44,14610384314609596538926),(45,9408979005951112028201),(46,9408924972111030304968),(48,277330609060684539955396288541),(49,9076811512392449597590),(50,120959769223318),(54,178279385437004310549113151494),(55,1013405585213989008),(58,77679387575490026620911749),(62,1008889338182500405),(63,968384434159108228),(64,572013780679335944),(65,9408924948467973193888),(66,11611021445),(67,15369691269),(69,2211045117290069521017846190424108),(70,77077138428100542385520785),(71,18777495608638947997545196780790292497),(72,391845606865674271),(73,140202833682592),(74,140202833715345),(75,5131989435056580243812910122565779),(76,69825498406943),(77,21104029996760417836154294109888528428),(78,152464114680003253823326610698850307424272),(79,16107044936),(80,7637744766371566289032),(81,9445881507354093289617),(82,131949919002691),(83,125907839983764),(84,262463237560104336745761579014),(85,21104030011616605038692929243932098590),(86,166648580919173126),(87,8301998665617734443068),(88,68916667487509492246421545),(90,4169211887778076631071),(91,572025879065714767),(92,20771337609739730543990115838153981983),(93,21104030006664844438919634463823945772),(94,18740379584585983353610261),(95,633902377990565719611797651472),(96,139646433263688),(97,1144052851065716790),(101,16980295734),(103,17614299425299583524083711711071748162),(104,905311496569012357),(106,126458199507046),(107,4612194978517702336585),(110,123709689569481),(112,309517050155981475390159134751),(113,68723436593172),(116,20771479608894108680445437068150382620),(117,123709420437590),(120,995364245313331229),(121,1085481869137510536),(122,15100510315),(123,1148541615004549206),(124,30528587021051370249035817),(126,36874525164759746403885085),(127,1144000075648450588),(128,8486466154184122482710),(129,139646433460311),(130,144296340750057509429225841845938937724932),(132,539028040540329225041730897541738329587716),(136,9076834030390317596806),(137,968356941871964223),(139,1348745751726168062788713751328000454236789749123100557356),(140,14647106643980540108804),(142,11953940563712092479558),(143,671105067646361629),(146,563005485335617581),(148,4686035973815725793318),(149,38085074311363110877102110),(154,8322211870),(162,980480549677580994426960003076),(164,9372081023002708713513),(165,1134992872098414645),(167,436896997912944672),(172,218259904036963),(174,2535578529251724983796537707946037),(175,16980386007),(176,8302030241950000717958),(177,2555893129225997387241179591327774),(178,15101100189),(179,436896997912944648),(180,77380661375804778315612350),(182,1393950400152230481427185880781303902055464988),(185,1080990919061856388),(186,1153061708514468046),(187,9445881516150925041854),(188,11510719344380348077055144693090675782552039817247),(190,3800421122591875735583),(191,2535563670040953260794049395326994),(192,48362493268556455063363593),(199,125351506649129),(201,563017029201076269),(203,33853944789819433645621292),(204,1393950400650893811371717242802259910490996742),(206,140753663434974),(210,1153061708514468063),(214,6711476278),(216,1153061707440586959),(217,262463237633904821090702827526),(218,15101173893),(219,436899746692014111),(220,20771479608897131142536901033371967519),(221,20771337584975489112424852647055605764),(222,247725470047789063),(223,20771337584975489112433862595961831429),(224,4685936895723972141087),(225,127008023060615),(226,633873660356880481860654014495),(227,1153045214363574432),(229,1010191112391524742975638306882),(230,766332336755259649652655858479221937878390495480916549669),(231,110621398517234025747955790),(233,4686035973815725793288),(234,2150150837085366486082543937691666),(235,5841574154027289832412287703678985),(236,2576175538527417607280464620920876),(237,562980193548214313),(238,17046528094),(239,1108009218089869462),(240,8322375767),(241,563009333827641385),(244,1031386441974095889),(245,3579082725449527631903),(246,139103053660364),(247,1393940870584299983679428142381370126870364188),(251,8855477605105967636676),(253,549493036447866899),(255,314468810017930061362114166815),(256,132506252460233),(257,572025877454987272),(261,131954817982561),(263,2150175606465101724096830399414301),(268,551318249168895581599034108214585485525058),(269,33853833920188962826453008),(278,8302003219252859027591),(290,51682885427219),(295,1794205),(297,4990044759106894406187790411268144),(298,2150098843603716459575852614696964),(301,8892371093253386739845),(312,37480611392548597035008028),(315,34155733486834875422384159),(336,28412966742125985145077764),(338,69827377619015),(343,67),(344,2150158273491089243907087965470759),(356,1459221259950268420),(361,968384431541878919),(363,563009332217085981),(384,1040455223410835663),(386,4612194980715181809705),(390,563017030140936269),(400,67627347927078),(406,7895778489426149818423),(412,4169324478868675223593),(419,7895877568617414844469),(420,802219301596277655278585479241),(425,563003285573984285),(428,123708816654469),(431,127008023134343),(444,69827377635407),(451,572019280922140745),(466,21104029996758604189170456233704349749),(467,436900846203306001),(470,1010191111911868859714204352529),(471,68725651234869),(474,140752589668509),(505,75566055071188231870718099),(515,314474553005990649944881946668),(525,122060220711062),(528,1013428127551529110),(532,53332690001974),(540,2576175538225075449395465035399212),(551,32038858770779428822024222),(569,20771337609746077662833545067477958688),(583,9445818437715709108369),(597,138003139313814),(598,563005482785480745),(606,572025877320769606),(607,69827377741871),(615,1153060609002791112),(639,33854018585804027250196524),(642,563012082606710825),(653,391858250309730311),(660,508960090515800137),(665,8275485590898055752009130818682912),(671,13429734148748914294828),(673,14647138180724011745284),(678,562979093835259945),(685,633901471333153050184327233708),(695,13503521126143398363182),(699,1010196854899879905402200621122),(702,4685981958111276490793),(706,2474706541639984282934696663859250),(713,1416267479403036632132161567823651467765858348),(759,53332421566486),(763,563009333559205917),(766,170161456479584663999728471862468642512942),(772,391843407506776071),(794,1751936540138848260),(795,11953940559863398596612),(797,1787965337157812228),(801,1842008532686258180),(807,1153045214564819104),(814,3318049),(815,21103644531929143198848045331077283846),(822,1769972931565568044),(824,1783483730447679532),(826,1819512527466643500),(827,1842030525603495980),(830,38085074311364760144543774),(832,20605184021130399021559871264281214982),(833,1134976933407744055),(839,3252549),(846,14942340130748496445506),(847,14610298737421724516418),(850,454893802491289620),(852,3318097),(857,8302034745000006516893),(871,572008833413799958),(882,4612140932571314167849),(885,436899746759041055),(887,572025878663061551),(892,22542538678277),(905,26391030702085),(926,463926290647785513),(934,563009333156831302),(946,495452590436966473),(952,66496380738436621734060102),(954,563003284903239712),(996,454900949786730537),(998,1085494518890438791),(1035,126112335646474244),(1046,274744319032999972),(1059,463922444504809545),(1061,69827377741886),(1062,572025878461472799),(1070,572025878662799391),(1071,572025879736934462),(1073,311992928684886119410523422742),(1076,572004985123282975),(1077,34088551882774),(1078,391847256133115935),(1081,69827377725500),(1087,10805313566),(1089,1040449725517078678),(1094,10804772892),(1095,9445818456959310438560),(1096,30240126828564),(1098,262470492037476332793191841836),(1100,125909182554260),(1102,16980263069),(1103,132506252288157),(1113,118207634505758),(1119,562980193548083220),(1124,454896551270432809),(1129,572010484829143110),(1130,508960090515644448),(1133,34088551882790),(1135,1144032512986611838),(1137,454892702644117542),(1140,32989040255012),(1146,1080989263283986486),(1148,122602056810528),(1150,30240126844950),(1151,572025878663061566),(1160,1080933737073991735),(1166,572025878662783005),(1168,572025878662856735),(1173,127008492937414),(1174,47832447107091),(1177,563017031214342189),(1182,8302025743298712887456),(1183,14430011540),(1187,572024230469492830),(1191,1040455223679312073),(1196,463922444504735782),(1197,495452588557656105),(1206,69827377872990),(1210,1153045210403151953),(1219,887268506998317097),(1220,1144000075715584033),(1222,9445872513900143747260),(1223,609136323133309965396133789758),(1230,69827377856604),(1250,69827377872958),(1258,4612194980714644938793),(1264,69825498669118),(1271,88514310144016),(1273,47832917008403),(1275,1144031959606591520),(1279,75319768064036),(1292,68723436593188),(1293,7584178256),(1300,8389484636),(1306,69827176046639),(1309,127008492937417),(1315,563012082606833700),(1319,59380540940324),(1326,141295566585910),(1327,55531578957860),(1329,8523702366),(1337,572024229395554336),(1347,118203875909655),(1348,97314295693328),(1357,77078097884011393944461478),(1366,463926291520200745),(1375,436891499952111624),(1385,1040453574143320214),(1413,238715522013962260),(1449,1013431976714305617),(1455,563017029805056045),(1457,436900845800644625),(1468,1108003719927685270),(1488,16980304029),(1500,127008023060627),(1501,563012082607030308),(1513,572025879535558743),(1520,1144037465621504206),(1538,572004986935435337),(1540,14765596805),(1549,463904850171043881),(1553,10805313564),(1560,463901001746030614),(1567,69827377356839),(1573,69827377856572),(1578,495452590168531017),(1590,572024229798355023),(1591,572013783632502857),(1601,563017031214809165),(1604,127008492937366),(1628,572010485164269597),(1650,436889300727111688),(1657,2150098844208105591414070947512326),(1668,3431418694817707868166),(1705,69825095983126),(1711,571987392802971689),(1726,454896551404675113),(1736,1153060609606910013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x41e09781311095 0x224407180e90399 0xe1c0ed82af117e 0x354c2c240e99abe) (w 0x5bc00283e501be 0x89c62588e90a6a 0x8dc0b640058b9e 0x12085c2af04d6)) (q (w 0xe1c074810b13aa 0x243e24005855e 0x2440240e98f6a 0x124c00b410b9066) (w 0x2114004880c821b 0x16e02d880e821f 0x73c2b784710175 0x4562e7877514e6))) (q (q (w 0x46e134853d1895 0x205200fc01f075d 0x1cea090c51f17a6 0x2072091c72b0012) (w 0x11a093c8010012 0xa2c4e2404782e2 0x32c3e141318ad6 0xa9416082188197)) (q (w 0xecc2e78ce50636 0x286405e824a8273 0x49205ec2270502 0x101c05d4125899a) (w 0x31bc17284bd016e 0xc4c1ad85f48177 0x234a09dc3a9088a 0x4e209ec5cf0326)))) (q (q (q (w 0x1b1408a814300d6 0x217433686750cb2 0x286448e82af1abe 0x30fc471411582e2) (w 0x7b209cc5cf146a 0x41c0a1414188ca 0x59c32c841300d6 0x11cc27f866d054a)) (q (w 0x247423b8bd3003e 0x19d2083c2af0dde 0x22520a6c6ef003e 0x2740ae806b0102) (w 0x286404d4081897a 0x1a740a6808102e2 0xb9463780b7097a 0x4743a681ca8103))) (q (q (w 0x19dc34982e5032e 0x9ac23c81d68137 0x4ec1898319095e 0x197404d83a9088a) (w 0x26e17282af0cea 0x33c056818d12b1 0xebc50c84450892 0x33e17282af01c6)) (q (w 0x74c09e806b0139 0x2dc25e8081024a 0x2002040c2e518de 0xf440e409d81d6) (w 0xf6087809d0012 0x2de41480091005 0x3ae40580091085 0x27208ec1e1100d))))) (q (q (q (q (w 0xc84306402b8056 0x1c22092c56b030e 0x15da0a6c7190012 0x55e2998155888a) (w 0x24cc05281ff128d 0x162c2af885f1906 0x278404540a58b9e 0x113c6368aad149e)) (q (w 0x4e408d8a190156 0x3e2045c5cf02e2 0x2ae0b886e514be 0x15f46188a8712b5) (w 0x4e60b083f281f3 0x8ea0adc15f0f85 0x39c056c239015a 0x13415040e7844e))) (q (q (w 0x89c11d82390046 0xecc033831a8047 0x19e1a98024809b 0x586385815f0e2d) (w 0x2f820b3c0070245 0xb44604832b0716 0x3f20b6c2f91476 0x36c32f85d704c2)) (q (w 0xa240de824b0366 0x3f602782af044e 0x1de03b8bb90031 0x204c3db81c10e59) (w 0xb4a0bdc04f024e 0x1c320c3c14701a6 0x2ab43dc872f01fa 0x636027893f057e)))) (q (q (q (w 0x13c42e80fd0025 0x52452e8d908027 0x293c48e8cf30a5a 0xabc3dc870102e2) (w 0x1cba0c8c009009e 0x3140c8873d0026 0x104201817b031a 0x49401a81dd0956)) (q (w 0x106c2368009009e 0x162c0c382fb01de 0x2dc39e80e88027 0xd402784030026) (w 0x3f40c3870e8027 0x4c39888330f76 0x3bc20d846d03ba 0x1ee2009c00905f6))) (q (q (w 0x1060278aad0afa 0x1eec0c3c0fd0e1d 0x31401080410e62 0xfa45f0806507f6) (w 0xcc4197838b057e 0xd4009809f0a26 0xbec20d846d03ba 0x2418580ef00e2)) (q (w 0xa243974013809e 0x860278c1b0e7a 0x2ab415f802f127d 0x13c01a80210f72) (w 0x157c07c804e8083 0x5ac41688e880cb 0x48c07480070316 0x242018041107a)))))) (q (q (q (q (q (w 0x7444ff4041809e 0x23a4066827101f6 0x51c068865f0032 0x1c3c02480d901b6) (w 0x3f41448d5f0d9e 0x20ac23f809910ba 0x10439888330f76 0x100c157817b0026)) (q (w 0x62009c04f0012 0x2ee40e1807702da 0x3fa009c0090026 0x18cc236888f01e2) (w 0x54c004804b0402 0x16dc09c40418026 0x1084031822d00fe 0x364359841b01a2))) (q (q (w 0x2134387886b08da 0x1cc441580fd0512 0x10404f815300ca 0x13c00481490b9e) (w 0x12e185801302be 0x1ef439180a50f75 0x173c020809f0096 0x13c00481490616)) (q (w 0x3a2025c01302be 0x20f4091883301c2 0x2420181490096 0x12e009815f009e) (w 0x8043e6825b007d 0xfe4a780dd1772 0x220c23685c3131d 0x21ac0c180d915a6)))) (q (q (q (w 0x18e17c85cb11b6 0xa2439783050e71 0x1440fb82bf00c6 0x24185803f013e) (w 0x253c06e815f009e 0x261a031c0130096 0x1440fb87b911ea 0x18c0ad85cf0082)) (q (w 0x253c06e804f0012 0xc12020c0130096 0x1440fb80b7057e 0xf4074803f013e) (w 0x12c4a780dd0082 0x100c0278013094e 0x2632009c30b0012 0x642db85bd012e))) (q (q (w 0x34043802f0222 0x13c618802101b2 0xfa444e815f0012 0x36009862f099e) (w 0x34398882b030d 0x240a483e9113a 0x5ac022400d809e 0x48c0de8007050a)) (q (w 0x43c60d8ba1029a 0xabc006883d1066 0x89c02780090806 0xafc55f8196801b) (w 0x3ec49f899d00be 0x1cf433b80d902aa 0x34c008801f1862 0x1bdc39987290e62))))) (q (q (q (q (w 0xabc48e885d111a 0x13c6af81db0026 0x7c021817a803f 0x7e006858b0806) (w 0x7c41e81671065 0x24201800d03b6 0x194488400d809e 0x1cc200fc04f1836)) (q (w 0x82c5d0801f030e 0x100c0a4815f02f6 0x3402780090026 0x24f412780168043) (w 0x26742fe843d06a2 0x36406d841b0332 0x5ec236848d090a 0x6f4611870f10d6))) (q (q (w 0x3f4144885d109a 0x7c398882b105e 0x341138403055e 0x842e7804f1abe) (w 0x76c46a803c803f 0x100c0038137025e 0x4c00487ff107a 0x30c4091804f1836)) (q (w 0x3400f88331086 0x3602780090806 0x83c1fd80c51615 0x2e843808cb9087a) (w 0x1f1402782af07d2 0x26409287bd0012 0x1f0c0bd801108fe 0x1f14027840302b6)))) (q (q (q (w 0x1eec00987b30012 0x30a008c00d0e46 0x74c0238439032e 0x1ef405285e7055e) (w 0x25b43dd81310132 0x1c8c23f830d16c6 0x1f1400885cf009e 0x4c00687b30012)) (q (w 0x21428a855a803f 0x3ec089808700ea 0x1b7c544801f00be 0x2d8c0a380d30aba) (w 0x248423f870112da 0x179c00987b3123a 0x1f1400880a50f82 0x1eec3de87230012))) (q (q (w 0x10c3db401f801a 0x4405287c1003e 0x1ef439180090f8a 0x3222006c00d0f76) (w 0xbc2e58b790062 0x1bda008c3e906be 0x1cbc5d0801f80c2 0xa2404387330e72)) (q (w 0x364076886b0032 0x42010c04f055e 0x1bda018c00d0012 0x1cbc5d081710366) (w 0x624043820b0e72 0x23f400c858b0512 0x364076802110d6 0x13c00982af0062))))))) (q (q (q (q (q (q (w 0x129c00683e906be 0x24ac4c488f88043 0xfec21e814105fe 0x100c010810f1742) (w 0xfa41af802f0012 0x141408a4021801a 0x4445980870e5e 0x13c42e87330e52)) (q (w 0x129c27880130012 0x10bc0db8894807f 0x2cc2f485ed0a76 0x1a940f18133025a) (w 0x95405b80b91afa 0x6c043828504fe 0x36446f886b11fa 0x20f43ff81230022))) (q (q (w 0x4c20182af007e 0x840ed84a7001a 0x58200dc04f0012 0x116c07e807b006e) (w 0x5c07d873906b2 0x124c0a9815f01ea 0x4c5bc8c890062 0xd7c01785cb009e)) (q (w 0x100c01e800d07d2 0x57c34140218036 0x8406c807d10d6 0x8600d8403007a) (w 0x1cbc01c85050e6d 0x1cb40ef8033002e 0x3224236884d10fe 0x342e5804f16f2)))) (q (q (q (w 0xc6010801b07d2 0x14140e386330e6d 0x21c0da872f002e 0x640a983010512) (w 0x364076807d10d6 0xfa41af804f0062 0x66010801b001a 0x2dc01c85051085)) (q (w 0x32240ef8033002e 0x172c0048403009e 0xc61f4830102a6 0x14140e3863301d5) (w 0x21c0da80b7002e 0x54c180803111be 0x13c0108019024e 0xfa400680090806))) (q (q (w 0x1a0405640198036 0x264007886b01b6 0x3f414481bd10ba 0x3e0278d5f044e) (w 0xfec21e8cb90e45 0x2e841af8701005e 0x56c3e187b707d2 0x6400487c5001a)) (q (w 0x1f0412f848e8037 0x1ee403a8505095a 0x44089808700e6 0x9f436f89ef01a6) (w 0x248423f8b630e02 0x3402784a7123a 0x4c3d980090f8a 0x2600c87230036))))) (q (q (q (q (w 0x21c44c810d02e5 0xd7c18087b9005e 0x3402783e90a0a 0x6402187c10036) (w 0x2600c80090f6e 0x3600481350e55 0x3e004811d001d 0x23a444880a90d01)) (q (w 0x11e4142824503aa 0x13c157886d0122 0x461138009023a 0x3c008805b1019) (w 0x89c0278009037a 0x3e00480cb001a 0x2404e88690019 0x1bcc236808e8023))) (q (q (w 0x5a442080950c9e 0x5f413e80d502ee 0x474027886d0122 0x1ff431580090196) (w 0x40c00681530126 0x9404e802b0022 0x3600480cb001e 0x8ac162851b102d)) (q (w 0x23243e482410b66 0xd22007c04f02e2 0x1642f688950d1e 0x94a008c2af04c6) (w 0x60c0cd868f0592 0x23a405688fd028a 0x7ac222843f0022 0x1fbc05a83b1003a)))) (q (q (q (w 0x6f4401803509a2 0x1c08585c7044e 0x2174407880703b6 0x13a008c009009e) (w 0x9dc3f740138a0a 0x200c00880350892 0x2442e80570026 0x4e05e80e28023)) (q (w 0x2402780350161 0x21ac02480ac8033 0x44395401b844e 0xa941d240118012) (w 0x1be412385ef0826 0x914338817f0c76 0x23fc23b81210026 0x76c1578d5f123a))) (q (q (w 0x13c1138609094e 0x225409f83a6803b 0x5fc389830d0436 0x103c12282550b56) (w 0x6e414288fd0bde 0x21b4072809108f2 0x8602781db055e 0xae39780350e51)) (q (w 0x1ca439885c71535 0x60c26e84cb0e76 0x19f408c88db004e 0x35f401d805910c6) (w 0xabc01581710e7a 0x7402781db044e 0xbe04f80110042 0x9c389804d0435)))))) (q (q (q (q (q (w 0x218c06f811902fe 0x89c157826300b2 0x572018c04f03b6 0x4ac23a83af088a) (w 0x39c00d80230bde 0x13c0ed82af0062 0x55a00dc021003a 0x1ac0a18775029e)) (q (w 0x18d40f88657034e 0x24b446d816f0c86 0xabc00d81850076 0x8402782270c12) (w 0x35f401d80308037 0x8e113804f02e2 0xd5c09d840b095d 0x95436188fd0a7e))) (q (q (w 0x31c06483af0c86 0x22fc224826b0bee 0xabc01780230036 0x13c113860903b6) (w 0x6e0088021003a 0x13c00d80150055 0x8e0088021003a 0x69c1db892d00d9)) (q (w 0x84419c81850076 0xbe02782270c12 0x2eec0b189f31a11 0x8c0b886a5148e) (w 0x8400d8015005e 0x7402782270c12 0x17441540158022 0xd43fb820b0eca)))) (q (q (q (w 0x147c290883d031e 0x24008801d002a 0x227c3844011809e 0x64401880b00c2) (w 0x9402782af006a 0x5600488070022 0x18cc0ce846d0659 0x1c39540198012)) (q (w 0x1c240b2845f022e 0x6440580af04d6 0x76c1138d5f0b9e 0x201c008802502a6) (w 0x543f7804f068e 0x3dc1da40078012 0x9ac401814d014e 0x15c31580af0a0a))) (q (q (w 0x543f78007101e 0x44012804f068e 0x227c00f40078012 0xabc04f87290056) (w 0xeb410d4015809e 0x1a438982030636 0x5fc0dd83e3004e 0x19dc0ac81fb0b6a)) (q (w 0x357c11380130ce2 0x13c0ed80bb0b9e 0x80c0824013855e 0x21cc0c084430896) (w 0x6cc06280c70192 0xabc00988bf04d6 0x4e02782270c12 0x76429d859303dd))))) (q (q (q (q (w 0x35f403081e31432 0x5405d801302e2 0x54c0ed8227055e 0x357c0048011004a) (w 0x1ccc003804f10d2 0x12009c00710d2 0x76c157802b0176 0x16027850510d2)) (q (w 0x286c21e846d16a5 0x4c0028a2914c6 0x24008802502a6 0x6940604005800e) (w 0x4e04f8633033a 0x39412281bf0a85 0x21b414280910ce2 0x20ba00ac04f03b6))) (q (q (w 0x674327884302d2 0xa40e2801508da 0x4401281530616 0x30c4436827d000a) (w 0x13c006800701ca 0x24c38c40198012 0x88c10f806f0e0e 0x18412f82ab044a)) (q (w 0x27c00986331afa 0xabc436827d0032 0x440128153009e 0x240068005000e) (w 0x6602981748027 0x1cdc0a986330e76 0x20d431580188037 0x54c00d8013107a)))) (q (q (q (w 0x340028011004a 0x34c05340138012 0x226408f87068037 0x1fcc3fa81690036) (w 0x54c060862b0126 0x5424481788037 0x6c1858029038a 0x24413e82851862)) (q (w 0x76c157886d01ca 0x162c002800702a6 0x9402780130a0a 0x5600680090022) (w 0x1bdc0f4845f017d 0x18ac2c5804f0e5e 0x42200dc02b0e76 0xb5a00ec2af0c76))) (q (q (w 0x18dc16f801d0a6a 0x3240c086430d26 0x9ac0d980c5018e 0x54015801b117e) (w 0x1c3048153055e 0x4c2828005044e 0x240088025009e 0x18ac4ba4007801a)) (q (w 0x1c41e8a291436 0x940a980050026 0x1600680090022 0x4a45af843f0561) (w 0xabc0408107027a 0x1e37785cf009e 0x1aa41bc813f0771 0x17b433a86eb13ee)))))))) (q (q (q (q (w 0x46c0f1808b1432 0x1c0d681710156 0x1bbc47f8477061a 0x1ef402782af004a) (w 0x181400480050f6a 0x3012003c00d0b9e 0x19c42b7854d0b66 0xabc04080010d8e)) (q (w 0x212c141896d097e 0x52c2564011809e 0x443d981ad113e 0x18cc0ce846d0e46) (w 0x342f3804f000e 0x1f0400487b50f7a 0x153404d4007800a 0x25640fc80cf0b66))) (q (q (w 0x13c62a8101108e 0x943da87bd001a 0x2402e87bb035a 0x1ee401a80070f8a) (w 0x1ed421480050f82 0x460048005004a 0x1e4041808901e5 0xe7c09f86df1512)) (q (w 0x1c8c23c84af0966 0x97c0a585ed028e 0x13c3d980ab03c6 0x1f043da800d0bce) (w 0x1401280070f8a 0x152009c0110012 0x20c04680890142 0x3c069825f0556)))) (q (q (q (w 0x1f1431487b50e02 0x2a2400987c1000e 0x11c02f86df02a2 0x5c450c80050f7a) (w 0x3402780090022 0x3423c8b6300ce 0x2400280250f6a 0x3e00287230026)) (q (w 0x18a400781530031 0x143e080070f8a 0xb7c000869e800f 0x10f4222877105ca) (w 0x6b41d880d70a52 0x1c3de804f055e 0x1c04069802508f2 0x243da800d00ce))) (q (q (w 0x340278505000a 0x60028723000e 0x114400b802d0361 0xa43e280a3012a) (w 0x54c00487b50006 0x6b401a81e90dbe 0x1c00085050f72 0x2c027800d000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h64 h76 h79 h92 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1158 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3209 u122 122)⟩,⟨(R Z270 u5 5),Z1566,Z2394,Z3602⟩,⟨(R Z644 u5 5),Z1809,Z2642,(R Z3945 u91 91)⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1971 37),Z2850,(R Z4022 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1222 96),(R Z2221 u108 108),Z3292⟩,⟨Z400,(R u96 (R u92 Z1644 92) 96),(R Z2430 u79 79),Z3666⟩,⟨(R Z695 u142 142),Z1848,(R u37 (R u21 Z2719 21) 37),(R (R Z3964 u79 79) u90 90)⟩,⟨Z1001,Z2016,Z2907,(R Z4042 u90 90)⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2333,Z3325⟩,⟨(R u65 Z446 65),Z1724,(R Z2483 u108 108),Z3816⟩,⟨Z792,(R u101 Z1891 101),Z2777,(R Z3983 u90 90)⟩,⟨(R u85 Z1065 85),Z2044,(R u121 Z2940 121),(R Z4061 u91 91)⟩⟩,⟨⟨Z147,Z1506,Z2369,Z3491⟩,⟨Z529,Z1771,Z2577,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z2812,Z4003⟩,⟨(R u85 Z1108 85),Z2064,(R u121 Z3143 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2185,Z3227⟩,⟨Z287,Z1572,Z2400,Z3612⟩,⟨(R (R Z670 u69 69) u79 79),Z1817,Z2646,Z3951⟩,⟨Z944,(R u101 Z1985 101),Z2856,(R Z4027 u84 84)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4147,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u57 Z1242 57),(R u37 Z2281 37),(R u96 Z3299 96)⟩,⟨Z404,(R u96 (R u92 Z1651 92) 96),Z2437,Z3694⟩,⟨Z720,(R Z1865 u108 108),(R u101 (R u85 Z2745 85) 101),(R Z3969 u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2022,(R u57 Z2923 57),(R Z4046 u90 90)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2345,Z3372⟩,⟨Z476,(R Z1737 u42 42),(R Z2487 u108 108),Z3823⟩,⟨(R u76 Z816 76),(R u101 Z1896 101),Z2792,Z3989⟩,⟨(R u85 Z1073 85),Z2048,(R u121 Z3037 121),Z4080⟩⟩,⟨⟨Z157,Z1518,(R u106 Z2374 106),Z3505⟩,⟨(R Z533 u12 12),Z1782,(R Z2589 u122 122),Z3909⟩,⟨Z883,(R u101 Z1937 101),Z2823,Z4007⟩,⟨(R u85 Z1112 85),(R u121 (R u106 Z2093 106) 121),Z3167,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),(R u96 Z1583 96),Z2406,Z3639⟩,⟨Z678,Z1831,Z2685,Z3955⟩,⟨Z956,(R u101 Z1995 101),Z2875,(R Z4032 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1282 u90 90) u91 91),(R u101 Z2304 101),(R u96 Z3306 96)⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1672 1) 37),(R (R Z2457 u44 44) u176 176),Z3749⟩,⟨Z731,(R Z1869 u108 108),Z2765,(R Z3974 u79 79)⟩,⟨(R u21 Z1052 21),Z2028,(R u57 Z2927 57),(R Z4052 u91 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R u106 Z2356 106),Z3427⟩,⟨(R u76 Z496 76),(R u106 Z1753 106),(R u121 Z2516 121),Z3866⟩,⟨(R u96 (R u76 Z820 76) 96),Z1905,Z2796,Z3993⟩,⟨(R u21 Z1078 21),Z2053,(R u57 Z3111 57),Z4086⟩⟩,⟨⟨(R u76 Z176 76),(R Z1524 u32 32),Z2385,Z3521⟩,⟨(R (R Z564 u79 79) u91 91),Z1791,Z2594,Z3914⟩,⟨Z898,(R u101 Z1941 101),Z2830,Z4013⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4137,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1203 u32 32),(R Z2217 u108 108),Z3260⟩,⟨Z336,(R u96 (R u92 Z1638 92) 96),Z2414,Z3649⟩,⟨Z687,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2699 u84 84) u124 124),Z3960⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1999 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4037 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4158,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3319⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨(R Z745 u143 143),(R u37 Z1885 37),Z2769,(R Z3979 u79 79)⟩,⟨(R u85 Z1060 85),Z2034,(R u121 Z2936 121),(R Z4057 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1470 u157 157),(R u106 Z2362 106),Z3470⟩,⟨Z512,(R u106 Z1758 106),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z2803,Z3999⟩,⟨(R u21 Z1085 21),Z2057,(R u57 Z3124 57),Z4090⟩⟩,⟨⟨(R u76 Z185 76),(R u96 Z1541 96),Z2389,Z3545⟩,⟨(R u92 (R u76 Z605 76) 92),Z1799,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3941⟩,⟨Z906,(R u37 Z1960 37),Z2840,(R (R Z4017 u84 84) u90 90)⟩,⟨(R u21 Z1142 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3204,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4125,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1159 85),Z2170,(R Z3210 u122 122)⟩,⟨Z284,Z1569,Z2395,Z3606⟩,⟨Z651,Z1811,Z2643,Z3947⟩,⟨Z936,(R u37 Z1972 37),Z2852,(R Z4024 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4143,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1223 96),Z2222,Z3293⟩,⟨Z401,(R u96 (R u92 Z1645 92) 96),(R Z2432 u79 79),Z3668⟩,⟨Z698,Z1850,(R u37 (R u21 Z2720 21) 37),(R (R Z3965 u79 79) u91 91)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2017,Z2908,(R Z4043 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1352,Z2339,Z3327⟩,⟨Z455,Z1725,(R Z2484 u108 108),Z3817⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1892 101),Z2778,(R Z3984 u90 90)⟩,⟨(R u85 Z1066 85),Z2045,(R u121 Z2942 121),(R Z4063 u91 91)⟩⟩,⟨⟨Z151,Z1507,Z2370,Z3495⟩,⟨Z530,Z1772,Z2583,Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2813,Z4004⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z3144 121),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4129,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),Z2188,Z3231⟩,⟨Z288,Z1573,Z2401,Z3613⟩,⟨Z671,Z1818,Z2674,Z3952⟩,⟨Z945,(R u101 Z1986 101),Z2859,(R Z4028 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1245 57),(R u37 Z2284 37),(R u96 Z3300 96)⟩,⟨Z405,(R u96 Z1656 96),Z2444,Z3703⟩,⟨Z723,(R Z1866 u108 108),(R u101 (R u85 Z2746 85) 101),(R Z3971 u79 79)⟩,⟨(R u21 Z1044 21),Z2023,(R u57 Z2924 57),(R Z4048 u90 90)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2349,Z3412⟩,⟨(R (R Z481 u12 12) u42 42),(R u106 Z1749 106),Z2488,Z3824⟩,⟨(R u96 Z817 96),(R u101 Z1898 101),Z2793,Z3990⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2050,(R u121 Z3039 121),Z4083⟩⟩,⟨⟨Z160,Z1519,Z2379,Z3506⟩,⟨(R Z534 u12 12),Z1785,(R Z2591 u122 122),Z3910⟩,⟨Z894,(R u101 Z1938 101),Z2824,Z4008⟩,⟨Z1128,(R u121 (R u106 Z2096 106) 121),Z3168,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1194,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z300,(R u96 Z1588 96),Z2409,Z3641⟩,⟨Z683,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2695 u84 84) u124 124),Z3956⟩,⟨Z959,(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4033 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4153,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1293,(R u101 Z2310 101),(R u96 Z3310 96)⟩,⟨(R u1 Z415 1),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z734,(R Z1870 u108 108),Z2766,(R Z3975 u79 79)⟩,⟨(R u21 Z1053 21),Z2029,(R u57 Z2928 57),(R Z4053 u91 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1452 21),Z2358,Z3430⟩,⟨(R u106 (R u76 Z498 76) 106),Z1754,Z2537,Z3868⟩,⟨(R u96 (R u76 Z822 76) 96),(R u37 Z1906 37),Z2797,Z3994⟩,⟨(R u21 Z1080 21),Z2054,(R u57 Z3112 57),Z4087⟩⟩,⟨⟨(R u76 Z178 76),(R u96 Z1529 96),Z2386,Z3522⟩,⟨(R u76 Z593 76),Z1796,Z2607,Z3916⟩,⟨Z899,Z1957,Z2832,Z4014⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4106⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R Z1206 u32 32),(R Z2218 u108 108),Z3261⟩,⟨(R (R Z352 u69 69) u79 79),(R u96 (R u92 Z1639 92) 96),Z2416,Z3661⟩,⟨Z690,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2700,(R Z3961 u79 79)⟩,⟨Z990,(R u101 Z2000 101),Z2888,(R Z4038 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4159,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,Z3321⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1703 65) 101),Z2475,Z3773⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z2770,(R Z3980 u79 79)⟩,⟨(R u85 Z1061 85),Z2035,(R u121 Z2937 121),(R Z4058 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),(R u106 Z2366 106),Z3471⟩,⟨Z524,Z1761,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3900 u84 84)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z2804,Z4000⟩,⟨(R u85 Z1105 85),Z2058,(R u121 Z3132 121),Z4091⟩⟩,⟨⟨(R Z190 u84 84),(R u96 Z1542 96),Z2390,Z3551⟩,⟨(R (R u76 Z613 76) u108 108),Z1800,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3942⟩,⟨Z908,(R u37 Z1961 37),Z2841,(R (R Z4018 u84 84) u91 91)⟩,⟨(R u21 Z1143 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3205 u122 122),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4126,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1166 85),Z2181,Z3211⟩,⟨Z285,Z1570,Z2398,Z3608⟩,⟨(R (R Z665 u69 69) u79 79),Z1813,Z2644,Z3948⟩,⟨Z941,(R u37 Z1974 37),Z2853,(R Z4025 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4144,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1228 96),Z2276,(R u96 Z3294 96)⟩,⟨Z402,(R u96 (R u92 Z1649 92) 96),(R Z2434 u79 79),Z3670⟩,⟨Z715,Z1851,(R u101 (R u85 Z2736 85) 101),(R Z3967 u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2019,Z2909,(R Z4044 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1353,Z2343,Z3328⟩,⟨Z459,Z1728,Z2485,Z3820⟩,⟨(R u76 Z814 76),(R u101 Z1894 101),Z2790,(R Z3985 u91 91)⟩,⟨(R u85 Z1068 85),Z2046,(R (R u121 Z2945 121) u122 122),(R Z4064 u91 91)⟩⟩,⟨⟨Z153,Z1510,(R u106 Z2372 106),Z3500⟩,⟨Z531,Z1773,Z2586,Z3906⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z2814,Z4005⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),Z3155,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z293,(R Z1574 u32 32),Z2402,Z3632⟩,⟨Z672,Z1819,Z2676,Z3953⟩,⟨Z946,(R u101 Z1987 101),Z2862,(R Z4029 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3304⟩,⟨(R u1 Z408 1),Z1659,Z2450,Z3742⟩,⟨Z727,Z1867,Z2753,(R Z3972 u79 79)⟩,⟨(R u21 Z1045 21),Z2024,(R u57 Z2925 57),(R Z4049 u90 90)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2351 u42 42),Z3415⟩,⟨(R u76 Z486 76),Z1750,(R u57 Z2490 57),Z3825⟩,⟨Z818,(R u101 Z1901 101),Z2794,Z3991⟩,⟨Z1076,Z2051,Z3105,Z4084⟩⟩,⟨⟨(R Z163 u12 12),Z1520,Z2382,Z3517⟩,⟨(R u76 Z542 76),Z1787,(R Z2592 u122 122),Z3912⟩,⟨Z896,(R u101 Z1939 101),Z2826,Z4009⟩,⟨Z1129,(R u121 (R u106 Z2100 106) 121),Z3178,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1195,(R (R Z2196 u59 59) u171 171),Z3258⟩,⟨Z332,(R u96 (R u92 Z1633 92) 96),Z2411,Z3644⟩,⟨Z684,(R (R Z1840 u44 44) u164 164),(R (R Z2697 u84 84) u124 124),Z3957⟩,⟨Z962,(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z4034 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4154,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1294,(R u101 Z2311 101),Z3317⟩,⟨(R u1 Z420 1),(R u37 (R u1 Z1678 1) 37),(R (R Z2459 u64 64) u176 176),Z3756⟩,⟨Z736,(R u37 Z1878 37),Z2767,(R Z3976 u79 79)⟩,⟨(R u21 Z1057 21),Z2030,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4055 u91 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1458 21),Z2359,Z3446⟩,⟨(R u106 (R u76 Z500 76) 106),(R u106 Z1755 106),Z2541,Z3896⟩,⟨(R u96 Z823 96),(R u37 Z1907 37),Z2799,Z3997⟩,⟨(R u21 Z1081 21),Z2055,(R u57 Z3117 57),Z4088⟩⟩,⟨⟨Z180,(R u96 Z1530 96),Z2387,Z3524⟩,⟨(R u76 Z596 76),Z1797,Z2610,Z3917⟩,⟨Z901,Z1958,Z2837,Z4015⟩,⟨(R u21 Z1140 21),(R u106 Z2150 106),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4140,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1216 96),(R Z2219 u108 108),Z3262⟩,⟨Z353,(R u96 Z1642 96),Z2420,Z3663⟩,⟨(R Z692 u142 142),Z1845,(R u37 (R u21 Z2710 21) 37),(R Z3962 u79 79)⟩,⟨Z992,Z2009,Z2898,(R Z4040 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3322⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),Z2476,Z3774⟩,⟨Z781,(R u101 Z1889 101),Z2771,(R Z3981 u84 84)⟩,⟨(R u85 Z1062 85),Z2042,(R u121 Z2938 121),(R Z4059 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),(R u106 Z2367 106),Z3473⟩,⟨Z525,Z1765,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3901 u90 90)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),Z2806,Z4001⟩,⟨(R u85 Z1106 85),Z2060,(R u121 Z3137 121),Z4092⟩⟩,⟨⟨Z247,Z1553,Z2391,Z3598⟩,⟨Z621,Z1801,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3943 u84 84)⟩,⟨Z928,(R u37 Z1969 37),Z2842,(R Z4020 u84 84)⟩,⟨(R u21 Z1144 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3206 u122 122),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4127,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),Z2183,Z3225⟩,⟨Z286,Z1571,Z2399,Z3610⟩,⟨(R (R Z668 u69 69) u79 79),Z1814,Z2645,Z3949⟩,⟨Z943,(R Z1983 u167 167),Z2855,(R Z4026 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3298⟩,⟨Z403,(R u96 (R u92 Z1650 92) 96),Z2435,Z3689⟩,⟨Z718,Z1854,(R u101 (R u85 Z2742 85) 101),(R Z3968 u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2020,Z2910,(R Z4045 u90 90)⟩⟩,⟨⟨(R u1 Z92 1),Z1358,Z2344,Z3351⟩,⟨Z465,(R Z1734 u42 42),(R Z2486 u108 108),Z3821⟩,⟨(R u96 (R u76 Z815 76) 96),(R u101 Z1895 101),Z2791,(R Z3986 u91 91)⟩,⟨(R u85 Z1069 85),Z2047,(R u121 Z3036 121),Z4079⟩⟩,⟨⟨Z154,Z1517,(R u106 Z2373 106),Z3501⟩,⟨Z532,Z1774,(R Z2588 u122 122),Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z2815,Z4006⟩,⟨(R u85 Z1111 85),(R Z2086 u42 42),Z3158,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1188,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R Z1577 u32 32),Z2404,Z3635⟩,⟨Z674,Z1825,Z2679,Z3954⟩,⟨Z954,(R u101 Z1988 101),Z2863,(R Z4030 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1251 57),(R Z2299 u173 173),(R u96 Z3305 96)⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z730,(R Z1868 u108 108),Z2764,(R Z3973 u79 79)⟩,⟨(R u21 Z1046 21),Z2025,(R u57 Z2926 57),(R Z4051 u91 91)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2354 u42 42),Z3424⟩,⟨(R u106 (R u76 Z489 76) 106),(R u106 Z1752 106),Z2511,Z3854⟩,⟨(R u96 Z819 96),(R u101 (R Z1904 u69 69) 101),Z2795,Z3992⟩,⟨(R u21 Z1077 21),Z2052,(R u57 Z3106 57),Z4085⟩⟩,⟨⟨(R u76 Z172 76),(R Z1521 u32 32),Z2383,Z3519⟩,⟨(R u76 Z547 76),Z1788,(R Z2593 u122 122),Z3913⟩,⟨Z897,(R u101 Z1940 101),Z2829,Z4010⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1201,Z2214,Z3259⟩,⟨Z333,(R u96 (R u92 Z1637 92) 96),Z2413,Z3645⟩,⟨Z685,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2698 u84 84) u124 124),Z3959⟩,⟨Z981,(R u101 Z1998 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4036 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1305,(R u101 Z2316 101),Z3318⟩,⟨(R u1 Z421 1),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩,⟨Z743,(R u37 Z1879 37),Z2768,(R Z3977 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,(R u121 Z2935 121),(R Z4056 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1462 21),(R u106 Z2361 106),Z3469⟩,⟨(R u106 Z503 106),(R u106 Z1756 106),Z2560,(R Z3897 u79 79)⟩,⟨Z830,(R u37 Z1908 37),Z2802,Z3998⟩,⟨(R u21 Z1083 21),Z2056,(R u57 Z3118 57),Z4089⟩⟩,⟨⟨(R u76 Z182 76),(R u96 Z1540 96),Z2388,Z3525⟩,⟨(R u92 (R u76 Z603 76) 92),Z1798,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3940 u79 79)⟩,⟨Z903,(R u37 Z1959 37),Z2838,Z4016⟩,⟨(R u21 Z1141 21),(R u106 Z2161 106),Z3193,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1217 96),(R Z2220 u108 108),Z3263⟩,⟨Z371,(R u96 (R u92 Z1643 92) 96),Z2425,Z3665⟩,⟨(R Z694 u142 142),Z1847,(R u37 (R u21 Z2716 21) 37),(R (R Z3963 u79 79) u84 84)⟩,⟨Z995,Z2011,Z2906,(R Z4041 u90 90)⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,(R (R Z1313 u58 58) u154 154),Z2332,Z3323⟩,⟨(R u65 Z443 65),Z1712,(R Z2482 u108 108),Z3810⟩,⟨Z786,(R u101 Z1890 101),Z2776,(R Z3982 u84 84)⟩,⟨(R u85 Z1064 85),Z2043,(R u121 Z2939 121),(R Z4060 u91 91)⟩⟩,⟨⟨Z141,Z1500,(R u106 Z2368 106),Z3488⟩,⟨Z528,Z1770,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3902 u91 91)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1931 u166 166),Z2811,Z4002⟩,⟨(R u85 Z1107 85),Z2061,(R u121 Z3138 121),Z4093⟩⟩,⟨⟨Z264,Z1565,Z2392,Z3601⟩,⟨Z622,Z1808,Z2641,(R Z3944 u90 90)⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1970 37),Z2849,(R Z4021 u84 84)⟩,⟨(R Z1154 u151 151),(R (R u106 Z2168 106) u122 122),(R Z3207 u122 122),Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
