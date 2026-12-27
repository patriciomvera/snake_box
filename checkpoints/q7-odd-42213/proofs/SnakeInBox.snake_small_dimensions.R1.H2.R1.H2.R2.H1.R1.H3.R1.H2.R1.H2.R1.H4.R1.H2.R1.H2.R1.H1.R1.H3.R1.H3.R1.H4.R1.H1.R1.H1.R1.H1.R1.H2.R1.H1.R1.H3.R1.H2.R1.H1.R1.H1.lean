import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2543380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (lf 8191210140627843104918) (lf 139101174472877) (lf 9371954918371161194702)) (node (node (lf 79791760533807327459983364) (lf 92368640737296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1035927981531660455) (lf 1614019) (lf 16980484269)) (node (node (lf 14161207443) (lf 12080021539) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 1695939) (lf 140754468831420)) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 14161584277) (lf 3473689))) (node (node (node (lf 1409359877) (lf 3293533) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 35738356146207) (lf 140752589553824)) (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 47834058006599) (lf 131407143362735)) (node (node (lf 99516339626131) (lf 11274838056) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 13758931085) (lf 141304359002337)) (node (node (lf 101715631349897) (lf 17047249022) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297241) (lf 122060220711062) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741763391493) (lf 140200686117023) (lf 1612349146718330918)) (node (node (lf 918828892453707908) (lf 10469269532) (lf 918828892453707908) (lf 918828892453707908)) (lf 128655344124076) (lf 127007486173319) (lf 1859795)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 14966972559) (lf 17248821441)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 12839492372788972978204) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 56628540203047) (lf 175926223028272) (lf 1925227)) (node (node (lf 10035389073414974177288) (lf 92369580261406) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1433647) (lf 12101532530700077006856) (lf 16980599003)) (node (node (lf 100615582834835) (lf 15772074038) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163571364) (lf 123709085556937) (lf 3383707)) (node (node (lf 720662262378037388) (lf 17047576702) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738221977629) (lf 123710025195735) (lf 3408193)))) (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (lf 88521357631641) (lf 139100905971869) (lf 9371950412022486253726)) (node (node (lf 110510650499207) (lf 9664225296) (lf 110510650499207) (lf 110510650499207)) (lf 57727649128487) (lf 1613893) (lf 69826438291503)) (node (node (lf 15944596496403) (lf 1597475) (lf 15944596496403) (lf 15944596496403)) (lf 8781505959783715618958) (lf 1053962173398220994) (lf 210015244632126)) (node (node (lf 1261021641035644936) (lf 15033983072) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 828762948696850582) (lf 14094467220) (lf 3293467))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 69823216705567) (lf 15906414757)) (node (node (lf 7379454317793297612932) (lf 10201096216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 792726454291169416) (lf 56629748359175) (lf 16040960209)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 5436465223) (lf 141304358969537)) (node (node (lf 828746454143238280) (lf 13422649416) (lf 828746454143238280) (lf 828746454143238280)) (lf 101716973658265) (lf 6241869851) (lf 3408169))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 11611218085) (lf 105015642808479) (lf 127008828350631)) (node (node (lf 9961593105864873598982) (lf 105563585773596) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288702989) (lf 8486430125394151096454) (lf 1024121)) (node (node (lf 47830836387863) (lf 15772057652) (lf 47830836387863) (lf 47830836387863)) (lf 837769598330101906) (lf 53331750412361) (lf 3195139)) (node (node (lf 981886983952621714) (lf 138553498501216) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 53332690034719) (lf 3375413))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 13745036271623) (lf 13745036271623)) (lf 88859811120685952352403462) (lf 106115557171361) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 10603749406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 936859236700815496) (lf 16846119099)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 123709085556881) (lf 3211535)) (node (lf 846764701413179532) (lf 68723839311901) (lf 140202833862871) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 88521357598865) (lf 9298023808194401632412) (lf 193520556818524)) (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 13758963909) (lf 17114718439)) (node (node (lf 29139004497941) (lf 15435874339) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 7315529805) (lf 141304358887647)) (node (node (lf 153933305790472) (lf 1925187) (lf 153933305790472) (lf 153933305790472)) (lf 101717107974313) (lf 188022797295686) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 106115691405495) (lf 129757540286628)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 98531217821735768159698950) (lf 140753462198448)) (node (node (lf 12147957909) (lf 136350717116456) (lf 12147957909) (lf 12147957909)) (lf 11879686289) (lf 7449862223) (lf 141304224751841)) (node (node (lf 17044376608787) (lf 139651399532616) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184553) (lf 16846119067) (lf 3522857))) (node (node (node (lf 79187223900077411688054791) (lf 3252619) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12148121765) (lf 9371810785588751548590) (lf 127008761233574)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 57729796874311) (lf 2039929)) (node (node (lf 47830836371475) (lf 105565330604086) (lf 47830836371475) (lf 47830836371475)) (lf 103916265447603) (lf 53331750363153) (lf 3293443)) (node (node (lf 10478020865789331144716) (lf 136354877866086) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12550824091) (lf 69825498701903) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707719) (lf 9445602264933595545776) (lf 1639370194860736556)) (node (node (lf 7674638256168252833928) (lf 123155906297886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 114362699776136) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 170428463505446) (lf 15101206673) (lf 3178773)) (node (lf 10551960982613777399830) (lf 139101174472891) (lf 140202833862815) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (lf 123705863954577) (lf 69823350956091) (lf 123709957996704)) (node (node (lf 110511187370117) (lf 139647641436176) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222823) (lf 1679557) (lf 17114718383)) (node (node (lf 10182836931262867980292) (lf 17046683683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11215908654132681342992) (lf 14027432133) (lf 1153061708313116862)) (node (node (lf 101715631349911) (lf 16644595832) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719513) (lf 1540282755446259734) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (lf 303139) (lf 106115691372703) (lf 61029942616103)) (node (node (lf 95118293049477) (lf 136349643374616) (lf 95118293049477) (lf 95118293049477)) (lf 1532077) (lf 118210990497927) (lf 140753327751344)) (node (node (lf 12147925125) (lf 105565196386356) (lf 12147925125) (lf 12147925125)) (lf 12953460881) (lf 14966972615) (lf 141304224555201)) (node (node (lf 87421711769747) (lf 15772336214) (lf 87421711769747) (lf 87421711769747)) (lf 9150449853405433594024) (lf 68725987057741) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 1441187619047702576) (lf 66527500754985)) (node (node (lf 113810124955783) (lf 136349911810076) (lf 113810124955783) (lf 113810124955783)) (lf 15906218149) (lf 12101532530700077023300) (lf 17181909176)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 103916265447589) (lf 14027448521) (lf 3449251)) (node (node (lf 88521223397525) (lf 16644923512) (lf 88521223397525) (lf 88521223397525)) (lf 35738222026805) (lf 52232909938719) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 83572547584016) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 9445602263833815416992) (lf 16980484301)) (node (node (lf 1812127763) (lf 136350046027806) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 12175328519692063703106) (lf 140754468946156)) (node (node (lf 118208171532423) (lf 136352327729216) (lf 118208171532423) (lf 118208171532423)) (lf 1396149973036613654) (lf 1728659) (lf 3277079)) (node (lf 122608365609119) (lf 106115557138605) (lf 140202699579599) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3539273) (lf 286725) (lf 286725)) (lf 8191210140627843104910) (lf 139101174472861) (lf 9371954918371161194654)) (node (node (lf 79791760605864921497911300) (lf 98965710602256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1035923583082487942) (lf 1630403) (lf 15906480301)) (node (node (lf 14161240211) (lf 12214255651) (lf 14161240211) (lf 14161240211)) (lf 12819226767) (lf 1794255) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 1720516) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 69823350956079) (lf 1892579)) (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 56630151028807) (lf 140203773255855)) (node (node (lf 10537312403) (lf 13087604776) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 15906480269) (lf 141304359002305)) (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 999917328870719638) (lf 3309863))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 105015911309471) (lf 1612345848116068390)) (node (node (lf 17043571204103) (lf 92369446043676) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 127008023044231) (lf 1859763)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 16040714383) (lf 9482770506747171569856)) (node (node (lf 837756402579759250) (lf 15033262176) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358203) (lf 1826911) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 175926223011888) (lf 893035)) (node (node (lf 10035389090457605750792) (lf 98966650126366) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288719399) (lf 114912455614661) (lf 16980598971)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571348) (lf 14027432137) (lf 3490055)) (node (node (lf 846764701413228692) (lf 138555109113976) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311925) (lf 140202833862875) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (lf 88521357631633) (lf 139100905906333) (lf 1843297)) (node (node (lf 92919001325703) (lf 13087408144) (lf 92919001325703) (lf 92919001325703)) (lf 57727112241161) (lf 42336097181701) (lf 69826438094895)) (node (node (lf 29138736029715) (lf 13422362659) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 1679437) (lf 210015244501054)) (node (node (lf 1261021641035644936) (lf 15435874371) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855785096552431766) (lf 1605780) (lf 3326235))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 69823216672815) (lf 15839543492)) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 828755251310133384) (lf 56630687948871) (lf 17248936145)) (node (node (lf 10537345173) (lf 126455112319016) (lf 10537345173) (lf 10537345173)) (lf 11879686313) (lf 7449747535) (lf 17249067233)) (node (node (lf 828750302635278472) (lf 15772221512) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614280873) (lf 16846151899) (lf 3424553))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 99517145063557) (lf 140200551833775) (lf 131407143297191)) (node (node (lf 87420906365063) (lf 10469531676) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 8486466154191170060422) (lf 991285)) (node (node (lf 30238247673863) (lf 136351522422836) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 53331750412305) (lf 3227907)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 53332690001999) (lf 3391797))) (node (node (node (lf 22541666164743) (lf 3539325) (lf 22541666164743) (lf 22541666164743)) (lf 100617059377319) (lf 106115557105825) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 13087522846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 936859236700815496) (lf 9372081034554964132026)) (node (node (lf 100615582834823) (lf 13087801408) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 14027432081) (lf 3293455)) (node (lf 1302559) (lf 95509714816837451367415836) (lf 123710025162911) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 1564735) (lf 193520556818512)) (node (node (lf 92918464454789) (lf 126453501706256) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929608) (lf 1646789) (lf 16040911055)) (node (node (lf 29138736029701) (lf 1925155) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 5436448781) (lf 1153061709118554334)) (node (node (lf 153933305774088) (lf 1597547) (lf 153933305774088) (lf 153933305774088)) (lf 101717107974297) (lf 188022797295638) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773784) (lf 106115691405471) (lf 15839297700)) (node (node (lf 112709673787525) (lf 126454038577176) (lf 112709673787525) (lf 112709673787525)) (lf 385059) (lf 127007486189767) (lf 130857723101360)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 14027448519) (lf 141304224751809)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184537) (lf 1126021967331868826) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (lf 12148056197) (lf 9371810785588751483038) (lf 130857387475110)) (node (node (lf 113810124972175) (lf 123155772080156) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 44535120453641) (lf 25233924200)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 101716973740197) (lf 12396576851988690042896) (lf 3326211)) (node (node (lf 10478164998020038606868) (lf 138553901154406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16845856923) (lf 53332689936415) (lf 3424567))) (node (node (node (lf 22541666164741) (lf 3473791) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 9445602264933595545760) (lf 2072813)) (node (node (lf 1204243) (lf 126454441230366) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 647245) (lf 141304224768189)) (node (node (lf 118208171532435) (lf 126456722931776) (lf 118208171532435) (lf 118208171532435)) (lf 170428463505430) (lf 8265082710607389065360) (lf 3227925)) (node (lf 10551960982613777399822) (lf 103916399665309) (lf 140202699612375) (lf 3342661)))) (node (node (node (node (lf 106662426886276) (lf 3539287) (lf 106662426886276) (lf 106662426886276)) (lf 123708011454623) (lf 35738356211759) (lf 140752589668512)) (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 13758931077) (lf 16040714415)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 15906513101) (lf 1148555359906676926)) (node (node (lf 101715094462601) (lf 16912449603) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184567) (lf 122060220809414) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 140200686117047) (lf 57731273252903)) (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 1925293) (lf 127007083520135) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 12080144436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7084346957107568115856) (lf 16040714439) (lf 17249018081)) (node (node (lf 102815008792731) (lf 136353804124246) (lf 102815008792731) (lf 102815008792731)) (lf 9150418326558640242840) (lf 53332555702301) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 1441187619047702576) (lf 57731273269289)) (node (node (lf 113811198828687) (lf 138548935098396) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 12101424440460528091144) (lf 2039992)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447573) (lf 15101206735) (lf 3482023)) (node (node (lf 103914654638235) (lf 16912449643) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026781) (lf 69825364418639) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 85771570872336) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427527) (lf 1597507) (lf 16980484269)) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 1695949) (lf 1153060609606910140)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957927) (lf 14698602707) (lf 3375385)) (node (lf 122608365592727) (lf 106115557138589) (lf 122609976598687) (lf 3375433))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (lf 8191210140627843072142) (lf 103915996946589) (lf 9371954918371161129118)) (node (node (lf 84122371432583) (lf 100065222246416) (lf 84122371432583) (lf 84122371432583)) (lf 1035927981531652230) (lf 1728707) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 1925327) (lf 69826438225983)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 855785096552530086) (lf 1720468) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (lf 123705863938193) (lf 69823350956063) (lf 15906660549)) (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 56630687899719) (lf 9372022478413690945710)) (node (node (lf 12147925139) (lf 109962437656616) (lf 12147925139) (lf 12147925139)) (lf 11879702673) (lf 1062963875027648652) (lf 17249067257)) (node (node (lf 720660063086346376) (lf 123158724870216) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115288703129) (lf 1794139) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (lf 10773132750418740527108) (lf 140200551866551) (lf 13208364209916567142438)) (node (node (lf 25840603766799) (lf 98966515908636) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 8486466157489772093634) (lf 1728691)) (node (node (lf 17044108140551) (lf 126455917625396) (lf 17044108140551) (lf 17044108140551)) (lf 12282388627) (lf 8781650092566125265038) (lf 3162371)) (node (node (lf 981871590655615122) (lf 15772418144) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341499) (lf 53332690034775) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88858040197222780681601030) (lf 106115691421857) (lf 909419)) (node (node (lf 10035389090457605734408) (lf 100066161770526) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4228259887) (lf 110514274869385) (lf 17114816731)) (node (node (lf 87421443301511) (lf 138550679928886) (lf 87421443301511) (lf 87421443301511)) (lf 828761849185206420) (lf 114912724066449) (lf 3211529)) (node (node (lf 846764701413228684) (lf 139654620758136) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738221912093) (lf 123710025195679) (lf 3473729)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 7084401006900703232156) (lf 53332690051153)) (node (node (lf 110511187370119) (lf 109960827043856) (lf 110511187370119) (lf 110511187370119)) (lf 57727649128457) (lf 1459208065340948484) (lf 13503516619794991923246)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622121) (lf 5436448837) (lf 1720444884026638398)) (node (node (lf 153933305790484) (lf 15436636262) (lf 153933305790484) (lf 153933305790484)) (lf 855784546461073558) (lf 1761367) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 69823216672799) (lf 15839543460)) (node (node (lf 7379454317793767399556) (lf 109961363914776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 828759099802173576) (lf 56630687883271) (lf 17248919761)) (node (node (lf 99516071190661) (lf 11275165736) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 6375989319) (lf 17249067201)) (node (node (lf 828750302635262088) (lf 136352864600136) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614280857) (lf 14967070875) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (lf 12148088997) (lf 140200551833759) (lf 130857387704518)) (node (node (lf 96216999387271) (lf 13087506460) (lf 96216999387271) (lf 96216999387271)) (lf 4094009381) (lf 8486466157489704943750) (lf 1024053)) (node (node (lf 47830433718279) (lf 138550545711156) (lf 47830433718279) (lf 47830433718279)) (lf 33538661720085) (lf 53331750395977) (lf 3252619)) (node (node (lf 51131384569877) (lf 15435915366) (lf 51131384569877) (lf 51131384569877)) (lf 12819325083) (lf 69825498701911) (lf 3424565))) (node (node (node (lf 40133852209159) (lf 3359103) (lf 40133852209159) (lf 40133852209159)) (lf 96218610196615) (lf 141300197695649) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 109961766567966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3154436111) (lf 110514207752328) (lf 2072701)) (node (node (lf 118207768879239) (lf 109964048269376) (lf 118207768879239) (lf 118207768879239)) (lf 34638307581975) (lf 15101206729) (lf 3457297)) (node (lf 52228882882575) (lf 106115557187765) (lf 140202833862863) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 35738356244535) (lf 193520556802128)) (node (node (lf 110510650499205) (lf 136349106503696) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331913224) (lf 13490495621) (lf 16040911023)) (node (node (lf 29139004465157) (lf 16643981347) (lf 29139004465157) (lf 29139004465157)) (lf 35737416572945) (lf 6241755205) (lf 1153061709118554302)) (node (node (lf 88520954929301) (lf 1925315) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297269) (lf 188022327394326) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 140200686117051) (lf 1892455)) (node (node (lf 95118293082253) (lf 10201423896) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 113812943986823) (lf 1153052362329948336)) (node (node (lf 10537312389) (lf 139649252048936) (lf 10537312389) (lf 10537312389)) (lf 12953460905) (lf 14966989007) (lf 17249050849)) (node (node (lf 10404369013426366930962) (lf 126458199326806) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614182553) (lf 68725987057755) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (lf 810742502202318980) (lf 1581121) (lf 1071983720075411622)) (node (node (lf 113811198713999) (lf 126454307012636) (lf 113811198713999) (lf 113811198713999)) (lf 12684992677) (lf 57729259986953) (lf 2097401)) (node (node (lf 47830836371463) (lf 13087719478) (lf 47830836371463) (lf 47830836371463)) (lf 101716973740181) (lf 12396644407632502292496) (lf 3350935)) (node (node (lf 10478164998020038606860) (lf 139653412798566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 9224227824150620029082) (lf 69825498701855) (lf 3473719))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774343) (lf 9445602264933595480224) (lf 1941709)) (node (node (lf 1543675923) (lf 10604077086) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122137102) (lf 745549) (lf 139105067180221)) (node (node (lf 118209782145171) (lf 12885778496) (lf 118209782145171) (lf 118209782145171)) (lf 170427993604118) (lf 1761491) (lf 3277077)) (node (lf 10551960982613777367054) (lf 139100906021045) (lf 122610245099679) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (lf 88521223381137) (lf 35738356211743) (lf 1153045214564843680)) (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335497) (lf 1613957) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 14027432077) (lf 141304359002361)) (node (node (lf 101715631349909) (lf 16913031292) (lf 101715631349909) (lf 101715631349909)) (lf 101717107875993) (lf 122060220809366) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 106115691307167) (lf 61029808136231)) (node (node (lf 774704907479523460) (lf 139648178307096) (lf 774704907479523460) (lf 774704907479523460)) (lf 1532079) (lf 127008023109831) (lf 2056403)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 13893165199) (lf 17249018049)) (node (node (lf 120407194837147) (lf 138552827412566) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433495704) (lf 68725987057693) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 175926223028284) (lf 66527500509225)) (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 12101532526851584983048) (lf 17181909176)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973625493) (lf 123709085573265) (lf 3514795)) (node (node (lf 103914386186381) (lf 16913358972) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311931) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 86871082516496) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298439) (lf 565315) (lf 15906480301)) (node (node (lf 10403094675) (lf 139648580960286) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1679555) (lf 140754468946108)) (node (node (lf 118209782145159) (lf 139650862661696) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091751) (lf 14430134419) (lf 3408153)) (node (lf 7010483411371519295630) (lf 139101174472885) (lf 140202699579551) (lf 3424585))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (lf 8191210140077751713934) (lf 139100905971885) (lf 9371954918370892693662)) (node (node (lf 92918464454791) (lf 105562780467216) (lf 92918464454791) (lf 92918464454791)) (lf 1384489) (lf 1859779) (lf 69826438291535)) (node (node (lf 1220629) (lf 548899) (lf 1220629) (lf 1220629)) (lf 16040452239) (lf 1794243) (lf 210015244632158)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552530070) (lf 14094467220) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (lf 123708011454621) (lf 69823216705591) (lf 15235326117)) (node (node (lf 7379454313395251101828) (lf 105563317338136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 828759099802173604) (lf 47833655336967) (lf 17248936173)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 1695823) (lf 141304358969569)) (node (node (lf 828750302635278484) (lf 126457259802696) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184565) (lf 6376104027) (lf 3375401))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 99517413531813) (lf 140200551866527) (lf 1612349146650951718)) (node (node (lf 9961593105863934074886) (lf 100066027552796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094042157) (lf 7896134315035445444742) (lf 137454121795762)) (node (node (lf 30238650343447) (lf 12080472116) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 1712209) (lf 3187075)) (node (node (lf 981886983818403986) (lf 136354475212896) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107379) (lf 69825498701915) (lf 3309873))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 106115557171377) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 105563719991326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 114362699792580) (lf 17114816699)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 846776247694688404) (lf 15101206733) (lf 3326217)) (node (node (lf 846763051944411276) (lf 139654889193596) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311917) (lf 123710025162959) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 9298023808194401697964) (lf 1585320401457348688)) (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331929636) (lf 13758963909) (lf 13503584176538449985582)) (node (node (lf 15944596496389) (lf 15033172003) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622097) (lf 6241787981) (lf 141304358985951)) (node (node (lf 1261021641035644936) (lf 876611) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719541) (lf 52232641372183) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 69823216607263) (lf 15168209060)) (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 828759099802157192) (lf 98531217785703672605851654) (lf 140753462198480)) (node (node (lf 10268876933) (lf 15771959336) (lf 10268876933) (lf 10268876933)) (lf 12953460909) (lf 7449731143) (lf 17249050873)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 14698569883) (lf 3506473))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (lf 11342749829) (lf 140200551768223) (lf 130857387704486)) (node (node (lf 113809185431687) (lf 109961632350236) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 1646665) (lf 204517485248564)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 53331750395921) (lf 3260675)) (node (node (lf 51131384569869) (lf 15772467302) (lf 51131384569869) (lf 51131384569869)) (lf 16845889723) (lf 53332690001951) (lf 3522869))) (node (node (node (lf 40134925950983) (lf 3383707) (lf 40134925950983) (lf 40134925950983)) (lf 127005338443943) (lf 7121298999747529801888) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 117658348077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 114362699792520) (lf 8389369917)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 14027399313) (lf 3522833)) (node (lf 10551960965571011592206) (lf 106115557187741) (lf 123710025097375) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 35738356244511) (lf 140752589668560)) (node (node (lf 92919001325701) (lf 138548129792016) (lf 92919001325701) (lf 92919001325701)) (lf 101716168335525) (lf 13490495621) (lf 17114718415)) (node (node (lf 10182728842672787832836) (lf 16912449571) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11215841098488869093392) (lf 7315497029) (lf 1153061709118423230)) (node (node (lf 88520954929289) (lf 16643981379) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719529) (lf 1540282755446259734) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (lf 8265006124671490523280) (lf 106115691372719) (lf 61029942616135)) (node (node (lf 112710479126669) (lf 15771828248) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 127008023060679) (lf 140753461969072)) (node (node (lf 12147990677) (lf 100067638165556) (lf 12147990677) (lf 12147990677)) (lf 11879653521) (lf 16040730831) (lf 17249050817)) (node (node (lf 10404369013426501148690) (lf 14362173526) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7084382990303170461848) (lf 53332555816989) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 35738356260913) (lf 66527500755017)) (node (node (lf 96217938911367) (lf 15771861020) (lf 96217938911367) (lf 96217938911367)) (lf 11611185293) (lf 57729796874249) (lf 17181909176)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995749) (lf 123709085573321) (lf 3416479)) (node (node (lf 10478164998020038557708) (lf 16643981419) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1548349) (lf 69825364451415) (lf 3506487))) (node (node (node (lf 40134925950981) (lf 3539327) (lf 40134925950981) (lf 40134925950981)) (lf 100617059360903) (lf 9445602264933327044768) (lf 1941677)) (node (node (lf 1812111379) (lf 15771877406) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 745551) (lf 141304224653501)) (node (node (lf 100615985488007) (lf 15772155968) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 1794259) (lf 3293461)) (node (lf 105014166282395) (lf 139100906021021) (lf 140202699612319) (lf 3293511)))) (node (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (lf 106113677893785) (lf 69823350956087) (lf 1153045214564843680)) (node (node (lf 110511187435657) (lf 10200834072) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222821) (lf 1630279) (lf 140203773452463)) (node (node (lf 10268876947) (lf 105564391079976) (lf 10268876947) (lf 10268876947)) (lf 11879702697) (lf 15906480325) (lf 17249067261)) (node (node (lf 101715094446217) (lf 17046683715) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297257) (lf 118211594469526) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 140200686117039) (lf 1612349146718330950)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925295) (lf 118211393151111) (lf 2056371)) (node (node (lf 17044108140563) (lf 109963242962996) (lf 17044108140563) (lf 17044108140563)) (lf 12550840499) (lf 16040845519) (lf 141303956119745)) (node (node (lf 120407194820755) (lf 139652339056726) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405299277976) (lf 68725718491165) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 1441187619047702576) (lf 1621361843598311464)) (node (node (lf 44533509398537) (lf 10603487262) (lf 44533509398537) (lf 44533509398537)) (lf 15906218125) (lf 12101532530700077023240) (lf 17114833147)) (node (node (lf 87421443301523) (lf 12214689846) (lf 87421443301523) (lf 87421443301523)) (lf 103915996881045) (lf 14027448465) (lf 3547567)) (node (node (lf 103914654638229) (lf 17046683755) (lf 103914654638229) (lf 103914654638229)) (lf 35738221977645) (lf 105785658223678075989245982) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 9663963152) (lf 40134926082057) (lf 40134926082057)) (lf 819750800968704134) (lf 581699) (lf 16980484301)) (node (node (lf 12013707411) (lf 11274616867) (lf 12013707411) (lf 12013707411)) (lf 11745419407) (lf 1794253) (lf 139105000063164)) (node (node (lf 6715326495144419672198) (lf 13422362691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 14698569875) (lf 3424537)) (node (lf 8191075032088930599054) (lf 106115557073053) (lf 140202699514015) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16424f4c41d08b9 0xf5c37f49eb894a 0x214048801a93db 0x1dfc42b882c93df) (w 0xe1a4f9c61113e3 0x10b438549f5867a 0x10d421f82c093ef 0x1d844098596886b)) (q (w 0x173c21fc1910ef6 0x27ee2e7859693f3 0xfec4fec3a506c5 0x28062fc859a93ff) (w 0x1fec501c86f1025 0x1d6c41c8642940b 0x9742cb875b902e 0x1f42503c4a50cb6))) (q (q (w 0x282e3bd8a0990de 0x283e0c68a0d86e6 0x2192508c5d513ed 0x1b0c327486590ce) (w 0x285612683669427 0x142406080cf01d5 0x286635e8712942f 0x1b8450dc6730df1)) (q (w 0x76407e81c2943b 0x2886501877a943f 0x28960c88a238b26 0x20543ac88710e15) (w 0xf4091801a8eb3 0x1612513c5830b0a 0x28ae37c8a298d7a 0x1be2516c15706e5)))) (q (q (q (w 0x21bc4364a2f8dbe 0x57c0b2801a9463 0x28d60ab85949467 0x161a51bc7590b25) (w 0x27ea51cc139092a 0x1c7451749fb8292 0x28f6339894c9477 0x23ea51fc3ab0db5)) (q (w 0x29064e4897b0436 0x290e1d483a5123d 0x10ce219843d0581 0x2916249824d0c65) (w 0x1bf23c7c8670f1d 0x1612523c6df0e46 0x86c4bc4a498262 0x28ba525c9c711f2))) (q (q (w 0x25ec4be8a4d8ce6 0x24d45268932949f 0x29464308806949b 0x291a529c6df0df9) (w 0x22ec45e8a5587fa 0x2966437882894af 0x29763098a5b90da 0x297e1d483ad1261)) (q (w 0x298636f84070df9 0x1f32531c71d0da9 0x18e436947cd90ae 0x110438b4a658e12) (w 0xe1a534c5fd14cf 0x124c2764a6b889a 0x124c339862a94db 0x296652c881294df))))) (q (q (q (q (w 0x9cc3284a718b22 0x29d6418882e94e7 0x29e63098a778fce 0x229a53dc4b70b3d) (w 0x29f652188a10746 0x252a53fc48f0b05 0x297e52f891b076a 0x1682540c33d14d5)) (q (w 0x107c3854a838972 0x2a1e43787de950b 0x1f7a544c72114a5 0x11841b88a8b9412) (w 0x2a3e10481fc951b 0xb02548c1311189 0xbb41b84a93864e 0x123c2c542ed85e2))) (q (q (w 0x2a5e19a8478952b 0x188254cc20903fd 0x4c448d4a9b8ada 0x2a7e098893e953b) (w 0x1c02550c1311295 0x4c40d44aa38ce6 0x24e41d7891a954b 0x4c44a74a439486)) (q (w 0x2aa61268360954f 0x13e43dd88271019 0x9c41c44aab856a 0x2abe1a08362955b) (w 0x49400d4ab1824a 0x2ad619a84709567 0x1bf255bc24706d1 0x1d543de4ab987fa)))) (q (q (q (w 0x15d42c247bd856a 0x2af6138838a9577 0x102437e4abf8872 0x2b0e37182c09583) (w 0x2a42562c2090349 0x8244704a918256 0x246c1ce8936958f 0xea41c9891c9593)) (q (w 0x14642774ac99592 0xb3c1604acb89da 0x2b3e43387ca959b 0x1c024ccc9990035) (w 0x12e42cf4ad18cf2 0x2b5636f8ac095a7 0xd8a56bc3450035 0x9ac1c54ad98812))) (q (q (w 0x2b6619e8ad895b7 0x21b2222c4450581 0x1b142c4486d950e 0x2b76126849306ce) (w 0x2b7e4a1822d1271 0x2b861268335055d 0x2b8e110821f12e1 0x2b96110820911e1)) (q (w 0x1f8c42ac85710a9 0x2ba610a861a95cf 0x20d2575c2210349 0x19cc3574aed90de) (w 0x2bc6362838895df 0xad2579c6730d61 0x17c430f47bb8f76 0x2b5c1c44af5842a)))))) (q (q (q (q (q (w 0xaa256bc2730976 0xcac35c4af7849a 0x204c2c94af98cf6 0x2bf64148afb8ec2) (w 0x4a40d64aff8c26 0x23ac00d4b01843e 0x5a40b6816311d7 0x261451988ee9607)) (q (w 0x173457f4a339606 0x2c0e19a82ac95ff 0xe9c13f82bd0691 0x2a2c22e43498762) (w 0x1d843e88374960b 0xf401d862e960f 0x16742c280fb0036 0x4e45594b098aea))) (q (q (w 0x16ac24c85089567 0xf400d80ff0d8e 0x15d458485850b06 0x18c24189ab098e) (w 0xec2c54b098c92 0x15dc54a85089617 0x2c3e5598b0d8b0a 0x6c24781350b15)) (q (w 0x289c2bb85790a12 0x2c4e24985869623 0x6a586c4831619 0x2c3458ac12f023e) (w 0x12742c34b0d8906 0x2c662ba859c962f 0x1baa58acb150b09 0xafc15e85ab0e1e)))) (q (q (q (w 0x27be0dc89ee8e1f 0x6c58dc139162d 0xd543634b1d82e6 0xdba1aac70f0b0a) (w 0x10744f4836f9516 0x1c3c58e889c8e1f 0x226c2ce83e9027a 0x22ec2ba8a2706aa)) (q (w 0xd561b58455076e 0x2292387c5751629 0x24da58ac8a3072a 0x2c5658a83a1075a) (w 0x2a3258ec6cd1175 0x12642c14a8d883e 0x2c8620f8370963f 0x2c8e093811b0035))) (q (q (w 0x107c592cb0506e1 0x1eac42b87e2964f 0x2cae2d686009653 0x1f642cc875f1035) (w 0x18c2598b0c965b 0x2cbe249862e961b 0x2c9a598c6e90d8d 0x1cbc36a4b3387c2)) (q (w 0x6a59bcb1d166b 0x16142ce803d01f6 0x2ce62ba85ab0b06 0xedc1a480ff0b09) (w 0x2cdc451434986f6 0xd262ba8348966f 0x1baa59dc575163d 0xedc13f8729057a))))) (q (q (q (q (w 0x13e45288842967b 0x2c744514b3f8d1a 0x131c2ba8a269683 0x16425a1c0630906) (w 0xdc43eb875d1032 0x1b523aec41f0b9a 0x215c40a4b458e4a 0xd525a3c871102b)) (q (w 0x22f43ae88af0e5e 0x2c54453827f168a 0xd2c1d383ab072a 0x120c36d86d5166e) (w 0x19240318257093e 0x2cde212846086ab 0x1d845a4c8130b21 0x1ff642b87fc9697))) (q (q (w 0x2d3e26f8b4d905a 0x1b7c3894b518c26 0x21c442b87d296a7 0x1c2c5abc37116ab) (w 0x21e603e887896b3 0x343db88510e95 0x2d262e68b4896b7 0x1eaa5aec4070581)) (q (w 0xfd45ae47ab90ae 0x13645a587fa96bb 0x2d861e986ea96bf 0x16425b1c33d06c9) (w 0x6f42d94b658b9a 0x2da633f862a96cf 0xb025b5c41f08c1 0x1c2a1fbc3f70816)))) (q (q (q (w 0x17543098b6d94b6 0x11425b8c42516df 0x2dce10281ff079a 0x4123a9c7550ea5) (w 0xb5416047558682 0x27d41b283630886 0x20c440c4b75867a 0x2aba5bbc7d71033)) (q (w 0x104c3854aaf8242 0x2dee1a182c096f3 0x2d625bec41f16b1 0x11725bfc5d5085a) (w 0x2e0e3088b8194ee 0x1aba538ca710c21 0x18425c2c6b705a6 0xa6413f4b8794b2))) (q (q (w 0x1b9c1604b8985ee 0x2e361f18b269717 0x165c5c7cb7706e9 0x27e25c8c5cd029e) (w 0x2d8436349f98292 0x238c03f89f896c3 0x20c44004b939236 0xa4c26f87af1003)) (q (w 0x1e163af8784972b 0xffc2194b978326 0x2e66106847908ee 0x325cdc13d0321) (w 0x11c23a6c74d0e96 0x64a5cec2fd05ee 0x6ec10049f393e6 0x2e8603c8190973f))))))) (q (q (q (q (q (q (w 0x212a5d1c57b1661 0x4f40c64ba58f7a 0x2ea62a386b2974f 0x2dee13c8b7b070d) (w 0x1ec25d5c33d06c1 0x1d7c3ec47b18ebe 0x2eb613782c08fb3 0x1f3a0f2c1bb03c9)) (q (w 0x2d6c15a475f8ebe 0x2d6e1ca8b628f9f 0x18ba5d7cb4d0c29 0xad25d8c23d0912) (w 0x1fc26e47b78f6e 0x2ed640484f89767 0xb025dbc3ed0581 0x279a5dcc40507e6))) (q (q (w 0x2d9a5ddc7250e5e 0x1df25dec6e50bee 0x3c2433c7cb10ce 0xcc0544bbf8416) (w 0x2f0e16a83629783 0x1e043ffc84d0ffd 0x2f1e05881e8978b 0x22025e4c7e308c1)) (q (w 0x18525e5c07f00f6 0x2f3e0c98bcd93e2 0x18b25e8c39513e9 0x51c1bb4bd38d02) (w 0x2f5e505819097ab 0x1d163a387450019 0x1eb23a3c42d17a9 0x2f663c087ad909a)))) (q (q (q (w 0x16525edc23d0c5d 0x4f42cb4bdd971e 0x2e2e3368b8a97bf 0x1dfa5f0c14b0321) (w 0x2f8e3f1877f90ae 0x2d925f2c41d06ed 0x1c525c3c5cd170e 0x5244724be78dbe)) (q (w 0x1a3420c8ba497d3 0x2e96383870b05e6 0x204a5f5c0750325 0x1612543c463150e) (w 0x1d845a44bed820e 0x2fbe30988291693 0x14225f8c20b03d1 0x12cc5874bf394fe))) (q (q (w 0x1b6a587c0630906 0x2fde13f8bf5872a 0x18ba5fcc8290c21 0x2ff600d8bfb893a) (w 0xd6451486c70af2 0x120c559864906a2 0xd045fe435180c6 0x2ff62418ab306ca)) (q (w 0x1b1c2bc82530035 0xd445fe83570906 0x16525fec0630c92 0x1c943754bff9026) (w 0x2cd41a886d717fa 0x120c2638503057a 0xd4603182bf161e 0x289c36d83a70821))))) (q (q (q (q (w 0x18c24183510aea 0xd4615e82b7166a 0x15e41b3803f0035 0x2acc2c2858b0d8a) (w 0xd461a8848300c6 0x1bae2318be30321 0x1fc0c84b0f80fe 0x28fc1a88bf697fb)) (q (w 0x44c0c9435180c6 0x1b3439e897a97ef 0x1b1c59c8b3c9803 0x25921a4c3b10692) (w 0x289c46d4b3d8d9a 0x2cf45c68b2707c2 0x18c12b84831802 0x2592513cb350aea))) (q (q (w 0x131a5c6c9bd1722 0x2c4603184831622 0x2e325c8c1b903c5 0x95c24f8a270d9a) (w 0x3b2513cb3506aa 0x12dc5a14b8d816a 0xf8c5924b119622 0x30063668bba9687)) (q (w 0x1b344bd4a27944e 0x165c52c86129807 0x2f165e28190980b 0x812603c33101d9) (w 0xe6c36d4c098872 0x3036366897b1817 0x162a607ca27166a 0x64c0838c11893a)))) (q (q (q (w 0x6c40987610ef6 0x127c241857916ca 0xdec1038b6100fe 0x10fc09e86db06fa) (w 0x2eec4fc85cd11f6 0x14e44d7807f0e4a 0x127c281853d0966 0x27741aa864900c6)) (q (w 0x26f451382731266 0x2d243bd4761966a 0x2d8624984f09027 0x19c03c88970ade) (w 0x4445dd88130326 0x1d8458884c711b6 0x18c24f8483137a 0x9cc49989dd06aa))) (q (q (w 0x2f6a3b0cb35144e 0x1d5c3e5834f0932 0x64c59c877d0a12 0xdec1f081110d8e) (w 0x2c4436d807f11b6 0x12dc25e8575135e 0x120c4ee89330ec2 0x9cc59a864900c6)) (q (w 0xdee1aa8c0f144e 0x175438547578d9a 0x249c2e689348ec3 0x15e41a286c68f97) (w 0x2ce62da8b869027 0x48c5edc1b90209 0x30562bc83451827 0x1d2c006801d0036)))))) (q (q (q (q (q (w 0x231427c880910a2 0x2ce45c385bd0b72 0x10fc09e8143029a 0x253c3ae85cd126e) (w 0x246c5c9807f0e4a 0x240449d8947127e 0x95c3ab8941129a 0xd540318483093e)) (q (w 0x12f42938351166a 0x1cf449c474b8966 0x1d2e1a8874b181e 0x253a404c4470e35) (w 0x24e43ae8b398e4a 0x250449b873d1727 0x95c3a58273144e 0x1b5425e8351093e))) (q (q (w 0x41c5cb88328e97 0x1fc2e185850c22 0xe7c1bf891b0b3a 0x18c24184c70aea) (w 0xfa45938b38972f 0x24e2607c94d04ae 0x2e5c49b8c0f0692 0x252458888c50b7a)) (q (w 0x1b6c5848757129a 0x192424184c70aea 0x1b541a88b3506aa 0x2d821a4c0630e96) (w 0x64430a80670a8e 0x21bc2de877b1052 0x53c5888bff118a 0x24dc4a0894d1292)))) (q (q (q (w 0x2cd41aa849f144e 0x12dc3a586d506a2 0x1b945f943558692 0x17344a7871b0d7a) (w 0x1bc2324c9490b86 0x220c2b786b30cde 0x21a4231830b062a 0x184441788310fce)) (q (w 0x23142de83e90c92 0x252448d89391622 0xd4432584831282 0xe6c1cf84b70e96) (w 0xd2436d835506fa 0xdec4a643498d9a 0x2cd41a886d50692 0x1d7438789408693))) (q (q (w 0x253449c871d129e 0x1b5458a83ad0766 0x120c24f82570db6 0xd461a4818500c6) (w 0x1b6a1aaca770c29 0xdf61a4837b8742 0x1f44324c86f0f4d 0x18c241870e8e97)) (q (w 0x274077470f8692 0x20be1da86da8eaf 0x1cbc35b48698692 0x192c434827f05ee) (w 0x1c3c263853306fa 0x1612434c0630906 0x2eec36a4a278af2 0x2c460de81e29613))))) (q (q (q (q (w 0xed413f82bf1619 0xd2403188690db6 0xecc36d486986fa 0x7f44f781a4961b) (w 0x14ac34649ef82d2 0x23ec2ea870d0c26 0x1ed4430884313de 0xc441ec8897056a)) (q (w 0x2c8c2308b27062a 0x276c48b80630906 0x127c3ae89bd083e 0x1f4443788290fbe) (w 0x2c843e9885710e2 0xc5444b47d384ae 0x236c3e9821d08c2 0xb8417f82fd1666))) (q (q (w 0x1f7c1da827f1266 0x2c843e8886f0db6 0x95c586897b083e 0x18d45dd896500c6) (w 0xdf443483510692 0x1b1a1a8c6cd0daa 0x20921bec3d307a2 0x177e2ef84f914a2)) (q (w 0x2022207c3c9081d 0x4f42ca47d18dce 0x202618a84628fa7 0xde61bc8b770b29) (w 0x161a412c3ad0db5 0x2e4c4a048698072 0x95c58a83ad0766 0xd441a48185093e)))) (q (q (q (w 0xfe45db43498e1e 0x1c3e19b875686a3 0xd2636a83490db5 0x1b5a1b7c36f08c1) (w 0x1b344f34757872a 0x27be244858a90df 0x1b541a4873b1395 0x2c8e2ba858694a3)) (q (w 0x294636a872514a1 0x1c2a599c3e908c5 0xe1a5bbc5dd084a 0x1ac25c9c3a102ce) (w 0x2f525cbc6b70a36 0x107c5dbc14717ae 0x2f665ec819297ab 0xd425f9c07f0525))) (q (q (w 0x2ffe23b84730642 0x21c2607c0d101dd 0x1cfc36c4c1790ae 0x306639d86d68e7f) (w 0x60260dc6230ca1 0x166a008c011001e 0x17842cd41818bce 0x15f42cf4c1d8af6)) (q (w 0x15d42cf4c1f82ea 0x308e0ba89989843 0x309603f80791119 0x309e1fe89dd06a1) (w 0xfbe1f783ff0581 0xe22614c5f10e2d 0x7a2615c06100c6 0x1a245554c2d85ae)))))))) (q (q (q (q (q (q (q (w 0x120c5594c2f8d0e 0x30c650284dc9567 0xd92619c6230c9d 0x30d609681ad0066) (w 0x11da4fbc5dd13ed 0x4c41b24c378646 0x305e60b88369873 0x11cc23c832f0865)) (q (w 0x20e642688389877 0x187a61ec55b0c3d 0x186a61fc55b0bce 0x192441a4c418bc2) (w 0x30c06287ce8c93 0x7c40fa81b30362 0x6c601a8586818b 0x11da0d9c13106c5))) (q (q (w 0xd4421987cf85ee 0xcb4219483587f2 0xc22621c47308f2 0x10cc1908c4581a2) (w 0x310c1fc8351106a 0x10dc19782c0906b 0x311e23984790862 0x312612b849f0ca1)) (q (w 0x214a625c2790709 0x313e2c98c4d9406 0xf52628c4310581 0x10ec1c24c538376) (w 0xc4019836898ab 0x31660dd81e298af 0x316e32e8659134d 0x1bea62ec22d034d)))) (q (q (q (w 0xbe45664c5f8ce6 0x318602c8650959b 0x1c52631c1310b0d 0x1b0c1b04c658d76) (w 0x31a6361836498cf 0x1c52635c57518c5 0x148c06042fb85f6 0x1d4e3a9800c8a47)) (q (w 0xd42636c07d09c1 0x1f3c1c24c6f8646 0x10dc1a847cf886e 0xde2638c47908ee) (w 0x3441024379894a 0x31d61e2845298e7 0x1042222c44b0889 0x94c1b2444b857a))) (q (q (w 0x31e6180838498ef 0xcf44fa82fd0711 0x21b6436870c98f7 0x31f63718c7b0581) (w 0x31d64fa8c7b18e9 0xd9263fc4bb09dd 0x1fac3f44bc39786 0x320643b845f0fd3)) (q (w 0x7a2641c44513e9 0x12943214c85806e 0x2ddc5a38592990f 0x2dd463a4c898bba) (w 0x2dd619e836318f6 0x27d263ac2d90e01 0x2e2c38a4c8b8876 0x86c2198476991b))))) (q (q (q (q (w 0x324602f8384991f 0x18aa41bc857106d 0xb0242bc6750922 0x1932649c40107e2) (w 0x10e41c54c958c46 0x32066408b76992f 0x69a3cbc7eb0f2d 0x1a645c54c9982ce)) (q (w 0x235264dc7190e2e 0x233a64ec9d307d2 0xd9264fc9af07d2 0x162c51586c50c52) (w 0x29aa650c1311492 0x2592651c33d02ce 0x311a652c8fb02ae 0x11e2637cc7118de))) (q (q (w 0x18c2638c3f9065e 0x32a637c8ca78d76 0x2e2c16084470e2d 0xcf41a081829957) (w 0x1a9633486a4995b 0x1312266c4830999 0x120c26444c58906 0x131e24184c68993)) (q (w 0x322a265c4830995 0xe4c6514c8b871e 0x27fe09489fe9947 0x992338c6630ce1) (w 0x8ec13442658476 0x99e11d826684d3 0x12c2246c47d0919 0x11fc25744b188fe)))) (q (q (q (w 0x1a3e332868e895f 0x912346c6650d19 0x5dc55f42458472 0x2c061d28b00957f) (w 0x2f92657c3a70e7d 0x85c6214cb182ae 0x2b5e2418ad69887 0x20d2617c665185d)) (q (w 0x5c50b4835842e 0x1d463a8800c942f 0x323a4c7490019 0x1d8c028400d8e9e) (w 0x1d3e3d982b480a3 0xad23b1c7b50569 0x1efc17a42b58f72 0x1ece40284f885eb))) (q (q (w 0x13e23dac80709f1 0x203427c47b99016 0x13e640784f88f7f 0x1db2367c84f0d9d) (w 0x213417a476d909a 0x1e0e418878285eb 0x1423cac8310f29 0x1fac3c940519062)) (q (w 0x1dbe3f5876e8f27 0x1eca3a7c85f0e9d 0x21843a447b390be 0x1d8e43087628e93) (w 0x1dca3dac8610f69 0x21443d0477390a2 0x1fae42887ee8f43 0x323f7c8510fe9)))))) (q (q (q (q (q (w 0x211c15a400d908e 0x1ee642387b8856b 0x1dda3b5c8270ed5 0x209c3c44777904e) (w 0x1fc641387f08f13 0x20823fac8270fed 0x209c3a847f7904e 0x1efe41387be8ea3)) (q (w 0x1e2a3cec7dd0f39 0x1f743d2478b8fba 0x1d9e3ee87668f4b 0x6a3eec9950035) (w 0x121400d45018a02 0x1206240801a890b 0x6a402c9090035 0x11ec00d48079326))) (q (q (w 0x120e241801a88f7 0x6a243c4870035 0x141c00d44fd89fa 0x202e491801a8a0f) (w 0x6a406c9810035 0x267400d480f92d6 0x209e4d0801a9043 0x6a418c9850035)) (q (w 0x263400d484792aa 0x213e455801a909b 0x6a428c9890035 0x222c00d485f927a) (w 0x6e466801a90c3 0x142200cc0190a11 0x5c28440138026 0x14261cb8abe802f)))) (q (q (q (w 0x285a445cb7b0715 0x58440748ab801e 0x2a2c22c48cd82d6 0x236a484c41d145a) (w 0x2d82491c3e107c6 0x644cc493d8ada 0x25564ec8013002e 0x25ae0b581610901)) (q (w 0x26060b581611331 0xdca4c2c41d1459 0x263643b89898fb2 0x264e0ab842d13ee) (w 0x1ae4371832b0819 0x265633987010df2 0x18b419f86770821 0x934634836906ca))) (q (q (w 0x19d42b386ae933b 0x27de16e86fc9343 0xd8a50bc42d1459 0x1afc3738bc30822) (w 0x9341a08364957f 0x32ce222838696f7 0x251265acae708b9 0x259a65bc93f094a)) (q (w 0xd9265cc425083a 0x32f619e8cbb8496 0x32fe57882710909 0x17b4660c55b0c2d) (w 0x33162bc84809987 0x255a663c58b1492 0x2422664c8ed083a 0x58442f490987c2))))) (q (q (q (q (w 0x9cc3274ccb82d6 0xc841968c50999b 0x11da628c47908e6 0x324c1908ccf886e) (w 0x12242c44c5198a2 0x334e09e859e99a3 0x335617c830301cd 0x138266bc03b06c1)) (q (w 0xb4c5614baf975e 0x1c5a169c7010dfa 0xc841604ac38dbe 0x5043a6432d865a) (w 0x336e2e3870a99b3 0x64a66ec6bf0dfd 0x17243084cdf821e 0x338e19f8c5299c3))) (q (q (w 0x339611d8239051d 0x1b842fa857b16cd 0x33a60b9810499cf 0x6e41a08ceb8afa) (w 0x343bc4ced8242 0x296c308415d82ba 0x33c60a0837299df 0x1842679c7ad10b1)) (q (w 0x17f45614cf58b8e 0x259c22088e499ef 0x10e421d88fc99f3 0xe3c5d54cf999f2) (w 0x33f62f9895499f7 0x1f6a67fc6e30df9 0x2b0a15ac3eb056a 0x343ba43eb8882)))) (q (q (q (w 0x1f6e09b85848eeb 0x16dc67a4d018aea 0x340e29080c099eb 0x2322682c4b70b35) (w 0x190a683c8870416 0x17543864d0984ba 0x4e423d4d0b885a 0x17d44aa4d0d824a)) (q (w 0x4243a84d0f8bf6 0x5c00c880e9a23 0x5c4134d138026 0x3c268ac9e10026) (w 0x2b0a68bc0b1012a 0xe3c1c34d198e46 0x10a6214870a9a37 0xfaa66cc14b19b1))) (q (q (w 0x83443e43eb8e46 0x51c1b94d1d8446 0x2a0e0bc8a829a3f 0x2b4a690ca310e15) (w 0x5e44cc4d2382f2 0x5f46114d2582e6 0xb9417487089847 0xb94174870c9a4f)) (q (w 0x34ae08381929a53 0xda41b3833d0779 0x34be3a787c09a5b 0x1ecc4084d318632) (w 0xdc269ac5531a67 0xe3c1b14d37884e 0x11246224d39867a 0x34ee38f8b52988b))))))) (q (q (q (q (q (q (w 0x2c6269ec44d1585 0xfe464d4d3f827a 0x1cb41c7843b08e2 0x5f40ba88209a83) (w 0x1dd63ba81189a87 0x190a6a2c23d1a59 0xb8c3204d47809a 0x14c431f4d4985d2)) (q (w 0xfec46d4d4b8a5a 0xff469c4d4d87fa 0x351e0258d469a9f 0x1f126a8c78510b9) (w 0x17f447d47c58e9a 0x1a4435b4d5393ce 0x355e0da81f29aab 0xd9a6acc07f0521))) (q (q (w 0x15245da4d5b96ba 0xe3c1fe8baa9abb 0x13dc27a85529abf 0x259439b895089eb) (w 0x207c08485c089ef 0x154e5da87b90e9a 0x35864cd873712d1 0xd9c6b1c6bf0df9)) (q (w 0x359e33287069acb 0x25f26b4c4190e15 0x279a6b5c71f0e6e 0x35ae6b5897b0e5a) (w 0x35b617282e703e9 0x6446a8cd510da5 0x1eb442c86d29adf 0x19326b9c2911ae3)))) (q (q (q (w 0x23ea6bac691096e 0x1fc26f4d77889a 0x184c29587069af3 0x11726bec5d11af7) (w 0xcf468d4d7f8832 0x360607a87749a37 0x11726c1c03f0901 0x355a6c2c3dd082e)) (q (w 0x15442704d5785ce 0x2f860358be09b0f 0x2c8a6c4c0290521 0x15d453d4d8b8912) (w 0x363e09c88209b1b 0xa526c8cd510319 0x216a6c9c6d319e6 0x41c6c54d959002))) (q (q (w 0x15d409b85889b2f 0x2b9e57386d29b33 0x5ec1c64d9b88c6 0x4f42e185a09b3b) (w 0x344e4bb8d129b3f 0x279c47d8d5314cd 0x36860a3837494cf 0x368e069855f01d9)) (q (w 0x157c34984bd0a89 0x294a6d2c5fb01a6 0xcbc23a4da78e3e 0x1cb4220820d1936) (w 0x1efc42086709b53 0x36b6425868c9b57 0x1eea6bfc3dd1afd 0x34b26d7c30d0622))))) (q (q (q (q (w 0x193a6d8c1370812 0x326a6d9c69504f2 0x1cb421d8d41065e 0x36d621b84709a83) (w 0x2d342704db7871e 0x34843ef4db98c26 0x118459482929b77 0x36fe35d871a9b7b)) (q (w 0x16726e0c3e911b1 0x4945894dc39846 0x12e40be859e9b8b 0x298422287169b8f) (w 0x11726e4c6df0e3e 0x15d42d14dcb8fd2 0x2d3e5a786149b9b 0x2c8a6e7cdbb08b9))) (q (q (w 0x20cc24487851a56 0x2aaa695c6131b72 0x1f8c22e4dd19ad2 0x28c45424dd38efe) (w 0x375e5f181929bab 0x11826ecca310e19 0x1b8c37f486d90da 0x377650483729bb7)) (q (w 0x377e39684351935 0x37863c087ff09c1 0xcbc19184351919 0x1af42c14c8d8e5a) (w 0xfec09b8d389bc7 0x379e37086fc9bcb 0xa42324c6490521 0x2f5c1bb4de984ba)))) (q (q (q (w 0x1926324864297af 0xce46f5c21708e9 0x34162ba8d049bdb 0x25526f7c6850e0d) (w 0x12dc2774df18d26 0x37d65aa8a109be7 0x33bc3854df78e8e 0x2d4c1828caa99df)) (q (w 0x1b626fcca611586 0x19ec37d4dfb8e4a 0x13726fec2c116ba 0x5c6c14dff8912) (w 0x380e20f83729c03 0x1a4438986bb0c9d 0x1aec3264e058e4a 0x381434883490e26))) (q (q (w 0x1f6441d4e058e4a 0x38262278c9a9c0f 0x1efa705c4051772 0xdda706c5d10b8e) (w 0x171c5da4e0f9416 0x1f641b84e118ba2 0x116659484589c27 0x34564f080191a29)) (q (w 0x334a6eccdd91051 0x21dc3864cd3893e 0x2ede20e8bb69c2b 0x23a270bca770c21) (w 0x1c6a70cc99f0bfa 0xc141a84e1b8a76 0x85c621883517fe 0x2ffe2a78614906b)))))) (q (q (q (q (q (w 0xb02621c5bd0c21 0x10d2197c32f0646 0x127c2d14a6194c2 0x27c43094e1d827a) (w 0x167a710c1931c3f 0x4e400d4e238986 0x37743ef401b826e 0x389e2ba8a389c4b)) (q (w 0x377200dc1250035 0xc0413f4e29883e 0x2f22715c6510c9a 0x15bc2774bc98efe) (w 0x38a43ef84609c5b 0x36ec2304e2f883e 0xdbe12e836e9c63 0x36f2719c1250b0d))) (q (q (w 0x335c1b14dbd84ba 0x38d62be848499af 0x296e3088a5b0e0d 0x2e2c16084470e29) (w 0x7a271bc331064a 0x19e45174e39816e 0x1a6422787149c77 0x38fe2248c4a9c7b)) (q (w 0x39a720c72f0db1 0x38dc35b4e438196 0x39160a388ee9c6f 0xa42723c3a70db1) (w 0x1ec6c34e498e96 0x35266a484609b0f 0xdca3d0c7a104cd 0x136a725c147083a)))) (q (q (q (w 0x352c3094e4d893e 0x51c20e81f49a97 0x34be69783169c9f 0x394620d826106e1) (w 0x1d4466c826306e9 0x18fa729c7bb0f6e 0x352c72ac52b0a52 0x395e24f84d89a97)) (q (w 0x3966077802f01d9 0x184a72dc31308c5 0x9ac1c24e5d8ba6 0x39862f9859a9cbf) (w 0x193a5f2c14717c9 0x1c0c528c64d14a2 0x399653a885a9cc7 0x184a733c83f0ce1))) (q (q (w 0x18a42c44e698aa2 0x3bc01780c09cd7 0x4f41c5402f81da 0x39be09781ac9cdb) (w 0x202a738c7310db1 0x1be2739c15f02ca 0x114c1c34e758e6a 0x324c1978cce9cef)) (q (w 0x318a623cc4707e2 0x30d401a8e798d8a 0x32363488c8c9cf7 0x6a2630c05718c1) (w 0x184273ec38900ae 0x5bc2ce4e7f95fa 0x3a0e3918be69d03 0x7f2623c737188d))))) (q (q (q (q (w 0x2bc42cf4e8581a2 0x2342424e8782de 0x3a2e29c84c89d13 0x6aa746c59f0b3a) (w 0x3a3e042821102ca 0x3a46638843508e5 0x3a4e49286571255 0x3a560d380550359)) (q (w 0x3c274bcc690c5d 0x15dc2c44e99816a 0x3a76365891a9d37 0x3a7e33b82510c59) (w 0xd2632683490c9d 0x18b2750c5cf0c25 0x2440d14ea38c46 0x188c3154ea5824e))) (q (q (w 0x31e61828c789d4f 0x3aa60b881771015 0x202a755c4930b15 0x2f42756c139024a) (w 0x165a648c33d1922 0x95c1c54eaf894a 0x3ace2018a469d63 0xe1407d805f1015)) (q (w 0x188c1a44eb5870e 0x50c0a687529d6f 0x160a75cc4f90b26 0xdc0734ebb8aea) (w 0x24d42ea88e09d7b 0x160a75fc43b0872 0x280c2ca4ec18926 0x3b162188acc9d87)))) (q (q (q (w 0x2eaa763c2f70505 0x305c3844ec59d8a 0x31461178c509d93 0x39fa765c17d1841) (w 0xdc2766c5b50b8a 0x53c2ca4ecf8476 0x2a5e1d18a969da3 0x1b1a769ca0910a5)) (q (w 0x107c4cf4ed58c46 0x160c01e85849daf 0xab419988889db3 0x360a199c06700f6) (w 0x3b6e1b483630682 0x248276ec1110319 0x3b7e1d5819100fe 0x1662770ced712d1))) (q (q (w 0x11ea771c5dd0eb2 0x3b642c28ee581fa 0x107c3ac4ee78b5e 0x1a1475b4ee98b9a) (w 0x3b444c4881a9dd7 0x1a6438c4eed829e 0x3b960978ee49ddf 0x55c778c5cf1cfd)) (q (w 0x3bd636589969de7 0x19740338ae11241 0x11f423f84d909b6 0x3be62b686169def) (w 0x117277dc6cb1275 0x1be41eb871f1dae 0x1a546194ed78dfe 0x95c5328b5d1316))))))))) (q (q (q (q (q (q (q (q (w 0x107c36583711276 0x267c5048a3110aa 0x3b5c38f87df0fc6 0x29964c886ff0df2) (w 0x16c477ec7351435 0x3b4462686d29dff 0x3c062b8861c989b 0x11fc51a4f038e6a)) (q (w 0x24ec1298366946b 0x12cc3264f058d96 0x3c2608185849e0f 0x1212785c0db0409) (w 0x3c362c285791822 0x3c3e19f8341038d 0xda2786cee51e19 0x1c4a788c3a9049a))) (q (q (w 0x262c38f8f138d22 0x71a78ac6df0cb2 0x1c2a78bc3c90812 0x17343ac4f1990ea) (w 0x266a78dc47f16ca 0x11fc7714f1d8d92 0x365426e4ee382ae 0x3c862f687189e3f)) (q (w 0x4c23d4f238d2e 0x1372792c55b0032 0x3c9e23e847f0cba 0x3ca625b86231c55) (w 0x197432c897f1316 0xb6412a4f2b9242 0x3cbe20187009e5b 0x3422798c0a30351)))) (q (q (q (w 0x100c37e4f3388fe 0x3c962b38f249e6b 0x3cde12683a306d1 0x19747938d950da5) (w 0xa2c3694d9580fe 0x3654589897e9e4f 0x2484129847b0206 0x266c1fe8d0d1e6e)) (q (w 0x2c5c23d4f398d92 0x3ce41b386c50682 0x1b244cd83fd1a1a 0x3c2e2f78f0a9e73) (w 0x262a79dc4bd1c55 0x3ce44544f3d94f6 0x17fc38c4f399e1a 0x280c7684f3f8d2e))) (q (q (w 0x100437d4f4190a6 0x1bf27a1c6810dbe 0x4d423d4f458792 0x3ce477d4f4781fa) (w 0x3d2607e8f089e73 0x25fc7a5c4930c65 0x3c1478b893a9e9b 0x92c1de4f058d96)) (q (w 0x3bec686836306ce 0x72c0e383d10792 0x3d2423d86d11dce 0x3c12786cf0d1e72) (w 0x232c7a385850d8a 0x3c747a4847b1e1a 0x38f40e44f059dce 0x264437e83c907ee))))) (q (q (q (q (w 0x71a786c6df0e3a 0x1b7c38e8f179e8a 0x15d476c4f0d9e1a 0x11ec78d89831e73) (w 0x3c36786899f083e 0x71c7a2cf471821 0x3b6435e86fd0792 0x3042398c47b0e62)) (q (w 0x3c344c34f4f825e 0x1b7c71e47318e62 0x3b9c39889529e1b 0x1cc64b48f05132e) (w 0x8347a3886903d1 0x1bf435e86e30392 0x3b9c201873308f6 0x21a678289970e62))) (q (q (w 0x1bf27a8c55d0c3d 0x28840c64f538e66 0x3d4a7aaced11443 0x21a40e383c907a6) (w 0x3c144cb8ee70e62 0x167429c859e8e63 0x3d4e510859490d3 0xd8a7abc41d19dd)) (q (w 0x28842cc4f59875a 0x3d6e1d383629443 0x166440d87d91459 0x53c23f8f54945b) (w 0x1cc67a487309eab 0xccc185846312d1 0x3b7c03f8921055a 0x102199c19100ce)))) (q (q (q (w 0x40c242849504a6 0x95c199897f0b0a 0x1e140c880670fd2 0x1e4c0ea80af029e) (w 0x260c23f8ed11036 0x1b3449d8d0d1576 0x261c4cd85bd035e 0x11fc0a78bdd1196)) (q (w 0x24ec6868abb1306 0x3d6a199c99b0d9a 0xf5c1f489691e1e 0x1b3449d8d0d0666) (w 0x1aca199c8cb1336 0x1b3449d48cb8d2a 0x71c1e48f591dbf 0x3b942c286c50206))) (q (q (w 0x40e4cd83331152 0x1cc40818f4508f5 0x254c7738f05132e 0x254c0818f471e12) (w 0x1cc478289971dce 0xcce32d8f328207 0x1182398ce2508b9 0x26447924ee5862a)) (q (w 0xf4c1e687169dcf 0x3c263ff84dc87a7 0x3c3e36688251275 0x28b620e81571459) (w 0x25a4792c3a71dbd 0x20e44398a851e67 0x3d1639d86d490e7 0x265a792cf251335)))))) (q (q (q (q (q (w 0x40e0818f051e8a 0x266a782c42d1a3d 0x3d2649d8f478d9a 0x187a393c7270da9) (w 0x15d42cd461f8432 0x166c030859c9eb3 0x5e425f85a09eb7 0x3d7e2ba8f5a9ebb)) (q (w 0x7c47b0c7950fad 0x51c5f28f63883a 0x21cc199897e9ecb 0x3d944748e191a46) (w 0x1b6c2ba8f0f1152 0x392a439c5c304ba 0x24ea7b1c1471ec6 0x21cc49086cd147e))) (q (q (w 0x1b52439cf5f035e 0x21cc4b48f658e7a 0x3d9e59a899a90e7 0x21ce081895310e6) (w 0x5a7b4c535002d 0x167c2d085350af6 0x15c02f84ef1596 0x3dae0bc85a29597)) (q (w 0x194c388853f0c09 0x3d6c0bc805f0b5a 0x1b0426186d50b3e 0x19cc31647119e8a) (w 0x194402f8c209edb 0x21cc4c584c30e22 0x17c2cf47118206 0x3dbe03f8b5090e7)))) (q (q (q (w 0x3c927b8c68304a9 0x2a144b44f258e66 0x1b6c40c88751e4a 0x186a792cb650b9a) (w 0x1ec0c84f73841e 0x3dde7a289869eeb 0x3cce78d841f1e65 0x3c6a7bcc4930c55)) (q (w 0x11fc7684f7b883e 0x3dfe2e68a849efb 0x11fc3928f25133d 0x1c444c18f770daa) (w 0x1c7c78e471192a6 0x3dde3648d609e4b 0x3e06792899f1ef6 0x267a7c1c1310b15))) (q (q (w 0x3e044cb4f259e4a 0x2c8a7c0c9530e22 0x107c7924f858926 0x265c4a987d906e6) (w 0x9d44c54f258e22 0x25fc12686570552 0xc2c1468f851242 0x6342308067020e)) (q (w 0x28243c187df0322 0x2c627c3c3730fae 0x107c4748e1902f2 0x1b4c49d8f87083a) (w 0x40c792885d0d96 0x22a44a98f811306 0x29fa70cc711132e 0x3ddc4cb4f258aea))))) (q (q (q (q (w 0x7c43ca8f189f0f 0x1c4470c8f868f2b 0x3c6625f85a29c33 0x3e1e37185b1038d) (w 0x3e044c18d3f1c31 0x24ec24c8d989f13 0x545328f870d96 0x17f400b87430cf2)) (q (w 0x11547c485ad0bf6 0x38640a388e91eee 0x265c08189911152 0x260c30589530e22) (w 0x4ac2c24e199f02 0x1b2c524893a9eef 0x3e2e4c18f898aea 0x265a7c6c5751eed))) (q (q (w 0x1c447c08e191f16 0x3e062ac84f09c33 0x265a7c5c6bd0df9 0x3e3e3888f899f12) (w 0x1b7c00a85ad1e2d 0x3e462d785849e2f 0x3dec4cf8f1707a5 0xf241b183a512d2)) (q (w 0x266c00a81c707a2 0x24ec0988f910d92 0x1af456043d18d96 0x266c49d83d11eee) (w 0x3e3c4c186c90d96 0x254c38889970206 0x214c36943d19c32 0x266c1fe8f369583)))) (q (q (q (w 0x2d3477b4f8f8d92 0x11c25a6c5511cd2 0x20d40e183c9079a 0xcd409b8b4d1112) (w 0x365449083a31f1e 0x12e453641c39322 0x20a45018f7d1306 0x2c0c03184ee906b)) (q (w 0x23c41a86130a8e 0x540e1897f0746 0x214c7938bdc906b 0x53c7be843f1406) (w 0x3aec4c14a6d88fe 0x24842498a6d94da 0x540e1897f106a 0x2ae20e1c8a91df6))) (q (q (w 0x3c7468080151f0e 0x3e3a41ac6cb1276 0x3c547aa8921020e 0x214c4cd893b0da6) (w 0x280c36486cb133e 0x20d44c18f7d0b9a 0x70e45481c30b86 0x1c4441acf1d132d)) (q (w 0x1b2c204893a969b 0x168c25f801715a2 0x5e47c386bd1322 0x16c400a86e30392) (w 0xf5c5684ef7932e 0x5c43b87e908ba 0x3bdc2e185fb150a 0x16c40e4899f083e))))))) (q (q (q (q (q (q (w 0x544c886e30dbe 0x286c4cb81c312d2 0x254c70c83d1169a 0x2b0a0e4c1030e22) (w 0xdcc56a84131e2e 0x1b2c4cf87d91276 0x53c7be8f7b1036 0x25a45a681c91306)) (q (w 0x38641e888a90386 0x254c38889970206 0xf2477f81c68387 0x3bb20e4cf870dfa) (w 0x17bc5b943d188fe 0x126402982bd002e 0x16bc2c581a5038e 0x1b2c49d8a490262))) (q (q (w 0x1c444cb80151322 0x5940e18987042a 0x23a41e888a90206 0x1c844cf841f1dc6) (w 0x40c00a84550392 0x7260e1898712a6 0x25a439c8ab91df5 0x261c38889970392)) (q (w 0x40c00a8f870386 0x186c28f8f688393 0x1af439a86f90c42 0x4ac7c885850b16) (w 0x72408189910442 0xf422d8c1c3130e 0x2d3639c87211dc2 0x107c49d8ad5133d)))) (q (q (q (w 0xf465a683d10d96 0xf444b484031545 0x7242d888a9169a 0x261c4a98711132e) (w 0x17ac0e241c98386 0x19fc00b43d18b5a 0xf242d086ff097e 0x3e1c0e281c702f2)) (q (w 0x7164c8801507a2 0x16bc00a83d11eb5 0x1f6c77d41c5838a 0x3d6a1e8c9830aea) (w 0xf440e245af8d7a 0x70c4c381c91306 0x40e0818711132e 0x306a0e1ca8b1309))) (q (q (w 0x262c0e2c4c304ea 0x40c41a41c98cae 0x16b430d41038e22 0x89c1fd81e287a3) (w 0x1c4619a86b88b63 0x18b433981311339 0x8b411083a9049a 0x197403e8c3095ab)) (q (w 0x124c4c1897f146a 0x4c4524858b0aea 0x23a44448ad51242 0x11f423f82150456) (w 0x164242488992a6 0x2cbc01984e70af2 0x15b449e84931d82 0x3c7251acd9512fe))))) (q (q (q (q (w 0x2484126862d0ce6 0x222644488a9146a 0x28d631087351e39 0x1be437080171dcd) (w 0x1b244cd87350ce6 0x264451a85670ab6 0x2b560988eaa946b 0x3c72444c8891469)) (q (w 0x1b042c186251cea 0xcba312c8890d76 0xbf423b48898dc6 0x15e45894a35854e) (w 0x3866311862e969b 0x16ca770c7391571 0x1c62771c5e30dca 0x3bea773c5350a6e))) (q (q (w 0x3d6c24146258c4a 0x3bde25984e69ddb 0x285e0ab8b2d142d 0x2cb62c186bd0df1) (w 0x1b6277fc5190a36 0x28247254f15875a 0x193c12b8b269e2f 0x189436a89969e3b)) (q (w 0x189631289970e76 0x262a793c57b1eb5 0x15d47604eeb9dd6 0x3da657686429eab) (w 0x188c60d8acb1c55 0x260c25b89910756 0x38563ec8e149597 0x1c227c3c57d14f5)))) (q (q (q (w 0x29743864f8f883e 0x2c4c6918d0c94bb 0x9746fb88e90aea 0x2b2c4cf89211316) (w 0x1b6c5a288a90756 0x18944c38953104a 0x1cbc7a34acb8b1a 0x2b2e565893b0daa)) (q (w 0x20547be88251151 0x267c2e68a8510e2 0x261c366893b168a 0x254c56589830c4a) (w 0x3ccc36e4f479ece 0x260c312898712a6 0x3d1c4b4873d1596 0x2b2e7b38b45133e))) (q (q (w 0x2c62799c5cd13d5 0x3c3c4cd4f4782d2 0x1d72787c6d50e5e 0x2dc0784f6784ba) (w 0x10245514f918ad6 0x3c3c1db86da9f27 0x1ddc08c4f958e7a 0x11840c983e91b5e)) (q (w 0x1fa43c28d7f08ba 0x2c002898f120e 0xccc7758708800b 0x2b2c4bf883b10ee) (w 0x267c39e8969083e 0x18944c386d50e4a 0x3e541a5800512a6 0x25a44cd899f083e)))))) (q (q (q (q (q (w 0x1b5439e872f0e4a 0x2b2c4bf807f050e 0x164a98f0f1152 0x1b6c39783ab1e91) (w 0x1600289210daa 0x358455183fd1df5 0x25a400289971336 0x2e00289970d92)) (q (w 0x265a199c49d0c65 0x2b2e00287778d92 0xcca775c71f1e19 0x92c565899b0ce6) (w 0x389c4bf8d951242 0x34ba199c005132e 0x37e2483c98f120e 0x2854795498f8e3e))) (q (q (w 0x214c4f486d307ae 0x144cb89530fbe 0xd0467488e91e2e 0x40c686833308f6) (w 0x40e2ba800b12a6 0x29b2199cf3d12fd 0x25fc2498a830b86 0x144cb89531b2a)) (q (w 0x18b435d8ed688f7 0x19cc23d8921049a 0x1b24725899b11d2 0x265c4a9885d0fd2) (w 0x2824081800b000a 0x9340e48f4c88f7 0x365432c83328393 0x19cc0bc81c91242)))) (q (q (q (w 0x1b24725899b11d2 0x254c504847b0da6 0x15d400289970016 0x124c75343338206) (w 0x19644bf898b08f7 0x19cc0e489211b2a 0x214c36986c91336 0x144cb81030666)) (q (w 0x248418f8af68207 0x317c033828b16ba 0x1b7c12b81910da6 0x266c3c288530e3e) (w 0x206c501899f17ba 0x3df40a78ee90d92 0x264423f81031306 0x2c002899712a6))) (q (q (w 0x265c77d8625130e 0x1a6c358400b800a 0x7260b6859e8207 0x1842145c12f162d) (w 0x13242cd43338b9e 0x29b613f864e942b 0x3bd241ac0051069 0x19cc5324acb800a)) (q (w 0x1b7c002899712a6 0x24ec41a8a5512d2 0x35842394a559596 0xe941fe88e90426) (w 0x3c6c4b48413085a 0x24ec52a899f1ef6 0x2c45489531596 0x18944c388350dda))))) (q (q (q (q (w 0x20d60988aba8c4b 0x2c45480051f11 0x1672002c6251306 0x5bc58c400b8af6) (w 0x254e360862a8c4b 0x29563178f2d0c55 0x3bd449d4a658d82 0x2b2e00283930742)) (q (w 0x2d3257bc2730555 0x3e0c49d4b4d823e 0x1b6c4cb4ce98d96 0x39f2565cacb19d2) (w 0x1cd45514ce982d6 0x34be38f86f89a1b 0x13c26fcc6df0ce6 0x1c845174e7d8146))) (q (q (w 0x3bd613983889daf 0x1dda76fc3931dbd 0x1dde0028edf0db6 0x4c45e18c8316e9) (w 0x1b2c49d833d0726 0x3b7e22a80051322 0x25a477d81311a9d 0x143bb899b1dbe)) (q (w 0x3b7e1d08e4092d3 0x266c0028969132e 0x12744b547778eee 0x1dde56580050eee) (w 0xd923e9ca030fa5 0x6aa4b4c24d023a 0xb5c12a4acb8146 0x3c36226838c9df7)))) (q (q (q (w 0x2d8a787c39106c5 0x22a278bc391049a 0x338a6cac7771b2a 0x2e2c5dc8ce3888e) (w 0x3c6e19883250582 0x16842ce84c31c69 0x93419f83609c6b 0x2a4e18d8a929e57)) (q (w 0xfdc34a831f0d61 0x1642664f2d8e02 0x3cf627384f10a76 0x9527a4c6910ca5) (w 0x18ac16a8f4d807e 0x1be435d862d1ef7 0x3df639786731546 0xaaa7c1c4091191))) (q (q (w 0x2d741af82af05ee 0x190c17782649f13 0x188c53942658c7e 0xb041fb8dda9f2b) (w 0x5c00c884e9bb7 0x1d527cbc8b70026 0x71a7ccc579024a 0x158400b43cd879a)) (q (w 0x11145f34f9b8aae 0x3e7e0a783729f3b 0xf141604fa19412 0x1bf437c82dd1f47) (w 0x39862bd8e609f4b 0x7fa562c1651589 0x1a0c31841ff879a 0x1a0e29484ae879b)))))))) (q (q (q (q (q (q (q (w 0x245a7d3c5cd0b25 0x28c45bb4fa98d9a 0x31da7d6c7df1f57 0x5ac0b08805025a) (w 0x4944024faf867a 0x3ece09c88049f63 0x27e26e9cdd30319 0x397a7dac07f094a)) (q (w 0x17543084fb7886e 0x321e11d8c869f73 0x356611c823b1ab1 0x2ab265dc1391975) (w 0x1b2448a4aad82fa 0x311c116889e9f77 0x8e411d829100f2 0x244c39c8c5110fe))) (q (q (w 0x3ef665d880498a3 0xcf41c48271024a 0xc41554fbf8722 0x322448c4fc18496) (w 0x91c7628445120a 0xaac15688df06be 0x5f402a8177121a 0x244c1c18fc1100a)) (q (w 0xe0e07d813d0722 0xe0c1c2805f1f79 0xe4419e8fbf01f6 0x3b1636489168707) (w 0x32227dec2f9054d 0xe0c78b4fbf8292 0xe4419e8cba8707 0x1acc31484ea9f83)))) (q (q (q (w 0x242c24f887f0ade 0x3564321831500ce 0x1ec45768ce50522 0x8ec369885d10a6) (w 0x164a7e1c8ff0472 0x3ebc44f4fc58b86 0x9e46194fc798f6 0x3f2617c8fc29867)) (q (w 0x3f241c282f71f85 0x353c4828c331222 0x3f1c3648365122e 0x24541c1833d18f2) (w 0x30cc4884fc397ea 0xcf463c8fc30cb2 0xe0c47f8bf5122a 0xcf463c8c329f87))) (q (q (w 0x3ec13b8fb29f8f 0x374a7d9cc7b1f86 0x24147e4836107ae 0x3ecc1c28413086e) (w 0x31ec09e8faf113e 0x3f0c083833d18f2 0x24547e389110cb2 0x31e61c188ff17ea)) (q (w 0x21127d9c6951865 0x38b443f4fc38fde 0x19c4858fc7893e 0xa446ac8643062a) (w 0x214c3d88aed19ca 0x241411c823b10ba 0xe3c36989150cb2 0x245432c8393113e))))) (q (q (q (q (w 0x24441c188ff17ea 0x356263ccc791f66 0x19c7e34d599ae2 0x33941488643062a) (w 0x217442987b115da 0x245a7d9c2390476 0x3f1e31186c914de 0x3f2648586591222)) (q (w 0x24541c188ff0cba 0x8ac0774fcb97ea 0x19c5524fcd8ae2 0x1b4c42e87b10522) (w 0x8e411d8bf5122a 0xe4c1c188ff1f96 0x632552c3931f5e 0xd4409e8d39020e))) (q (q (w 0x21743c28c791226 0x3f2c5fa89150da6 0x3b1263ccaa5113e 0x17344878faf8e6a) (w 0x1ae434889190b26 0x3ecc488856f0d66 0x280c09e8c79120a 0x242c672830b10a6)) (q (w 0x227c03c887f1ab2 0x21743d88291154a 0x3f2c11c823b0da6 0x2fd448a838311fe) (w 0x3f3e2e6870698f3 0x1a144298a31121e 0x15bc35986911232 0x8ec148807910fe)))) (q (q (q (w 0x1ec4672830b0472 0x24147d9891110ba 0x227c6ac890b0da6 0x23fc55289151f96) (w 0x1ae47d78bf50706 0x242c672830b0ade 0x227c03c887f1ab2 0x21743d88291154a)) (q (w 0x3f2c11c823b0da6 0x2fd448a838311fe 0x31466288ec49f5f 0x28c4385841313e9) (w 0x2fd448a86d310a6 0x322c48c838f1f96 0x2464628890f0b9a 0x31e47d7838f1916))) (q (q (w 0x3f2c369885d0f62 0x2fd448a838311fe 0x1b24339891698a3 0x2fd448a8c5118f3) (w 0x2fd463c891498a3 0x37cc32089109d8b 0x8ec2b786b30d0a 0x24347628fcb0616)) (q (w 0x1e4485887f18a2 0x19c552889f1ab2 0x1ec45768ce50522 0x8ec369885d10a6) (w 0x23fc5fa89150472 0x64a1c1cfcb0706 0x1d2c5904aa580f2 0x242c79489108e97)))))) (q (q (q (q (q (w 0x314647f865d0cb2 0x9346f9c6731d45 0x3ca632b89111d8b 0x246420985e91585) (w 0x3ebe11d8b211d9e 0x3e227d9c6c506c9 0x242c6348c670146 0x244c3398f290c5a)) (q (w 0x1cd46504f89849a 0x237c2f88ae89943 0x28245908cb11232 0x1882574c23b0f4e) (w 0x21fc7e5c22b0ae2 0x1cd45748ce5062a 0x1a5467f82c095d3 0x18b4357835904a2))) (q (q (w 0x24442b686230ce6 0x2ba432e86591216 0x245447f89050e6a 0x32841d683a9074a) (w 0x240c4898835121a 0x28245604ae98706 0xdd40a7890c9943 0x185a7d7c23b1f5e)) (q (w 0x24340a7856d1f8a 0x3ebc3eb88191eaa 0x240c574889f0e6a 0x197447f4fc58706) (w 0x3f144858f299e52 0x3ebc50488530da6 0x240c574889f0e6a 0x1af47604faf8706)))) (q (q (q (w 0x241439a8fc59572 0xe8c5544fd19f5e 0x2ae435f8d5911fe 0x227c39a8fd11216) (w 0x3ebc48283fd15d2 0x3ca47e8890a9553 0x1cd436a4aa99552 0x2aa6554891515d3)) (q (w 0x11ca6acc25117a5 0x32841ba4faf8426 0xc2c6f5887e9fa3 0x1ec41488ce500f2) (w 0x8e411d86d310ba 0x1bec35e8d229bd7 0x3ca462886731216 0xff41d188ff1bd6))) (q (q (w 0x240c209841f120a 0x2454486889f0706 0x2a0c7d84c518daa 0x170c2ba8e271626) (w 0x1b4c794890b0e16 0x28243ec885310ee 0xe0c4818c511d9e 0x314636a8915121a)) (q (w 0x8ec6288b7f11bd 0x2aa448783831206 0x3ca47c2890a96ff 0x104c67b4c518da6) (w 0x8ec6d08ecf11be 0x31441ad86fc9b43 0x1b7c6d08a0910a6 0x240c4868b7f1232))))) (q (q (q (q (w 0x1b5448a889f0706 0x2dfe3608b2e86b7 0x41c37e858906b2 0x3ca44858493031a) (w 0x214c3eb87830da6 0xd6c0a783751412 0x240c36a8915113e 0x314636f823b0706)) (q (w 0x20646288fa71231 0xd6c0a783750fae 0x2aa4487823b113e 0x3f221adc3831206) (w 0x214c628c6d31e52 0x1a445f34da19412 0x212c3b380809bd7 0xa44672868f062a))) (q (q (w 0x321c32086430956 0x37ac48880818cb2 0x217442987b115da 0x237c67b890d18a2) (w 0x2c84209841d1232 0x23fc4828da11d9e 0xd6c0c283a9074a 0x8e400480030476)) (q (w 0x240c36a89150566 0x8ec040435b8706 0xacc11c80090006 0x214c576885d0f62) (w 0x262a386128007 0x163c0048c790d5d 0x8ec32086430d0a 0x216c53a885315da)))) (q (q (q (w 0x227c00188ff1f12 0x237c67b890d029e 0xd6c554890f083a 0x1f641ba84131232) (w 0x240c36a891510ba 0x242a001c23b0706 0x3ca463c88ff148a 0xc040c6d318a2)) (q (w 0x1b5448a8ab9120a 0x3b3a001c9190dbe 0xc159c0811da6 0xe0c48186d5122a) (w 0x3ca47e3890a8007 0x3b3c50488530da6 0xc4888deb0826 0x240c36a89151232))) (q (q (w 0x8ec59040038706 0x2ae444484708ecf 0xd6e1fe835b1226 0x222650488530101) (w 0x240c1ad84130565 0xace36a89150706 0xacc48288890ecd 0x24541c189030006)) (q (w 0x20448a40038daa 0x2c8450488530e5e 0xe0c48180030476 0x1cdc00140819232) (w 0x241438f80808567 0x242a001c0030566 0x19c03f849f1c5a 0x20e443f82910c86))))))) (q (q (q (q (q (q (w 0x2a343ea83150f5a 0x1b5439289191642 0xeb444f82390476 0xeac47f83a7120a) (w 0x2012040c3831206 0x82c2b78ced1a2e 0x170c43f88c11506 0x2d64185831507d2)) (q (w 0x107c5468b2711be 0x242c5a289191bee 0x240c11d80810cb6 0x245c1d588ff0706) (w 0x24147a2890f0006 0x2061d6889f074e 0x8e620f8b550e11 0xe0c481823b1642))) (q (q (w 0xacc34889188567 0x2044888eb70d0a 0xe9c4828f45121e 0xe9c36d40818db6) (w 0x24642e68b7c8567 0xe0c481823b168a 0x3d144878081121a 0x20415989048103)) (q (w 0x8ee67982908103 0x168a1adc5510c29 0x15e46e24383827a 0xe8c1f68f2a8ecf) (w 0xd4421a8c36900b 0x3eea43fce9118e2 0xe00189170102 0x398a040c6cb1229)))) (q (q (q (w 0xe7c36d48898d22 0x230639986d4913f 0x2d9246fc6bd0b11 0x3ba47d348ff893e) (w 0x3eba482c14f1207 0x1a64649490b875e 0x243e18e8c0e921b 0x1882488cf8b0b09)) (q (w 0x109422e49138a6a 0x245e28785c0922b 0x314a48cc5cd0c21 0x4f42c94a458686) (w 0x3ea2541c5cd0716 0x1b5400189010e5e 0x2aa60b18f86951b 0x1ae25aac67b0e01))) (q (q (w 0x3c0261bc6790ace 0x19c2704c518456 0x2ea63428ba898a7 0xc4808a8d0101) (w 0x2063bb88a88007 0x3d0a3bbc3951921 0x1c7c6f548a98e46 0x2a361c88cbc9203)) (q (w 0x25a263cc72b1985 0x1b7c55f49698752 0x293e6b58a4e957f 0x331a637c38f18dd) (w 0x1cb443f4c878262 0x29863968a6090ff 0x2b251ac31b1469 0x181a055c0ab001e))))) (q (q (q (q (w 0x25a2056c6030a06 0x32fc2cf46038682 0x91c6af4607983e 0xc0878d1092d3) (w 0x359435e8e6a9923 0x380265ec6fd0e02 0x316c7494cbf8032 0x309443c88ac9987)) (q (w 0x97c035829090f3 0x331e3908b52984b 0x1ae2672c72b1e01 0x1c02679c67b0662) (w 0x151c26f451f8a3e 0x34460a1859499ef 0x241c3e24d17894a 0x19023e2c003062e))) (q (q (w 0x129431f490785d2 0x36860a7818e9acb 0x371633d84070e01 0xaaa6f5c1430b25) (w 0x16526fbc08b04e2 0x2acc2c24e01894a 0x398e2bd85a29c5b 0x912748c15306e9)) (q (w 0x8b40d64e93858a 0x3b4e36489d89d9f 0x3ca62ea85cf137d 0x3ca447785cd11f9) (w 0x1a6c26280649e53 0x29642cb4307860e 0x55c2ee859294b3 0x3e1e36489c89e87)))) (q (q (q (w 0x16127c4c6c9138d 0x4c41b28fa98d8a 0x26f27d7c24d074a 0x244c30d4fb18d92) (w 0x3eee2b3861c9227 0x3e8a787c33d1e1d 0x7840f1830305b6 0x56a54cc2011532)) (q (w 0x56e1b983710096 0x16827d1c12516f5 0xdda7e3c05500b2 0x1c1a7e4c42d02ae) (w 0x17642c94fd38bae 0x32e43ac45d98292 0x1fe63fc84ae9973 0x16227eac7211a79))) (q (q (w 0x5240c84fd78d82 0x184c28786109fb3 0x2e960018ba49fb7 0x30ba062c0030189) (w 0xc3a24c2f8006 0x36001800c8e8b 0x1d4a3a4c0030e91 0xc3a647538006)) (q (w 0x1d4600187508e9b 0x1ef23ddc0030f75 0xc3db47bd8006 0x1d3e001874e8f6f) (w 0x5723b1c0030ec5 0xc6e8415d8006 0x2aae0018aaa9ba3 0x34c26d7c0031b5d)))))) (q (q (q (q (q (w 0xc15a4d318006 0x154e0018552856b 0x36023bac0030ee9 0xc66c4d818006) (w 0x394e0018e5299b3 0x2aaa001c0031d71 0x9c41564eb98a92 0x10943b04fdd8116)) (q (w 0x1d443d182668ec3 0x1ee63dc881e9fbf 0x1d34422481f922e 0x2d9429784a70d1a) (w 0xc4c555484593d6 0x188c6664fe19a6a 0x26bc2a88896999b 0x3f966e588769fc7))) (q (q (w 0xb023b0c4250ec2 0x1afc371838904d6 0xb6416786b29fcf 0x1eec3c38d5685b3) (w 0x1c323c3c7510e9a 0x5c4284d578b9a 0x3fa64e280190026 0x36ba7f5c75309f1)) (q (w 0x3fb622e8463082a 0x16727f7c8550da5 0x3a0a7f8c57d02ea 0x1afc37c490d921a) (w 0xb7c16e81e89fe7 0x3fde1c98c7a9feb 0x38d47fcc4c90b41 0xadc15e840c9ff7)))) (q (q (q (w 0x3ffe1c88baa9ffb 0x400613a84c30ca1 0x400e2e585c51769 0x31da802c2e90d19) (w 0x27a2803c12d0726 0x10741b98a8b9516 0x1254097858aa013 0x162c01884e8a017)) (q (w 0x4e42c44495892a 0x19ac3338f78a01b 0x404636589d8a01f 0x2772809c059098d) (w 0x3b6c73c50158d92 0x39e60988e9506c6 0x405e32780630c99 0x3daa80cc66b0cd2))) (q (q (w 0x1b2c4a44f6b8986 0x6ac07d81aca037 0x407e12e8370a03b 0x18ac3168e471e99) (w 0x19ac33382bb0e7a 0x25241fe86fa9c8f 0x19b436486cb13ba 0x408672389d90cce)) (q (w 0x276481087372029 0x403c4d54e479c8e 0x3d7c2ba8a14a043 0x19b433386f8a047) (w 0x9742168376a04b 0x5a40b788f712c2 0x9741495027827a 0x391e19a8e46a053))))) (q (q (q (q (w 0x2c1a815c6cd13b9 0x1d4c3fc502d829e 0xe3424f8bde8ff3 0xcf480d4bdf8caa) (w 0x40c637f89dca05f 0x18aa819c49f0c99 0xaec81ac62d1e9a 0x10281bc66b0cce)) (q (w 0x18c281cc0b1093a 0x54c2c9503b893a 0x1cec2b886aea07b 0x199c3348349138a) (w 0x1cd480a503f8cd6 0x19a4820c5710d5e 0xcec81f89d90cce 0x410e72382bf0576))) (q (q (w 0x1abc822c71f2029 0x19a432650478ade 0x53c71750498cd6 0x173477485969c5f) (w 0x1d7412b864e9dd3 0x410c4e2866b0cd2 0x2784824849f12ee 0x29b23aece4712c2)) (q (w 0x19a43ae89b90986 0x1d76824866b057e 0x8440d58393206d 0x22dc0b78b3711ee) (w 0x1ec4149806700fe 0x1974369885d0fd2 0x24bc18584b71356 0xaec19d903f13b2)))) (q (q (q (w 0x41247238977057e 0x1d74327825713c2 0x1bfa3aec6690cd6 0x164247bc6670cda) (w 0xc2c47b83d7150e 0x391c2e6849f12ee 0x29b62128e3091ef 0x15bc35788f70e85)) (q (w 0x40643ae89b9098e 0x199c282866913c2 0xcec81f9043138a 0x412472382bf0576) (w 0x163482384c68ebb 0x40fc4ec86670a0a 0x120a47bc6692032 0x8740d281270236))) (q (q (w 0x24041f489dc950f 0x235c23084630826 0x1fc45b816f150e 0x1fa43d8829300ce) (w 0x26ac32e86d310ba 0x9fc47b89b9096e 0x1d74327901904ae 0x19a481f89d92092)) (q (w 0x24bc4bb830b0cd6 0xafc72382bb0676 0xcf41c98c388ebb 0x199c126862c91af) (w 0x384c42e48f78cd6 0x1b2c47b8948a033 0x40c2821c75d207f 0xf5c333866d07c6)))))))))) (q (q (q (q (q (w 0x193c14c86daa063 0x19ac334904313b2 0x2bc42ce475d8eba 0x411e20d8aaaa087) (w 0x199c316829f0db5 0xa7e81f89d90cd6 0x41261ec83df0f79 0x1f7c825ca0313d5)) (q (w 0x413e2ba89b8a09b 0x13ba717c6c71c5e 0x38bc45b5051813e 0x40dc36d8353075a) (w 0x19ac333866d0c5a 0x38be72389770616 0x40ae4a4872f2055 0x38bc4b083950daa))) (q (q (w 0x3842717c29f0db6 0x97459050538e9a 0x415e42e87d920ab 0xf7482cc3e71555) (w 0x19a482089c4a0b7 0xafc15d833b0cce 0x391c71789d9053e 0x3d4014815c8577)) (q (w 0xa540c8819304be 0x196403f90290526 0x41768188948a083 0x40bc1c6505f867a) (w 0x417c4bb502f8826 0xe4c82e505f9c8e 0x40bc22d905f0712 0x163482088b7204e)))) (q (q (q (w 0x1e143d887e9166e 0x21743ec89910616 0x196480789ab0da6 0x38bc4ec829f125e) (w 0x1d744e78e4712ee 0x409c82a8960a04f 0x1964369885d0fb2 0xa7c3ae89cf125e)) (q (w 0x391c4bb8e2f13b2 0x409c79989b8a04f 0x26ac36988531406 0x276432c82bb201e) (w 0x24bc3ae89cf1c5e 0x104c23042bb853e 0x38be72389770616 0x1fa471790450e29))) (q (q (w 0x19a433686d310ba 0x273c14f892f0cb2 0x38be15d89e10eba 0x2762799ce551a69) (w 0xaec4f08e2f168a 0x1b661d086d88577 0x30a2717d0311b35 0x52421f4c29889a)) (q (w 0x40be03f8294a04f 0x1b4a736c4131cd9 0xa6c1415031a0ae 0x18c765429b80ae) (w 0x21ca820c2830502 0x38bc4a4487380c6 0x167c3ee83811976 0xa6414284c9183e))))) (q (q (q (q (w 0x141415f904110e6 0xaec72389770616 0x1d744e789ab0cae 0x95c7b442998aea) (w 0x273c25286570576 0xa644dc8ac10eba 0x1d744e789ab0cae 0x18c2644299a01e)) (q (w 0xd361a684628703 0x141614c86db13b1 0x276428283952055 0xafc14f82810532) (w 0x2762140c75d0576 0xa0614082990daa 0xa6633586670c59 0xe9c14fc6cd1291))) (q (q (w 0xafe5828f9e8577 0x1b5439982bb13b9 0xeb481b42bb8db6 0x1c32282c6db076a) (w 0x17340a7841f131a 0x1f765018e008ebb 0x1734774863d16b1 0x1d760a7841f0eba)) (q (w 0xd4c4b086c7209e 0xaec4bb866d072a 0x273c36d8505116e 0x2d144f086690692) (w 0x277414f82990cd6 0x1cec4e24299966a 0xd3a14cc6d50532 0x20544f5429f847a)))) (q (q (w 0xaee2e68fcf10e2 0x1dea1a9ce1708c5 0x19ae0c885059d86 0x2a124b0cdd708c5) (w 0x25de20f814f131a 0xa524e7c41f1b79 0x1322560c4631652 0xa648084c1f80ba)) (q (w 0x36f601d82549977 0x24ba70bc2991da5 0x104c66d48f791ee 0x174434387069c5f) (w 0x3b4e0158d809c8f 0x3ba625285d70b21 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455355416580),(2,1491011),(4,193528073035870),(5,122060489285782),(6,1805979735667294212),(8,963857191877664901),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,99515802632220),(23,515044718053547161499015979150),(40,129659876868988179732037639),(64,548888),(85,900812294652559497),(86,1144037465621446814),(98,389300641935207681905832873525591345864708),(129,1153051260871901359),(173,767606847874518221258622173202),(174,212945636025492529259076435972),(192,1013428127752904902),(216,115458654150789),(217,846777897163571353),(225,1445703313504264223),(226,127008022798471),(228,968389381894381703),(242,6936818032816711508108),(255,4503234731599910820776388678795406),(284,1400689310483095607),(285,13909313428480787251208),(290,1315079681447600132),(306,886453928013460628651850924038),(307,10847144907794660253702),(308,10847144912193109417990),(320,1925297),(325,14094114949),(332,2040043),(333,1035925232752582793),(335,1387199398966370324),(345,16711688373),(346,307041168527758110209454997532),(349,4685968447312595968073),(351,3210026236890128506905),(361,9445872505100493529262),(364,130855843766437),(374,170427993677839),(378,128452426897000134244352014),(381,9445881521095975510191),(387,4848065412375731341483195644313735),(406,1053948428160475281),(407,128655813984433),(409,1585320401323089951),(420,1121527164602957921),(422,11806208970290171781141),(424,1053948428361834670),(425,3579091739246523285552),(426,176478126571600),(429,1585320401322975249),(439,31132238211059700178690070),(444,31133049917342388060471318),(445,16711606425),(446,124258908332187),(448,1035941177416278183),(449,999917328870719511),(486,1017926228882333860),(488,1153045214363123867),(489,1153061707239088283),(501,1148557008100139167),(503,1053948428361777309),(507,1139539361270186141),(519,9298023808193998979227),(532,1720444882952609823),(537,1053948428495978655),(538,1148546560793501868),(543,3468379737509561810952),(546,1148546560659218604),(549,9298023808193663434908),(556,1337604827618181168),(573,15839584457),(576,108311694327940),(577,109411205955716),(578,116008275722372),(579,124804368744580),(582,178125984538628),(586,114362699792517),(599,12027736546106405347334),(600,12027736550504854511622),(610,1035945575865450695),(611,963883583378350214),(612,1035941177416278150),(613,1035945575462789254),(614,1035945575865442438),(634,1513259508011958288),(635,1157525168114368566),(636,15053020595190753755202),(638,112709740839044),(640,113809252466820),(642,154487222747158),(643,120406322233476),(644,869295344739147911),(655,1153060606586691772),(657,1067447680156934276),(681,168797668150216573936684183442075429158916),(727,138003609215111),(728,8301904127413720400020),(748,1540281106178498585),(751,2555846082063747991168796903096350),(769,99517144965267),(771,64987068543702455215636612),(783,9445746397715199418513),(786,122060220588185),(804,31435871654534059164729352),(821,391851652166107144),(824,200118431744044),(833,12027736547755672788998),(838,1648378493358686254),(839,1648386740299874350),(850,1144045712428351662),(871,222109671292980),(876,140754199961753),(885,2398346971949840908296),(903,7674606730971398152334),(904,1153051260939149481),(915,17114800353),(920,292768064666525718),(927,136904298733752),(930,1751936540138848260),(931,11437553313091718209561),(932,1769950938648330244),(933,1337638912679927846),(934,1787965337157812228),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,7748447747163028619411),(939,140754199961781),(940,188574767759422),(941,1544791853705510950),(942,38387195238940657437827097),(943,3547445),(944,572010483352567839),(945,1769972931565568044),(947,13490364563),(949,3318031),(950,3481873),(951,3547409),(953,3252501),(954,19949194611137382822494212),(955,1121500773102297223),(959,3449113),(961,3514649),(962,3547417),(963,214020291254243630300654520572190951052600703864324100),(964,3318043),(965,3350811),(967,3416349),(969,3547421),(970,4685896367174139985942),(971,3547423),(974,3350821),(976,14647174186978827886598),(978,3350823),(981,3449129),(982,3481897),(984,3547433),(985,14352044320389790793794),(986,14499618272979467206722),(987,1783483730447679532),(988,12876304794493026664514),(989,1819512527466643500),(990,1842030525603495980),(991,14942340130748496445506),(994,1176501089039917271056484411686916),(997,9371909852130196578344),(998,3449141),(999,77378373727311667765043360),(1000,1148548761762881695),(1001,227059285286982),(1004,3547447),(1005,14094344349),(1006,1860043276791914518),(1012,3547457),(1013,3252549),(1015,3252551),(1016,3318085),(1018,3318087),(1019,3318109),(1020,252563344724350999821138575364),(1022,3449161),(1023,3481929),(1024,3514697),(1026,106115422920873),(1027,80273342496875),(1028,1441187618913329169),(1029,756685010740740136),(1030,900800198816596040),(1031,864771401797632064),(1033,137454121574547),(1034,3449175),(1036,3514711),(1039,2515281262251981717995589676318748),(1040,1134987379439861884),(1042,16711590041),(1043,1143994578694602878),(1047,16711491737),(1048,963850593599782998),(1050,14429888665),(1051,3449191),(1052,3481959),(1058,465527381693864558343302414946887023083524),(1059,819735405523927094),(1062,1035908187637710950),(1063,684627416702812184),(1064,1008886589873487968),(1066,3449209),(1067,15168282825),(1071,810728206269186100),(1072,657604719426961424),(1074,3416445),(1075,2531609),(1076,118211594543254),(1078,4685968442362645954608),(1079,139654889193525),(1081,118211594215559),(1084,900803498021822473),(1087,9408893426019897614496),(1092,140204444541154),(1093,70730683699002957085638806),(1103,16711606441),(1108,140204712665261),(1109,38884340957047103400135936313234882695),(1120,16980582593),(1125,1062976519612530863),(1126,7084373967159050666048),(1131,100617461989529),(1135,16845930644),(1141,711649014467035166),(1147,15772065832),(1151,1540340482491293783),(1152,140204712976574),(1153,4685909891719199383574),(1154,4685909891719199383577),(1155,13208337187765423038502),(1156,26296534901074886576562205),(1157,77378373754336013704224921),(1158,9408979016953410076861),(1159,62870599741582824055120008),(1160,140754468438164),(1161,140752589545632),(1162,1441221704109490207),(1163,12839492372788973019164),(1164,1585336894333091927),(1169,1134992872366907445),(1182,15101141128),(1193,15839420612),(1194,1117012568181407864),(1200,2398346971949840891912),(1204,9334921796642577686697),(1205,887309742174822532),(1211,4685896380920317272089),(1216,9150409303414520447096),(1218,1396163717603188767),(1220,238048428613654),(1222,210560637919254),(1223,9408979016955356160159),(1225,69824827285535),(1226,77380587444691851904622748),(1228,1116972980930379896),(1230,76169411014207791055470740),(1232,140753462108365),(1255,314468205850118613582657953800),(1268,1441187618913443871),(1269,1540287703718486089),(1270,139105000063037),(1271,1212485),(1272,2892057),(1273,3579091739243838603272),(1274,855785096552554646),(1275,1153060609606918317),(1276,3579060201952221798408),(1277,12618009843414641926169),(1278,7121289988699581522068),(1279,869294245831483545),(1280,1148536116574019782),(1281,3383639),(1282,2810185),(1283,31133308234815862091358230),(1284,3383607),(1285,2547993),(1286,154485544902678),(1287,279253415144636436),(1288,1720444883153903647),(1289,130857387319462),(1290,69521425950599287018160262),(1291,4685896380920652816415),(1292,1153061708313116883),(1293,17181942010),(1294,17181941979),(1295,837758051981418645),(1296,3468379737509561810964),(1297,154487692648470),(1298,423386195406536712),(1299,1212563),(1300,2056340),(1301,140754468831380),(1302,3468379737512246435871),(1303,140754603188460),(1304,3383679),(1305,689133764974657566),(1306,77378373727307269114462368),(1307,572008835561537558),(1308,115462211281029),(1309,140204713124076),(1310,130304208502836),(1311,16711590057),(1312,9297884160865784561694),(1313,833250047998459944),(1314,75564874335441879613825181),(1315,140204712665276),(1316,14094344345),(1317,9150310206077084893214),(1318,1153013872040312872),(1319,105561572999232),(1320,1121527164602957950),(1321,140754603188412),(1322,1017921280006226052),(1323,7121258447555781427224),(1324,1589822351347335190),(1325,572017632325910620),(1326,4685968444013859700798),(1327,833250051756556328),(1328,9408979016953410085045),(1329,17114833145),(1330,950367285595668612),(1331,633901471665090839272347369502),(1332,9445881521097653362847),(1333,9408668240540568117398),(1334,572008834085027871),(1335,16980394185),(1336,436900847076171846),(1337,1040455772025577641),(1338,3514721),(1339,2892097),(1340,176478126587984),(1341,1040449725517078678),(1342,833265441161150488),(1343,14094541001),(1344,9408668240540769443990),(1345,846808417636857872041712033879),(1346,1720444882952658999),(1347,60149852492600162332508294),(1348,140204712927420),(1349,1400655222267109407),(1350,824258248953725061),(1351,57429843203460139597349006),(1352,84122639171612),(1353,1053948428160475305),(1354,13758963860),(1355,9445602263833614033056),(1356,4746633540994833144396132799135892),(1357,140752589496480),(1358,756688860037414952),(1359,900804048113434676),(1360,1116976830227611700),(1361,17181941948),(1362,1261030437329993745),(1363,1143998427991883828),(1364,1040449724912705683),(1365,262470492037476332793191841836),(1366,7932928714643804070023),(1367,846777897163399315),(1368,103366442524819),(1369,109413554888838),(1370,9445602264933595545769),(1371,6936804533563641110676),(1372,1153060609606557877),(1373,1761428),(1374,7010591510957722353799),(1375,77078282130749907755303060),(1376,31434469656952309457125384),(1377,1153061709319749822),(1378,5866771764703707332743),(1379,6198831174628346757150),(1380,833250047327371304),(1381,7416419872882147139734),(1382,1053947328648847525),(1383,3416373),(1384,140754468577468),(1385,968389382095683719),(1386,13490364569),(1387,571989054014914226403918659716),(1388,9334881264245931221140),(1389,7010591510958125162646),(1390,905326891342569620),(1391,6641553030194527731764),(1392,869295895300350088),(1393,725165861937872960),(1394,725165861937872926),(1395,21542936680),(1396,16980582625),(1397,8301741982433502462088),(1398,3383655),(1399,140754468847824),(1400,950360688727212182),(1401,140754468847792),(1402,9445881507353287975065),(1403,8523224525001905701000),(1404,1153060606787821737),(1405,227055460081686),(1406,194070111248406),(1407,572010484829126678),(1408,869294244422164616),(1409,869295894495019144),(1410,170978420703292),(1411,227052842434582),(1412,16711139452),(1413,13154689157),(1414,16711688345),(1415,22065294554938933353062422),(1416,8080520668986331078804),(1417,14094508180),(1418,1121498015665127448),(1419,14094073989),(1420,14899929238),(1421,14094344325),(1422,138548666081304),(1423,1720525),(1424,1396185707835744294),(1425,14430011540),(1426,292768064666525734),(1427,571992890830938150),(1428,2629929),(1429,9371954918370892693659),(1430,140754468831428),(1431,15168250020),(1432,1017933926403367090),(1433,1441220604597764125),(1434,2072825),(1435,1441221704109391903),(1436,1157562005512503348),(1437,1761485),(1438,138550679355445),(1439,274854729019115366590001463342),(1440,138550545940504),(1441,4611978786491718869030),(1442,2089209),(1443,3137879),(1444,1860056471602651206),(1445,227055460081734),(1446,13490135187),(1447,31435650392705809278091272),(1448,31435650401713008532832264),(1449,1153061709319880926),(1450,140754468438189),(1451,210560637919270),(1452,572008833883758630),(1453,1121496924677243028),(1454,1139539361270243502),(1455,31435539689723368883929156),(1456,13960290440),(1457,828762948898160788),(1458,1540300898059345990),(1459,9224371956382669463709),(1460,139103389196484),(1461,1441221704109449264),(1462,194072325898302),(1463,572010484359217183),(1464,572010484359241759),(1465,5152281742740121736583994464714894),(1466,628944269201799122708841283732),(1467,1720444882482896927),(1468,210019539738718),(1469,828761848581095571),(1470,572008834085085222),(1471,14161617060),(1472,194068164886588),(1473,3579091739246523301948),(1474,140753461969069),(1475,572010485164728390),(1476,833265998501306502),(1477,140204578291884),(1478,62870636653085369849487502),(1479,188569935462422),(1480,6936696435076882399379),(1481,9187334333253817720985),(1482,257515709381291302889053274120),(1483,140753461944496),(1484,77379886400858658216075421),(1485,153941761531912),(1486,9445602263833815408807),(1487,67102393593621030745907350),(1488,1261030437330010129),(1489,1017933926738911410),(1490,945824577319972456969926090796),(1491,153941761531924),(1492,129754184147025),(1493,846777897297813668),(1494,8634116660276118233255),(1495,31435650392705809278074888),(1496,15167168549),(1497,99135754459968184181399577),(1498,14610298737421724516418),(1499,2398324448454548594696),(1500,1053946228801650845),(1501,141303955308668),(1502,1148538315596882077),(1503,62870636590033324993511560),(1504,7379454324941129851014),(1505,828761849185280148),(1506,180871340670984),(1507,6936696433976766767237),(1508,154485746286640),(1509,756683907134595081),(1510,154487894016080),(1511,3579082725447514095624),(1512,1121500773102297238),(1513,139103388934308),(1514,38385793097212930845515784),(1515,2287643984011888607240),(1516,163279154610184),(1517,63475173286816934754680979),(1518,391851654179504150),(1519,56829324605287432133439569433671221335),(1520,1261038134985170951),(1521,2629913),(1522,11437274089914821238809),(1523,1153061709319880894),(1524,6715326459403781218327),(1525,1261048029516038149),(1526,1720341),(1527,4685909895568966680646),(1528,6936691930377139396748),(1529,89464347903039054343880729),(1530,16711606453),(1531,1261037034399662085),(1532,226505905651804),(1533,15167946885),(1534,1261048030589820950),(1535,1585320401323008017),(1536,141303955308597),(1537,138551350526005),(1538,3579091736498750930966),(1539,7674624745369370738828),(1540,67102504256071074493677710),(1541,16711688375),(1542,1135044007576469557),(1543,62870636662092569238446216),(1544,1212549),(1545,7748434239113395355795),(1546,824246153520529555),(1547,3137895),(1548,16711950520),(1549,15503769766),(1550,123709756727494),(1551,1035941177416278159),(1552,14430027926),(1553,9150553435095270719608),(1554,89464348038143194538647559),(1555,869298644079460476),(1556,9445881521098324369567),(1557,896317493198864519),(1558,6936754985170774499476),(1559,314470321470415540720478142508),(1560,12654934849062871531528),(1561,130857387352239),(1562,6789217068524942598277),(1563,1153060607928934576),(1564,828761849185206425),(1565,77379886400860857776210079),(1566,1153045214564835488),(1567,1153045214095073440),(1568,1153045214363574432),(1569,1585335794821480477),(1570,71937838568131166416920721),(1571,9335106449725059424416),(1572,127008760193063),(1573,8523251547150365376687),(1574,4464580488032411901977),(1575,207264250781718),(1576,1153045214564393105),(1577,12101681162682389569604),(1578,9408708773487305965734),(1579,846777897163235461),(1580,6936818032816711508116),(1581,1035937873579024425),(1582,8301904129062719373460),(1583,140754468946108),(1584,127008760733831),(1585,115461875736729),(1586,1153061708313157822),(1587,1022420481855627428),(1588,1022418282630906004),(1589,118210654806169),(1590,99135754491495030840434705),(1591,9445786914167249608864),(1592,9445602261634590810272),(1593,67102393539577835217404049),(1594,1153060605445644453),(1595,828761849185075333),(1596,17114603727),(1597,828762948898250902),(1598,626473528607488226524638052502),(1599,1040445876621869191),(1600,38386604799001366425370655),(1601,77077654905422054855901334),(1602,6936718953624775065733),(1603,99516071067780),(1604,572004985794191382),(1605,1148524020133961878),(1606,1148546563343655089),(1607,633896030576466285619334971551),(1608,14942159953224739758086),(1609,1139539361538744494),(1610,15973802182),(1611,7121271975399778410646),(1612,6789226065828525580436),(1613,1153061707239112876),(1614,9298194926832661831741),(1615,9298059818841827450941),(1616,20871848040),(1617,1148518522441425049),(1618,9297978755151536250903),(1619,138004548583588),(1620,1153060608667058340),(1621,77380661348778229326250143),(1622,7896021713497137275014),(1623,136904298733749),(1624,11437373174605322436639),(1625,77077654905422054654574742),(1626,207262304419900),(1627,8486403092793753395252),(1628,103674760797668853661835295),(1629,1925173),(1630,1153060605445709972),(1631,8634058124478226407589),(1632,140752589668559),(1633,1035937876733272169),(1634,116011698274436),(1635,1148557009174143198),(1636,7379517371482253041727),(1637,6752319063033396625460),(1638,130857387352233),(1639,77378373727311667630825632),(1640,14094073925),(1641,118211593429015),(1642,7047444454062500708488),(1643,846777897163571333),(1644,14647012062339038109700),(1645,1720444883154198590),(1646,139104060145843),(1647,1261023840260128773),(1648,1585320401323122719),(1649,77078245219249011094184093),(1650,1148541614937079953),(1651,1139531116677685405),(1652,6789226075723727536263),(1653,7932901679850289528979),(1654,968373436358566035),(1655,572010485298987070),(1656,1396149973036507155),(1657,1153060606787821713),(1658,1585336894333083677),(1659,12102005421855090458632),(1660,869299739899117598),(1661,869298094457921700),(1662,77078171589914098054824056),(1663,140754468438203),(1664,14429888669),(1665,887303695062114436),(1666,127008492937417),(1667,7084274891259944075280),(1668,13208337187766832390185),(1669,14093884489946423025695),(1670,16980385980),(1671,9150589481488032718968),(1672,1540278906014343187),(1673,981897982156210240),(1674,1144034165945630846),(1675,12618036865012607426579),(1676,1148557008100139198),(1677,869299193969549462),(1678,869283249304879120),(1679,1396149973036556313),(1680,227057674731582),(1681,968389382095757447),(1682,9150553421901131186296),(1683,210015244132399),(1684,1720444882952527919),(1685,532345652543115231215155879944),(1686,614076294861681134167680811156),(1687,140204713132268),(1688,32038895664264827462058000),(1689,12433582936723997425730),(1690,262470492148165809933201719312),(1691,1396185707433091110),(1692,869298094457921684),(1693,140204713033950),(1694,9445881522747390484639),(1695,14899929111),(1696,1148539963723669685),(1697,9298127387684947132540),(1698,614076294861681134166875471909),(1699,1612345848115683335),(1700,108210667240147475707183151),(1701,13209454081026391023695),(1702,869298644079050780),(1703,1139516820879220884),(1704,18858582120),(1705,9298163434072474353694),(1706,1153061707843240112),(1707,14093884489946423287870),(1708,139103388999853),(1709,76473191982101192137539732),(1710,980480551227314684194674253890),(1711,1139516820879220900),(1712,141295566217280),(1713,140754468438195),(1714,13208364209916567281737),(1715,210015244607582),(1716,1720444882952659003),(1717,141295700901952),(1718,10551960975468025602070),(1719,544992731194376200),(1720,19932323944),(1721,4464580462741496823816),(1722,1148544913740849353),(1723,9408974489713611079710),(1724,99135754491495030974652441),(1725,14094897809208430542927),(1726,1720568580225638479),(1727,1441221708136063035),(1728,19949194611138482535448580),(1729,108312969494662),(1730,1441220604597854239),(1731,99135754568056224505602065),(1732,89464347758918367367462917),(1733,14429618245),(1734,127008023060630),(1735,9297974246605583335548),(1736,544992731194376212),(1737,4464580466589988847624),(1738,66525352976425),(1739,14428971029),(1740,118210654806173),(1741,544992733879042096),(1742,7932955736241568268447),(1743,118210788319255),(1744,10330568524683177787400),(1745,7637744768021773295756),(1746,1040449725315408017),(1747,17114833084),(1748,9408839382824637423773),(1749,32947139699609123953328172),(1750,1837529677708247086),(1751,14905446628855839596585),(1752,626472620363583494314794393752),(1753,127008761110703),(1754,77378373745326616365891759),(1755,77378373745326066475860143),(1756,31435650401713008532815880),(1757,176480139853886),(1758,810742502202318997),(1759,1148548762098712766),(1760,9150287690829337731133),(1761,74961592138865116760277112),(1762,140754468380845),(1763,968389382095954055),(1764,9408979016955356176565),(1765,238048629997628),(1766,122060220711062),(1767,572008834085142588),(1768,519972560299795235629690440237428496515116),(1769,2398355985746165415956),(1770,1860056471401144375),(1771,176473294143496),(1772,1589840494832894014),(1773,9335115479463631356061),(1774,227053312335894),(1775,1148546562739675308),(1776,10367538587771379154952),(1777,2056388),(1778,106115154485405),(1779,140754468692156),(1780,89464348038150891455676424),(1781,1540282755445891091),(1782,9445602264933595340945),(1783,210022760964190),(1784,9150661547879103561848),(1785,16980435108),(1786,1400689309610598431),(1787,6789226070776663449735),(1788,2089213),(1789,17114800312),(1790,77380587633866126401118382),(1791,12101951378659562012680),(1792,1540287703248609302),(1793,1396185707835744278),(1794,1148554809681100897),(1795,2941239),(1796,9445881505701806047391),(1797,633902377769191262887582359709),(1798,122408425186410819356295234),(1799,1265545583842869270),(1800,119688342092277903713206338),(1801,238048428613670),(1802,1400689310483333182),(1803,1925245),(1804,15503753380),(1805,9408965499558397796542),(1806,999917328869679127),(1807,154487894032464),(1808,3579091732646768836616),(1809,1040449725516660871),(1810,176475777458198),(1811,118210990350469),(1812,1860056469454905366),(1813,8523413684433464918150),(1814,115462077063302),(1815,1720480069539602523),(1816,572008834085142576),(1817,115461875736723),(1818,1040453574142902404),(1819,77380661366799227187093649),(1820,7564011834922329342097),(1821,140754603188429),(1822,1153061709118038175),(1823,8523224525002509770911),(1824,16980582584),(1825,53198639737299335484866695),(1826,7895918079571503816727),(1827,1720444883556900943),(1828,11474343210751126437896),(1829,1396151622303997977),(1830,12101960372664677203976),(1831,86441664383096057816621070),(1832,1396172513696210991),(1833,421967749342159459622661945971799740268548),(1834,1612345848116158543),(1835,12101960385859286540356),(1836,7674638256168252850309),(1837,1441187618913361937),(1838,1585320400517718047),(1839,7010591510958326538409),(1840,140202431144134),(1841,999919528229519510),(1842,3088737),(1843,213312571277356),(1844,1585320401457192977),(1845,130306222104724),(1846,828762947890700311),(1847,828750302635163781),(1848,139104932864184),(1849,6198822165229935296552),(1850,139105000063201),(1851,5152207464524449711864144851091606),(1852,846777897163423897),(1853,6789217058628868055173),(1854,936859236566376601),(1855,436900847076171798),(1856,999917328870596761),(1857,1148557009173881022),(1858,57430433512784046031290513),(1859,7932991765588678590617),(1860,7785431306752970793092),(1861,1035950523265114246),(1862,8486470663288422318214),(1863,828749752879423623),(1864,1396163716931960851),(1865,1315079681783144452),(1866,828750302635262087),(1867,882806694182420628),(1868,62870636653085369849487496),(1869,14698446996),(1870,98967321780264),(1871,15168086189),(1872,1585320400987488287),(1873,15839584420),(1874,55616491367525793297211525),(1875,15839584452),(1876,6752265023136403062824),(1877,1646740),(1878,815243901531111464),(1879,12618036868861838041110),(1880,855785096552300583),(1881,140204712665245),(1882,470472832268456841484048564264),(1883,136905171460193),(1884,17614238560735380151456110419145769004),(1885,1761476),(1886,53198824209243672341971077),(1887,58337718276893112024162344),(1888,1720521),(1889,227054990180374),(1890,139103724544169),(1891,1035925232349929606),(1892,197370860912702),(1893,118210789040263),(1894,563003285842878486),(1895,8301904129062719357064),(1896,1540278906014588953),(1897,20856405592772658254225414),(1898,137454457340082),(1899,140204713017569),(1900,1720453),(1901,7268863942938726662278),(1902,1261037034668236822),(1903,139104932520089),(1904,1139548159779283125),(1905,1148541614736162970),(1906,1441187619047546897),(1907,1153061706366836926),(1908,12618144960200965808201),(1909,140204712517791),(1910,8191322758109002350724),(1911,1153061707239112879),(1912,436899747228540950),(1913,436899747228737567),(1914,8523224525002509721750),(1915,1040445877025054916),(1916,140752589668553),(1917,810740302977540228),(1918,16980590817),(1919,140754468610253),(1920,1153045214564450449),(1921,1139534415682338961),(1922,1396185707164459033),(1923,1071983720075485385),(1924,15680200877151237996552),(1925,68009715161149554038136982),(1926,9408663734191356371094),(1927,846777347407683732),(1928,846776247090618516),(1929,1153061709118496990),(1930,140754199945369),(1931,100617462030484),(1932,8191322758109539254407),(1933,77077654891907955962388625),(1934,71939609680715828844527671),(1935,13909313446075121041416),(1936,9445881514501254799550),(1937,1153061707440578750),(1938,14430085321),(1939,122060489285767),(1940,1144031963700273247),(1941,846779546632364201),(1942,77380587570815734637731997),(1943,1153060608667033757),(1944,7416419872881677353108),(1945,59485103004315633721503244860258795536),(1946,1153060609606557853),(1947,869298094323605652),(1948,1761413),(1949,69823804979453883109933190),(1950,8818579612809165349060),(1951,1153061706232479903),(1952,1697904892972556313),(1953,1540300897387995167),(1954,2040033),(1955,122060220391577),(1956,140203236311206),(1957,15839338660),(1958,887308094182588581),(1959,1253509),(1960,9445746397715132317841),(1961,391851652166107156),(1962,1761481),(1963,38386973864503722820165663),(1964,14899929286),(1965,122060220809351),(1966,999917328669073543),(1967,14899929223),(1968,2547999),(1969,3468280650071825137689),(1970,2040001),(1971,314467903397401868480129982505),(1972,1860043827621445670),(1973,8523395679382683246727),(1974,16980394148),(1975,257520848090832965900962177049),(1976,8744680027829260558468),(1977,1153045214564442269),(1978,1261048029516054545),(1979,14094147737),(1980,15839543497),(1981,8707881120222623891621),(1982,139104932495528),(1983,14093884482798926438455),(1984,113812943962248),(1985,9334917296341484306460),(1986,14430052500),(1987,138553498476640),(1988,136354475253856),(1989,140754468626620),(1990,14429692057),(1991,1720444884026400823),(1992,7563957791726800871560),(1993,140754468380829),(1994,127006882062505),(1995,981897982155882520),(1996,99516138307731),(1997,8634089656273023344775),(1998,77380661434355422365933740),(1999,1396163717401862169),(2000,1860034479021023257),(2001,101167217844371),(2002,9445872513899673673902),(2003,1540300898059345942),(2004,1466516),(2005,1860056470931382303),(2006,1445725305213296671),(2007,106115020169369),(2008,138552827387990),(2009,950360688592978068),(2010,31133418915280303409061913),(2011,7121271975400583848105),(2012,1585336894333091871),(2013,1153045214564819104),(2014,7047484994707095077028),(2015,572004985794191385),(2016,100617462030469),(2017,3006791),(2018,1153060606318223541),(2019,122060220211335),(2020,11437553330685045162015),(2021,140752589103249),(2022,8301827550826086908040),(2023,1720444884026662999),(2024,544992733207773206),(2025,1720444884026613847),(2026,9408979012007553851551),(2027,15235317908),(2028,1261055726500126728),(2029,193520556818509),(2030,6789226074625289691271),(2031,252559716987521837668862312452),(2032,144294679032498808326202026140991415001134),(2033,9298059812248247607377),(2034,210560839303228),(2035,626473528607488226524034048150),(2036,1008926177124515936),(2037,262470492037476332790507159556),(2038,122113314174702019414515753),(2039,28253823080),(2040,122060220588179),(2041,140754468831411),(2042,1067448230181314708),(2043,824258249356419222),(2044,69521425950597087591841926),(2045,67103316016415098771914884),(2046,864795044384989340),(2047,846777347407683748),(2048,1040455773166313607),(2049,119687567288493311217205314),(2050,1648378493358686257),(2051,824258249557745797),(2052,292766964819157014),(2053,13490135173),(2054,115461875736709),(2055,1925321),(2057,963883583378350217),(2058,16913358969),(2059,130857387704455),(2060,207262103035942),(2061,15772057721),(2062,828750302635253896),(2063,1396172513494884393),(2064,1925192),(2065,1035949974515990728),(2066,17181941995),(2067,3468379737509964488712),(2068,89464348038150891925479432),(2070,1860034478551121945),(2071,89464347903039054343864345),(2072,38387859353261304466300969),(2073,130857387704391),(2074,1062973768954380456),(2076,6051239202691822452869),(2077,129757540024453),(2078,1540282755446136851),(2079,15771967609),(2081,8191322743814277611670),(2083,17614096554156082120668585983862038572),(2084,15089914069593136472110),(2085,1860043277261791305),(2086,1445712111543705673),(2088,936859236700463249),(2089,2576128492272046993798198600974340),(2092,20771337592410081520240230993746149422),(2093,2535563670948496279326200072478766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543380,get4 s2543380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155241fc74f107d 0x5c460945559a66 0x1852609c579068a 0x34ce2a684e10a2a) (w 0x184c026802b20a5 0x1acc2a38d7909c2 0x6440c980f51a66 0x216c3c2880114ea)) (q (w 0x1fc32e86d310ba 0x1cd44f089c52042 0x199c33086690e3e 0x276445b82811322) (w 0x24bc70b89dd0532 0x198670b89dd204a 0x22de14c903f13b1 0x1d403687490f85))) (q (q (w 0x22dc330492f862e 0x22de20c87088cc3 0x1d424c8c5290b21 0x1fc2704d7980e6) (w 0x252665d894889c3 0x32ee0a1814d0ea5 0x385e0bd85eb1631 0x131a690cd2110a5)) (q (w 0x313c369501180c2 0x348669086d2989f 0x40860a7804906e9 0x1172815c7630f3d) (w 0x40ac13350378826 0x108c20c87baa057 0x277439a9024a07f 0x277614c89d90d92)))) (q (q (q (w 0x3042797c7391e5d 0x27744e25025826a 0x276432e88f6938b 0x244e248f78532) (w 0xa0433386690d66 0x1b4c42d8a750b9a 0x278414c89d9138a 0x14ae2958aaa8503)) (q (w 0xa04333866d1a5d 0xa0614c89d9202a 0x45a333c5b917fd 0x190208bc7450ee2) (w 0x1b4a334c2eb05e6 0x343bc466d996a 0x20d4330400d82b6 0x276480d82811372))) (q (q (w 0x151c274415b8532 0x26ac47b89488503 0x40fa0adc15b201e 0x17c47ea429987ca) (w 0x1d4c25685948cc3 0x14bc38347719976 0x1a0c2c847798b22 0x1c6639587188d07)) (q (w 0x9a247bc3fd1f05 0x9a6148829505c6 0x259447d838f192d 0xa4474982929293) (w 0xb3616682949357 0x26e6384863d06ed 0xffe6d483ff1935 0x20824e2c56d09cd))))) (q (q (q (q (w 0xe4c56c49d9811a 0x1b0c1c641298252 0x2374094896693bb 0x295e52b88a293c3) (w 0x2b664f38c8b12c9 0x19425ffc15b18f9 0x2de41c34c7d84fa 0x10c421b82c0992f)) (q (w 0x362265ac15b070e 0xa414a4d2f8042 0xe4c4b240298042 0x278445e4d899176) (w 0x8fc1ef834e93c3 0x36a60658064847f 0x3e0e4518d4f1149 0x32521e1c3c30e15))) (q (q (w 0x19cc3194fd58d22 0x105c21087b6a01f 0x406e17880c8a02b 0x41064a78df91299) (w 0x56c49c8d5b12f5 0x41161d283689ab7 0x2a8c1eb829f1951 0x85445f429f8ce6)) (q (w 0x1cd439b8970a09f 0x3bee01b8efaa0a7 0x193a21dc43b1a31 0x137282ac6230d22) (w 0x250a82bc4a700de 0x27244ad89711abe 0x417e39a8942a0bb 0x584830c16b1041)))) (q (q (q (w 0xcf463b8bc31906 0x22ec4b289e71b12 0x18aa831c15b129a 0x54c1b950658d76) (w 0x253c82a8944a0cf 0x41ae3408254a0d3 0x3a9a0e6c1cd08b9 0x10d2836c945147a)) (q (w 0x56c160443582b6 0x22ae0ad88aa8583 0x222a219c15b0865 0x56c5cc488b82b6) (w 0xfde0ad83f69733 0xd425dcc15b1771 0x56c1f7435182b6 0x30ee0ad8c3a87df))) (q (q (w 0x2b32637c15b18dd 0x56c2224acd82b6 0x323e0ad8c8e888b 0x2d72649c15b1925) (w 0x56c6554b5d82b6 0x2dd60ad8b749957 0x32ca641c15b1905 0x56c0094cb382b6)) (q (w 0xb4e0ad82d28027 0x5a196c15b0659 0x56c00c401782b6 0x37260ad8dc88033) (w 0x37f24c7c15b131d 0x56c6ef4dfd82b6 0x382e0ad8e0a9bbf 0x38da197c15b065d)))))) (q (q (q (q (q (w 0x56c43f4e3782b6 0x29860ad8a6090ff 0x311a646c15b1919 0x56c7d24c4782b6) (w 0x3e760ad8f9c9f4b 0x3cb2549c15b1525 0x56c78d4f2d82b6 0x3e6e0ad8f9a9e37)) (q (w 0x2a626edc15b1bb5 0x56c65f4a9982b6 0x2eb60ad8bac997f 0x3f9a486c15b1219) (w 0xfac4a7415b82b6 0x22921f5c8e31272 0x20827f3c38f074a 0x1d04637506f82be))) (q (q (w 0x3ac6758829098df 0xe2a838c01310bd 0xe4c1b1507382ee 0x1eea83ac95b067a) (w 0x6442350778836 0x1a5462250798026 0x2082622c279064a 0x3e6c009907b8032)) (q (w 0x21ea2b0c5610aae 0x341e6838217041a 0x1652780c22f1e01 0x5c8384f9b893e) (w 0x19dc31650718032 0x69a83fc24920fb 0x19dc3195081827a 0x2a4c23750838492)))) (q (q (q (w 0x298455a50858866 0x4c00c880a94c3 0x421e5498476956b 0x29861fe872314c1) (w 0x11e423984311525 0x324c5498ccea113 0x3bba667d08907e2 0x113c1604eef889e)) (q (w 0x3640ff8204a113 0x2c402041ff82ca 0x4c00b907a8083 0xf641ef87baa0f7) (w 0x42361f488c2a117 0x6e416080b9108d 0x2e60f481e30376 0x2b96572904f11a5))) (q (q (w 0x21ee104821110f5 0x21ec45f821d10f9 0x2b1e56388c290f7 0x397a827c3370559) (w 0x3440734e5f888a 0x1a60348190a11f 0xb0255ec16b1579 0x2e2848c31f0656)) (q (w 0x6ec16040b987ee 0x7a40f180b52127 0x9347ff509587ee 0x112422182c0a12f) (w 0x184c0338280a133 0x2b644a642818326 0x230c094891aa137 0x6e454c509d923a))))) (q (q (q (q (w 0x3a5e1268e969533 0x3fa284fc34510bd 0x2592850c5f70bfe 0xd1477a5061a0c2) (w 0x1a4419586b0a147 0x2ad600b8ab4a14b 0xb0283cc01720f1 0xcf477a44318862)) (q (w 0xfdc62c82c0a14f 0x3bd43618a7298b3 0xbae1758266a153 0x22ea855ce9120ce) (w 0x42127c1c8a71f06 0x203a842c1e30376 0x11241c5817702e2 0x2a347878b5d04d6))) (q (q (w 0x41ce1389072a15b 0x9ac07e83d50581 0x56c839838b101e 0x3ffc66b82472132) (w 0x2b6a07ed0ad067a 0x3f42038b5d2132 0x56e03382a481fb 0x10ca1eac15f1531)) (q (w 0xc9e4858479064e 0x1ac2218c4370861 0x5dc428490b947a 0x5c44274a9982e2) (w 0x2d7484c907315b6 0x22ec5468f0f1786 0x4262857c89d067a 0x2b6a7ffcfff048e)))) (q (q (q (w 0x9d415550b18892 0x3ffe5ae8ffea167 0x2e613782750171 0xb0285ac7351879) (w 0x25ea5cfd099173e 0x164285bc7410e6a 0x4192618c4a51862 0x22ec85cca1b0ce6)) (q (w 0x2b5e56b90a8a177 0x11d285ec50f09b1 0x8540d350bf865e 0x5c44cc50c182ce) (w 0x260464150c382ee 0x2f0c65a8b74a18b 0x404c15650c7867a 0x432e1618aaaa193))) (q (q (w 0x413a866c24917a5 0x5944cc40a18142 0x2adc842504f82be 0x1a543274ab787f6) (w 0x15742b48954a10b 0xb045c58ce28ad3 0x1d6e3ad8ed099c7 0x2552867c14f0319)) (q (w 0x17bc85a50d18bde 0x435634d86b4a1a7 0x1c6286bc5f712a9 0x15c4cc47198be2) (w 0x436e34082c0a1b3 0x3cac6338bd30581 0xaac15782f716ba 0x3cae0af884697a7))))))) (q (q (q (q (q (q (w 0x437604b808b1041 0x193a86fc0630509 0x2f4a870c7090d0a 0x91c1604bd3849a) (w 0x438e1b18369067e 0x2dee74b8b7b0901 0x3a5e46284031271 0x642872c65313a1)) (q (w 0x1a8c38d4bc99792 0x37866f081908d47 0x32aa873c7ff09bd 0x1f743bd4e099c12) (w 0x395e2a38e568fbb 0x3db404b808b090d 0x43a6126860317a6 0x2552663c69d198d))) (q (q (w 0x435a875c5e30bda 0x2eb484250d78bfe 0x424486450ed8582 0x42a41a18a130a76) (w 0x41ba509c2731dea 0x1a143294ef582ca 0x93c24b8632a0df 0x3cae0b28f2aa153)) (q (w 0x432630a8a7708c5 0x120a764cec90c81 0x95c1ba4c2b9856 0x5c40bb8820a1df) (w 0x20fe41f8670a1e3 0x2552784c4a51e11 0x1d3480a50f38ab6 0x43d6224838ca02b)))) (q (q (q (w 0x117287bc5670c41 0x17c47b94dd79bae 0x43e60de81e09ee7 0x12ae25684ab1fd5) (w 0xb027f5c49f20dd 0x255218ec329063a 0x131c32a43298a6e 0x41de20a9076a0df)) (q (w 0x2f9e34f844f17cd 0x10041f88433210d 0x3db2193c213064e 0xb02843cefd0d76) (w 0xe343618343210a 0x159c65f50fba132 0x265485c86e10ab6 0x279287ecefd210e))) (q (q (w 0x43fe2e185dd0876 0x632880c55109bd 0x2e3c2c951038292 0xb4e17c82d2971f) (w 0x2dca882c30b0529 0x150e350853f0a86 0x10d25b9c55118d9 0x14fc56151079152)) (q (w 0x194a884c6df0e2a 0x9e487d510b8d26 0x11c433d8432a21b 0x35c160510f8df6) (w 0x1a7c6498a46a223 0x1a7e45484351d06 0x18ba454c2f70ca5 0x23e2523c62b20d6))))) (q (q (q (q (w 0x94c3174e8382ae 0x17c328506b892e 0x32fc2ac86b8a227 0x18ac370832f0922) (w 0x65c50951158c5a 0x445e13982ad0146 0x317c67f86bb2229 0x2eb415351158ce6)) (q (w 0x201412690cd1526 0x1a5457951198c46 0x386288dc3351926 0x23b288ec497049e) (w 0x52447c511fa22a 0x25a42188384a243 0x448e1d1833d04e6 0x42fa4b4c9690861))) (q (q (w 0x5c40651258866 0x26c2893c0190026 0x219c1a75129a22a 0x44ae67f832e90cf) (w 0x1ac437086931a25 0xb54167851f18be 0x188c31690350c56 0xa1c32c89730ce6)) (q (w 0x442e259910a8a3f 0x42441e383c50709 0x429633d90a4878f 0x1aba5b4c49116d1) (w 0xb0468986950ab2 0x19cc62f8cff0dc2 0x1ac427188a898bf 0x317c5ae86950d5e)))) (q (q (q (w 0x188c6ac862b0922 0x197432c896d12e6 0xc7c35948a98ce6 0x47413e880e98bf) (w 0xe4c46683630712 0x1a4c68a48cd867a 0x436c380512d8d22 0x1bf435d86e31b66)) (q (w 0x44c622382c0a25f 0x44ce33d82d10d61 0x36ca607c325181d 0x44d637f8ddb0d76) (w 0x1ac2783c6931e0d 0x44e6842913785ee 0x3e7289dca450581 0x44f61fb840b0d32))) (q (q (w 0x34f289bc301226d 0xb3c316513fa1ae 0x1b8437f42cfa06a 0x450e12b8feaa283) (w 0x3d9a844c4472111 0x36cc1604f67894a 0x8128a2c6bb0dc6 0x42644455147a132)) (q (w 0xe840b381aa9117 0x32661d08c98a293 0x149c8a5c2e11555 0x436e37190daa29b) (w 0x44ea850d0a11a79 0x44ee37f86812132 0x40fa8a7c67f0df1 0x1aec81a51518f7e)))))) (q (q (q (q (q (w 0x1ac0c851538df2 0x388603f8e20a2ab 0x436e37e90db0e01 0xf14206515787ee) (w 0x456e13c90f4a2b3 0x18c24b0c07f12c1 0x3e843bd515d85aa 0x2f1e0938bc6a2bf)) (q (w 0x2662037c06f0525 0xe46815161810a 0xa6e17b829a9a07 0x401a731c5f31cc5) (w 0xe7455e5007867a 0x429e1c890a6957b 0x37da795c1671e55 0x1cd461b4df7873a))) (q (q (w 0x3f761ce8fdc986f 0x263a530c3a314c1 0x1964814498f8bfa 0x41b6376906ca053) (w 0x2b823fcc47f0ff1 0x2ee46714ae18746 0xc9e1d7832699c7 0x43a2667c397199d)) (q (w 0x1c7c89e50e98752 0x428633090a0a27b 0x7fa6a7cd4f2159 0xe4485741ff802a) (w 0x2ade1d18ab6a15b 0x12aa2a1c69d0a85 0x1a5418344ab88fe 0x241e1308906860f)))) (q (q (q (w 0xffa64bc6bf192d 0x1c85543ff8882 0x147e454851e800f 0x2e2454c36b1971) (w 0x359c5d240b984e6 0x4dc7d48362974b 0xe446a74cb98812 0x7fe28181fe9a9f)) (q (w 0x2ada1eac11b07a9 0xe8c88c4ab7841a 0xc1e1808306a157 0x3bc21ffc72d07fd) (w 0x1c0c4544ef18292 0x42be1fb913a9153 0x37f288cc07f1b41 0x14cc3264447888e))) (q (q (w 0x2e4e19e8b92a277 0x1aec37190cd0581 0x9347b650afa15e 0x459603d8192a2c7) (w 0x39c279ecf3d0d5d 0x1afc1c6439b8736 0x43462f290d0a2cf 0x1bfa8b4ceef22ad)) (q (w 0x14ec808516b8d76 0x33347ca8a132023 0x333683286fe9427 0x2e7e84c8c73173d) (w 0x190a639cfc30d19 0x2402703c3711c0e 0x1c7c36f8be7088e 0x2c1e583877a888f))))) (q (q (q (q (w 0x2f221ccc399188d 0xf0c15a4bc980f2 0x118422e830d0622 0x2e8410588948787) (w 0x164c40d878503d2 0x64403384ea97cf 0x17fc22786a2988f 0x401c5e190c4889f)) (q (w 0xde2351c393067a 0x434430e437984ba 0x384c40d4fc3841e 0x43167d087dea0cb) (w 0x3854728516d88c2 0x438a70ac41f0d12 0x19644e04e5196ba 0x19644ea516f9252))) (q (q (w 0x44cc37d5171926a 0x240434884450cf6 0x1c3237dc6df0e3e 0x17345b290192286) (w 0x44ce4298a311406 0x44ca8a1c5e50c35 0x1b0c1c35173883e 0x188c7bd8ea2a2eb)) (q (w 0x240485284449ef7 0x104c38650a58e3e 0x194c3618685071a 0x164c24f813d0ca2) (w 0x17345018a3116ca 0x25ac56b8a12a2ef 0x19cc7964ad7873a 0x209a8bcc7351e5b)))) (q (q (q (w 0x111c472517b82ee 0x2d7467f82c0888f 0x9ac7de8384a2fb 0x93431986f722fa) (w 0x425c2038391067a 0x45fe24789549f7b 0x460688181491445 0x173426a84d717dd)) (q (w 0x2d94268861289ab 0x1dec3c28a031066 0x2fbe2e684d50326 0x455a8c1ca311749) (w 0x23c444888d3188a 0x461e511818ca30b 0x15e45ed51898286 0x1a0e3fa868297b7))) (q (q (w 0x1a0e341814d0b25 0x1fd60bb817110bd 0x2cbc523803b1d55 0x15248a84a478926) (w 0x3f4c710870d1fb6 0x20cc3bd8a310b9a 0x454603f81930f0a 0x29ba8c5c57712a9)) (q (w 0x2ea47104a6f8c46 0xb3c4f285cd22a2 0x275c31186730df6 0x1df4567823f132e) (w 0x29bc4d6807f0326 0x188c52346fb92c6 0x19cc7bd8d0c9753 0x31643628e3ea2a3)))))))) (q (q (q (q (q (q (q (w 0x430c24e81350b12 0x45444e3518d9116 0x24c237dcb350df6 0x1bee37d918f966a) (w 0x1bee37d8b351295 0x1bec8c8cb351171 0x464e0918a268df7 0x170c2e685cf07d5)) (q (w 0x287424c8df087d7 0x19cc31582cf0d62 0x2c2c5fd4df18c46 0x1cdc6f85195893a) (w 0x1bee59a86fb12f2 0x64a64bc5cd192d 0x1fc32e8df19aa2 0x46663658936a32f))) (q (q (w 0x27de36f89f7145d 0x24fa517c6cb1271 0x466e365906d0926 0x324a8ced1970c6a) (w 0x173c8c0519f81a2 0x46768ce86faa343 0x44bc200910d1925 0x468e2698b64a21b)) (q (w 0x467637d919d1d39 0x100c8ab832308e9 0xfdc33d86fe88eb 0x469e64b91a59116) (w 0x253a8d4c5cd1ad5 0x19748cd51ab8d96 0x11fc5b251ad8da6 0x46c636588a2a35f)))) (q (q (q (w 0x272a37dc6fb233a 0x3a728cec7350e3e 0x4d40f451b3a35a 0x34c10251b58162) (w 0x188c59751b78bde 0x81429a80eea373 0x1b2c4a151bb81a6 0x11cc1698478a37b)) (q (w 0x46fe7d389e485a7 0x4f40a490fb11f1 0x433424f8f5304e6 0x1bec44f86231f2a) (w 0x470617c82c09ea7 0x258a8e1c5490005 0x2be27a9cf53166a 0x471613990fb0ada))) (q (q (w 0x1e028e3c91513c9 0x1ccc36b50e7a1ce 0x45dc41451c98762 0x2be48a28a1aa397) (w 0x17348e586130a8e 0x9cc3658943129e 0x2fbc8cd50a5a14a 0x45dc42951458da6)) (q (w 0x1b2c4a1894f228a 0x451613986350e3e 0x472e311824f17f5 0x1bec7a991452149) (w 0x121c2418a72a14b 0x45942b8888294e7 0x471487d893f15f2 0x2be65d3873504e6))))) (q (q (q (q (w 0x280c2ca813d21f5 0x433424f8af90ef6 0x1b2c13986231f2a 0x280c7cd8f9495f3) (w 0x238c0a491030ef6 0x1bec7a986cb15f2 0x7740734af9a14a 0xf6c1f287ba9f37)) (q (w 0x45165018fa6a14b 0xe2c1c28061213d 0x3e5486691cb0862 0x3e561cb82730c46) (w 0x2be67a98af92331 0x227c45c4f53a362 0x1bec57c88a51ea6 0x16543118c488df7))) (q (q (w 0x1dec5048a0306ea 0x1bee37d814f219e 0x1a5465f8c931bcd 0x1cdc19a890b0d26) (w 0x41b43118f6d0932 0x4ea485c6350dda 0x162c35e85791e6a 0x2be624987391d82)) (q (w 0x2e4265fc12310bd 0x53c57d4b918246 0xd3c16284629bcf 0x13c7684f5387be) (w 0x379e2e68de6a13f 0x47163ec88770e15 0xcba8e6c3b10dad 0x473e169847707e2)))) (q (q (q (w 0x1dea8e2d1c51f3d 0x3dfc45e5145a28a 0xdd40278596a3a3 0x1b2c45c404f82b2) (w 0x1bec8eac8a323a7 0x205447f8c1a8df7 0x1f64590825710e2 0x1bea47fcf7f10ee)) (q (w 0x1aec87046fb966a 0x14ec00b84c6a1c3 0x2eb424c86510c9e 0x1af437186e10b12) (w 0x1b042c24bad8c46 0x271a8ebd1571b66 0x37bc5ef51d98d96 0x28c45bc86bb0d7e))) (q (q (w 0x3b045d64b799406 0x1b2c46c4bad8d7a 0x83c2bb860897bf 0x3be454d910b0b0a) (w 0x4448bc8bde8c13 0x2f7a54dd1d90df6 0xadc8c64def8222 0x258c47c9157041e)) (q (w 0x37be2ee8def0d96 0x3c0a77cc2191e05 0x37bc37d4f03844a 0x642404def877e) (w 0x463624e8499002e 0x23e40a48a231fb1 0x477613c9156a3b7 0x434c361817720dd)))))) (q (q (q (q (q (w 0xadc1078e3f1116 0x1fc8ed869504f2 0x455c13c8609135a 0x163436589631262) (w 0xefc6f78bdf0e06 0x182637d81070222 0xadc03c8b9b1115 0x23c43c29157230a)) (q (w 0x25c48d98fbf10ba 0x256c4e3892911a6 0x18d454d83bf0c12 0x45da304c6fb0222) (w 0x3cb44634a9b84e6 0x1b2c8eb88d897bf 0x1bec088810717be 0x4f4205888a97bf))) (q (q (w 0x44845bc8afb0dfa 0xbe435b4b7995f6 0x184c2a38fa9070a 0x455c34a8b791052) (w 0x1b2c4b188d923ba 0x4440838bdf077e 0x182630485cd0df6 0x162a5bcc47f0b21)) (q (w 0x129c21f4bdfa31a 0x1cd48ec4def80da 0x1a9c37f4f2d8c12 0x1b04842864f07ee) (w 0x45de2c2906f8d7a 0x461613986cb11b2 0x41bc442820b0171 0x2e64ab85851cd2)))) (q (q (q (w 0x4614837c6cb12c5 0x21128c2c111020e 0xc7e98cdb0846 0x4f48d348458a92) (w 0x430c01c8be6a34f 0x38fc8d283f7027a 0x1fc35e86c523b6 0x2f9e4d6858b0b0a)) (q (w 0x476e3818a03237d 0x204440e84f5122d 0x1844309806b0e8a 0x1dec41481911742) (w 0x265c2e686ed23b6 0x3c1c8bf858889eb 0x46948a086bb0d7a 0x222c15b867b0816))) (q (q (w 0x133c27a813d2242 0x1b2c46c893117ce 0x42c0898111020e 0x13d68c2906f0b9a) (w 0x13d2408c5cd1089 0x18247969185077e 0x1a045d644f58df6 0xb4a304cf2f0dfa)) (q (w 0x100c488481d844e 0x44408386cb11b2 0x20ca422c4f50df6 0x2112488c0e50ede) (w 0x454227ac4f50e6e 0x1bec08391d721fa 0x2652422c4f5126e 0x2a6c41486130a8e))))) (q (q (q (q (w 0x19ec37c49178b9a 0x164c09e888b192e 0x46cc4298a031462 0x24dc31a8917077e) (w 0x17344a58fbf11c6 0x13d449c88451286 0x24dc37d810723ae 0x5348aa484589ea)) (q (w 0x26560a68dee922f 0x33d48cd85490aa6 0x20a430989191fb6 0x2f9e08785cd0dda) (w 0x222c64882c3207d 0x246409e814d039a 0x216c3f48a750b26 0x2a6c1df91b310ba))) (q (q (w 0x1bec31a8be71406 0x238c49b893b128e 0x417c2e6894b1f7e 0x73627a8939108a) (w 0x1bec083827322ed 0x9e48d38fa69233 0x28c41e184131506 0x217442987e91406)) (q (w 0x24641df891b2366 0x417c2e681cd118a 0x24e47df88e3108a 0x24dc4a386350dda) (w 0x220e6c4f51296 0x3e548a843c39052 0x52488688e2908b 0xfac39b8593027a)))) (q (q (q (w 0x280c422894308aa 0x7347ca91b310a6 0x18d427a894b126e 0x1b842bb8b66839b) (w 0x13d624f8ed087d7 0x3f0a422c14f1f4d 0x45e48a84919a1e6 0x1f5c40c8845138e)) (q (w 0x1b2c46c89791c06 0x214a541c14f0222 0x2eb477e4a9b9c52 0x1f5c40c88451286) (w 0x16341b98623219a 0x46ca5d6c41f029e 0x252c49c8bad1536 0x1bec08386351506))) (q (q (w 0x1822541c1cd029e 0x46fa304c4030e72 0x17340a787030eb2 0x3f7c02481908eb3) (w 0x1dec3ac842b171e 0xdac002814f1bce 0xa1c30489c70b9a 0x2072304c6350b1a)) (q (w 0x425240ec4030e72 0x83444a846f0642 0x104c21688f91742 0x271c201814f0eb2) (w 0x173457d877b103a 0xeec498881d138e 0x41c36588d90c12 0x734541814f06d6))))))) (q (q (q (q (q (q (w 0x1bec08581130222 0x2ea45fe893e8c13 0x46cc42e87851236 0x2a0c304894b1216) (w 0x73631a81cd029e 0xa52304c5cd17f1 0x3ea48ad434d869a 0x2cd40e646fba12a)) (q (w 0x1d663bd8190839b 0x117440ec4191b5d 0xf5c336490b88c6 0x162c2bb918c9507) (w 0x334426e4b8f8b0a 0x73436589e49753 0x44f45684bad9bf2 0x2f9e0a78be895a3))) (q (q (w 0xd363f487b10699 0x6425d6cb351759 0x1b045b44be99c3e 0xf5c15f893697f3) (w 0x27dc37e89391f3a 0x1a4438f86df0d3e 0x2eb44a789010826 0xf2420641cd839a)) (q (w 0x45e0408116881b 0x5563a681550b25 0x425208bc021022d 0x33d46ae469f8416) (w 0x4752480cfdb0c26 0x3fac5b249f7839a 0x28c4590870d04ae 0x107c2e68a091406)))) (q (q (q (w 0x27de59a89f6992f 0x428a668c5771da9 0x29b26aec39d02c2 0x32c0744a6d8bba) (w 0x10b40ab8a369bdf 0x55c45485929c3f 0x47644a148a98bba 0x5c0098a729e5b)) (q (w 0x18844898a1d0ace 0x445a539cd5d0e6a 0xe74539912f078e 0x160a1e3c73504e6) (w 0x64539c4850902 0x159c6aec0170026 0x18844898a1d1e5f 0x3eb422e4f958e6a))) (q (q (w 0x23e446c842507c2 0x8b436589e512f2 0x27dc7ca8221042a 0x3ea68ad82c09f3b) (w 0x44926d6c7bd1b59 0x1bf438086e30cf6 0x3e767ce91d89f5b 0x24dc18a83c71235)) (q (w 0x220c2c688a914da 0x3e5410a88e30456 0x250c7ca8adf13ee 0x2cd44fb8f9d129e) (w 0x1afc3718fa8878f 0x3e7638086fd0d02 0x2c4a7d4c5770b09 0x254e339849312a6))))) (q (q (q (q (w 0x3f7e1d983ad1271 0x46027f5c5770b05 0x14d435a505f8222 0x42560889186a0df) (w 0x1dea851d04b1051 0x19cc7bd50fda096 0x3eb61068faca21b 0x445e44c855f0d69)) (q (w 0x46ec0fe8b2b0409 0xe8c2384b2b81a2 0x281c8945125866a 0x41c79b512982ae) (w 0x104c7d0877b031a 0x24d47d79125117a 0x44a60ab83fd2252 0x1ac46ac86950581))) (q (q (w 0x19cc311912b19fe 0x253c1fe912913aa 0xb042fb8eee99ff 0xff420083f120e2) (w 0x38ec52984411e7e 0x44a60a78ba094a7 0x44be1d1824706c1 0x253c8aac3fd1545)) (q (w 0x10cc35f912ea2ef 0xcd41d19125221e 0x294c8bb510f87fa 0x44be504898494a7) (w 0x45de44a807b1359 0x2432455c0591155 0x1ad2486c401086a 0x10fa8bcc67b05a2)))) (q (q (q (w 0x3dc7b1517f894a 0x1d667d0875881ef 0x46060ab814f1139 0x5c242813b0b11) (w 0x19fc8c680190026 0x439e8738192a30b 0x444433c8670325 0x2f1426f51a587c2)) (q (w 0x42e4370918c978b 0x451488c50b99436 0x9745ee5145829e 0x8b47ca51a7894a) (w 0x1624083829ea377 0x475629f86b4a37f 0x162285ac55b216a 0x43526dec6311b7a))) (q (q (w 0xfc61f88c93065e 0x3f6286ac5e31e25 0x37e48d551d780fe 0x27f609889fca3b3) (w 0x22428edc5ff1ddd 0xc2c18a86b50abe 0x477e2ee9186a3bb 0x46342ad869b0d5d)) (q (w 0x3c228f0c6bd0b12 0x32a43c089d50912 0x41c1af81931d46 0x45f432e807f23c2) (w 0x1bb452688bd1362 0x1b843398df91b8a 0x1af47608a491a1a 0x324c86d4f099436)))))) (q (q (q (q (q (w 0x47862208f3ea1b7 0x433484881030581 0x433633986bb0dc6 0x40e19a81031925) (w 0x203a50bc5dd142d 0x22ac26551e3a0e6 0x140c27d80d50a8a 0x22ae86690b88997)) (q (w 0x3b8c5248f770819 0x1d6a206ca890aee 0x244a866c25d094a 0x29248ac51e5845a) (w 0x88429b8ee71432 0x45662f689130c2e 0x1a8413d84c10ca9 0x1a861fe91aa8cab))) (q (q (w 0x4ea8f3c5570c2d 0x479c8c551e981f6 0x9ac649518b9d82 0x3e843bd8fd8a3cf) (w 0x1d660a78758a3d7 0x2cb2484c3151211 0x1212596d18d230a 0x409435e914f002e)) (q (w 0x463459685832326 0x10748af9102965b 0xe661168398a29f 0x47aa663c5ed198d) (w 0x280c27a515f883e 0x64412b877b0ca6 0x45f227ac14f17ae 0x177481351eb9b8a)))) (q (q (q (w 0x47b632d90cca04f 0x44c679f91db2261 0x24927d6c4031f59 0x1efc6d751db93d6) (w 0x3ca467f88fca3df 0xba529c58d14a6 0x1e8267fc2b7064a 0x406448089eb05de)) (q (w 0x38a420f81590e1a 0x24b449a87cb1186 0x214c5188a030b1a 0x3fb23d0c85b14ea) (w 0x16ec30a4feda14a 0x11828f8c54d2033 0x3fb420d91f3861a 0x47d60878cba9fdb))) (q (q (w 0x16140d285791d11 0x57c24051f7a016 0x402c8fb858b02ca 0x47d68fa8aa4a3ef) (w 0x3b946cd86692149 0x1fa43df8d35062a 0x47e64298aed10ba 0xbbc2978c73095d)) (q (w 0x1c341b88b650c7a 0x17347d3841f02b2 0x2aac1f28e5a85df 0x14be6be84af9a6a) (w 0x31ce89788290665 0x28245018a3105dd 0x1b4c1448b58a3f7 0x107c71891fb10a6))))) (q (q (q (q (w 0x33d429742898b9a 0x1fa453a86131fb6 0x28c46b4885d10b6 0x108c8f9452f8b9a) (w 0x2a8c1fe8e9c9ad3 0x1a8455151f3923e 0x1a863768a4f1bf2 0x19cc1fe840122a5)) (q (w 0x151c35751539546 0x19cc38386850c26 0x214c51886a10b9a 0x1a86369885b14ea) (w 0x1abe07682db005d 0x47f61fe83f120e1 0x47cc35091530a3d 0x18442098b6c8a3f))) (q (q (w 0x32a41af85888d43 0xc2c18a91169953 0x26c434d865d1b36 0x47ac6548493231a) (w 0x19cc3768a4d129e 0x286c37086bd1bf2 0x1ad2526caa307ae 0x216c1858a750012)) (q (w 0x330a004c6d31b36 0x463434d80092272 0x246c8f58ca90926 0x1b8435e86bb0ce6) (w 0x173455183d71436 0x2288bc6cb149a 0x214c51887070d0a 0x251432c80098da6)))) (q (q (q (w 0x2a8c1eb8673221a 0x445c3658a4d0b9a 0x262e68008a22f 0x330c8f586932271) (w 0x32a4249918d0012 0xf5c3658a4d222e 0x2a8c35d86bd0dc2 0x330a004c6731436)) (q (w 0x18ac24f84930c9a 0x1a1442a86d3170e 0x17343088a5b105a 0x26004851e949b) (w 0x2436891551e59 0x296e19282c08a3f 0x21743f491dd08c5 0x269434d865d0da6))) (q (q (w 0x2d746548493231a 0x1af437086cb1286 0x25c449486731436 0x2a8c1eb80090a3e) (w 0x147e47b8e968013 0x1bf247bc4931fd5 0x19c8824de39bc6 0x33d46be87be9d2f)) (q (w 0x216c5188a751fb6 0x1b4c188903f10a6 0x3cb62e68d9b0cda 0x4c41c98167218d) (w 0x41d60989074a20b 0xa666cd829908c1 0xe8d18cdf0005 0x14bc2118d2908c1))))))))) (q (q (q (q (q (q (q (q (w 0x3f6c3098d7d0006 0x1c7c49a87cb19ea 0x1fa449689210b1a 0x28c4501885d0f0a) (w 0x445e42d8a7510a6 0x43c0c9801f03a1 0x55200fc7930f0a 0x17020a8c59302a2)) (q (w 0x47d469a41558f72 0x35f400184f91f4e 0x173467a8fdb0c26 0x41c37d89728f73) (w 0x465c4f588871a0e 0x254409e88c91cd2 0x1bee4538593029e 0x68a683c3a51cf1))) (q (q (w 0x1cc65d5139810a 0x1f640278752a2a7 0x280c81e8b7910ba 0x1cc66f404f90a6) (w 0x2fde0398bf699bf 0x214c81eca311af9 0x277a8d1c85b14ea 0x34467f51dd9ace)) (q (w 0x47fe19288caa3eb 0x29d46b48cf51ba1 0x468c1f287e91462 0x3cb442e885310b6) (w 0x1ee2796c5cd0da6 0x1f8c5018a310efe 0x106421184af0fbe 0x184c69a83151c62)))) (q (q (q (w 0x212a257c5cd19ea 0x1c1c2c9868d1976 0x280c5188d6919be 0x20cc41487e90f0a) (w 0x3cb432c85cd095e 0x21c440a8b64895f 0x17343098d7d0a52 0x280c51887789a6b)) (q (w 0x1de62e68d351052 0x27ac01483111749 0x1ec43bc91971022 0x29d43098a3110ba) (w 0x17342c9814310b6 0xa636988531406 0x20461f2831108c5 0x21543698659174a))) (q (q (w 0x20a441687e91462 0x13cc2e68fdb1066 0x35f639b891e9a6b 0x1aca900c60b0012) (w 0x188c16787070d0a 0x1cdc51752038ce6 0x412a902c60b0012 0x48266b592078b9a)) (q (w 0x1dc148836d0b25 0x21743d89133009e 0x173436988531406 0x23346d98b5c809f) (w 0x8f4129804f09ee 0x48244b986231d46 0x13e49028ad512da 0x19cc429920119ea))))) (q (q (q (q (w 0x468c39b89751ac2 0x182c00486ed1ad6 0x13e369885b14ea 0x376a1b6c95312d9) (w 0x3a8c35982d9064a 0x15444f5888712e6 0x4ac7e9868506da 0x280c02788c9103e)) (q (w 0x358433988531462 0x18448d1873712ea 0x35ac2e686130a8e 0x29d430580090dda) (w 0x3a5a027c6d310b6 0x403c35984eb047a 0x127c37d896d0926 0x17642c8868511ce))) (q (q (w 0x229c3dc881f1fa6 0x18443098547009e 0x35ac4ba85cd2346 0x1bb439b86731ac2) (w 0x1e14900860b0012 0x28c4501885d0f62 0x1b4c42d8a7510a6 0x1c1c179868c809f)) (q (w 0x1ac3b887f886db 0x16540c681910212 0x337c4298a031976 0x13e42cac85d0f0a) (w 0x1ee6365893e8df7 0x124c3fcc12b0b15 0x13c8d48fda919b 0x1bb4369885b14ea)))) (q (q (q (w 0x25ca027c60b0012 0x1cdc339896d08f6 0x480402786590cba 0x1fb2027c60b0012) (w 0x1b2c4a2447b8e8a 0x26c446688dc9ac3 0x1a3e12d868e9ad7 0x109453690050e19)) (q (w 0x28c4501893523b6 0x3a5e11e8ea294db 0x412c03b89d504d2 0x5440008a6d1e5a) (w 0x1efc5da87a31092 0x15246fc91dd0ce6 0x44bc1998ea10b6e 0x280c42e87b10b9e))) (q (q (w 0x61404088531462 0x1b4c42d8a7523e2 0x24ac88292028003 0x24d4470891d13d6) (w 0x214c5188a030f42 0x44b20a8c1850102 0x3dec16c86ff0dc2 0x18ac8828f4d0932)) (q (w 0x23f44ea86231d46 0x3cb47f6904b12ce 0x477433987bf02a2 0x16dc2a385491bf2) (w 0x1fa402786110c26 0x2044298a3110ba 0x29d48f881cb030a 0x41020a8c6d310b6)))))) (q (q (q (q (q (w 0x3fb44b391050d96 0x1f2c79489df0f7e 0x17342e585c51bf2 0x13c2c686ed02a2) (w 0x614040885d0fd2 0x1b4c42d8a7523e2 0x1842000c04f0002 0x26c20a8c5c50b6e)) (q (w 0x3f6c79687a18e3e 0x26a4369885b14ea 0x29b42e687a094db 0x182c0048001124a) (w 0x602781850102 0x402c7608ad514c9 0x1c7c00447a18926 0x1e840004f4d8c16))) (q (q (w 0x480c1a5909c8003 0x401649a892b150a 0x8740f480b52269 0x22644ea910d0256) (w 0x2ddc4b389e111ba 0x19cc0c28a31225e 0x4ac8ff869e93c3 0x237447e889913aa)) (q (w 0xb346cd510d8ce6 0x27848868ba50622 0x16444f584d3200a 0x21743d885510a92) (w 0x214c51880011406 0x29d43098547009e 0x1ee2166c6d310b6 0x233c8fd89570252)))) (q (q (q (w 0x1b4c42982cd1ad6 0xb360278f4d0002 0x39640778085104d 0x226434f832501a2) (w 0x278610485470aa2 0x2264252855f2219 0x145468a807d09b2 0x18540aa850b1a66)) (q (w 0xfac09583d513c2 0x26c446e89df0412 0x17142e787cb1e52 0xb342e185cd0b96) (w 0x20042c686ed1e9a 0x204369885b14ea 0x63d08001030a 0x29b2166d1171141))) (q (q (w 0x3cb445e8cdf2386 0x1e1438f91dd059a 0x184c0a88a3110ba 0x2de442d8a751fb6) (w 0xf5636988531406 0x188c4ea8d4b23f1 0xb348ee862b1e5a 0x133c249871f0ce6)) (q (w 0x184c7ed8b7907aa 0x2bb4501860b0012 0x54400088531462 0x13c369885b14ea) (w 0x13e465d819087ab 0x277c8f8807f19be 0xb344d8899f117a 0x54442e87850e3e))))) (q (q (q (q (w 0x172c2e6885b14ea 0x1bee2e586fa93c3 0x29b624f858f188d 0x29b431f868f0c85) (w 0x18542a385951096 0x188c4ea86fb0b76 0x267c45e89df0c56 0x1e1438f8673059a)) (q (w 0x5444298aed10ba 0x172c2e6885b14ea 0x124c36989e1099e 0x182c00483d513c2) (w 0xb3602786d30002 0x24ac1eac27d0ca5 0x249481289eb1016 0x188c14d838c8b2b))) (q (q (w 0x18ac35984eb0d86 0x127c60a85950926 0x16442098685027a 0x247466d8fd30b26) (w 0x3efc422881f11c2 0x1c7c33989350ef2 0x1bb449688a11186 0x28c4027860b0012)) (q (w 0xa6e2a38a0316f2 0x184c376899102a9 0x2de442d8a751fb6 0x214c51891dd1406) (w 0xf5442745958da6 0x40944598685114a 0x27ac7e98a852326 0x280c45688bd1136)))) (q (q (q (w 0x195424043d59462 0x188c8c99025231a 0x237447e858b0d3e 0xa4083889913aa) (w 0x184c8cb855113d6 0x216c53a8b791fb6 0x214c5018a3123ba 0x1af437f40298da6)) (q (w 0x24fc347c4090fb6 0x176401488cf0d96 0x127c2d2867307aa 0x29d430885950b22) (w 0x1b4c4298a0310b6 0x64c1a788a28053 0x1bfc08383d706be 0x8f435d8fd700ce))) (q (q (w 0x124c807862b09d6 0x19cc2c8849f0052 0x21743af87850e3e 0x184c2a388531406) (w 0xa6c369885b14ea 0xb34000860b0012 0x13c30888531fb6 0x1b4c42d8a750c26)) (q (w 0x163438f87ca8053 0xa6e014860b0012 0x41c2c78dff0b15 0x26c403f91970322) (w 0x216c400885d0f0a 0xd7e2e688bd0da6 0x4dc1eb834f2081 0x1aec7eb86ff020e))))))) (q (q (q (q (q (q (w 0x124c807862b047a 0x1c7c33988dd06be 0x1b4c42e875f0dda 0xb34014829b0b9a) (w 0x630580090002 0x2032014c3251655 0x3fdc5ae429b8122 0x247419e836312d6)) (q (w 0x22a448d8a9d1592 0x2472166c8e10d96 0x2d7471f86951e3a 0xf5c7bd835906ae) (w 0xd7e33986231d46 0x1a4c67f82d90581 0x1b848c680d30abe 0x8441af86ff0dc6))) (q (q (w 0x188c31584991d46 0x2b2444542d98ce6 0x356464b891d1e56 0x20b442a86cb2366) (w 0x22021afc6231052 0xd7c309855105b2 0x188c315849d059a 0x426786571986)) (q (w 0x2438f89350ce6 0x2a72166c04f0c16 0xb3449289530d96 0x25ac1c98b74859b) (w 0x2a7c49f8957093a 0x188c36582890c56 0x197422a8cc31362 0x2438f804f0f42)))) (q (q (q (w 0x416686730c16 0x22a4365909c859b 0x2d1c80242d98396 0x184c2a384d10b22) (w 0x249416c88e106be 0x2438f804f126a 0x127431a81cb0c16 0x3aac66186230c56)) (q (w 0x433982cd0256 0x214c161918285b3 0x255c09491ad206a 0x19cc02787790512) (w 0x3aac66186230c6a 0xb6432e8d6b0256 0x182c004871f0002 0x154a094c2cd0396))) (q (q (w 0x2934144c5b70b76 0x43c3118a25029a 0x133c5f784d51986 0xb363bc892d1242) (w 0x42648ba835d1625 0x24ac3ae891d1d52 0x94c12886c10c46 0x2494249900f0c56)) (q (w 0x1b2c470891b059a 0x228446189351f7e 0x4a4000804f0dda 0x19cc30580090e3e) (w 0x34d43bc84ae859b 0x233c4d489b105b3 0xb621afc97f115a 0x262c45988d5139a))))) (q (q (q (q (w 0x124c315862322e2 0xb3432e865906be 0x1c7c0948001009e 0x13e339860b0012) (w 0xb36661868f13ed 0x4d409b840b04a9 0x18ac35d8fd70dfe 0x13c1668493201e)) (q (w 0x13e09480010ce6 0x19743118f791361 0x1c7c33987cb22e2 0x1634000804f0b9a) (w 0x436a000c60b0012 0x184c2a386b70d2a 0x37e4529404f8e6e 0xb3636581298e6e))) (q (q (w 0x3f8216cc42f0e19 0x109459b8cdb1a52 0x293a1afcd670852 0x1bb48978e1f059a) (w 0xf5639b8710859b 0x151c33990e9145e 0x442d8a750c26 0x34c352442f8da6)) (q (w 0x84404e870f121e 0x253c19b91730d66 0x37e436588e31106 0x10bc369867321d2) (w 0x184c2a38551059a 0x216c53a88530002 0x284c4a242cd8da6 0x1b2c1438ac9126e)))) (q (q (q (w 0x214c501858d13d6 0x487484cf0da6 0x124c73e42cd859a 0x19cc1ea896d095f) (w 0x37e417789b089ab 0x184c2a384af085e 0x280c42e87d90002 0x216c53a88531462)) (q (w 0x1352177c2cd0da6 0x40dc55e442f8a8e 0x47c54f880d07c2 0x3c5c3dc458f825e) (w 0x10bc42e87e90b1e 0xbbc2a384af12ae 0xb3442d8a750c26 0xd7a2c7c0010da6))) (q (q (w 0x2046fc8d6b2346 0x28c442e87e9030a 0x29d47ed861310a6 0x42c4857435f90b6) (w 0x233c1af88ed02ce 0x255c1ce842f0b1e 0x43098547095e 0xb34369885b14ea)) (q (w 0x14dc85c42cd85de 0x1cdc19a83d50d62 0x1243a642ef8ce6 0x1364011848c86bf) (w 0x3994369402389be 0x43a46fc894e87ab 0xb342e680010d96 0x239421d88e6859b)))))) (q (q (q (q (q (w 0x10ee0a78edc885f 0x163e089810b0ea5 0x400c30984d30b2d 0x16dc2a94595a3e2) (w 0x18447ed85970a52 0x153c80c468f8c26 0x1654041868f2006 0x4243a687490eca)) (q (w 0x1c7c8b440838042 0x4dc2048adc8b2b 0x1bee39b910e8d1f 0x387c44e86cb1146) (w 0x22f42e688a70002 0x46aa387c2cd1bf2 0x25f404188dd156e 0x164c2e68f2913be))) (q (q (w 0x6340c881072042 0x1f643c28a0314ea 0x1b4c42e885310b6 0x1634376870f029e) (w 0xdac0028001050e 0x37e48e8470f9bf2 0x1c3c36988531462 0x2b744d84711859a)) (q (w 0x44b23b2ca031a2e 0x1e7c32987b50a16 0x127c3b289d5000e 0x10247488ed104ae) (w 0xfac365894f0eea 0x23742e185cb0b8a 0x408401080830b26 0x64408389df11fa)))) (q (q (q (w 0x1c440a7818d108a 0x1e14501912f14ea 0x2174429885b0fb2 0x146fc870f0da6) (w 0x414386ed06d6 0x101c72f8b5c800f 0x425c041c33d0722 0xb3445280010e1f)) (q (w 0x4944274711800e 0x19c61888ac8ecb 0x403c5e984890926 0x1b2c4518391049a) (w 0xb3400388a50002 0x1ee62098a368f43 0x429c1398385027a 0x41c887a11166))) (q (q (w 0x22f400388a5067a 0xb3436588a30e22 0x1e8616691b08e23 0x3f0485690730ec9) (w 0x227422687a10722 0x1c442e685cf117a 0xb3445280010dda 0xe4465c4711800e)) (q (w 0x24e417780008ecb 0x34a414c47a18d96 0x1fa40a8852f0f7e 0x280c5bc8a3110ba) (w 0x216c53a8fdb10a6 0x42ba14cc7790da6 0x1a143768a3d18be 0xa64462881f1fa6))))) (q (q (q (q (w 0x24dc30886130a8e 0x238c3768a310ef2 0x29d47ed904b1f7e 0x214c5018b7910b6) (w 0x4774365894f0da6 0x28c400380011bf2 0x1c443d086d310a6 0x14be16689f71ac2)) (q (w 0x253c471871f1a79 0x170c00386cb126e 0x14be29785cf0b9a 0x1e863878a6112a1) (w 0x132a347c68f118d 0xc1433c90790142 0x371438086e1173a 0xcd41d18ab921b6))) (q (q (w 0x2bfc2a383fd224a 0x3e4c0568be70462 0x13dc1fe86fb152e 0x1634376896712a2) (w 0x1c16680010c16 0x4492050c52f0e22 0x2b61fe89690e6e 0x4f40a480fd11cd)) (q (w 0x93415340fd8722 0xfd45ae909104d6 0x14bc166d0970722 0x37e431a80a10002) (w 0xa6434789568143 0x477400389672096 0x28436988531462 0x132e000852f1bf2)))) (q (q (q (w 0x19b42098adb16b9 0x1a3e84b839107ae 0x284627813d0996 0x2b0a050c52f0002) (w 0x478a265c72319f2 0x3f046a7844d024a 0x10bc26589510722 0x14240928826885f)) (q (w 0x259c4be8fc11a9e 0x10be2e1842f1e52 0x41c1238ba71965 0xcf40418f0f1756) (w 0x5c48bd40838722 0x259c7e0868f02e3 0x173c2178df91e52 0x42c680a10b9a))) (q (q (w 0x111a050c52f000e 0x214c50185930292 0x257429787110da6 0x2217c0a1000e) (w 0x1c4ae852f2156 0xc14c44cb8142 0x21743c2877902a2 0x3f6c30988531406)) (q (w 0xe369885b14ea 0x1a3426786831091 0x336c7e980b905e6 0x231c40f8f93026e) (w 0x14bc00086ed0006 0x1de4050895d12be 0x28c45018fbf11ca 0x3f6c308861310a6)))))))) (q (q (q (q (q (q (q (w 0x2544369885b14ea 0x1c21789670996 0x111c4b340b98e22 0x2844ae85cf0a5e) (w 0x2e600380b90b9a 0x25ca07ec0ad01f9 0x1ee44be40ad815a 0x2b41399123070a)) (q (w 0x1c4400387a101fa 0xcf400083910142 0xc4ea40078a5e 0x313c09e90a711aa) (w 0x214c518870f23ba 0x1e1404140038da6 0x1a041c6d310ba 0x1d9405087110006))) (q (q (w 0xe000852f0172 0x3ca44ea8171214d 0x3f0400185cd0106 0x1c44000858d0172) (w 0x214a001c0a10a5e 0x262c36990a70fa6 0x284001847f000a 0x437a001c0010a5e)) (q (w 0x28c58184ed0602 0x18d44ab8af30926 0xebc19a87370cae 0x28c89b8b02800f) (w 0x447c47686731926 0xebc19380071c3e 0x1cdc00186570002 0x22b424990ba800f)))) (q (q (q (w 0x195c3768737000e 0x1e6fc91ab0006 0x158c4078feb002d 0x2d34249812f0ab2) (w 0x229c4b6895309aa 0xc32b8001000e 0x1c2e691d8800f 0x20e4fb88b2800f)) (q (w 0x25744798e1f13a9 0x1cdc88d8aa28143 0x1cdc1938f290142 0x37e400080830b1a) (w 0x42e2003ca2f000e 0x28f449f91150206 0x1b2c39b86570dda 0x7346b080030002))) (q (q (w 0x1e5178007030a 0x28628d85190c55 0x17348fd83c3095d 0x1b2c49b894f127e) (w 0xc32b80070002 0x2d92056cdf92362 0x21c4309881509a2 0x466c64b8a851052)) (q (w 0x24dc4a789450b9a 0x37e400380030d96 0x1d744a740ad815a 0x1c6fc86cb126e) (w 0x6140e68d61015a 0xff46334007815a 0x43a41269163114e 0x403a056c28714fa))))) (q (q (q (q (w 0x93445680b98926 0xc32b800121d2 0x173470f911e81fb 0x26c41fe86fb0e6e) (w 0x934807849312da 0x3f144ab41038002 0x37e4081895109ee 0x5c600186570dda)) (q (w 0x403c249875d1361 0xc32b8001049a 0x1c6fc80fd02e2 0x255c12680b881fb) (w 0xc000865701fa 0x2b400040fd800e 0x135c08140ad800e 0x1dec41481910c26))) (q (q (w 0x53c00185cd1bce 0x40c094897c8207 0x2bf402741038696 0x1bec19a85cd17ce) (w 0x40c4a8896712ba 0x1c0008df9015a 0x44bc429404f81fa 0x3b1487488b2815b)) (q (w 0x40e07e80070002 0x53c6fc890313a9 0x2572094c0011d8a 0x13c08181291d8a) (w 0x1e003800101fa 0x133400b8bf914fd 0x12bc7f584ed0a66 0x25b2027c4930146)))) (q (q (q (w 0xbbc07ec9730cae 0xe148f391148207 0x28bc1cb87370862 0x420c7de862b0d86) (w 0x433981030926 0x1612081c0070006 0x27da094c579024a 0x472c762862b15ae)) (q (w 0x40c0b8c6730c46 0x40e00380010b1a 0x7364ea86571361 0xa664a28657127d) (w 0xc9e45986571159 0xe00186cb0531 0x1b0c8ba82970719 0x3efc47190990fea))) (q (q (w 0x37e48d586cb1146 0x42a4841900f0c56 0x16340018493009e 0x43398103000e) (w 0x5c40038001059a 0x600380010b1a 0x256c82990312339 0x2704004892922de)) (q (w 0x1b2c56f40038002 0x46c400180011f2a 0x23b486688f2800f 0x36f4869918c809f) (w 0x13c51784010436 0x280c7a1800723e6 0x1aec38086d310a6 0x1af47608cc30dc2)))))) (q (q (q (q (q (w 0x1cd48ec86731cea 0x229a003d1990006 0x25444b9896d219a 0x1c1fe8a49123e) (w 0x3b0466187350e02 0xc3398e750d7a 0x13e20f866c800f 0x19cc39a870107ae)) (q (w 0x5c62448bb28207 0x330c8ec81032331 0x19cc73a86bd1d82 0x2eca081c0070006) (w 0x255c4528297894a 0x2004027891d12ba 0x32a424486d310b6 0x1c0818f091492))) (q (q (w 0xf5c35e8ec11986 0xc39a87011cea 0x48de40038ce6 0x2438f9104800f) (w 0xb3608391968207 0x1fc26e84890b16 0x200447881031162 0x1294429885b1f56)) (q (w 0x467449489a50da6 0x1c000800920a6 0x118c648881c8207 0x1e143f481930cda) (w 0x254a1d7c6d310ba 0xebc1e1c8d3026e 0x467449489c3130e 0x400490531162)))) (q (q (q (w 0x1d440a1818c885f 0x118c20c8daf1922 0x21743c287e90cda 0x10bc03983c30da6) (w 0x22c449489c3130e 0x4004919d20a6 0x19cc2498ccc8787 0x2e21e1c3c307ae)) (q (w 0x21743d88c25047a 0x1d4485240b98da6 0x22c405c83c2885f 0x40c56a80011252) (w 0x44e0916f000e 0x65473b40b98006 0x28ac7fe86e3033a 0x343477e8df91fe6))) (q (q (w 0x2b8c10a81038ce6 0x65639a91bb1f2a 0x46342ad86cb23f9 0x1cd42008dbd0932) (w 0x1af435d8d0d0ce6 0x46fa1e1cefd0dc2 0x24e4252807f1bfe 0x3bf435e83c312da)) (q (w 0x1d7c40091b11d3a 0x654369885d10b6 0x2e439a80030002 0x18a451541959986) (w 0xe4c0988c390b16 0x5c2223c33d0e6a 0x25b44538ca9094a 0x3bf48f983fd0d7a))))) (q (q (q (q (w 0x216c40086731a1a 0xc0ca84470da6 0x5c666180b90e6a 0x2e40b883c312e5) (w 0x6541fe8db6832b 0x5c44b990db0646 0x5c605c87350006 0x3e5410a82210205)) (q (w 0x2202081c4550e6a 0x1374869807b0432 0x12948df8489231a 0x2494450891b11c2) (w 0x1b8435e87351256 0x86443c41959dfa 0x118c18a888c8787 0xa5c47690d30432))) (q (q (w 0x34341eb8489231a 0x36f223fcefd0dc2 0x83c46a44afa2ba 0x1fc82b90d3075e) (w 0x262c4e689a711e6 0x12bc244918d08fe 0x1b845bb81952362 0x47641eb86bb0d7a)) (q (w 0x20043398d0d1dfa 0x216c3f4875f1462 0x40c369885d10a6 0x5c466180b90006) (w 0x1a6c17b86b48207 0x3aa48f5909922ce 0x13720cacdc511c2 0x227425290d30786)))) (q (q (q (w 0xeba1e1c8ad1166 0x269c46a807f20ae 0xf0c23f898b139a 0x12748c6855b032a) (w 0x1b846548b770912 0x3bf478483d70d7a 0x28c440086731a1a 0x2174429885b0fd2)) (q (w 0x40c7c984470da6 0x1cd40018cc302e2 0x124c79e40038172 0x1cd4001856d0ce6) (w 0x3b0a001c58d0172 0x32ec3f940b98292 0x337c0c8848d0207 0x656360858282e3))) (q (q (w 0x42921d7c12f14c9 0x15dc5de43c39922 0x13c402c84e6888f 0x9dc0bb838c88ff) (w 0x132e09c884e895f 0x53c20f89b91e81 0x214c518885d0fb2 0x2b6c0928e50899b)) (q (w 0x3f048398a9910a2 0x11247ff44d18722 0xac26e44d189a2 0x13de4558efc89ab) (w 0x1c848ac840d17bd 0x142676b86811512 0x47c097801714e5 0x1c842849159081a))))))) (q (q (q (q (w 0x3b5c340867f1512 0x13de39a84f6881b 0x1b2c45890e91285 0x3592284c0010006) (w 0x13dc284452f982e 0x95c0ad45098006 0x12943c2875b1b42 0x2cbc36989a510ba)) (q (w 0x2a4c79b8c67020e 0x20141fe83a320ba 0x25c43658943049a 0x256a0adc0010dda) (w 0x3efc26688f109a2 0x1b2c4a18df91396 0x56e000815b0da6 0x124c807824d2379))) (q (q (w 0x40ad8657134a 0x1d246488bea82b7 0x56a266c79f0f46 0x56e001850909ee) (w 0x56c4e084f70005 0x18c26340038002 0x2d720adc64d0c9e 0x3e5a268c6f71196)) (q (w 0x31d48be45098caa 0x2fac3a8468396ba 0x39ac37f468d9922 0x27f41b486bf0d8a) (w 0xd9a347c3fd074a 0x414c00446f78c52 0x314c07346fb8002 0x2d7426880d10a8e)))) (q (q (q (w 0x1bfc35e8a4889a3 0xc54448821109a2 0x10ba268c9290616 0xa5422d825900ee) (w 0x340c82b84d1051e 0x23c4833823d0912 0x107c6ac862d0c56 0x188c8ce86731e86)) (q (w 0x244e189870006 0x1ec43ec87e9000e 0x20044298a0310ba 0x24a432e86d310b6) (w 0x269437d81cb0002 0x5ac24242598002 0x2d74363881318f6 0x401c19e83930de6))) (q (q (w 0xa3e311895b20ea 0x43845c8827b10a1 0x23c45728c5904a6 0x107c6ac862d0dfe) (w 0x188c8ce86731e86 0x234c2048003051e 0x28c450182590002 0x197437d86d310a6)) (w 0x2694003828f1252 0x2600080030012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139096341880919),(1,139103656943703),(2,1491011),(3,1139533863107633239),(4,626465367103755156676531920983),(5,122060489285782),(6,51509329287318229683830175380585627652),(8,963857191877664901),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,99515802632220),(15,15975150599754777567237),(17,99143871166977702927867974),(20,42207532655818064186526380050776989832),(23,515044718053547161499015979150),(32,59243416400319521383055493),(39,4686017987456105152567),(40,129659876868988179732037639),(52,1261021641035620359),(55,89464347903039054343880711),(64,548888),(65,9334863232799689334808),(80,15168315597),(85,900812294652559497),(86,1697904892637011999),(92,1860034479557697561),(98,389300641935207681905832873525591345864708),(123,28412155085388391460806675),(126,8486403099393105141824),(129,11990775497364351410180),(139,1033125766064871907334),(148,1482899),(168,1585320401255981085),(170,307041169708493860410606764060),(173,8781690634858846077128),(174,212945636025492529259076435972),(184,5679290113561439895493306386423816),(192,1013428127752904902),(202,1859780),(216,115458654150789),(217,846777897163571353),(225,1445703313504264223),(226,127008022798471),(228,968389381894381703),(230,9371981927318366920809),(242,6936818032816711508108),(255,67103020661321796974485639),(284,1400689310483095607),(285,13909313428480787251208),(287,11363487112520941248532),(290,1315079681447600132),(306,886453928013460628651850924038),(307,10847144907794660253702),(308,6004321182859828938078344638955526),(320,7140101487663216031230540560670740),(324,168797668231353639991157475904853425307652),(325,14094114949),(331,812120101642940573180854870041),(332,8486403092796035375156),(333,60451936342023283242221640),(335,11364347410011065327636),(345,16711688373),(346,307041168527758110209454997532),(349,4685968447312595968073),(351,3210026236890128506905),(352,12483674284),(358,671102869830967321),(359,1062973768954421416),(361,9445872482560505217184),(364,14093884489946221633567),(373,10847144917140509089798),(374,170427993677839),(375,16980123817),(378,128452426897000134244352014),(381,9445881521095975510191),(387,72241213829253783685759111),(398,102266461036689),(403,8486403077402872586264),(404,9150661540731674001528),(406,106115355779217),(407,12953534641),(409,1585320401323089951),(420,1121527164602957921),(422,1072087508490764745174706987016),(424,106115557138606),(425,3579091739246523285552),(426,176478126571600),(429,1585320401322975249),(431,14647012053542475210756),(438,115465919361872275654164543),(439,31132238211059700178690070),(444,31133049917342388060495894),(445,16711606425),(446,124258908332187),(448,1035941177416278183),(449,999917328870719511),(460,1139534413736370329),(461,1139547610023469239),(471,7785408803599717441685),(481,2150098845719558013830939430526982),(483,9372085527155850346583),(486,1017926228882333860),(488,1153045214363123867),(489,1153061707239088283),(490,23690420328),(501,1139532766213562525),(503,106115557081245),(504,77380587570801439376154813),(507,139100905914525),(511,1148539963723473053),(518,1148557008301457561),(519,9298023808193998979227),(532,1720444882952609823),(536,106115691372716),(537,106115691282591),(538,140200686117036),(541,10330568524685056909337),(543,3468379737509561810952),(546,140200551833772),(547,140202430685341),(549,9298023808193663434908),(551,1148555357825917087),(556,1337604827618181168),(570,9445872482560639238301),(573,1463706163987136516),(575,114362699776135),(576,108311694327940),(577,109411205955716),(578,116008275722372),(579,124804368744580),(582,178125984538628),(586,114362699792517),(597,262474421489161483201370275844),(599,7010587004609718640775),(600,12027736550504854511622),(610,1035945575865450695),(611,963883583378350214),(612,1035941177416278150),(613,6678405983749633261592),(614,730469250679269274514310184966),(618,99135754459968181027012613),(624,99135754491495030840434713),(634,71939609054679745840750600),(635,16980385961),(636,15053020595190753755202),(638,112709740839044),(640,113809252466820),(642,154487222747158),(643,120406322233476),(644,571996610502353160230583459864),(655,1139514613868953628),(657,1067447680156934276),(661,2251609936497483573855380341899308),(663,14130701413602044862537),(673,591805161882311353947127013526),(681,168797668150216573936684183442075429158916),(682,262472305868950137102397882384),(688,9298172442926567202940),(692,9150598490336890331256),(711,15089733919008555704326),(714,1148557008099860637),(727,138003609215111),(728,8301904127413720400020),(748,1540281106178498585),(751,2555846082063747991168796903096350),(769,99517144965267),(771,64987068543702455215636612),(772,1855552871975321687),(783,9445746397715199418513),(786,122060220588185),(804,31435871654534059164729352),(810,1040455772629491847),(816,1148557008301383839),(819,1585335794821341201),(820,1612345848116011055),(821,391851652166107144),(822,544992733879058492),(824,200118431744044),(833,1153060604975890597),(838,1002816059322052934992117514246),(839,1139516820744773780),(847,9334836215053907296401),(848,860257354326458460),(849,77078171409751417705103480),(850,1144045712428351662),(855,515044718533180521813973803150),(871,222109671292980),(876,140754199961753),(885,2398346971949840908296),(891,8744644003431160627348),(893,9335061399980661727296),(908,1148548761964232863),(915,17114800353),(920,292768064666525718),(927,136904298733752),(930,1751936540138848260),(931,11437553313091718209561),(932,1769950938648330244),(933,1337638912679927846),(934,1787965337157812228),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,7748447747163028619411),(939,140754199961781),(940,391847256132886536),(941,31435871731111196889497625),(942,38387195238940657437827097),(943,3547445),(944,572010483352567839),(945,1769972931565568044),(947,13490364563),(949,3318031),(950,3481873),(951,3547409),(952,1012738319093439244299231444996),(953,3252501),(954,19949194611137382822494212),(955,1121500773102297223),(959,3449113),(961,3514649),(962,3547417),(963,214020291254243630300654520572190951052600703864324100),(964,3318043),(965,3350811),(967,3416349),(969,3547421),(970,4685896367174139985942),(971,3547423),(974,3350821),(978,3350823),(981,3449129),(982,3481897),(984,3547433),(985,14352044320389790793794),(986,14499618272979467206722),(987,1783483730447679532),(989,1819512527466643500),(990,1842030525603495980),(991,14942340130748496445506),(994,1176501089039917271056484411686916),(997,9371909852130196578344),(998,3449141),(999,77378373727311667765043360),(1000,1148548761762881695),(1004,3547447),(1005,14094344349),(1006,1265568125979009046),(1012,3547457),(1013,3252549),(1015,3252551),(1016,3318085),(1019,3318109),(1020,13154623641),(1022,3449161),(1023,3481929),(1024,3514697),(1026,106115422920873),(1027,80273342496875),(1028,1441187618913329169),(1029,756685010740740136),(1030,900800198816596040),(1031,864771401797632064),(1032,1441187617906696221),(1034,3449175),(1036,3514711),(1039,2515281262251981717995589676318748),(1040,1134987379439861884),(1042,16711590041),(1043,1143994578694602878),(1047,16711491737),(1048,963850593599782998),(1050,14429888665),(1051,3449191),(1052,3481959),(1055,4021867631414518071340),(1059,819735405523927094),(1062,1035908187637710950),(1063,684627416702812184),(1064,1008886589873487968),(1066,3449209),(1067,15168282825),(1071,810728206269186100),(1072,657604719426961424),(1074,3416445),(1075,2213847999418284015624),(1076,118211594543254),(1078,4685968442362645954608),(1079,139654889193525),(1081,118211594215559),(1085,725163654659670032),(1087,1148524020201070752),(1092,140204444541154),(1103,16711606441),(1109,140754468954281),(1115,1720444884026400827),(1120,16980582593),(1126,13490167961),(1131,100617461989529),(1135,16845930644),(1141,711649014467035166),(1147,1794249),(1151,8522967772538641850423),(1152,8032705751221024315005589015511069),(1153,4685909891719199383574),(1154,4685909891719199383577),(1155,13208337187765825708079),(1156,215421213909605466986906886161),(1157,122113314269300151913250857),(1158,140204712665277),(1160,13023761630398553096200),(1161,140752589545632),(1162,1441221704109490207),(1163,1261055727171215367),(1164,633900261816947537806106009720),(1169,1134992872366907445),(1175,12130544221903226470881691335905116169),(1182,15101141128),(1188,623980117149097099099533393950),(1194,1117012568181407864),(1200,22065294554938933353062420),(1205,887309742174822532),(1211,4685896380920317272089),(1216,9150409303414520447096),(1218,1396163717603188767),(1220,238048428613654),(1222,210560637919254),(1223,1148557007630278815),(1225,69824827285535),(1226,423386198627786759),(1228,1116972980930379896),(1230,76169411014207791055470740),(1232,140753462108365),(1237,732948758678933967724783665156),(1250,123708548628676),(1255,314468205850118613582657953800),(1260,76169742915970285777748092),(1262,1022421581300023446),(1268,1441187618913443871),(1270,139105000063037),(1271,1212485),(1272,2892057),(1273,3579091739243838603272),(1274,855785096552554646),(1275,1139537711398584407),(1276,3579060201952221798408),(1277,12618009843414641926169),(1278,869298094323679385),(1279,869294245831483545),(1280,1148536116574019782),(1281,3383639),(1282,2810185),(1283,31133308234815862091358230),(1284,3383607),(1285,2547993),(1286,154485544902678),(1287,279253415144636436),(1288,1720444883153903647),(1290,69521425950599287018160262),(1291,572004986129932319),(1292,1153061708313116883),(1293,17181942010),(1294,17181941979),(1295,837758051981418645),(1296,3468379737509561810964),(1297,154487692648470),(1299,1212563),(1300,2056340),(1301,140754468831380),(1302,3468379737512246435871),(1304,3383679),(1305,689133764974657566),(1306,77378373727307269114462368),(1308,115462211281029),(1309,140204713124076),(1310,130304208502836),(1311,16711590057),(1312,9297884160865784561694),(1313,833250047998459944),(1314,75564874335441879613825181),(1315,1139534964029030568),(1316,14094344345),(1317,9150310206077084893214),(1320,1121527164602957950),(1322,1017921280006226052),(1323,7121127828872801714200),(1324,1589822351347335190),(1325,102266461061265),(1326,4685968444013859700798),(1327,833250051756556328),(1329,17114833145),(1330,950367285595668612),(1331,633901471665090839272347369502),(1332,9445881521097653362847),(1333,9408668240540568117398),(1335,16980435145),(1336,436900847076171846),(1337,9798992004),(1338,3514721),(1339,2892097),(1340,176478126587984),(1341,1040449725517078678),(1343,14094541001),(1344,9408668240540769443990),(1345,851246857006358590),(1346,1720444882952658999),(1347,60149852492600162332508294),(1349,1400655222267109407),(1350,824258248953725061),(1351,57429843203460139597349006),(1352,84122639171612),(1353,106115355779241),(1354,13758963860),(1357,1697926882869567510),(1358,756688860037414952),(1360,1116976830227611700),(1361,17181941948),(1362,1261030437329993745),(1363,1143998427991883828),(1364,1040449724912705683),(1365,262470492037476332793191841836),(1366,7932928714643804070023),(1367,846777897163399315),(1368,103366442524819),(1369,109413554888838),(1370,981897982156013608),(1373,1761428),(1375,77078282130749907755303060),(1376,31434469656952309457125384),(1378,5866771764703707332743),(1379,6198831172421740118044),(1380,833250047327371304),(1381,7416419872882147139734),(1382,105015844151461),(1383,3416373),(1384,9445881522746249633949),(1385,968389382095683719),(1386,13490364569),(1388,76169447894168094276288566),(1392,106115020169352),(1395,21542936680),(1396,16980582625),(1397,8301741982433502462088),(1398,3383655),(1399,140754468847824),(1400,950360688727212182),(1402,9445881507353287975065),(1403,8523224525001905701000),(1404,76472860030788104652783748),(1405,227055460081686),(1408,869294244422164616),(1410,170978420703292),(1411,154485075001366),(1412,16711139452),(1413,13154689157),(1414,16711688345),(1415,22065294554938933353062422),(1416,8080520668986331078804),(1417,14094508180),(1418,1121498015665127448),(1419,14094073989),(1420,14899929238),(1421,14094344325),(1422,138548666081304),(1423,1720525),(1424,1396185707835744294),(1425,14430011540),(1426,292768064666525734),(1427,571992890830938150),(1428,2629929),(1429,345764107516461582118808967110381446242440),(1430,9445872496305608491160),(1431,15168250020),(1432,1017933926403367090),(1433,1441220604597764125),(1434,2072825),(1435,1441221704109391903),(1436,1157562005512503348),(1437,1761485),(1438,138550679355445),(1439,274854729019115366590001463342),(1440,138550545940504),(1441,4611978786491718869030),(1442,2089209),(1443,3137879),(1444,1860056471602651206),(1445,227055460081734),(1446,13490135187),(1447,31435650392705809278091272),(1448,31435650401713008532832264),(1449,1153061709319880926),(1450,140754468438189),(1451,210560637919270),(1452,572008833883758630),(1453,1121496924677243028),(1454,139100905971886),(1455,31435539689723368883929156),(1456,13960290440),(1457,828762948898160788),(1458,1540300898059345990),(1459,9224371956382669463709),(1460,139103389196489),(1461,1441221704109449264),(1462,194072325898302),(1463,572010484359217183),(1464,572010484359241759),(1465,99135754568056224505733137),(1466,76773873924016205959708820),(1467,1720444882482896927),(1468,188022797295683),(1469,6789217063576334811268),(1470,572008834085085222),(1471,14161617060),(1472,194068164886588),(1473,3579091739246523301948),(1474,140753461969069),(1475,572010485164728390),(1476,833265998501306502),(1477,140204578291884),(1478,62870636653085369849487502),(1479,1687700),(1480,846764701547470995),(1481,9187334333254019047577),(1482,257515709381291302889053274120),(1483,140753461944496),(1484,9445602261634255151261),(1485,153941761531912),(1487,549700692145356836058130727057),(1488,1261030437330010129),(1489,1017933926738911410),(1492,99139665507500474692583432),(1494,76473081297118850762317849),(1495,31435650392705809278074888),(1496,15167168549),(1498,14610298737421724516418),(1499,2398324448454548594696),(1500,103915996954781),(1501,141303955308668),(1503,62870636590033324993511560),(1504,7379454324941129851014),(1505,828761849185280148),(1506,31435023117833409453539336),(1507,6936696433977102311557),(1508,19647332181198187853430801),(1509,756683907134595081),(1510,154487894016080),(1511,3579082725447514095624),(1512,1121500773102297238),(1514,38385793097212930845515784),(1515,2287643984011888607240),(1516,163279154610184),(1517,6567757048903082606739),(1518,391851654179504150),(1519,14631420052),(1520,1261038134985170951),(1521,2629913),(1522,11437274089914821238809),(1523,819741999438700567),(1524,3579091732646768853000),(1526,1720341),(1528,6936691930377139396748),(1529,89464347903039054343880729),(1530,16711606453),(1531,1261037035473543173),(1533,15167946885),(1534,1261048030589820950),(1535,76473819184913246393303190),(1536,141303955308597),(1537,138551350526005),(1538,3579091736498750930966),(1539,7674624745369370738828),(1540,67102504256071074493677710),(1541,16711688375),(1542,1135044007576469557),(1543,7674633752569565028488),(1544,1212549),(1545,100615985537171),(1548,16711950520),(1549,15503769766),(1550,123709756727494),(1551,1035941177416278159),(1552,14430027926),(1553,9150553435095270719608),(1554,89464348038143194538647559),(1555,869298644079460476),(1556,9445881521098324369567),(1557,7342632904285098229892),(1558,6936754985170774499476),(1559,314470321470415540720478142508),(1561,130857387352239),(1562,6789217068524942598277),(1563,139103322087600),(1564,828761849185206425),(1565,9445602263833815285919),(1566,1153045214564835488),(1567,1153045214095073440),(1568,1153045214363574432),(1569,1585335794821480477),(1570,1040432130981879953),(1572,127008760193063),(1573,8523251547150365376687),(1574,4464580488032411901977),(1575,544992735825420310),(1576,1153045214564393105),(1578,9408708773487305965734),(1579,846777897163235461),(1581,1035937873579024425),(1582,8301904129062719373460),(1584,127008760733831),(1585,115461875736729),(1586,1153061708313157822),(1587,1022420481855627428),(1588,1022418282630906004),(1589,118210654806169),(1590,99135754491495030840434705),(1591,1013416031312847008),(1592,9445602261634590810272),(1593,3579082729298489434143),(1595,828761849185075333),(1596,17114603727),(1597,828762948898250902),(1598,1040455772025577607),(1599,1040445876621869191),(1600,38386604799001366425370655),(1601,9408668240540769550486),(1602,6936718953624775065733),(1603,99516071067780),(1604,572004985794191382),(1605,1148524020133961878),(1606,140203236270257),(1607,77379554359465331444252831),(1608,14942159953224739758086),(1609,139101174472878),(1610,15973802182),(1612,9187302795410767290516),(1613,1153061707239112876),(1614,9298194926832661831741),(1615,9298059818841827450941),(1616,20871848040),(1617,1148518522441425049),(1618,9297978755151536250903),(1619,138004548583588),(1620,77380587570802538149552309),(1621,9445881505701738938527),(1622,7896021713497137275014),(1623,136904298733749),(1624,11437373174605322436639),(1625,9408668240540568223894),(1626,7121271975400583823510),(1627,8486403092793753395252),(1628,139100570427549),(1629,15089828501747556081668),(1630,1153060605445709972),(1631,6641535013599545688116),(1632,140752589668559),(1633,1035937876733272169),(1634,116011698274436),(1635,1148557008704381135),(1636,7379517371482253041727),(1637,6752319063033396625460),(1639,9445872482560169549984),(1640,137454457413810),(1641,118211593429015),(1642,7047444454062500708488),(1643,846777897163571333),(1644,14647012062339038109700),(1645,1720444883154198590),(1646,139104060145843),(1647,1261030437598470149),(1648,1585320401323122719),(1649,9408654724793481027741),(1650,1148541614937079953),(1651,1139531116677685405),(1652,6789226075723727536263),(1653,7932901679850289528979),(1654,968373436358566035),(1655,572010485298987070),(1656,1396149973036507155),(1657,1153060606787821713),(1658,1585336894333083677),(1659,12102005421855090458632),(1660,869299739899117598),(1661,869298094457921700),(1662,77078171589914098054824056),(1664,14429888669),(1665,108313439338637),(1666,127008492937417),(1667,869298094323531929),(1668,13208337187766832390185),(1669,14093884489946423025695),(1670,16980385980),(1671,9150589481488032718968),(1672,1540278906014343187),(1673,981897982156210240),(1675,12618036865012607426579),(1676,1148557008100139198),(1677,869299193969549462),(1678,869283249304879120),(1679,1396149973036556313),(1680,572023680109625406),(1681,968389382095757447),(1682,9150553421901131186296),(1683,210015244132399),(1684,1720444882952527919),(1685,532345652543115231215155879944),(1686,614076294861681134167680811156),(1687,10920940888539839766533),(1688,32038895664264827462058000),(1689,106397573658627413568462856),(1691,1396185707433091110),(1692,869298094457921684),(1693,140204713033950),(1695,14899929111),(1696,1148539963723669685),(1697,9298127387684947132540),(1698,614076294861681134166875471909),(1699,1612345848115683335),(1700,108210667240147475707183151),(1701,13209454081026391023695),(1702,869298644079050780),(1704,18858582120),(1705,9298163434072474353694),(1706,1153061707843240112),(1707,14093884489946423287870),(1709,475422778704764485921533329460),(1710,14631420108),(1711,1139516820879220900),(1713,140754468438195),(1715,210015244607582),(1716,1441221704109383721),(1718,10551960975468025602070),(1719,544992731194376200),(1720,19932323944),(1721,4464580462741496823816),(1722,1148544913740849353),(1723,9408974489713611079710),(1724,122406174390860263425384454),(1725,14094897809208430542927),(1726,1157564203729944616),(1727,1441221708136063035),(1728,19949194611138482535448580),(1729,108312969494662),(1730,1441220604597854239),(1731,99135754568056224505602065),(1732,9297992278594801811480),(1733,14429618245),(1734,127008023060630),(1735,9297974246605583335548),(1736,544992731194376212),(1737,4464580466589988847624),(1738,66525352976425),(1739,14428971029),(1740,118210654806173),(1741,544992733879042096),(1742,7932955736241568268447),(1743,118210788319255),(1745,7637744768021773295756),(1746,1040449725315408017),(1747,17114833084),(1748,59847953106111429574983815),(1749,32947139699609123953328172),(1750,33551602663459632861003820),(1751,14905446628855839596585),(1752,626472620363583494314794393752),(1753,127008761110703),(1754,77378373745326616365891759),(1756,31435650401713008532815880),(1757,176480139853886),(1758,71334962231448123993325736),(1759,1148548762098712766),(1760,9150287690829337731133),(1761,74961592138865116760277112),(1763,968389382095954055),(1764,1148557008100057269),(1765,238048629997628),(1766,122060220711062),(1767,572008834085142588),(1768,519972560299795235629690440237428496515116),(1769,2398355985746165415956),(1770,1860056471401144375),(1771,2398355985746165399560),(1772,1589840494832894014),(1773,1139540459775164573),(1774,227053312335894),(1775,140202632290476),(1776,31435023117832309941911560),(1777,140754468503740),(1778,106115154485405),(1779,15237582615368918556697),(1780,89464348038150891455676424),(1781,1540282755445891091),(1782,9445602264933595340945),(1783,62870046294216368882516103),(1784,544992731194359816),(1785,16980435108),(1786,1400689309610598431),(1787,824251651548455047),(1788,2089213),(1789,17114800312),(1790,9445872513896452366510),(1791,12101951378659562012680),(1792,1540287703248609302),(1793,1396185707835744278),(1794,1148554809681100897),(1795,3837386676580274069542),(1796,1153061707238965407),(1797,77380661294716892325601437),(1798,122408425186410819356295234),(1799,1265545583842869270),(1800,119688342092277903713206338),(1801,238048428613670),(1802,4685936917165254303791),(1803,123709488029855),(1804,15503753380),(1805,9408965499558397796542),(1806,999917328869679127),(1808,29319919473868719998050324),(1809,1040449725516660871),(1810,176475777458198),(1811,118210990350469),(1812,1860056469454905366),(1813,8523413684433464918150),(1814,115462077063302),(1815,1720480069539602523),(1816,572008834085142576),(1817,115461875736723),(1818,1040453574142902404),(1819,9445881514500113555601),(1820,7564011834922329342097),(1821,140754603188429),(1822,1153061709118038175),(1824,16980582584),(1825,53198639737299335484866695),(1826,7895918079571503816727),(1827,1720444883556900943),(1828,11474343210751126437896),(1829,1396151622303997977),(1830,12101960372664677203976),(1831,86441664383096057816621070),(1833,421967749342159459622661945971799740268548),(1834,1612345848116158543),(1835,12102005474083973177412),(1836,7674638256168252850309),(1837,1441187618913361937),(1838,1585320400517718047),(1840,140202431144134),(1841,1148538315932745878),(1843,213312571277356),(1844,1585320401457192977),(1846,828762947890700311),(1847,828750302635163781),(1848,139104932864184),(1849,6198822165229935296552),(1852,846777897163423897),(1853,6789217058628868055173),(1855,436900847076171798),(1856,999917328870596761),(1857,9150296695277598728215),(1858,57430433512784046031290513),(1859,7932991765588678590617),(1860,7785431306752970793092),(1861,1035950523265114246),(1862,8486470663288422318214),(1863,828749752879423623),(1865,1315079681783144452),(1866,828750302635262087),(1867,15839584293),(1868,62870636653085369849487496),(1869,14698446996),(1871,15168086189),(1872,1585320400987488287),(1873,15839584420),(1874,55616491367525793297211525),(1875,15839584452),(1876,6752265023136403062824),(1877,1646740),(1878,815243901531111464),(1879,12618036868861838041110),(1880,6004063715513162776193889242218504),(1881,140204712665245),(1882,470472832268456841484048564264),(1883,136905171460193),(1884,17614238560735380151456110419145769004),(1885,1761476),(1886,53198824209243672341971077),(1887,58337718276893112024162344),(1888,1720521),(1890,139103724544169),(1891,1035925232349929606),(1892,4685968447862754230310),(1893,118210789040263),(1894,563003285842878486),(1895,8301904129062719357064),(1896,1540278906014588953),(1897,20856405592772658254225414),(1898,137454457340082),(1900,1720453),(1901,7268863942938726662278),(1903,139104932520089),(1904,1139548159779283125),(1905,1148541614736162970),(1906,1441187619047546897),(1907,1153061706366836926),(1908,12618144960200965808201),(1909,140204712517791),(1910,8191322758109002350724),(1911,1153061707238989983),(1912,436899747228540953),(1913,436899747228737567),(1914,9297875169613139968124),(1915,1040445877025054916),(1916,1139534415682330769),(1917,98967322140813),(1918,16980590817),(1919,140754468610253),(1920,1153045214564720785),(1921,1139534415682314385),(1922,1396185707164459033),(1923,127008761307337),(1925,68009715161149554038136982),(1926,9408663734191356371094),(1928,846776247090618516),(1929,1153061709118496990),(1930,140754199945369),(1931,100617462030484),(1932,8191322758109539254407),(1933,9408654726441876037777),(1935,13909313446075121041416),(1936,9445881514501254799550),(1937,1153061707440578750),(1938,14430085321),(1939,122060489285767),(1940,1144031963700273247),(1943,123709689569486),(1944,7416419872881677353108),(1945,59485103004315633721503244860258795536),(1946,1153060609606557853),(1948,1761413),(1949,69823804979453883109933190),(1951,1153061706232479903),(1952,1697904892972556313),(1954,2040033),(1955,122060220391577),(1956,140203236311206),(1957,15839338660),(1959,1253509),(1960,9445746397715132317841),(1961,11807303351597028188180),(1962,1761481),(1963,38386973864503722820165663),(1964,14899929286),(1965,122060220809351),(1966,999917328669073543),(1967,14899929223),(1968,2547999),(1969,3468280650071825137689),(1970,2040001),(1971,314467903397401870129397424169),(1972,1860043827621445670),(1973,8523395679382683246727),(1974,16980394148),(1975,257520848090832965900962177049),(1976,8744680027829260558468),(1977,1153061707440185501),(1978,1261048029516054545),(1979,14094147737),(1982,139104932495528),(1983,14093884482798926438455),(1984,113812943962248),(1985,45944641940083268456448024),(1986,14430052500),(1987,138553498476640),(1988,136354475253856),(1989,140754468626620),(1990,14429692057),(1991,1720444884026400823),(1992,7563957791726800871560),(1994,16980385952),(1995,981897982155882520),(1996,99516138307731),(1997,467994533489602041545992814728),(1998,77380587548272444512133270),(1999,1396163717401862169),(2000,1860034479021023257),(2001,101167217844371),(2002,1153060609606541486),(2003,1540300898059345942),(2004,1794196),(2005,1860056470931382303),(2006,1153060605781074077),(2007,106115020169369),(2008,138552827387990),(2009,950360688592978068),(2010,31133418915280303409061913),(2011,7121271975400583848105),(2012,1585336894333091871),(2013,1153045214564819104),(2017,633900261816902501809832304760),(2019,122060220211335),(2020,11437553330685045162015),(2021,140752589103249),(2022,8301827550826086908040),(2023,1720444884026662999),(2024,544992733207773206),(2026,17114652870),(2027,15235317908),(2028,1261055726500126728),(2029,193520556818509),(2030,824255500174696583),(2031,1121498022309003316),(2033,9298059812248247607377),(2034,210560839303228),(2035,869296445055221784),(2036,1008926177124515936),(2037,1794244),(2038,122113314174702019078856733),(2039,28253823080),(2040,122060220588179),(2042,1067448230181314708),(2044,69521425950597087591841926),(2045,67103316016415098771914884),(2046,864795044384989340),(2048,1040455773166313607),(2049,119687567288493311217205314),(2051,100617461899397),(2052,292766964819157014),(2053,13490135173),(2054,115461875736709),(2056,1076477972109123735),(2057,963883583378350217),(2058,2150098845719631791801134055735300),(2059,130857387704455),(2061,9961593115210722435078),(2062,828750302635253896),(2063,1396172513494884393),(2065,1035949974515990728),(2066,1286277),(2067,4685864846374794895368),(2068,89464975227449398050234376),(2069,262474118076930293647676858374),(2070,1860034478551121945),(2071,89464347903039054343864345),(2072,38387859353261304466300969),(2073,130857387704391),(2074,1062973768954380456),(2076,6051239202691822452869),(2077,129757540024453),(2078,1860180168674123855),(2079,14905541226988472623148),(2081,8191322743814277611670),(2082,7121289988698641997972),(2083,17614096554156082120668585983862038572),(2084,15089914069593136472110),(2085,1860043277261791305),(2086,1445712111543705673),(2087,9150301217023463555192),(2088,936859236700463249),(2090,17114652838),(2092,20771337592410081520240230993746149422),(2093,2535563670948496279326200072478766),(2095,3468379728164115685401),(2096,76167972019532010070442038),(2097,76167787439489182427676696),(2098,188570405363750),(2100,810739200848347188),(2101,124258304303237),(2102,1139518469944688692),(2103,9445804952207943655600),(2104,981897982156111924),(2107,14905446628856175190060),(2109,1135026966690889852),(2110,15168020644),(2111,15168020649),(2112,828750302635261975),(2114,127008761045158),(2115,16980385956),(2116,140200551743647),(2117,14905446628856040955950),(2118,6198808639032118452264),(2119,53199193144132843315757192),(2121,783720903834050715),(2122,3468379728163981434902),(2123,103366375415977),(2124,105015642783903),(2125,76169447754543311553478708),(2127,12617964789824101752839),(2128,77380661434336727245512800),(2129,1589827299619561545),(2130,14905446628856040898589),(2137,8523224517304988532871),(2138,77380587570810785224851616),(2139,141302344679488),(2140,17181941966),(2142,99135754550044025355288644),(2143,9445602264933595562144),(2144,8301863596116719902868),(2145,9150409306713055330424),(2146,1445703313302937625),(2147,9371774752393350267028),(2148,3579082725450198777904),(2149,428359293447726618612752400430),(2151,1261055728110739476),(2152,9150598493085333971064),(2154,9445881521098727366875),(2155,9408956492908697215096),(2156,9150337241971252297848),(2157,140754468479150),(2158,9297920205609078169724),(2161,6936804533563708219540),(2162,9150657026134043983974),(2163,31435023117833409453522952),(2165,9408956494009484279928),(2166,1040455771220181161),(2167,170435509936150),(2168,9297983259302731743356),(2169,9150598490336890814584),(2170,6752310067929776644246),(2171,140752589529248),(2172,8080394567646874599564),(2173,8523220015354763010198),(2174,1265568126448885833),(2175,626472620400485963268558086175),(2176,99135754568056224639754248),(2177,1261055726500126740),(2178,1144014922814054553),(2179,140204712665279),(2180,1153061709319626942),(2181,127007486189734),(2184,837764099362381959),(2185,1040455772025315463),(2186,1153060606318223548),(2188,84628017435285879810891796),(2190,127007083274373),(2192,9150296695277598482455),(2195,981897982156275784),(2196,10330568524684251570193),(2197,1153060605781311665),(2198,1076487319165960318),(2199,1860034479222349855),(2200,1153061706232332447),(2203,140753327480999),(2204,55616491349509745386070151),(2205,1071983720075501775),(2206,1148557005885464733),(2207,633902378470284639525328380024),(2208,139104060399804),(2209,1153045214363123871),(2210,314466089639674506419445637140),(2211,67102135271650004401569934),(2212,9187302795410767290504),(2213,433311053604868139712348897324),(2214,512560070679870683213390626860),(2215,3210026233039891406868),(2216,1139537714418712744),(2217,123615875086324775648419849),(2218,140754468479157),(2219,140754468323485),(2221,8523220018653901873302),(2223,38386604798997516188327944),(2224,74959046177398833338679416),(2226,1261048029516038161),(2227,1130507972356915350),(2229,139104060465340),(2230,3210026236889792905241),(2235,9150485859658302169097),(2236,9445872507300859060397),(2238,1153060604975890604),(2239,31133308234815860077936648),(2240,711652309847171095),(2242,76473302829214214172934296),(2243,423386195406536724),(2244,423386195406520339),(2245,77380403053828802759696504),(2246,14631420101),(2247,139099496185896),(2248,139098422444056),(2249,1286291),(2250,1851525),(2251,544975689837912084),(2255,9334921799939635945615),(2256,436896994691325972),(2258,2398315440155648008200),(2259,3800421132487614603286),(2261,139650057355385),(2263,1540300898059345987),(2266,846764701413154949),(2267,68009715161141307633746065),(2268,15503794340),(2272,105015844151468),(2274,4685896380920115945497),(2275,96723437632118461076832287),(2276,139104932602025),(2277,15503532165),(2278,140754200043689),(2279,9445872482560639434912),(2281,136349642825752),(2282,9445795937860856701104),(2283,10330568534579856269337),(2286,210023767433310),(2287,4685864824933915475988),(2288,1153061706232504479),(2290,1153045213558087833),(2292,6641530511650326749316),(2293,140754468380846),(2294,3800421132487614603289),(2295,2150158270771006118245676664365097),(2296,1585320400316342301),(2298,62871669679760696973426833),(2299,905311496703254676),(2307,15237582618668124790857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4458814f0321 0x9a45ae8d4484b3 0x4f40a684cd22b6 0x1b448cb81910212) (w 0x1ec43c284550c6a 0x1fc32e86d310ba 0x18a42c54269867a 0x234c2048db10dfe)) (q (w 0x256c2c286bd04d2 0x1fc7ec88f104b2 0xc36880091162 0x1e1422a8007130e) (w 0x197437d86d310ba 0x2600089a51252 0x2409882cd1161 0x44d28929000e))) (q (q (w 0x2476280068013 0x454400140078006 0x356c31486fe8013 0x203c689865516ba) (w 0x15e42bb8499093a 0x1a3c2c586bd0d8a 0x188c37681311492 0x53c6b742598696)) (q (w 0x229c32e826980fe 0x96465e83fd123e 0x1cd400180070012 0x354488c428f800e) (w 0x10be48f88a70cba 0x3432266c509109d 0xa3c083842f07fa 0xc003800904b2)))) (q (q (q (w 0x239c5cd915a851f 0x1b4c42e87851fb2 0x254432e807f067a 0x32f41fe8b5d123e) (w 0x1bb400182591f06 0x1c004834b051e 0x1a0a217c0070e6a 0x357c1c78eb5086e)) (q (w 0x134648f891d067a 0x1a0416091970999 0x1c0437186e10cfe 0x133631183fd1dc2) (w 0x4f48ad8b5d1f39 0xcf47ec818f11ce 0x1334453895100fe 0x1974369885d0f0a))) (q (q (w 0x4e439a810709a2 0x2412c842f024a 0x63e1478003000e 0x2034893865522f9) (w 0x49409c867f0d02 0x3b8465e87010dc2 0x63c4b6873907fa 0x1c00186230012)) (q (w 0x27dc20683c68013 0x4212000c0030002 0x1cd43118673226e 0x1154000800316ba) (w 0x40ea000c0070012 0x4686400984a6 0x29bc00384f7000e 0x1cdc4bc40018006))))) (q (q (q (q (w 0x1d3c3e040038e5e 0x12b421f4007862e 0x2aaa0c7c14d00d6 0x311434f42598832) (w 0x24d420f891c851f 0xd46308c86881b 0x1872217ca490d82 0x17a458c44ad844a)) (q (w 0x134636689da899b 0x1b244ed45098e3a 0x1a0e09c8c768cff 0xe2a347c6cb128d) (w 0xcf434146f38702 0x5f440386cb128e 0x1bee4db895f02ea 0x944363840718cd))) (q (q (w 0x1b7c2ba833d1906 0x1b2436589db128e 0x26dc4af86fb13be 0x1bec6fd89d68df7) (w 0x142436a46fb93be 0x275a284c395128e 0x277c37d85090cfe 0x14264ef8df912be)) (q (w 0x1bee0b789f50d1d 0x28c303803d09d9 0x195c49689a91e62 0x191c320849f0cb2) (w 0x1a3a01ec16f0cca 0x95c051c389067a 0x4a01ec16f007a 0x2da42bd88071e0e)))) (q (q (q (w 0x26a453d8aa90c46 0x24b4369816f0cba 0x2734051827304fa 0x21c442a8837007a) (w 0x199437d84130e12 0x1a3a01ec67f02de 0x275c4af803d0726 0x37b201ec95f06f6)) (q (w 0x28e21c8205233e 0x3252320c7350c2d 0x127440346478d26 0x3fc42ba8f5f0b06) (w 0x3aea33fc95f136e 0x46342c146fba31a 0x179c2f086fa8e1f 0x19fe4db867f0df7))) (q (q (w 0x104c47a817b070d 0x19948ee87090baa 0x3b144e647118e06 0x1c8632e8657125a) (w 0x18fc1488e971399 0x168c1c6849f04ae 0x23d4496817b00fe 0x175420983910ce6)) (q (w 0x477438487110b86 0x214c3d88aed1462 0x26a439086d310ba 0x1b244ed85751eaa) (w 0x26dc3328bf513ae 0x22d44e1833d0e06 0xf433f868f0e23 0x1a3e4af89b70a12)))))) (q (q (q (q (q (w 0x251c268889f1ef9 0x19fc388868f13ae 0x257c4db8509007a 0x23ec4918760807b) (w 0x1346366897b1776 0x3adc342870920d1 0xdc412b825d128a 0x11743ef8a091462)) (q (w 0x142420f8b388a13 0xed448d83b31272 0xfa41d68185162a 0x14261d683b31272) (w 0x2534284873b1285 0x272233fc3ad118a 0x19fc366868f8e76 0x1d9636689328e23))) (q (q (w 0xebe2c583af0b05 0x1c4433f83b309a1 0x272449e89ae8767 0x167c2fd84c889a3) (w 0xfb4197467f8b3a 0x1c466388c3b191e 0x137a3bcc00112dd 0x1e1440081911c3a)) (q (w 0x25023d0c85d10b6 0xc1422847b98d96 0x1f4e031838c88a3 0x19ee33d84010e01) (w 0x477a3fac7391439 0x10c423948078292 0x357c1c783fd04a2 0x1be448991849027)))) (q (q (q (w 0x1ce43fa88131e6a 0x119c85a918c903b 0x324c37a87cf1b7a 0x1aec66787f50802) (w 0x1af439c88130d7e 0x378a233c81d1a1a 0x357c1fe87010c52 0x14e424a46f58e72)) (q (w 0x1ce48c58af90aae 0x1ec8bf449589f6 0x2cb44e88495135a 0x1fd439c86f513ee) (w 0x43fc000839b1172 0x292c45c88950292 0x115430580010736 0x2cb2233c467045e))) (q (q (w 0x15d479c8dc30bce 0x3fc477644959376 0x3ce459685e71eb2 0x1ee424a45578aea) (w 0x1ce43fa85570736 0x1ad21cdc4670dea 0xb5c81a44678a76 0x73c07244958c5a)) (q (w 0xe661cc839a8aaf 0xe6e29980170991 0x1bd634e84bd0c99 0x1ee60be81750901) (w 0x860c880210319 0x1f3e18883e71581 0x32c23fac41f0e61 0x1140248e4f1ec2))))) (q (q (q (q (w 0x3dc01081910eea 0x173c897914f0ef6 0x37c3094045829e 0x3e843bd88290322) (w 0xd7c0c84049829e 0x1e1467883770042 0x13e433388330fb2 0x1edc3de80490b96)) (q (w 0x11841f383dd061e 0x43140a78ecd08ba 0x49c2f482348093 0x410c0fc848308a6) (w 0x2b2c7988e871b8e 0xe2c17c834515e2 0xe241a18a93063a 0x37da06fc39d02de))) (q (q (w 0xe2c1c48343159a 0x2bda093c39d02de 0x14e42648483012e 0xd0c1c58acd068a) (w 0x37c0b7839d0712 0x57c43040df824e 0x49e04f809910fa 0x23b4446815f0535)) (q (w 0x6b40d38e95024e 0x8d62008432824f 0xa6e7ea806320a9 0xbe61298c6917f5) (w 0x13e218ec3c90821 0x5d4082435f8b6a 0xdc2082c57d068a 0x12142cd43c985c6)))) (q (q (q (w 0x3b1440544018906 0x195c32e8821109a 0x1b2c36986c910be 0x204e1f087608ccf) (w 0xa5240ec3e30ec1 0x116618a807d08b2 0x642422c55116a1 0x632424c13d0fba)) (q (w 0x438a3eec1110fba 0x41c2426c3a306a2 0x250242ac5f90be6 0x1fc6b748618002) (w 0x21f628a90bc90f3 0x5bc3128e8b0b3d 0x128c26c488b8aea 0x14cc264488d9caa))) (q (q (w 0x22a62e9860e9133 0x2662465ce0d207d 0x109c38448f58d92 0x243e0bd8f0c884f) (w 0x1cc2491c17b173d 0x2634385495387c6 0x11cc566847892d3 0x16f400d858888e7)) (q (w 0x11e624285828037 0x30b24c3c4871c55 0xb567fa863105aa 0x7fe2f7821503fd) (w 0x3d6a4c6c5e71eb5 0x4bc2c349918bc2 0x58c14584869373 0xa2e360859d1eb6))))))) (q (q (q (q (q (q (w 0xe3c645805f18a9 0x5ac41849c3867a 0x25c41849df82c2 0x42c3a449e18116) (w 0x27ae3958f728e93 0x1e9a334c6691a91 0x20944a74a139ed2 0x28be126894e944b)) (q (w 0x185251bc5cb0f7d 0x2fa2526c54d0b72 0x12f43234a4f80fe 0x298655d89be94a7) (w 0x38044ea912d1d6d 0x1fc0c8877b1406 0x3aac2bb84991362 0x53c49a85850b16))) (q (q (w 0xd741ca896714c2 0x29b68f689b094c3 0x253c5128a611179 0x28964f28a2f0db6) (w 0x2894517cf451395 0x29947604a2593ca 0x2986755803b0926 0x2c2a537ce4906e9)) (q (w 0x19d43154a7b807e 0x2a262fa800a94fb 0x150c715918d2026 0x124c31181a118c2) (w 0x2a5e60086d48343 0xd562a883551011 0x301254bca9713c9 0x64254cc5cb0a92)))) (q (q (q (w 0x2a7e0368263160e 0x209e0b98179104d 0x15d401f803b0b0d 0x17ec2fa870e9553) (w 0x289255bc5751632 0x367c0c64a25952e 0x465c51242818502 0x93449a8f551362)) (q (w 0x289445e91ab020e 0x2a5c3658aa6952f 0x14fc2cd4a97944a 0x1b244f34aa78c9a) (w 0x2a5e54b8aba9573 0x1d3255ec07f1bd1 0x2b06036807501e6 0x12e036804b0321))) (q (q (w 0x38aa561c07f0f41 0x12f40c04acba226 0x2b5e2bc8e328303 0x15bc25d808909d5) (w 0x2b6e6488fec8113 0x1f0c0a68069062d 0xb943dd87630ea2 0x40ba034c46308ba)) (q (w 0x32446d747c38cba 0x26fc0008ab895bb 0x7a2512ca25152e 0x12320f0c1e1081e) (w 0x1784005440f8a1a 0x2a5e2fa918c8a1b 0x294255cc6ad09e1 0x41942cc4a518c46))))) (q (q (q (q (w 0x55c2ee893304ba 0xd46624adf894a 0x1fe474a81ad0b0a 0x1cac6aa40358442) (w 0x40b4624859695c7 0x1612572c14f1406 0x2bce2de8af19522 0x217a57bc4990b15)) (q (w 0x217a57cc16d02c6 0x1b042bc8acb00c2 0x2b2c589901095fb 0x2be475b862315fa) (w 0x20bc7a289431996 0x131a57fcb1715fb 0x2b2c1a4853b2016 0xdec57f86c10aea))) (q (q (w 0x3c4178f451286 0x17cc3874afd95fa 0x2c0e18282c095ff 0x2532585cdd50fbd) (w 0x368c3524b2d966a 0x15445e691649673 0x5e40b9840096d3 0x127c5e24b9d9c6a)) (q (w 0x15d458c859b027a 0x293c6698b508b37 0x4ea2cdc59b0b86 0x9745934a4f801e) (w 0x1adc16e8b02974b 0x2532581c3c50d72 0x31941a44ba78d92 0xffe2fe83fe9757)))) (q (q (q (w 0x2a5a5d9cf651295 0xc8c1f74a978bf6 0x17348e24bbd9876 0x193c0318b88979b) (w 0x127c7314b898c9a 0x2fa64308ba697a7 0xc8e1918c932255 0x3fc2ce85ab0d8d)) (q (w 0x15d42c280ff81f6 0x19d47534beb8c46 0x41c45fcd18d17df 0x472c42f8beb14a6) (w 0x1974311891b2002 0x30567aa893f0532 0x463460bd06d174d 0x30b6529863517d6))) (q (q (w 0x188c80091cb10be 0x2fac8c685869863 0x28f2622c575023e 0x34a45554a3d8d92) (w 0x18ac5f5918c988f 0xa445d884dc9893 0x217442d87b11002 0x24fc24f807f0da6)) (q (w 0x41a46ba8fd504ae 0x2ec63118635129e 0x1eda60bc635182d 0x109c3f782c51a4e) (w 0x12c41498291126e 0x14a412b827d0d0a 0x13742708c1b0c9a 0x24fc02184c300fe)))))) (q (q (q (q (q (w 0x122424e849310be 0x1ec45188801182e 0x1b4c42e885310b6 0x188c31a858d128e) (w 0x30c448d8bb1185a 0x388c28344b1982a 0x12748c68af9188a 0x12c445183af0aea)) (q (w 0x1672258ca531862 0x40c449c47ef90aa 0x1f444180e70452 0x97411e8a130522) (w 0x24dc24a862d059e 0xa2c7e3849f00ba 0x30547fd85a10c4a 0x28f448d84b1128a))) (q (q (w 0x127457c87ef129e 0x124c49f85750932 0xf5c48a8938859f 0x253437f8a1d0e6e) (w 0x1fa453a861115e6 0x238c369885d10b6 0x17842fa85ab1286 0x253c51e82cf0b86)) (q (w 0x30542ba8af90fde 0xb3e8c68499093a 0xb362ba82cd0b09 0x24fc16788a31236) (w 0x3c9c26442cf8926 0xb3449f44959cc2 0x21a22d5c91b0926 0xb3c2d588a315f2)))) (q (q (q (w 0x1bfa167c49d0aea 0x2e9c60a86e11506 0x290c56485ab883e 0x2be43f7894f050e) (w 0xb3c2ba8499093a 0x37c7ee4a13a31a 0x1894303888b10e6 0x16ac4a740df8aea)) (q (w 0x46342ba84990fde 0x2be450980df126e 0x12c424e8493059e 0x24e41778ba681bf) (w 0x21a451e82cf01be 0x37e24e857515f2 0x1d32167c17b0b45 0x1852177c07500da))) (q (q (w 0x15d44dc43d587aa 0xa6c26344b1893a 0x286450045ab9faa 0x64a303c5370a66) (w 0x9603880e1004a 0x3a9a070c1690015 0x1fac01147ef8cee 0x1754212870c8047)) (q (w 0x17d42fd90708fd7 0xc8e39b83229117 0x2cb44a58f5510c1 0x34435748618dda) (w 0x184a4dcc321042e 0x2647444a138baa 0x1a5c2fc8d3a9433 0xdb61b6870a947b))))) (q (q (q (q (w 0x38ea521c0851bdd 0x82c4914a838e3e 0x17442a4860e9247 0x19740e2891a9593) (w 0x240214cc4cf0532 0x336c6234af38e9a 0x214c1638a310852 0x109471886d30cda)) (q (w 0x1b2440f4af98baa 0x64407a8753021e 0xab25d3c4f90326 0x1fc48d8271072e) (w 0x10b449b8ba700ce 0x10c4a3893b1a42 0x2e9e369885d0f0a 0x104c111873708e9))) (q (q (w 0x16d466d88c5129a 0x214c5188ba70b6e 0x24e419c85d50da6 0x24ec4a3854915f2) (w 0x220c7ed86110532 0xa6650985d51cd2 0x11d61a281750711 0x2b4a57cc73721b5)) (q (w 0x843a84ad38aea 0x33c41f38d6d0f76 0x1e5c22e84611afe 0x21dc3ef877b0fb2) (w 0x2ecc49c8a851c52 0x251c49d842d0d92 0x24dc0218861129a 0x238c09e88a31b8e)))) (q (q (q (w 0x3d6c2e18ad302f2 0x2152569c575127e 0x3d6c569894f14fe 0x12e40e48575127e) (w 0x6c20e4c93f0aea 0x127459141b1825e 0x2e9e2e48aaa95a7 0x37e2ba80df0b05)) (q (w 0x1b52575c12b15d5 0x2bc4284c6db0a12 0x252c5968f451286 0x1c3a06fc57501be) (w 0x32fa578c5e10bce 0x3ec2414bb1826a 0x305e7ac8f5f1632 0x1fc49b889f1235))) (q (q (w 0x1e145188193150a 0x24e430888331052 0x33ba542c6d11766 0x1d43c34c2d8baa) (w 0x6340c982c7027e 0x1e5c6bf8b37122a 0x21dc02187e90f0a 0x1094462870b1762)) (q (w 0x2a1447185bd0b6a 0x41c24c85c31116 0x3b6455d8583182e 0x251c49d8f55127e) (w 0x1cec4a18b2d0aea 0x24e406f88a30daa 0x43da3c3c6d11766 0x2d9c8384a858e82)))))))) (q (q (q (q (q (q (q (w 0x5e42d085af097e 0x72414c88e31116 0x2cec55d85751762 0x228c369885b14ea) (w 0x1e1c4a58c1501be 0xa6600a8a4e8393 0x30544518d3f1b21 0x2aec3c3894b020e)) (q (w 0x1d457945af81be 0x253409f8861127e 0x170c44586c911c6 0x36440c980470b5e) (w 0x1e1453a81c9118a 0x24ec369885d10b6 0x305406f88a3128e 0x2aec08387871296))) (q (q (w 0x179c83840df9676 0x37c4a185af0bc2 0xb1c23040df9676 0x16be54d86d28393) (w 0x33aa3c3ce111201 0xfbc0f24861837e 0x21720f2c321065a 0x2152190c6d31312)) (q (w 0x37c4a78575163e 0x118c210905881bf 0x2d4a196cd8508c2 0x1b7c38b8fa5060a) (w 0x3b6460b8aba8dbf 0x37e06f88558aea 0x1b7a445c5491cb9 0xbbc5da49478e3e)))) (q (q (q (w 0x293e20f8ee49313 0x2a6e49983b51175 0xa8c32884e51c31 0x1d2214ec623053a) (w 0xb448e044e58226 0x1d2615283c5878a 0x2342579c65d0da5 0x22ea59dc8af0222)) (q (w 0x44d788db119a 0x109420e9062919b 0x2d9e098834b030a 0x28c44c28b7720c5) (w 0x386a5d8c7df1412 0x149260ac4c70a72 0x4052059c49b0166 0x1d3260bc13f028a))) (q (q (w 0x31f2618c13f028a 0x1d9c4104c458976 0x188c622906b188f 0x15fe2bf8b3098a7) (w 0xcf41b1837f0ea9 0x30cc182838c86ff 0x215c263430584f2 0xe3429d81750032)) (q (w 0x1ba400a86510c9e 0xcf42bc86c7079e 0x4941bf4b318c46 0x1b1c1be83cb1662) (w 0xdfe19e86230af2 0xb741e5c12506cd 0x9e416082510c5a 0x2cc61bf833d0c46))))) (q (q (q (q (w 0xe24160835d20f9 0xdfc19e80fb060a 0xd9a619c6231662 0xb76128862d05ba) (w 0xb0418281011c59 0x2cc43288c3305ba 0xcf4311801506fe 0x463453e801685bb)) (q (w 0xe341e786c70aee 0xcf432584c700c2 0x188c6d98e9f0582 0x23d441043058d26) (w 0x12021bfc27d04a6 0xdfa1e7c62f17f6 0xf3c33986a70eae 0xb74182865104fa))) (q (q (w 0xf3c6c1862b0c46 0x188c182865104fa 0x94c1e7430585ba 0x193c326827d0906) (w 0x23d21bfc2dd0c46 0x19cc3538c530eae 0x311483584930c56 0xb74311837f060a)) (q (w 0x5ec4e28604860b 0x341428385011faa 0x41ac25b84931b1a 0xc1416e8623188a) (w 0x197411d866686ff 0x95c03f87571332 0x306c326884f0d4e 0x120c4068c6b0c56)))) (q (q (q (w 0x9341298d831016 0xc1416e83cf047a 0x2bca11dc37f0c46 0xb7603f865d1e3e) (w 0x8ec1bfc4c318f9 0x24ca11dc623060a 0xf3e00083058d92 0x101e128840706cd)) (q (w 0xf32325c3cf124d 0x94467d43cd84a2 0x2dd2326c43106a2 0x194619e8bc31966) (w 0x18aa333c6cd13c5 0x3dc470c480da31a 0x23d6311918d101a 0xe341c5833d077d))) (q (q (w 0x47c0978500877f 0x2b361a18acc938b 0x2cca265c1250995 0x328c8824b31862a) (w 0x1fbe24987ee96eb 0x1d32619c1110325 0x44e2622ccdf122e 0x15c42564c5382ca)) (q (w 0x31661128ce4895b 0x184430985b51d71 0xbac1ba4c5f9fb6 0xe5c7db42eb86e6) (w 0x1c2c179870698cb 0x80e0dd820285e7 0x277a633c72d23c1 0x17d407049df82de)))))) (q (q (q (q (q (w 0x132e09884ca81c3 0x46da5e3c21d178d 0x4e417c4c758432 0x26462bd899085f3) (w 0x1932303c5f90c0d 0x1cdc88a464d886e 0x31f639b8fac98ef 0x2a9a641c1352071)) (q (w 0x196c14b4aa7897a 0x2c0e1e28b02852f 0x2e7a64bc6651b59 0x1cdc1f84b9f8416) (w 0x1c463a0871087e3 0x2af254cc4a11531 0x88c0f24abd8cb6 0x2f2618a8bc883cb))) (q (q (w 0x207a651cca90e01 0x10ac1e4481f8a1e 0x2a7e0a58a9e8793 0x274a0b8c47d02e1) (w 0x2572654c9af0cae 0x2fba658c9570cae 0x1b9486a44918922 0x111464d4bef8e56)) (q (w 0x32f61f38e5a9967 0x1aec5c582f70c9d 0x233c32b88d49717 0x26bc32e8932997f) (w 0x255c11d893e998b 0x13e42eb836c9997 0xadc2254ccd9096 0x2bd63958af48897)))) (q (q (q (w 0x1492466c8cd13c5 0x39fa33ec0bb0cfa 0x1b344e94ccf829e 0x58c0b6885099a7) (w 0x5c260864690a3 0x3d6a323c62314fa 0x3f947c74ce58bd2 0x17ac30d4ceb883e)) (q (w 0x10946dd891499ff 0x345600089329a27 0x103e26f840f09b9 0x3cfc87b83d120f5) (w 0x17c410a872b0402 0x1b94248907a87a3 0x17142e581549a6b 0x3516365894c9a7b))) (q (q (w 0x103a3acc07f0eb1 0xe54328447b88f6 0x1a3e34786d49a93 0x208451c825316fd) (w 0x1646a2849315ae 0x24f67a289e3127a 0x124c47b856109cd 0x2a4c153493d927a)) (q (w 0x353e353871a9527 0x170c2e689e70e2e 0x280c1b985930826 0x1b4c42e88530fb2) (w 0x9347a58b2f0d76 0x25347e8825d1266 0x2a4a6aac9c90d96 0x20161d1824d100a))))) (q (q (q (q (w 0x2a4e365824d1299 0x25326accfa321b9 0x8440d6494d84a6 0xda41eb8809112e) (w 0x21743f48933129a 0x2022096c12d0696 0x24462b889707ae 0x21743f48933025a)) (q (w 0x25363608e2a825b 0x1dec3c288332079 0x4f40a7909a98af 0x357e12782ae9ab7) (w 0x38aa6b0c6bb1d3d 0x2644ec44c7898e 0x1c943488baa8133 0x1b942fb871693b3))) (q (q (w 0x5860b090608bef 0x26725d5c6c51491 0xc724cecfaf0752 0xd043aa8ab11786) (w 0x1a544e94d658af2 0xc244b28ca5140e 0x234029838b135e 0x23647d85cf00ae)) (q (w 0x2344108b4d014d 0x1a0c613846b08ca 0x31744e4893306c6 0x69c10982290352) (w 0x278a046c99d1756 0x27bc636446b8db6 0x3f8c2c988170ffe 0x11ac75589af198a)))) (q (q (q (w 0x272444b88fb0b9e 0x24cc11682290426 0x164e046813d133a 0x7ac6568c35190d) (w 0x164c74a808d0b1a 0x23ec73d8ef493df 0x164c04681ad13de 0x5860b089648b27)) (q (w 0x6b474a8e7b190d 0x20242ab83d493df 0x3f8c3f4876f062a 0x1b4c042885d112e) (w 0x35944998cc51042 0x25ec03388db133a 0xf546998d3c8aaf 0x266c4ed8fe30c26))) (q (q (w 0x216c53a8801135e 0x19b2503ccc50da6 0xf5c0dc88fb16ce 0x20842bc8aaf0eaa) (w 0x19c6628a07010a 0x155e2ab81cb12f6 0x155e2ab860321b9 0x1d5604880851041)) (q (w 0x254410876704a9 0x124c04487ef2372 0x24cc32c89d3198a 0x124c5598e9a8113) (w 0x124c04484f0812b 0x2c4a044ccc50ade 0x20842bb8a078076 0x13b42ac84bb20f6))))))) (q (q (q (q (q (q (w 0x46e45a6809909e2 0x46e2557c4910926 0x156483d8577140e 0x34d438a4a078922) (w 0x1dec2098de713ce 0x8ec4b2912909ea 0x1ab44e48a0704aa 0x46e42b685590d52)) (q (w 0x1e42498ea70fde 0x2abc45d8089112e 0x3314499865913a6 0xd0c3748cd08113) (w 0x36cc78382c120f6 0xd0e24887ef0c46 0x22447b8ef720f5 0x274c66284930922))) (q (q (w 0x2b2a044c9330cb2 0x12dc3118d8d0686 0x274c04489bd096f 0x2264998cc50cb2) (w 0x95c275806714dd 0x41ea275d10b0ab2 0x22ec0a784eb11ee 0x124c5578491047a)) (q (w 0x259425b89bd2372 0x12de04489330686 0x124483d80951a89 0x25625b84b30976) (w 0x2082259cc2719f5 0x1b4a25bc16d02c6 0x278c056c089015a 0x3bd447d86db0977)))) (q (q (q (w 0x72c25b89bd133a 0xeb425d44eb82c2 0x12dc4de899d09d6 0x72c0b08ef511f6) (w 0x6940428c868977 0x2ec477288970456 0x36241a58933083a 0x13ae1d2897b030a)) (q (w 0x104c20f83d113cd 0x694094875487a3 0x3b922b6c131042a 0x15b444b8fef0fc6) (w 0x25ec0c28d8907a2 0xea40448933074a 0x1c621e8c3ad13c6 0x104c20f89e70d22))) (q (q (w 0xc5481489d31dca 0x25ec0c28d8900fa 0x1ec43f48933074a 0x2244d786d310ba) (w 0x15b61d483ad13c6 0x15c457a8e0313cd 0x21743ec856d112e 0x25ec1e8813d0da6)) (q (w 0x2240c28d89074a 0xf461d689e30752 0x47da2b6cc111de9 0xf4609883d1042a) (w 0x2bda354c5771491 0x107422c46ad8262 0x8ac4b288fb112e 0x27bc67481ff135e))))) (q (q (q (q (w 0xf5c24989330112 0x26744bd823d1b06 0xd42c98c390366 0x1ab483d8f4513c6) (w 0x4c42c581290d52 0x20d44de8a490d8a 0x4c425d84ea88b3 0xe944bd8835137a)) (q (w 0x11641e888fb0752 0x279c56f89d28977 0x31e429f8b89119a 0x157406786191f9a) (w 0x2ec477288970eaa 0x321c25d88db0442 0x1ab483d81310696 0x292436081290d52))) (q (q (w 0x24cc1c98835137a 0x23ec20e8f450752 0x25ec0c28d8907a2 0x12744e48459074a) (w 0x381a067c1310b16 0x35640d643d184ba 0x19b222cc1310752 0x27fc2c944bb883a)) (q (w 0x278c04484bb12f6 0x26f465688fb0db6 0xf5c25b81611dea 0x3a540d68e791cf6) (w 0x13ae22c8131034e 0x2b42aec8351379 0x11640c28d890d5b 0xeb44f183a512f6)))) (q (q (q (w 0x4c42b6471589d6 0x5522b6c71511f6 0x34cc29685a7039e 0x184c26f861501ca) (w 0x225c7f183151012 0x6940338a270eaa 0x1dbc4008a750ada 0x2bcc42e885b0fd2)) (q (w 0x4c44cd89db135e 0x33c1d2897b1266 0x13ac1d689e30112 0x4c48fb40e588b2) (w 0x3e144de41cf81ca 0x3940e788fb015a 0xe941d6897b13c6 0x61422c84eb1b12))) (q (q (w 0x1d9c04c40e58262 0x278a04cc1310352 0xe941d6897b0d5a 0x2ac43aa41cf91f6) (w 0x3b9422e889707ae 0x1f7c897855c88b3 0x24cc47d841d08b2 0x116609881cf0352)) (q (w 0x39410f808d0ab9 0x11644bd408d8262 0x6a20e7c1cf011a 0x4c41d48fa321ba) (w 0x3624046865088b3 0x61422c81cf12ca 0x401c0b0408d8262 0x3b6a0b0c08d12ca)))))) (q (q (q (q (q (w 0x1174635816d07ae 0x4c40568e25137a 0x11ac4bd841d027a 0x394046819911f6) (w 0x127425b40ad82c2 0x164c4de81cf98d6 0x66409880ad1602 0x2b6072808d032e)) (q (w 0x184c2c584931fc5 0x267410e912f1052 0x4c40e789bd0b9e 0x3ebc4bd80e5011a) (w 0x58447d80cf015a 0x38c3b5901a811b 0x1fa43b78ee51fda 0x301430984a71066))) (q (q (w 0x2b603e8a99062a 0x3f8c05685cd1775 0x25ec46d89db135e 0x33c78a900b112e) (w 0x3bd409e821103d6 0x2674499816712ca 0x8240988169137a 0x2b6072808d0426)) (q (w 0x278c044812d0da5 0x66477a899d015a 0x84c4bd82090262 0x155a056c0e5011a) (w 0x84c4bd8af3025a 0x234104899d1266 0x26bc09881a901ca 0x26606780ad0132)))) (q (q (q (w 0x4c40d880331f65 0x26604c846a8067 0x184c2d385bb146d 0x1b4c42d8a7507aa) (w 0x152c0a88aaa815b 0x3fb420d80ad0a9e 0x216c3f48a751dca 0x1b4c1f283db10ba)) (q (w 0xeb44f180891b36 0x33c4cd89db0132 0x2674499831511b6 0x84c4bd82090262) (w 0x3940468211112e 0x2645ba89648133 0x2aec4de408d811a 0x3b92046c131011a))) (q (q (w 0x84462940998fd2 0x33e19e8388815b 0x3642071c4990799 0x3fb43a88c910282) (w 0x21743c28cdf0fd2 0x1c418b40e58da6 0x1d4464887c11be2 0x2dac1e490a50e9e)) (q (w 0x52c0a087e90fb2 0x16bc42e83db07ca 0x2cba027c6d3009e 0x39402740719526) (w 0xdac00285af0296 0x3967948610809f 0x64a096c07f13e5 0xbca0a8c18d22a6))))) (q (q (q (q (w 0x97476441618b9a 0x6661ee8730832f 0x296a0d8c49b0b15 0x109461641cf8662) (w 0x12e404f8a8685e7 0x21dc3f48a4e862f 0x26604c883287ab 0x2e1c22ccb45129d)) (q (w 0x3d144a180df1282 0x3adc3538ea688d7 0x122436a846b196e 0x3d144a180df1282) (w 0x4d4532446b899e 0x16f42c1858b118a 0x2cb4143848908d6 0x41c2235cf451286))) (q (q (w 0x220c29985651fd6 0x19c03c84f109da 0x160c5308b7e894f 0x11ac49f828709d7) (w 0x241422c446b8912 0x1b445d98939126e 0x37c4a08f451286 0x11ac48d852d913e)) (q (w 0x1f9c53a903c88d7 0x9043e7454b8fbe 0x253c5a489408483 0x3d144a180df168a) (w 0x32dc24984ea8a9f 0x1c1c3428eb70a9e 0x2d144a785cd1462 0x25047a289430a5a)))) (q (q (q (w 0x1a4c75b44eb81be 0x5c14b89450a9f 0x126442f8577127e 0x748c985850926) (w 0x41c6c088c50b16 0x245c0c881931886 0x13ac3bd87fb1052 0x253c2e6846b1276)) (q (w 0x2cb4296891b168a 0x37c4a08f451286 0x24fc24984a688d7 0x14b448d846b00fe) (w 0x124c41783ae88d7 0x43221d7c46b1146 0x3dfa253c3e90b7a 0xebc49f43d587aa))) (q (q (w 0x21ec57e81a4875f 0x264c1ea8a91128a 0x250c5a2894f1ece 0x25045d989391e8a) (w 0x1b444518a5f01be 0x13ae1d7846b162a 0x15e42c381a11d6d 0x220c048808510be)) (q (w 0x264c1ea894511c6 0x24e47a289431ece 0xed406f89411766 0x2c541d086d114be) (w 0x11ac451819f0336 0x1b6c1d784eb08b2 0x173c52c83328337 0x68620f845c833f))))))))) (q (q (q (q (q (q (q (q (w 0x11ac45185090335 0x66e5968f451286 0xebe2a484a116a1 0x301a22cc5c514e1) (w 0x459c38d446b816a 0x14262de861489d7 0x3092296c5490c25 0x183426c4245848a)) (q (w 0x252c06f8be88aaf 0xba432240df8336 0x95c275419b85c6 0x13ae31f86430d0a) (w 0x165c255c0210955 0x5246f584aa8abb 0x42fa255c5cf13f6 0x26c6af45658e6e))) (q (q (w 0x15b60a485968137 0x148a2c3c41b0e9d 0x15c14242df85be 0x164e29e8c1e8a47) (w 0x3354077851d0181 0xd441fc83c50606 0xff46b181b28183 0x27d2181c3a50e6e)) (q (w 0x2bba28ed00713be 0xb1c29545978e6a 0x336c2148fdb0c26 0x29d448a87eb1a52) (w 0x214c42d87e91462 0xb1e2128e3110ba 0x21fa214c5ed1879 0x37a295c0df074a)))) (q (q (q (w 0xff406f45a786a2 0x191636680de8b5f 0x363a0cbc41f032d 0xe8c1a8884d1562) (w 0x274c13a826f0d5b 0x201412b8bdd094a 0x404688bb029e 0x2dec092848684eb)) (q (w 0x9d44d780710136 0xe8c000831b04da 0x15c5704071900a 0x201400080710d5a) (w 0x9ac13886ac80e3 0x4402807112ca 0x1fc252864880e3 0x23dc2b084e88137))) (q (q (w 0x3f6c41c8f3284eb 0x1e453a861319ea 0x1b4c6f8885b10b2 0x124c13a89c90b9a) (w 0x266c4ed809b135e 0x24cc0448de511b6 0x12cc11e808d1176 0x270c4f38d39020e)) (q (w 0x274c02b806304ae 0xcf466b882104fa 0x26e1c783511562 0x259447d90f11291) (w 0x279c04d880704eb 0x335c08388211386 0xe3c1a88ab11a72 0x23445d8965067a))))) (q (q (q (q (w 0x9d42ee8c4e8137 0xe2c4f3813d0d06 0x259419e838f18aa 0x380403384d084eb) (w 0x1ec450182911f4e 0x121e369885d10a6 0x8f424381871ae5 0x380458989ae890f)) (q (w 0x356c36988531406 0x1a0c4108579090e 0x22ec13a82570696 0xcf40838365011a) (w 0x3af2243c965071e 0x9dc24344b3842e 0xcf462589d304ea 0x2244b28437071e))) (q (q (w 0x26ba243c09b1266 0x22ec499807f0ece 0x95c6b944d1811a 0x1346268882089d3) (w 0x1e426884b3112d 0x24cc11e84e900ce 0x9dc044808d1176 0x363a03cc2f705fe)) (q (w 0x1e41b244b3824a 0xe3c19e82770966 0x2b640088c4680f3 0x26bc03c88fb100e) (w 0xd9411e84e900fe 0x9d413b84870966 0x24cc044809b086e 0xcf41c7808d1176)))) (q (q (q (w 0x278a008c58d12ca 0x464b280111816 0x12cc1b2803f1645 0x26f419e817d1a86) (w 0x431c43984b280f3 0x15d403c8c8b0712 0xe3c19e8011137a 0x9441b0401192ca)) (q (w 0x1e621e843306a2 0x1e447d8147141d 0x41c04688bb0826 0x335401b80c080f3) (w 0x2e840c8889700ce 0x309c1fd8413141a 0x23445d814708ca 0xd945e1843311f6))) (q (q (w 0x1e4008893306c6 0x38c00b40798022 0x21a447d84331512 0x41c507813d028e) (w 0x26e209808d1176 0x10cc1a8825106d1 0x3e144d740c1887a 0x51c506819100fe)) (q (w 0x30606088fa81c7 0x23445d809b01c6 0x53c190409b8826 0x23445d809b137a) (w 0x347c060409b8826 0x3284209808d1176 0x1b0c362809b0966 0x44044893300f2)))))) (q (q (q (q (q (w 0xd0458d882080f3 0x35c455e409b8d8a 0x6fc79d918c8183 0x51c7cc89bd11f6) (w 0x274c6b7813d029e 0x16244d786270182 0x1a0c41085790ece 0x8f404688bb06d6)) (q (w 0x44044809b06ca 0x1212060c4b31266 0x124c2c485790d06 0x22ec060807f135e) (w 0x12cc499809b011a 0x26444c680168137 0x51c2168a0e8183 0x161447d810701c7))) (q (q (w 0x33944f38f5b0bd6 0x26c008808d1176 0x29d414041bf8aea 0x216c25c84930f0a) (w 0x465c36989af10ba 0x23445d89c9020e 0x2348cb88ba84eb 0x29d469987868503)) (q (w 0xc86369885b1002 0x200c12e87b11355 0x127c261840f13a6 0x1fcc1908d530b46) (w 0x324466c87530f36 0x276c1a58281021e 0x1fc2ba80431336 0x272413a8f85135e)))) (q (q (q (w 0x22ec0a08147027a 0xcbc2374281811a 0x236c1b1820d067e 0x51c47d82811a9a) (w 0x21e404688bb04ea 0x6fc13a8f85135e 0x22404688bb1266 0x1e604d80790022)) (q (w 0x9a44d7814f1aa9 0x26c04a89d28137 0x2244998269135e 0x24f404ac08d1176) (w 0x26e0088079137a 0x115447d8a410e21 0x35447ec41bf8c16 0x26c4d7807f037e))) (q (q (w 0x26f40448933012a 0x23445d801100f2 0x22669b8d3080f3 0x3d4204ac6231d3d) (w 0x33645fe409b8bde 0x465c42e810f0f0a 0x6fe03f832115e6 0x1942134ca2317f9)) (q (w 0x79484742758726 0x3a141f741e587de 0xfba0eec20b03ba 0x19e42924281887a) (w 0x44d143218ad6 0x11be2fc8cfc86a3 0x37a243c16d1c45 0x2ef45cc44b9957e))))) (q (q (q (q (w 0x13a678a80de89a3 0x2c4c597803b14a9 0x1b344d7403b8926 0x189e6fa8f048ac3) (w 0x1a24130890705e9 0x186a176c42b05da 0x17cc00542f5844e 0x10ae25a84e68017)) (q (w 0x423a25ac6cb01bd 0x7f2273c2831d8e 0x37a2a0c2010a82 0x1541c54649871e) (w 0x350406f470780ae 0x1c6636489ae8e2b 0x37a3a7cde501bd 0x1cdc33d47559bfa))) (q (q (w 0x19cc19186b88cf7 0x1cdc8aa476b8e6e 0x33418447c1896a 0x172427c40cd84ee) (w 0x1c663e087188b93 0x1c64de807100f1 0xcf45568c650d59 0xdac008838f00e2)) (q (w 0x22ea008c0df0d92 0xff463b4079811a 0x4638c80df0022 0x26ca1c7c0011369) (w 0x1b2c00846ad8002 0x1c6659e80de8023 0x20323e0c3ab0c89 0x18b41ae85850aee)))) (q (q (q (w 0x256c1a486a70d26 0x1b6c31187190e76 0x2b2c71147198daa 0x1cbc38c47eb8986) (w 0x2e2435b47198daa 0x22dc6b487bc8fdf 0x28c43f38ccd047e 0x1e0c62b854d159e)) (q (w 0x64c710877d0ef6 0x242a11fc5cd00fe 0x26f2402cd692116 0x41c6c1823f06fe) (w 0x20342bb85852326 0x18d403f91a511b6 0x276c4cd86930d0a 0x26bc11e888913ce))) (q (q (w 0x1a9c315862d0686 0x37c31183490daa 0x22ec44f89330476 0x15fc00c423f86f6) (w 0x8ec322823e8033 0xd0e1bd88ba847f 0x8fe38c8b35047d 0x2cd41a4c64512f5)) (q (w 0x1c64605823f0476 0xdfe1bd88a6847f 0x2cd42bfc6cd0d1d 0x1c6411d80df105f) (w 0x1ca48e6423f847e 0x21366f58c448e33 0x1f45b9834d1005 0xd60958034869b))))))) (q (q (q (q (q (q (w 0x312a42cc3e70f79 0x1fc2cd485f886e 0x175453c8b368b37 0x21e65fe89ae90e7) (w 0x4b243fc6cd1379 0x12f432948838baa 0x1aac277489f8d26 0xdac60d8e2b00ae)) (q (w 0xf2a451c623047e 0x1a9c31643cb8682 0x2944462c6d5116f 0x3ada466ca250c46) (w 0x28fc1a448e38d2a 0x27621a4c8cd14c6 0xd2415f88f78826 0x45b215fc23f119a))) (q (q (w 0x79a47bc23f11ee 0x79e05d81e903ee 0x79c83d85ff1c09 0x7de22389d92112) (w 0x3a842ec8529103d 0x23ec63985cf145a 0x1f5c40c8a7503ee 0xf5c47b84571f3e)) (q (w 0x41c1b58005057e 0xd2436688db13b6 0x2eb4088823f119a 0xbaa0fbc1850696) (w 0x276c3b1879f213e 0xd2c5d682870c6a 0x106c1ba8a03030a 0x1dec5048f9f082a)))) (q (q (q (w 0x1b3411f814f031a 0x1e0c56787e71ea6 0x53c0fb818d0efa 0x118a0fbc349047e) (w 0x21943f386f10596 0xafe1f3877d0f06 0xbae65e8be31ee9 0x37a0ccc4150331)) (q (w 0x233438c81f7147e 0x1f0459a8a9a83ef 0x1b3454d4349850e 0xd261a486da86eb) (w 0x81222bca311f1d 0x3d144584529842e 0x1a7634e8f208e33 0x19123cfc82501bd))) (q (q (w 0x1c6638c87c1904a 0x1c6638c8b350d1d 0x3b6408f84870901 0x23de2ba8abb1d76) (w 0x1b6c59a8c031fbd 0x17542168cee9217 0x242e586890a9237 0x2d0448588c1114d)) (q (w 0x242c45382b31216 0x463407f84809183 0x2aec8ca87eb154e 0x8fc1b585751d76) (w 0x3e5a07fc6230692 0x23fc46647eb97f2 0x8fc45786231112 0x22263e088c10e32))))) (q (q (q (q (w 0x75247fc2111485 0x188c46241d5835e 0x31fa462c7191d6e 0x4c406f490b98c2) (w 0xcfc5d187ea8263 0x37c74f86950582 0x1b343118eb714a6 0x1f0644487190f82)) (q (w 0x15dc76a83570dfd 0x2cd445d43578dc2 0x1c62444c7c10fd7 0x209447a454f8a9e) (w 0x3fc263800f002e 0x22241a4823f06d6 0x41ea07fc6230a9e 0x228c29d8491148e))) (q (q (w 0xd243118eb70daa 0x3fc41287c10e32 0x15dc01d40ff9112 0x3fc4448349104a) (w 0x23fc44b403b8c46 0x264c3f488fb149e 0x355c3558efb10ee 0x2cd44de8933118a)) (q (w 0x107c3e086d5104a 0x22244608b45119a 0x131c38c8eb70d0a 0x3fc28186230076) (w 0x23dc11f836b0692 0x1c7436f403b9112 0xd260a78e4481ff 0x24ca009c0130909)))) (q (q (q (w 0x379c30444c7a11a 0x120c09c8c108a9f 0x253458d46098252 0x182451f823f06d6) (w 0x8fc1b58609130e 0x122094c129147e 0x66454c8ecd208e 0x247c49289331102)) (q (w 0x53c1b58005125a 0x16141ae88b68093 0x182631186db0daa 0x191e349918d0c8d) (w 0x160636285810ded 0x1bde2c5835d1c31 0x325430485770c8d 0x463437b46478252))) (q (q (w 0x191c26085770db6 0x182432746f78252 0x191c03186f70c46 0x131c48f41298252) (w 0x4a609480de8c13 0x2f5a064c7690191 0x4dc06f46478706 0x1c660a388788def)) (q (w 0x39fa009c0170025 0x1a322e2c5c50b6e 0x184238ed0a50296 0x1a2c52e47c19bb2) (w 0x10b45b68a12904b 0x1f6478248898baa 0x2ae475348a390ee 0x3d941db829d0daa)))))) (q (q (q (q (q (w 0x4a41a5823f06d6 0x22de36d803b030a 0x138e27186ab1929 0x120c87683470031) (w 0x22dc271890b09de 0xedc14e911d20fe 0x1b547b284911e0e 0x6141b586230db6)) (q (w 0xec11f81290696 0x2cd42bf81288033 0xd1e3668128853b 0x3122248cf6512d9) (w 0x294c0e288210d4e 0x2cd431191cb1d6e 0xdac7b283b70daa 0x1b6c094834b047e))) (q (q (w 0x13420e2c03b030a 0x712268c20d0e7a 0x3d220e2c1290d9a 0x71414e44e384ae) (w 0x7160948b3510fe 0x7dc20987591265 0x71411f870313b2 0x644d7803b0d1e)) (q (w 0x282c78241f7966a 0x2b9214ec8fb10f2 0x41ea277c5cd0c46 0x10cc0f380b51b46) (w 0x238c1f78ded1622 0x1dec5d088970672 0x236c14e820d09de 0x24cc8a281070222)))) (q (q (q (w 0x240c4bd873d239a 0x1a3c4d781f7119a 0x53c00c8b350252 0xd1c11f803b038a) (w 0xee1d580de8033 0x4a62be81730b39 0x203a0e2c41f12a5 0x161a0f3c17302f2)) (q (w 0x1b3454e41f7882a 0x2c42738384847f 0x5dc75490991782 0x645ad86511786) (w 0x82c6f2833d053b 0xeae0e78e58868f 0xfbe4408bcb2201 0x2ad21fdc3fb01bd))) (q (q (w 0xe9c06f44e78be6 0x9441fc8360874f 0x15f64518d0a89df 0x17e4500853b16a5) (w 0x161c57f86de8b0f 0x1c8c00089270aea 0x161e1828f651262 0x41c54e90cf1141)) (q (w 0x3d9436489308b3b 0x4d424d8b228d4f 0x6e00d80de8937 0x24c2355ccd701bd) (w 0x161e49a8f650b0e 0x192a0b9c1731015 0x3d9449887239eaa 0x203e41a84b48eb3))))) (q (q (q (q (w 0xeaa43cca531985 0x82c491880b0572 0x66c85243ab9826 0x71a0cdc45d08c2) (w 0x7c15e840f1582 0x81c8528283035e 0x66c2098423077e 0x1ecc3df8bb50fda)) (q (w 0x248448f91f119ea 0x140c3688185125a 0x2bb442e87e90a4e 0x216c53a880110a6) (w 0x6be461892b0da6 0xeac0d782171811 0x12fc299853d07de 0x5ec167849f097a))) (q (q (w 0x17ec369885b1002 0x396405441af8aea 0x19cc35a43ab81de 0x175462189330e6e) (w 0x14cc1d5821711c2 0x164c0c284bf0a76 0x1be2293c3390eb2 0x3bc075846d05be)) (q (w 0x151c8b3838b1266 0x1754509891d1886 0x3e00788c30c4e 0x3bc2fa856b0735) (w 0x3c4708217040a 0xe04264805900c2 0x164c1f783390a4e 0x127c4618759124a)))) (q (q (q (w 0x1b4c42d8a751002 0x1f2c6218d14801f 0x216c53a8703124e 0xbbc67b42df8da6) (w 0x247410b8cf101de 0x17547088ebf11c2 0x104c26480591a42 0xb7c8f8800f0a4e)) (q (w 0x1f6449689211186 0xce42c98a7510ba 0x20043ac892507de 0x127c2c386d310b6) (w 0x2262007cf651262 0x2d45c680e700b2 0x22641d540e78b26 0x6f40fe42df8b26))) (q (q (w 0xe6c50988e10866 0x18407785470ad6 0x88c07382df00b2 0x164c1f78339001e) (w 0x127c0c28759124a 0x1b4c42d8a751002 0x3e7b289310b0e 0xc241fe82790775)) (q (w 0x3460688565239e 0x2be415e843d0d2a 0x1a9c4998d7d0672 0x6147dc88e1042e) (w 0x24941f78a7508aa 0x216c400800f0eb2 0x24c424f85870da6 0x10f406842799eca)))))))) (q (q (q (q (q (q (w 0x1a5415e8339042e 0x284c2a3876a81a3 0x35f457c80d111c2 0xfbc53a8455030a) (w 0x161c369885b1002 0x24944998f651262 0x34624f800f0eb2 0x3f3c0b08d7b167d)) (q (w 0x24b449089270f96 0x29d44298a310e06 0xdb20b0c6d310b6 0x183416fc7b51086) (w 0x2e4440543ab8a92 0x5cc0ee43fda36a 0xff40f282810162 0x284c47041738446))) (q (q (w 0xeac26f806702e6 0x16d446181610986 0x9e443e80d10b7a 0x18d43ac892507de) (w 0x28c44008a75001e 0x24c4369885310b6 0x24b44908f650b0e 0x1754163400f893e)) (q (w 0x58655984b481a3 0x130c00c89310b0a 0x155c2c841738aea 0x37c09b858b0912) (w 0x34542de88c30d96 0x214c5018173124e 0x24c4369885b1002 0x4620b9c49f0032)))) (q (q (q (w 0xbbc26e81930056 0x46668890030ee6 0x130c6768ad31015 0x248409b8119124e) (w 0x280c42e8785125a 0x18542a6861110a6 0x20040e58a7502e6 0x6449886d310b6)) (q (w 0x24c436580df093e 0x2b0426e41198032 0x2c8c70884891b06 0x131c696898f126a) (w 0x127c496892107ae 0x130c2a686111002 0x29d40b986150232 0x6449886d310b6))) (q (q (w 0x4660c2800f123e 0x24cc4c7823b0819 0x58408c866d0d92 0x238426186cb01be) (w 0x3c48f80191262 0x46600c89310c96 0x24d43488d3b0609 0x18442e181191f72)) (q (w 0x1b4c42d8a7502e6 0x139a08cc0191262 0x58651e89471506 0x127c4fd8927060a) (w 0x34449a88531406 0x24b4007891f0da6 0x1c140cd41739242 0x7768f887bf0bbe))))) (q (q (q (q (w 0x15d40ee87db1185 0x352c06f8d15124e 0x24b449086cb0c7e 0x2bb442e87e9093e) (w 0x1b4c42d8a7510a6 0x263c49a85c7123e 0x46449586cb01be 0x24cc0b988e1001e)) (q (w 0xe020eecd15124e 0x103409e83bf035e 0x66c6c889350826 0x16dc3df855302c2) (w 0x127c0c2892d1242 0x46449586d1099e 0x214c576885d0fd2 0x249c499817311c2))) (q (q (w 0x15243088fdb1a2a 0x216c53a81dd0c26 0x1d4007891f0da6 0x14e410141af80da) (w 0x2dc2308ab50826 0x3bc074830b039e 0x6bc461820b19ce 0x133c08c859300ce)) (q (w 0x20041f7885d0fd2 0x24cc0b988e1093e 0x184c2a38d15124e 0x1b4c42d8a7503ba) (w 0x64a007c00f123e 0x249c00784dd1b2e 0x21743c2849f1a2a 0x1b24369885b1002)))) (q (q (q (w 0x4dc3048dd2801f 0x1bb40a381c501be 0x46622a842d020e 0x4640b9c23f1141) (w 0x6be68080de8233 0x46608c86a7123d 0x1bb430483e30ded 0x51c6e941dd923e)) (q (w 0x77448f841d020e 0x4660b981190b0e 0x2e00588691569 0x38220b9c5670c81) (w 0x2f4420641e58bfa 0x5e42de8cef0826 0x170c09b8ead1186 0x13ec2ba90230b0a))) (q (q (w 0x37c5a289350032 0x202a101cf65123e 0x123c7138d2315ae 0x80e06f82030aea) (w 0x13ec305860510a9 0x1d941018b4509fe 0xe5454042039266 0x238448e813d0f96)) (q (w 0x440c867818d1886 0x1f8c3f3877f14ea 0x172c6214223924e 0x1e1415f8aab1066) (w 0x53c20a859d0b8a 0x104c1728777123a 0x16f4111845d08c6 0x4dc75688a11186)))))) (q (q (q (q (q (w 0x248408381dd153a 0x249c7b2891f125a 0x3c6c5df427981be 0x24d4470843f00ce) (w 0x24840a7875d008a 0x247c06f80191256 0x24d2140c8c31eca 0x23841eb89151bf6)) (q (w 0xe5419e834706c6 0x220405b8281123a 0x2a5449284a51cd2 0x310c30988c30a8e) (w 0x9e406f80191256 0x3d9448f81850a16 0x352448e4281924e 0xb1e7b2813d029e))) (q (q (w 0x1e145018deb0ab9 0x24b414088331052 0x142c13c82c71d9a 0x249c00c892b01be) (w 0xa046fd87ca8503 0x122172c2031266 0x338c16180bb17e2 0x142c3928eef1c16)) (q (w 0x2a547b28203124e 0x173c47087cb0b86 0xb941ca891d0502 0x37c499850b04f2) (w 0x326a05dc203124e 0x104c83b87250586 0x247405d860908ba 0x172c3df82e5072a)))) (q (q (q (w 0x3b3414085c30f96 0x247c4968921058e 0x9e406f89271eca 0x2ee499850b0406) (w 0x2284140ca5f0db5 0x2ee36880bb05cb 0x2622172c6d105c9 0x2a544928a991a2e)) (q (w 0xb941638ecd0322 0x1f7c3f18a030efe 0x248406f82790176 0x249c2858933125a) (w 0x2ee00c892b0406 0x14b2101c5b508b1 0x1b3405d42e58b96 0x8fc49940bb9266))) (q (q (w 0x17d468988e0847f 0x2c6443485c3156a 0xc162ba8f65123e 0x3ab448e81c501bd) (w 0x1d84470817902f6 0x77448f8305027a 0x3ab432241c59eca 0xd1e2fe8f5f060b)) (q (w 0x46448e817d0609 0x71449a834711c2 0x24d400589330176 0x2ec4998575038a) (w 0x41c8d089268017 0x104c39285f68233 0x247c06f822308ba 0x111c4618f6503ba))))) (q (q (q (w 0x1b34083811911c2 0x81c0ec8204838b 0x71c39283d283b3 0x88c22e8413040e) (w 0x3ab409288c301b2 0x17fc36680df026e 0x46447081c5156a 0x3d9408381dd123e)) (q (w 0x1854289827881b3 0x7742de86cd03ae 0x1df43c78f65020e 0x4dc46187851066) (w 0x1a8208cc6cd01be 0x37c13c8bd10b72 0x247449a87cb0d9a 0x63409e814f01b2))) (q (q (w 0x2c08389270232 0x2ec499823f1142 0xcf45e18cb28017 0x125206cc725072a) (w 0x3c5208cc5030be6 0x2c55d41378e4a 0x75e2fd8ab4838b 0xa020eec34101bd)) (q (w 0x17fc47042238da2 0x24743ae8045126a 0x2ad42de86db072a 0x24842c285771cfe) (w 0x644958f65123e 0x88c45082c70b86 0x2ec49986cd01be 0x8fe0e289270016))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,141304223694912),(2,1491011),(3,32038674262801896899411984),(4,129757540163717),(5,9298280501825806016552),(6,51509329287318229683830175380585627652),(7,492750914984585657365360345113),(8,106115153993800),(9,981900731069595794),(11,119860593524871),(12,2040039),(13,63475837256996001871011892),(15,15975150599754777567237),(16,153933305790469),(17,119997989129282645867962438),(18,84634842762101855451463685),(20,42207532655818064186526380050776989832),(23,515044718053547161499015979150),(25,828761847507263621),(26,123707407442073),(29,136901614182452),(30,7181353014),(32,59243416400319521383055493),(34,1967609153070722035388248335024153),(36,2810166152813274966811716607753178114366439449),(37,1261048030455603207),(39,314473343895708086082403016729),(40,129659876868988179732037639),(52,29233154995240032919045565305617155745198672855044),(55,89464347903039054343880711),(56,76170222711481080994562169),(60,138550612819992),(64,548888),(65,9334863232799689334808),(68,51510160965147787008143367013698682896),(70,138550613057660),(74,15503630509),(76,1589806406750773265),(77,9445746389465640984721),(80,15168315597),(81,5192923323297210287020669779755153),(85,900812294652559497),(86,6789117975588439728263),(89,1062963875027230853),(92,1860034479557697561),(93,9298280522168046198824),(96,1013428127752880263),(98,389300641935207681905832873525591345864708),(100,14462598659850004193286),(102,71938096854073946101915783),(103,828762948898177174),(104,113945944449108413187104799),(108,9408960995957159665812),(111,1474612),(112,120410952949913),(113,571987391326396436),(114,12987651859855224610908),(115,569512871704852527901645709457),(123,28412155085388391460806675),(126,8486403099393105141824),(127,140204713124062),(129,11990775497364351410180),(130,968374535534575763),(139,1033125766064871907334),(140,1148544363515273416),(147,55616491349508640773226512),(148,122060220391571),(150,29319919527911915526496276),(152,10268876852),(155,140204444131481),(168,123622995624126564679229460),(170,307041169708493860410606764060),(173,8781690634858846077128),(174,212945636025492529259076435972),(176,1148557007630172200),(184,693272718940605442248134565896),(185,139103322226893),(192,1040455223410835663),(199,3800452665380647936007),(202,1859780),(203,38387453524891682856165417),(204,562985691509088278),(205,67133275682090024393903869849162465309),(207,3579082729298824781846),(208,1441221704109490231),(215,14429691956),(216,13758529669),(217,846777897163571353),(223,172883549119465925126365042250046454865945),(225,1445703313504264223),(226,9298280527665604337704),(228,1441187619047710765),(230,9371981927318366920809),(231,12483698833),(234,10478448742390829391884),(235,67405658192317795200655400),(236,67102393467518591308046478),(238,12013690932),(240,623979814880775734392358338700),(242,1153061706769203359),(243,7932964730244871258176),(251,14352044306644888641580),(255,8301967165713808564359),(257,563003285842878534),(273,136899465740328),(282,1139516821416157343),(284,1400689310483095607),(285,15503646901),(287,9298280532063650848808),(288,37782769078483210838540293),(290,49187358565168813515078392299078606852),(300,21103644591356310488466182758950354988),(306,886453928013460628651850924038),(307,10847144907794660253702),(308,3468379739159903019030),(314,7084373982552347820180),(324,168797668231353639991157475904853425307652),(325,124809469681817),(327,76473081310633502633525393),(331,99135717629532080812924953),(332,810733705035423879),(333,17114652807),(334,1526515234010159553029607512358312015853397677407957295144),(335,11364347410011065327636),(345,16711688373),(346,307041168527758110209454997532),(349,4685968447312595968073),(351,1265580220942393389),(352,12483674284),(355,616548849656229528212619862039),(358,968340445237420057),(359,8191322758108935544991),(361,9445872482560505217184),(362,8338811121962176454804),(364,14093884489946221633567),(366,4464440867097980248089),(367,7748194937405214367504232478244930),(370,1585320400987480137),(373,37781625380350639772712977),(374,1052357243690982083009507156015),(375,14647043593583743614985),(377,572010485164548127),(378,1153045214564720797),(380,12349513861),(381,9445881521095975510191),(385,139101174407321),(387,72241213829253783685759111),(395,64987179291706597158600849),(398,9298023808193461977243),(400,1139523418821107852),(401,16980123825),(403,8486403077402872586264),(404,9150661540731674001528),(406,53171655395067583412431608611286155295),(407,12953534641),(409,1585320401323089951),(417,1135044007576961048),(420,963857185367072791),(422,17281931519695260432695030251784413201),(424,1139528366891671624),(425,3579091739246523285552),(426,29319845655362830996938769),(427,9335115477817383887013),(429,1585320401322975249),(431,1010196854899879905402200621122),(438,14094960859603549274190),(439,31132238211059700178690070),(442,9298280511165211934744),(444,31133049917342388060495894),(445,16711606425),(446,124258908332187),(447,1121501872612966424),(448,1035941177416278183),(449,999917328870719511),(455,1139537163924217958),(460,139103321989303),(461,8486484173537817460935),(467,136902151184436),(471,31435650401716857226207240),(473,77682782190751096734187673),(481,2150098845719558013830939430526982),(482,12819341489),(483,9372085527155850346583),(484,1396185707164606511),(485,103366241058963),(486,1017926228882399405),(487,92367097618472),(488,3837386676580274069545),(490,38386973832963681350393873),(501,1139532766213562525),(504,9335115465172194959549),(507,139100905914525),(509,106115556941876),(511,1148536115432775837),(512,999917324575228036),(515,1139510223473844372),(518,9371765736939972976680),(519,99143871166973854233985028),(531,1720444884026351671),(532,1153061707440578720),(533,936862535437025415),(535,1040439827965878409),(536,106115691372716),(537,106115691282591),(538,140200686117036),(541,10330568524685056909337),(543,3468379737509561810952),(546,140200551833772),(547,140202430685341),(549,1135012671898640540),(551,1148555357825917087),(552,9372022455321329352886),(555,1860056472474886199),(563,9445795929614452318384),(565,7674624745370176069774),(567,9408956492909435781240),(569,77378373745327715944538272),(570,968375087236694163),(572,107761938514052),(573,6652887863591398307536650763288580),(575,114362699776135),(576,108311694327940),(577,109411205955716),(578,116008275722372),(579,1040449725516685447),(582,178125984538628),(584,136902620020800),(589,118211258589317),(595,4612122911576070422557),(597,56830176156968597781785874137180528665),(598,1153045214564425873),(599,7010587004609718640775),(600,14429659269),(601,1135006621899997308),(603,9298127371192272715900),(604,77078282130749906077515828),(605,4464580475937112907807),(610,1035945575865450695),(613,99515802632216),(614,140202833797270),(616,1121502422436667549),(618,99135754459968181027012613),(624,99135754491495030840434713),(625,140203236311079),(626,14499438108649850052614),(628,140754199715892),(629,7261734054629727131314445500604486),(631,869295895300423853),(634,71939609054679745840750600),(635,16980385961),(636,15053020595190753755202),(638,112709740839044),(640,113809252466820),(642,154487222747158),(643,120406322233476),(644,1585335794821365789),(646,123709756727446),(654,7010591510958527684694),(655,1139514613868953628),(657,1035927981531652233),(660,67102504287595721525436558),(661,1148524018590228532),(662,1585320401457242185),(663,14130701413602044862537),(672,7637807818416556556438),(673,591805161882311353947127013526),(677,176480139878479),(679,4685909894469454848025),(682,262472305868950137102397882384),(688,138551887462453),(692,9150598490336890331256),(694,12617996332615759814681),(702,4685968444011242053657),(703,138555175993397),(704,1067469123385524405),(711,15089733919008555704326),(713,126457260597391),(714,1148557008099860637),(715,139104194666704),(717,532377689335602946719101558809),(723,106115557081140),(725,1148544912935469256),(727,139101174472756),(728,8301904127413720400020),(738,436899197472710678),(740,1010191112170186327141122588703),(748,1540281106178498585),(763,1153061707037786271),(769,99517144965267),(771,1153061706769506511),(772,9298023796647515365416),(783,9445746397715199418513),(786,122060220588185),(787,572010482681241625),(803,4503227309703474267309133080502280),(804,106115288719412),(805,117659019452456),(806,106115691372725),(808,7084378487253365866644),(810,1040455772629491847),(816,1148557008301383839),(819,138555109081141),(820,13209309965838314905647),(821,391851652166107144),(822,544992733879058492),(824,200118431744044),(829,16980123821),(830,936861435589664925),(831,69521167673658756234920070),(833,101167217918085),(838,1002816059322052934992117514246),(839,138555176222816),(846,9445881510652964102334),(847,9334836215053907296401),(849,77078171409751417705103480),(850,1144045712428351662),(852,14698324121),(853,846777896961876020),(854,1139533865389334624),(855,515044718533180521813973803150),(871,222109671292980),(876,140754199961753),(879,140754603188446),(885,2398346971949840908296),(889,569514685130579030131716055190),(890,1148544913740849359),(891,10537312308),(893,15101321431),(899,855785096552194183),(903,14631452878),(904,8301904129064598503583),(906,1148539963723669556),(908,693322591705704781658452123673),(910,3122248619648405979245350634697130091508588562),(912,9334867719357222166601),(913,110512193871912),(915,17114800353),(920,292768064666525718),(927,136904298733752),(930,1751936540138848260),(931,11437553313091718209561),(932,57733181584613656612864136),(933,1337638912679927846),(934,1787965337157812228),(935,106115154288692),(936,1823994134176776196),(937,1842008532686258180),(938,9445872513896452309044),(939,140754199961781),(941,31435871731111196889497625),(942,38387195238940657437827097),(943,3547445),(944,572010483352567839),(945,1769972931565568044),(946,138549739823144),(947,13490364563),(950,3481873),(951,3547409),(952,1012738319093439244299231444996),(954,19949194611137382822494212),(956,1139528366354800704),(959,3449113),(961,3514649),(962,3547417),(963,8032705751221024314995693410861085),(964,3318043),(965,3350811),(967,3416349),(969,3547421),(970,4685896367174139985942),(971,3547423),(974,3350821),(975,16711360564),(976,7647018130941633363885791708913672),(978,3350823),(981,3449129),(982,3481897),(984,3547433),(985,14352044320389790793794),(987,1783483730447679532),(988,968382234062151812),(989,1819512527466643500),(990,1842030525603495980),(991,14942340130748496445506),(992,4685968444013859799102),(993,89464975092337560468619289),(994,1176501089039917271056484411686916),(997,9371909852130196578344),(998,3449141),(999,37782769078483210838769672),(1000,1148548761762881695),(1001,7342659925882862485639),(1004,3547447),(1005,14094344349),(1006,31133049917337438513209366),(1012,3547457),(1013,136899399221272),(1015,77380034145971125624447158),(1016,3318085),(1018,571992890830938134),(1019,3318109),(1020,13154623641),(1022,3449161),(1023,3481929),(1024,3514697),(1026,122113314269300151913193513),(1027,572004983512440852),(1028,1441187618913329169),(1029,756685010740740136),(1030,129757540466894),(1031,14429659257),(1032,1441187617906696221),(1033,4685909879623765975069),(1034,3449175),(1036,3514711),(1038,4686035998006323879967),(1039,307041169708493862060008423452),(1040,1134987379439861884),(1042,38386973864497126689980463),(1043,9371914350785645805694),(1047,16710893621),(1048,963850593599782998),(1050,14429888665),(1051,3449191),(1052,3481959),(1055,4021867631414518071340),(1058,31435650401709160040374280),(1059,819735405523927094),(1060,5571380628855558709256),(1062,8052963448264860111174443603304473),(1063,684627416702812184),(1064,8265109703064537825376),(1066,1818839),(1067,15168282825),(1068,123617277219031559224901678),(1071,8523265057949247488175),(1072,8080642276071874658451),(1074,3416445),(1075,2213847999418284015624),(1076,118211594543254),(1078,4685968442362645954608),(1079,139654889193525),(1081,4685909887870908629023),(1084,7933032306780410945641),(1085,725163654659670032),(1087,138552827101237),(1089,314466089824141939459288670228),(1092,572010484359159839),(1093,1585320400450560031),(1094,108210962388052655999623236),(1100,1035942826683719814),(1103,127008023109798),(1108,12986944727638283509791),(1109,140754468954281),(1120,16710631448),(1125,2576128492272046993798201755557932),(1131,100617461989529),(1135,16845930644),(1141,711649014467035166),(1152,8032705751221024315005589015511069),(1153,4685909891719199383574),(1154,4685909891719199383577),(1155,13208337187765825708079),(1156,215421213909605466986906886161),(1158,140204712665277),(1159,9408807852129016660127),(1160,13023761630398553096200),(1161,140752589545632),(1162,1441221704109490207),(1163,1261055727171215367),(1164,633900261816947537806106009720),(1165,572010485164466207),(1169,67103315912816914783772817),(1175,12130544221903226470881691335905116169),(1187,17114833118),(1194,1117012568181407864),(1200,22065294554938933353062420),(1204,572008833883758614),(1205,887309742174822532),(1211,4685896380920317272089),(1216,9150409303414520447096),(1218,1396163717603188767),(1224,123709756727431),(1225,69824827285535),(1226,423386198627786759),(1228,1116972980930379896),(1232,140753462108365),(1237,732948758678933967724783665156),(1244,515044718680813029445344657553),(1250,113809722351750),(1255,314468205850118613582657953800),(1262,1022421581300023446),(1264,7895967656007152246870),(1268,1441187618913443871),(1269,140202833338525),(1270,139105000063037),(1272,2892057),(1275,1139537711398584407),(1276,3579060201952221798408),(1277,12618009843414641926169),(1278,869298094323679385),(1281,3383639),(1282,2810185),(1284,3383607),(1286,154485544902678),(1287,279253415144636436),(1288,1720444883153903647),(1290,69521425950599287018160262),(1291,572004986129932319),(1292,950370032562618505),(1293,17181942010),(1294,17181941979),(1295,837758051981418645),(1296,3468379737509561810964),(1298,17047003262),(1299,1212563),(1300,2056340),(1301,140754468831380),(1302,3468379737512246435871),(1303,139654687866976),(1304,3383679),(1305,689133764974657566),(1306,77378373727307269114462368),(1308,115462211281029),(1309,140204713124076),(1310,140204712845519),(1312,9297884160865784561694),(1314,75564874335441879613825181),(1316,14094344345),(1317,9150310206077084893214),(1318,1585335794821341257),(1319,11806488200064608313361),(1321,15503909071),(1323,7121127828872801714200),(1326,4685968444013859700798),(1327,833250051756556328),(1330,950367285595668612),(1331,633901471665090839272347369502),(1332,9445881521097653362847),(1333,9408668240540568117398),(1334,628933990896997336276363714585),(1336,436900847076171846),(1337,9798992004),(1338,3514721),(1339,2892097),(1341,1351813),(1342,15168282820),(1343,14094541001),(1345,17114833101),(1346,123708817023136),(1348,120410952949910),(1349,1400655222267109407),(1350,824258248953725061),(1351,57429843203460139597349006),(1355,122609976516767),(1356,436896997912944662),(1357,9298280511169976664088),(1359,463910897484767239),(1360,1116976830227611700),(1361,17181941948),(1362,1261030437329993745),(1364,14429757573),(1365,262470492037476332793191841836),(1366,7932928714643804070023),(1368,103366442524819),(1369,109413554888838),(1370,981897982156013608),(1371,14429708438),(1373,1761428),(1374,89464311009554755215458329),(1377,7647018130941633363885791709044761),(1378,5866771764703707332743),(1379,6198831172421740118044),(1380,12987079838376689000521),(1382,860288146155643045),(1383,3416373),(1384,9445881522746249633949),(1385,14429618309),(1386,13490364569),(1387,13154820243),(1389,53171269930242354252782666467992838150),(1390,17613609744133712665672854680073576454),(1393,1148544913673683120),(1395,21542936680),(1396,16980582625),(1397,1013396238090027144),(1398,3383655),(1400,123710025162962),(1401,206716306792489),(1402,1148541613997547673),(1403,1679508),(1404,16980123822),(1405,227055460081686),(1409,140751448563901),(1410,170978420703292),(1411,154485075001366),(1412,16711139452),(1413,1445725305683058743),(1414,16711688345),(1415,22065294554938933353062422),(1416,8080520668986331078804),(1417,14094508180),(1418,1121498015665127448),(1419,14094073989),(1420,14899929238),(1422,138548666081304),(1423,1720525),(1424,1396185707835744294),(1425,14430011540),(1426,292768064666525734),(1427,571992890830938150),(1428,2629929),(1429,345764107516461582118808967110381446242440),(1431,15168250020),(1432,11806479192864413949969),(1433,1441220604597764125),(1434,2072825),(1435,1441221704109391903),(1436,5152323844186031364923433679986828),(1437,7895909108658213396501),(1438,138550679355445),(1441,4611978786491718869030),(1442,2089209),(1443,3137879),(1445,227055460081734),(1446,13490135187),(1447,31435650392705809278091272),(1448,31435650401713008532832264),(1450,140754468438189),(1451,210560637919270),(1452,572008833883758630),(1453,1121496924677243028),(1454,139100905971886),(1455,31435539689723368883929156),(1456,13960290440),(1457,828762948898160788),(1458,1540300898059345990),(1460,3579082721599223398417),(1461,1441221704109449264),(1463,572010484359217183),(1464,572010484359241759),(1466,100617461948569),(1467,1720444882482896927),(1468,188022797295683),(1470,572008834085085222),(1472,194068164886588),(1473,3579091739246523301948),(1474,140753461969069),(1477,9408970011955728621740),(1479,1687700),(1480,846764701547470995),(1481,9187334333254019047577),(1482,257515709381291302889053274120),(1483,140753461944496),(1485,153941761531912),(1486,1040453574142976132),(1487,67102135271649454511538321),(1488,1261030437330010129),(1489,1017933926738911410),(1490,4685936901222000156713),(1491,17614238573113873849913672600012554271),(1492,99139665507500474692583432),(1494,76473081297118850762317849),(1495,31435650392705809278074888),(1498,14610298737421724516418),(1499,2398324448454548594696),(1500,103915996954781),(1501,141303955308668),(1505,828761849185280148),(1506,31435023117833409453539336),(1507,846763051877277829),(1508,2398355975300804952081),(1509,756683907134595081),(1510,4685909891718998056985),(1511,3579082725447514095624),(1513,1148538315932352583),(1514,38385793097212930845515784),(1515,2287643984011888607240),(1516,163279154610184),(1517,6567757048903082606739),(1519,14631420052),(1520,1261038134985170951),(1521,2629913),(1522,11437274089914821238809),(1523,819741999438700567),(1525,127008291610771),(1526,1720341),(1527,140203236532443),(1529,89464347903039054343880729),(1530,16711606453),(1531,1261037035473543173),(1532,127008224428237),(1533,15167946885),(1534,1261048030589820950),(1535,76473819184913246393303190),(1536,141303955308597),(1537,138551350526005),(1538,3579091736498750930966),(1541,16711688375),(1542,1135044007576469557),(1543,7674633752569565028488),(1545,100615985537171),(1546,77078245336349749439611014),(1547,2150098845719631791801134525636612),(1548,16711950520),(1550,123709756727494),(1552,14430027926),(1553,9150553435095270719608),(1554,89464348038143194538647559),(1556,9445881521098324369567),(1557,7342632904285098229892),(1559,314470321470415540720478142508),(1560,14647012049144898576388),(1561,1261037034668236808),(1563,139103322087600),(1565,9445602263833815285919),(1566,1153045214564835488),(1567,1153045214095073440),(1568,1153045214363574432),(1569,1585335794821480477),(1570,983009019209995691254937231378),(1574,4464580488032411901977),(1576,1153045214564393105),(1579,154489907322959),(1580,1148541614937055377),(1581,1035937873579024425),(1583,58488567378209363114513462012817031212),(1585,115461875736729),(1587,140201625657503),(1588,1022418282630906004),(1591,1013416031312847008),(1592,9445602261634590810272),(1594,8301967182756440096913),(1596,17114603727),(1597,828762948898250902),(1598,139101174227101),(1600,38386604799001366425370655),(1601,738676660283441285),(1602,6936718953624775065733),(1603,99516071067780),(1604,572004985794191382),(1605,1148524020133961878),(1606,140203236270257),(1607,77379554359465331444252831),(1608,14942159953224739758086),(1609,139101174472878),(1611,4095636594410358423596),(1612,9187302795410767290516),(1613,1153061707239112876),(1614,9298194926832661831741),(1615,9298059818841827450941),(1617,9445872506201481707701),(1619,138004548583588),(1620,9298194951023394496617),(1621,9445881505701738938527),(1623,136904298733749),(1624,8486403093895547002934),(1625,1153061707239055532),(1626,7121271975400583823510),(1628,139100570427549),(1629,15089828501747556081668),(1630,1441220604597739537),(1631,8486403079601895841820),(1632,140752589668559),(1633,1035937876733272169),(1635,1148557008704381135),(1636,7379517371482253041727),(1637,1040441469917642804),(1639,3579091739247999639577),(1641,138553900974133),(1644,14647012062339038109700),(1645,1720444883154198590),(1646,139104060145843),(1647,1261030437598470149),(1648,1585320401323122719),(1649,9408654724793481027741),(1650,1148541614467727495),(1651,1139531116677685405),(1653,572017630178148407),(1654,968373436358566035),(1655,572010485298987070),(1656,1396149973036507155),(1657,1153060606787821713),(1658,1585336894333083677),(1660,869299739899117598),(1663,1153045214094688415),(1665,108313439338637),(1666,127008492937417),(1667,869298094323531929),(1668,13208337187766832390185),(1670,16980385980),(1671,9150589481488032718968),(1673,572008834085126175),(1675,12618036865012607426579),(1676,1148557008100139198),(1677,869299193969549462),(1678,869283249304879120),(1682,9150553421901131186296),(1683,210015244132399),(1685,532345652543115231215155879944),(1686,614076294861681134167680811156),(1687,10920940888539839766533),(1689,106397573658627413568462856),(1695,14899929111),(1697,9298127387684947132540),(1699,1612345848115683335),(1701,13209454081026391023695),(1702,869298644079050780),(1703,9482775009246549098686),(1705,9298163434072474353694),(1710,14631420108),(1712,16845807789),(1715,210015244607582),(1716,1441221704109383721),(1723,9408974489713611079710),(1724,122406174390860263425384454),(1726,1157564203729944616),(1727,1441221708136063035),(1728,19949194611138482535448580),(1729,108312969494662),(1730,1441220604597854239),(1731,99135754568056224505602065),(1733,14429618245),(1734,127008023060630),(1736,544992731194376212),(1737,4464580466589988847624),(1738,66525352976425),(1740,118210654806173),(1742,7932955736241568268447),(1745,7637744768021773295756),(1746,1040449725315408017),(1747,17114833084),(1748,59847953106111429574983815),(1749,32947139699609123953328172),(1751,14905446628855839596585),(1754,77378373745326616365891759),(1756,31435650401713008532815880),(1759,1148548762098712766),(1760,9150287690829337731133),(1764,1148557008100057269),(1765,238048629997628),(1766,122060220711062),(1767,572008834085142588),(1768,519972560299795235629690440237428496515116),(1771,2398355985746165399560),(1773,1139540459775164573),(1774,227053312335894),(1775,140202632290476),(1776,31435023117832309941911560),(1779,15237582615368918556697),(1782,9445602264933595340945),(1784,544992731194359816),(1785,16980435108),(1788,2089213),(1789,17114800312),(1791,12101951378659562012680),(1793,1396185707835744278),(1798,122408425186410819356295234),(1799,1265545583842869270),(1800,119688342092277903713206338),(1801,238048428613670),(1802,4685936917165254303791),(1803,123709488029855),(1808,29319919473868719998050324),(1815,1720480069539602523),(1819,9445881514500113555601),(1820,7564011834922329342097),(1821,140754603188429),(1822,1153061709118038175),(1824,16980582584),(1825,53198639737299335484866695),(1827,1720444883556900943),(1829,1396151622303997977),(1830,12101960372664677203976),(1833,421967749342159459622661945971799740268548),(1834,1612345848116158543),(1835,12102005474083973177412),(1836,7674638256168252850309),(1843,213312571277356),(1844,1585320401457192977),(1846,828762947890700311),(1847,828750302635163781),(1848,139104932864184),(1849,6198822165229935296552),(1855,436900847076171798),(1856,999917328870596761),(1857,9150296695277598728215),(1862,8486470663288422318214),(1863,828749752879423623),(1865,1315079681783144452),(1866,828750302635262087),(1868,62870636653085369849487496),(1871,15168086189),(1872,1585320400987488287),(1873,15839584420),(1874,55616491367525793297211525),(1875,15839584452),(1877,1646740),(1879,12618036868861838041110),(1880,6004063715513162776193889242218504),(1881,140204712665245),(1885,1761476),(1888,1720521),(1893,118210789040263),(1894,563003285842878486),(1895,8301904129062719357064),(1896,1540278906014588953),(1897,20856405592772658254225414),(1900,1720453),(1903,139104932520089),(1905,1148541614736162970),(1906,1441187619047546897),(1907,1153061706366836926),(1908,12618144960200965808201),(1909,140204712517791),(1911,1153061707238989983),(1912,436899747228540953),(1913,436899747228737567),(1916,1139534415682330769),(1918,16980590817),(1919,140754468610253),(1920,1153045214564720785),(1921,1139534415682314385),(1925,68009715161149554038136982),(1928,846776247090618516),(1929,1153061709118496990),(1931,100617462030484),(1932,8191322758109539254407),(1933,9408654726441876037777),(1937,1153061707440578750),(1938,14430085321),(1940,1144031963700273247),(1943,123709689569486),(1948,1761413),(1951,1153061706232479903),(1952,1697904892972556313),(1954,2040033),(1955,122060220391577),(1959,1253509),(1961,11807303351597028188180),(1962,1761481),(1963,38386973864503722820165663),(1964,14899929286),(1965,122060220809351),(1966,999917328669073543),(1967,14899929223),(1969,3468280650071825137689),(1970,2040001),(1971,314467903397401870129397424169),(1973,8523395679382683246727),(1974,16980394148),(1975,257520848090832965900962177049),(1978,1261048029516054545),(1979,14094147737),(1983,14093884482798926438455),(1984,113812943962248),(1987,138553498476640),(1988,136354475253856),(1989,140754468626620),(1990,14429692057),(1991,1720444884026400823),(1992,7563957791726800871560),(1994,16980385952),(1997,467994533489602041545992814728),(2001,101167217844371),(2004,1794196),(2005,1860056470931382303),(2008,138552827387990),(2009,950360688592978068),(2010,31133418915280303409061913),(2012,1585336894333091871),(2013,1153045214564819104),(2017,633900261816902501809832304760),(2020,11437553330685045162015),(2021,140752589103249),(2026,17114652870),(2027,15235317908),(2028,1261055726500126728),(2029,193520556818509),(2034,210560839303228),(2035,869296445055221784),(2036,1008926177124515936),(2037,1794244),(2038,122113314174702019078856733),(2044,69521425950597087591841926),(2046,864795044384989340),(2051,100617461899397),(2052,292766964819157014),(2054,115461875736709),(2059,130857387704455),(2062,828750302635253896),(2063,1396172513494884393),(2066,1286277),(2067,4685864846374794895368),(2068,89464975227449398050234376),(2069,262474118076930293647676858374),(2072,38387859353261304466300969),(2073,130857387704391),(2079,14905541226988472623148),(2082,7121289988698641997972),(2084,15089914069593136472110),(2085,1860043277261791305),(2086,1445712111543705673),(2087,9150301217023463555192),(2088,936859236700463249),(2090,17114652838),(2092,20771337592410081520240230993746149422),(2093,2535563670948496279326200072478766),(2095,3468379728164115685401),(2098,188570405363750),(2101,124258304303237),(2103,9445804952207943655600),(2107,14905446628856175190060),(2112,828750302635261975),(2114,127008761045158),(2115,16980385956),(2116,140200551743647),(2117,14905446628856040955950),(2121,783720903834050715),(2122,3468379728163981434902),(2123,103366375415977),(2124,105015642783903),(2128,77380661434336727245512800),(2129,1589827299619561545),(2130,14905446628856040898589),(2137,8523224517304988532871),(2139,141302344679488),(2140,17181941966),(2144,8301863596116719902868),(2145,9150409306713055330424),(2147,9371774752393350267028),(2149,428359293447726618612752400430),(2152,9150598493085333971064),(2155,9408956492908697215096),(2156,9150337241971252297848),(2162,9150657026134043983974),(2163,31435023117833409453522952),(2165,9408956494009484279928),(2167,170435509936150),(2168,9297983259302731743356),(2169,9150598490336890814584),(2170,6752310067929776644246),(2171,140752589529248),(2172,8080394567646874599564),(2173,8523220015354763010198),(2174,1265568126448885833),(2179,140204712665279),(2180,1153061709319626942),(2184,837764099362381959),(2192,9150296695277598482455),(2199,1860034479222349855),(2200,1153061706232332447),(2205,1071983720075501775),(2206,1148557005885464733),(2207,633902378470284639525328380024),(2208,139104060399804),(2209,1153045214363123871),(2211,67102135271650004401569934),(2212,9187302795410767290504),(2213,433311053604868139712348897324),(2214,512560070679870683213390626860),(2215,3210026233039891406868),(2219,140754468323485),(2223,38386604798997516188327944),(2224,74959046177398833338679416),(2226,1261048029516038161),(2227,1130507972356915350),(2229,139104060465340),(2235,9150485859658302169097),(2236,9445872507300859060397),(2240,711652309847171095),(2243,423386195406536724),(2244,423386195406520339),(2246,14631420101),(2247,139099496185896),(2248,139098422444056),(2249,1286291),(2250,1851525),(2251,544975689837912084),(2259,3800421132487614603286),(2263,1540300898059345987),(2275,96723437632118461076832287),(2276,139104932602025),(2279,9445872482560639434912),(2281,136349642825752),(2282,9445795937860856701104),(2283,10330568534579856269337),(2290,1153045213558087833),(2292,6641530511650326749316),(2293,140754468380846),(2294,3800421132487614603289),(2295,2150158270771006118245676664365097),(2296,1585320400316342301),(2298,62871669679760696973426833),(2307,15237582618668124790857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543380 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f40228bf51239 0x37c11188a11de2 0x1b347b2891f1242 0x82c14e404591c2) (w 0x24745e58395067a 0x24d43e58977087e 0x24942528f65123e 0x228449380191256)) (q (w 0x1a5c2af8e3684f3 0x36448e42818e4a 0x24cc44082eb0092 0x8fc0058f65123e) (w 0xa040e28927124a 0xb1c13c8447156a 0x1b3406f82231142 0x71449380450176))) (q (q (w 0x16f446185b90016 0x1260058eab1266 0x39ca13ccfa91569 0x297c0d681a70066) (w 0x1c9479f428181be 0x2b1c3668280853b 0xa060e586d103d6 0xa743898d612111)) (q (w 0x39fc3e586970e4a 0x37c16382eb924e 0x9e414088a10eca 0x249c11f80450176) (w 0x124499800b038a 0x2474209873084f3 0x1b9439280d90e2e 0x39fa06ccf65123e)))) (q (q (q (w 0xbac55a80d90f96 0x3664938045058e 0x247c2098b930819 0x24d43e58dcf1eca) (w 0x228409b8f65123e 0x249c02280df01b2 0x12413c86090d9a 0x2ec00581c5047e)) (q (w 0x6c2005cf651266 0x11342fb4045825e 0x2ee00089da8093 0x36625286571899) (w 0x3d4a09bc3a501bd 0x341c06f41b18222 0x8fe20280de838b 0x37a123c24701bd))) (q (q (w 0xd8406f4279875a 0xb1e1b280de8503 0x37a175c36301bd 0xfb406f4305872a) (w 0xd1e1fc80de8683 0x37a1b0c36701bd 0xd2c09d436386d2 0x4ce09980de8277)) (q (w 0x37a090c12101bd 0x49406f411d823a 0x4e609c80de824b 0x37a1aec35d01bd) (w 0xea406f43658746 0x92e12580de86cf 0x37a1b4c39101bd 0xcf406f43918726))))) (q (q (q (q (w 0xcfe19f80de867b 0x37a1c9c3f301bd 0x93406f439587ea 0x94612880de849b) (w 0xeea129c25301bd 0xd2c1db43a38696 0xea61a583b8874b 0x37a12ac34b04a9)) (q (w 0x102406f435986b2 0xeb652480de8757 0x37a1dbcbb901bd 0x1d5c06f43b996b6) (w 0xefe63880de8777 0x37a1e9cc8b01bd 0x2f0c06f43ed98c6 0xfce5ae80de87df))) (q (q (w 0x37a1facc7b01bd 0x1f6c06f43f998d2 0x101667680de87fb 0x37a204ca8d01bd) (w 0x346c06f440d990e 0x11b66e480de88b3 0x37a247cd9901bd 0x1d9c06f44959a5a)) (q (w 0x130e51c80de896b 0x37a263cd4d01bd 0x3c4406f44c995aa 0x139e2d880de89bf) (w 0x299227fc83501bd 0x3c5c06f45038696 0x149e5b180de8a27 0x37a29dc60301bd)))) (q (q (q (w 0x3e8c06f453d9e36 0x155e55980de8aa7 0x37a2aed00d01bd 0xd2c7fe4565a00e) (w 0x16465ff80de8b0f 0x37a2ced0c701bd 0x338c06f45b19fce 0x17fe84b80de8bbf)) (q (w 0x37a301cc6f01bd 0x1a8c06f46099972 0x191683580de8c83 0x2eb2350c9fd01bd) (w 0xd2c1e346a38696 0x20e1a58082878f 0x37a353cca301bd 0x47ac06f40098012))) (q (q (w 0xbe617c80de8df3 0x37a382c71101bd 0xd2c4fb47118e42 0x1d5e1a591e88e43) (w 0x37a3acd04501bd 0x6cc06f442f885e 0x7861a581e08367 0x37a3b2ccaf01bd)) (q (w 0x2ac406f476795ae 0x8ee11d80de8ed7 0x37a326c64d01bd 0x2dd406f46518ca2) (w 0xf361e680de8ee7 0x37a3bbce9f01bd 0x132c06f4407880e 0xa661a582988997)))))) (q (q (q (q (q (w 0x37a1a5c68301bd 0x33c06f46838d52 0x23604680de819f 0x37a354cfb301bd) (w 0x147406f40338066 0x1ed646b80de8a3b 0x37a3e5cbf501bd 0xacc06f407980f2)) (q (w 0xc0e18180de8567 0x37a038c07101bd 0xf2c06f427584ea 0x12ce25980de8797) (w 0x37a04ac09501bd 0x160406f435786ae 0x37e27780de8b03 0x1b1a277c07b1865))) (q (q (w 0xd82363c6e7067e 0x169a1c9c33f0726 0x2bb468447db9372 0x16dc3df86ce906b) (w 0x310c53882e523e2 0x20a4252899713ae 0x2162367c9c71406 0x1dfc426484387ba)) (q (w 0x21363ef87e31406 0x213422e8811207d 0x16dc2e687bf176a 0x32448c448598b76) (w 0x40fc3db89170e9a 0x20446b48cdf0832 0x21642a58c5708ba 0x3f6c6e8454b8b9a)))) (q (q (q (w 0x315c518883319ea 0x35a4408877b0f0a 0x216608491888e9b 0x310c43ecdf913c5) (w 0x1e143a6883313ca 0x265c4eb884d188a 0x3b643ab474d90b2 0x220618a89ce909b)) (q (w 0x14aa451c20f1f75 0x17cc38942298452 0x195c369452b8dca 0x26f470b8964916f) (w 0x4632462c9c911f6 0x15d475d88690a1a 0x235e1f08730919b 0x26ea0cac195165d))) (q (q (w 0xc0c7d848e3961a 0xc0e4b788e312de 0x1cdc8e782351875 0x238e39784e8846b) (w 0x23d643f8b351375 0x11746b4881104b1 0x26ec47a879e84b3 0x157247bc6c911eb)) (q (w 0x7745ed455d893a 0x2564209851c91ff 0x147647a84bb0cda 0x197418a807d1b25) (w 0x2c4c05689a3111e 0x8f412986c51062 0x4c41b182eb0ed6 0x268a485c8f50606))))) (q (q (q (q (w 0x1eac14a865d1d56 0x223c40483150fc6 0x69c0d4821100ce 0xf5c47a83030262) (w 0x8f41298a331216 0x1aa42c2490b91de 0x1572485c1311216 0x6a249bc24d0d52)) (q (w 0x14ec4f089371466 0x242e098890b124e 0x42cc4da86570cd9 0x107459788311346) (w 0xfe41eb893713c2 0x93426f853b12b2 0x23d418181310a26 0x197428e43f99216))) (q (q (w 0x249c48588f50606 0x13244d1430387f2 0xeb2181c3d70606 0x4c418182eb0d8a) (w 0xfe610d87048607 0x2d820dfc65d037d 0x4a264cb4d1432 0x18ac276851b0a66)) (q (w 0x28642bb86c10926 0x232264c4c9169a 0x132476044df8d92 0x15e48ca813a8993) (w 0x124c2c1858b0d82 0x3e0400b413b8992 0x140c2428857011e 0x40948c986c10aee)))) (q (q (q (w 0x23e09d84930b06 0x4ee00b85590855 0x124c047876708f1 0x4ec2b1847e8857) (w 0x191436084c28277 0x124c09d842a88f3 0x2562047c08f08f2 0x23a09dcbe70692)) (q (w 0x4a047c4931fd6 0x3e1a009c5790aee 0x1843e943498d5a 0x19dc128863280c3) (w 0x95c12e90e48857 0x11fe8838d1888f3 0x546622810902a1 0xd3a242c5d90955))) (q (q (w 0x1e3c56781d1004e 0x21e45fc8ab4804f 0x3ec20041d19986 0x26442f08ed90b0a) (w 0x15d47aa81d10a1a 0x4f45f6818c81f7 0x3ec369885d0f0a 0x2c642ba880f1142)) (q (w 0x3c8a07dc57515e2 0x3ec32544018e56 0x12ae128836081f7 0x368a261ce532055) (w 0x75a276c53d0162 0x74449341d78bea 0x6bc49341d1879e 0x2a8a281c6cb079e))))))) (q (q (q (q (q (q (w 0x24cc2d784551afa 0x249a286c6cb0d92 0x1b2449983cf02c2 0xbbc2e1890082c3) (w 0x29d44708191059e 0x216c068891d0f0a 0x1b4c027800f10ba 0x37ca289c921125a)) (q (w 0x330c0e8867306ae 0x74636586c91266 0x61c0ae804d1751 0x41c08781090a26) (w 0x230c027885b1002 0xf3c49385750a06 0x247c0e886d301a2 0x24b40b089350a1a))) (q (q (w 0x248407d8929124a 0x1b8c16182c08a27 0xfcc0cd86ff207e 0x36a413e82771256) (w 0x134c05987bf1016 0x15ac33c80f30a92 0x170c0eb815d0c26 0x19c03a8bcb00da)) (q (w 0x47c4167817b1b22 0x238467a85130326 0x1fa43c28aed14ea 0x214c42d80d1123a) (w 0x1b4c027800f10ba 0x1b2c0b0893503a2 0x2484496850d123e 0x24cc1e789270aea)))) (q (q (q (w 0x3ec49489250d92 0x2282007c5031186 0xf3c493800f09fe 0x463c007c7230d96) (w 0x10740ab88d68167 0x2ddc2128fe481f7 0x3c36a893082c3 0x2cc00589290e76)) (q (w 0x187a005c00f1262 0x724336400f8ae2 0x66e81f845c8167 0x26ea037c65d00dd) (w 0x11a473886cb230e 0x343410d836b0276 0x1ce448985c30bce 0x7263ab85a08277))) (q (q (w 0x41c39c813b1981 0x26ec4038a4a8277 0x23620e8c6cb13ca 0x7440888b3b0002) (w 0x119423491091ce2 0x161435e85750dfa 0x182c48982270276 0x4ee39c91e508aa)) (q (w 0x7464d68eaf1375 0x185c2c285330391 0x179c79c857505ea 0x2ba445c8001115e) (w 0x4ee39c91e50276 0x4ee09d87392171 0x44ea0e4c5e112a9 0x16bc68641d78a6e))))) (q (q (q (q (w 0x354160427d8276 0x3e52017c4fb005e 0x19e435a40d5842a 0x162c4b5827485eb) (w 0x9d63da813114f6 0xf3e5fb87511009 0x992232c13515a5 0x1d241c242658f46)) (q (w 0x2ed42aa80228a07 0x143604788ac8047 0x43d20cdd0a50335 0x474a289c17d04ee) (w 0x10dc64987010e66 0x10c621886810c9a 0x193221bc6c91171 0x2a218c431163a))) (q (q (w 0x222c5d3451b8bfe 0x52c3a2451d98be 0x1340ae45378282 0x44c0398866809b) (w 0x1fc5ec8abc80e7 0x1d466c87868a77 0x29d40c9818d23e2 0x22ac50d45598f06)) (q (w 0x9f41cc89588ac7 0x1766212866c8b43 0x8644478ae71011 0x268c32e85d911de) (w 0x2a8c04789bf07ae 0x3e542ecc7351bf2 0x25bc39a85630016 0x176400545638b42)))) (q (q (q (w 0x26ec2d0896f09ee 0x23d227bcf95166a 0x4dc18145a18ac6 0x187e02c8c208bb3) (w 0x2a2ecc4ff0bb1 0xfec1b142af855e 0x192e36182ea8c8b 0x2a356c23d0501)) (q (w 0x774163424d849a 0x116208ec11d0e0b 0x5b44cc44598c9a 0x3a642ef416382c6) (w 0x39fa391cc0f0a7a 0x23642de85cd2102 0x4dc2ec82131542 0x27942d789e307f6))) (q (q (w 0x1ce635f82ea8e67 0x10d416082fb08e1 0x1e5c06242fb84a2 0x1ce439682fa818b) (w 0x1a8419f8759026e 0x1d2626489ac85f7 0x1e1e478899312b5 0x23e446c85bd1235)) (q (w 0x1e1c36487d392c6 0x714109821f144a 0x1d6419e85d905f6 0x23439b86fc838b) (w 0x6cc09b8739038a 0x272a0e2cb0d026e 0x1a82109c5d90f0e 0x8b43a08473067e)))))) (q (q (q (q (q (w 0x71609b8759038a 0x17642c684b50305 0x3a540d3813707f2 0x161210fc137045a) (w 0x17642c681830202 0x8b409b81a71d2a 0xce40fd84768203 0x4dc0d381011e02)) (q (w 0x3a540534101845a 0x8b409b8ecf0066 0xce3a0821f0202 0xa8464785530305) (w 0x169a053c3470b1a 0x6b40d380a7146a 0x8b409b85d91d2a 0xce0e280330e82))) (q (q (w 0x1adc773808f0ae5 0x10d41148699172e 0xcc0e283470b4e 0x29e0e28341065e) (w 0x4060e285af09bd 0x236447c85bd1de5 0x1ccc4e3418392c6 0x23427486c903f7)) (q (w 0x29c01981c50b5e 0x8a604789a4843f 0x271c150c7d313c9 0x16bc04683fb0202) (w 0x87c0538033038a 0x1c0c10940a789d2 0x1ca47c442138066 0xcc05382131396)))) (q (q (q (w 0x84e0e285af011a 0x176439481010305 0x29c2d7808d07f6 0x1b6a0c1c213038a) (w 0x1cf4150421f826e 0x7142d7808d07f6 0x1b240c18213014e 0x60e0e285af011a)) (q (w 0x7ea109c73d014d 0x71401981830e5a 0xce1098101014e 0x29e10f81010e91) (w 0x7ec79486cf16c9 0x1ed42c68641144a 0x274425283fb11b2 0x7142d3885f043e))) (q (q (w 0x404019833d026e 0x87c4e385d9014e 0x8b430140a78202 0x2a019c0a70066) (w 0x4c4019408b8116 0x29e12e8b948067 0x255a080c73f12b5 0x19dc35a41378992)) (q (w 0x7160018a1c8307 0x1ada0fdc2ab0015 0x1a442d58c8d0a66 0x193a109c72d1faa) (w 0x138a10fc14f21de 0x104c7a08377093e 0x1a440a7821f1b7e 0x3fa2150c85d0fb2))))) (q (q (q (q (w 0x1ef2155c5fb0bea 0x117423184190622 0x140a17dcd692092 0x1aac01883f304d6) (w 0x92c1b4833d0812 0xcbe36480788063 0xfbc11e90991d61 0x16721a0c33d0a4e)) (q (w 0x4840f143ef8722 0x32c0fe41218372 0x196411d88f283fb 0xc1472044098016) (w 0x465c04788ec88e7 0x1acc34d8dda88ef 0x13843e185470616 0x23c244918d11da))) (q (q (w 0x450424a823d091e 0x19cc083800b0756 0x216c400885d0f62 0x61400088ef0da6) (w 0x351c0ae449591f2 0x42404788ed17fa 0x2bb424a88bf19be 0x23cc42e88530f0a)) (q (w 0x41c11d84070da6 0x23a422a833d06d6 0x23e4204800b0002 0x23e4005847708e6) (w 0x17fa204c8fb08e6 0x23ac0ba83f507e6 0x10241b48aad0062 0x11cc47c800111de)))) (q (q (q (w 0x25fa018c33d11f6 0x44ac44099b2a 0x11de65386fe88e7 0x1256042812b1589) (w 0x464c2c5849d108d 0x255224ac4950256 0x13f44108001166a 0x3aea25ac5010a0e)) (q (w 0x120625a88310902 0x2a25ace152115 0xcc52b44dfa392 0x13f60c286a289c7) (w 0xaaa281c5fb1eb9 0x87475242ab8bd6 0x154e27d8bf88a0f 0x20fa04dc2190135))) (q (q (w 0x198c6d545738cc6 0xebe2e583ae8b3b 0x1f6a013c115004d 0xcc13a45a787f6) (w 0xd3618a834c84eb 0x1b741dac3b50015 0xcae195800a8bb3 0x2a123c2470015)) (q (w 0xcd4005431b8636 0xe7e1cf800a866b 0x2a1d8c3b10015 0xd940054397872e) (w 0xcde19b800a86cb 0x2a18fc31f0015 0x25c005409d813a 0x24e049800a812f)))))))) (q (q (q (q (q (q (q (w 0x2a043c0870015 0xe74005424b8496 0xda61b4800a873b 0x2a135c26b0015) (w 0x9bc005426d84da 0x9ce139800a84df 0x2a124c2490015 0xa8c005424f849e)) (q (w 0x9c6138800a8547 0x2a1b3c3670015 0xa9c005403b8076 0xa96152800a854f) (w 0x2a156c2ad0015 0xa1c13f400b8552 0xa0e143828284ff 0x2aa12ac28704a9))) (q (q (w 0xa1c19d40ab850e 0xcee14383bc8553 0xe8a054c2870151 0xa1c1d243a3850e) (w 0xa1e14383a8874b 0x37321d4c5b519c1 0x93431743bd8bfa 0x120636684808bff)) (q (w 0x25b21dac3b50db5 0xbf413f46038992 0xcf41c881b28cb3 0x198e69380068367) (w 0x245c8cb8ed30321 0x1c20b8c07f02e2 0x1ba42d946a186ca 0x275c00c89cc8b67)))) (q (q (q (w 0x3d9459a897a8d47 0x1b3e1b284708d57 0x18fa36ec5d51ead 0x2c344b946e98d0e) (w 0xb0237ec0191166 0x2a8a394c32b063e 0x12942b647338006 0x7222b6c9ad1376)) (q (w 0x1c7c56841c98bce 0x19d424c86328e73 0x2e625280b88e7f 0xa5412f802d08f5) (w 0x20543d58d1717e6 0x1ff414b807f094a 0x11ee890843e852b 0x199a2f8c5c30be2))) (q (q (w 0x3b227ec8b909fa 0x952029c0f100a6 0x18c429282d7006e 0x3b637b8644806f) (w 0xde2b38675006d 0x40740d5816b14e5 0x308443486f282d7 0x57c53942d78aea)) (q (w 0x18f4275416582ca 0x18c601d86da89d7 0x2fea16bc16f05ad 0x1b6a322c623049e) (w 0x14fc83743b18762 0x19cc1918f5f0c0a 0x5ae737816a8a7f 0x29ca302c72f0bb1))))) (q (q (q (q (w 0xee2379cc2b1d96 0x1b6a1dcc1391552 0x15d47464749873e 0x15d430f867e8eb3) (w 0x15430f467f8032 0xe1c17e82828c3f 0xe1e1a2817508ea 0x88c36686051391)) (q (w 0xe2456682ac8447 0x444453944758716 0x80410281b90376 0x23c409e8c888373) (w 0x25c4098877307de 0x1dce5a289cb161a 0x84403388811121 0x469a3c3c1a70352))) (q (q (w 0x264c4788787027a 0x9e43b9895b0262 0x88c32d8b0d12e2 0x644e084c9134a) (w 0xf423b9cb451396 0x2704252865b083e 0x1b343b947878032 0x1dcc76f89c88ee7)) (q (w 0x2d144e5878712b6 0x25c411184c9134a 0x9342934223961a 0x188c2af87ee8a4f) (w 0x271c2c683488ee7 0x49453942238446 0x1e1e0438e428693 0xa9a23ac47503f5)))) (q (q (q (w 0x1c221c2c385078a 0x8a2211c4230d12 0x2032114c9c10cae 0x37cc3118a5306ae) (w 0x14cc23343578ce6 0x1c268ea85a288cf 0xaba21ac2470869 0x9b402b82c1048e)) (q (w 0x71c02e82068f57 0x17dc0bc86e71b9a 0x299c6a9844107fe 0x2c8a02ec01511f6) (w 0x12cc2c241c7a31a 0x1ada1ffc5750d96 0x32a2303c6970c0e 0x10d41b147b5811e))) (q (q (w 0xa9221ac3650d9e 0x29cc3aa826d0c3e 0xa0409c86bf067e 0x16bc1b283cb06c6) (w 0x14d42d1461f866a 0x1b3e23387088a6b 0x3302384c26f2109 0xaa435a47558bce)) (q (w 0x32ca154c6a522f2 0xfc12a46b596aa 0x19dc19586b88f7b 0x18ce12686328657) (w 0x1f0e2f48ce51429 0x1b0405e80370655 0x19d42c185250262 0x1147e5918d15ee)))))) (q (q (q (q (q (w 0xde87b82210ace 0x2f68c686750c65 0x1a445718b851715 0x274c8f689648657) (w 0x19d613680a48a4b 0x18723edc7ab054d 0x43dc6ae461d8bc6 0x86e10d8cfe8fdf)) (q (w 0x1fbe61f8c410fdd 0x20168a185ef1ab9 0x92634082490c59 0x25e04580970901) (w 0x92c1634345868a 0x9c40be80ce8d03 0x88c4d940cf86d2 0x202e82484f8900f))) (q (q (w 0x353a407cf911ab9 0x10ac35d81e52112 0x20562fe85ff0c66 0xc0a410c5491151) (w 0x19e46ae483186ce 0x10042fb8d5c907f 0x34c6ae48478e56 0x35742f986b490af)) (q (w 0x1c7c51e8739227a 0xccc28784848d6b 0x280c42e87851d42 0xcce42d8a7510a6) (w 0x3cba242c8071161 0x3c4c35d832b0dea 0x143e5f7872b0bd2 0x57e0d6815f012d)))) (q (q (q (w 0x1c7c71d852b1ab9 0x97c03741ad947a 0x97e17f828280df 0xd82295c6c70581) (w 0x12aa099c133190a 0xcfc5d1423f847e 0x1476526851c8957 0x14dc0c387991355)) (q (w 0x16c12f45379a5e 0x254401988a480b7 0x1b1e6bb896484bf 0x196682a829b0cb1) (w 0x100438b86e51ab9 0xfca37ac5e90e56 0x6b66d381ad0d32 0x13b62768091101d))) (q (q (w 0x1cac5f789a11ab9 0x5e478c47178d22 0x134c5cd8dcc82f3 0x1ec49744d3893e) (w 0x203e48390a48e73 0xcba0ecc1d90531 0x2dc3c3485f928e 0x1e1e2328d5d14e6)) (q (w 0x205242fc6cb10bd 0x10142084879893a 0x1acc53986770796 0x1a5c0bc855f0fa2) (w 0x225c19b81191aba 0x127439f84891b0e 0x392c47d824d102a 0x217442d87d91002))))) (q (q (q (q (w 0x1ed44b289af0da6 0x217c4a386cb0aea 0xe0402f85a28233 0x1f46126800a8703) (w 0x12fc2d1805f00aa 0x360426984d480ab 0x15d40c88df10f42 0x216c400885d0f0a)) (q (w 0x13561058786897f 0x3e1a08cc6c90231 0x46608c8787928e 0x320a197c6cb065d) (w 0x23c08c424f849e 0x466364894712f6 0x21c34b83810549 0x4e435f8a730e26))) (q (q (w 0x10d407682810462 0xd1c12383bf0ed6 0xcd43968ddf06ca 0x23c27f85750232) (w 0xd1c23842318d96 0x1cb46ef83650882 0x1b2c1188119066a 0x254137852a8233)) (q (w 0x1b2c118d0550c46 0x350a08cc5750232 0x12cc32882c70496 0x91e0678369067a) (w 0x15d432885570b45 0x29cc09c86808497 0xda4067824b02ea 0x4643658715067a)))) (q (q (q (w 0x1b9c39486068233 0x15d43e186970e26 0x464287872b1eaa 0x39e07382ce8233) (w 0x465c5f08adb097d 0x21743c287e90cba 0x259408c807f15e6 0x251c03c89db12f6)) (q (w 0x26ba0bac0050d96 0x30920bac175128e 0x1d143ce806f1d26 0xac24687ed0fe6) (w 0x64426980f505ba 0x21742a687850f62 0x2bcc4e991971586 0x1e44cd807f0476))) (q (q (w 0x4642ba865d128e 0x1bc23689ae80df 0xffa037c6cb02ea 0x1e1438c872d00ba) (w 0x11fc4d78af310ba 0x1bc08c870309c6 0x1c544b2405d8d96 0x1b2c037847f00ba)) (q (w 0x64202ec6c9011e 0x1743c3406f828e 0x1b2c2ab8aba80bb 0x1742ba8f5919ca) (w 0x1e60978a7280bb 0x357208cc107038d 0x1742fc85f3017a 0x8747c840bd8d96))))))) (q (q (q (q (q (q (w 0x46608c9196825f 0x17cc6ae8a83065d 0x17e408c805d0bf2 0x46605e805d0be6) (w 0x26ba0bac55318b5 0x123c4678c431506 0x170c369885b14ea 0x464365918d1aba)) (q (w 0x5d402e85f90be6 0x17e42f98d5d017a 0x35742ba8a7f00ba 0x2f602e85f90be6) (w 0x357408c8f251349 0x17a405e85f90be6 0x3e40da405d80ba 0x3ba05ec1f503e6))) (q (q (w 0x4661058f9110ae 0x4640bac55f1ab9 0x22120dac3371f22 0x5ec44e41f3892a) (w 0x92e1358c9283eb 0x32a4339916b1ed9 0x11ac2fd914684df 0x82c0bd855f01a6)) (q (w 0x153417d84f88503 0xb64555432f8b8e 0x6ec2a042d9985e 0x7d60b781f4868f) (w 0xefe3f4875f1ea5 0x19c0dac20b0369 0x21dc1718e1287ff 0x1744345870d10da)))) (q (q (q (w 0xffc44a4435883e 0x2f21ffd1650326 0x21b443b82e70f2e 0x2f6158868905b2) (w 0x17442a4868714b9 0x20cc41d8d4a8563 0x376c35d824885cf 0x9261fb86730dfe)) (q (w 0x3572236ce0f0319 0x1ac435d869b0142 0x2a0c23740a18d72 0x44c3e2447f928e) (w 0xffc1ef83d9091b 0x23e422e84611cd2 0x5043f4878514ea 0x25a443b88751ec6))) (q (q (w 0x171c66d85a91c2a 0x26b454f841f0b4a 0xf7c07b8738892b 0x1d8407188731b72) (w 0xe0c6f044bf8baa 0x157c1cd8383a2ee 0x343c4aa869b0d66 0xc7c25f88f919ce)) (q (w 0x1454339824905c2 0x12540aa881f0a16 0x72c37689d10562 0x26b42ba899713ae) (w 0x279420f8f8d1172 0x41245c0449588fe 0x152421a88230c26 0x107c0aa85c10ba2))))) (q (q (q (q (w 0xf64171848c886b 0x11841ff8e6907be 0x1e1453a88f908ba 0x3d8c0a0814b0fd2) (w 0x25a45ac887710ea 0x16942e38cdb0b52 0xe0a246c41f135a 0x343c4aa8da5097a)) (q (w 0x12fa1c1c9ad19ce 0x23e42be887305d2 0x142c28a854d0706 0x1bb424a848d086a) (w 0x15d44cb89d70396 0x22e44d6847f13ca 0x128c37444959f1a 0x5ec16190fa8947))) (q (q (w 0x1d8422e88f9207e 0x40fc41244bf93ae 0x9cc25f83df2092 0x2bb425184bf93a2) (w 0x184c41988290fd2 0x17442a488230fee 0x265c4eb81550b82 0xf7c1ec80068947)) (q (w 0x29d422e84611cd2 0x336c43b88750fd2 0xa0426a44d38b8e 0x34aa26acc13066e) (w 0x26b444a91770aa2 0x1fa441b866889c7 0x336c269887710e2 0x114c8b3450f93ae)))) (q (q (q (w 0x1acc61186e30d2a 0x19e42b5849b13da 0x2744139889f12aa 0x23e421287610a1e) (w 0x171c271833709aa 0x115423f89e50b4a 0x114e7c688b9135a 0xf6406e8689000d)) (q (w 0x21cc2718a5d07be 0x1e4eb85d50ec2 0x25540bc846514e5 0x15d46738c131a1e) (w 0x23e4212800681bb 0x27947c688b901ba 0xba464b400788fe 0x29741ef83d901bb))) (q (q (w 0x1754212876110e6 0x1c4e8838311f2 0x13cc28585150a9a 0x12544b184530946) (w 0x15d40e586ed135a 0x11fc4f28f8d1172 0x20a45188e46800f 0x5e62a485d10c26)) (q (w 0x184c41987e9097e 0x17442a488230fee 0x10d40aa85c112c6 0x136a1c1c99713ae) (w 0x117431d87e30ffa 0x3492229c41f164e 0x168c7b6862b007e 0x45dc22989ed0d76)))))) (q (q (q (q (q (w 0x1a6c359855f0736 0x27441248673063e 0x27947c688b90aea 0x343c04789ad08fe) (w 0x191a01fcce712aa 0x12f444f917704ae 0x343c4aa803f1b4a 0x107c5b788f919ce)) (q (w 0x11fc04789e50aea 0x1aca01fcf8d1172 0x25542d1869b0a66 0x23e4673817b1a1e) (w 0x924339831f16e2 0xe6e23f89e50aea 0x14542a6803f12c6 0x23c00389ad0a16))) (q (q (w 0x203427d839a800f 0x367444a86c30aa2 0x104c21288f909aa 0x19cc170826b09a6) (w 0x26b44f289d70492 0xfe2d2847f011e 0x258a1cdc55312a9 0x1c1c1848d007e)) (q (w 0x11fc4f2808f135a 0x3e3445c81cb0dda 0x15643f34007966a 0x19cc359403f8342) (w 0x2a24434918c8707 0x15d476c85831a4a 0x11fc4f2881311f2 0x51c804445391b2)))) (q (q (q (w 0x121c539448d87c2 0x114a24ac575023e 0x17cc41f4453800e 0x3fe51e8a3b01fe) (w 0x1d5c14c8f550eb1 0x126e58581a08533 0xed414c44a387c2 0x642ba8abb1db2)) (q (w 0x199c003c00708a6 0x17d42858d5c88a7 0x23ec26981550bf6 0x107c0718e150562) (w 0x41c1cf89650946 0x215455d86db0b86 0x644e989db1336 0x1b6a25ecb09135e))) (q (q (w 0x1b347aa84bd1536 0xe6a003c00708a6 0x2b4c539439b94a6 0x41c085815d0086) (w 0x1dfc5fb8bfd0326 0x114e03f89970b1a 0x15243fb8daf10e5 0x21ca25ec1550b82)) (q (w 0x13cc2a68a5d01ba 0xe6c4e844bf884a 0xf6425f84bd0b4a 0x265c4eb876107be) (w 0x278c2e1847f13ca 0x134e00389ad0d9a 0x304c30984531059 0x10d40aa89630a92))))) (q (q (q (q (w 0x279446c899713ae 0x1c36689e308fe 0x339c1cd443591f2 0x274446c84d311f2) (w 0x114e04786cd13c6 0x134e366847f13c5 0x12fc25e85a50735 0x17543b083df07b2)) (q (w 0x275c36684d313ca 0x114c68289ad132e 0x2e7225fc00713a2 0x114c25f88f908ca) (w 0x36e2229c8d913a2 0x12f625e881f0a2a 0xf3e3f48785079d 0x1e5443b8145027e))) (q (q (w 0xac425e85a919b6 0x1fc3b0842507b2 0x2a5c19044bd8cb6 0x12f447c8d0f016e) (w 0x170c23f89e509c6 0x1b344f1899713ae 0x1c4d6865b11b2 0x175425e40b788a6)) (q (w 0x151402c80a88643 0x36c2af869b0232 0x1a7c0e38ad3064a 0x28c4717405999ce) (w 0x29cc3bd80cb03b2 0x4d409181931a4a 0x10d206dc185020e 0x41c06d8e210a9a)))) (q (q (q (w 0x278c0c284e300b2 0x23e432d807f11b2 0x2dc26989e50642 0x275c4cb8453135a) (w 0x225206dc0070d9a 0x64c083834d00b2 0x145427088030f0a 0x171c30685d102aa)) (q (w 0x279419088f901b6 0x1fc32d80b709a6 0x265c4eb8007135a 0x23640c286cd13c6) (w 0x37ca02cc08f08a6 0x26b403f8867047a 0x363205bc11107c2 0x61405b8abb109a))) (q (q (w 0x96205bc1cb0aea 0x11fc3f389e505ce 0x196c0c987830f0a 0x265c4eb89ad00fe) (w 0x44405b89d1011e 0x1642dd85b707c2 0x16636689e3000e 0x2a5c7408ba512c5)) (q (w 0x11fc4f2881311f2 0x3e3446c83e10aea 0x160c24a89d113c6 0x1c2ba85851db2) (w 0x16602c88b90d9a 0x643668b3513a5 0x1ef431540b780b2 0x36e50d86bb1eda))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c4d7832111f5 0x22ec42a8ebb011e 0x72c59a899b13b6 0x1b3402c80b71612) (w 0xa62003cf8d000e 0x642ba8abb1db2 0x1b6c1d986d4816f 0x2cd442a8ebb152e)) (q (w 0x1e02c8007016e 0x166397867301b5 0x2de3979157056e 0x202206dc007105d) (w 0xe1a091caa517c6 0x248a00ac019002a 0x82c2bd85f501ce 0x1cd40ef87ee81cf))) (q (q (w 0x1c4e38abb1a1a 0x76606d866701b6 0x17ac4f28d1311f1 0x23641f085c30bd2) (w 0x28743aa8d5c83bf 0x199c0b9c73502e6 0x1c4e381d903be 0x1cd401b400781b6)) (q (w 0x5cc0e485e10bce 0x189c54b88e681b7 0x3d944b888a712a2 0x2cd40038ebb181a) (w 0x286c33980a083b3 0x7660ec88548143 0x25f40efc67b00b1 0x25f214cc00701fe)))) (q (q (q (w 0x1c14c80ff09be 0x3fc7b28c0281ff 0x1cca07fc1d9000e 0x76600389790806) (w 0x1ee4233853507e1 0xa7c370849d231a 0x1ccc33983231436 0x1df45678575000e)) (q (w 0x23c4d6807f0326 0x2364088800712f2 0x76607f88b903b2 0xb4c106862711f1) (w 0x119c2d1420d8806 0x12748c68a971a4a 0xc8c50d829f0dc2 0x1df456785750ce6))) (q (q (w 0x1fc071819311f2 0x2364088808f135a 0x7644b183a3041a 0x22e40038979138e) (w 0x38e003800301fe 0x76618d83971b69 0x282106c88911f1 0xcd4050ca1b0dc2)) (q (w 0x25e414cc00315f2 0x38e07f80e3000e 0x3fc071847f13c9 0x642071c0ff0cce) (w 0x211207fc2ef19b2 0xb4e4d6889522ee 0x9f613e839912c5 0xc864bc831b8cce))))) (q (q (q (q (w 0x1bec42a434d800e 0x21a2071c0e3070f 0x3b642c1918d02c6 0xc50d86bd0dc2) (w 0x58e00380e313c6 0x58c2de8f8d11b1 0x58e1a680e3138e 0x46321a6c7410fdd)) (q (w 0x12040b68869038a 0x3aec55d8ed9023e 0x23242de897b0aea 0x58c586800712e2) (w 0xe1c0718f8d01c6 0x38e54b88f8800f 0x58e33384550531 0xe5c1c5824b08e1))) (q (q (w 0x45dc2a88bce82db 0x2552125c9ad112a 0x251c33342999b46 0x23e44f283878bfa) (w 0x265c4eb848d007e 0x2364088897907c2 0x47c446543979172 0x20cc0d8845d0c22)) (q (w 0x1e0c3c28acf0fce 0x198a1ccc3e10efa 0x6c422e84630832 0x1e3c51887cd0fc2) (w 0x3e40e9878d0f22 0x64c023807502ba 0xf844098399031a 0x251a07cc11116d2)))) (q (q (q (w 0x20cc4f186110b86 0x74e00387850d9a 0x17221c3c38711f1 0xece30891f11042) (w 0x1fa41df8c1708b9 0x4fc3a983b31066 0x64c0238075070e 0x3e44f281d3031a)) (q (w 0x265c4eb80070b1a 0xe5c4bc811107c2 0x271c45c816311b2 0x15344054047935a) (w 0x2dac30a8ac905c6 0x20cc5908cdb08ba 0x1e145048a310fce 0x3e620f877b0f06))) (q (q (w 0x384453a854d0c29 0x11745c18cd90fce 0x1a7a171c41f0e62 0x22542e3854d2296) (w 0xd6c30886151592 0x130a1c3c99713ae 0x380c5908d270296 0x1fa43ec8a3116d6)) (q (w 0xf641c388331052 0x44c08582e307be 0x278c67383ff020e 0x1b7447c80f90d9a) (w 0xe1e4cb89d7000e 0xe1c1cbc4d313c9 0xe1e4d689c712f2 0x1ce21d9cce709a9)))))) (q (q (q (q (q (w 0x6340c982e9027e 0x20cc3f4878508c2 0x17547dc83df0f82 0x199a09fc761084a) (w 0x92c09f88f90766 0x4fe4d68997000e 0x1ff47ba804d09b5 0x1544419882d0f0a)) (q (w 0xecc44a917706b6 0x26b44cb858d03d6 0x30c40c8435b92c6 0x2cdc17487390f6e) (w 0x1f0441987e90f0a 0x17547dc83df07b2 0xd6a174c761084a 0xba447c86671b16))) (q (q (w 0x4fc08381130216 0x25e44cb89d7000e 0xe1c4b189ad138e 0x279435a86668227) (w 0x11c1c389630226 0x11e04788b902c6 0x28a089ceb30ccd 0x85c11a83a302f6)) (q (w 0xe6400188f912f2 0x20cc4f289e31f72 0x170c3c281d30d9a 0x92c03f812d0326) (w 0x265c4eb8007135a 0x22e408889c7008e 0x2792051c8d9011e 0x31f423f88f91106)))) (q (q (q (w 0x11c05189ad0cce 0x23c00388b9138e 0xcbc4f240a392f2 0x278c30a847f0a92) (w 0x1e1436687e71066 0x1fc09681930f06 0x265c4eb8007135a 0x271c45c80a3011e)) (q (w 0x11e2ba8bed008e 0x1882051ca891ab9 0x4fe1178c410ad2 0xb3c362805b0719) (w 0x1bec0b9405b8b26 0x11e333804702e7 0x74e7a78beb14e5 0x25a102c05b0409))) (q (q (w 0x3d1c0234217823e 0x29d47dc42359a1e 0x92e216901f0fae 0x14fc33989c51455) (w 0x71458f8955046a 0x15d438189790006 0x8d61cb8667008e 0x15d424381d30735)) (q (w 0x8d4116834c83a7 0x3db211ac04712f2 0xd3c2e1823d0516 0x6843f08acf0946) (w 0x454006428b87c2 0x98c504828b021a 0x107c0d08b270fbe 0x163423f89e51026))))) (q (q (q (q (w 0xf840238185132e 0x8d436689e311b2 0x199c06d8046801b 0x274400689c701b7) (w 0x160c40980e2801b 0x236411a847f13ca 0x11c31286670aea 0x364e3800d12c6)) (q (w 0x36c00681d3008d 0x25a006c0471f1a 0x11e0d581a70236 0x2b605685071331) (w 0x36e12e841d1685 0xa4a071c17b0409 0xcba086c25b1a4e 0x140c280411597c6))) (q (q (w 0x2ada08dca970252 0x7d455b41a7827a 0xf840d041ab913a 0x4a6094884e83a7) (w 0x7d659a83b112f5 0x8161538523055d 0x300a11acf650019 0x8d4006825b966a)) (q (w 0x1d442e184b4846b 0x50403a8b1905c6 0x3e45078193027a 0x2a7c4f389db083e) (w 0x46c8c640f98d9a 0x279c36e8fa911f6 0x41c59186cd15a6 0x334c0028b3d01f2)))) (q (q (q (w 0xe7c2b0857f0032 0xdd207cc6db166a 0x3e607c86db166a 0x1fc09681150325) (w 0x279c5f681158a92 0xdac01e85751336 0x196c2cd86cd0b1a 0x2cd42ba801919a6)) (q (w 0x1b6c1d28b350ac2 0x2cd42bf845501f2 0x1fc08a8bce8237 0x22ec40e81aa822b) (w 0x115436d8b35074a 0x2e7a0d5cf451162 0x39e2fa80e70662 0x3e408d81ab1179))) (q (q (w 0x2d14003800d046a 0x1b3435540f9801a 0x3e604780f88237 0xe848a481f905ad) (w 0x7e6586825a8357 0x14842c380e90551 0x3bfc0ce85830e02 0x643978e410cf2)) (q (w 0x3a62c2812b161a 0x279c4b284a311b5 0x4ac07481ab0d9a 0x170c2c980170b0a) (w 0x30843ac867f10d2 0x7e400c85751632 0x5e0708169076a 0x3862cf849f07a1))))))) (q (q (q (q (q (q (w 0x676479881311a9 0x6ae366824b11f5 0x6ac472881d12c9 0x36c47e41ab99a6) (w 0x6ac4ea89e712ce 0x7e400c8b3506f6 0x15fa00bc017076a 0x21a4155859301d2)) (q (w 0x15d458c8c210cfe 0x5c1da81690032 0x12c442880e081b7 0xdec32d842512b6) (w 0x26944e088f112e2 0x642ba8f451396 0x5c06d83b5161a 0x125c25b4017968a))) (q (q (w 0x15bc82884f1062e 0x74c44b88db013e 0x2c8450487df149e 0x1b344e989e704ba) (w 0x46c00b8b350032 0x2cd41bd8b3d076a 0x1c00680f9168a 0x3618d89c6800f)) (q (w 0x5e00384fd1375 0x2a6427c858f230d 0x28844dd409f932a 0x2a0c4aa40db800e) (w 0x36c2e689e518ce 0x271c46c81c50222 0x1c4dd827d18fa 0x424a06dc9791172)))) (q (q (q (w 0x430c4cc8541019a 0x157c069846b1cb2 0x129406d866681c3 0x26b400389bb13a2) (w 0x13ec2ad8fc281b7 0x3dd44f88e6881d3 0x36e00b80da81f3 0x199c19a800302d9)) (q (w 0x53c4b18439027a 0x26ec4bc88b901b6 0x122414f40db800e 0x1e0456787ff052e) (w 0x236408881930efa 0x26ec4bc800318fa 0x36c45c807f000e 0x5c33389ad13a2))) (q (q (w 0x135c1324017811e 0x2a6460285c50f7e 0x12944eb899723e2 0x44421d818b00da) (w 0x23e42e788b90292 0x36e00389bb002e 0x23e450b811313c9 0x1c4dd84a5002e)) (q (w 0x7648ab411392f2 0x258c33380030806 0x25e406d88d90226 0x1e1441c88291f6a) (w 0x15b440d88171406 0x23e42e788b913a2 0x1c4d689bb002e 0x23c00389bb09fa))))) (q (q (q (q (w 0x5c19089c6802f 0x1ae477f8328802f 0x240206dca1d0d62 0x43f40c982ef2146) (w 0x1f740a181110b9a 0x1c7c541913e8227 0x275c4cb811313ca 0x26b43ee814f12c6)) (q (w 0x199c00389bb1172 0xa8c4ee8f6c8237 0x35c184838b060e 0x430c539844904d6) (w 0x258c8c990250492 0x1b8c2218a4482d3 0x5a418f872907ee 0x5a64dd875d12c6))) (q (q (w 0x279454190d70b29 0x45da0b4c9e302d2 0x5a20b6c067036a 0x236400b80070d9a) (w 0x274445c89c70236 0x7c417880c682d3 0x3f6c0aa85a903de 0x275c4cb8a99033e)) (q (w 0x3f6c04f40c78b9e 0x20a43b480c71d9a 0x280c03d84e50f2e 0x27e44ca8a211036) (w 0x5242e7905f13f6 0x2744252816911f2 0x26b44dd89d7132e 0x13f445c89c7000e)))) (q (q (q (w 0x4b204fc0071376 0x153440f84f90b1e 0x3ba41e7881a818f 0x10fc5a88143018e) (w 0xebc25285cd132a 0x369a063c07f0cb6 0x236406389e5227a 0x47b447c89630236)) (q (w 0x278c39089d11f6a 0x5c4dd89d7132e 0x271c45c8007135a 0x127446f409f813e) (w 0x27e366809e8237 0x1e243a881b7004d 0x279481f85d70832 0x2b3c3f386610362))) (q (q (w 0x50c3be878312c6 0x13bc6eb814f029a 0x265c1f081110fba 0x1c844e889ad13ae) (w 0x22548bb81eb1376 0x27c00385c31df2 0x2462013c0171172 0x9c46c83eb1146)) (q (w 0x9e2e1809f0e6a 0x17740aacdf913c9 0x26ec4f1802711f2 0x2d2c3bd4027800e) (w 0x1a9417a90d082d3 0x26c19b8ef9181e 0x225403382190ae2 0x19840b484ef0326)))))) (q (q (q (q (q (w 0x4443ee814f12c6 0x27c39a88b911b2 0x278c39089d1094a 0x9c4d680071376) (w 0x43441f589548137 0x3a418f8c370317 0x27c39a809b22ae 0x422c8e3409b93c6)) (q (w 0x3e443a882e121d6 0x1fa47818225066e 0x45dc03a810b22ae 0x288446c881b00ce) (w 0x417c2b68995087e 0x265c04d88f90292 0x1cd445c801713ae 0x1c844e884a5013e))) (q (q (w 0x26b400389bb13c6 0x5a40c94017804e 0x1c4dd88d90222 0x43dc0c5409b9172) (w 0x11ec39a820f01d2 0x9c00b807f0136 0x278c39089d1094a 0x22e400389ad1376)) (q (w 0x3c2a00bc6cd013e 0x23c00b40278892 0x20245f18ba0802f 0x2f1c4c081a28137) (w 0x19cc06d409f813a 0x25e44f180030646 0x25c0d140038d9a 0x42e595869e81d3)))) (q (q (q (w 0x5a6252865b16a1 0x39a20c5c5cd0945 0x45c26d419f9702 0x412c3e487fb069e) (w 0x197c5af4117894a 0x2df413387a5107a 0x45c4e88653093e 0x1624244800b047a)) (q (w 0x114417e85470aee 0xaf41708c0f036a 0xcdc34f809d0216 0x17340c2819f112a) (w 0x54c09e841f06d6 0x278c095890302b2 0x26b40c588d90412 0x26ec305899311f2))) (q (q (w 0x27940018455000e 0xc3c815400b802e 0x1f6482584611642 0x39a441988290fd2) (w 0x2c4404b81b5112a 0xf5c1ef83d91722 0x56420f85cd0016 0x2364104812b1206)) (q (w 0x23e44eb89ad0316 0xc00389bb1326 0x37ca005c01713ca 0x141c15b810b84aa) (w 0x39a208bc12b0d3e 0x274408b88950132 0x23640058f67050e 0x264c09e88f90316))))) (q (q (q (q (w 0x115400b89ad1206 0x107c1b589bb0b9a 0x1c4f189e50006 0x1172005c6cd011e) (w 0x11d204cc5cd209a 0xe741398389068a 0x1e608f8078822f 0x27407781a30196)) (q (w 0xc2c44a85470422 0x20a422f8e690c26 0x27942e6904b0fbe 0x1e40d140ef935a) (w 0x39a444a8211013a 0xe2c138904b1052 0x45c4e880ef0826 0xf8440988f902ce))) (q (q (w 0x26b44f285cd0006 0x258c1ce80071376 0x3a204ec0170016 0xe740b382091826) (w 0x87404f40e98256 0xf5c4148e69112a 0x3a447c87611f56 0x27942e680030256)) (q (w 0xe7400389bb135a 0x236400b800b12c6 0x15440b4409d813a 0x481c4d6409f80fa) (w 0x3a64f280071376 0x47c467a82e509f1 0x3be3ef882905f6 0x45e7348a771011)))) (q (q (q (w 0x47c467a82e505bd 0x5a60778a310b9a 0x17341b684a116c9 0x280c51882fb1096) (w 0x3a40b488330fd2 0x2744cb89d701de 0x26ec4f28003135a 0x2448b040e9800e)) (q (w 0xcc47c882988123 0x5c09590f903c2 0xa6224802882d3 0x5a6001845502d1) (w 0xb0406581bb151d 0x2c405a89992132 0x244014869f02d2 0x21ec0b3812b1826))) (q (q (w 0x1d8408b88f9112a 0x258c4f285cd002e 0x1c4dd89ad0016 0x2364001809d0c16) (w 0xc54488402981d2 0x2bc03e85511cd2 0x82414781e9112a 0x154418a8872815f)) (q (w 0x7a405a810a82d3 0x5a444a821d178e 0x27942e680af11f2 0x2744d6800b12c6) (w 0x278c09589bb07ae 0x1c001802907c6 0x2be00b80e911b2 0x2440e784491655)))))))) (q (q (q (q (q (q (w 0x2e440f181bb0d3e 0x42e09581670412 0x207c7748b4719b5 0xac441480e51d42) (w 0x42c47c84251f56 0x2bc4e8809f112a 0xa41eb83e313c6 0x26b404e80e911b2)) (q (w 0x182c00b89d7132e 0x26ec4f285cd0006 0x23c0058963000e 0xa62de8a708017) (w 0x2e00586cd10f9 0x186c310851921d5 0x43dc8a190f2813b 0x2be10a872b15ea))) (q (q (w 0x2c4e380d50ccd 0x3ec47c40d5802e 0xc00389bb01aa 0x43cc30c40d592c6) (w 0x11401c90d121f2 0xe609587f90442 0x413c5759193012d 0x5c00589c70072)) (q (w 0x2794395809c8073 0x26143ec887716ee 0x8843fc803911f2 0x1c4dd80d511b2) (w 0x258c00589c7002e 0x85c0b540038006 0xe61ce82152182 0x11604b811f144d)))) (q (q (q (w 0x6a403c82710559 0x31440d4097873a 0x4f44c081d1003a 0x117c1858313012e) (w 0x17744e8904b0fbe 0x37e44f283c7084a 0x1c4dd89d7132e 0x8ac44a803911f2)) (q (w 0x5ac11088d907c2 0x2c4e38003073a 0x26b40b18979002e 0x23c00b80450cce) (w 0x36005800c8007 0x225200ec4a5014d 0x85411588f91212 0x271c00b80071376))) (q (q (w 0x199a01cc0030016 0x25e401c80459f2a 0x2c4e388d9001a 0x47947d48954801b) (w 0x4ac1108741150a 0xe414380348073 0x271c4b18003001a 0x72006c0170016)) (q (w 0xc54640401d8cb6 0x23e444a83e1084a 0x8b410a822b12f2 0xc00b80071376) (w 0x271a001c00b138e 0x2794001800b008a 0x178c01b400391b2 0x186a01bc72b21d6))))) (q (q (q (q (w 0x4c7718585143e 0x32cc2b382b912aa 0x5c05780370c2e 0xc63c872b001a) (w 0x3142001c00b138e 0x8ac39590f721d6 0xc1108044801b 0xe00b800b138e)) (q (w 0x6437e814f12b9 0x255c089895c8017 0x173400284a312be 0x1c59a887e802f) (w 0x90c03940378006 0x11626480828073 0x1ce45a8b0d12e9 0x20e4be8b0d1179))) (q (q (w 0x274a04bc1371149 0x1160018019008a 0x22ba04ec4c91175 0x2cd44de40a791ea) (w 0x8240af8046818b 0x27604e89ae808f 0x3562dc854d169d 0x3964568b0d12d9)) (q (w 0x2272074ca6d13a9 0x342207dc8e7161a 0xa543f1410b9072 0x113414e8bde8227) (w 0x81208fc7250092 0xe7c36b4137856e 0x3d94047896c82bf 0x1b340fa800282c7)))) (q (q (q (w 0x5ae04789b082cf 0x170c2e590cb1935 0x6ae0478956833f 0x1a3a0d8c6d50005) (w 0x1cbc3668965120a 0xc01b81670362 0x1d2400181b11802 0x2c13441b18006)) (q (w 0xdc2e681b10006 0x6c40ef80028017 0x149400591ed12a2 0xdc0d880030032) (w 0x1b34292400b8d9a 0xc0058162836b 0x25cc09d895c8017 0x4ee00180191382))) (q (q (w 0x4ec8f681df12a1 0x6d40d880370006 0x201461e8d5c8277 0x25c20b1d0f72286) (w 0x2c7b283a51832 0x2e0d881850006 0x25744af86cd018d 0x133c0028017120a)) (q (w 0x27047388cd2802f 0x5c0c28455074a 0x6401b81b10016 0x39c434741c58006) (w 0x7148f686cd12b6 0x11541d28019002e 0xdc0c281b10016 0x390466940178006)))))) (q (q (q (q (q (w 0x6aa0e2c0030032 0x5c0e280370eba 0x2c0c28455074a 0x390434740178362) (w 0x11541d280170d9a 0xc0c281b10016 0x6d44868da68017 0xc00c897313aa)) (q (w 0x5e01b800b0362 0x6ae00c8a830a49 0x6d66ae918d14f9 0x6aa0e2c4d1118d) (w 0x1cf42fb8d5d0d9a 0x3ed44728c6719f2 0x6c400591ed12ce 0x47b44a88003006e))) (q (q (w 0x4ec0d88037002e 0x6c40018019006e 0x646fd89d4802f 0x11541d2800b0006) (w 0x4ee0c281b1002e 0x4ec8f68dfb12cd 0xe9401b800b0006 0x6140d8801708aa)) (q (w 0x2c6fd816a802f 0xc00b8f65074a 0x302c005c1850362 0x644b980178006) (w 0x152c08a413b8006 0x235208ac11107c2 0x273409d8115016e 0x6401b81b11316)))) (q (q (q (w 0xc00c8cd30006 0x4ee1078162816f 0x6405b8f451381 0x23c4d340b78006) (w 0x2de0018019016e 0x1cbc380840b00b1 0x1620d5c6730006 0x27c2a3888719e6)) (q (w 0x12940d8865b1ede 0xc00b872f006e 0x16605b80370b9a 0x5e02c80171805) (w 0x15fc02ccb350005 0x5e001801703a3 0xa5a063c115018d 0x45623e91af140a))) (q (q (w 0x74e332852f1acd 0x4540e986cd018d 0x1ac2063c65b0b9a 0xcc433b80b51672) (w 0x7440014115856e 0x2dc00b80c703a3 0x158200bc0370362 0x5e00b8059011e)) (q (w 0x1660478f451349 0x345c20787710fe5 0x1dec3c08a030ffe 0x1fc08880390326) (w 0x25f201cc4a50cb6 0x5c0018f65168a 0x35745418cd2816f 0x2c226829d0092))))) (q (q (q (q (w 0x6400b89d50e4a 0x6ac66940c78006 0x5242e7909511aa 0x6c401b80c711e6) (w 0xe2063c0030032 0x6ac437403987c2 0x2dc00b803911ba 0x44601b80c70362)) (q (w 0x6c40638039016d 0x37e446d4039806e 0x9542a3867c816f 0x1cfc083813521ce) (w 0xa748c68d5d023e 0x6ac47d86c70092 0x1fc005836b016e 0xe400187250362))) (q (q (w 0x196c25286cd1f6a 0x44401b81b1018e 0x4f42e184ea8073 0x2ff45bc863f0c86) (w 0x1fec3c28a0315da 0x23a414b844d1006 0x3ed401c847d133e 0xdc063865b094a)) (q (w 0xe600b800b0362 0x644ea87271381 0x12601c80170006 0x10fc0a4872711e1) (w 0x2a0c36f90a10b86 0x6c403f857f0e4a 0x28bc01b8049094a 0xc00580170072)))) (q (q (q (w 0xde39d813a8017 0x100434b8b850889 0x645a289d48073 0x5c005816a8093) (w 0x11a005c003168a 0xc7c05040178256 0xc2ec889b22ae 0x22940c58b1d0016)) (q (w 0xc2ec88bd02be 0x1c00580a702ce 0x5c0c588da808f 0x22ec54d834312ca) (w 0x1c00580a71776 0x11c36680030e5e 0x57c452401782ce 0xdfc4a840478bb2))) (q (w 0x129450b80470e7a 0x29c37e808301f6 0x20e00180070016 0x23cc1bd899312b9) (w 0x28600c88b313aa 0x176402391811205 0xc003800b014e 0x8f))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,16643981365),(2,1491011),(3,14429388853),(4,129757539770420),(5,8053497881),(6,9408956494004786176120),(7,1153045214564442257),(8,106115153993800),(9,14161658060),(10,9187446923794593243177),(11,9371662127762411790376),(12,2040039),(13,63475837256996001871011892),(14,255041945181172799619887079432),(15,15975150599754777567237),(16,153933305790469),(17,446468079780823724670288953215687047266320),(18,84634842762101855451463685),(19,68009715129624356646543510),(20,4612122919274128392221),(23,515045625116864774940935815313),(24,55314185976978668372869145),(25,12953264180),(26,123707407442073),(27,136904298455197),(28,9445881507353288368311),(29,136901613223976),(30,7181353014),(31,172881056634355380324332343279085395582996),(32,59243416400319521383055493),(34,60753097768653432214167576),(35,633873057370002958608939524136),(36,16711139430),(37,1261048030455603207),(38,212947147625596995554257289220),(39,314473343895708086082403016729),(40,129659876868988179732037639),(41,7674638256168252833927),(42,549710364954077981220312350760),(44,16710893640),(45,38219808106123012211099813100884451369),(46,17114521721),(48,896320791733747847),(52,29233154995240032919045565305617155745198672855044),(55,1261038134314082312),(56,76170222711481077169332276),(57,136896378830872),(60,10268876934),(64,548888),(65,76772619257128336566427688),(67,79723788034088),(68,51510160965147787008143367013698682896),(69,84121834545192),(70,138548733771828),(71,201),(72,9150274191577006022776),(73,79723788017704),(74,15503564852),(75,100060390408216),(76,314467903397401870129397481532),(77,2398346968101550211089),(78,138546787188760),(79,31133418946813199529615377),(80,9372067472619931885592),(81,968387183273828502),(83,117655797940248),(84,7379382251952721133609),(85,900803498022608937),(86,41209800226411852443926134648843935864),(87,9408956494005188894840),(89,11806461199907992092717),(92,15237474523479363805209),(93,68177841971287),(94,1728750012462785400515650242660890895220494952491670298652),(96,1013428127752880263),(98,136903559970902),(100,14462598659850004193286),(102,71938096854073946101915783),(103,968374534258720808),(104,113945944449108413187104799),(106,37782769222615993248432136),(108,4464575984432985858073),(109,9445872512800296140920),(110,4095636594410358448172),(111,869295895099056180),(112,2765616387828734504866291245387716078613962872),(113,4665503919204469264050270221099049),(114,1121506263210393624),(115,4665496491564233520230229093826705),(116,628943060570866151695617171481),(118,869295894159401012),(119,560806444330315277978652228222634265223197),(123,28412155085388391460806675),(124,3579091728798478155793),(126,8486403099393105141824),(127,983009018693486864887382687748),(128,9187347844602723565622),(129,11990775497364351410180),(130,968374535534575763),(133,15680200893643912306729),(134,945875655210623438293335089160),(137,6510911005433407482528833294639129),(138,633902075389941714314476101777),(139,29319919442339125835145233),(140,65894131807252909323853960),(141,16845537413),(142,828752501658509364),(144,6936696435076882391092),(145,2398346968101550194705),(146,10000425012),(147,55616491349508640773226512),(148,67103315804719526932676632),(150,29319919527911915526496276),(151,7563957790077264994440),(152,10268876852),(153,6936777500419930759220),(155,69520023849412203476451368),(156,10000310324),(159,77380403053824953730343032),(168,1012754948353606347544638758937),(170,139104864944248),(173,8781690634858846077128),(174,212945636025492529259076435972),(176,572004985794428959),(177,140752589160607),(178,87421443301508),(180,38386973769913285627600913),(181,17046683720),(182,5030577384014900443416787589210121),(184,46525434239458636523518809937241514009),(185,16980386007),(186,119860794851473),(188,572013784035090505),(192,1040455223410835663),(193,1153052360450637997),(197,38386973832963681350492189),(199,3800452665380647936007),(202,13490487460),(203,38387453524891682856165417),(204,562985691509088278),(205,1000352270494106844472411521053),(206,569500176397105868537657303093),(207,2854842504997494194848126569914335761137090606),(208,1441221704109490231),(211,14429708311),(213,1139497025441013801),(214,140204712845364),(215,14429691956),(217,103366375186484),(218,15168389326),(220,549702807765541161659186462852),(223,21103948867120188807617410311779491865),(225,1445703313504264223),(226,75262753542985515677433884),(227,119861197521044),(228,9150598493086072537208),(230,9371981927318366920809),(231,12483698833),(232,8053850165),(233,38387342844427242545274953),(234,10478448742390829391884),(235,127008761323727),(238,12013690932),(242,1153061706769203359),(243,7932964730244871258176),(249,6715331001492959576080),(251,14352044306644888641580),(253,828753601908244520),(254,57429880105955486069825671),(255,8301967165713808564359),(257,563003285842878534),(258,69520023849412203543560232),(262,74959230559257430934028343),(265,1148544912935420097),(269,1153045214094958751),(271,93700532710768611361742873),(273,123155570753623),(276,1035951067718557792),(280,1148544912665772072),(284,1400689310483095607),(285,15503646772),(287,801735851965055028),(288,37782769078483210838540293),(290,49187358565168813515078392299078606852),(291,76170259600465075204685864),(294,11073388584),(295,707144865218076712),(296,11611185204),(297,11074052148),(300,435582533303392589543607963695422059651101),(303,819690320177823768),(307,10847144907794660253702),(309,100617059360808),(310,96218475716648),(311,69520614172237559587872873),(312,100616522227752),(314,12282175540),(316,136901614051380),(319,819750800901324841),(320,7933032297433958424721),(321,1035923583015108649),(324,168797668231353639991157475904853425307652),(331,99135717629532080812924953),(333,17114652807),(334,1148554808070226079),(336,113950667378609957139570713),(338,6789194543930004275240),(339,828759099600830504),(343,828759099466383400),(344,4685936918815461417022),(345,16711688244),(346,307041168527758110209454997532),(349,4685968447312595968073),(351,1265580220942393389),(352,12483674284),(355,828760198978109492),(358,968340445237420057),(359,8191322758108935544991),(361,5030532801247085610380912419717145),(362,8338811121962176454804),(364,4259615213976105121872004117032728697103548447),(366,4464440867097980248089),(369,172881056634402424161482288064028697894916),(370,1585320400987480137),(371,1945612220541706319),(373,846777896961998900),(374,1052357243690982083009507156015),(375,14647043593583743614985),(377,572010485164548127),(380,12349120564),(385,963871485595402292),(386,136901614297140),(398,9298023808193461977243),(399,11879702568),(401,16980123825),(403,8486403077402872586264),(405,9445881521648483180752),(406,53171655395067583412431608611286155295),(409,113945169672346519912833049),(410,12953460776),(411,11879456808),(413,9150449853405433364521),(414,12282388532),(415,12550823988),(416,49185168260543073919267541683194372104),(417,1135044007576961048),(419,62568921770066171340759190),(420,81922609938484),(421,101167016222772),(424,1139528366891671624),(425,3579091739246523285552),(426,29319845655362830996938769),(427,139103724822580),(428,103916265316404),(430,101715899752500),(431,1010196854899879905402200621122),(432,846774597487591476),(433,846777896022474804),(434,106115287646248),(435,101715093651496),(436,101717106917416),(439,31132238211059700178690070),(444,31133049917342388060495894),(445,16711606425),(446,124258908332187),(448,569519521387309359252769136775),(449,139104194527408),(450,57128534202866953104949288),(455,1139537163924217958),(456,101717107744820),(457,842263300809064500),(458,139100906020916),(461,1117019715812384888),(467,136902151184436),(468,1585335794821455903),(469,139100905775156),(470,14094114868),(471,3837359664329499680776),(474,16711360552),(475,103915527053364),(476,1121514516997251124),(477,140754199961652),(478,1148536115768320150),(481,2150098845719558013830939430526982),(482,12819341489),(484,1396185707164606511),(485,103365100068916),(486,1017926228882333748),(489,1148524020133707828),(490,38386973832963681350393873),(502,115461875507252),(503,9371770232298968088628),(505,139100905914420),(506,828762948495392820),(508,1013416031379775540),(509,106115556941876),(510,14094147636),(512,140202833731774),(514,968361341596360756),(515,1139508573870653492),(516,109959283499049),(518,84121633194036),(519,99143871166973854233985028),(529,1720444883556638767),(531,1720444884026351671),(532,1153061707440578720),(533,13154754612),(535,1040439826086699060),(536,869299743725125656),(537,106115691282591),(539,136349643415576),(543,3468379737509561810952),(546,140200551833772),(547,140202430685341),(549,1135012671898640540),(551,1148555357825917087),(555,1860056472474886199),(556,106115154231348),(562,14429692037),(565,7674624745370176069774),(566,2287643984011888607252),(567,9408956492909435781240),(569,1139528365683712054),(571,1139540461251690660),(572,74962182358064795186700327),(577,109411205955716),(578,123159664394264),(583,118210654609460),(584,136902620020800),(589,572008834085126199),(595,4612122911576070422557),(597,1017933926738911284),(598,1153045214564425873),(599,7010587004609718640775),(601,1134989028707237940),(604,77078282130749906077515828),(605,4464580475937112907807),(610,1035945575865450695),(611,869298640253255708),(612,1646745),(613,81922609283096),(614,140202833797270),(625,5030569956374111162170948427956249),(627,8301904114219379490868),(628,140754199715892),(630,42373564366741046240971477182202290228),(634,71939609054679745840750600),(635,139103322161238),(636,15053020595190753755202),(639,14429659188),(642,154487222747158),(644,1585335794821365789),(646,10201137176),(649,7932924208295196221575),(653,103366374359080),(654,58488567378209362339718681320772435999),(655,1139514613868953628),(658,623991299749632836744430034969),(659,828762946682650664),(660,67102504287595721525436558),(662,1585320401457242185),(667,49183545378065376905500901325257498645),(669,31132533327431984753090580),(670,9408636702147627589684),(673,591805161882311353947127013526),(679,4685909894469454848025),(681,15503933645),(682,262472305868950137102397882384),(683,109411407282228),(684,71282427402458384919758670520064876564),(686,14093951028),(689,1139534415145148502),(690,100615582687284),(697,490934144717930540),(704,1067469123385524276),(712,76473819184913245789143092),(713,126457260597391),(715,139104194666704),(718,4021795574921199894572),(720,1139534415145410646),(723,62871669760841433184608308),(725,1148544912935469256),(727,139101174472756),(728,869296436532379672),(729,999919527893885082),(751,9408623198495705374772),(760,5172628535200966648382453318885384),(763,1153061707037786271),(767,124257967702056),(769,105563384512576),(770,139104932274216),(772,139100570230836),(782,9445881507354026573984),(783,77380587476217597977329704),(787,572010482681241625),(792,16710533160),(793,129755525840936),(800,77078171409736024206540852),(802,15503237160),(804,106115288719412),(805,1022420481855356980),(806,106115691372596),(810,1040455772629491847),(812,1148544911391768617),(821,391851652166107144),(822,544992733879058492),(824,200118431744044),(826,495228912380657396922425835560),(833,14698094644),(838,1002816059322052934992117514246),(839,138555176222816),(846,9445881510652964102334),(848,76170222711448091618607144),(849,8053940326),(850,1144045712428351662),(851,9445872506201481707572),(852,950360687451996212),(853,16711123008),(854,846777896961212453),(855,515044718533180521813973803150),(871,633896634670517785849616531606),(876,140754199961753),(885,2398346971949840908296),(889,7932928714643803881604),(890,1148541614467678398),(891,10537312308),(892,140754468323380),(894,136896043286552),(898,828752501322965044),(899,855785096552194183),(900,127008761045032),(903,14631452878),(904,9334597495682864062516),(907,140203236532430),(910,3122248619648405979245350634697130091508588562),(913,631412290081838163164841181236),(915,17114800353),(916,12483698728),(920,292768064666525718),(921,139100838363200),(924,1480779323962796200058800211902473),(927,1679524),(930,1751936540138848260),(931,11437553313091718209561),(933,1337638912679927846),(934,65967969625543085155113219779864010777),(935,106115154288692),(936,1823994134176776196),(937,1842008532686258180),(941,31435871731111196889497625),(942,38387195238940657437827097),(944,572010483352567839),(945,1769972931565568044),(946,136904298733620),(947,13154541620),(950,3481873),(951,3547409),(953,77380034145960678720454801),(954,19949194611137382822494212),(955,15168020532),(956,1139528366354800704),(959,3449113),(961,3514649),(962,3547417),(965,3350811),(969,3547421),(975,16711360564),(976,7647018130941633363885791708913672),(981,56221839806624734437081128),(982,3481897),(984,3547433),(985,14352044320389790793794),(986,1135033558257049705),(987,1783483730447679532),(988,968382234062151812),(989,1819512527466643500),(991,14942340130748496445506),(993,77077507516134644034158792),(997,16711606324),(999,37782769078483210838769672),(1000,792724803009544232),(1001,614073271440214840638880809057),(1004,3547447),(1005,56221839806623085169639464),(1012,3547457),(1013,136899399221272),(1015,140752589611168),(1016,3318085),(1018,571992890830938134),(1022,3449161),(1023,3481929),(1024,3514697),(1027,123159664861280),(1028,1441187618913329169),(1031,67133275152251083079786674996017242141),(1032,1441187617906696221),(1033,4685909879623765975069),(1034,9408807859274566238248),(1036,3514711),(1038,4686035998006323879967),(1043,9371914350785645805694),(1048,963854438668599336),(1050,15237479035874883067945),(1057,15089999660526313381934),(1059,1148541613729366175),(1060,5571380628855558709256),(1068,423386195674996755),(1072,8080642276071874658451),(1074,3416445),(1076,118211594543254),(1084,9408807838931856293928),(1085,725163654659670032),(1093,1585320400450560031),(1094,108210962388052655999623236),(1100,1035942826683719814),(1115,206716307038281),(1120,16710631448),(1122,9297717512285737893918),(1126,15101255830),(1137,139104932274228),(1146,117658012811350),(1147,117658012852310),(1151,5866771763054439981108),(1152,8032705751221024315005589015511069),(1154,4685909891719199383577),(1159,9408807852129016660127),(1162,1441221704109490207),(1194,1117012568181407864),(1200,22065294554938933353062420),(1204,572008833883758614),(1216,9150409303414520447096),(1224,123709756727431),(1225,69824827285535),(1226,423386198627786759),(1228,1116972980930379896),(1237,732948758678933967724783665156),(1255,314468205850118613582657953800),(1268,1441187618913443871),(1269,140202833338525),(1276,3579060201952221798408),(1281,3383639),(1284,3383607),(1286,154485544902678),(1288,1720444883153903647),(1298,17047003262),(1300,2056340),(1302,3468379737512246435871),(1304,3383679),(1305,689133764974657566),(1312,9297884160865784561694),(1317,9150310206077084893214),(1318,1585335794821341257),(1319,11806488200064608313361),(1321,15503909071),(1332,9445881521097653362847),(1333,9408668240540568117398),(1337,9798992004),(1338,3514721),(1346,123708817023136),(1349,1400655222267109407),(1355,122609976516767),(1356,436896997912944662),(1359,463910897484767239),(1361,17181941948),(1365,262470492037476332793191841836),(1373,1761428),(1374,89464311009554755215458329),(1390,17613609744133712665672854680073576454),(1396,16980582625),(1398,3383655),(1401,206716306792489),(1403,1679508),(1405,227055460081686),(1409,140751448563901),(1410,170978420703292),(1411,154485075001366),(1412,16711139452),(1415,22065294554938933353062422),(1416,8080520668986331078804),(1418,1121498015665127448),(1419,14094073989),(1422,138548666081304),(1424,1396185707835744294),(1425,14430011540),(1426,292768064666525734),(1427,571992890830938150),(1428,2629929),(1432,11806479192864413949969),(1433,1441220604597764125),(1434,2072825),(1435,1441221704109391903),(1442,2089209),(1447,31435650392705809278091272),(1451,210560637919270),(1461,1441221704109449264),(1464,572010484359241759),(1470,572008834085085222),(1473,3579091739246523301948),(1477,9408970011955728621740),(1479,1687700),(1487,67102135271649454511538321),(1490,4685936901222000156713),(1495,31435650392705809278074888),(1498,14610298737421724516418),(1499,2398324448454548594696),(1506,31435023117833409453539336),(1508,2398355975300804952081),(1510,4685909891718998056985),(1513,1148538315932352583),(1514,38385793097212930845515784),(1515,2287643984011888607240),(1522,11437274089914821238809),(1526,1720341),(1534,1261048030589820950),(1543,7674633752569565028488),(1545,100615985537171),(1546,77078245336349749439611014),(1548,16711950520),(1550,123709756727494),(1553,9150553435095270719608),(1556,9445881521098324369567),(1569,1585335794821480477),(1580,1148541614937055377),(1581,1035937873579024425),(1587,140201625657503),(1594,8301967182756440096913),(1598,139101174227101),(1601,738676660283441285),(1612,9187302795410767290516),(1614,9298194926832661831741),(1615,9298059818841827450941),(1619,138004548583588),(1620,9298194951023394496617),(1621,9445881505701738938527),(1624,8486403093895547002934),(1625,1153061707239055532),(1626,7121271975400583823510),(1629,15089828501747556081668),(1630,1441220604597739537),(1631,8486403079601895841820),(1635,1148557008704381135),(1636,7379517371482253041727),(1637,1040441469917642804),(1639,3579091739247999639577),(1641,138553900974133),(1644,14647012062339038109700),(1645,1720444883154198590),(1646,139104060145843),(1647,1261030437598470149),(1650,1148541614467727495),(1653,572017630178148407),(1655,572010485298987070),(1656,1396149973036507155),(1658,1585336894333083677),(1665,108313439338637),(1671,9150589481488032718968),(1678,869283249304879120),(1682,9150553421901131186296),(1683,210015244132399),(1689,106397573658627413568462856),(1695,14899929111),(1697,9298127387684947132540),(1710,14631420108),(1716,1441221704109383721),(1724,122406174390860263425384454),(1727,1441221708136063035),(1728,19949194611138482535448580),(1729,108312969494662),(1730,1441220604597854239),(1731,99135754568056224505602065),(1736,544992731194376212),(1742,7932955736241568268447),(1747,17114833084),(1751,14905446628855839596585),(1760,9150287690829337731133),(1765,238048629997628),(1766,122060220711062),(1767,572008834085142588),(1771,2398355985746165399560),(1773,1139540459775164573),(1774,227053312335894),(1775,140202632290476),(1779,15237582615368918556697),(1782,9445602264933595340945),(1785,16980435108),(1788,2089213),(1789,17114800312),(1791,12101951378659562012680),(1793,1396185707835744278),(1798,122408425186410819356295234),(1800,119688342092277903713206338),(1820,7564011834922329342097),(1822,1153061709118038175),(1827,1720444883556900943),(1829,1396151622303997977),(1830,12101960372664677203976),(1834,1612345848116158543),(1835,12102005474083973177412),(1843,213312571277356),(1844,1585320401457192977),(1846,828762947890700311),(1857,9150296695277598728215),(1863,828749752879423623),(1873,15839584420),(1875,15839584452),(1885,1761476),(1894,563003285842878486),(1896,1540278906014588953),(1906,1441187619047546897),(1908,12618144960200965808201),(1909,140204712517791),(1911,1153061707238989983),(1918,16980590817),(1925,68009715161149554038136982),(1929,1153061709118496990),(1940,1144031963700273247),(1948,1761413),(1954,2040033),(1959,1253509),(1962,1761481),(1964,14899929286),(1965,122060220809351),(1967,14899929223),(1970,2040001),(1971,314467903397401870129397424169),(1973,8523395679382683246727),(1974,16980394148),(1978,1261048029516054545),(1979,14094147737),(1983,14093884482798926438455),(1989,140754468626620),(1991,1720444884026400823),(1997,467994533489602041545992814728),(2004,1794196),(2010,31133418915280303409061913),(2020,11437553330685045162015),(2026,17114652870),(2027,15235317908),(2028,1261055726500126728),(2029,193520556818509),(2038,122113314174702019078856733),(2044,69521425950597087591841926),(2059,130857387704455),(2066,1286277),(2067,4685864846374794895368),(2068,89464975227449398050234376),(2072,38387859353261304466300969),(2073,130857387704391),(2079,14905541226988472623148),(2085,1860043277261791305),(2092,20771337592410081520240230993746149422),(2093,2535563670948496279326200072478766),(2098,188570405363750),(2107,14905446628856175190060),(2112,828750302635261975),(2115,16980385956),(2116,140200551743647),(2124,105015642783903),(2130,14905446628856040898589),(2139,141302344679488),(2144,8301863596116719902868),(2145,9150409306713055330424),(2152,9150598493085333971064),(2156,9150337241971252297848),(2163,31435023117833409453522952),(2165,9408956494009484279928),(2168,9297983259302731743356),(2171,140752589529248),(2172,8080394567646874599564),(2199,1860034479222349855),(2200,1153061706232332447),(2208,139104060399804),(2214,512560070679870683213390626860),(2215,3210026233039891406868),(2223,38386604798997516188327944),(2226,1261048029516038161),(2235,9150485859658302169097),(2246,14631420101),(2248,139098422444056),(2250,1851525),(2251,544975689837912084),(2259,3800421132487614603286),(2283,10330568534579856269337),(2294,3800421132487614603289),(2295,2150158270771006118245676664365097),(2296,1585320400316342301),(2298,62871669679760696973426833),(2307,15237582618668124790857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543380 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de44e881d1175 0x31e47d899312c9 0x1cbc05b837b0d9a 0x1c00580a7008e) (w 0x28b44b340478006 0x11c45e88fd06f6 0x3ca400180a1094a 0x2c05380170106)) (q (w 0x1aac0014017800e 0x412c07740478d9a 0x2040d5889b0107 0x6445985cd116a) (w 0xc0058007014e 0x11c00b8b1d0143 0x6ac46a40ef8016 0x1cbc36c895d0316))) (q (q (w 0x2c0538047002e 0xc00c80ef000e 0x3ee001801919a6 0x2040f98083118d) (w 0x196c0e9809f1ece 0x1c00580a70b9a 0x3a3c03c8c988107 0xe8439788970422)) (q (w 0x27c00180830db2 0x1c00580a70b9a 0x11c00b80fb0d9a 0x1cbc7c5407981de) (w 0x4ac4e983d70b0a 0x23cc0ce881d0ec2 0x2c00180191166 0x2c05080b68107)))) (q (q (q (w 0xf5c7c58f768143 0x23944098761118e 0x2de001872f0db2 0x29c0018343018d) (w 0x2dc36680070016 0x1e40418f670142 0x2c0538047002e 0x2c240014017800e)) (q (w 0xc5a280170d9a 0x11e2e6816a802f 0x2c28686050139 0x1e600b86cd0006) (w 0x1c0058047014d 0xc00587ea808f 0xc7b286028107 0x6402289a6813b))) (q (q (w 0x1c00580a70006 0x5c5be816a800f 0x274003807904ba 0x1e00b80470106) (w 0x20c39786d9012d 0x2c0018017000e 0x2c1bd89648017 0x1b340018083000e)) (q (w 0xe0e88003168a 0x1e1b580050ab1 0x2e73485c30f41 0x103a00bc38f13a5) (w 0x2332022c1870206 0x11e75d8f390f72 0x259a005c5510015 0x137203cc95900ba))))) (q (q (q (q (w 0x3572026c191009a 0x1744de40838aa6 0x17447e409793ce 0x1744b7409d91de) (w 0x1ec00540a192fa 0xb62005c85b14ea 0x391c2ea83a9149a 0xbbc254840e80f7)) (q (w 0x1eec3db87f10ea2 0x22dc42d88010cae 0x3be2398964816f 0x33d4706852d0f7d) (w 0xdf42d940fba3e2 0x136428b86f08207 0x1962088c54d0b72 0x16ac2ad869d0072))) (q (q (w 0x42646ce40398e56 0x25b40088956823f 0xf605d803c8257 0x255a05dc0bb136d) (w 0x1744d84135808e 0x16e41af413b9346 0xe365800282bf 0x59e40385a11379)) (q (w 0x156c2f6832b1e25 0x3e3a0c3c72b0e2e 0xd1c160418b8c72 0x34c2af846b2132) (w 0x2c4471c8d5c833b 0x42640fe8a728357 0x6f487c80b50162 0x3f5c16a40b19826)))) (q (q (q (w 0x2c4300918d173e 0x43dc30e8d5c8163 0x275205ac72b0852 0x429412c41b19d46) (w 0x5bc1f741bd81f6 0x74600188e282df 0x40c20e9c00309fd 0x10bc0d241d98cba)) (q (w 0x28cc00182110262 0x5c3118ea70012 0x293c477888f03b2 0x2ec0c2808101a2) (w 0x1fa4339816701de 0xc0c1c886d310ba 0xd4432e80330ef2 0x23400088310992))) (q (q (w 0x26fa004c00303a6 0x400481679bf2 0x2600181d3011a 0x69600183ab0dfd) (w 0xc0d283ab0b01 0xd9c35483ac83bf 0x7860018131049a 0x7be00188e31359)) (q (w 0x48434a90171b05 0xc1d58ddb0412 0x17341eb8dce8243 0xf6c8a641f1883e) (w 0xb042dd85b707ca 0x1b8c6778dcf12aa 0x23640f886ff0dc2 0x37cc75384990242)))))) (q (q (q (q (q (w 0x274447c8623012a 0x19cc2e681850102 0x3d9c3518993083e 0xc0f084c903de) (w 0x1e9c03383408243 0x23e4108904b0346 0x26041c88099084a 0x27c44a865b0aca)) (q (w 0xc2e6823b13a2 0x258c0d983d70133 0x4c40f781d10242 0x27e00181e10992) (w 0x23d404f81d102a9 0xde466389d0813f 0x264c0ab841d13ca 0x77c4b181ff11f2))) (q (q (w 0x3d3c2068275135a 0x2e3c2c585851452 0x78404f880715d2 0xc47a84c90262) (w 0x27c59a8978813f 0xcc04681d30012 0x18f46ff40098006 0x2c842ff8739084e)) (q (w 0x33c43618d27056a 0x20041b08b6b0166 0xf5c3f487d91462 0x19b442e885310b6) (w 0x266c32b88b7009e 0x26bc00488bb13b6 0x93404b841f011e 0xc255408d8006)))) (q (q (q (w 0x1c242ff918d0582 0xc311809514a6 0x23437b88da813f 0x27c65489d3009e) (w 0x26f44ed80091176 0x236001808f012e 0x82c0d5865513a5 0x225c55e8a730582)) (q (w 0x8f41288253067e 0xd8c175864b149e 0xf5c20287e90f62 0x41c33688db10ba) (w 0xcec32e81bf15e6 0x107c47d808d232e 0x266c368836b0c4e 0x2445d845513b6))) (q (q (w 0x23c4d78097137a 0x39c0e3408d8006 0xc0bd823b0502 0x5743cd824481cf) (w 0x236c66f881101f6 0x225c0c880f501ce 0x1e143d88a750062 0x34400581070fd2)) (q (w 0x1fc8cb885d10b6 0x32a44e982470da6 0x266c04689650476 0x2445d845513b6) (w 0x26bc4de8575012e 0x214a046c003011e 0x5c4d788b7240e 0x3bc11d808f0b1a))))) (q (q (q (q (w 0x163400488bb120a 0x120a090c003011a 0x3f5432282310af2 0x2bca0d1c0030536) (w 0x3f5429c81a30542 0x22ec06c80170b56 0x279c046858d0012 0x71e04789af0242)) (q (w 0xcf4535834b21e1 0x34cc0b841d18006 0x7441b4807f05ba 0x1e144008a7511f6) (w 0x22dc42e885b0666 0x8ec00b8ca9094a 0x23c4d781c701de 0x2445d89db1336))) (q (q (w 0x4844f3808d0b1a 0x33c438e408d8006 0x1e145b583c906e6 0x19b442e87e90fb2) (w 0x27a090c41f0da6 0x5c64d787b50cba 0x337c8cb8109016d 0x274c1238d2707b6)) (q (w 0x109459b89150166 0x1fa43c28a310476 0x21744298965118a 0x26bc0b886d30242) (w 0x25c0d78f5511b6 0x276c4cd88bb137a 0xc04684550012 0x1a148198ed08167)))) (q (q (q (w 0xdcc3eb82391032 0x26bc06c80170c46 0x53c20f858d011e 0x2de00488bb0166) (w 0x26bc0c380d9002d 0x163404689c9011e 0x279c00488bb0166 0x9c4736408d816e)) (q (w 0x41c259845d1b22 0xda428d852707ae 0x1ed4369885d0fd2 0x163404680ef0476) (w 0xc00488bb0166 0x6440158044816f 0x1fc14b9197094a 0x216c400885d0f0a))) (q (q (w 0x23c4d740458da6 0x5c3da80b7008a 0x163404680ef0476 0x266c00488bb0166) (w 0x1c1453940458006 0xa9c15780570966 0xd94126833505f2 0x236022897b0006)) (q (w 0x15d44ed800b0111 0x28c4086825d0fb2 0x40a455e82c510a6 0x2bcc42e87b100fe) (w 0x272485b821a8113 0x9743a388fb0112 0x2bcc42e87d912f6 0x347437b81aa8113))))))) (q (q (q (q (q (q (w 0x23ec46d84c7112e 0x266c31381bf0016 0xc579857513b6 0x1fbc0378a408167) (w 0x294c05989c9216e 0x21743c2808913a6 0x26bc0b8807f15e6 0x1144bd88bb011e)) (q (w 0x2340048097137a 0x19241a58d428113 0x2244b2833d08b2 0xc022897b137a) (w 0x3dd400788968113 0x2bec4e485c3216e 0x279c3c280c71bce 0x2bcc109885d10a6))) (q (q (w 0x1a8404789af0a4a 0x1c43248965029e 0x224022897b0b1a 0x3e00180091176) (w 0x3ec0d0880f08c1 0x1cdc30f4045883e 0x29d402288a700e3 0x216c44d87e915da)) (q (w 0x1b4c0d2885d10a6 0x22c419388b30d76 0x5cc339809f1eda 0x22f445a8081049a) (w 0x22bc04788ad00ba 0x2400780030002 0x33c26585268113 0x22bc04488a506d2)))) (q (q (q (w 0xc00780010012 0x28c40c583708113 0xf5c0d087df1412 0x23620f804f04de) (w 0x233c046807112d9 0x3db44d386bb034a 0x2241268673013e 0x26a400780010276)) (q (w 0x99a046c003011e 0x3ec1b887a30096 0x1c44504877f14ea 0x1f9c65f82290cae) (w 0x117433687df0fc6 0xc1b58005083e 0x1fb4177840e8097 0x168c3d98bb5093e))) (q (q (w 0x33d48f8810f0212 0x1c54b81e7111a 0x239c576880114ea 0x1b4c313885310b6) (w 0x25d407e897312e2 0x23c2ba804b0a3e 0x27c0b9836b000a 0xf5c0d2849d0912)) (q (w 0x1bfc2d783f305c2 0x19cc3198f6d0d76 0xe0a003c003049a 0x136431f85470d0a) (w 0x2bb440085a3093e 0x214c42d8a97104e 0x73425d88b7013a 0x16bc00380a10362))))) (q (q (q (q (w 0x1bfc1eb83f3063e 0x18cc35d8489093a 0x4339809f1eda 0x23c02e8575049a) (w 0x224007808d0006 0xda43dc83f4800f 0x21c3e8404b8006 0x21e001831f04da)) (q (w 0xbbc0db801f0099 0x33d427c8bb50f16 0x344336841923e2 0x29d4400885d0f0a) (w 0x29cc079895110b6 0x2bb4400888d010e 0x2c429885b110a 0x231c4ad8cb1116e))) (q (q (w 0x144ab895d00f2 0xf5c2d783f30096 0x122424e81a50dfe 0x27c7b686330d76) (w 0x93400081730ce6 0x2e001808f0aea 0x33c293834b0691 0x7e001833d06d2)) (q (w 0x3c003803d0015 0x124c0ca40078112 0x3c003824d06a2 0x3bac4df400b8006) (w 0x1de4725804511de 0x1fa43ec8aed14ea 0x214c42d85af07e6 0x22dc37f88d110ba)))) (q (q (q (w 0x1aec36083fd0cae 0x37cc7b689b3002e 0x2ec12685630ce6 0x3c00080071306) (w 0x2e00180890016 0xda419e824d0709 0xfcc13580030a36 0x1c00580ef0a36)) (q (w 0x22b2003c003001e 0xd5a005c0091eaa 0x182446740178006 0x1b4422a804f0676) (w 0x11600189a906d6 0x12e39b85af1545 0x5c62d804512da 0xc02e808f02d6))) (q (q (w 0x1c00780090016 0x340c07582368017 0x2a4141840505ee 0x16c030889914e6) (w 0x127454b82cf01c6 0x47c84c817b0aea 0x2c8c022c003067a 0xc19e8407009b)) (q (w 0x15d454b8f5a809f 0xc092813914e6 0x9441ae859080b7 0xfcc02d84770dfe) (w 0x49409c8a730a26 0x344018817b009e 0xf4339812b0022 0x2694000813b12fe)))))) (q (q (q (q (q (w 0x4d43698957067a 0x14347aa8ccb18b6 0x3c003800b0012 0x12c453400b8006) (w 0x22f400b88b303b2 0x11c2008c00300ba 0x1cdc19185af0b62 0xc600188a50862)) (q (w 0x226c07d88110335 0x35a444e804f0dee 0x133c01888a701a2 0x17445e88b50102) (w 0x29d442e87e90c16 0x8ec32e86d310b6 0x3c0018011114a 0x4600480070016))) (q (q (w 0x2400881731161 0x40fc3364011801e 0x102407d8811214a 0x35a442d8a75099e) (w 0x1974369885d0fd2 0x192432684708063 0x6ba01ec3230b5e 0xb34008404b8006)) (q (w 0x1822005c0070016 0x23bc4688c7d0676 0x1b441b58627037e 0xc0008983115e) (w 0x13e51481a48023 0xc48cb88d1020e 0x1cdc01e40318002 0x4407780310ef2)))) (q (q (q (w 0x2ec00088af000e 0x23c00783510ce6 0x59c00180090016 0x1e00780010016) (w 0x2c00384f71365 0x1c2000c00f0002 0xc31840078006 0x2f5c0d388fa8017)) (q (w 0x9744d7807f17aa 0x22ec00c89d30016 0x107c00089e30012 0x279a007c97b011e) (w 0x44f1800f168a 0x47b289e2801f 0xee400a86f28023 0x3c4b2833d060a))) (q (q (w 0x44f1800b0022 0x2c45c400f8006 0x26b2008c0010012 0x3fc5da4015966a) (w 0x1dfc53a8cdb23e2 0x1f9c084810f1462 0x117401f87df0fc6 0x69437f88d907ae)) (q (w 0x3db44e886bb0562 0x25e420f8673013e 0x7c002824d13ae 0x2794001808f002a) (w 0x7c0058963035a 0x400780110006 0xc12680068023 0x302003c00f0022))))) (q (q (q (q (w 0x3aec09289990932 0x464e38abb1e72 0x15d4000800b000e 0x248c840078006) (w 0x2c9a00ac00f0002 0xd8c11e853b0786 0x52c32d89cf061a 0x1fc20f825d17ae)) (q (w 0x3374356401f8006 0xc00f81070a76 0x6845948536803f 0x236400f83d7007e) (w 0x107c19d8bd70c12 0x275c004836b04ba 0x544bc807f132e 0x196c0d689e50ce6))) (q (q (w 0x26b4007801713a2 0xc0038001011e 0x151c0e786b2803f 0x23e42ea8b7109c6) (w 0x25540228ddb0d36 0x450411f84990dc6 0x1bdc1d5848f034a 0x544bc860b0012)) (q (w 0x196c0d689e50ce6 0x26b4007801713a2 0x258c19e8007011e 0xc60018001003e) (w 0x25540e78547005d 0x1b84371849916e2 0x279433986ff1646 0x5a444a8003035a)))) (q (q (q (w 0x1c00488f90466 0x23c4d689790c16 0x101c01881ad13ca 0x400f8963067a) (w 0x1622017c003001e 0x101c017803d808a 0x23c00385750012 0xcf400780170c16)) (q (w 0xc000801f12c6 0x33d48f881bc805f 0x1f9c41982e7021a 0x1e0c3c28a310f5a) (w 0x17632d877b0f02 0x5145c182b10511 0x23e2038c5d5084a 0xbc1eb8071007a))) (q (q (w 0x64c5fe8107080e 0xc446c805d19be 0x274400f8963067a 0x240d6801713ca) (w 0x265c4eb800f0aea 0x25e4305800700fe 0x404789ad002a 0x15d400080110006)) (q (w 0x1e0078b350006 0xc2d784550e65 0x400780070023 0xc7c3ed8998800f) (w 0xd2c1f98395024a 0xcf41b4851b0a4e 0xc126875d12c6 0x3c6f989d0801f)))))))) (q (q (q (q (q (q (q (w 0x421a007c003049a 0x3c4e38003049a 0x1c4dd80091172 0x1ca2007c00113c6) (w 0x1c7c6d380db072a 0x27944f180030ce6 0x3e0008979001e 0x5600186f7009d)) (q (w 0x1a341e1903f1b9d 0x1e144088d690326 0x216448088330fd2 0x275c2e689950e9a) (w 0x55400bc07f132e 0x26b4339801511b2 0x26ec00488b9011e 0x44bc89e3000e))) (q (q (w 0x1a6c2cb400f801e 0x1b84353918d0ab6 0x1cd477e86f90d7a 0x278c00789c70ce6) (w 0x278c00880030002 0x3e00580018002 0x3143ae87cb12c9 0x1a3c00c89d3000e)) (q (w 0x44bd80091176 0xeec29240118006 0x640478725135e 0x22ec0038001018a) (w 0x1e001800f0012 0x1c4f38f650021 0x2cd400040078002 0x20c44574001800e)))) (q (q (q (w 0x8bc33a40078006 0xbe41538205055e 0x27c19a87410fde 0xd940e9808f049a) (w 0x74c21b40098006 0x126a003c001000e 0x1b244bc400f8b9a 0xd8c1eb800f0023)) (q (w 0x934000813106ce 0x1c00084370006 0xa9402f81a8801f 0x12741688a730116) (w 0x4741f6833f0822 0xd8c35482c7006a 0x4376813106ce 0x121421b8003049a))) (q (q (w 0x1c2c68001001e 0x3e0198436800f 0x1e0018001000e 0x200ac3e91749) (w 0x74c47b401f8d92 0xc47f402f8002 0x6ac2a187728063 0x122472b8652806b)) (q (w 0x18bc34a827b181e 0x26b401a8359076e 0x2b431182110992 0xc09880310122) (w 0xc1298c82806b 0x130423c8b20807b 0x13e1b581ab0a86 0x122432985471c99))))) (q (q (q (q (w 0x1a5413d8c0f051a 0xd641db845b0c5e 0xdac01a804f07ae 0x1bb4381860b0e86) (w 0x13244d6841f0002 0x29cc05686230422 0x4c40188091007a 0x310c4e888d90006)) (q (w 0x1f643fe8a751ece 0x23e444a813d0fd2 0x21dc4388875135a 0x3dfc36483d512d2) (w 0x13244c985cd083e 0x4600080110002 0x170c8688e830b31 0x236201ac2210c32))) (q (q (w 0x9748328035002a 0x26b420f89d1094a 0xc3418d5d0ab6 0x409480b840c806b) (w 0x186201ec0030c46 0x58447c821521a2 0x1a4c01e88d907d2 0x132400f8001006a)) (q (w 0x2bdc3418d5d0ab6 0xc00882230262 0x4400f89788023 0x421b8007005e) (w 0x460ee8860800f 0xbe2f785e50105 0xc000800f000d 0x1c8c0978174800f)))) (q (q (q (w 0x5940188a73010a 0x824098853d09da 0x29a007c003088e 0x118201ac00309fe) (w 0x3f6c6c282e523de 0x173c76687df1052 0xdac0028807225e 0xf620e81570b1a)) (q (w 0x25e4772800d1129 0x10740e180030066 0xcc4bc803d13ca 0x426489d7135a) (w 0xc5400e400d8006 0x2c9200ec55100fa 0x196c41a403d84ba 0x444555404f894a))) (q (q (w 0x1f7c43187fb1022 0xf420d8415009e 0xfa401482030b96 0x7444a800f11b2) (w 0xdac002865b094a 0xcc4bc89e513ae 0x28a460a400f8006 0x27447ea829b0cb2)) (q (w 0x4c41b58001001e 0x3447c89e5135a 0xc264858d100e 0xd400688f9015e) (w 0x1c0f0801f13ca 0x102003c001086e 0x21c539849d0126 0xe4c10581150582)))))) (q (q (q (q (q (w 0xc12686f7080a 0x13e40878752801b 0x77409282c6801f 0xc1b280ec803b) (w 0xf63618776806b 0x2ebc40186ef1b95 0x45946c0802b1b0e 0x3444a91770aa2)) (q (w 0xdac002814711f2 0x236420f80010e06 0x27c4e889ad153e 0xc003801f011e) (w 0x21dc03d88f88083 0x1f641f3800d14ea 0x380c39891770fae 0x1402081910332))) (q (q (w 0x23c4d689d706d6 0x4381809f13a2 0x7c46c841f000e 0x1174526905a8083) (w 0x20cc176804f99b6 0x28245768a310fce 0x1dec3c087830f0a 0x275c1b580050082)) (q (w 0x27c4e88179083e 0x7c0478001135a 0xc3c3b180c88083 0x2dac6bf8cbd004a) (w 0x3e3a02fc7e90ede 0x200c43b84db0c6e 0x45946c0802b00be 0x3444a91770aa2)))) (q (q (q (w 0x140a3814b11f2 0x5e438189d706d6 0x44d6809f13a2 0x7c46c808f000e) (w 0x832015c0030082 0x26b48bb84d7001a 0x27c00f808f000e 0xac0c8400d8e06)) (q (w 0x2364020800d000e 0x108c027400d803e 0x1e1451887e71066 0xae0bc877b0f06) (w 0xfc020c10f05c5 0xac00685bd07d2 0x1bb422a841f0e86 0x26b44eb836b000a))) (q (q (w 0x27c4e8808f000e 0x7c4e380010e06 0x343c29480a4801b 0x10f43d582ff1a4a) (w 0xbe415787d3057a 0xd419a8205054e 0x4006897906ca 0x1c4e3818506d6)) (q (w 0x93439f801f011e 0x34fa006c003013e 0xc126873f08de 0x266402a8380806b) (w 0x1dd412787d101e6 0x84033806d22ee 0xdac0028191031a 0x15d404789ad000e))))) (q (q (q (q (w 0x1bdc1c98729013e 0xc126801f11b2 0x222c1309058809f 0x145f289e90752) (w 0x255202fca4d06d6 0x21e4223899900aa 0x20cc02f88f9080a 0x1e0c3c28a090fce)) (q (w 0xd40cc804f0ef6 0x236437b83930e52 0x23c2ba89ad13ae 0x1cfc237809f13a2) (w 0x1c000801f049a 0xb240ea40358006 0x2ccc2099077040e 0x16f43f4879308ba))) (q (q (w 0xc74103404f87d2 0xb0c361908906c2 0x1bc433786710c5a 0x13c419886b149a) (w 0x164c40a884100b6 0x52c2d188f90d1a 0x1bb409e8141028e 0x26b44eb836b000a)) (q (w 0x11bc04f808f0aea 0x1c22a824d0e7e 0xd41f485bd0396 0x13e0018001003e) (w 0xf2a02aca8b17c9 0x18c4cc82850896 0x23e443c8d250b46 0xdac376825700aa)))) (q (q (q (w 0x11bc04f8575000e 0x115400f824d0e7e 0xc00083e90396 0x45dc19b87d080ab) (w 0x64202dc00300ce 0xd402a805b009e 0x13e003801f011e 0x293420a841b0ae5)) (q (w 0x1f9c41986f108ba 0x1e0c3c282bf10ca 0x16f41f4804f0efa 0x23c4d68001006a) (w 0x4dc6ef4035803e 0xd44bc8365066a 0x27c00689e508de 0x271c126836b0e7e))) (q (q (w 0x1fd2006c003003e 0x93439f81c91a7e 0xdac004897907d2 0x340d788d90002) (w 0x26001801f1376 0x266444c8b030795 0x1cac37a8ce51eb2 0x27c0e4800913ca)) (q (w 0x15d4047824d0e7e 0x7c4dd800d1e72 0x1d43ba40098006 0x27e48a780f7132a) (w 0xc1b580050b9e 0x23e40b6866a801b 0x236437b8fa9001a 0xc4e389ad029e))))))) (q (q (q (q (q (q (w 0x35415f8aaa801b 0x95c130805b0322 0x275c1b580050eb6 0x53c54c8ecd0332) (w 0x1bc201ac9ad094a 0x1fa443280690596 0x142425388331056 0x840c684d70212)) (q (w 0x6641b580050322 0x861f485bd029e 0x20cc3788a4d0b39 0x1df43c282bf10ca) (w 0x16f41f480350042 0x68c4e884a5001a 0x27944eb836b000a 0x454c8ecd120a))) (q (q (w 0x26b40038009029e 0x3600f89c7011e 0xa9a00ec0030039 0xcd417c82af21b2) (w 0xc1268365003a 0x7c006802192f2 0xf5c588816c801b 0x1f7c3bd845d0322)) (q (w 0x107c47c8ddd041e 0xc37b814f1326 0x10745068f74806b 0x27ac62c88f9112a) (w 0x26b401a89e521d6 0x211c47c4035829e 0x104c20f841d13ca 0xd46e08730809f)))) (q (q (q (w 0x23c0048001029e 0x93439f804f000e 0x84001801f001a 0x1d2c29b4009803e) (w 0x196c0158bd70326 0x1fc1b5800504ba 0x2362006c003083e 0x8600f8003035e)) (q (w 0x1f7c3bd868d1fd9 0x52c0a0836b000a 0x4f41de849f106a 0x2934733402b8cb6) (w 0x219441981f70de2 0x2f5c3be8785057e 0x279447c802b0322 0x275c1f48015176e))) (q (q (w 0x9742de89ad00fe 0x29347088c428057 0x14dc66c87af14ea 0xdac002819319be) (w 0xc32d825d00fe 0x15443e38318806b 0xa4c30a80fb058a 0x1eb4419810d157a)) (q (w 0x1dec3c087851462 0x97403f836b000a 0xd40c8404f8cb6 0xd62de807f009e) (w 0x35748c686bb0799 0x319c53481e50bee 0x13e001872d0882 0x23e40a38b0700dd))))) (q (q (q (q (w 0x25e401a89e5009e 0x1fc4eb80010056 0x26b412e80070042 0xae004801f011e) (w 0x196437285f30e35 0x29ca027c39b0d22 0x3dac2d185570022 0xe6c8ca85f51a4a)) (q (w 0x1f4c00186230aea 0x8400081cb06d6 0x7c4dd802b13a2 0x4402789e48023) (w 0x241b5802b13a2 0x142008c01f1376 0x1e643a280c30952 0x624084810f1356))) (q (q (w 0x1f543eb87ad0f06 0x23e444a81470e8e 0x143a0821b027e 0x196c12e807f06d6) (w 0x26b400a89790006 0xf2c234833a8057 0x1eb455e823d003a 0x100420983770faa)) (q (w 0x9740c2836b016a 0x34940bf88990006 0x33943e18f59027a 0xac4f285e9099a) (w 0x6141b580010c6a 0x23c4d68009000e 0x271c79c80210aea 0x8600f89bb0022)))) (q (q (q (w 0x16144c885571839 0x844e881810e1e 0x26ec2ba8011138e 0x194a008c003003e) (w 0x8605480570982 0x225419c855f0231 0x17344bc88f901f2 0xae0a789051326)) (q (w 0x1d9c5c586290d65 0x75c2418c15003a 0xa6c7ea86590676 0x8401589e50426) (w 0xdac04a8693232a 0x248f689d10c46 0x2bdc7d48d5d135a 0x1c0c280110b1a))) (q (q (w 0xc37b801f011e 0x1dec34284568057 0x107c0a7819109ea 0x193c607827e809f) (w 0x860ad90170042 0x1a5434983b70355 0x83c44a85710042 0x457c20f88f91792)) (q (w 0x53c03f818506d6 0x279431191950dee 0xac4e3858d0072 0x1c00891ed13a2) (w 0x7c04789ad0012 0x1a4c6ae40218006 0x15c425686b70b5a 0x139c0f480bf0672)))))) (q (q (q (q (q (w 0x25e43a083fb044e 0x188c04a91950042 0x1c00891ed13a2 0x2bdc04789ad0012) (w 0x1bdc00f802b138e 0x16f42a740218006 0x4c08189548057 0x87c34a86930582)) (q (w 0x254311877b1412 0x271c4c988f9005e 0x274401088d90056 0x23c4d6800923da) (w 0x7c00080070022 0x169c6f6402f8006 0xbc7ba88950ae2 0xac4e38741029e))) (q (q (w 0x2544c988f90866 0x8446c804f12f2 0x1fc00891ed13a2 0x1c004808f135a) (w 0x2a14001801f0002 0x13c4bc89931496 0x236401589c700fe 0x248f689d10042)) (q (w 0x1c008808f135a 0x3052015c01f0002 0x196419d85570972 0x2794109829b1faa) (w 0x16340c2836b0056 0x1c00891ed13a2 0x7c04789ad0012 0x5ba003c0030042)))) (q (q (q (w 0x29ca004c0030262 0xabc15382f900ae 0x7ec1e287068023 0xc1388369054e) (w 0xc19e84ae8043 0x6ac05580648057 0x9c13b80d7098a 0x1bdc0f181bb0582)) (q (w 0x9e0018177041e 0x93400e83350021 0x2644d640118006 0x27941c88527011e) (w 0x244dd81b307ae 0xcc4bc81310c82 0xc00f800712c6 0xbc8608484805f))) (q (q (w 0xf5c1c8816111f2 0xcc4bc89e50366 0x4c432080091376 0x7c45c800712c6) (w 0x844cc40098006 0xda428d801d0696 0x1c4b1833d049a 0x210a00ec003003e)) (q (w 0x57c1ee878b017a 0xbcc3b085b90b6a 0x23e2010c5d5084a 0x1bdc11f8021009a) (w 0xcf44cb89d711b2 0x5e422a801d030a 0x44d6823b13a2 0x1c4b18047138e))))) (q (q (q (q (w 0xc00f808f0012 0x60c36786a48043 0xa0c08f86770662 0xbe001833d0476) (w 0xc9408f83010d6d 0x2d3c2a3802f056e 0x57409e80430952 0x2ff447c88950212)) (q (w 0x1d841aa819319be 0x841f485bd00ba 0x275c37687030e86 0x196c03f833d132e) (w 0x8ec4e889ad003a 0x115404780090aea 0x258c4dd8047138e 0xc000801f000e))) (q (q (w 0x1db401287528043 0x3d40a281ed0efe 0x1f8c3f285d302be 0x45c1aa809b0246) (w 0x3e6a012c5511012 0xe3408282ff03b6 0x119461189990152 0x9444a81cf019a)) (q (w 0xd8416083d70d32 0x265c4eb80010726 0x271c00e8185135a 0x11140478009008e) (w 0x258c37b833d047e 0x960018007003e 0x222c6c291ef0659 0x29d43f28d330752)))) (q (q (q (w 0xa443d787ad1002 0x94c611838d04ae 0x265c4eb8025047a 0x26b400e865b00fe) (w 0x23c004823b13a2 0x11140008047138e 0x258c37b833d047e 0x960018007003e)) (q (w 0x18400d8551169d 0xef40228895093e 0x9447c817b01ce 0xcf437b823f088a) (w 0x7432d807f030a 0x15d411d89d1135a 0x271c22a808f0012 0x7c0038963008e))) (q (q (w 0xd4a00dc0030002 0x37342e1812d15ba 0x111420880610782 0x5f40218455067a) (w 0x2f4c4aa40258006 0x151c2af856b169e 0x9419882db00a6 0x1fc4cb89d702fa)) (q (w 0x961aa889511b2 0xc34017c8330a39 0x2ff45878785057e 0x10441c683c1027a) (w 0x115419e86ed088a 0x13ec35740338006 0x168c7fc85931132 0xe342098b830b86))))))))) (q (q (q (q (q (q (q (w 0x308a01cc003067a 0xcc19880391e72 0x1bb422580250506 0x274432d899713ae) (w 0xd5444a85750476 0x446c83e90b7a 0x23c4e3801d135a 0x11c00d81eb0466)) (q (w 0x614003801f12c6 0x9600184550012 0xafc2108417005d 0xfa40c98dd70f0a) (w 0x941b0402f8b7a 0x23640178107067a 0x258c02389c70036 0x2400e807f000e))) (q (q (w 0x275c4cb808f135a 0x960018001003e 0x34cc1d4888b0b39 0x21944008a750de2) (w 0x95c14887a90f5e 0x1f3c2228c23071a 0x9411e825104a6 0x196c03f833d132e)) (q (w 0x8ec4e889ad003a 0x16f41f4808f0012 0x271c000801b11b2 0x7c0038963008e) (w 0xadc026401b8006 0xef403085570506 0x23c0bd844d121e 0x240c2833d0476)))) (q (q (q (w 0x1c00f8963008e 0x6c47c40258006 0x7401089e5004a 0x6e00f84551376) (w 0x37c65a834b1845 0x26ec00d89790c92 0x1c00f8963067a 0xc94070401b8006)) (q (w 0xc40589099033a 0x4f410586f7047e 0x10fc169868511b2 0x1c0c2e682bb002e) (w 0x182c2c6865b067a 0x274425289f911f2 0x6c00389630476 0x23c4d6801d00fe))) (q (q (w 0x5e001801f0012 0xac227811b1331 0x3ea460985df12aa 0xcf437b823f15ee) (w 0x1c00f8963089a 0x167437840218006 0x5443be82bf10ca 0x8446c83e90b7a)) (q (w 0x27e447c801713ca 0x35410184f9176a 0xebc4eb8997094a 0x8ec4e8865b0002) (w 0x6c004801d00fe 0x7c4b1808f135a 0x266200bc003000e 0x304c19e80270266))))) (q (q (q (q (w 0x1572010c003041e 0x83c78581b90026 0x212400186f715ee 0x42648688021076e) (w 0xcf437b823f15ee 0x1fc0c2823b13a2 0x6c2c689ad003a 0x1c4b18009011e)) (q (w 0xc00f8017138e 0x960e089548043 0x196c18a81131661 0x80463a8024804f) (w 0x1bc2012d0d10432 0x155443285bf0a22 0x2f143be85db0bae 0xb02015c191087e))) (q (q (w 0x2a2012d099004a 0x34c0788013162e 0xd8435782db0196 0x47d401282510662) (w 0x258c19e808f15ee 0x240c28007003e 0x4e00182190ae2 0x3954011848b052d)) (q (w 0x2bb43ff87511dd2 0x1e0420c8daf1406 0x375c4b090e70ef6 0x53400981070326) (w 0x2254015813d0286 0x8446c83e9004e 0x275c000902711f2 0x7432d807f132e)))) (q (q (q (w 0x26b400d84a50012 0x258c11d89d1011e 0x7c00b89c7000e 0x1bdc11f40138006) (w 0x14148eb40218006 0x211a011c4a50292 0x30a42268ca70932 0x94433b802311f2)) (q (w 0x27942f8872b1966 0x2400e807f0026 0x23c4d6801b094a 0x1c4b1823b13a2) (w 0xc00f8017138e 0x2164007812c8027 0x5e410180d5031e 0x196c03f85bd0b9a))) (q (q (w 0x409c47c400f894a 0x271c001864907f2 0x265c4eb8001001e 0x1294004801d00fe) (w 0x274404789ad0036 0x25e43a788d90476 0x1c00f89630026 0x2e43bd40178006)) (q (w 0xf4c86188f91fb2 0x19241a5801713ca 0x1fc00d801312f2 0xcf404789ad003a) (w 0x1c4b1823b13a2 0x1e0018009003e 0x170c44e8f5f0251 0x9745ab870b1422)))))) (q (q (q (q (q (w 0x1e7c58a88b3083e 0x2600180190db6 0x22c2009c8c1000d 0x3ce47a2879f0012) (w 0x4c00180070016 0x2d143cf88bc8013 0x1c00480030027 0x2600386d1014e)) (q (w 0x269c0258c9f1749 0x19940cb40178dda 0x102006c65b001a 0x235464e803f0b7a) (w 0x1bb400686a30096 0x5402588d28037 0x5e00b801b1382 0x231c02e8bed0325))) (q (q (w 0x255c4ad807f0096 0x6400b895f12ba 0x23c2ba80050da2 0x3d1400080070016) (w 0x21a40514017800e 0x1cfc5db88fd104e 0x2754512807f04ba 0x645a289b112ce)) (q (w 0x3ce4005808f0aea 0x1a00bc017000e 0x3d144d9400b8016 0x2d144d189bf001a) (w 0x644da8001011e 0x5c4ac800b000e 0xf4010400d8012 0x1aec0da40178006)))) (q (q (q (w 0x5c2ef91311c7a 0xc0038725088e 0x1ae42a38bae802f 0x19dc21583310912) (w 0x12c464401b8006 0x25b44ba8973006a 0x3d944b8897d12a2 0x640008f45168a)) (q (w 0x2c003808f0012 0xacc4b74009801a 0xc00680070012 0x9e443d81268013) (w 0x9747b38fc9115a 0x42044b4400d8006 0x22cc4498279043a 0x640e586f7001a))) (q (q (w 0x1f642e683d5083e 0x360018f7f10ee 0x567b38015119d 0x3400a8c9d0341) (w 0x1bb47bf88770fd2 0x3d14242400d8032 0x1a006c58d001a 0xdc479401580b2)) (q (w 0x548f689c11326 0x23c0068bcd0032 0x2400080070016 0x2c141bb4015883e) (w 0x53c8f6825d193e 0x14c418880dc803b 0x33ac37589690332 0x744d38c9d00fe))))) (q (q (q (q (w 0x1bb4006814f002a 0x400580190012 0x36003808f083e 0x4e0018013000d) (w 0x1ac6bc4015801a 0x2f5c2e78daf01ee 0x3324476836f08da 0x26a412e814f000a)) (q (w 0x67c667401fa3da 0xa742fb8d5d0a16 0x233c209841b0b7a 0x66400f8017003a) (w 0x47b402c89a91d9a 0x53c00280010dda 0x5404780e90e4a 0x64004800b001a))) (q (q (w 0x340038049000e 0x1c3cf88a4801b 0x40fa00ac00d0006 0x32ec4218dcf0482) (w 0x10fc34487bf09f2 0xaec0bc820301aa 0x196c252807f0b9a 0x8640138884803b)) (q (w 0x1cec01b8163118e 0x409c472801d12b6 0x129403f895f000a 0x32aa00ec01912ba) (w 0x170c4428eef0036 0x231c2de8029004e 0x256c7da88e5002e 0x744b387270e4a)))) (q (q (q (w 0x255c03f84a50cb6 0x240028001011e 0x64006895d0016 0x229a006c015000e) (w 0x1c1da803b0022 0xb426e40158006 0x1fec3d380770522 0x3ba40858816802f)) (q (w 0x57c307854d09f2 0x1a1c41480170ea6 0x12942e682bb2096 0x54c0ac865b04ba) (w 0x39400a91a70026 0x240028001011e 0x1c00686fd00e6 0x561d388a68027))) (q (q (w 0x12448f682b312e5 0x1c00c808f0016 0xc0048013001a 0x306427480148027) (w 0xc00384850e76 0x25cc3b289c0802b 0x1244005801523da 0x16340038019011e)) (q (w 0x3400980090006 0x3c0e288e48017 0x37ec24889671f6a 0x14000808f0022) (w 0xe9c00c895d12be 0x97c004800712a2 0x404001800d0016 0x340058951074e))))))) (q (w 0x1a000c003000e 0x180010f96 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h44 h56 h58 h59 h64 h81 h106 h108 h110 h114 h116 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,Z773,Z1541,Z2429⟩,⟨⟨Z163,Z3900,Z163,Z163⟩,(R Z984 u81 81),(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114)⟩,⟨⟨(R u65 Z447 65),Z3983,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1168 85),(R u101 Z1894 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,Z1381,(R u106 Z2152 106),Z3436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,(R u1 Z37 1),(R u1 Z37 1)⟩,Z816,Z1561,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z186,Z3922,Z186,Z186⟩,Z1027,Z1770,Z2851⟩,⟨⟨Z491,Z4020,Z491,Z491⟩,Z1216,(R u101 Z1938 101),Z3293⟩,⟨⟨Z608,Z4102,Z608,Z608⟩,Z1430,(R (R Z2221 u108 108) u123 123),Z3501⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,Z895,Z1589,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R Z298 u69 69),Z3941,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1810,(R u121 Z2942 121)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,(R u121 Z1271 121),(R u101 Z1999 101),(R u120 Z3310 120)⟩,⟨⟨Z660,Z4134,Z660,Z660⟩,Z1447,(R Z2354 u42 42),Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z954,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2700⟩,⟨⟨(R Z375 u16 16),Z3963,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1129,(R Z1844 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,(R Z1336 u122 122),Z2048,Z3341⟩,⟨⟨(R Z719 u110 110),Z4161,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1512,Z2409,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,Z804,Z1545,Z2434⟩,⟨⟨Z174,Z3904,Z174,Z174⟩,Z996,Z1712,Z2824⟩,⟨⟨Z460,Z3990,Z460,Z460⟩,Z1180,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4086,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1391 u123 123),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,Z1569,(R u114 Z2586 114)⟩,⟨⟨Z191,Z3926,Z191,Z191⟩,(R Z1038 u116 116),Z1775,(R u120 Z2888 120)⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,Z1220,(R u37 Z1959 37),Z3297⟩,⟨⟨(R Z615 u108 108),Z4108,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1434,(R u37 Z2285 37),Z3509⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u114 Z922 114),Z1596,Z2636⟩,⟨⟨(R Z326 u5 5),Z3946,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1079 21),Z1814,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,(R Z1282 u81 81),Z2016,Z3319⟩,⟨⟨(R Z670 u69 69),Z4139,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),Z2386,Z3563⟩⟩,⟨⟨⟨Z146,Z3878,Z146,Z146⟩,Z962,Z1644,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z3967,Z401,Z401⟩,(R u21 Z1133 21),(R Z1866 u108 108),(R u121 Z3150 121)⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,(R Z1340 u122 122),Z2052,Z3384⟩,⟨(R Z723 u110 110),Z1516,Z2414,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,Z1550,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z178,Z3909,Z178,Z178⟩,(R Z1013 u28 28),(R u114 Z1750 114),(R u120 Z2837 120)⟩,⟨⟨Z471,Z4003,Z471,Z471⟩,Z1193,(R u37 Z1908 37),Z3245⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4092,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1422,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,Z1580,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,(R u21 Z1044 21),Z1791,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u106 Z501 106),Z4031,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u120 Z1224 120),(R u37 Z1972 37),Z3302⟩,⟨⟨Z619,Z4113,Z619,Z619⟩,Z1438,(R u101 Z2322 101),Z3515⟩⟩,⟨⟨⟨Z113,Z3854,Z113,Z113⟩,(R u114 Z927 114),Z1601,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,(R u85 Z1104 85),Z1824,Z3052⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1315,Z2029,Z3325⟩,⟨⟨(R Z692 u16 16),Z4151,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u85 Z1490 85),Z2390,Z3572⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,Z970,Z1654,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z405,Z3972,Z405,Z405⟩,(R u21 Z1143 21),(R (R Z1870 u108 108) u116 116),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z550,Z4070,Z550,Z550⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u120 Z2057 120),Z3412⟩,⟨(R Z747 u16 16),Z1530,Z2418,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,Z812,Z1557,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z182,Z3917,Z182,Z182⟩,Z1020,(R u114 (R u106 Z1755 106) 114),(R u120 Z2841 120)⟩,⟨⟨(R Z484 u42 42),Z4015,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1206 u56 56),(R u101 Z1932 101),(R Z3262 u123 123)⟩,⟨⟨Z597,Z4098,Z597,Z597⟩,Z1426,(R (R Z2196 u41 41) u59 59),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z836 1) 21),Z1585,Z2601⟩,⟨⟨Z290,Z3937,Z290,Z290⟩,(R u85 Z1062 85),Z1800,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u106 Z505 106),Z4035,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1228 120),(R u101 Z1995 101),Z3306⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,Z1442,Z2343,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,Z941,(R (R Z1627 u16 16) u28 28),Z2656⟩,⟨⟨Z344,Z3958,Z344,Z344⟩,(R u85 Z1109 85),(R Z1839 u44 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,Z1325,(R u120 Z2043 120),Z3333⟩,⟨⟨Z698,Z4157,Z698,Z698⟩,Z1501,Z2395,Z3579⟩⟩,⟨⟨⟨Z158,Z3895,Z158,Z158⟩,Z980,Z1658,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z417 1),Z3978,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z556,Z4076,Z556,Z556⟩,(R (R Z1367 u25 25) u59 59),(R u121 (R u106 Z2100 106) 121),Z3427⟩,⟨Z760,Z1537,Z2425,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3660,(R u1 Z6 1),(R u1 Z6 1)⟩,Z774,Z1542,Z2431⟩,⟨⟨Z164,Z3901,Z164,Z164⟩,(R Z985 u81 81),(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114)⟩,⟨⟨(R u65 Z450 65),Z3985,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1169 85),(R u101 Z1895 101),Z3211⟩,⟨⟨Z564,Z4083,Z564,Z564⟩,Z1384,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,Z1562,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z187,Z3923,Z187,Z187⟩,Z1029,Z1771,Z2852⟩,⟨⟨(R u106 Z492 106),Z4021,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u120 Z1217 120),(R u101 Z1941 101),Z3294⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,Z1431,(R Z2222 u123 123),Z3505⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,Z897,Z1591,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z305,Z3943,Z305,Z305⟩,Z1076,Z1811,(R u121 Z2943 121)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,(R u121 Z1274 121),(R u101 Z2000 101),Z3313⟩,⟨⟨(R Z665 u69 69),Z4135,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1449 21),Z2382,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,Z956,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z378 u16 16),Z3964,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1130 21),Z1845,(R u121 Z3138 121)⟩,⟨⟨Z542,Z4062,Z542,Z542⟩,(R Z1337 u122 122),(R u120 Z2049 120),Z3347⟩,⟨⟨(R Z720 u110 110),Z4165,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1513,Z2411,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,Z805,Z1546,Z2435⟩,⟨⟨Z175,Z3905,Z175,Z175⟩,Z999,Z1725,Z2826⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,Z1182,Z1905,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4089,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R Z1392 u123 123),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,Z1571,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z192,Z3927,Z192,Z192⟩,(R Z1039 u116 116),Z1782,(R u120 Z2893 120)⟩,⟨⟨(R u106 Z498 106),Z4027,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u120 Z1221 120),(R u37 Z1961 37),(R u120 Z3298 120)⟩,⟨⟨(R Z616 u108 108),Z4109,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1435,(R u101 Z2316 101),Z3510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,Z923,Z1597,Z2639⟩,⟨⟨Z331,Z3947,Z331,Z331⟩,(R u21 Z1080 21),Z1815,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z520,Z4047,Z520,Z520⟩,Z1288,Z2020,Z3321⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,(R u85 Z1482 85),Z2387,Z3564⟩⟩,⟨⟨⟨Z149,Z3879,Z149,Z149⟩,Z967,Z1646,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z3968,Z402,Z402⟩,(R u21 Z1140 21),(R Z1867 u116 116),Z3155⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,Z1341,(R u120 Z2053 120),Z3388⟩,⟨Z724,Z1525,Z2415,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z179,Z3911,Z179,Z179⟩,(R Z1014 u28 28),(R u114 (R u106 Z1752 106) 114),(R u120 Z2838 120)⟩,⟨⟨Z473,Z4006,Z473,Z473⟩,Z1196,(R u37 Z1909 37),(R Z3258 u123 123)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4093,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1423,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z826,Z1582,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z286,Z3933,Z286,Z286⟩,(R u21 Z1049 21),Z1797,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z502,Z4032,Z502,Z502⟩,Z1225,(R u101 Z1985 101),Z3303⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,Z1439,(R Z2325 u110 110),Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u114 Z929 114),Z1603,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z335,Z3952,Z335,Z335⟩,(R u85 Z1106 85),Z1825,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1316,(R Z2034 u56 56),Z3327⟩,⟨⟨(R Z694 u16 16),Z4152,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u85 Z1493 85),Z2391,Z3575⟩⟩,⟨⟨⟨Z155,Z3884,Z155,Z155⟩,Z971,Z1655,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z406,Z3974,Z406,Z406⟩,(R u21 Z1144 21),(R u37 Z1873 37),Z3188⟩,⟨⟨Z551,Z4072,Z551,Z551⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2059,Z3415⟩,⟨(R Z748 u16 16),Z1532,Z2420,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3724,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z813,Z1558,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z183,Z3918,Z183,Z183⟩,Z1021,(R u106 Z1756 106),(R u120 Z2842 120)⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,Z1213,(R u101 Z1934 101),(R Z3263 u123 123)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1427,(R (R Z2217 u108 108) u123 123),Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z842 1) 21),Z1586,Z2604⟩,⟨⟨Z293,Z3938,Z293,Z293⟩,(R u85 Z1064 85),Z1801,(R u121 Z2939 121)⟩,⟨⟨Z506,Z4036,Z506,Z506⟩,Z1229,(R u101 Z1996 101),(R u120 Z3307 120)⟩,⟨⟨Z647,Z4130,Z647,Z647⟩,Z1444,Z2344,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,(R (R Z1628 u28 28) u64 64),Z2657⟩,⟨⟨Z346,Z3959,Z346,Z346⟩,(R u85 Z1110 85),(R Z1840 u44 44),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z534,Z4056,Z534,Z534⟩,Z1326,(R u120 Z2045 120),Z3335⟩,⟨⟨Z700,Z4158,Z700,Z700⟩,Z1503,Z2399,Z3602⟩⟩,⟨⟨⟨Z159,Z3896,Z159,Z159⟩,Z981,Z1659,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z434 65),Z3979,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),(R u101 Z1889 101),(R Z3206 u122 122)⟩,⟨⟨Z557,Z4077,Z557,Z557⟩,Z1369,(R u121 Z2102 121),Z3432⟩,⟨Z769,Z1538,Z2426,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,Z775,Z1543,Z2432⟩,⟨⟨Z172,Z3902,Z172,Z172⟩,(R Z988 u81 81),(R u101 (R u65 Z1703 65) 101),Z2806⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,(R u85 Z1170 85),(R u101 Z1896 101),Z3231⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,(R Z1389 u123 123),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,Z818,Z1563,(R u114 Z2573 114)⟩,⟨⟨Z189,Z3924,Z189,Z189⟩,Z1036,Z1773,Z2858⟩,⟨⟨(R u106 Z495 106),Z4022,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1218 120),(R Z1957 u110 110),(R u120 Z3295 120)⟩,⟨⟨(R Z613 u108 108),Z4105,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1432,Z2276,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z908 u50 50),Z1592,(R Z2619 u59 59)⟩,⟨⟨Z308,Z3944,Z308,Z308⟩,(R u21 Z1077 21),Z1812,(R u121 Z2944 121)⟩,⟨⟨Z517,Z4043,Z517,Z517⟩,(R u121 Z1277 121),Z2009,Z3317⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1475 85),Z2383,Z3547⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,Z957,Z1635,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z379 u16 16),Z3965,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1131 21),Z1848,(R u121 Z3143 121)⟩,⟨⟨Z543,Z4063,Z543,Z543⟩,(R Z1338 u122 122),Z2050,Z3352⟩,⟨⟨(R Z721 u110 110),Z4166,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1514,Z2412,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,Z1547,Z2437⟩,⟨⟨Z176,Z3906,Z176,Z176⟩,Z1008,(R (R Z1737 u42 42) u50 50),(R Z2829 u56 56)⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,Z1187,(R u37 Z1906 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4090,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R Z1393 u123 123),Z2170,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,Z1572,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z193,Z3928,Z193,Z193⟩,(R Z1040 u116 116),Z1785,(R u120 Z2899 120)⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,Z1222,(R u37 Z1969 37),(R u120 Z3299 120)⟩,⟨⟨(R Z617 u108 108),Z4111,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1436,(R u101 Z2317 101),Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z924 114),Z1598,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z332,Z3948,Z332,Z332⟩,(R u21 Z1081 21),Z1817,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,Z1305,Z2022,Z3322⟩,⟨⟨Z690,Z4148,Z690,Z690⟩,(R u85 Z1487 85),Z2388,Z3566⟩⟩,⟨⟨⟨Z150,Z3880,Z150,Z150⟩,Z968,Z1651,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,Z3969,Z403,Z403⟩,(R u21 Z1141 21),(R (R Z1868 u108 108) u116 116),Z3158⟩,⟨⟨Z547,Z4067,Z547,Z547⟩,Z1358,(R u120 Z2054 120),Z3395⟩,⟨Z742,Z1527,Z2416,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,Z1554,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z180,Z3915,Z180,Z180⟩,(R Z1015 u28 28),(R u106 Z1753 106),(R u120 Z2839 120)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,Z1199,(R u37 Z1910 37),(R Z3259 u123 123)⟩,⟨⟨Z592,Z4094,Z592,Z592⟩,Z1424,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,Z827,Z1583,Z2594⟩,⟨⟨Z287,Z3934,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),Z1798,(R u120 Z2909 120)⟩,⟨⟨(R u106 Z503 106),Z4033,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1226 120),(R u101 Z1986 101),(R u120 Z3304 120)⟩,⟨⟨(R Z643 u5 5),Z4126,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1440,Z2332,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z930 u81 81),Z1606,(R Z2646 u123 123)⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,(R u85 Z1107 85),Z1828,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z530,Z4052,Z530,Z530⟩,Z1317,(R Z2035 u56 56),Z3328⟩,⟨⟨(R Z695 u16 16),Z4153,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1496,Z2392,Z3577⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,Z972,Z1656,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u1 Z408 1),Z3975,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1154,(R u37 Z1875 37),Z3193⟩,⟨⟨Z554,Z4073,Z554,Z554⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 (R u106 Z2093 106) 121),Z3417⟩,⟨(R Z749 u16 16),Z1533,Z2421,Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3742,Z35,Z35⟩,Z814,Z1559,(R Z2485 u110 110)⟩,⟨⟨Z184,Z3919,Z184,Z184⟩,Z1023,(R u114 (R u106 Z1758 106) 114),Z2849⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,Z1214,(R u101 Z1935 101),Z3291⟩,⟨⟨Z603,Z4100,Z603,Z603⟩,Z1428,(R (R Z2219 u108 108) u123 123),Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1587,Z2613⟩,⟨⟨(R Z294 u69 69),Z3939,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1066 85),Z1808,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u121 Z1265 121),(R u101 Z1997 101),(R u120 Z3308 120)⟩,⟨⟨Z648,Z4131,Z648,Z648⟩,Z1445,Z2345,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,Z945,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2667⟩,⟨⟨Z353,Z3960,Z353,Z353⟩,(R u85 Z1111 85),(R Z1842 u44 44),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,Z1328,Z2046,Z3337⟩,⟨⟨Z705,Z4159,Z705,Z705⟩,Z1504,Z2401,Z3613⟩⟩,⟨⟨⟨Z160,Z3897,Z160,Z160⟩,Z982,(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z437 65),Z3980,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1166 85),(R u101 Z1890 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,Z1372,(R u121 Z2106 121),Z3433⟩,⟨Z771,Z1539,Z2427,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,Z776,Z1544,Z2433⟩,⟨⟨Z173,Z3903,Z173,Z173⟩,Z989,(R u101 (R u65 Z1704 65) 101),Z2823⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,(R u85 Z1171 85),(R u101 Z1898 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z567,Z4085,Z567,Z567⟩,(R Z1390 u123 123),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,Z819,Z1566,(R u114 Z2577 114)⟩,⟨⟨Z190,Z3925,Z190,Z190⟩,(R Z1037 u116 116),Z1774,(R u120 Z2887 120)⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,Z1219,Z1958,Z3296⟩,⟨⟨(R Z614 u108 108),Z4107,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1433,(R u37 Z2278 37),Z3508⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,Z920,Z1595,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z323 u5 5),Z3945,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1078 21),Z1813,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z518,Z4044,Z518,Z518⟩,(R u121 Z1280 121),Z2011,Z3318⟩,⟨⟨(R Z669 u69 69),Z4138,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1478 85),Z2385,Z3550⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z959,Z1643,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z3966,Z400,Z400⟩,(R u21 Z1132 21),(R (R Z1865 u108 108) u116 116),(R u121 Z3144 121)⟩,⟨⟨Z544,Z4064,Z544,Z544⟩,(R Z1339 u122 122),(R u120 Z2051 120),Z3359⟩,⟨⟨(R Z722 u110 110),Z4167,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1515,Z2413,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,Z1548,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z177,Z3908,Z177,Z177⟩,(R Z1011 u28 28),(R u106 Z1749 106),(R Z2830 u56 56)⟩,⟨⟨Z470,Z3999,Z470,Z470⟩,Z1190,(R u37 Z1907 37),Z3240⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4091,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1421,Z2188,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,Z1573,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z247,Z3930,Z247,Z247⟩,(R Z1041 u116 116),Z1788,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u106 Z500 106),Z4029,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u120 Z1223 120),(R u37 Z1970 37),(R u120 Z3301 120)⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,Z1437,(R u101 Z2320 101),Z3514⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u114 Z925 114),Z1599,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,(R u85 Z1103 85),Z1818,(R u58 (R (R Z2972 u42 42) u50 50) 58)⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,(R (R Z1309 u25 25) u28 28),Z2026,Z3323⟩,⟨⟨Z691,Z4149,Z691,Z691⟩,(R u85 Z1488 85),Z2389,Z3570⟩⟩,⟨⟨⟨Z151,Z3881,Z151,Z151⟩,Z969,Z1653,Z2753⟩,⟨⟨Z404,Z3971,Z404,Z404⟩,(R u21 Z1142 21),(R (R Z1869 u108 108) u116 116),(R u58 Z3177 58)⟩,⟨⟨Z548,Z4069,Z548,Z548⟩,(R (R Z1362 u25 25) u28 28),(R u120 Z2056 120),Z3399⟩,⟨(R Z746 u16 16),Z1529,Z2417,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,Z1556,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z181,Z3916,Z181,Z181⟩,Z1017,(R u114 Z1754 114),(R u120 Z2840 120)⟩,⟨⟨(R Z481 u42 42),Z4013,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1205 u56 56),(R u37 Z1911 37),(R Z3260 u123 123)⟩,⟨⟨Z596,Z4097,Z596,Z596⟩,Z1425,(R (R Z2195 u44 44) u59 59),Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,Z829,Z1584,Z2600⟩,⟨⟨Z288,Z3935,Z288,Z288⟩,(R u85 Z1060 85),Z1799,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u106 Z504 106),Z4034,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1227 120),(R u101 Z1987 101),(R u120 Z3305 120)⟩,⟨⟨(R Z644 u5 5),Z4127,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1441,Z2333,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,Z1608,Z2655⟩,⟨⟨Z343,Z3956,Z343,Z343⟩,(R u85 Z1108 85),Z1837,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z531,Z4053,Z531,Z531⟩,Z1319,Z2042,Z3331⟩,⟨⟨(R Z697 u16 16),Z4156,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1500,Z2394,Z3578⟩⟩,⟨⟨⟨Z157,Z3886,Z157,Z157⟩,Z979,Z1657,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u1 Z411 1),Z3976,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),(R u37 Z1879 37),Z3199⟩,⟨⟨Z555,Z4074,Z555,Z555⟩,(R (R Z1366 u28 28) u59 59),(R u121 (R u106 Z2096 106) 121),Z3418⟩,⟨Z753,Z1536,Z2424,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,Z815,Z1560,(R Z2486 u108 108)⟩,⟨⟨Z185,Z3920,Z185,Z185⟩,Z1026,Z1765,Z2850⟩,⟨⟨(R u106 Z489 106),Z4019,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u120 Z1215 120),(R u101 Z1937 101),(R u120 Z3292 120)⟩,⟨⟨Z605,Z4101,Z605,Z605⟩,Z1429,(R (R Z2220 u108 108) u123 123),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1588,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1068 85),Z1809,(R u121 Z2941 121)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,(R u121 Z1268 121),(R u101 Z1998 101),Z3309⟩,⟨⟨Z657,Z4132,Z657,Z657⟩,Z1446,Z2349,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,(R (R Z1630 u16 16) u64 64),(R (R Z2669 u50 50) u56 56)⟩,⟨⟨Z372,Z3961,Z372,Z372⟩,(R u85 Z1112 85),(R Z1843 u44 44),(R u121 Z3132 121)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1331,(R u120 Z2047 120),Z3339⟩,⟨⟨Z709,Z4160,Z709,Z709⟩,Z1511,Z2408,Z3614⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,(R Z983 u81 81),(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z440 65),Z3981,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1167 85),(R u101 Z1891 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z559,Z4079,Z559,Z559⟩,Z1375,(R u121 Z2109 121),Z3434⟩,⟨Z772,Z1540,Z2428,Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
