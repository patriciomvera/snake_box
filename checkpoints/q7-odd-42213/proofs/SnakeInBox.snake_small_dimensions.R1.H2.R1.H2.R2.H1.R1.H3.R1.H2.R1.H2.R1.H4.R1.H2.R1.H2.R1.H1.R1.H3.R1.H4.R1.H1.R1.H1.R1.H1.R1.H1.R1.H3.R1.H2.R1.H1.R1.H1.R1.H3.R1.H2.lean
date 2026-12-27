import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 10920940892388331913224) (lf 6375989263) (lf 2072827)) (node (node (lf 6198790635083801870468) (lf 13422362691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751766673) (lf 136903762026649) (lf 3522841)) (node (lf 6641530511650192507012) (lf 1432179320012783646) (lf 6510321697) (lf 3490121)) (node (lf 53328528793617) (lf 56630687883271) (lf 1007723) (lf 3391859))) (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (lf 128655344124076) (lf 114912724066449) (lf 139105000063196)) (node (node (lf 44533509398537) (lf 16913031292) (lf 44533509398537) (lf 44533509398537)) (lf 1482805) (lf 16846119067) (lf 3326247)) (node (lf 118757994471572) (lf 4362575921) (lf 1062975421309026468) (lf 3473749)) (node (lf 106113677910161) (lf 12101532530700077023240) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 1433647) (lf 51132995624981) (lf 3195139)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (lf 1556658) (lf 121510733455517) (lf 3211569)) (node (lf 51129237069845) (lf 1728707) (lf 1071984270166769830) (lf 3318163)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 130857723298000) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 6376054855) (lf 3244301)) (node (node (lf 83418980732527781374738436) (lf 15301697636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35738222026781) (lf 52232909938719) (lf 3326271)) (node (lf 6375596059) (lf 125908377215173) (lf 15638257865) (lf 3408231)) (node (lf 56627600613383) (lf 14027432133) (lf 1859795) (lf 136349643374616)))) (node (node (node (node (lf 9518817198302440767492) (lf 10603749406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 16040714439) (lf 2056379)) (node (node (lf 9887797121271134789636) (lf 14362001475) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879653521) (lf 1117012018962530456) (lf 3490077)) (node (lf 5838725145) (lf 12953575583) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 53328528777241) (lf 127007486189767) (lf 2056427) (lf 3449251))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 1728595) (lf 16779165886)) (node (node (lf 82209907429036952849072136) (lf 125357748158536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464594523139899412) (lf 68725718605909) (lf 3506473)) (node (lf 32437673631771) (lf 106115624206496) (lf 56631493189671) (lf 3490135)) (node (lf 864779649745649816) (lf 8560226109437932765320) (lf 16040911023) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 1531274456545771540) (lf 3293443)) (node (node (lf 46731190509587) (lf 126458199326806) (lf 46731190509587) (lf 46731190509587)) (lf 4094124083) (lf 139103053717661) (lf 3375413)) (node (lf 85837127537679366701088780) (lf 55530505183301) (lf 57731273498697) (lf 3490145)) (node (lf 95119098552453) (lf 1695939) (lf 130857454665904) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 12885450816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622097) (lf 122060287959250) (lf 3490065)) (node (node (lf 99516339626131) (lf 15435915366) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311925) (lf 14967070935) (lf 3547567)) (node (lf 86441664369572614550798350) (lf 125908377182341) (lf 15638241481) (lf 3178861)) (node (lf 11342766215) (lf 15906480325) (lf 2039929) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 125354929586206) (lf 1204359) (lf 1204359)) (lf 483373) (lf 53331750412361) (lf 68727731888189)) (node (node (lf 112711552835717) (lf 15301640259) (lf 112711552835717) (lf 112711552835717)) (lf 3959857203) (lf 6241869851) (lf 3244321)) (node (lf 1252017190694174726) (lf 12819325087) (lf 59930162520133) (lf 3178833)) (node (lf 53328528744465) (lf 127007083520135) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 7315234829) (lf 6107619411) (lf 8389599329)) (node (node (lf 7674638256168252850312) (lf 136352864600136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363464594523139899412) (lf 68725987057749) (lf 3244331)) (node (lf 87421711769747) (lf 106115624206496) (lf 108202919607636519910162470) (lf 3195229)) (node (lf 417827) (lf 647245) (lf 16040911023) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 119311307530389) (lf 3416479)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 3959840795) (lf 1135028616763637916) (lf 3506485)) (node (lf 121506840682645) (lf 55531042086981) (lf 57731273269289) (lf 3309923)) (node (lf 125906229502117) (lf 1679437) (lf 1007667) (lf 109961363914776))) (node (node (node (lf 110512261111943) (lf 117660629778496) (lf 110512261111943) (lf 110512261111943)) (lf 11215908654132681342992) (lf 119311441764553) (lf 3211543)) (node (node (lf 117108525703317) (lf 16644923512) (lf 117108525703317) (lf 117108525703317)) (lf 68723570810909) (lf 14967038111) (lf 3260741)) (node (lf 1318945) (lf 1630279) (lf 128108474212521) (lf 3342701)) (node (lf 1035923583082487942) (lf 5436465223) (lf 2040024) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 136350046027806) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 12396576851988690042896) (lf 14020088513050138345532)) (node (node (lf 87420906365063) (lf 876611) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 1677893641) (lf 1564847) (lf 13134568226422339960868) (lf 3342673)) (node (lf 87046201075363972785569808) (lf 44535120453701) (lf 15906676909) (lf 3342715))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 14698602707) (lf 211114555015232)) (node (node (lf 221203) (lf 125358553464916) (lf 221203) (lf 221203)) (lf 12148162708) (lf 51132995575837) (lf 3391789)) (node (lf 981886983818403986) (lf 680003) (lf 131407143297191) (lf 3162463)) (node (lf 55528357437477) (lf 647235) (lf 16040927441) (lf 125353990062096))) (node (node (node (lf 40134925950983) (lf 116560312827956) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 972894631594852500) (lf 3383707)) (node (node (lf 46731190509573) (lf 1925216) (lf 46731190509573) (lf 46731190509573)) (lf 16845889723) (lf 53332690034719) (lf 3309885)) (node (lf 990879889489035404) (lf 97926681115943859833552900) (lf 66527500509225) (lf 3457381)) (node (lf 1026915284316102788) (lf 7315497029) (lf 1666398938913718322) (lf 125354526933016))) (node (node (node (lf 110512261111941) (lf 12885778496) (lf 110512261111941) (lf 110512261111941)) (lf 11879702673) (lf 119311441666201) (lf 3375385)) (node (lf 99516339626117) (lf 35738356146207) (lf 53332690051105) (lf 3342663)) (node (lf 18144022437905) (lf 56630687899719) (lf 136904835670185) (lf 3285391)) (node (lf 26940786647049) (lf 6375989319) (lf 8389615707) (lf 125354795368476))))) (node (node (node (node (node (lf 155653) (lf 92369580261406) (lf 155653) (lf 155653)) (lf 92919941079177) (lf 14027448519) (lf 16980599003)) (node (node (lf 24740957921293) (lf 13423370312) (lf 24740957921293) (lf 24740957921293)) (lf 12953460909) (lf 136903761928345) (lf 3244315)) (node (lf 2080579603) (lf 12953575611) (lf 12986944728738600452128) (lf 3539273)) (node (lf 53330676293663) (lf 98530627489893313900199942) (lf 1941739) (lf 3252619))) (node (node (node (lf 1409392645) (lf 1597475) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 14027432081) (lf 16980476124)) (node (node (lf 82209907356971112272592904) (lf 116561655005256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 33538661834773) (lf 9224371956933029675162) (lf 3375401)) (node (lf 118757524668552) (lf 4362575905) (lf 1062977070777794724) (lf 3490133)) (node (lf 106113677893785) (lf 12101532530700077006856) (lf 1957999) (lf 3383707))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 3288719399) (lf 51132995510293) (lf 3227907)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 1458342) (lf 139103053766813) (lf 3244337)) (node (lf 51129505521685) (lf 1859779) (lf 1071983720075411622) (lf 3342687)) (node (lf 55528894275589) (lf 1695949) (lf 130857723297968) (lf 86871619387416))) (node (node (node (lf 40134926016521) (lf 12080472116) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 1540282755446358086) (lf 3326221)) (node (node (lf 83418980840616371454885892) (lf 15772450916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723570860085) (lf 52232641437727) (lf 3350935)) (node (lf 4228112399) (lf 117111478853765) (lf 15638257833) (lf 3457383)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 1859763) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 109961766567966) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 13893165199) (lf 2072701)) (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 1117012018828214424) (lf 3522845)) (node (lf 5838675975) (lf 1581247) (lf 15504023779) (lf 3260747)) (node (lf 53328528777233) (lf 113812943986823) (lf 1941613) (lf 3473785))) (node (node (node (lf 10000343173) (lf 786467) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 5839167571) (lf 16779034814)) (node (node (lf 7674566190327676371080) (lf 126457259802696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125476) (lf 51133398294557) (lf 3522857)) (node (lf 50029859676187) (lf 12953567408) (lf 61029808136231) (lf 3359067)) (node (lf 864779649745649808) (lf 8560262138234951729288) (lf 1958095) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 1531270608053633044) (lf 3318163)) (node (node (lf 46732801122323) (lf 14362173526) (lf 46732801122323) (lf 46732801122323)) (lf 8254890043) (lf 139103053652125) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 55531042054213) (lf 57731273498665) (lf 3514795)) (node (lf 125905692598437) (lf 1794255) (lf 129757943038128) (lf 105563317338136))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605737) (lf 118761685926086) (lf 3522833)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 35738221912093) (lf 14967070879) (lf 3178821)) (node (lf 999887088878043278) (lf 7822338331541218279556) (lf 15638241449) (lf 3195245)) (node (lf 15503532199) (lf 15906611405) (lf 25233924200) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 126454441230366) (lf 1597575) (lf 1597575)) (lf 385059) (lf 53331750412305) (lf 8389500989)) (node (node (lf 112711552966797) (lf 15302418532) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 6376087635) (lf 3178789)) (node (lf 1252047977422405638) (lf 1564859) (lf 13134568226422340206660) (lf 3211601)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 13429788191944845393964) (lf 3219847))) (node (node (node (lf 13221601413) (lf 16643981347) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 14430150867) (lf 8389599297)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 53332555767837) (lf 3260715)) (node (lf 102815008792731) (lf 12953452704) (lf 13208337187768711561254) (lf 3277149)) (node (lf 811043) (lf 630851) (lf 16040960233) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 121510599237781) (lf 3449251)) (node (node (lf 29138736029701) (lf 15301640288) (lf 29138736029701) (lf 29138736029701)) (lf 8254873627) (lf 1135028616360984732) (lf 3522869)) (node (lf 720662262378037388) (lf 55531042021381) (lf 66527500738633) (lf 3342691)) (node (lf 125905692565637) (lf 5436448837) (lf 811091) (lf 116558433779736))) (node (node (node (lf 110510650499205) (lf 12885688384) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783081) (lf 136903762043093) (lf 3227927)) (node (node (lf 99516071190661) (lf 16912449643) (lf 99516071190661) (lf 99516071190661)) (lf 95509714830349899919622172) (lf 14966972575) (lf 3293509)) (node (lf 18144022470673) (lf 47834058006599) (lf 16712016073) (lf 3162479)) (node (lf 1384489) (lf 6376005711) (lf 16712007896) (lf 116558702215196)))) (node (node (node (node (lf 872488965) (lf 138549069316126) (lf 872488965) (lf 872488965)) (lf 1433773) (lf 12396644407632502292496) (lf 139105000063196)) (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 12148170899) (lf 14967087323) (lf 3227943)) (node (lf 1261025489527668744) (lf 1564831) (lf 1062977070778040516) (lf 3375445)) (node (lf 88521357631633) (lf 40136939708425) (lf 16980484301) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 14430134419) (lf 211114554818624)) (node (node (lf 417811) (lf 126458065109076) (lf 417811) (lf 417811)) (lf 99517749035156) (lf 68725718556701) (lf 3522861)) (node (lf 981886983952621714) (lf 811075) (lf 1071984270166999238) (lf 3211615)) (node (lf 29139809902597) (lf 745551) (lf 16040927409) (lf 126453501706256))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 990909030104334484) (lf 3178761)) (node (node (lf 46732801187861) (lf 16643981408) (lf 46732801187861) (lf 46732801187861)) (lf 16845856923) (lf 53332690001999) (lf 3326269)) (node (lf 1302559) (lf 117111747322053) (lf 15638257893) (lf 3506533)) (node (lf 1368103) (lf 5167947789) (lf 2056419) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 15772155968) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 136903762043033) (lf 3408153)) (node (lf 117108525670533) (lf 1432179870104240174) (lf 6510338129) (lf 3375433)) (node (lf 35736342749209) (lf 47833655336967) (lf 893035) (lf 3342703)) (node (lf 10920940892388331929636) (lf 7449731143) (lf 8389615675) (lf 126454307012636))))) (node (node (node (node (node (lf 548869) (lf 98966650126366) (lf 548869) (lf 548869)) (lf 97318121808009) (lf 16040730831) (lf 16980598971)) (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (lf 11879686289) (lf 1117012018962530504) (lf 3391773)) (node (lf 5838675987) (lf 12953575611) (lf 1859683) (lf 3162443)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 1958123) (lf 3375481))) (node (node (node (lf 2483200005) (lf 13422362659) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14027399313) (lf 16846151871)) (node (node (lf 82209907429028706310520840) (lf 117661166649416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 29140480991253) (lf 1810525) (lf 3408169)) (node (lf 118757994471560) (lf 4362477601) (lf 1892455) (lf 3539285)) (node (lf 106113677893777) (lf 119311039013063) (lf 1648378493627121710) (lf 3244417))) (node (node (node (lf 4765048839) (lf 11275075624) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 1531274456545771588) (lf 3252619)) (node (node (lf 29138736029715) (lf 14362083414) (lf 29138736029715) (lf 29138736029715)) (lf 1556646) (lf 139103053717709) (lf 3277107)) (node (lf 51131384602653) (lf 1613893) (lf 1908841) (lf 3375457)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 1071986469257216176) (lf 10200834072))) (node (node (node (lf 40134926082057) (lf 136351522422836) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622121) (lf 122610110882003) (lf 3244303)) (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 35738221977645) (lf 12913153249393756454942) (lf 3408193)) (node (lf 6375596047) (lf 125907571875973) (lf 136904835915945) (lf 3506535)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 1728691) (lf 86871887822876)))) (node (node (node (node (lf 1204357) (lf 116558836432926) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 16040845519) (lf 8389615709)) (node (node (lf 112710479126669) (lf 786499) (lf 112710479126669) (lf 112710479126669)) (lf 7084346957107568115856) (lf 6376104027) (lf 3522847)) (node (lf 5838725139) (lf 12953575599) (lf 1053968771944571074) (lf 3293515)) (node (lf 53330676293661) (lf 127008023060679) (lf 68726792429645) (lf 3506553))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 6107603027) (lf 15973728446)) (node (node (lf 7674638247921714299016) (lf 13422649416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125460) (lf 68725718605853) (lf 3162411)) (node (lf 50029725442067) (lf 12953567392) (lf 13208364209916567371846) (lf 3391835)) (node (lf 303139) (lf 8560262142083443769480) (lf 1958063) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 136350717116456) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 12544200348022960848916) (lf 3326211)) (node (node (lf 15944596496389) (lf 15772336214) (lf 15944596496389) (lf 15944596496389)) (lf 4228341811) (lf 995415378645057692) (lf 3424565)) (node (lf 85837127663781805736280076) (lf 46734143692805) (lf 66527500755017) (lf 3539297)) (node (lf 125906229469349) (lf 1794243) (lf 1007715) (lf 10201096216))) (node (node (node (lf 92919001325703) (lf 109964048269376) (lf 92919001325703) (lf 92919001325703)) (lf 26941055115281) (lf 122060287959238) (lf 3178773)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 33538661785629) (lf 14967038159) (lf 3195205)) (node (lf 999903581619609742) (lf 8412634141899923931268) (lf 136904835899593) (lf 3244397)) (node (lf 15503581351) (lf 14832738445) (lf 16712007896) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 10604077086) (lf 1597587) (lf 1597587)) (lf 483375) (lf 53331750395977) (lf 8389369917)) (node (node (lf 25840603766799) (lf 15435874371) (lf 25840603766799) (lf 25840603766799)) (lf 11289668610479358230546) (lf 8255168603) (lf 3309861)) (node (lf 1253401) (lf 12819325087) (lf 13134568226422340206628) (lf 3244369)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 16980484325) (lf 3244411))) (node (node (node (lf 11074183301) (lf 16912449571) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 14698586323) (lf 8389402689)) (node (node (lf 172051) (lf 117661971955796) (lf 172051) (lf 172051)) (lf 99517816152213) (lf 68725987057693) (lf 3309867)) (node (lf 120407194837147) (lf 565315) (lf 13208364209916567142438) (lf 3293533)) (node (lf 1351717) (lf 745549) (lf 16040960209) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 13087703092) (lf 22541666164743) (lf 22541666164743)) (lf 91277957943850287122137102) (lf 990910679573217476) (lf 3514795)) (node (node (lf 46730922074117) (lf 15435874400) (lf 46730922074117) (lf 46730922074117)) (lf 12819325107) (lf 1826911) (lf 3178813)) (node (lf 990879889489084564) (lf 97926090784102505085681668) (lf 66527500738601) (lf 3375461)) (node (lf 125906229436549) (lf 7315529805) (lf 811059) (lf 117657945423896))) (node (node (node (lf 92919001325701) (lf 125357211287616) (lf 92919001325701) (lf 92919001325701)) (lf 11879702697) (lf 119311441764505) (lf 3277079)) (node (node (lf 117108257235077) (lf 16913358972) (lf 117108257235077) (lf 117108257235077)) (lf 1564735) (lf 1004422578034032798) (lf 3342661)) (node (lf 35736342749213) (lf 56630151028807) (lf 16712016041) (lf 3211631)) (node (lf 26940786663461) (lf 7449747535) (lf 16712007896) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 11274616867) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 14027448521) (lf 16980590828)) (node (node (lf 927837191354310790) (lf 16644595832) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532083) (lf 16846135515) (lf 3260711)) (node (lf 119307817394325) (lf 1581121) (lf 1062977070778040484) (lf 3391829)) (node (lf 106113677910173) (lf 12101532530700077023300) (lf 16980484269) (lf 3416479))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (lf 15906218125) (lf 14698569875) (lf 3162371)) (node (node (lf 679955) (lf 14227955796) (lf 679955) (lf 679955)) (lf 12148048020) (lf 105181121531399715726917660) (lf 3522863)) (node (lf 1286173) (lf 1614019) (lf 1071984270166999206) (lf 3244383)) (node (lf 55528894308389) (lf 745539) (lf 15906709681) (lf 136349106503696))) (node (node (node (lf 40133852209157) (lf 12080382004) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 990910679573102740) (lf 3211529)) (node (node (lf 46732801122309) (lf 16912449632) (lf 46732801122309) (lf 46732801122309)) (lf 1126004372998078618) (lf 53332690001951) (lf 3211583)) (node (lf 6375612447) (lf 125907840344261) (lf 128108608659657) (lf 3539301)) (node (lf 25841275035655) (lf 7315628109) (lf 2056403) (lf 10201423896))) (node (node (node (lf 110511187435657) (lf 136352327729216) (lf 110511187435657) (lf 110511187435657)) (lf 97318390276241) (lf 136903762026697) (lf 3473689)) (node (lf 117110136348821) (lf 1432179870104240158) (lf 6510338081) (lf 3408201)) (node (lf 53328528793625) (lf 56629748359175) (lf 909419) (lf 3482023)) (node (lf 10920940888539839889416) (lf 5302181903) (lf 8255135803) (lf 10469859356))))) (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 14966972615) (lf 2056411)) (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460905) (lf 977398781112287384) (lf 3440925)) (node (lf 2080579591) (lf 12953575599) (lf 6913040483) (lf 3195211)) (node (lf 35736342732825) (lf 118211393167559) (lf 1925347) (lf 3408249))) (node (node (node (lf 4630683653) (lf 14227767331) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 941365585509941392) (lf 16779165918)) (node (node (lf 82209907429036952849072140) (lf 13422559304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661720085) (lf 53332555817045) (lf 3457321)) (node (lf 17044376608787) (lf 11806208975238779502624) (lf 61029808365607) (lf 3359063)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 1958119) (lf 3342721))) (node (node (node (lf 9597689991) (lf 125355600674856) (lf 9597689991) (lf 9597689991)) (lf 3288719375) (lf 12544200348022960848916) (lf 3260675)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 12752142502) (lf 121510330736797) (lf 3309875)) (node (lf 51129237020685) (lf 46734412161093) (lf 66527500755045) (lf 3408225)) (node (lf 99517413531813) (lf 1794253) (lf 130857723101360) (lf 92369177608216))) (node (node (node (lf 79791760533807327459983364) (lf 138550545711156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941189333009) (lf 999917878962176198) (lf 3326223)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 35738221977629) (lf 12913148743045081579550) (lf 3522881)) (node (lf 6375858207) (lf 125908377247941) (lf 16712016101) (lf 3539303)) (node (lf 11745435815) (lf 14832738501) (lf 137454121795762) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 10603986974) (lf 1597573) (lf 1597573)) (lf 385069) (lf 1712209) (lf 68727732019293)) (node (node (lf 112711552868493) (lf 1597536) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 8255152219) (lf 3211553)) (node (lf 5838725127) (lf 12953575583) (lf 1876069) (lf 3342667)) (node (lf 35736342700049) (lf 118210990497927) (lf 68726792429613) (lf 3539321))) (node (node (node (lf 13221568645) (lf 15435874339) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 5704933395) (lf 137454927200446)) (node (node (lf 7674638256168252850316) (lf 15772221512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387137825643986964) (lf 53332555767885) (lf 3195179)) (node (lf 10404369013426366930962) (lf 106115624206496) (lf 13208364209916567371814) (lf 3178845)) (node (lf 319523) (lf 8560262142083443753096) (lf 16040911055) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 138549740404776) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 29139004497941) (lf 136353804124246) (lf 29139004497941) (lf 29139004497941)) (lf 8254906427) (lf 1135028616763703452) (lf 3473717)) (node (lf 85837127663781805736230924) (lf 55530236715013) (lf 66527500754985) (lf 3162467)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 1007699) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 116561118134336) (lf 110511187370119) (lf 110511187370119)) (lf 35737416572945) (lf 122060220809414) (lf 3277077)) (node (node (lf 99516339658901) (lf 16643981419) (lf 99516339658901) (lf 99516339658901)) (lf 68723570810925) (lf 122609976598687) (lf 3227973)) (node (lf 999903581552459918) (lf 8412670172895966150788) (lf 136904835899561) (lf 3309933)) (node (lf 15503515783) (lf 8707854109071898083468) (lf 2040040) (lf 13087506460)))) (node (node (node (node (lf 106662426886276) (lf 15771877406) (lf 106662426886276) (lf 106662426886276)) (lf 876603) (lf 53331750363153) (lf 68726792364093)) (node (node (lf 9961593105863934074886) (lf 15436636262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1482931) (lf 6376087579) (lf 3162407)) (node (lf 2214797333) (lf 12819226783) (lf 13134550210374361710628) (lf 3293521)) (node (lf 87046201075363972919820304) (lf 1646665) (lf 15906676941) (lf 3309947))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 14295916691) (lf 8120967233)) (node (node (lf 3422724115) (lf 14227865684) (lf 3422724115) (lf 3422724115)) (lf 12148162724) (lf 68725718556749) (lf 3326251)) (node (lf 120407060603027) (lf 581699) (lf 128108608413863) (lf 3342685)) (node (lf 29140078370853) (lf 876621) (lf 16040960177) (lf 9664462864))) (node (node (node (lf 40133852209159) (lf 109963242962996) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 990910679573217428) (lf 3547567)) (node (node (lf 46732801155093) (lf 876640) (lf 46732801155093) (lf 46732801155093)) (lf 12819325083) (lf 53332690034775) (lf 3277117)) (node (lf 990878240020267148) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3391845)) (node (lf 810742502202318980) (lf 6241755205) (lf 679987) (lf 10201333784))) (node (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 12953460911) (lf 136903762043081) (lf 3293463)) (node (node (lf 117110136316053) (lf 138555109113976) (lf 117110136316053) (lf 117110136316053)) (lf 35738356244511) (lf 6510338141) (lf 3260743)) (node (lf 53328528793629) (lf 43435608825863) (lf 15638012073) (lf 3260783)) (node (lf 22542605918217) (lf 5436465167) (lf 2056315) (lf 10469769244)))) (node (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 14027432137) (lf 16980590812)) (node (node (lf 44531361882121) (lf 16912449603) (lf 44531361882121) (lf 44531361882121)) (lf 1466515) (lf 14832853147) (lf 3309863)) (node (lf 87971199090824) (lf 35738221944865) (lf 1044961022799544484) (lf 3424597)) (node (lf 106113677910169) (lf 12101532526851584983048) (lf 15906480301) (lf 3441021))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 1062946280693858444) (lf 1744981) (lf 3187075)) (node (node (lf 12013707411) (lf 15772319828) (lf 12013707411) (lf 12013707411)) (lf 12752142502) (lf 139103053766869) (lf 3178801)) (node (lf 33537051025429) (lf 1630403) (lf 1044962122311188646) (lf 3277151)) (node (lf 55528088969221) (lf 876635) (lf 15906513073) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 1761367) (lf 3178765)) (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35738222026805) (lf 53332689936415) (lf 3244351)) (node (lf 4228112411) (lf 112713432342661) (lf 16712016103) (lf 3359079)) (node (lf 56628003282983) (lf 7315496973) (lf 2056371) (lf 15771828248))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 11879686313) (lf 119311307448473) (lf 3490073)) (node (lf 117110136283269) (lf 1432179870104141854) (lf 6510321745) (lf 3457353)) (node (lf 35736342749201) (lf 56630687948871) (lf 876643) (lf 3359091)) (node (lf 10920940892388331929608) (lf 7449862223) (lf 13946297033705294348346) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a2ffc5810bfd 0x136c23148f986f2 0xa5c16048fb86fe 0xc14186822091fb) (w 0x23fe3ce8756860b 0x119a480c0d70559 0x1e8c393490389da 0x1e6e3ce879a920b)) (q (w 0x186a483c5e30a79 0x10ac22449098c02 0x4c407481529217 0x3fc1b184588263) (w 0x54e06782ac81ff 0x49234ec7790d39 0x141c296490d833e 0x21b423e886e921f))) (q (q (w 0x120c451491190fa 0x11fc46049138902 0x1f4a48ac9131162 0x24543f087d108fa) (w 0x1a163ce8684922b 0x1c6a48bc6010c3d 0x1a1a393c7270f46 0xaa40a786cd0f12)) (q (w 0x24662ca89088553 0x203a48dc7930e0d 0x1dfc2ec491d833e 0x1e2436646598cb2) (w 0x1dfe27884688d9b 0x180418585a70c51 0x2486409881b123f 0x17d2491c31b0589)))) (q (q (q (w 0x174c28b49258af2 0x24a618d82c0924f 0x1d1c495c79d0e39 0x10ac2818447125b) (w 0x24be2ca851a888f 0x1d22498c5710a35 0xe3423547498e96 0x1e263c4871e9267)) (q (w 0x53c22689358d0e 0x113c4968502926f 0x24e61ad8454925b 0x11b249dc6010c39) (w 0x234a49ec4f1071e 0x19c4088493f8a8e 0x250e2b985f49283 0x124624b84910a05))) (q (q (w 0x242213dc27b0441 0xd6c22e44978b36 0x251e1438332928b 0x1a22325c64b0ced) (w 0x1d0438646558caa 0x19de10c83c10d6a 0x1a262c285ad0441 0x5a4a4c2870655)) (q (w 0x1c7c227494b871e 0x12cc0a486870ca6 0x194e18783308293 0x193c35b471f833e) (w 0x3bc42846b78432 0xe3c235494d8346 0x254648b8800929f 0x7a4162494d929a))))) (q (q (q (q (w 0x25562ea851692a7 0xeb2339c7830ce5 0x8821f0c3ab07c2 0x1e743654957846a) (w 0x227644e801692b3 0x1b4224bc4cb092d 0xabc4adc7230e96 0x120c467495d8896)) (q (w 0x11ec452495f88f2 0x1c824afc95f1162 0x112c4b0c7590efa 0x132448b49638a2e) (w 0x259e0f382c492cb 0x11324b4c3130441 0x1c8a226c2b10bae 0x12c43f1496b8e96))) (q (q (w 0x252e19f894a92db 0x188a4b7c1a310e5 0x24ac3c349718b16 0x25d63d1875e92e7) (w 0x175c22549778eaa 0x1ad635a821892f3 0x4de21e81370945 0x10f62ce827f0b95)) (q (w 0xae24bdc4b5029d 0x68c199497d852e 0x2516263894492ff 0x2606365879d0d49) (w 0x17ca4c1c3610a3d 0x175c156498588fa 0x26260c187c2930f 0x17224c5c6010c4d)))) (q (q (q (w 0x1e0c321425784ae 0x263e00486b1131b 0xf04004898d0e11 0x26463c18708931b) (w 0x17ba4c9c2970575 0x6f428b45378a6e 0x1936327864c932b 0x1d5c22285d30a25)) (q (w 0x179a327c6510e3a 0x1d2c3944651853a 0x1ca60de81fa8e3b 0x179a3abc29d0441) (w 0x36c22449978c06 0x155c28b49998966 0xc0c196499b837a 0x21d41a5886c8607))) (q (q (w 0x267e2cb851a933b 0x170c201859f079d 0x17024d0c33f0b92 0x17b211bc5c9046e) (w 0x18d443749a388e6 0x269e3048220934b 0x1a02380c74b0e01 0x67419946818cae)) (q (w 0x26ae1a584449353 0x1e7a4d6c0d10fd5 0x190c00447898f12 0x19ec08d46438c8a) (w 0x1e7e2eb84488c8b 0x155c1cf49af855e 0xd2c42f49b180ca 0xa5c15b49b390ae)))))) (q (q (q (q (q (w 0xb6616c85e6936b 0x1b4a355c6570d55 0x263c10c46578cae 0x263e0e889b48da7) (w 0xe7a358c6b10431 0x1c241e049b780ca 0x13ac09a84a28e13 0x1e7433d41358c0e)) (q (w 0xf8c2e044a38d96 0x26e601a82b88d97 0x1bfa4ddc0d7055d 0x35c4d646ff8efa) (w 0x26f62d0851c935b 0x26fe0c981890fd9 0x11124e0c92b0cf5 0x18f400449c3895e))) (q (q (w 0xa2c4d4463d8c7e 0x200425984488c7f 0x1a9e3be86a6938b 0xc6c40d49c78cfa) (w 0x272e32b89ba9393 0x26ea4d3c589134d 0x11124e6c1ad0362 0xa7416e49cf868a)) (q (w 0x274e300862893a3 0x275608d84a3055d 0x18ba4ebc3690a3d 0x155c0fe49d98636) (w 0x42440549db837a 0x277e14280ae93bb 0x276a4f0c36908b9 0x7ac41c49e380ca)))) (q (q (q (w 0x1a8e3d186a293cb 0x11a24f3c47b0bd9 0x246c39d49e98866 0x145248dc4e70782) (w 0x2724f5c2af0baa 0x1940ff425d84ba 0x27be25d890a93db 0xc124f8c5670bdd)) (q (w 0xa0619683330502 0x19da4f9c4bb0891 0x17ba4fac1290256 0x26e44da49f78abe) (w 0x112a4fcc2971373 0xcca4fdc34b124e 0x24a440349fd8506 0x1bb63c986ec93ff))) (q (q (w 0x27fa2b6c56d0be5 0x76415b49ff8212 0xb0a500c21d0532 0x174c2994a0380a2) (w 0x281e285853c940b 0x36c17884bb0899 0x9dc1818220889b 0x1862504c3330506)) (q (w 0x1d2c3ad47898f12 0x1d8e3be87629417 0x228a351c6a30ebd 0x1b3c226475f8ae6) (w 0x76c161444d8e42 0x283e3be8758941b 0xae2508c0ef0579 0x1294061861f0bbe))))) (q (q (q (q (w 0xac2509c4450896 0x266c3a585d50da2 0x1df422287590e46 0xd2c22684bb01b6) (w 0x4cc16e42b1837a 0xb7618582be8267 0xaf2226c5950c39 0x9644ab47238186)) (q (w 0x1df607b84588eb3 0x150a4abc5db0c51 0x189a2a1c50b0b4e 0x1934004499b8b4e) (w 0x285603183a28c9b 0x25a250bc3790a69 0x168c31449698632 0x18a412f82be9433))) (q (q (w 0xb0a18cc6010632 0x96e14b88fd04b6 0x1b9a50dc5070a5d 0x25a447e46e78dd2) (w 0x287e2838532943b 0xc2c47e4a2186f2 0x28964d386289447 0x27ca505ca0b0cfd)) (q (w 0x177c3144a2781b6 0x1a36374868c9453 0x18b431585ad134d 0xf044c886ee9457) (w 0xa5c49446ef86ae 0x28b62ed85209323 0xd2c4734a2f8c36 0x8e40ec4a319166)))) (q (q (q (w 0x13412e4a338062 0xe5619f839484bb 0x14321c9c33f0725 0xcf41b7450d8686) (w 0xdae19e836a86df 0x164a1b6c33d06d9 0x15ec2c845938af6 0x78e0d781e28b23)) (q (w 0xa520f2c1af03c9 0xcd41ac42958362 0xd5e19a835686b3 0xe121c1c3370705) (w 0x15f42d24385866e 0xd5619a83548b4b 0x712284c57f0a11 0x152451041c5835a))) (q (q (w 0x87e10f89a09443 0x22324c6490011 0x191c00446418c82 0x191e35682188013) (w 0x862356c6af0431 0x1ae411942198d66 0x8ce35d82328d5f 0xa5212ac6bd04a9)) (q (w 0x1b1c14a46b38d8a 0x1ae638283c0852b 0xf0235dc7070781 0x1c341e046bd8e16) (w 0xf0638783c08d8b 0x1262363c72b0931 0x1d4c28444998e5a 0x1c1e3a885088e0b))))))) (q (q (q (q (q (q (w 0x1762284c74f0a11 0x1e642ff45d98f02 0x1c363cb85fe8e17 0x1b1a2ffc7950bfd) (w 0x1e7435746c78f46 0x12663ce84988d5f 0x19a22ecc79d0bb1 0x1d2c33f46698e96)) (q (w 0x1a2e374868a8cff 0x8ca335c6e90cd5 0x1ba412a42338dd2 0x1a5e3c8869684ab) (w 0x1dca374c7910e71 0x1e44323470f8f22 0x1ae63c886b88c8f 0x1cc2284c7910a11))) (q (q (w 0x1e4c3b5472b8f26 0x19063c986408e5b 0x1aea356c7930d59 0x1e0c34d46bb8f26) (w 0x1cc63bc87768d37 0x1bda378c7790de1 0x1de400446f78ef2 0x8663bc82188013)) (q (w 0x1bca35ec7790d79 0x1d0438b46f38e82 0x1cd63a087348e2f 0x1b12324c7410c91) (w 0x1b8c37046c58e82 0x199e37186668dc3 0x1b6a350c6e30d41 0x1b8c33146db8dc6)))) (q (q (q (w 0xf261e480168cc7 0x5a1a0c341002d 0x208c00b433d867a 0xcfe19f80168dc7) (w 0x5a1a1c343002d 0xf3400b43c5878a 0x1ce641e8016879b 0x5a3a0c893002d)) (q (w 0x221c00b474b9106 0x1d4643580168e9f 0x5a3a9c8a1002d 0x225c00b476b9116) (w 0x1dde3e780168ee7 0x5a3bcc88f002d 0x1fbc00b478190aa 0x5600a83ce802f))) (q (q (w 0xf3a007c00f079d 0x6cc38240138026 0x1c160d98706879f 0xac2284c1b30a11) (w 0x6f44f542b185e2 0x1e0e0de85188e0f 0x1e460de89550555 0x1e4e14982910da5)) (q (w 0x1e562b48361075d 0x1e464ac88ff0f21 0x3c00980151139 0x25a4160479791e2) (w 0x158c2d385c28f33 0x239c2a988b28f3b 0xafc18987588f47 0x158c483820b0412))))) (q (q (q (q (w 0xcb2104c1eb0b4e 0x283c28a4313861e 0x132431147cf8d9e 0xa6401a82b68fdf) (w 0x28cc0ac48239402 0x10b44c6483d857a 0x344227442f885e 0x46c4e0844e90ab)) (q (w 0x220e25980d110d7 0x174c15e81b50a2d 0x23fc22784450186 0x25e415648879256) (w 0x17c2445c9591256 0x784369488f88e6 0x180431546d383be 0xd411d81d89127))) (q (q (w 0x187c2ef82b70572 0x208c15c48978c46 0x177423548238532 0x336066811a9143) (w 0x7ea099c2990265 0x19d214cc1af035a 0xb02483c1130012 0x268614b89798612)) (q (w 0x7ea4e0c4a70889 0x12944b849eb941a 0x28ce2c5893a9403 0xbf617e821505fd) (w 0x1e5a17fc30f1031 0x181430f4a3589d2 0x19be004866e946f 0x144c28a81bf06a9)))) (q (q (q (w 0x26d40da89ea9473 0x66c3f649eb852e 0xe1c4814a3b8f5e 0xfac25f87969207) (w 0x28f6300893b0c3e 0x1d4249cc4c51271 0x28fe0078013002a 0x2906032834b0745)) (q (w 0x6b40d985151059 0x13be277846c9487 0x291619c83350889 0xc14523c59d1275) (w 0x292e083898c9493 0x24ec2ce83051125 0x293e2ce8304949b 0x1b02528c31b1125))) (q (q (w 0xf5413885930e5a 0x1da42c94a538452 0x16c0fe4a558d72 0x29562bd8a5494af) (w 0x296613886470d7d 0x1c4252dc0270a31 0xcec51c47118d72 0x106438986ed0d76)) (q (w 0x28e611485928ddb 0x9c1aa864d0de9 0x11c42344a5d866a 0x169c4c54a5f8866) (w 0x298e013811a94c3 0x299619b83351361 0x1432533c57f0a29 0x262c14b85e70b4e)))))) (q (q (q (q (q (w 0x21bc43d84330c02 0x29ae185832a94d3 0x194a536c5d50a65 0x292c48d4a6f8342) (w 0xca618583289237 0x292e21689ab0831 0x29c62c683510c9d 0x22542c585a70b8d)) (q (w 0xcd419d85310a26 0x25d43c388ff066e 0x19bc0714a738f0a 0x19be278880681c7) (w 0x14ca53ac9a11241 0x29444034a778086 0x29d653a887f14f3 0x29ee12482431435))) (q (q (w 0x29f602d80d50235 0x17ac28a8a0f0f15 0x89453a8a7f8a0e 0xd442174a818452) (w 0x2a0e5228449089e 0xf041a888870f0d 0x29f454180c70c9a 0x41c3c3892b148a)) (q (w 0x21e2542c78f0d02 0x2a142f54a8794d6 0x2082542c263150e 0x2a264188835149a) (w 0x286c51c81f514fd 0x29ec27385a5076a 0x139e2f5878512ea 0xfe4545c3ff0a59)))) (q (q (q (w 0x1ba438784e789ce 0x9c436086bf0e5a 0x17ac3c2897514f6 0x1afe26a8a750a0e) (w 0x1afa360c05b14c5 0x193235fc4d51502 0x7e40df811b016a 0x1c3e534887e8dd3)) (q (w 0x6d40fc87230235 0x2a14511870e8e47 0x13f435f84d909be 0x18dc31884d51512) (w 0x1c3e0208a768d7f 0x1cb4398873d09cd 0x44c33886750ce6 0x25d408d80b50e1e))) (q (q (w 0x17ac3c787850d02 0x17c26a8a750a0e 0x193c3c385ea89cf 0xd4433580a307be) (w 0x19c43c785ea8ce3 0x29f40b281031236 0x1e342f5467180be 0x19c6338872d8cfe)) (q (w 0x246a39eca6b10d1 0x28c01180e3010a 0x41c08d81650206 0x17ac3c786810cd6) (w 0xa84543873d0ce2 0x17c26a8a8904c6 0x139c26c84df09ce 0x18dc27e84fb0d7e))))) (q (q (q (q (w 0x13c431540238c62 0x201c042c6010636 0x5c419440a390fe 0x294c391851481c7) (w 0x25d43a48a7b0a06 0x1e143c6868111fe 0x141c2f5878f0f0e 0x98c05180e314ea)) (q (w 0x137e27889208653 0x46c38780b5120d 0x145419a86c103f2 0x140c5298a430a26) (w 0x23fc4ba874914f6 0x1e1c3c2878d0d02 0x137c28385eb0f1e 0x98c05180e30652))) (q (q (w 0x6fc01385168653 0x46c38780b5120e 0x1e1434088ff12ea 0x141c2f5878f0f0e) (w 0x139e5448a750e7a 0x1bdc2d283830a59 0x104c08986750e62 0x140c38780b5082e)) (q (w 0x1a044ba87490236 0x17ac3c787850f1a 0x99c27384df0a0e 0x28c071832900be) (w 0x28e428a40e384c6 0x113c0fc85d307a6 0x274a089c11b0892 0xf4c1aa43298b4e)))) (q (q (q (w 0x137e1ea8a388707 0x1db437a83830a32 0x290a1c1c6430c9a 0x293a109c21314a6) (w 0x224c273c93b0b06 0x13f6283851289f7 0x38e318863701c5 0x44c08186430ed9)) (q (w 0x44e5228a7d020e 0xbec338c12f02d1 0x106410883bb07ee 0x193c1e9834b04e2) (w 0xed452543f794a6 0x91c0b4812f0776 0x1c541fb8215048a 0x190c36f86830d86))) (q (q (w 0x23fc08980c701a2 0x24ac5228a7d020e 0xe0c19d85148227 0x40c032805b03f2) (w 0x7f21fbc1070236 0xe0c0f286bf80ca 0x1a64138822514fe 0x294c32186410d86)) (q (w 0x1b060df8a5a8707 0x1b0408381030705 0x1bb21c1ca5307ee 0x22641d983bd14ca) (w 0xe0e52983830772 0x1dc431e86e914ad 0x6d44c943b38ed2 0x30c08c81fd0773)))))))) (q (q (q (q (q (q (q (w 0x40c1d984df07ee 0xe0c124824314e6 0x140c20782130226 0x23fc3808749020e) (w 0x1e3434086ab0d1a 0x98c2f5878f0f0e 0xa5c161411382fa 0x1a9c3c585ea8427)) (q (w 0x6d410981db03fa 0x1cb408d80c31326 0x38c089805f02fa 0x8e31b86310046) (w 0x38e1eb83dd0a31 0x144a089c5df0c3d 0x245c479438392e2 0xfde2218a5c8767))) (q (q (w 0x288c26fc91710fd 0x1bb61ee85128dd3 0x18b2374c4a50dd1 0xc2c16046f78b4e) (w 0x8e37480228e2b 0x169c2b0838d0a75 0x1c3e283870e8e47 0x186a398c43308b5)) (q (w 0x18dc011473d8b16 0x1db603283a08047 0xe8244cc57b14cd 0xe419e49078822) (w 0x264e032811a9237 0x8a525c4170745 0x2f422440238c62 0x4c3a040bd818e)))) (q (q (q (w 0x13a4527c00f002a 0xc144e98893081a 0x239c49d859b0b3a 0x21d4529c8e30c62) (w 0x18ba011c0230c6e 0x1aac4f54a578b4e 0x271c10049eb8f1e 0x27ac2f549c78236)) (q (w 0x169c2a040238046 0x27ae48b88c28a83 0x88209dc19d0275 0x21c0a64a5b84ee) (w 0x28fe43d8a3e94c7 0x25f2396c72d0235 0x18c443f4a658186 0x30c1dc4a678c6e))) (q (q (w 0x29ce2b0854094d3 0x13b453ac5ab1315 0x17ac3b1878a94ef 0x1e2e41182208ec7) (w 0xcfa411c1db058d 0x18dc43a4a81802a 0x1b143b78590950b 0x8c2aa8a84950f)) (q (w 0x8e011855514a6 0x294e132826b0d69 0x2a162d481ed0a79 0x2a26011863710e1) (w 0xc2c53582831455 0x3c009876a951b 0x28aa547c8cd002a 0x23345264a91860a))))) (q (q (q (q (w 0x2a3c2d58628949b 0xc141f58a4d0936 0x245c3008a471276 0x2a24466863111a2) (w 0x176c31740238046 0x293631a887c919b 0x10cc2354a898046 0x25a43154a93871e)) (q (w 0x11ba54ac601148e 0x76c0fe4a978866 0x2a6e35582c71533 0x166c2e383e30c35) (w 0x13a427682590f2e 0x1e2c2d6898b0c52 0x23dc4788601148e 0x132c261879691e3))) (q (q (w 0x233c54488f0953b 0x8e511802303e6 0x89c28a85cd0c31 0x1e6c47f8229044a) (w 0x9dc1828a248453 0xe341d642778506 0x107c3cb48f18ac2 0x2a544594a25883a)) (q (w 0x2a26457886d0c6a 0x2a7e12d8a470f15 0x22bc43686351166 0x1872550c06503e6) (w 0x18d445946058c0a 0x2a9630085e69547 0x17c42af84650a1a 0x2a2431a88b30bde)))) (q (q (q (w 0x22be43688af052e 0x2a2654a86351185 0x145c505ca0b0235 0x26d415c81b50186) (w 0x2a9e14b88ed0a0e 0x2aa64c585851529 0x22fc5444aa7954e 0x27e40ec4a89911e)) (q (w 0x18d455341d9936a 0x2a241a585ef0abe 0x18d447349f98aae 0x27e64fc88e3152a) (w 0x2a26219847308d1 0x41c0818a7d0c85 0x2a844fc88ae954f 0x30c15c48af8046))) (q (q (w 0x21ae14b84b110d6 0x21ec4358a9510fd 0x22bc447886f133a 0x179a435c0231542) (w 0x119428688fd0c4a 0xa5c2f785f10abe 0x161c23285e68c4b 0xa5c31285f10b12)) (q (w 0x1896009891a88cb 0x21ae011846510d5 0x115a216c42d1381 0x21aa457c43308e6) (w 0xa0c52d486b951a 0x21ac23280229237 0x21ae3a3850288cb 0x64c4e0c991100d)))))) (q (q (q (q (q (w 0xa043d649f982fa 0xcca140c313102e 0x5c414048178516 0x11944fc819102fa) (w 0xe1c1c78a808503 0xd7e1af83ae88cb 0xdbe1f0836f0755 0xe9a1f0c5870a19)) (q (w 0x1162017c3ad005e 0x11dc4a140ed81da 0x8e0118281075b 0x269c11083150c51) (w 0x18a2140c28504f2 0x18d4468450d8b5a 0x166c26289088b0f 0x9e404d80ae93f3))) (q (q (w 0x8c2c388708137 0x2be52381d88047 0x21c2011c1f30046 0x15cc4c241d98c6a) (w 0xa0614085c884f3 0x121a011ca230045 0x18452549858ae6 0x296e1f4836c9497)) (q (w 0x14b2540c5a50a59 0x1692550c3f507e2 0x169c2e247758eea 0x119e27484668b8b) (w 0x2aae2d385610a75 0x2ab61a980d5089d 0x14de29d85370a79 0x133a557c47b0be1)))) (q (q (q (w 0xb121e3c4d3078e 0x101c1ca44cf83b6 0x2ac62ca861a89a7 0x1862559c30b0659) (w 0x169c13b45cf8b9e 0xde41a5839e956b 0x2ae62cb85ca956f 0x274c19585b71275)) (q (w 0x2aee2ce86228b6f 0x14412f853903e1 0x2af603783408a73 0x14ea55fc5951275) (w 0x1bac1ab4ac18b4e 0x281447c4ac38c7a 0x2b162d98626940b 0x1c9e47c87271355))) (q (q (w 0x2b1e3908a0f0a2d 0x2152564c30b0b6d 0x42c32648558696 0x17ba565c3c1020a) (w 0x11dc2f94acd8ae6 0x2b3e0ce83128be7 0x113a568c6fb0741 0x124c2244ad38696)) (q (w 0xb5c3ac4493891a 0x179a16bc333065a 0x6244414ad58a16 0x2b5e2588a449107) (w 0x250a56cc4870be1 0x256c1564adb8906 0x2b7e3c285ea95bb 0x2b8607d836308b9))))) (q (q (q (q (w 0x2b8e2d783890a75 0xaf2572c1cd0579 0x36c15642d785ae 0x2ba611d81d695cf) (w 0x1c7a575c28712fd 0x1fc0914aed850e 0x2bc61b0845895df 0x2bce2d584f30c59)) (q (w 0x24ea310c4c90c41 0x132430f4af58b42 0x2be6252891695ef 0xab257dc6570eb9) (w 0x17c257ec6590d92 0x16ac3164aff8902 0x2c0e2a285ee9603 0x2b02582c5a30a59))) (q (q (w 0x35c2254ac18a16 0x17ba583c3350672 0x11c449c4b098aea 0x10741d749398866) (w 0x2c360cf83129617 0x1172587c5dd08d1 0x115a588c0f706c2 0x16543024b13886e)) (q (w 0x96612c85c68c0b 0x17aa2e3c43715e1 0x10e4234497392e6 0x24ce21d8932962b) (w 0xe9a58bc41d0b91 0xe1c20e856906c2 0x68c07781549633 0x2c4623f8b1082ab)))) (q (q (q (w 0xcec19a85470a25 0xc36186850c9637 0x227a286c5e10a35 0x18dc31888691592) (w 0x2c7e14f82c2963b 0x2ba628f8ae90a35 0x2c744464b218bc2 0x171e07385c69647)) (q (w 0x226a592c5990a45 0x2022591cb2313e2 0x2c9e26e81db1246 0x291428984a50e79) (w 0x221456b889f0c02 0x1c6c19d833515fe 0x2c9c299473d8eaa 0x1cf4482897508c6))) (q (q (w 0x1cf619d8339066e 0x220441d84831249 0x1cf639e85490a96 0x226c39e89f71129) (w 0x1cf65918891163a 0x226a448c30b0589 0x1cf44448b1d155e 0x8e40eb473d911a)) (q (w 0x22562cc851c9113 0x1d3a56bc31b058d 0x22fc009800f002a 0x269c18a8132917f) (w 0xc562b389e68267 0xe52139c27304f5 0xe9c1d784090096 0xde40fb839e84f7))))))) (q (q (q (q (q (q (w 0x12341e04b1d9442 0xe40eb43dd87ba 0x14cc12781e29647 0x64c4c44b278a5a) (w 0x32c06e864c9313 0x4c00a87769653 0x274a595c7df001e 0x1e4c1564b2d92d2)) (q (w 0x119e21c84668f27 0x47c090807d0909 0x2cbe1f8838480fb 0xadc4b481c7153d) (w 0x23f44f882971062 0x18d45118820953f 0x2a7e54f88351056 0x6cc0d783790a65))) (q (q (w 0x6b40d786be9663 0x2cce318882a8d7f 0xd2c28b4b359066 0x1e2a59bc1b3035a) (w 0x20c418c8a47089a 0xb6218cc601052e 0x71c0e6822107c2 0x96c06082b71062)) (q (w 0xa5c16181eb11fa 0x3044dc86e28183 0x30614b82c303d2 0x25f215bc30712cd) (w 0x10941d740c18182 0xc1e0f68a0685b3 0x1122371cb331069 0x30418c478b92e6)))) (q (q (q (w 0xc6602f811a8183 0x2a7c41980c10dc5 0x1b8e31b882a8183 0xaea4b9c59b1275) (w 0x7444de49b98bca 0x10cc2388af0937b 0x2a7e1f4836a940f 0x46a485c4b11215)) (q (w 0x159c5214b39830a 0xaac2f785450c26 0x207c47f8959035a 0x2cee59a81b10182) (w 0x2c5a59ec36108b5 0x7241064b178b56 0x27dc4174b3f80ea 0x1d8413c88251662))) (q (q (w 0x209c59988331676 0x2ccc2f788329663 0x2cda598cb310a8a 0x20b44178a2112ee) (w 0x15cc2b3855f104a 0x2cce2f78545035e 0x2082598cb351662 0x20bc4158637123e)) (q (w 0x17ac59888350a8e 0x207c4e689590f0e 0x2ac44164b3b8182 0x129459d85f7106a) (w 0x196459880d70892 0x30440f81b30362 0x12944e74ab18856 0x1654285861b0a36))))) (q (q (q (q (w 0x15542a7882d105e 0x25fc3f349cf8a8a 0x98c19080db1042 0x195c14c82ab055e) (w 0x273c2f5878f0d56 0x17dc5988835035a 0x207c0d981b10cb2 0x2ac43e2842b0182)) (q (w 0x68c18182728533 0x2082181c83112fe 0xc0e18188318dc6 0x207c4cc8aeb0fcd) (w 0x20c44158b3b8182 0x1f142158299103a 0x273a14cc8331562 0x20ac59d881d0c02))) (q (q (w 0x17ac3e286e31042 0xa643648785139a 0x207c2158b31106a 0x20b214cc8330182) (w 0x2072371c555089a 0x36c3f386e30606 0x273415785eb0f8a 0x30440f81ad0362)) (q (w 0x195c32c87870bee 0xa64392871b1256 0x20d40d981b11066 0x26aa14cc42b1662) (w 0x2ccc14c430392c2 0x18842ee845a8533 0x209a310c7e70992 0x2882371c29915fe)))) (q (q (q (w 0x209441786bf0d46 0x27c441685730abe 0x1f142f78545035e 0xd1431046bf8dc6) (w 0x145c06180cf0b16 0x195c47f82af1486 0x20bc51087670ec2 0x15bc2b28825105a)) (q (w 0x6b40d881af0af2 0x209c060881f0366 0x151459888350532 0x1afc40e41ad8bde) (w 0x6b637187c5035a 0x6be31b8ac91041 0x6b44198b31106a 0x155c59b41ad9056))) (q (q (w 0x6ce55787c48363 0x207a14cc88f104d 0x195c0d980c1139a 0x20b441281b10eba) (w 0x20a42f785670ae6 0xa64584881d035a 0xca2060c1ad1052 0x6bc41941ad85ea)) (q (w 0x2cb20d7c82b0182 0x20d20d8c59d0b4e 0x30459a41af835e 0x1cf43e640c1835e) (w 0x6ce19d8704835f 0x142214cc33b079d 0x2c1c0d743cf8676 0x159623f85c68a13)))))) (q (q (q (q (q (w 0x287a2b7c4791265 0x151c50d45798a8e 0x18862a3870e8b8f 0x2c6235fc28b14dd) (w 0x15ec1ee46e388e2 0x1c162a38a7e87bb 0x2a4a387c5571481 0x68c504473d88e2)) (q (w 0x1f3625b8a708f8b 0xdbe1d5803706dd 0x1f9e42680711139 0x207625384af0781) (w 0x189240fc5071329 0x28043c14625802a 0x24ac47f89ab1043 0x154e2a985eb0f0e))) (q (q (w 0x2b0a412c1c3055d 0x256c15948278182 0x246458488969053 0x6d4563844e9057) (w 0x141c4be89b50186 0x15cc43b8875133a 0x17bc2a2855f0ace 0x11342ed851c905b)) (q (w 0x1324416886e905f 0x1dba415c82b094a 0x2c7428b47178e2e 0x1c844ba86ff141e) (w 0x141c21589ab0e36 0x292c0438148905b 0x198c0968873137e 0x164c3b487710c7a)))) (q (q (q (w 0xdf40df81b914aa 0x145c28983d507e2 0x1bfc507870f1362 0x1f2c42a80d10e42) (w 0x12944168871155e 0x20ac3f6860b10d2 0x21b42ba88390a8a 0x26742af88770a0e)) (q (w 0x159c43a886f0ae6 0x283c1c1412d8182 0x2abc3e588550e42 0x526283882d10e2) (w 0x4b40a484b310e5 0x20ac3f6886f133a 0x21dc2ba88390a8a 0x21b42b388750abe))) (q (q (w 0xfa4311412d8ae6 0x17c422988968293 0x15d42b3812d12fa 0x2bec28b412d8bde) (w 0xde42964383855e 0x293a229c50707d3 0x264440d466391c6 0x2d452e470f90ce)) (q (w 0x2632415c0c10236 0x304231810506fe 0x20ce39d84e49063 0x10e423748358d76) (w 0xf04254844490ab 0x304326882711c7 0x18f433680de9267 0x8940e240df8182))))) (q (q (q (q (w 0x256e47a8a08844b 0x1f924b0c50711a9 0x1eaa3d6c7ad0316 0x1eb63d681770302) (w 0x1e1c32b88ff0e0d 0x263606b85eb0f1e 0x11b24cac05108d9 0x1be41c249b18096)) (q (w 0x24061488900937f 0x27d24e6c5e108b5 0x30436949cf8182 0x18f6060863c8da7) (w 0x1902004c0c10011 0x30421746418182 0x1936060864c885f 0x1922321c0c10c85))) (q (q (w 0x30435a46498182 0x1ade06086b68d6b 0x191a358c0c10d61 0x30435646478182) (w 0x86606082188d5b 0x19da4fac0c11505 0x30452946778182 0x287e0608a589413)) (q (w 0xfda520c0c1154d 0x30452e43f78182 0x293e0608aca9487 0x2ca23c9c0c10f25) (w 0x103c2e540c18182 0x1f8423a88ce94a7 0x11cc24087d494b3 0x11ec3e9448194b2)))) (q (q (q (w 0x25c0b44a59916a 0x17a42408a5894bb 0x22cc20b87be8903 0x14541ec859294b3) (w 0x29be0de8507103e 0x1ad434182530ce1 0x196a338c6490c86 0x1a60348a718c7a)) (q (w 0x5400780130ef1 0x19341e04a7f91b2 0x132c2618b2a9507 0x126c2068b2a9527) (w 0x245c1f58a9113a6 0x291c3ef8a491276 0xcbe0d2832e87d7 0x5223efc5950b95))) (q (q (w 0x6f4157414987ce 0x5e40c287e487cf 0x35c06787f29493 0x2ac62f282c0954f) (w 0xde41bd80c10531 0x250632089409587 0x1c2206fc0b501bd 0x1d5a563c4db09ae)) (q (w 0x1d5e16282c103ce 0x2b9a565c9690c5d 0x24ac4d74ae785ce 0x26be3c787870cae) (w 0x6f41004b078bd6 0x16142c486289633 0x19344df45858616 0x1474591851a8b13))))))))) (q (q (q (q (q (q (q (q (w 0x2c76153844e937f 0x2c8e115822f0a29 0x2ca614882930da5 0x802598c34b103d) (w 0xde45024b338376 0x29c65388066940b 0x160c31a893b11e9 0x160e46c858510f6)) (q (w 0x11aa2c2c6d303f5 0x25d4502487b80a2 0x1441c948d9920a 0x20b62a8882c91eb) (w 0xe4a502c1bd0555 0xd2c225404f809e 0x2cde0628a82966b 0x222a59dc2910555))) (q (q (w 0x802445c0d70696 0x106a5a0c1b904d6 0x118459347118e22 0x145a310c5070c42) (w 0x15e2593c1bf06a6 0x2d160f08b438702 0x2d1e082810b0c99 0x208a4f0c0fb13c1)) (q (w 0x1aac15581fb051e 0x11e457748238cae 0x249e1a5892695df 0x7fa5a4c0dd0c85) (w 0xfe1c2803f008a 0x10ac231804301bd 0x6bc2f58785120a 0x740df8200870b)))) (q (q (q (w 0xb4616886c6837f 0x17f4289865907ee 0x1dc428388310b26 0x241406380d5168e) (w 0x1bb422243f78856 0xfdc369451386a2 0x35408c8b4103fe 0x45c19343f7818e)) (q (w 0x17fc16782cb0d8f 0x2a5446e45ff892a 0xb3416486c68ddb 0xfdc2ff8659052a) (w 0x1e3c35586e7072e 0x23fc28385130542 0x192421587871256 0x25d45a280d50c86))) (q (q (w 0x18cc46a85eb0f0a 0x1acc32c42c9818e 0xb2410bc581042e 0x354150842b0012) (w 0x25d45a28507018e 0x31e46a85eb0f0a 0x286c2bc83fb0b49 0x1dec51c870503ea)) (q (w 0x227a0faca7b0ee2 0xb265228b1b1402 0x25d41648b4703e9 0x141c28980d50f0a) (w 0x17ac3c3892b11fe 0xd5c47142cd8856 0x2b5c40743f78dea 0x169450d81db07f7))))) (q (q (q (q (w 0x19641478295042a 0x1dec25e83bb091e 0x25d45a386490e6e 0x1e1408285070542) (w 0x11241eb83350212 0x24ac215844b06a6 0x286a2bcc5eb0f0e 0x17fe2be889903ee)) (q (w 0x1e144ba8b450af1 0xdfc54545798bd6 0x2410b83c11062 0x12ac08286b3968e) (w 0x141c5a286330af2 0xa843c28975120a 0xd4c22483d7066a 0x1e1c495842b0896))) (q (q (w 0x15e642288d50bd6 0x25d4482842b0d65 0x1af439984bc8d67 0x124c39b84bc8d7b) (w 0x1e144828463168e 0x112422583d7066a 0x1b1e3c3892b0856 0x1eda471c4890755)) (q (w 0x46c02f848905b2 0x238c1b886c7030e 0x45422f843f0bd2 0x112c1a2878f0d02) (w 0x17ac3c3892b0856 0xeec25e42d98ac2 0x1b1c01fc03f1403 0x2d1c0c386f90e6e)))) (q (q (q (w 0x1a0416c80530236 0xf5c19a878f0d56 0x24ac21584490896 0x18cc29285eb0f0e) (w 0x10ac22583530696 0xb662f587871256 0xfe37c8737007d 0xdc423184d50dd9)) (q (w 0xc9408d805311c6 0x158408a845f0bd2 0x1e3c340843f0b06 0x112c1a28785120a) (w 0x17ac3c3892b0856 0xb662bc82d90c66 0x10ac225834b114d 0xb642f587871256))) (q (q (w 0x2a5216cc8450c6e 0x18dc16c457989aa 0xb6406388a685b3 0x23fc31982c90a4a) (w 0x31e2f587871256 0xb32164c065156d 0xb2416c80c70c66 0x31e2f5878d0e02)) (q (w 0x237446a831b0651 0x85a164c109101e 0x18cc16442cd8afe 0x18dc4228637018e) (w 0x23742878896818f 0x112425284a70952 0x10ac2f587871256 0x174416882948593)))))) (q (q (q (q (q (w 0xb6651187ec85a3 0xb22363ca9915ad 0x2c9c28986b314ca 0x1e14150842b0a0e) (w 0x17ac3c388ff1256 0x1122164c10b020a 0x10ac3c3892b15f2 0x12c443946b38bd6)) (q (w 0x288c44bc87f0ddb 0x24ac06384490d66 0x1ace2f5842b0f0e 0x7f4100824303c9) (w 0x190434c8a691517 0x1acc08c810501aa 0x1e3c355810b0592 0x2d1c40e42c98bd6))) (q (q (w 0x24ac215844909b6 0x21ca359c5eb0f0e 0x29a428b4a9594ce 0x24ac19a833b0896) (w 0x1e1c1648a6991fe 0x200a164c42b0bd6 0x31c41c81091342 0x84414a40c78592)) (q (w 0x2a2c32c82c9838a 0x293c34c8695091e 0x192414c806506e6 0x4145a388270c82) (w 0x241423183370216 0x76c29f49a187ae 0xa443681fd0aba 0x142c4d0834d0042)))) (q (q (q (w 0x10ac231837110ee 0x14fe43c8875120a 0x209c01080290d8d 0x201c14b853f06f2) (w 0x4143c786ab0542 0x118c19b81090216 0x112c1eb8785120a 0x1e1c495842b0892)) (q (w 0xc94100453f8bd6 0x1b1e010802914fa 0x2a6619b8379104e 0x41400482cd1341) (w 0x241423183370216 0x2ade14b8ad69343 0x268254cc3d71531 0x112c29f8a990d8e))) (q (q (w 0x1aac34082a10892 0x118c3c3892b0f1e 0x17ac3c289050856 0x246229fc10b020a) (w 0x140c43946c7894a 0x11144138a9987a6 0x6d454583790d8e 0x24ac3c786ab057a)) (q (w 0x1a643c687490f0e 0x241423183370c82 0x21d421585eb0f0a 0x12dc54c84449637) (w 0x24ac1bc837f1266 0xcdc3c687490f0e 0x1e14482842b08c6 0x7fc10781e49267))))) (q (q (q (q (w 0x2a665458225038a 0xb3458d893310fd 0x192434a8a990012 0x118c19b86410d32) (w 0x1aac3c289050856 0x24ce15085eb0f1e 0x83c1158301064d 0x8ae11281c50422)) (q (w 0x7f40ed829707f5 0x1a5449986370456 0x46432086490dba 0x14fc06180d5022e) (w 0x1aac37380c70542 0x42408581050f1e 0x24142158463066e 0xcca115c5eb0f0a))) (q (q (w 0xc06100817104c6 0xfee010802914fa 0x1aac3408379104e 0xcdc08581050f1e) (w 0xf5c3c2890508c6 0x24ac21584490896 0x268229fc5eb0f0e 0x1a04150853f07f6)) (q (w 0x112c3c2878f0d56 0x1e1c495842b0892 0xde441343fb8bd6 0xcdc08581051342) (w 0x14fe1eb890508c6 0xfea36ec6a11515 0x8ae063822b14ca 0xb343b683f30781)))) (q (q (q (w 0xcd45a38009104e 0x201a1fdc461020a 0x4241928933956e 0x8040fe81db14fa) (w 0xfec01086ab0052 0x1a04085844907ae 0x1c0411584930f1e 0xa8406387850f1a)) (q (w 0x1e1c495842b0896 0x1aac18049a18bd6 0x29f44d085eb0f1e 0xa841fd80210052) (w 0x1e343808785018e 0x1a04085822b0926 0x112422583d70f1e 0x17ac3c3892b0856))) (q (q (w 0xc060ce880e8457 0x21e2115ca650455 0x246446e43fb8c66 0x1c3432c49a191a6) (w 0x1a6434a8a988e1b 0x238a532c6410c92 0x8940ff48e38ad2 0x235c1e04ab783fa)) (q (w 0x2d2e11588449637 0x2d36010839b104d 0x1acc27c80210235 0x112c224878f0d02) (w 0x17ac3c3892b0856 0x2afc318884e89f3 0x31c11588471696 0xa4459182f2818f))))))) (q (q (q (q (q (q (w 0x8ae42881bd0566 0x6f415982e514dd 0x1acc49488048d67 0x141c32c828f0456) (w 0x12f41dd848f0b12 0x8ae19b86490db2 0x6f4359c6170565 0x2d2e42e8847931a)) (q (w 0x23fc32b834b0456 0x112c1eb81090216 0x1cdc3c3892b0892 0x118c19b8b470ee2) (w 0x4143c289050856 0x2d3e09e85eb0f1e 0x1b1e43a86c710fd 0x27b2517c595145d))) (q (q (w 0xa443638a09141a 0xefc2478659051e 0x4f45a38737097a 0x209c1bc86490366) (w 0x118c19b810b020a 0x112429f83d7120a 0x1aac3c3892b0896 0x10ac2f587850f1e)) (q (w 0x12a41fd8a4e8d8f 0x2d3c41383730d8e 0x118c19b810b020a 0x112c1eb8785120a) (w 0x1e1c495842b0892 0x17fc1e043fb8bd6 0x25d43c388ff0b12 0xaca2ffc3370f0a)))) (q (q (q (w 0x2174363c1bd05ce 0x23fc32b822b10e6 0x42c22483d70212 0xcdc5a387710e6e) (w 0x4143c2890508c6 0x10ac225834b0f1e 0x8ae2f587871256 0x8ac4f788470fd5)) (q (w 0x10ac224878f0cae 0xfec2f587871256 0x61c43c8a4e8457 0x118c1b983370956) (w 0x209c08d87f70856 0x1a041fd822b169a 0xcdc08581050f1e 0xf5c3c2890508c6))) (q (q (w 0x24ac21584490896 0x1b5a115c5eb0f0e 0xa4411382f30432 0x21e442889bb0566) (w 0x8640a282b28433 0x1e3c32b832510a2 0x1e1c495842b0892 0xaca10cc2430bd6)) (q (w 0x1b5e42883fb8c2a 0x1b5c18f82b310b9 0x29f40fe82010432 0x112c11580210052) (w 0x1aac340842b0892 0x1e1c495878f0cae 0x35c42e42198bd6 0x86606382190457))))) (q (q (q (q (w 0xacc36bc22f0b25 0x21744c681bd108f 0x2d1c3b8878f0cae 0x1e144828463066e) (w 0x10ac224844b07ae 0x27b62f587871256 0x99c0ff824d0149 0x123c32c82910d6a)) (q (w 0x12f40448197077e 0x65e46b8a4e814b 0x2a2c0db80a50956 0xde41cc83730366) (w 0x14fc5a688270236 0x19ac355868113da 0x192418e81090f1e 0x1a643478b470e6e))) (q (q (w 0x41431e865f0c82 0x1e144828463066e 0x112422583d70216 0x17ac3c3892b0856) (w 0x209c1b98196814b 0xf5c05284a91696 0x1e3c32b84490896 0x42c08287871256)) (q (w 0x24142158463066e 0x29611585eb0f0a 0x1cd40cbc3bf0979 0xbcc36a86d90c8e) (w 0xacc1488145044e 0x51618e885d1376 0x90c0a283fb10b9 0xf5c01481fd0402)))) (q (q (q (w 0x16c53e84490896 0x10ac10c80a501aa 0x1e3c32b86ab0d02 0x31c2f587871256) (w 0x1db41f98b1a814b 0x4142308b47104e 0xf5c24983350216 0x51621584490896)) (q (w 0x2c8c5a387710b25 0x26340de85110566 0xcd447f865710ba 0x10ac224844b07ae) (w 0x24ac3c68701028a 0x2d2c2f5878f0f0e 0x195c2158449028a 0x1c043c3892b0f1e))) (q (q (w 0x29406385eb0f1a 0x8663248294828b 0x516063822b0289 0x2a2a14ac0c710b9) (w 0x1ab41ff86990a5a 0x7f410082430cee 0x205418482c6877f 0xc7c11389ff077e)) (q (w 0xacc14785d50522 0x8040ed82951376 0xf5c014846103fa 0x1124225849302ba) (w 0x406a805b14fa 0x10ac0528145000a 0x1e3c32b86ab0d02 0x1e144ba87871256)))))) (q (q (q (q (q (w 0xc2419440058bd6 0x18dc4308851014b 0x118c19b810b1062 0x20144318785120a) (w 0x219c25784a70212 0x24ac21584490962 0x194a0a2c5eb0f0e 0x64c100885104c6)) (q (w 0x16c53e802902e2 0x1aac340844b028a 0x10ac3c3892b0f1e 0x51608488050bd6) (w 0x219c4e985bb0ca5 0x26cc2078631074e 0x129c2168503068a 0x219a14ac309033a))) (q (q (w 0xfc428184b10652 0x2d1c41883c110c2 0x45c31b88510612 0x42c0a280d510c6) (w 0x1d242158463066e 0x17ac3c289050f1a 0x270a184c109100a 0x143c14a830906a2)) (q (w 0x117c24487871256 0xdc408a843f0bd2 0x21444d68109100a 0x118c0a281170c6e) (w 0x24143c687490856 0x209a14ac5eb0f0a 0x2074222850307a6 0xa5454c837906fe)))) (q (q (q (w 0x190432486990d2a 0x35408b8119168e 0x1e3c3558863028a 0x1e343a487871256) (w 0x118c19b810b020a 0x17ac3c289050856 0x2c8c31b82f281ab 0x26ec15986d90522)) (q (w 0x26340de86490a22 0x23fc3c7865706a6 0x118c19b810b020a 0x112c4cc8785120a) (w 0x10ac06b84490962 0x45e2f587871256 0x4665a685010235 0x112422584af022e))) (q (q (w 0x42c19b80d501ae 0x1a042158463020a 0x24143c3892b0f1e 0x219a06ac5eb0f0a) (w 0x2b3c42841178c62 0x201427c89ad0c6e 0x35426e885310c6 0x24a20a2c005018e)) (q (w 0x15fc40a8659051e 0x142406b84f90b02 0x1406a84dd028a 0x1e1c49587850856) (w 0xaca002c0c70bd6 0x211206ac2e50382 0x29441c4145800a 0xd4c41888490c6e))))) (q (q (q (q (w 0x2414253844b07ae 0x1124258884f0f0a 0x17ac3c3892b0856 0x13e408488030216) (w 0x212c41b80d7028a 0x46400280c71076 0x13e423181050216 0x112422583d7028a)) (q (w 0x20dc41d884b01ae 0x1a044958905000a 0x17ac3c787870f0a 0x2372052c42b018e) (w 0x12a4063c4a5122e 0x51605287d68233 0x287214ac991101d 0x282419343098b06))) (q (q (w 0x24ac0638448863f 0xfee21585eb0f0e 0x193405d860d0cb1 0x10c283837f0782) (w 0x14ec2f182b888c3 0x118446a85610b4e 0x217445387f701de 0x4640a283fb13de)) (q (w 0x11241eb80a5035e 0x1e14482846306e2 0x24ac225834b06a6 0x46621585eb0f0e) (w 0x20f20a2c06f0ea5 0x2410b43fb81de 0x16042bf86590176 0x2940d783530232)))) (q (q (q (w 0x10c3c3892b0896 0x17ac3c2890508c6 0x1a6c54c41198856 0x85e35c87090d26) (w 0x2a62230c0ef12f9 0xf3c14c86930d42 0xa5614a885c8913 0xf5c0d78827021a)) (q (w 0x123c10b45118086 0x299405d84890cb2 0x14441b9839b06f2 0x10c1eb81af0856) (w 0x219c48c885e842f 0x144614782c28913 0x5a229fc48f0cb2 0x25c0ba89cf05ee))) (q (q (w 0x19cc33384bd0222 0x1c241e086770e5e 0xa6204bc1af0d72 0x14a60fe85290dba) (w 0x5d417b812902d1 0x1ab432584bd0222 0x2a2c34c869f0e56 0x14fc04b83fd06fe)) (q (w 0x90c021842b0a52 0x9ac13781fd03b6 0x15742a040978402 0x9ae46988a711aa) (w 0x84014809710e5 0x1a3435582170006 0x241423183d70f1e 0x25e21585eb0f0a)))))))) (q (q (q (q (q (q (q (w 0x214410bc46105b1 0xdcc54145298c66 0x76c135434d869a 0x25c4f7852884d7) (w 0x1e1c49584490896 0x4643eb842b0bd6 0x245c3874097814a 0x3bc16b81548233)) (q (w 0x160c18e82d912de 0x31c4f784a510ba 0x112405287d7012e 0x10ac2f587871256) (w 0x246431988f2812f 0x25e46b809682ab 0xb5e1bf81df0ced 0x1962294c5e3058d))) (q (q (w 0x18dc26f453f8596 0x1f8a26fc4b1094a 0x68c1fd43eb87d6 0x245c43343fb92a2) (w 0x12cc18e82168a83 0x29426f83eb0a82 0x112404b84b1094a 0x10ac2f587871256)) (q (w 0x85e10b87ca812f 0xfee10b83fb07d5 0x36425584b91505 0x7f40ed821289bf) (w 0x1aac1c2801d004a 0x19a2a0c5eb0f1e 0x79450481ff014e 0xdfc0b482f905ee)))) (q (q (q (w 0x137c1f883fd06e6 0x2432e8699059a 0x5044a086410c92 0x150406c8143028e) (w 0x1a3435580b5035e 0x118c021878f0cd6 0x10ac2f58785120a 0x16042bf865881b3)) (q (w 0x29406c88728287 0x1a6454540d9812e 0x150613386b0828f 0x16060db82e50565) (w 0x192e0db82270565 0x194e013834b14c9 0x19760de88470e0d 0x2a2a32fc8210889))) (q (q (w 0x154a333c39b06f2 0x12ac17945538696 0x19ce10b88508957 0x1ac416b869b1515) (w 0x23e437742d783fa 0x6c4484468f91f6 0x28bc0d8c58311be 0x156c5604693868a)) (q (w 0x1a4c47388ed0d37 0x209c1bc834d0952 0xf5c25281b5037a 0x1974413469386e2) (w 0x1a4c15986670c2a 0x193432087710d32 0x1e3c32b86ab035e 0x112422583d711fe))))) (q (q (q (q (w 0x118c02187871256 0x10ac2f58785120a 0x1a8648c88d28d27 0xab40de86151341) (w 0x1ab62528293055e 0x191c16b86d50955 0x185432582430642 0xacc0fe82010522)) (q (w 0x1a4c0dd8021055e 0x1ab402183d7035e 0x112c3c2890508c6 0x10ac3c3892b0892) (w 0x17ac3c786ab0cae 0x1c540aa88788957 0x50c383828f11c2 0x195c3c284ab0af6))) (q (q (w 0x112425288ff0f1e 0x10ac2f587871256 0x1bc41b9835682ab 0x12f439787330d72) (w 0x1b140d944ab87ae 0xf3a25ec37306f2 0xd5c37786eb06fe 0x12ac3088659097a)) (q (w 0x1b1438644ab87ae 0x25a30ac373097a 0xc9a0aac0a502aa 0x7fc17c8a7102fe) (w 0x19243218a090d62 0x1a4e0d786d3035e 0x18cc25281bd1341 0x6c648c81b08d5b)))) (q (q (q (w 0x150e473854311d9 0x28240fd81db0362 0x1c2a0d8c6330522 0xaac32c82df091e) (w 0x10ac1bc8ac30362 0x1e3c32b86ab0f0a 0x192406083710bd6 0x18cc25280cb01ba)) (q (w 0xc9c17a88228363 0x28241008a7102fe 0x1aac37382910546 0xfa247c1af0c92) (w 0x7ec36985890762 0xaac19082e505be 0x37406d81b1091e 0x1e3c32b86ab0196))) (q (q (w 0x18cc0d780c10bd6 0x6c636b8790807f 0x1ab401f80e30a32 0x25042f5878711fe) (w 0x3043b880cb01ba 0x18cc22181af0086 0xfc1db8196807f 0x30439b80db0c66)) (q (w 0x18ea01fc1af0086 0x10ac56186590c1a 0x6ca0cbc2a50f4e 0x18341fb865906fe) (w 0x2cb21dbc42b096e 0x160c4b4448f8b06 0xede1db863a8c1b 0x24ac3c282a5032e)))))) (q (q (q (q (q (w 0x32c32485eb0f0e 0x6bc06087a701ba 0x12dc2548708832f 0x190c1b9863b0d5b) (w 0x32c06e80c10f4e 0x1b5630682c68d73 0x9ae355826b03f5 0x9ac2a0c26d0a81)) (q (w 0xfdc1bf8a8b14e2 0x10ac148863b096e 0x190c1b887871256 0x190434c80c10f4e) (w 0x65c35c80cb01ba 0x6bc2f5878f0d56 0x24ac3c286b9076e 0x32c32485eb0f0e))) (q (q (w 0x6bc06087a701ba 0x1ff43e28878832f 0x18ea135c5830fba 0x6f428c87910c2e) (w 0x110c01f826b032e 0x17ac3c388ff01b6 0x6bc02180c10f4e 0x65e3198542807f)) (q (w 0x76c0cb844d11a5 0x17dc2fe8a0903fe 0x2b0c1a387090cb2 0x10ac1b983790736) (w 0x17ac3c786ab0f0a 0x148a0cbc2a506e2 0x229c1dbc5950ad2 0x65c46e81b511a6)))) (q (q (q (w 0x37406586490c86 0x11141a281af0086 0x17ac3c3892b007e 0x1a4a0cbc6330856) (w 0xa441518a090d5e 0x16121fbc1af0c92 0xaac19082e505be 0xf641ed858907ee)) (q (w 0x65c33388270762 0x1e3c32b86ab0dce 0x10c32086991282 0x11140d780cb01ba) (w 0x17ac3c3892b007e 0x12620cbc8d70856 0xdfc19385ff02be 0x83c53881e502fe))) (q (q (w 0x28242c9820103f6 0x175414882a30a2a 0x1e3c35586e70ba2 0x1a643b886491282) (w 0x22640d780430c82 0x5fe3c388ff037a 0x29c4597824d014d 0x7ec53780890d62)) (q (w 0xc8c17282df0402 0x22640bf82ab0642 0x65c0de834b06a2 0x195c35580db0c66) (w 0x1be447f878f0cd6 0x190c33080c10ee2 0x6bc06e80cb0086 0x2414231803f088a))))) (q (q (q (q (w 0x17ac3c3892b0f0a 0x17e431d417f8856 0x2b0c1a387090cb2 0x65e152842b06e6) (w 0x238a191c11f0fa1 0x117c21f85e9023e 0x1e14482846306e2 0x1e1c4958445068a)) (q (w 0x234c19180530856 0x19c40ff817100a6 0x1b4c29782510492 0x18642fd85cd0d62) (w 0x1e3c34686ab0c76 0x190c4a089750f36 0x16241ec83b504d6 0x24ac22288270762))) (q (q (w 0x118c0d780430f0e 0x10ac2f58785120a 0x6dc15381970493 0x37406586430186) (w 0x6bc02180c10f4e 0x2414231803f088a 0x17ac3c3892b0f0a 0x36c0bf826b0856)) (q (w 0x1fe43e28874832f 0x1b4a191c5830fb2 0x1624135824905c6 0x24ac22288270762) (w 0x118c0d780430f0e 0x10ac2f58785120a 0xbbc11943f78c76 0xf6c1ec81fb07ee)))) (q (q (q (w 0x190434c8667104e 0x118c021878f0d56 0x11140d78785120a 0x10ac2f587871256) (w 0x150453842338c76 0x9241fb82e303fa 0x1a64333826b0c86 0x24ac22281af0c82)) (q (w 0x241423180430f0e 0x1e3c355842b0f0a 0x926119863b0bd6 0x4bc17d819914b9) (w 0x924108820f04da 0x1b7c4a0868d0466 0x190c34886830cca 0x199c41383b50762))) (q (q (w 0x1e3c35586410d32 0x1e1448284630086 0x17ac3c3892b088a 0x30c0cb81af0856) (w 0x37402180c10f4e 0x118c01f81af0196 0x10ac2f58785120a 0xaaa0cbc0db02fe)) (q (w 0x7ec0ed86570a22 0x6662f5878f0d56 0xa7411089fd10e5 0x93405381710586) (w 0x19ac04486b10482 0x160c0ed86610f1e 0xb8c3828b2f05de 0x7ec53881990c26))))))) (q (q (q (q (q (w 0x190c3c786ab0402 0x9ac37c80dd0196 0xd2c1a881bd01b6 0x24ac01f8445032e) (w 0x1e9c0bf863b0f0e 0x241423180430182 0x6bc21585eb0f0a 0x7f2044c155014a)) (q (w 0x1ac42a0824314e2 0x2cea0ccc1af0c86 0x8a40cc820f85c6 0x32c06e863b0112) (w 0x1e9c3c786570d56 0x9ac0d780430182 0xd2c0de80db02fe 0x118c01f8445032e))) (q (q (w 0x2940aa8785120a 0x10ac2f587871256 0x2265388a8a807f 0x5fe25280d90911) (w 0x65e193815f0299 0x71411282eb045a 0xb8436941c582ea 0x29c0b1832705d6)) (q (w 0x6bc10081fb14e2 0x4a40a6416382ea 0x16240b183211412 0x209c1d883d307b6) (w 0x1a5416681c50cce 0x192400481750d32 0x9c06f89410c82 0x2940d7817f088a)))) (q (q (q (w 0x2d4319831d007e 0x1a2c35586e702aa 0x1e1c495878f0cd6 0x1e1448284630086) (w 0x21820b1c42b0bd6 0xff41bf8169035a 0x3640a084df10ce 0x1a3405a80a5035e)) (q (w 0x241423180430f1e 0x50621585eb0f0a 0x5fe17b82f90d61 0x2541268a7103fd) (w 0xb8409f86b102d2 0x190c0bf8175064e 0x4a45314095835e 0x2541908a0904de))) (q (q (w 0x50422289ab06a2 0x240ba8661059a 0x37c4a086430c92 0x2940d780250372) (w 0x2d4319831d007e 0x1a3435586e702aa 0x1e1c495878f0d16 0x1e1448284630086)) (q (w 0x4fe0b1842b0bd6 0xc7401f80d910b9 0xbac041819681b3 0x6bc100809514e2) (w 0x22204ac175016a 0x1a6404a826f03ea 0x37c4a0864d0c82 0x11144d5802706a2))))) (q (q (q (q (w 0x58c09f889901b2 0x24144ba84630086 0x1a34345892b11fe 0x1e1405a86e70d56) (w 0x18cc2f5878f0f0e 0x55405281af0856 0xe6c3294095807e 0x288c42e40d986f2)) (q (w 0xfe04a803f10e6 0x5a204ac3b11401 0x5a206fc24b049a 0x37c0fd8247048a) (w 0x7ea06fc68d0d56 0x4fe0d786d30332 0x944129817302d1 0x1b4c0ff8a1b14e2))) (q (q (w 0x1ac41dd812b0b12 0x1c520a0c1af0c86 0x5560a18879051e 0x4843f1844d0fb1) (w 0xab20b1c6590bee 0xd3414986150a7e 0x304225842b097a 0x10ac25384af103a)) (q (w 0xa940b1417386e6 0x190434c80c31516 0x140c0b881af016a 0x374561839b0732) (w 0x5540b98449088a 0x195c35581af0c6e 0x24ac3c687490f1e 0x23e423180430f0e)))) (q (q (q (w 0x10ac2f58785120a 0x17a422f8397090a 0x2cca0aac631087e 0x6ca0b1c827169a) (w 0xb2c0a186590d1e 0x1bcc0db86db05e6 0xd5c15682af0dea 0xe48280030526)) (q (w 0x90c16b82dd10f1 0x7f4147829103b6 0x58c0dd864b055e 0x18dc0018827169a) (w 0x195c35581af0886 0x1e1c49589990f1e 0x1e1448284630086 0x129c0aa842b0bd6))) (w 0x37c0f24003895e 0xa44152812f03f6 0xdf8d56 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11327987025973090675462825006014927875496888049688),(2,50779349004302458756079641),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,8412530502476195242009),(23,8560262142083443769477),(31,415984427043286279477340577833),(39,1035941177416278159),(52,178283314408939000453610389508),(62,74961296977421648721510545),(66,16980304031),(68,27041058641740301744923545574904540844442922303492),(74,12839492374438441771036),(75,3407744426338527382975780057587732),(77,7674633752569565028492),(81,968379481322946590),(82,6198651001501764984857),(87,139103523217576),(94,1531274456545304595),(96,15089819494550180372486),(99,8322285661),(102,10330320812410021150725),(106,11363649248705133256724),(108,27038940047804415795905038687561437641693844357126),(111,178140633802034984990460379454656837399122390429944314393681608710),(113,13134550210374026240036),(118,7969952822025031950483),(127,7969952822025367494789),(137,16980345011),(139,1135006070264832052),(140,120954600980510),(150,1139547607808778304),(152,6678442018044948668556),(153,6899897530768982007965),(154,990912328638914717),(155,9224371956933029240979),(157,65893578449967793822720146),(159,27038962371691806019827908198121344988148683292676),(160,80972172527940987990921574432139439669349597720949309684500811203586404958212),(161,227056332455986),(162,76169742915970285777748092),(163,970634455147771775115824529414),(164,16980222149),(169,11363464594523139842073),(170,164713947582160569368376342915530143113240),(204,27038962371686654977368224277283319955580394717188),(215,548888),(216,69293392384426545891881739316531470377),(217,222108194734179),(223,89464348029139843910115333),(236,963875881762955350),(241,1324083581899038726),(242,1324114368627269638),(250,67797889194714520402310277521419411497),(260,128658363981960),(263,1387177408666705956),(265,1482918),(267,864790638552645656),(268,19949416080169151068422148),(271,8781695134059420057773),(277,810700715189280789),(283,130857454665901),(298,130870278536229392593764366),(299,1071984268623077543),(300,1071986467646464175),(301,1482927),(302,113260906135695),(309,58828167282712),(313,1053948428160475305),(315,130857588760753),(316,16711852233),(317,591805464962424588981524570308),(320,8781704148955860033681),(330,6442876958),(332,224307217989731),(340,1866130252360779871084523250941964),(344,309515538334606165947242061853),(347,12953444521),(356,1000343807017002160010809196548),(358,15238812103564413272082),(360,8377635450273033844078330994122770),(363,1814554048502837925675155271555577233117641589167535226886),(364,99516271820828),(382,174826644299806),(383,1116998823278739486),(384,869283249305419806),(385,13171430182774224076873),(386,128655814025388),(387,1071984270167023791),(388,1482924),(390,16778797231),(393,12953321631),(394,136904567349401),(396,10330361346455935025169),(399,8194885793539350070424046468931616),(401,1026875694917058584),(404,16980435134),(407,869299193499590801),(414,108311694327940),(415,109411205955716),(416,116008275722372),(417,124804368744580),(426,11953868503918762827780),(427,11953940561512800755716),(428,11953940565911115702276),(431,70125667467949770584162437),(437,954875284611965060),(438,1026932878649892996),(439,574473094970082794893888102536),(449,257522057164172478927826354196),(450,20106683039604657009802977272479784964),(457,1035941177416278150),(458,1035945575865442438),(470,16711868617),(473,14764965995),(475,1139536613296603300),(476,12147916837),(479,17979433924195956634765248219452689367483609290476743305527302),(480,15053020595190753755202),(482,112709740839044),(483,138553297895580),(484,113809252466820),(486,120406322233476),(487,213861857525859),(494,15053034108739421585474),(496,15436906723),(499,11363649242107862130708),(500,108202919607636519910301769),(501,106113073643544),(509,564567155512690237552881532952),(534,1531277205727518788),(535,262468981064678267941168398340),(542,1139538263033618601),(547,1967626492090101650069814245589012),(550,16980590821),(553,108202919607636520111628361),(560,12147990681),(562,70730204196258027646017668),(563,120411020517574),(576,1121515609998917656),(580,990890882390327348),(583,16980492460),(584,12986944727088527310875),(585,1531276106215890964),(587,16980222109),(593,2531609),(597,2531761961262765412458834822233743725466952946314031366148),(615,1556519),(617,1035950524204638342),(627,16980123839),(631,972895730905170079),(636,20106723629185687782493006037950603284),(637,16980361409),(638,13134568226422474448964),(644,186922681524277),(646,1062977070777917636),(649,881516070503235683983752314957),(660,15235268774),(667,1121527164670107874),(668,131404995559591),(672,14610298719827592028177),(681,626434233611070915574023757865),(690,1031441426146336915),(694,136904567357641),(695,1040449724912705683),(700,16980459615),(704,11363487112520941248532),(705,235),(707,1135024760351801409),(712,1639370194458083372),(713,1639378441399271468),(722,201218077605934),(731,16980123838),(738,1062977070912110768),(739,13208413752811003355174),(743,14020088505352483135548),(748,1878068121400131634),(761,136904768676041),(770,16980418747),(774,1564844),(784,7261830583424241245410914099453992),(786,8634058124478226407589),(798,1751936540138848260),(799,106113543676049),(800,1769950938648330244),(801,1787965337157812228),(802,1873515038850056200),(803,1751958533056086060),(804,1823994134176776196),(806,1842008532686258180),(807,126034501659974905484714052),(808,137454121795771),(810,3514653),(811,3547445),(812,1860053722890649650),(814,60487095108641116949374121985440030740),(815,59157542458123093588501109647608291369),(817,1026940575633997924),(820,3514641),(821,3547409),(823,1004420927289032734),(825,864726316317114392),(827,262470492037476332793191841836),(831,3514649),(832,3547417),(834,3416349),(836,16040542380),(837,3547421),(838,3547423),(843,3186983),(845,15504023750),(846,3285287),(848,139102985683040),(849,2941225),(851,3481897),(853,3547433),(854,119688268305299409180672066),(857,93091900287288364071419924),(858,1819512527466643500),(859,1842030525603495980),(861,14499618272979467206722),(862,2515281263158786803703400460992540),(863,12953313425),(864,107598382910851807147368453),(866,14942340130748496445506),(867,93091014645392451370721300),(869,1071986469257322701),(870,3449141),(873,2150190453584585897409895756611588),(874,11946786982),(880,3350847),(881,1031442526463713481),(883,3547457),(884,99514124574784),(886,864759854173691968),(887,2150183033198643116711202311913476),(889,3318085),(891,15503966398),(895,3481929),(896,3514697),(898,544994935452770340),(899,881506399244266231986032812052),(900,14610298737421724516418),(901,1837536825943212090),(903,138546787024926),(904,262472305868950137102397882384),(906,1581234),(907,2990417),(910,3514711),(911,106114684543129),(913,127008761372873),(915,255046176938135870873455444041),(916,89464348029142593159110694),(918,4464580457792821952520),(920,990910129817288852),(922,3318109),(924,756685010740740136),(926,118211795820679),(928,1026900988382969956),(932,3514721),(933,900800198816596040),(935,954843394345042004),(936,864771401797632064),(937,1134987379439861884),(939,128655612543145),(940,1053947328648847525),(943,1121524414547656776),(945,24093073512),(949,963850593599782998),(953,1035908187637710950),(954,215511728767022),(955,684627416702812184),(956,80273342496864),(958,7969952822025031950489),(959,118761685926047),(960,810728206269186100),(961,107598382910851808959569961),(964,12581242475300793319484),(965,4464580490782197825556),(968,126034354072493372836585513),(969,51177427936563469212387987540404125700),(970,8449581680390435315848),(971,1117012568181407864),(972,15704932524),(973,3416445),(974,129757875667113),(975,1531274456545517588),(977,9298185943824139755625),(982,711654512695975969),(994,128655813746841),(998,15385147564608570695757),(999,11400574283493642354724),(1007,1139538264443191472),(1011,74960817064825511073480744),(1015,139104060350621),(1035,12953321617),(1038,123314344747336099095494722),(1039,107598235332395619655786537),(1041,1072113501834764025397948784676),(1042,11363649242107861958661),(1043,247610980104290664207699984388),(1044,1535760461839237140),(1045,5679282685921314877181950060199942),(1046,255046176864326375480163336233),(1047,1139540463667945636),(1048,3813571725788028250200155649666193441974960132),(1049,14462679751585358790686),(1050,262472306053458110236139733022),(1066,122060489285830),(1077,15348127970173423058976),(1085,972895731106242695),(1089,3579051193653321211912),(1091,126037194884609667079249988),(1092,810740302977540228),(1093,126034243319974085320417305),(1095,16711868629),(1096,1581222),(1097,16980361406),(1098,1044961022799356068),(1099,1135012665455452224),(1100,1603340298196131876),(1102,1116972980930379896),(1104,138003206561990),(1111,1121517267924459668),(1119,981901280825409620),(1126,130857119236286),(1132,124825428261900238379884582),(1144,8523368657784785150088),(1146,1035941177416278183),(1148,12618036868861838114889),(1149,12618036870511105556559),(1150,1556661),(1151,3416421),(1152,11363577188362718978073),(1153,972895731106570441),(1154,3383639),(1155,99135754568059523376398344),(1156,16980476124),(1157,12544348973408069525524),(1158,972883633055670408),(1159,13208364209916567396422),(1160,8006751685094735937600),(1161,1121515614495211592),(1162,977347095474798616),(1163,2072796),(1164,16980418780),(1165,128655813984433),(1166,869283249036984350),(1167,16980435137),(1168,869281597823434782),(1169,1360031),(1170,136903694819497),(1171,107598235323379625314820132),(1173,3416405),(1174,240188780772708476631948460052),(1175,1139538264443338948),(1176,8707894651363880632489),(1177,864790645398044702),(1178,2793757),(1179,1866192158128120523177374324523020),(1180,1139528917520589001),(1181,2072812),(1182,972895730502197383),(1183,1026887242541228128),(1184,2435105338913829470212),(1185,16711876809),(1186,7969952819276588228756),(1187,12953395360),(1188,12953567401),(1189,968384434159108228),(1190,544742282195181600853513895964),(1191,972895731106521223),(1193,12752068743),(1194,13134550210372348305444),(1195,15973769406),(1196,3416373),(1197,138551418421372),(1198,25692699239112873404039188),(1199,977365239832690760),(1200,126450616000608),(1201,257522057164249056065618214932),(1202,16980287645),(1203,12752117929),(1205,3514709),(1206,9297843613625530097688),(1207,725165861937872960),(1208,16980344941),(1209,2072781),(1210,3383655),(1211,2941285),(1212,12953469087),(1213,703187724824897537175839735820),(1214,1482900),(1215,106114684526745),(1216,2531625),(1217,8560320698775009566884),(1218,9187528006731908677784),(1219,1387154318989631508),(1220,711652310518341665),(1221,16980492510),(1223,15369412781),(1224,1482911),(1225,10330505466592283009044),(1226,999917878961823879),(1227,1139534965237235890),(1228,12544222866021097578525),(1229,16779108574),(1230,8412616123095850721344),(1231,1044961022799618244),(1232,120954601373792),(1233,136904768676053),(1234,954868682508214356),(1235,16845750444),(1236,106114684543133),(1237,12544240884268099321929),(1238,810733700538114069),(1239,13909259409475521249300),(1240,999917878961578119),(1241,8412616116498780954676),(1242,1482916),(1243,99135754459968184181399577),(1244,116010624778388),(1245,11363577184513824161817),(1246,9335097462319832539309),(1247,71335183677961894102401192),(1248,105565263495198),(1250,841875394796636959252603879444),(1251,257506036793989633953746812936),(1252,138551283908638),(1253,15975263202941212065817),(1254,1022438075987951764),(1256,137451705688218),(1257,16980492478),(1258,16020111946448387969286152),(1259,8560320698775009263749),(1260,137454927200415),(1261,89464237222577360865640456),(1262,900806792731754521),(1263,7674624745369370738828),(1264,8449599696438547423365),(1265,89464237222577360865640473),(1266,1040437078246555688),(1267,136904768675993),(1268,122060287959253),(1269,120960507150420),(1271,12544348967910376710164),(1272,2040037),(1273,12544348966810663755796),(1274,6896281739058667973788143892611076),(1275,2040039),(1276,16980287693),(1277,881516070503235676836121051156),(1279,864788990829002777),(1281,13356122247),(1282,11363649245956354228265),(1283,1031442526463664276),(1284,14905446628855839596585),(1285,1607802660835196936),(1286,1458215),(1287,3481957),(1288,99516809453721),(1289,12544925480339727073348),(1290,99135754491495030840434705),(1291,108202919607636519171989542),(1292,16778772591),(1295,32038895664264827462058000),(1296,13208332683068834390054),(1297,1581237),(1298,1117012568382709880),(1299,12544348966810663952413),(1300,15973466291),(1301,14899724460),(1302,1130533264211607716),(1304,9298185943824139460677),(1305,2072685),(1306,9150589481488167305336),(1307,16980345019),(1308,1639378441399271473),(1309,7084274891259944075280),(1310,1139547059462455416),(1311,981897982156210240),(1312,983009019136208714960300400665),(1313,25390246441303524251942918),(1314,186923151433795),(1315,2072749),(1316,711654505246302225),(1317,99135754568056224505602065),(1318,1116998269093740641),(1319,262470492369526738817313349636),(1320,16980361375),(1321,129757942775889),(1322,37480722203628425615786028),(1323,137454457438398),(1324,9298059812248247607377),(1325,1067478469435760772),(1327,122060220833993),(1328,16980435166),(1331,138551350992993),(1332,126037194884609666609463363),(1333,1581232),(1334,13208337187766832357414),(1335,7383678546517717019819654160678953),(1336,178283313818643190094904737796),(1337,127007083511974),(1338,16980361423),(1339,16980304079),(1340,1139532764400844830),(1341,13208337187768912715823),(1342,10330559509787811454981),(1343,119860593524832),(1344,906280311455140562511805857838),(1345,262470492037476332790507159556),(1346,127558852821167),(1347,269902968788186869195566759980),(1348,136904097587413),(1349,732949363142068955020605325318),(1350,1818817),(1351,981902380337037398),(1352,128657760198828),(1353,9335047910074916995096),(1354,138551350992960),(1355,122060220833990),(1357,130873230537729528819908616),(1358,9335169515514481582200),(1359,1067469673342738564),(1360,13208337187768711651407),(1361,1135017063770292289),(1362,139103389237426),(1363,954848886466486293),(1364,2072798),(1365,127008761258182),(1366,12544240884268098854917),(1367,16711868569),(1368,1728702),(1369,1581216),(1370,128658364178609),(1371,6004316231099598000573751083728900),(1372,1044961021591658672),(1373,16980345005),(1374,7785431306752970793092),(1375,2072805),(1378,137454860181726),(1379,119687567288493311217205314),(1380,2072769),(1381,1126030764431622316),(1382,2040009),(1383,12953313437),(1384,15200585535083281694728),(1385,12544240884268099248148),(1386,1126026915805282482),(1387,11946737823),(1388,1121513969188143256),(1389,16711753881),(1390,1535760461839351828),(1391,27649843304),(1392,8117540287063193264261),(1393,1044962122311262409),(1394,125906229469332),(1395,11363577191111095369757),(1396,70126147164355531113824388),(1397,106114214764697),(1398,106114214781081),(1399,968384432145899668),(1400,8449581680390569533588),(1401,13893091487),(1402,16980418733),(1403,139104999874717),(1404,2072669),(1405,2924853),(1406,36875853429412795251048468),(1407,16711852185),(1408,14899863742),(1409,2039913),(1410,13208945174268498165830),(1411,36573843380487762640928788),(1412,2039977),(1413,8560262141533687939208),(1414,12953313433),(1415,138003609223383),(1416,8449599694788474871961),(1417,990910679572709523),(1418,122060489294039),(1419,127557242003632),(1420,89464348029142593159110664),(1422,102762089250996398223433765),(1423,1360019),(1424,70126147096801536703266948),(1425,13134550210374361653293),(1426,1044961020786090148),(1427,107598235323386772274356229),(1428,2150190453584401461496005454520324),(1429,981897982155882520),(1431,12027736547755672788998),(1432,881444743842984925567394422825),(1434,12544240880419607224340),(1435,17614096554156082120614521895129235460),(1436,10330307299411780313096),(1438,8449599694789079015572),(1439,8560081978854747611269),(1440,89464348029149190027550728),(1441,108203325431501441642840071),(1442,108203325431501441642864647),(1443,1842020080779730948),(1444,119989023840511190087385094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c16982cf02d1 0x140434680df0cb2 0x1a6432186831282 0x6cc0d780b50c82) (w 0x2d432488fb07fa 0x6bc48284630086 0xa942a0808881bf 0x190434c86430522)) (q (w 0x6041384089835e 0xb3c108821502d2 0x22432c870b05a6 0x6cc32186c31282) (w 0x37c0d780b50c92 0xecc40e88fb07fa 0x112c06e80c10c6e 0x6bc25284a70006))) (q (q (w 0x26643c7868d0d56 0x118c02187871256 0x10ac2f58785120a 0x2acc43a400382aa) (w 0x1f43df4089889a 0x1f622f85e90fc6 0x60403e86010111 0x18dc0d7843f1282)) (q (w 0x209c1e9850302e2 0x111406180b501ba 0x1d240d780030892 0x10c3c3892b0f1a) (w 0x17ac3c2890508c6 0x29401f81550856 0xfa001c03f0c62 0x68c400407d8c6e)))) (q (q (q (w 0x85c1f583331426 0x1e1c495842b0912 0x1aac012820104c6 0xe1400e85eb0f1e) (w 0xc04b8443014a 0x12cc25884a500fa 0xf4c281407d807e 0x3644a0882702ee)) (q (w 0x10c01380b5035e 0x11142318027070a 0x1aac49589050e92 0x1e3c3c387850f1a) (w 0xfc052842b0bd6 0xe03e8003012e 0x1972013c2d90fd5 0xd4c149864d0ee2))) (q (q (w 0xabc25784b100fb 0x6f40d784490896 0x110c0d887828113 0x6bc0608771095e) (w 0x241423180430112 0x1e3c32b892b0f0a 0x17ac3c388ff0856 0x8040fa8a8a81b3)) (q (w 0x8bc306882281bf 0x2843828a6f0446 0x29c40c08503165e 0x6f4355894101be) (w 0x190434c87710df2 0x1d244ba81af0086 0x32c0d780c10f1a 0x118c021808901ba))))) (q (q (q (q (w 0x1e3c32b8785120a 0x11141a889ab11fe 0x24ac052803f01b2 0xc21585eb0f0e) (w 0x792044c03f0c62 0x10c51c87690d2e 0x1b040fe85070486 0x7401281bf164e)) (q (w 0x29425784b3070a 0x22404b8003007e 0x1e1c47f878f0d56 0x17ac3c2890508c6) (w 0x2c8c0a6401d8856 0x19642fe81410106 0x141c0fa82d10256 0xfc459783c10832))) (q (q (w 0x250416681770a06 0x1be4004864912ea 0x6bc021864d0e32 0x1e3c345868d0d56) (w 0x26ac3c6874911fe 0xd4c1c28351007e 0x1e1c495801d088a 0x1e1448284630006)) (q (w 0x2d4052842b0bd6 0xfc3188089012e 0x237425286a08007 0x1e1c495842b0892) (w 0x294440840098bd6 0x7c2012c919003b 0x16b42d382c7009a 0xfe315862d0bbe)))) (q (q (q (w 0x72021cabf11a5 0x10c26e801d957e 0x43c060404d89aa 0x13841a380838782) (w 0xfc0b6408989c6 0x18dc46e403f8636 0x252026c003009a 0xb9c3b784db0e6a)) (q (w 0xacc071859314aa 0x112438384930b02 0x203a04ac1bd0856 0x1384041409794a2) (w 0xd4404b808389c6 0x197a050c4d5035e 0x28405ac8ff1256 0x23fc0de88990856))) (q (q (w 0x294453088128143 0xd445638643168a 0x25d426a842b016a 0x23fc0de88990f0a) (w 0x28426e85eb0f0e 0x3742f58787035e 0xf40fe40a18196 0x176c29e81db016b)) (q (w 0x23b42d38a570ac2 0x28c45638643168a 0x1e3c35584d506a2 0x2264287878512ea) (w 0x23742f5878711fe 0x38c1728a5481b3 0x36422287830f22 0x136c26b881b0636)))))) (q (q (q (q (q (w 0x10ac05088dd09ba 0x25406580dd037a 0x195c3c3892b11fe 0x6bc00185eb0f1e) (w 0x10405a4095814a 0x13604a804c816b 0x1f8c40d819f007d 0x268426e802510fe)) (q (w 0x13542158449094a 0x10e02188dc812b 0xfa00ec4d50039 0x1f8c400881b0346) (w 0x10c26e801d10fe 0x7626a809501b6 0x112c15780e300f9 0x206a021c1bd0892))) (q (q (w 0x68c46e803f09ba 0x28443f87e31002 0x2d402180db09aa 0x1aac026801d037a) (w 0x1e1c49588ff0006 0x6bc2f5878f0cae 0x222200ec42b014a 0x13ec43a403f8062)) (q (w 0xa44369852e8087 0x1f14400404d8526 0x1f62c1887f0fc6 0xaca04ac0590741) (w 0x1932050c1b705da 0xabc1a983dd0526 0x6f4224844b0e0e 0x37e271894081b3)))) (q (q (q (w 0xabc06c83530526 0x6f40d7842b0896 0x37e06f83c081b3 0x6bc149864d04d6) (w 0x1cec08684e481c7 0x4be1e086bb0c9a 0xd5c29a81f70741 0x1e144ba86f50532)) (q (w 0x9520a0c78d0e02 0x14d20a6c1f903ee 0xd5c37583cf03be 0x1adc17e814d0742) (w 0xffc27181410dc2 0x196409783f30802 0x6dc17186110956 0x38c0a182af055a))) (q (q (w 0x289c3c6870112ea 0x112425b86330962 0x1e14495844b0926 0x17ac3c786570f0e) (w 0x106a071c42b035e 0x7741d081ff04ce 0x19dc1bd80590e26 0x21ca097c6ef0d76)) (q (w 0x6ca0a0c28f0e2a 0xe8429a83570de6 0xfcc1ff803d0082 0x1844255812f0cb2) (w 0x5040a182ad05c6 0x25d407180b5036e 0x12c4513878d0e02 0x124c22484b70c66))))) (q (q (q (q (w 0x1e1c3c2892b0896 0x17ac3c786ab0cae 0xefa071c42b035e 0xbbc121826b05ae) (w 0x7f410085d50522 0x6ec01082af0566 0x12dc31980e30002 0x6bc224844b0926)) (q (w 0x25d43c786570d56 0x1e1c4958a270f0a 0x2502071c42b0bd6 0x15ec1ec80838106) (w 0xa8c2e884430c32 0x32c06e82a5016a 0x2d4041412f835e 0x12dc0d780cb01ba))) (q (q (w 0x504319826a8283 0x1aac152812f088a 0x24ac513879b0f1e 0x38c21585eb0f0e) (w 0x6bc0448940825f 0x10ac0a180cb01ba 0x536185862a8283 0x18640aac5f710e6)) (q (w 0x5a626a82a702c7 0x19c126815d014d 0x4fc0cc8a8b03f6 0xaac17182ef0d6a) (w 0x196c32484e502d2 0x6bc32086990c7a 0xf4c1ec83db0c62 0x5041ab83b1076a)))) (q (q (q (w 0x30437a87430c66 0x19ac32b86ab035e 0x3743c3879b0f1e 0x1e1409781430196) (w 0x38c221842b0bd6 0x14142c5852080cf 0x10ac24a86590c32 0x1aec0448832814f)) (q (w 0x1962044c0dd0dde 0xd5c37583cf02aa 0xf402083a10a6a 0x2241fc83f307fe) (w 0x3744ba84d5035e 0x58a044c42b0286 0xc8c053808907b2 0x1e34380879b09aa))) (q (q (w 0xd143c3892b144e 0x2d41538633036a 0x110c033878f0d56 0x10ac2f58785025e) (w 0x294001801d01c6 0x37a033c01d0c62 0x32c06e81af0182 0x1cec08784e48113)) (q (w 0x1e140a181af0d76 0x1234258842b0bd6 0x169c46a40a7896e 0x14d4439830b0c5a) (w 0x29c1fc83ff0082 0x123425b80890c66 0x50c03384450962 0x135405280e3025e))))))) (q (q (q (q (q (q (w 0x743c289750006 0x10ac2f587871256 0x374065808280cf 0x1f3444c80b501b2) (w 0x2940d78067037a 0x1e3c32b86ab0006 0x17ac3c388ff1256 0x2ec326401d803a)) (q (w 0x8450681fc80cf 0x6bc1e080670052 0x124c3c786ab051e 0x24ac224844b07ae) (w 0x19e21585eb0f0e 0xa4010869d1515 0x2ec08889410cea 0xfe41ff84e30a5a))) (q (q (w 0x25d42ea81af00ce 0x24ac225878f0d56 0x19e21585eb0f0e 0x252041c6950591) (w 0x1b141ab83f907e6 0x405a80830de6 0x124c1eb8067000e 0x24ac38084490896)) (q (w 0x1e3c3c3878d0d56 0x2940d7842b0bd6 0x15e2003c01d0006 0xc47980678b06) (w 0x20c0038ade8107 0xd5c3798694800f 0xf402083a1156e 0x20e00083f907e6)))) (q (q (q (w 0x1a5402c8041156d 0x404186c50dde 0x10627d88508003 0xb0c089829710cd) (w 0xa401081fd03b6 0x6bc272810d0c9a 0x129435d83c10e76 0x124c22483d70002)) (q (w 0x1c043c3892b0896 0x1e1400381430f1a 0x742f5878f0d56 0x10ac05281af0006) (w 0x427181188003 0x1e1c4958449094a 0x74001842b0bd6 0x112425280248003))) (q (q (w 0x10ac2f587871256 0x426e870f09aa 0x219a000c01d0006 0x10242e0400792fa) (w 0x30c0338006804b 0x6000801d0006 0x75a003c55b0a35 0x142c00340838b42)) (q (w 0x2262c18304800f 0x1d6204ac5830441 0x160c3cc40a78b06 0x3062c182088177) (w 0x4a007c583001d 0x160c00a40138b06 0x3662c18276802b 0x246a06fc5831521))))) (q (q (q (q (w 0x160c14040e38b06 0x43e2c18ab4821b 0x1f12088c58308c9 0x160c13941138b06) (w 0x4be2c186248233 0x2b2a09fc5830ead 0x182c00041418b06 0x2c3440d414383e6)) (q (w 0x18c43f1887f02ab 0xc26e8143000a 0x18c4479415d83e6 0x5a648e87d682c7) (w 0x740b6c97d10b9 0x5760ae80c303e6 0x11220b9c1a30fed 0x17ac3c3892b0dda))) (q (q (w 0x50c43f815d0856 0x6060b98ab282ff 0x24ac4f7817f0c62 0x1f5c0ae85eb0f0e) (w 0x65e31881f3000a 0x5520ccc00f0f01 0x65c3f1800909ba 0x50c0f980050006)) (q (w 0x1f92004c17f02ba 0x18cc00441439322 0x21ca000c1f30002 0x13543188009951a) (w 0x55631981f30006 0x32403e897d0081 0x1e1c49584490186 0x1400e842b0bd6)))) (q (q (q (w 0x5540f9800309aa 0x1041dc80b480fb 0x1374563870f0c86 0x1f40b684d5035e) (w 0x74001835306a2 0x55400081f3000a 0x1124061878f0d56 0x10ac2f587871256)) (q (w 0x17ac3c3892b088a 0xfec020407d8856 0x135426e84b30e1e 0x55403e80c7094a) (w 0xc00e80010a1e 0x631b81f3000a 0x2aa4000815511b9 0x60f9800309aa))) (q (q (w 0x1dca002c0150ea5 0x7600780150026 0x23cc0f980670005 0x1f1a000c1550002) (w 0x1f8a001c001014a 0xd4452740418c62 0x296546887680fb 0x28ec0d0819d0f55)) (q (w 0x2ab403e8444816b 0x17ac3c3892b14d2 0x1f626b84db0856 0x102063c6311035) (w 0x5a4189407d80fa 0x243a064c7cb0f86 0x20d41fc83ff0ec6 0x10ac2228a4506a2)))))) (q (q (q (q (q (w 0x1cfc34e862082ab 0x243a0aec00109ca 0x25d40ae83f907fe 0x24ca0aac1550e36) (w 0xc04196415d93ca 0x9c052815d0616 0x9e06882a10002 0x1122068c30b0ded)) (q (w 0x17ac3c3892b004e 0x9e26a842b02aa 0x86434f821503c5 0x243c29783810c92) (w 0x2d0c10c41558a0e 0x5542d28215049e 0x112405b8b470ef6 0x24ac2ec8975155a))) (q (q (w 0x421587870f0a 0x2de15085eb0a0e 0x2dc05280d102b9 0x9c1dd83bd092a) (w 0x1f406484d50002 0x137408487d6804f 0x227c27c4027804e 0x35c08b407d8c62)) (q (w 0x106013804100fa 0x53419886090231 0x2b3c402407d82d2 0x1f43c580d7135a) (w 0x1354001842b0616 0x1e2a020c041004e 0x1f642887cb01ae 0x13743eb822b0f15)))) (q (q (q (w 0x10ac013807d0082 0x1065868802804f 0x2bb440d40a58002 0x29601380a50c62) (w 0x29408a81691565 0x2112013ca95004e 0x135400440a58002 0x239a004c02709ba)) (q (w 0xc061863115ca 0x227c27c87e2804f 0x9e00480270c62 0x234a05bc3010fed) (w 0xc06180c995ca 0x10ac3c580270012 0x34614389a8804f 0x1f243e180db0f82))) (q (q (w 0x34440241178006 0x137408b89ad01ae 0x9c3eb80d18006 0x540098198822f) (w 0x34411581168233 0x72c44a4027804e 0x9c3c540d18ad6 0x137402040278856)) (q (w 0x1060138001014a 0x29638f84dd018d 0x31e06182870192 0xccc42e80db02e5) (w 0x1040638287014a 0x2c92004c009004e 0x1e2a013c56b0396 0x2654a842b0012))))) (q (q (q (q (w 0x22020c60d1455 0x1f5a052c4d509f6 0x2b3c3fc40c781ae 0x139c4a440c99022) (w 0x3c00a8738822f 0x576283851482ab 0x2426a84dd14f1 0x260528873014a)) (q (w 0x4c00240a58c6e 0x18cc46e4005801e 0x1ad2004c0a50012 0x1f5a052c2df05ca) (w 0x19c00441698456 0x19e28385168013 0x26b43e080db0f91 0x5ce27b800882db))) (q (q (w 0x21ca0bfc0770e71 0x71c18441978c66 0x6660008845136a 0x5cc42e419f82e6) (w 0x2dc0cb419f833e 0x42441a40b78212 0x68625b84b1091a 0x2b5c29681eb11a9)) (q (w 0xba4156828f0baa 0x138c4078ab310e6 0x2dc0d083f907fe 0x1e3c3c2865712ea) (w 0xa843eb81690bd6 0x4422888d033e 0x2de00484b10976 0x21120b4c63312dd)))) (q (q (q (w 0x2dc0b48001128e 0x2425884bb0fee 0x2de00484b1032e 0x42446e84d5012d) (w 0x5a605b81730fae 0x1a84289899b12c1 0x1e1c47f892b0c02 0x129421586bd0bd6)) (q (w 0x4540d78009091a 0x2dc46e809709c6 0x68626a816902e6 0xc9c1488a7b0ced) (w 0xbd457380d511aa 0x195c4ba88d30b4e 0x24644c588930dce 0x5d42f5878f0f0a))) (q (q (w 0x12e427d887305ce 0x25c27181a101b6 0x2424684a509aa 0x5a408a81af033e) (w 0x2605b817311ba 0x25e18b83110129 0x1f2a05bca2310fd 0x45c4e040d587d6)) (q (w 0x2de3188003016e 0x2dc03e8ac910cd 0x252205bc6310856 0x42405b41698616) (w 0x2de31b863101aa 0x21420b9c4b10dd1 0x2dc001817302d2 0x5a403e40b78c6e)))))))) (q (q (q (q (q (q (q (w 0x1f615080030856 0x1fea0b9c1690f95 0x67e490819d0182 0x20c40cf80c110ed) (w 0x5c408d80530042 0x306215810b0212 0x26ec43b80291061 0x27fc491828f03d6)) (q (w 0x112c0608947100e 0x2414084810b0a12 0x1e1434086571256 0x35c2f5878f0f0e) (w 0x129c001842b02e6 0x1f425784b30962 0xeaa001c009016e 0x18dc00140298aee))) (q (q (w 0x20dc51188388007 0x2bac3f5407d8002 0x2de08a867312fa 0x30c0b4897d10a1) (w 0x306215878b00fa 0x19cc05b894d128d 0x129425884b3022a 0x121203ec07d0182)) (q (w 0x47c090804902fe 0x266406187e90346 0xb1414f892b0892 0x17ac18587150f0e) (w 0x10ac22f843f1072 0x13d205bc0010bd2 0x30644989d3081a 0x21b2090c60d027d)))) (q (q (q (w 0x15ac2bb88750e4e 0x130c51f41738856 0x21b4484841f02ff 0x24144cc88f90fda) (w 0x10ac3a387451256 0x5fe24b817e833f 0x28fa0d0c59d1212 0x29e43d784eb0846)) (q (w 0x1fb40bb818b100e 0x10140cf85030342 0x5cc21e85c3081e 0x9fc2ce879d10ee) (w 0x18c40b4887f0242 0x44c3f440b7816e 0x40b481739072 0x67e55d81208317))) (q (q (w 0x12cc0b9818b10fe 0x1f405b84a50962 0xe00480030002 0x2627584f3147d) (w 0x3c00a8013002d 0xe31b8002802f 0x1f0407480f90eed 0x13ac2798a7e80fb)) (q (w 0x21740018198816f 0x5a443940e98006 0x2c5a0b9c001108a 0x26ac53f88a70aee) (w 0x125c46984a50986 0x1fdc2268abb04fe 0x1e1c495842b01b6 0x211409086010bd6))))) (q (q (q (q (w 0x12940cf418b8002 0x1e1c495818b0892 0x17ac215863311ba 0xc0b98001108a) (w 0x1c544ff400381d2 0x5ce2d78a3e81d3 0x158c2d3827f0b85 0x55600981548317)) (q (w 0xc0ccc63111ad 0xc31b88d6833f 0x68408b88788343 0x4425819f11e6) (w 0xbc43c440018006 0x252001ca270976 0x1b43a941178266 0xdc54f413380ea))) (q (q (w 0xe8201bc51f0a3a 0xd74291419f8dfe 0x126c26641a18b2e 0x6c6501833e835b) (w 0x23da0d9c42b0e4d 0xc5c16341b98c6a 0x71620f85ca837f 0x23b20eec5990b95)) (q (w 0x27dc46a41e393ee 0x7d62c58a5283cb 0x2a0a0fbc9f111a5 0x1f7a0fcc38106fe) (w 0x6d44dd41fb850e 0x82656687d08403 0x824108c39715b1 0x36210ac45f087e)))) (q (q (q (w 0xc0c3c142178b76 0x8862de897e8433 0x245c266849b1589 0x884300893b12e6) (w 0x88621f85ef1276 0x267410c4215842a 0x12944f8886d10ea 0x180449d861f0b16)) (q (w 0x10ac584883915b6 0x35210ac2150f96 0x214206ac60b0442 0x35610a80d5025a) (w 0xc62096c2830b95 0x18fc3fc42158322 0x17ba10cc7b91022 0x10fc110c5f1130a))) (q (q (w 0x35606a811508be 0x1c1a112c5d512c5 0x1c943908657141e 0x8ae4b887068453) (w 0x1e5a06acb0301a9 0x5241b5422d8936 0xe628d851d0072 0x8be28585950ab6)) (q (w 0x20e28d80830a3d 0x7561b281d50a3d 0x8ce3de84170a05 0xd74097841d0b95) (w 0x147428d860301c6 0x21142aa88d2825f 0x18142ed812e8483 0x2392097c595089a)))))) (q (q (q (q (q (w 0x15a40974243957e 0x3c009874a825f 0x128c1594245802a 0x170c3018172848f) (w 0x146c11a8149089a 0x1654285851d137e 0x15542a7887510ee 0x21d20a4c54503e6)) (q (w 0x16740c54173889a 0x21dc0c5c5a7091e 0x40a488390a8e 0x5cc56480d510fa) (w 0x123a0a4cac90c02 0x151c43b8a470b4e 0x354564887d0002 0x16a420e85c082e7))) (q (q (w 0x18143018095147e 0x146c1ae8595089a 0x21b443b850b137a 0x16542a285590a9e) (w 0x20e40e6882e8493 0x5cc43a85950492 0x2b2443e80010a8a 0x123a06ac14901aa)) (q (w 0x24ec0a4c59d0b66 0x97c12b41738bde 0x25e04a8097058e 0x18aa0aec54b02b9) (w 0x123c30685ab045a 0x24ec30f859d0b36 0x9260b9822d8c02 0x1fda125c2350b95)))) (q (q (q (w 0x176c01c424d830e 0xe62b38595089a 0x94602f818f138d 0xc1a0dfc1ed037d) (w 0x2341f741ed8b62 0x7fe0ef81fe84a7 0x68212ac4e910a9 0x152c40f41a18ad2)) (q (w 0x98e2b08ae284af 0x2cc2133c339085d 0xcdc0fc426b8aae 0x9b62a4845283f3) (w 0x1832138c34b1059 0xa5c16080af15ea 0x63c030811a815f 0x7e60fc853284e7))) (q (q (w 0x24ba13bc5df058d 0x6ec15742818ad2 0x6340c987c08523 0xa8e02483a88533) (w 0xa96422854f11a9 0x904124863701a9 0x90655f82490002 0x902153c5e30581)) (q (w 0x24fc46a418b8316 0x35400086370483 0x35655f818b0492 0xd0a0c5ca370129) (w 0x9260098015001e 0x2302156c05f0f79 0x6f44ea42af8bde 0x23fc11542c980ca))))) (q (q (q (q (w 0xb2e322822b92b2 0xda44eb803508b9 0x142c2ae8982859b 0x67e0cf867c859f) (w 0x5e25f84c5002d 0xd3c4aa42d18992 0x22720e1c1c3104a 0x5419e42d381d6)) (q (w 0xb5e1b483670026 0x262a0a3c641028d 0x19b407042d989e6 0x1de2070c1af0c7a) (w 0x2aa073c0e701ea 0x260415940ab8132 0x15a42868af085bb 0x1c12170c59506c2))) (q (q (w 0x1152172c1bd1466 0x204a175c4bf086a 0x2431542ed8212 0x22aa004c60113f2) (w 0x123a179c7bb082e 0x12fc51f82f58b56 0x180449d861f0b3a 0x8b4564863713f2)) (q (w 0x16b425f818a85ef 0x291c306848f0182 0x3452d40c188be 0x62e18785b6801b) (w 0x103c23e857304f5 0x1d241f485030e96 0x281436486d112ea 0x168c22f85070a96)))) (q (q (q (w 0x198c2b3808284f7 0xb9c2f3828f04f6 0xd0419e8343031a 0x4c00b801d02aa) (w 0x2426a8015001e 0x224c1948af313a6 0x132425289f90c02 0xb62004c917097e)) (q (w 0x2c2400440178b56 0x12fc00b81190636 0xbdc4fc818b122e 0x67c08d40098182) (w 0x288435189da803b 0x62e123811a8183 0x220cfc2e7019e 0x2617b8b09015e))) (q (q (w 0xbd2057cafb0565 0x245c25f8a7f148e 0xae2004c00913f2 0x4ec0ab424781ee) (w 0x61c0de819e8277 0xb66172884084f7 0x22ec16c8a2310b1 0x5a400480d5123e)) (q (w 0x354004863710de 0xabc0a4861c85b3 0x22dc30088b905b2 0x2655f800901aa) (w 0x1f6a0a4c75f0bdd 0x118a157c7fb0312 0x115216cc3370672 0x2bc2172c36108fe))))))) (q (q (q (q (q (q (w 0x16c5a342f588fe 0x33602d80cc85ef 0x23a217cc5d71409 0x1dd217dc57d04da) (w 0x9b451086bb049e 0xd841d4424f85f6 0x151c43a42fb8ae2 0xde44db42fd90ee)) (q (w 0xc0e07a8b208603 0xe9a09ac4350269 0x3a025c3af0096 0xb1a182c41d083e) (w 0x87c04a41ef83de 0x181c3048a850a76 0x169c08786290bb6 0x664479421f8616))) (q (q (w 0xe0c2eb89628333 0xc1e0de85570696 0x21e2187c7630a59 0x58c188c6371592) (w 0x27c4470416391ae 0x2c2442583070627 0x35c2f88477115a 0xc5e2bf888f117a)) (q (w 0x23cc31a8a2310f1 0x235c18b886302e6 0x1f74465816311de 0x2abc18888ee82c7) (w 0x17c4477431191ae 0x18c447741998332 0x23cc46b819908f6 0x58e46581630622)))) (q (q (q (w 0x1122017c02f0679 0x25dc44c4199930e 0x15f42a581bd121e 0x1ab425680e08623) (w 0x3860d786430e12 0xc0e22e830308a9 0x289a18bc3df010d 0x1cb218cc0db15ba)) (q (w 0xb1a0c2c05f030a 0x35442d432180a2 0xd2c27e432390b2 0xcb63e783e68653) (w 0xcc654780d5117d 0x4d219bc8a10c35 0x15c429141358982 0x84133433986c2))) (q (q (w 0x46c2278449007a 0xd3655788b484cf 0x38a1abc30b10dd 0x2424040e3853a) (w 0xd9608a88c30be2 0x2c3443743698c6a 0x105c568436b86d2 0x76c3d988d900c6)) (q (w 0xc2c55982c5034e 0x27dc45d855106f2 0x26941b5880d09ba 0x2cfc3a7436586ca) (w 0xb0409f829f04fe 0xd5a09fc57512a6 0xd94420813f06d2 0x24543af85f4827f))))) (q (q (q (q (w 0x22dc08a85e9027e 0xd3656c813f869a 0xd5e18385d31669 0xd9627684e90231) (w 0x11e41d3887b005d 0x2ba2017c38d0ade 0xdd41ce43698ace 0x2d221bdcaa106d7)) (q (w 0x153c2f5437f8196 0xd5e06b83568703 0x24921c2c2971549 0x2447b439988ee) (w 0x3d607a84588737 0xc62035c06b0155 0x249c22240ab85e2 0x67a18cc92b11fe))) (q (q (w 0x159c4cf419f830e 0xc1618283ae8763 0x3a1d9c29d0129 0xe0a1dac4c70982) (w 0xbc415943838a0e 0x10dc07643b9819e 0xd661e9835881db 0x3d21c1c1bd0705)) (q (w 0x130422b40f586c6 0x17442eb800286c7 0xd405f833e8007 0x7162cf81c48777) (w 0xef61e183cb09a1 0x4460888387001d 0x223c42d800910cd 0xf3e0328882877f)))) (q (q (q (w 0x130c1b28a750231 0x2abc3e441198996 0x215c4d987eb079e 0x180430f83ad0232) (w 0x219c1df832310b2 0x2c2441b885d13e2 0xc8e00581008233 0xcaa1b2c1a5102d)) (q (w 0x14da1dfc30b0516 0x38c19543d792ae 0x29aa071c30b0582 0x95210bc5ef042e) (w 0x107c55c43db86e2 0xfa62cb800687bb 0x15e02e80570c85 0x266a02ec47908d1))) (q (q (w 0x18d442e43eb893a 0x166400343f38232 0x446088846c800f 0xcba1fbc0771579) (w 0x38c428432f8516 0xbea1fcc8650c6e 0xc8a17dc0710716 0x165c1f743238022)) (q (w 0x1a240a043fb85ae 0x36c4c3899887fb 0x1d1c495874d0cae 0x1ae210806a87ff) (w 0xd52127c525049d 0x41c32143558042 0x18d446244018206 0x103631b8778880b)))))) (q (q (q (q (q (w 0x22220dc439132d 0x3543ea4421931e 0x354421442f8fa6 0xb5c28d44399082) (w 0xfe01f83ee887b 0x116422a84c10645 0xa740534443886a 0x111631a88da814f)) (q (w 0x2ce2003c361000d 0x42c321444b819e 0xdc57240cd819a 0xde2b1850b039a) (w 0xf7218bc231062d 0x154418043dd8ad2 0xc661a583188603 0x9421c1c54b0705))) (q (q (w 0x1534476425184de 0x151c473426f9166 0x35c433445391da 0xfc0d044578fc6) (w 0xa0c0ee403f8b2e 0xfa61ae83e883bb 0x213a001c0030155 0x213a231c8e70aaa)) (q (w 0x11aa232c8b30ab2 0xfba240c33f0682 0x54a049c0930b3e 0x28b4226415385e2) (w 0x234035444d8b2a 0x12160758b1280d7 0x259c068c0d10129 0xa740684489854e)))) (q (q (q (w 0xa7424440d18bc6 0xd641cf44898582 0xfa400243598742 0x155c58c448d8c0e) (w 0x1c942ea89ca891f 0x35c0de8357060e 0x24ac47f89fa86af 0x896112895c8927)) (q (w 0x114c2a78489109d 0x299c185821f11da 0x23dc000854511ba 0x12561438a6688a7) (w 0x126607980e50ea5 0x114a251c9f708a5 0x27c447344ab8bde 0x114c25188ed0a96))) (q (q (w 0x3bc4e244a3909e 0x1dc0a244ad8186 0xae4091829b00ef 0x12cc13881e2828b) (w 0x2b6c08988b31002 0x27c4473884f11ba 0x22ca0f1c87f08a6 0x78c110429b959a)) (q (w 0x78e229843f08be 0x9c425984611001 0x15cc47688b3090e 0x17bc2f889f711ce) (w 0x237421f845f13e2 0x4662298119109e 0x25a110c5a707ad 0x1824002841f046e))))) (q (q (q (q (w 0x18b431484eb0bbe 0x18aa04bc31b15e6 0x7c211bc60709d6 0x712151c5390546) (w 0xb1c14e8095050a 0x9441a287bf0546 0x107c42781bd044a 0x146c151852884a3)) (q (w 0x944473859706ba 0x16b411b8005083e 0xc6c5798221012e 0x115c084881b0ae6) (w 0xa84251842b0fc6 0x2b6c22981e30232 0x23ec127409788a6 0x129c257890512ea))) (q (q (w 0x239c13582710eaa 0x12ac2af856711da 0x227c08c80971166 0x213c22988dd0856) (w 0x25c5848452812f 0x46639188d0812f 0x1d4c21a803515e1 0xeac20e8391000a)) (q (w 0x11fc2b28077075e 0x1de1f48361059e 0x42440d84eb13b1 0x2b8c2d3848d000a) (w 0x1dc3f183e90a16 0x153c47680971186 0x15142318465109e 0x153c476850b0232)))) (q (q (q (w 0x1de427846308ca 0x9ba07bc0f712f9 0xde07b87a3006e 0x1fc0e6857706dd) (w 0x11e40728753071e 0x3dc461809711a2 0x2bbc468411981e6 0x78e07b88c3012e)) (q (w 0x15dc46e84950419 0x23441cc88f700fe 0x46407b88c3012e 0x256c533411983c6) (w 0x886044894883c7 0x237415e81c714ce 0x135418c886a84a3 0x71c0e680df11ce))) (q (q (w 0x15d44f341cd836a 0x234412888f704df 0x94607b88c3012e 0x230c04b826f11a1) (w 0x1354496426f81ee 0x81c2b589951462 0xa1c52c81cd041a 0x23442598a67034e)) (q (w 0x3bc40080c3012e 0x3cc07287530266 0x23dc01b8251023a 0x464459817104de) (w 0xde46e80f71186 0x11ec46e81e311ed 0x3940998037024a 0x230c04b88d104a2))))))))) (q (q (q (q (q (q (q (q (w 0xb43a9403781ee 0x3ce0f188dc81cb 0x3cc08ccaaf11ed 0x3dc461809711a2) (w 0x10ec07289b881e7 0x2342072c4691362 0x3dc46180970232 0x4ce46e8a670233)) (q (w 0x1354281814514b1 0x69c0b8812301ca 0x23440d188010966 0x17ac3c68749012e) (w 0x4cc46e803700ee 0x46407b88c301e6 0xe3c52c850281cb 0x10a4234846b09aa))) (q (q (w 0x69c0b88499095a 0x23440d188010966 0x1d243c3892b012e 0xdc03b85eb0f1a) (w 0x230c079813311ba 0x396072811901ee 0x135423785e50571 0x1d241d0850306e2)) (q (w 0x18c2f5878d0e02 0x11e408e88b314b2 0x213c04b88d101ca 0x1efc01b807702e2) (w 0x20042598119034e 0x237407b88c30346 0x1c4201bc0f30266 0x25a031c4a9096e)))) (q (q (q (w 0xbdc08d40778c6a 0x39437a835481cb 0x3ce0858a431056 0x214207bc373120d) (w 0x260a085c0e307e6 0x4662f08b21005a 0x18ba08ec08b13bd 0x156c10f413384ee)) (q (w 0x2544d38650828b 0x168c0ed8132839b 0xb02099c52d0a66 0xfe20f1c2b701a2) (w 0x13a085c85d0216 0x2c24467404f8816 0x21c456488d0840f 0x87e46286370c62))) (q (q (w 0x3ca128c3e309a1 0x3ce28b851507b2 0x2aa137c4ed1469 0x288c0858715051e) (w 0x120c21581130fe2 0x17a44af80d5012e 0x230a055c5f11226 0x112215bc8d1012e)) (q (w 0x229a15ec5d70962 0x6f41dc42f784f2 0x6744ee436f907e 0x283c33f80f2833b) (w 0x1fc41b786cf0da2 0x141c0de8105033a 0x27c42f788a90a8a 0x223c4fb88a51156))))) (q (q (q (q (w 0x20fc4408171087e 0xefc3d840f39612 0xdbc368867f042a 0x20fc4f888a71152) (w 0x3cc45180d71612 0x24ac15e83e6833b 0x27c433d88a912b2 0x69445387b1042a)) (q (w 0x228c06b819d0fe2 0x2acc584883f01e6 0x3cc56488b281e7 0x3ce0558209159a) (w 0x3cc0ceca230215 0x13a409b894a81e7 0x13a458a41378c0e 0x8261c583a6834b))) (q (q (w 0x26ba0e2c2830389 0x3409d428381ae 0x177425082db08b6 0x1c5c2c8400d82ae) (w 0x1f8a09dc3d50832 0x12d43f94037806e 0x2446241578962 0xb6e0698b36857b)) (q (w 0x73216fc2df1201 0x35c48541cd83da 0x22d41ab88a483db 0xdbe21c88c7085e) (w 0x21d4437835710d9 0xe2e32b83b886e7 0xe3e3f883570ff1 0x42a1c8c35711cd)))) (q (q (q (w 0x174c11240238046 0xdcc3e54307860e 0xe6631a891086e7 0xd2c2ab81bd060d) (w 0x130c26588be860f 0x1de06a8076877f 0xf56219847308a9 0x13a420d82d51125)) (q (w 0xd8e21a836285ab 0xd0215cc2b90215 0x18d442743d7801e 0xf5e00983d687b3) (w 0xfce15b84771165 0xfce1f9847d1165 0x11a21fcc0f310d9 0xe1c277440b8876))) (q (q (w 0x2ce21180b2870f 0xc0e23f83610605 0x20e207ec0fd0215 0x1066422863701c6) (w 0x9662d682590c51 0x291c1f082d50129 0x262c54482610072 0x27dc0aa84e91126)) (q (w 0x106442683ad14ee 0xf644b980091086 0xe642280e31072 0x42a077c0ef0215) (w 0xc6c11b415591fa 0x73e0e7810a84c3 0x42a0e3c1c70215 0x4c408542bb8576)))))) (q (q (q (q (q (w 0x40615081008263 0x42a07cc0f90215 0xad40854297852e 0x7460e8810a856b) (w 0x42a0ebc2a103ad 0x264408542d5936a 0x10663be810a87b3 0x42a184c3090215)) (q (w 0x221c085425b84b6 0x3fe07f810a8853 0x2c82217cb110215 0x118408544398542) (w 0x84e109810a8877 0x42a0b6c2a102d9 0x45c085407d80fa 0x50e0a1810a822f))) (q (q (w 0x20a229ca110215 0x75408540838542 0x91e123810a83ab 0x42a1b4c2a106d1) (w 0xe1408540ed81da 0x1086210810a870b 0xfa22bc2a108ad 0xa84221403f8542)) (q (w 0xc8e15083228887 0x42a08cc2a10231 0xa841814037806e 0x6de0db82b28217) (w 0xa42030c0610895 0x264c458429181a6 0x126c1f187968543 0xb4e57082d28607)))) (q (q (q (w 0x112e21984711205 0x189a22dc0090371 0x25a230c60709d2 0xa7c38a409781aa) (w 0x25644958198853f 0x21c32186608333 0x1e842e78448810f 0x118e368865712d6)) (q (w 0xd742cb85690a35 0xc162b4830488cb 0x2342033ca0f00cd 0x11ee467846b82e6) (w 0x1bf447f826b0851 0x154420b834b142a 0x23244f880f3118e 0x1ed445a815713ee))) (q (q (w 0x23140d181a715fe 0x76446782071086 0x233a0abc47b118a 0x68e462858702e6) (w 0x68c43881571565 0x87c10b88ce82af 0x3c417a41a390e2 0x148411e803a81e3)) (q (w 0x11fc3ca403b83a6 0x42a0ecc56507ee 0x10741eb410b8ad2 0x10d40ec820787c6) (w 0xf5a085c10b0aca 0x24c41d583e50806 0x178423f83610ae2 0x7642b283f7086a))))) (q (q (q (q (w 0x81c217410b8216 0x159421a81d90216 0xe9c037833e8217 0x1fc1b441d9875e) (w 0xcfc44e83430756 0x3d41b084190aca 0x81e2b4847f0216 0x85e2b4847f0bd9)) (q (w 0x293211ec8910355 0x236c092823d121a 0x12fc028821711ee 0x81c03780130756) (w 0x109417283e301e2 0x3d42b481d9083a 0xd842b2847f0216 0x299c0cb88dc840f))) (q (q (w 0x8f64488a66842f 0x2374319889110e5 0xeac25f8051047a 0xb941f1806f0026) (w 0x3d42b481d9083a 0x11fc08582070aca 0x1fc041405186c2 0xf341a183ab09a2)) (q (w 0x7641f18051067e 0x3c417280f50ad2 0x159423f810b0832 0x165421e405186c2) (w 0x189a037c4d10492 0x80c16140838b6a 0x233a041c0830672 0x2fc04140f18bda)))) (q (q (q (w 0x2bc401581010102 0x1bc21a849b093a 0xe9c1f18425083a 0x15a402883610756) (w 0x2bc41dd8ad48103 0x1344041c435093a 0xef41ca82cf07d2 0x20422f8009017f)) (q (w 0x9c04481e281eb 0xbac037410b86c2 0x1b8c2b483611272 0xd414381d683b3) (w 0x15a40d083dd038a 0x7140d284d0838b 0x87c50381d914ce 0x2fc04040f581ea))) (q (q (w 0x2bc205fc0f5057a 0xd8403c802b0232 0x8d410281d680f3 0x126c26881a107ba) (w 0x7642b4807913d2 0x126c4f440f5817e 0x76407a83af04a2 0x2fe2b48361017e)) (q (w 0x281c4a181c51499 0x236c0ec849b09a2 0x7644f4856d11ee 0xfa41ca40f5817e) (w 0xef41ca41c58786 0x78e07a808103b3 0x78c1c4808300dd 0x3d404081c50ad2))))))) (q (q (q (q (q (q (w 0x3d405f88cf0012 0xb3c1db81d88107 0x3d404083610106 0x1194268408184f2) (w 0x110c57882e10bc2 0x1441b080810646 0x10dc16681008103 0x20422a845d0bc2)) (q (w 0x2062b4805106c2 0x11940388b0b0025 0x178421a84390682 0xd8422a89e1090a) (w 0xbea038c0810ad2 0xf5c21c8341083a 0x20e2b48361086e 0x2fe009841d0411))) (q (q (w 0x9e41998a671139 0x1de41d3851b0b7e 0x3ac0a8833f0686 0x2fc264808315e2) (w 0x20403884c70982 0xc1207ac3610ad2 0x1c426080f500f2 0x1c62b483610102)) (q (w 0xf5c05f81d50791 0x251457883630bc2 0x1c4076856901fa 0x1bc22a407986c2) (w 0x15a41e283c90682 0x1e41b0807101da 0x2fc20f804a80df 0x7542f080fe8103)))) (q (q (q (w 0xd84040806e817f 0x1be2b48071017e 0x15a405f85e30361 0x2061b0807101da) (w 0x5ac52487ad0f6d 0x37c10b40f582e2 0x189c2da852303a2 0x18ac17f887c81fb)) (q (w 0x1d34281863509ba 0x1ef407a82150d02 0x1f9c3f088f711b6 0xeac02380fd01e2) (w 0x14423485ed0102 0x2bc406182eb00f2 0x127424f849b094a 0x1094207843508aa))) (q (q (w 0x2fc03783cd0096 0xd842b4807101da 0x21141528184808f 0x179a025c7f70f6e) (w 0x12740238983056a 0x1bc21a8af108aa 0x11e2b4836100e2 0x42440d830b046d)) (q (w 0x18c453387e3000a 0x10742388051043e 0x87a037c047083e 0x11c403780718012) (w 0x10d41eb406f808e 0x13043fb4079886e 0x1f5c06180cf167a 0x424407408180a2))))) (q (q (q (q (w 0x21cc06f80b7017f 0x1f5c1b080270c66 0xaf446e88c500a2 0x11c20f806f08e2) (w 0x4d40bc880e816f 0x211402f804b0e5a 0x672025c2a50f6e 0x1a6c439804b0102)) (q (w 0x237453f83a50c66 0x1f5c2128471057a 0x107c20e807900de 0x12e05b8051008e) (w 0x1443eb80d101d1 0x17242d68471118a 0x11c4398569050e 0xaf446e804b0c66))) (q (q (w 0xf72037c04708e2 0x10240a04081850e 0xec1d48407016f 0x10e408c846507ae) (w 0x178421b843508a2 0x12c2b483610bba 0x10201dc04700de 0xb41d480d1880e)) (q (w 0x15a41b0859903ae 0xea2076c06f0096 0x15a41b0802d004a 0x9409681d6804b) (w 0x21cc025856901da 0xaf446e806f0c66 0x1e3a012c04708e2 0x131c1c087f70716)))) (q (q (q (w 0xd841f4803f11aa 0x11c415e88dd0096 0x11c3eb806f108a 0x7740eb403f80a2) (w 0x1fdc2608b3d01f6 0xe043c786570772 0x2114025856911aa 0x1f5c037863310e6)) (q (w 0xaf446e803b00a2 0x6d401f8a7f08e2 0xfaa076c025008e 0x75c01a8b3d0936) (w 0xfc53f80ed000e 0xec03781b5004a 0x9608488c4800f 0x18340128237101d))) (q (q (w 0x15a41b085230b32 0x11c402887d7000e 0x1834314403b808e 0x166401d8a7f0b56) (w 0x6844c185230bb6 0x1e2b48361000e 0xaf446e819d032d 0x1e003804708e2)) (q (w 0xff201dc4350105 0x181c24d849f13a2 0x18c4002803f8c1a 0x1c2b48081162e) (w 0x7ec1438361004e 0x1c2002c04b0ad2 0x1be533804708e2 0x922002c007000a)))))) (q (q (q (q (q (w 0x183401f86290b56 0x260c29185990bb6 0x1c62b483610342 0x71401f80d1001d) (w 0x75c005802d0752 0x12c238856906c2 0x160028071008e 0x15a400285990495)) (q (w 0x299a002c0710096 0x2afc0028007033a 0x134c2d588cc800b 0x166412585228107) (w 0x346025856906c2 0x344306848903ad 0x20e041839481db 0x15a407682a71305))) (q (q (w 0xea2076c0d10c1a 0xd401589830106 0x15a41b080ed0016 0x1834025804708e2) (w 0x142c0e6402b81a2 0x11442b480d10056 0x134c05b402b808e 0x98c005802d0752)) (q (w 0x177403c803b0b32 0x2cf44c1851b08ca 0x15a41b0802b139a 0x14025804708e2) (w 0x140ce806e800b 0xe5c1cc4005800e 0x11f400288db087e 0x142224007808e)))) (q (q (q (w 0xb02015c04708fa 0xa5c015887d0842 0xe6c023847d000a 0x11c423e8005119e) (w 0x24467402b808e 0x11c238847d000a 0x176c181814c8077 0x8d428d85cb162e)) (q (w 0x1403883610b32 0x12e2b4804708fa 0x213414582ad0315 0xbc4067808107ba) (w 0x236c3ff84d10312 0x36458b406f91ee 0x1bc26387970b56 0x24542b4804b007e))) (q (q (w 0xec015843f072e 0x6d4023847d000a 0xec47b839900e2 0x1446d843f072e) (w 0x1e201dc04708fa 0xd8459e89cd08ca 0x1c1cd403f8076 0x11c423e8005119e)) (q (w 0x9c0904007808e 0x8d4195402786c2 0x1c01381d70616 0x134c06f40278056) (w 0xfc20e82630752 0xd40e9802d139a 0xd8400380270016 0xec02384710ad2))))) (q (q (q (q (w 0x1b542d682a28017 0x18a2013c0890c52 0xb3c01385b50112 0x148c2cc85e30bb6) (w 0xd842b4800b1306 0x236c21f83970732 0x11f400283b711ee 0x42c1b0800b008e)) (q (w 0x1acc1414005800e 0x1e3c7865701ae 0x2e1a384150739 0x9e22783d304cd) (w 0xae4958b1d0631 0xc5a016c617089d 0x5b43e940358cc2 0x19c390403b954e))) (q (q (w 0xfe569834b0a92 0x20ba023c5490651 0x1fd2025c5950ace 0x1941b7827b12ca) (w 0x8c0f98573114a 0x1f542b388c7118a 0x62a033c5e902ae 0x17ba02dc0d300b6)) (q (w 0x2c2401c406780ce 0x19e0d1806700df 0xe2022c045073d 0xa1c01c4071841a) (w 0x1b6036803880f3 0x111c4a381a705e5 0x1c7c40984dd02ee 0xd2c1588039050e)))) (q (q (q (w 0xe5c4fb89f111be 0x67406d842b0976 0x20e2ba80388103 0x2064fb808111a9) (w 0x27dc04081130ff5 0x44c3fc40818156 0x2de26a8a8c8113 0x2264f880890366)) (q (w 0x1c6c48280b711f1 0x22405bc0db13e6 0x204215819d0962 0x2dc0ce40898156) (w 0x60405580810856 0x2abc0ab40818112 0x2062f480810113 0x17a404080970111))) (q (q (w 0xb742474081827e 0x2bfc0404089837a 0x131425f80128103 0xcf419f80288157) (w 0xc2c087832a8053 0x11040158790816f 0x154c1a583070f0e 0xae01c85550bd6)) (q (w 0x2622068c43b0285 0x6340c180d107b2 0x203a06cc7d701a3 0x114c3fb80ed82ea) (w 0xf6407640f1838e 0x3c418440ed81a2 0x3c606c83d901a2 0x12408f80ef0fed)))))))) (q (q (q (q (q (q (q (w 0x3b412d821303e2 0x5c406880d901e2 0x5ec0c982948093 0x5ec3eb40498092) (w 0x1f92068c989101e 0x1fda06cc18d0306 0x36606c829502ea 0x3b614c824d0fad)) (q (w 0x1ddc077c1cf0575 0x6543d4808b0262 0x5c409e87d700fa 0x3ba03ec0d1022e) (w 0x22c098877901f2 0x1f40c781930f6e 0xc6c0f781bf022e 0x5c414b80ed01a2))) (q (q (w 0x10ec06c40498092 0x203a024c04907b2 0x27c401c80090046 0x18dc407407d9612) (w 0x1f640d807d1032 0x24ba045c4c9077d 0x11e401440d98ad6 0xac3a5402980fe)) (q (w 0x1d04004876b08f2 0xae004876b0902 0xac3a784750901 0x1d42015c0090ed6) (w 0x2274015819d081a 0x243b540ed875a 0x3c6564875281df 0x227207ac0230071)))) (q (q (q (w 0x1de455780f98c6e 0x1d4c07780f10ea2 0x3f6004875281df 0x116422a84c90201) (w 0x11cc2b3857501ea 0x3bc3bb80f91346 0x3c43a887790682 0x3f43b58753067a)) (q (w 0xcc401480ec81df 0xf241e283cd01de 0xd0c19e87530502 0x3b62bb80388053) (w 0x6f43a881690071 0x17ac3bc82830c6e 0xcf414087410a8e 0x1c8c3b980290eee))) (q (q (w 0x9141d6889d0686 0xf241e283cd0662 0x3c6077874f0ea6 0xe431b81690ea1) (w 0x1e1c07884a50456 0x1dcc3bc85470bd6 0xa43bb80d70e46 0xa041d68741113a)) (q (w 0xcc419e8343048a 0xf241e28753079a 0xcc2014c0ef0e9e 0xf143a983cd0902) (w 0x3bc08a848b0792 0x3c62f48029072e 0x2bac11084cd1575 0x18dc3a88abf0056))))) (q (q (q (q (w 0xf3407780f11656 0x1de41e483c50ea6 0x36606c83688057 0x2abc3bb835700dd) (w 0xac3cb80d90e82 0x1d3c19e83430052 0x1d4c1e680ef0662 0x19a014c3c9078a)) (q (w 0x11e41c3402b8012 0x1ae0cd806a80cf 0x2a1a06cc1ed012d 0x12c403140ef8af6) (w 0x36006815880c7 0xe2078c27d0071 0x72401c40f584fe 0x3f62b5803881f3))) (q (q (w 0xe207fc5630071 0x9d401c41018512 0x1ee03d80388217 0xe203fc07f0071) (w 0x79c01c407580ea 0x45e0f58038821f 0xe208cc1cb0071 0x82c01c411f83d2)) (q (w 0x4860f981f08073 0xa32096c1f303ad 0xd0c1c2413183e6 0xa63a983410052) (w 0xf1453f81358c62 0x55209ec3c9079a 0x8ec09641418842 0x22720a1c51b0a3e)))) (q (q (q (w 0x1de4014863113e2 0x5a651482be82a3 0x93a0b5c297048d 0x18d43bc400b8016) (w 0x1d440bcc02902eb 0x5ee09e889d0102 0xa407981750ea1 0x5d42f5889c82eb)) (q (w 0x1c120bac9590f0e 0x3cc44e85eb000e 0x5d415982e90ea2 0xa42a581bd06ae) (w 0x1e0bd877701ae 0x1d020a1c5670285 0x1e003817582a2 0xd0c1ab87230e95))) (q (q (w 0x5ec3bb80070ee6 0xb4445400782ea 0x24ac06b834b008e 0x7d41d1402d91fe) (w 0x1c45078053008e 0x2b4c37e81b50e42 0x15241a5802d007e 0x12c43a8807901e6)) (q (w 0x1ddc06b80290c6a 0x27dc3b9808302f6 0x1c0a887410ef2 0x1d3a003c13d113a) (w 0x2272003c007111e 0x1e3bc8007026a 0xc2c01fc4cf0181 0x50c0328741008f)))))) (q (q (q (q (q (w 0x27dc079877300de 0xcf43a8813d113a 0x1dac0bd87770686 0x1de40148635000e) (w 0x5e40ce8750800f 0x4d608f8029800e 0x24da059c1010165 0x8400d82a90bae)) (q (w 0x3cc43c401b803e 0x174c196401f91de 0x6f411484490bae 0x1f6c04088768043) (w 0x42c04a413d93ee 0x1140fe410b81ea 0x11637e86a500b2 0x117c458895f0221))) (q (q (w 0x148a02cc3cb0786 0x4b2088c59706ce 0x14841f782390062 0x5464ee87d08287) (w 0x4da0bac3b515c1 0x112c0ba84670982 0x149c2958132826f 0x23c21180ac8267)) (q (w 0x2242047c1ab01e2 0xa7408540f1823e 0x9aa085c2c30072 0xe208fc1bd015e) (w 0xe616282c3014e 0xa74162810f0129 0x38204ac0bb0c1a 0x1144ba870106f6)))) (q (q (q (w 0x12dc3aa875b11fe 0x9ac1a580dd0196 0x22dc183809704e2 0x45446b81bd15fe) (w 0x1bc56d88a70aa2 0x29e4fb88d50a0e 0x9c425d843b0fed 0x5cc57f88dd116e)) (q (w 0x229c03789f711aa 0x29e0fb80a715b6 0x285c4698051114d 0x236c00088b70b8e) (w 0x11fc09140bb814e 0x32e07880e700fe 0x177c0ed8a190175 0x153c18587151122))) (q (q (w 0x23541c0878512ea 0x2ee05388db016e 0x20a206ec1db1121 0x6d451382f101b6) (w 0x25fc038842b0fee 0x9040288079116e 0x236c15e88dd0a8a 0x2dc0ce845f014e)) (q (w 0x22da028c0bb00fe 0x229c02880010196 0x605d80a711b6 0x195c4ba8a6d0555) (w 0x6d42f5878f0f0a 0x15341bc80dd00e2 0xbc405b88d50002 0x67405d897f0fee))))) (q (q (q (q (w 0x29c46d82bd11ba 0x1d8c510405188be 0x153406e80fd11a6 0x2ec05b88d50002) (w 0xa2000c0a711b6 0x1440368075053e 0x2ec03c80bb0002 0x236c15e88dd032e)) (q (w 0x7e2000c45f014e 0x183c57e82931652 0x574224858f0952 0x1b444ba8a0f12d6) (w 0xd441a986c90d9e 0x152c0de89630566 0x14604b842b0a0e 0x245a053c59901bd))) (q (q (w 0x13a455440b78986 0xaf453b897314fe 0x38c439863311ba 0x9541b8830e8177) (w 0x28fa065c4610b46 0x141c06580dd92e6 0x29dc55f88750a8e 0x28fc2cd86ca81c3)) (q (w 0x21dc2d380ff08c2 0x38648b8a7701c2 0x39e06d84b3160d 0x266c43b85070195) (w 0x21d42aa860109d2 0x155407340cb957e 0x32c06e40e7837a 0x2952065ca7701c2)))) (q (q (q (w 0x1c0421681c106f6 0x24ac18c864f12ea 0x141c3c387850f1a 0x13a427d40dd8696) (w 0x32c4b9801501c3 0x3a065ca770052 0xf6c48740f192e6 0xbf42f5878512ea)) (q (w 0x53402185a310ee 0x10e30084e908c2 0x24407c80f5047d 0x1fb4073859b0082) (w 0x43e4fc886f092e 0x103c20b80ad0f5d 0x3b4436899d125a 0x3e407a809d00e2))) (q (q (w 0x1d404a821b0122 0x1a420985028123 0x40c495874913ea 0x1e1c3c680dd020e) (w 0x2443e585eb0e5a 0x39c0bb810f09aa 0x1fb40ad80db0966 0x21dc17e80a310de)) (q (w 0xf4400c886910ea 0x10c007849713f2 0x2afc0b18ac914ee 0x18c4004821f0196) (w 0x106a00cc0bb0c6e 0x644b9800f052e 0x32c55f8a7707c2 0x2ec31b8009043e))))))) (w 0x169c23080f08033 0x87c53b80cb0032 0x6605d86370012 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10268442711),(1,4612172453921891459101),(2,15369674953),(3,80273342496821),(4,2072663),(5,32704756599066092315322349122932154342444039192642),(6,41709335863394957651673433412612554892),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,16980238495),(12,16979640441),(13,1866192151478474986872263139205125),(14,257515709381291294091886362632),(15,65977878904896),(16,267426484283608800524601991188),(17,8412152194057900466201),(18,117654186876953),(19,56497869158019043824793587025449263124),(20,9798992004),(21,16980582614),(22,1032479775496354295908254785561),(23,574474001627545014367587459225),(26,1783485376896278532),(27,138546787024920),(28,1044926384089137192),(29,954848893110493205),(31,470448348494933737355558068232),(32,1818796),(34,125732122491488924701327367),(35,477875988730646019004952813576),(36,4362502177),(37,139104932896932),(38,3991983132392807325053001755908692344842821636),(39,126457260597391),(40,17614360282429496646496306924706144276),(43,14647043593583743614985),(44,74961592138863465479471176),(45,18135842833758628912242693),(46,999917328870744217),(48,10330505473189151449105),(49,309517049787042104611669819408),(51,968387732828315801),(52,178283314408939000453610389508),(53,7564070381167729320071),(54,84121834545192),(55,2039848),(56,1044931881580167208),(58,84121834528808),(59,53332153114689),(60,12953460776),(61,84122371432488),(62,5829729609383630061593),(63,110511187370024),(64,16711688345),(65,16712015912),(66,16980304031),(67,188186834870795995242748231684),(68,250085953045702788528489005064),(69,1139532215585316948),(71,4158369390015660284513706621075496),(73,8117504253867792375965),(74,1409064),(75,8322211925),(77,7674633752569565028492),(80,11363433064927097757716),(82,14905446628856040955950),(83,130307497640129),(85,1139532216055480455),(87,1607818055877165076),(89,7563885725885284810792),(90,725166955476254736),(91,16980336797),(93,991328),(94,1531274456545304595),(95,86867861757977),(96,255046176679795866753950859272),(99,684599925623136277),(100,1026926824623685660),(102,8052809885368284702762095335383058),(104,86871619674145),(106,16979255381),(108,12544222867120810532889),(111,14899749036),(112,139102919516353),(113,193),(114,1012719580152844817852717539348),(116,97862373867545),(118,15638011944),(119,32946918338680239438708780),(121,16711688264),(122,11879686184),(123,99135754568063921825587208),(124,95118829854760),(126,15638241320),(127,15638257704),(128,11879456808),(133,127554490007592),(134,1071984268622946449),(136,1044961021927202980),(137,12953297049),(139,15503515688),(140,125905692565544),(142,7674624745370176069774),(143,255046176606008894308208680980),(144,1035923583015108649),(150,774709854475821097),(151,139103590490305),(152,7084346957107567919145),(153,108207052065622997253021735),(154,91819019894824),(155,8080646800016091455645),(157,32946918298147842523758608),(158,136896043286552),(159,136903425990740),(160,15369510964),(161,4787215711312213236697871264686121),(162,15504023745),(163,49183545467200383874201322732220628996),(164,136903425425480),(166,16779034817),(168,900806797093953608),(169,11363757328498918924313),(170,1556532),(171,117658012811350),(174,13134568225872583925796),(177,876630),(180,15973466278),(181,14295441460),(182,702645110458195989),(185,2072825),(191,9335047910077265846336),(197,18135842811238431282331656),(204,15384998935372755279892),(207,2398315440155648008200),(208,125907840344228),(209,14362001472),(210,14698610903),(214,1004424227167240348),(215,548888),(217,31133566520768538924982345),(219,11363464594522804396052),(220,1135043453593067585),(225,881506399096678753204311326725),(242,16710942816),(251,16710926432),(255,89464348038147043567673352),(256,11363937490076401287193),(263,1387177408666705956),(264,1121513969187749961),(266,10330613552982870097937),(268,8412584547317232926736),(271,14362288214),(274,257522056684620191652699734036),(278,16980574328),(279,1139537714687410376),(281,7140022242270630699450970076160032),(289,139104864895076),(297,71334740861516989099909265),(299,13134545706772720951337),(300,137454792868015),(302,113260906135695),(304,1794207),(309,107598198429891477224464425),(310,13208364209366677250121),(311,1117015317564457080),(312,31133566511758590756855849),(313,10330505479785952739345),(315,16845881510),(316,16711852233),(317,30527775260712291088408584),(328,11363433067675876794373),(331,1466420),(333,138555176222792),(335,1581203),(336,693321382779867144933582512148),(343,8486204919017993150497),(347,138552828133500),(348,11946590260),(356,250085952787434856848778534932),(357,42041297754332823351920070234126581768),(360,1139532216055480348),(361,5030582340612753309935096401281144),(362,1343540),(363,1031444175731146949),(364,188022797295683),(365,2150158270771006118239077379776518),(367,11363577191111498047513),(374,1035914782559625241),(379,136903492632648),(380,11363649258601207734313),(384,99135717629532080812924953),(387,3726625148993387438100),(390,16778797231),(392,3948067158065498464297),(393,16710983780),(394,136904567349401),(395,1207024624592855044),(399,8194885793539350070424046468931616),(400,109414159106183),(407,106115624050833),(411,9335115471769868886214),(422,1121513969188143188),(426,11953868503918762827785),(427,3726625148993387438105),(428,6653432566578965862610439078215684),(431,70125667467949770584162437),(434,12953297041),(437,99135754595081671299113028),(438,1026932878649892996),(441,564564738362135384879714967593),(447,14647097636781151133702),(449,31133566403653505653219348),(455,564561109960881122918252380185),(456,623990693146725068796143673369),(457,1035941177416278150),(458,1035945575865442438),(470,16711868617),(472,1121522216464916676),(473,12013912236),(476,11363757328497979400217),(480,15053020595190753755202),(483,138553297895580),(487,29319587400947447055491097),(490,1121517267924459716),(494,125907840344240),(496,15436906723),(499,11363649242107862130708),(505,1135044009858662472),(508,136902620020800),(509,567043036956522767729437548684),(511,13023838211936069525533),(512,1787965338030383108),(514,117656133484609),(517,122060287959187),(525,1139534965237276850),(542,71335183677961896652873934),(546,136347831435329),(549,118211795869897),(550,139103590449316),(555,9297843628468399939605),(557,1116958684795822145),(560,15973703895),(561,93394131737687874129592340),(562,125909249663177),(563,120411020517574),(565,136903559970902),(583,89464237222577361335427080),(584,12986944727088527310875),(585,126034354072502719557697556),(587,16980222109),(638,13134568226422474448964),(672,14610298719827592028177),(704,11363487112520941248532),(712,1639370194458083372),(713,1639378441399271468),(738,1062977070912110768),(761,136904768676041),(798,1751936540138848260),(801,1787965337157812228),(802,1873515038850056200),(803,1751958533056086060),(804,1823994134176776196),(806,1842008532686258180),(810,3514653),(811,3547445),(820,3514641),(823,1004420927289032734),(827,262470492037476332793191841836),(831,3514649),(832,3547417),(834,3416349),(837,3547421),(851,3481897),(853,3547433),(863,12953313425),(866,14942340130748496445506),(867,93091014645392451370721300),(870,3449141),(873,2150190453584585897409895756611588),(891,15503966398),(895,3481929),(896,3514697),(899,881506399244266231986032812052),(900,14610298737421724516418),(906,1581234),(910,3514711),(916,89464348029142593159110694),(920,990910129817288852),(926,118211795820679),(932,3514721),(959,118761685926047),(969,51177427936563469212387987540404125700),(971,1117012568181407864),(973,3416445),(975,1531274456545517588),(1015,139104060350621),(1095,16711868629),(1096,1581222),(1099,1135012665455452224),(1102,1116972980930379896),(1111,1121517267924459668),(1144,8523368657784785150088),(1146,1035941177416278183),(1148,12618036868861838114889),(1149,12618036870511105556559),(1151,3416421),(1153,972895731106570441),(1154,3383639),(1162,977347095474798616),(1163,2072796),(1164,16980418780),(1173,3416405),(1178,2793757),(1181,2072812),(1182,972895730502197383),(1186,7969952819276588228756),(1191,972895731106521223),(1196,3416373),(1202,16980287645),(1205,3514709),(1206,9297843613625530097688),(1209,2072781),(1210,3383655),(1212,12953469087),(1213,703187724824897537175839735820),(1237,12544240884268099321929),(1245,11363577184513824161817),(1251,257506036793989633953746812936),(1252,138551283908638),(1254,1022438075987951764),(1265,89464237222577360865640473),(1269,120960507150420),(1272,2040037),(1275,2040039),(1276,16980287693),(1282,11363649245956354228265),(1284,14905446628855839596585),(1285,1607802660835196936),(1287,3481957),(1295,32038895664264827462058000),(1298,1117012568382709880),(1304,9298185943824139460677),(1310,1139547059462455416),(1312,983009019136208714960300400665),(1317,99135754568056224505602065),(1319,262470492369526738817313349636),(1322,37480722203628425615786028),(1327,122060220833993),(1331,138551350992993),(1337,127007083511974),(1339,16980304079),(1342,10330559509787811454981),(1344,906280311455140562511805857838),(1348,136904097587413),(1353,9335047910074916995096),(1355,122060220833990),(1357,130873230537729528819908616),(1358,9335169515514481582200),(1361,1135017063770292289),(1365,127008761258182),(1367,16711868569),(1368,1728702),(1369,1581216),(1375,2072805),(1379,119687567288493311217205314),(1380,2072769),(1382,2040009),(1383,12953313437),(1385,12544240884268099248148),(1388,1121513969188143256),(1389,16711753881),(1401,13893091487),(1403,139104999874717),(1404,2072669),(1407,16711852185),(1408,14899863742),(1410,13208945174268498165830),(1415,138003609223383),(1423,1360019),(1427,107598235323386772274356229),(1428,2150190453584401461496005454520324),(1440,89464348029149190027550728),(1443,1842020080779730948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x29dc4b980e10025 0x10e004821f0032 0x16742cd81ad0081 0x29dc05589168123) (w 0x24ec0bf8090813b 0x64021809d122e 0x18dc004821f14ee 0x38c53340198176)) (q (w 0x1cc200cc0bb0032 0x482021c2d7098e 0x177c18686290b4e 0x24618582c50e2a) (w 0x172a006c0330019 0xce07e859901ea 0x27646183910fc5 0x54009800f0051))) (q (q (w 0x10c41488a4e801f 0x1a009c8f90bae 0x4d2003c06d00ea 0x231200ac03901f2) (w 0x2c3c31540398002 0x25400a807080db 0x2dc24b800e802b 0x694007407594ee)) (q (w 0x102033c47900ce 0x3c31184e90b3a 0x1f8c24b8a771526 0x1fc14f80148147) (w 0xe601c87d6802b 0x29dc4b98461001d 0xb1c12f81208157 0x2b62f283210c5e)))) (q (q (q (w 0x2de337817d0f95 0x17602e80ad08d9 0x4e03280f70025 0xc2c0488ab1129d) (w 0x2b647a846e8123 0xe4c0b780110271 0x8742378acf009e 0x1bdc0a6860701be)) (q (w 0x46185862d0b56 0x2da05dc0ff0b89 0x2c7c00340b78326 0x1e07f81170216) (w 0x1e5a065caf90371 0x240c09b82d3128a 0x37621984710e7a 0x15c070c3750e11))) (q (q (w 0x1bf4081811b073a 0x1bc06540578cf6 0x6f4057825681cf 0x17740568276815f) (w 0x27dc18d8af30c56 0x18d403a88f6815b 0x23b207cc7ff01e3 0x27dc31a84a5122e)) (q (w 0x223c4f540ff8196 0x43e31a80cb094a 0x7fa056c4f10159 0xdd436286771412) (w 0xb7c2c084ff0742 0x19f44ac86a70dfe 0x1544032811b0cf6 0x159c0c985ed07e6))))) (q (q (q (q (w 0x23cc22b88e70fc6 0x12bc2538af9113e 0xe0c2eb8224822f 0xa6a090c54b037a) (w 0x45c2878af9013a 0x48e18a8117887e 0x13fc1ce837f01c1 0x1d6c47f8701008a)) (q (w 0x28c445982570242 0x6f44798115035e 0x129c25788e70a96 0x45c57c812315b6) (w 0x18d406580ff021e 0x223c45b404581ce 0xd5c0fb40cb808a 0x1f5c2f88477114e))) (q (q (w 0x20c2f980ac81c3 0x42c0ed853081cf 0x18c1f8805307ea 0x1d8402b811b04e6) (w 0xb42a4834b0cf6 0x234c23b8507114e 0x203c06889f10bea 0x12a4070808301ce)) (q (w 0x223446b88dd096e 0x1f5c06389f711aa 0x2abc02280cb15f2 0x15e1ab88e4805b) (w 0xb6022802d11b5 0x1f4a022c89710dd 0xbbc0db406392da 0x95c0328a0a8107)))) (q (q (q (w 0xd6c436806f018f 0x30c16b800f10ea 0x2dc27484ed068a 0x11454483d5115e) (w 0x1164fb84a510ee 0x2de1ba837d05b5 0x18a022c0e30089 0xb457c8045111e)) (q (w 0x1140718872808b 0x155c1654045805a 0x21f2031c8b100ca 0xb601680cb81c6) (w 0x94c3de4045808a 0x114557802c81a3 0x462788010805b 0x11626384c1001d))) (q (q (w 0x112c09b84c7001d 0x28f206ec47101ba 0x18d447b80e194ee 0xcda07fc87d01cf) (w 0x2ec05883ed009e 0x1e5c2cd84230166 0x21453b81a50352 0x46c3de80530202)) (q (w 0x66447b867b00c2 0x3fc460848b0c6a 0xb43ff82e7019e 0x1f84071887d0326) (w 0x21f2027c8b111b6 0x38c02788db01e2 0x1a1c3668792809f 0xc9c0a5822304d2)))))) (q (q (q (q (q (w 0x13540b381610082 0x33c08d803d05ce 0x9c49a814e8083 0x1042818413013e) (w 0x21440c810300d2 0x19ec08d803d0036 0x23041ff81990dca 0x33c31a88f701c2)) (q (w 0x226c477802d05ce 0x3e41cb887d0326 0x21f446d87e1009e 0x1e7c1f3402781c6) (w 0xdb201ec9591256 0x188c3988af7001a 0x3624b84c91232 0x35c10a83650f79))) (q (q (w 0x175c100844c8083 0xf3c22488e5068a 0xb407088c106ae 0x46c33d892b12b2) (w 0x13e067818900ca 0x3bc29983770c79 0x4ac2a88b290ed2 0xf7c40c88eb0b22)) (q (w 0x23942198011028a 0x6f40dd88c10c32 0x53c2e885d50526 0x54c1dc81990296) (w 0x28402788f705e2 0x1a144ac879b12ea 0x19408d867b0cf2 0x226c477802d1162)))) (q (q (q (w 0x18e2008c0cf0312 0x1afc40c8a410f4a 0xf433d82150f7a 0x384460812f11ca) (w 0x62444d802d0c16 0x1ffc43e8011019e 0x13e3f088db004e 0x1bd412b83d106a9)) (q (w 0x297c32688eb04de 0x52c21280b911e2 0x15450786550f7a 0x1b3c368805300be) (w 0x6f41dc818b00b6 0x10fc002847111ca 0xe5c067889b005a 0x9bc053400585e2))) (q (q (w 0x15a41ee85cb00a7 0x53c05e808680c3 0x19544b5858f0b1a 0x6f41dc86d108c6) (w 0x1094145806111ca 0x85408d87bd00aa 0x23040cc867b14fa 0x13c47b82f1000a)) (q (w 0x226c016887d0022 0x33c46d8189004e 0xc7a002c7e10ffe 0x19540a5812902be) (w 0x2afc47286c70da2 0x21440c81030c92 0x19ec53e811b00aa 0x38446081990dca))))) (q (q (q (q (w 0x14173863511ee 0x9c44d88ef005a 0x1ffc06788db0312 0x5f403140058fc2) (w 0x246440c80c311ca 0x1f84567800d0992 0x21f4002802711b6 0x16e42638142801b)) (q (w 0x16ac16b843d001e 0x53431685db0c0e 0x9c06f85990616 0x105c0684011800a) (w 0x131c2cb8367081e 0x4426a826f0a06 0x20640be88b1005a 0x236c3f08005159e))) (q (q (w 0x1c1a008c6810e9a 0x6f42ab818b0c26 0x256447f801111ca 0x22c4032811b0cf6) (w 0x2b3c40c817d004e 0x4646d87e1000a 0x9da027c4ed1601 0xc2c54b814d11ea)) (q (w 0x9bc274804280ab 0xc2c0a2804f00aa 0x5942814043800a 0x1aa433487490152) (w 0x2da027c417091e 0xe84281834909b2 0x1bfc3a481471496 0x83c36786d10d4e)))) (q (q (q (w 0x19420b804f0a82 0x155c0de80c502fa 0x13e0698401020e 0xc2c027832f0f79) (w 0x44061804311ca 0x3447b8acf1032 0x9c44d88ef005a 0x1f8446d88b1000a)) (q (w 0x1354119400d90fa 0x1d34185806d065e 0x20640be82a10d02 0x230424580d7159e) (w 0x14016887d001a 0x1f8401388b111b6 0x230448c8056801b 0x23dc53b80e1153a))) (q (q (w 0x1f84458800d0c6a 0x36002802711b6 0x6d40d080530a45 0x113c2eb83451376) (w 0xb44ac892b0892 0x182008c56901ae 0x8543de84250516 0x4606b80110cf6)) (q (w 0x239401e867b0081 0x37446080d70022 0x236c3f0802d10fa 0x3c40068005004e) (w 0x162002c8db000a 0x177402e400d89da 0x11e4278831b0efe 0x9e55f88f68023))))))) (q (q (q (q (q (q (w 0x25201ec30711c9 0x32a020c125011e 0x109a021c8db01ce 0x46403883e300f6) (w 0x3d407e89190066 0x2954208836a8067 0x53c27e812b07be 0x1a2c37f8a0f0296)) (q (w 0xd2c2a487250e42 0x206401988e515a6 0x226c3058a77010a 0x25411188db1162) (w 0x63447582e70372 0x236c02188c101b6 0xb400287ff0196 0x23ac08f82428067))) (q (q (w 0x32c17388b10066 0x1ffc02188c101b6 0xce06588db0372 0x1e01980070009) (w 0x230411780db0079 0xcc45887ff01c2 0x32c46d81b9000e 0x3b403c8014800f)) (q (w 0x24443e8005000e 0x14003847910fa 0x107c1af889c802b 0x13c449e80670816) (w 0xce03f80ed08f2 0x69412e80410f2d 0x1fc019810b001a 0x1c23c839701da)))) (q (q (q (w 0xce00a831d000a 0x1b4c32382650e51 0x164c09481270ed2 0x5740a5814f0462) (w 0xd4c3538a0f0caa 0x1b1c05786cf0da2 0x2afc47281bd0a96 0xb9c477889b0c16)) (q (w 0x23040dc80db07a2 0x69440c879701ce 0x6340198011001a 0x1ffc01688eb002a) (w 0x140038479072e 0x2894017400d91b6 0x2aac53984670bc2 0x11e40068561071a))) (q (q (w 0x21f2003c005000e 0x1600380050226 0x236c00280f1000d 0x61c0cc8644800b) (w 0x12003c0d705ce 0x33c164400d80de 0x278a008c2af0ff6 0x89c33e8b290d4e)) (q (w 0x271c08d82c9069e 0x1940de80c70316 0x234c1ab88b6802b 0xce4478372805f) (w 0x22e4406817d0029 0xca01ec551110a 0x1400680e313e2 0xce31a88ec801b))))) (q (q (q (q (w 0x22ea020c317029d 0x10201ec8a3007a 0x290436886610caa 0x202c2a580210d8e) (w 0x19ec44088ab1152 0x6c0cc805f00ca 0xf41c782e7000e 0x2b403a81630076)) (q (w 0x223c0c989f708be 0x1400689f100de 0x18d404e4007805a 0x1bc4f880071546) (w 0x1e002800d111e 0x27c4037802f114d 0x1e002888f000e 0xbe200dc6350fc5))) (q (q (w 0x25ac05189ab05d2 0x5b43ae875b0cae 0x27c43ec830704d6 0x1f444fb87db00de) (w 0x34003888f0fa6 0x141d68005005a 0x72002c005155e 0x25ea003c4170322)) (q (w 0x17c0ae80cd006a 0x16c507867f0caa 0xbc436786d10316 0x62408280cf0772) (w 0x12441e0400d837a 0x53c09d83df0296 0xc00682f101ca 0x1d1c34584b10312)))) (q (q (q (w 0x20c34082151256 0x35c04b87250cae 0x36438d890511f6 0x116c06540038856) (w 0x3646d8005119e 0x21d2010c1bb00b5 0x21ba016c7d90102 0x1f52017c7d30102)) (q (w 0x204436403582ae 0x4fc3e9403b8fa2 0x10600281a2807b 0x3c16b89cd0761) (w 0x10e130831b15e6 0x1423584050081 0x1bc0064041801a 0x34002802a809f))) (q (q (w 0x21b413c886e80a7 0x22c48b405581e6 0x7940064057802e 0x1c0438e801280b3) (w 0x15443b387650cae 0x3c16b83b08027 0x25e4147801080b7 0x4540848813159e)) (q (w 0x27c446f804f0082 0x1fba008c00d13ee 0x4443b405d8b2a 0x1bd2008c00d13ee) (w 0x19f437f8359168e 0x62400a80210236 0xde42a88065019e 0x1864f8821880bf)))))) (q (q (q (q (q (w 0x201c43f80570fd9 0x1c01f806080af 0x341bc855100ca 0x10402781090616) (w 0x21d456488e6807f 0x1544006801513e2 0x2acc02b4061809e 0x15a031c1710312)) (q (w 0x18c03080cf01c6 0x15e02080110212 0xeca030c3fb001d 0x76c1a282c70126) (w 0x18443a80c1015e 0x114211808d0136 0xc6c57980b5001e 0x201c3d787ed04c2))) (q (q (w 0x15440328007007e 0x104027810906f2 0x1864f880c8807f 0xc6c57980450085) (w 0x18440387ed10ea 0x9b42d1816880c7 0x3c1e88ac70026 0x201c130831b15e6)) (q (w 0x76c0f086431122 0x34c06280630182 0x19402f803f0186 0x140068397069a) (w 0x10402780110212 0x108c08e812c8027 0xa400780990222 0xc6c57980b50ace)))) (q (q (q (w 0x1ebc07d80eb04c2 0x18c40387ed10ea 0xa6027800d00c2 0x256447f81c30da5) (w 0x287c24786a5020a 0x1c01480c103be 0x4241bc855100ca 0x1e020804f0022)) (q (w 0x31403186d30181 0xbbc00380c301a6 0x15c00982f105c6 0x341cb834d00ca) (w 0x13c0088109000a 0xc4418940078082 0x340088379000e 0x21a2003c04f0082))) (q (q (w 0x194023401181c6 0x7dc4398041009e 0x34008800703ca 0x842003c00d00aa) (w 0x10fc08a800d000a 0xea2009c0070023 0xa141ca812d00e6 0xf7403581a106ba)) (q (w 0xc6c5798261001e 0x15cc02789f7000a 0x132014c425001a 0x152c28383e7164e) (w 0x43401485a310ea 0x1ebc2128109100e 0x25d450782150106 0x1c6c39086810cae))))) (q (q (q (q (w 0xc06c87ed0e4a 0x1c06b8097009e 0x21b42b98869003e 0x27dc00980f310ee) (w 0x3cc4398041001a 0xca001c00d0026 0x2bcc130800f13f2 0x344fb80030636)) (q (w 0x344fb804105da 0x1e00689f71176 0x2382009c2e700bd 0x4c47981b50096) (w 0x1940018635033e 0x34020804f000e 0x246400b82d08027 0x24a00bc7e51002))) (q (q (w 0x3ec00e812d081e 0x3c02181110186 0x98457982d7008a 0x5c02e881b1392) (w 0x3402780650ace 0x239c4b287f8802f 0x4240c98013002e 0x1c2a883790c6a)) (q (w 0xd34020804f0006 0x4e1cb800d000a 0x195c5a08b291409 0x3dc54040178d56) (w 0x29400b87030ece 0x34c32686490ef6 0x5408281df03c2 0x4c28380c10622)))) (q (q (q (w 0x1544001819300ca 0x1040038379009e 0x14cc26a81328027 0x24144ba82d90a5a) (w 0x2024180831b0df6 0x42400983350676 0x104003855106f2 0x4e02c8007809e)) (q (w 0x168c2968a9b0ecd 0x14140888629036a 0x16c00785db0bc6 0x203c18d826115e6) (w 0xde42a888d30ace 0x10402780650026 0x104084800d000e 0x18a200ac007116e))) (q (q (w 0x5c13b8767160a 0xc4428385510042 0x19406081db06f2 0x30c0ac401785d2) (w 0x741928088803b 0x1edc3fb808d008a 0xba400b8171031e 0x2bcc00789f911ba)) (q (w 0x141a6831b04c2 0x4c00a827b072e 0x13c0018065000e 0x1c05f800d0082) (w 0x44003888d0082 0x3c4fc8aa2800f 0xc18d826115e6 0x544003800d04f2)))))))) (q (q (q (q (q (w 0x104003811504f2 0x9640984011801a 0x11942cb82350bb6 0x13c01483dd0342) (w 0x3c20f8003063a 0x4e130831b15e6 0x14c00ac635056d 0x4600180050022)) (q (w 0x44006800705ed 0x229a008c011116e 0x10404b8635000e 0xfba003c0110006) (w 0xf1c11a812d0062 0x4c1ee81a106ba 0x223402888d30b2e 0x1c20f88d511ae))) (q (q (w 0xc6c1308af3001e 0x35421f804f13ee 0x25c31a82e901ae 0x3400880030082) (w 0x25c31a80be800f 0xc0208011000e 0xc07187ca8007 0x34001802f15fe)) (q (w 0xc029801a800f 0x46006800715fe 0x1c008802b0029 0x1f2a003c005001a) (w 0x1c01c401195fe 0x2a003c0050006 0x135c26d89750dfe 0x26ac0d9871b0e42)))) (q (q (q (w 0x4f401683790a92 0x25c258842b035e 0x25c00689f10c6a 0x1c0028003006a) (w 0x2e00280030072 0x1f2a009c6350071 0x3400580f300ee 0x140018035000e)) (q (w 0x5600280030072 0xc0058adb0075 0x431a8015001a 0xc01a8007012e) (w 0x600c8015000a 0x1112001c01910f9 0x25c23540058032 0x2e00c88c0800f))) (q (q (w 0xa5a006c0010571 0x416a40158002 0x6e0008022802f 0xda00ec00102a9) (w 0x40a0401f8002 0x8e000807c8043 0x5aa014c0010091 0x6446d40018002)) (q (w 0x111400c80268057 0x5a013c9f10032 0x840014017836a 0x7a010c9f1004e) (w 0x2bfc3e840278c6a 0x640708034805b 0x106a017c01f0012 0x29dc4b9800f002a))))) (q (q (q (q (w 0x23dc29283e1001f 0x2400c8021119e 0xac31a801911ee 0xac05581b88063) (w 0x233c01888eb0b4e 0x236c00c845b0032 0x32a018c06f0032 0xc603780310032)) (q (w 0xb601782790059 0x2c3e98adb1145 0xb40028002805f 0x17c2001c0e3005e) (w 0xe00185e9122a 0x23da002c27911b5 0x6431a8279045a 0xbe13c80ca805b))) (q (q (w 0x64017802d0009 0xc4004801a800b 0xc1fc8aa30042 0x1400c88b1114e) (w 0xc0a4800a8007 0x1f840b980268007 0x600c80010fae 0x6c31a81090045)) (q (w 0x92002c0210062 0x1446d880f111e 0x1418d801c800b 0x42000c0010032) (w 0x400c80cb0e2a 0x223c43e4005802a 0x54074400981c6 0x1400c80090346)))) (q (q (q (w 0x117c00d40018002 0x2c45b803d069a 0x8400183970002 0x6c01540038062) (w 0xf82002c0310042 0x7c00780ab0b4e 0x21f446780050c6a 0x116c010801911b6)) (q (w 0x1600c88db10fa 0x124a004c0270fad 0x19408d867b002e 0x2400d88d3114e) (w 0x5400680c30052 0x151401080310006 0xeb40078aaf0bde 0x117c00289f707c2))) (q (q (w 0x2abc3e540098042 0x21cc002845f0036 0x2601880210012 0x1a005cacd0009) (w 0xc00280090026 0x3408a8ad8801b 0x400580050012 0x9c4566886c8003)) (q (w 0x21d4003860b112e 0x21c400289f710ee 0xc400180010012 0xe30042) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h58 h59 h64 h81 h91 h92 h94 h112 h120 h122 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3959,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1015 u28 28),(R u37 Z1973 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z188,Z4079,Z188,Z188⟩,Z1222,Z2265,Z3439⟩,⟨Z506,(R (R Z1579 u27 27) u63 63),(R u64 Z2451 64),Z3658⟩,⟨Z786,Z1785,(R u37 (R u21 Z2720 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2050,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z372,Z4100,Z372,Z372⟩,Z1288,(R u101 Z2322 101),Z3506⟩,⟨(R (R Z614 u75 75) u92 92),(R u64 Z1621 64),(R Z2592 u122 122),Z3712⟩,⟨Z811,(R Z1843 u44 44),Z2797,Z3879⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4023,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1129,Z2124,Z3319⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2362,Z3546⟩,⟨Z678,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3756⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2906 120) u128 128),Z3918⟩⟩,⟨⟨⟨Z159,Z4043,Z159,Z159⟩,(R u85 Z1170 85),(R u11 Z2188 11),Z3375⟩,⟨⟨Z481,Z4142,Z481,Z481⟩,Z1503,Z2395,Z3612⟩,⟨(R u11 Z737 11),Z1752,(R u120 Z2679 120),Z3786⟩,⟨Z946,(R u101 Z1932 101),(R u121 Z2942 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z272 u5 5),Z4083,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1227 120),(R Z2272 u112 112),Z3456⟩,⟨(R u11 Z519 11),(R u91 Z1585 91),Z2511,Z3665⟩,⟨Z790,Z1797,(R u101 (R u85 Z2746 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),Z2064,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z378,Z4106,Z378,Z378⟩,(R Z1309 u28 28),Z2335,Z3514⟩,⟨Z621,(R (R Z1653 u92 92) u94 94),Z2610,Z3722⟩,⟨(R Z826 u112 112),Z1867,(R u120 Z2839 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3325⟩,⟨⟨Z466,Z4126,Z466,Z466⟩,(R u21 Z1452 21),Z2374,Z3563⟩,⟨Z693,Z1724,Z2650,Z3762⟩,⟨Z921,(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128),Z3923⟩⟩,⟨⟨⟨Z164,Z4065,Z164,Z164⟩,Z1190,(R (R Z2219 u75 75) u123 123),Z3397⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,Z1513,(R u127 Z2420 127),Z3620⟩,⟨Z748,Z1758,(R u120 Z2685 120),Z3810⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),Z3052,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),Z2016,Z3168⟩,⟨⟨Z292,Z4087,Z292,Z292⟩,(R u57 Z1242 57),(R u37 Z2285 37),Z3471⟩,⟨(R (R u11 Z533 11) u27 27),(R u91 Z1591 91),Z2547,Z3689⟩,⟨Z795,Z1801,(R Z2776 u56 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1086 21),(R u57 Z2076 57),(R u64 Z3276 64)⟩,⟨⟨Z404,Z4111,Z404,Z404⟩,(R Z1313 u58 58),Z2341,Z3521⟩,⟨Z645,(R (R Z1657 u92 92) u128 128),Z2617,Z3743⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R u127 Z2850 127),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),Z2147,Z3331⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R u21 Z1464 21),(R Z2379 u112 112),Z3569⟩,⟨Z710,Z1729,Z2657,Z3773⟩,⟨Z927,Z1905,(R u57 Z2925 57),Z3928⟩⟩,⟨⟨⟨Z177,Z4069,Z177,Z177⟩,(R Z1206 u56 56),Z2251,Z3424⟩,⟨⟨Z498,Z4157,Z498,Z498⟩,Z1519,(R u127 Z2427 127),Z3637⟩,⟨Z777,Z1765,Z2689,Z3817⟩,⟨(R Z985 u81 81),(R u37 Z1959 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),(R Z2034 u56 56),(R Z3183 u58 58)⟩,⟨⟨Z331,Z4091,Z331,Z331⟩,(R u121 Z1268 121),Z2299,Z3500⟩,⟨(R u11 Z567 11),(R u127 (R u91 Z1597 91) 127),(R Z2567 u58 58),Z3696⟩,⟨Z803,Z1819,(R u120 Z2792 120),Z3872⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4116,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2347,Z3528⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1677 1) 37),Z2639,Z3750⟩,⟨Z896,(R u37 Z1878 37),(R u120 Z2891 120),Z3910⟩⟩,⟨⟨⟨Z151,Z4039,Z151,Z151⟩,(R u85 Z1157 85),(R Z2167 u122 122),Z3341⟩,⟨⟨Z477,(R Z4136 u112 112),Z477,Z477⟩,(R u85 Z1488 85),Z2386,Z3603⟩,⟨(R Z723 u94 94),Z1737,Z2667,Z3780⟩,⟨(R Z932 u81 81),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3932⟩⟩,⟨⟨⟨Z183,Z4073,Z183,Z183⟩,(R u120 Z1218 120),Z2258,Z3432⟩,⟨Z502,Z1561,Z2439,Z3651⟩,⟨Z782,Z1773,Z2693,Z3823⟩,⟨Z1001,(R u37 Z1969 37),(R u57 Z3111 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1018,(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z261,Z4080,Z261,Z261⟩,(R u120 Z1223 120),Z2269,Z3445⟩,⟨(R u11 Z513 11),(R u91 Z1580 91),(R Z2457 u44 44),Z3660⟩,⟨Z787,Z1787,(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,(R u120 Z2053 120),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z375,Z4103,Z375,Z375⟩,Z1294,Z2325,Z3508⟩,⟨(R (R Z615 u75 75) u92 92),(R u64 Z1622 64),(R Z2593 u122 122),Z3713⟩,⟨Z815,(R Z1844 u44 44),Z2806,Z3881⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4024,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1130 21),Z2135,Z3321⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2365,Z3547⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3757⟩,⟨Z903,(R u101 Z1889 101),(R (R u120 Z2907 120) u128 128),Z3919⟩⟩,⟨⟨⟨Z160,Z4044,Z160,Z160⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3380⟩,⟨⟨Z484,Z4143,Z484,Z484⟩,Z1507,Z2400,Z3613⟩,⟨(R u11 Z741 11),Z1753,(R u120 Z2680 120),Z3789⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),(R u121 Z2943 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u101 Z1997 101),Z3158⟩,⟨⟨Z287,Z4084,Z287,Z287⟩,(R u120 Z1228 120),(R Z2275 u112 112),Z3458⟩,⟨(R u11 Z521 11),(R u127 (R u91 Z1586 91) 127),(R u121 Z2516 121),Z3666⟩,⟨Z792,Z1798,Z2753,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3999 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u57 Z2067 57),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z401,Z4107,Z401,Z401⟩,(R (R Z1310 u28 28) u58 58),Z2336,Z3515⟩,⟨Z622,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2613,Z3733⟩,⟨(R Z827 u112 112),Z1868,(R u127 (R u120 Z2840 120) 127),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),Z3326⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,(R u21 Z1456 21),Z2375,Z3564⟩,⟨Z694,Z1726,Z2651,Z3763⟩,⟨Z922,(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128),Z3925⟩⟩,⟨⟨⟨Z174,Z4066,Z174,Z174⟩,Z1193,(R (R Z2220 u75 75) u123 123),Z3399⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,Z1514,(R u127 Z2424 127),Z3632⟩,⟨(R Z772 u75 75),Z1760,(R u120 Z2686 120),Z3811⟩,⟨(R u91 Z971 91),(R u101 Z1939 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1049 21),Z2020,(R u64 Z3173 64)⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3488⟩,⟨(R (R u11 Z538 11) u27 27),(R u127 (R u91 Z1592 91) 127),(R Z2562 u58 58),Z3690⟩,⟨Z796,Z1814,(R Z2777 u56 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,(R u121 Z2093 121),(R u64 Z3277 64)⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,(R (R Z1314 u28 28) u58 58),Z2342,Z3522⟩,⟨Z647,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2618 u59 59),Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1874 37),(R u120 Z2886 120),Z3907⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u21 Z1145 21),Z2156,Z3333⟩,⟨⟨Z473,(R Z4133 u112 112),Z473,Z473⟩,(R u21 Z1467 21),(R Z2381 u112 112),Z3570⟩,⟨(R Z718 u94 94),Z1732,Z2661,Z3774⟩,⟨Z928,(R u37 Z1906 37),(R u57 Z2926 57),Z3929⟩⟩,⟨⟨⟨Z180,(R Z4070 u112 112),Z180,Z180⟩,Z1213,Z2252,Z3425⟩,⟨⟨Z499,Z4158,Z499,Z499⟩,Z1524,(R u127 Z2428 127),Z3639⟩,⟨Z779,Z1770,(R u120 Z2690 120),Z3818⟩,⟨Z989,(R u37 Z1960 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1060 85),(R Z2035 u56 56),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3501⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 (R u91 Z1598 91) 127),(R Z2588 u122 122),Z3707⟩,⟨Z805,Z1822,(R u120 Z2793 120),Z3874⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4117,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R (R Z1338 u92 92) u122 122),Z2348,Z3534⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3752⟩,⟨Z897,(R u37 Z1879 37),(R u120 Z2892 120),Z3911⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,(R u85 Z1166 85),(R Z2168 u122 122),Z3351⟩,⟨⟨Z478,(R Z4138 u112 112),Z478,Z478⟩,(R u85 Z1493 85),Z2387,Z3604⟩,⟨Z724,Z1749,(R u120 Z2674 120),Z3782⟩,⟨Z936,(R u37 Z1912 37),(R u121 Z2939 121),Z3933⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,Z1219,Z2259,Z3433⟩,⟨Z503,(R (R Z1575 u27 27) u63 63),(R u64 Z2443 64),Z3652⟩,⟨Z783,Z1774,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨(R Z1011 u28 28),(R u37 Z1970 37),(R u57 Z3112 57),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3964,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1027,(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z262,Z4081,Z262,Z262⟩,(R u120 Z1224 120),(R Z2270 u112 112),Z3452⟩,⟨(R u11 Z516 11),(R u127 Z1583 127),Z2488,Z3661⟩,⟨Z788,Z1788,(R u101 (R u85 Z2742 85) 101),Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3993,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u120 Z2056 120),(R u127 Z3253 127)⟩,⟨⟨Z376,Z4104,Z376,Z376⟩,Z1296,Z2329,Z3509⟩,⟨(R (R Z616 u75 75) u92 92),(R u64 Z1626 64),Z2594,Z3715⟩,⟨Z817,Z1849,(R (R Z2830 u56 56) u63 63),Z3889⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4025 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),Z3322⟩,⟨⟨Z462,(R Z4124 u112 112),Z462,Z462⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2372,Z3559⟩,⟨Z687,Z1712,Z2647,Z3758⟩,⟨Z908,(R u101 Z1890 101),(R u120 Z2908 120),Z3920⟩⟩,⟨⟨⟨Z161,Z4047,Z161,Z161⟩,Z1187,Z2197,Z3385⟩,⟨⟨Z488,Z4145,Z488,Z488⟩,Z1511,(R Z2406 u63 63),Z3615⟩,⟨(R u11 Z742 11),Z1754,Z2682,Z3791⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),(R u121 Z2944 121),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u101 Z1998 101),(R u64 Z3161 64)⟩,⟨⟨Z288,(R Z4085 u112 112),Z288,Z288⟩,Z1229,(R u37 Z2278 37),Z3467⟩,⟨(R u11 Z525 11),(R u127 Z1588 127),(R Z2537 u81 81),Z3668⟩,⟨Z793,Z1799,Z2770,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1082 21),(R u57 Z2070 57),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z402,Z4108,Z402,Z402⟩,(R (R Z1311 u28 28) u58 58),Z2339,Z3517⟩,⟨Z625,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2615 u59 59),Z3735⟩,⟨(R u21 (R u1 Z836 1) 21),Z1869,(R u127 (R u120 Z2841 120) 127),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),(R Z2142 u58 58),Z3327⟩,⟨⟨Z470,Z4128,Z470,Z470⟩,(R u21 Z1458 21),(R Z2377 u112 112),Z3566⟩,⟨Z695,Z1727,Z2655,Z3764⟩,⟨Z924,(R u101 Z1898 101),(R u57 Z2923 57),Z3926⟩⟩,⟨⟨⟨Z175,Z4067,Z175,Z175⟩,Z1194,(R (R Z2221 u75 75) u123 123),Z3412⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,Z1517,(R u127 Z2425 127),Z3633⟩,⟨(R Z775 u75 75),Z1761,Z2687,Z3813⟩,⟨(R u91 Z980 91),(R u101 Z1940 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),Z2022,(R u64 Z3174 64)⟩,⟨⟨Z308,Z4089,Z308,Z308⟩,(R Z1256 u27 27),(R u37 Z2290 37),Z3495⟩,⟨Z565,(R u127 Z1595 127),(R Z2563 u58 58),Z3691⟩,⟨Z797,Z1817,(R u120 Z2790 120),Z3869⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u121 Z2096 121),(R u64 Z3280 64)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4114,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1322,Z2345,Z3524⟩,⟨Z648,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3747⟩,⟨Z883,(R u37 Z1875 37),(R u120 Z2888 120),Z3908⟩⟩,⟨⟨⟨Z149,Z4037,Z149,Z149⟩,Z1154,(R Z2164 u122 122),Z3337⟩,⟨⟨Z474,(R Z4134 u112 112),Z474,Z474⟩,(R u85 Z1484 85),Z2382,Z3598⟩,⟨(R Z720 u94 94),Z1734,Z2662,Z3775⟩,⟨Z929,(R u37 Z1908 37),(R u57 Z2927 57),Z3930⟩⟩,⟨⟨⟨Z181,Z4071,Z181,Z181⟩,(R u120 Z1215 120),Z2253,Z3427⟩,⟨⟨Z500,Z4159,Z500,Z500⟩,Z1553,(R Z2430 u112 112),Z3641⟩,⟨Z780,Z1771,(R u120 Z2691 120),Z3820⟩,⟨Z990,(R u37 Z1961 37),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u120 Z2043 120),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4098,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),Z3503⟩,⟨Z604,Z1606,(R Z2589 u122 122),Z3708⟩,⟨Z806,(R Z1839 u44 44),(R u120 Z2794 120),Z3875⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4021,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3317⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4118,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2353,Z3543⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3753⟩,⟨Z898,(R u37 Z1882 37),(R u120 Z2898 120),Z3915⟩⟩,⟨⟨⟨Z156,(R Z4041 u112 112),Z156,Z156⟩,(R u85 Z1167 85),(R Z2169 u122 122),Z3352⟩,⟨⟨Z479,(R Z4139 u112 112),Z479,Z479⟩,(R Z1496 u94 94),Z2389,Z3608⟩,⟨(R u11 Z731 11),Z1750,Z2676,Z3783⟩,⟨Z942,(R u37 Z1913 37),(R u121 Z2940 121),Z3934⟩⟩,⟨⟨⟨Z185,Z4076,Z185,Z185⟩,Z1220,Z2263,Z3436⟩,⟨Z504,(R (R Z1576 u27 27) u63 63),(R u64 Z2445 64),Z3653⟩,⟨Z784,Z1775,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨(R Z1013 u28 28),(R u37 Z1971 37),(R u57 Z3124 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1036 u92 92),(R u101 Z1995 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z270 u5 5),Z4082,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1226 120),(R Z2271 u112 112),Z3454⟩,⟨(R u11 Z517 11),(R u91 Z1584 91),(R u57 Z2490 57),Z3663⟩,⟨Z789,Z1796,(R u101 (R u85 Z2745 85) 101),Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R Z2059 u112 112),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z377,(R Z4105 u112 112),Z377,Z377⟩,Z1305,Z2330,Z3512⟩,⟨Z619,(R Z1627 u28 28),Z2607,Z3716⟩,⟨Z820,Z1865,(R u127 (R u120 Z2837 120) 127),Z3892⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1132 21),(R Z2139 u44 44),Z3323⟩,⟨⟨Z463,Z4125,Z463,Z463⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2373,Z3560⟩,⟨Z689,Z1723,Z2649,Z3759⟩,⟨Z920,(R u101 Z1891 101),(R (R u120 Z2909 120) u128 128),Z3922⟩⟩,⟨⟨⟨Z163,Z4048,Z163,Z163⟩,Z1188,(R Z2217 u123 123),Z3390⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,Z1512,(R Z2408 u63 63),Z3619⟩,⟨(R u11 Z743 11),Z1755,(R u120 Z2684 120),Z3792⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3972 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),Z2011,Z3166⟩,⟨⟨Z289,(R Z4086 u112 112),Z289,Z289⟩,Z1235,(R u37 Z2284 37),Z3470⟩,⟨(R u11 Z530 11),(R u127 Z1589 127),Z2541,Z3670⟩,⟨Z794,Z1800,Z2771,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u57 Z2074 57),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z403,Z4109,Z403,Z403⟩,(R (R Z1312 u28 28) u58 58),Z2340,Z3519⟩,⟨(R Z643 u5 5),(R (R Z1656 u94 94) u128 128),(R Z2616 u59 59),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),Z1870,(R u127 Z2849 127),Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,(R u21 Z1462 21),(R Z2378 u112 112),Z3568⟩,⟨Z697,Z1728,Z2656,Z3765⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3927⟩⟩,⟨⟨⟨Z176,Z4068,Z176,Z176⟩,Z1199,(R (R Z2222 u75 75) u123 123),Z3417⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,Z1518,Z2426,Z3635⟩,⟨(R Z776 u75 75),Z1763,Z2688,Z3816⟩,⟨(R u91 Z982 91),Z1957,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3976,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1057 21),Z2029,Z3178⟩,⟨⟨(R Z323 u5 5),Z4090,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2291 37),Z3498⟩,⟨(R u11 Z566 11),(R u91 Z1596 91),(R Z2565 u58 58),Z3694⟩,⟨Z801,Z1818,(R u120 Z2791 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u121 Z2100 121),(R u64 Z3283 64)⟩,⟨⟨(R u1 Z414 1),(R Z4115 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2346,Z3525⟩,⟨Z651,(R u37 (R u1 Z1672 1) 37),Z2630,Z3749⟩,⟨Z894,(R u37 Z1876 37),(R u120 Z2889 120),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z150,Z4038,Z150,Z150⟩,(R u85 Z1156 85),(R Z2166 u122 122),Z3339⟩,⟨⟨Z475,(R Z4135 u112 112),Z475,Z475⟩,(R u85 Z1487 85),Z2383,Z3602⟩,⟨(R Z722 u94 94),Z1735,Z2663,Z3776⟩,⟨(R Z930 u81 81),(R u37 Z1910 37),(R u57 Z2928 57),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z182,Z4072,Z182,Z182⟩,(R u120 Z1217 120),Z2257,Z3428⟩,⟨⟨Z501,Z4165,Z501,Z501⟩,Z1556,(R u64 Z2438 64),Z3647⟩,⟨Z781,Z1772,(R u120 Z2692 120),Z3822⟩,⟨Z992,(R u37 Z1962 37),Z3105,(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u120 Z2049 120),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2311 101),Z3505⟩,⟨(R (R Z612 u75 75) u92 92),Z1620,(R Z2591 u122 122),Z3710⟩,⟨Z809,(R Z1842 u44 44),(R u120 Z2795 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1128 u94 94),Z2117,Z3318⟩,⟨⟨(R u65 Z440 65),Z4119,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2361,Z3545⟩,⟨Z677,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3754⟩,⟨Z899,(R u37 Z1885 37),(R u120 Z2901 120),Z3916⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,(R u85 Z1168 85),Z2170,Z3372⟩,⟨⟨Z480,Z4141,Z480,Z480⟩,Z1501,Z2391,Z3609⟩,⟨(R u11 Z736 11),Z1751,(R u120 Z2678 120),Z3784⟩,⟨Z943,(R u37 Z1915 37),(R u121 Z2941 121),Z3935⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,(R u120 Z1221 120),Z2264,Z3437⟩,⟨Z505,(R (R Z1578 u27 27) u63 63),(R u64 Z2449 64),Z3656⟩,⟨Z785,Z1782,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨(R Z1014 u28 28),(R u37 Z1972 37),(R Z3129 u63 63),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
