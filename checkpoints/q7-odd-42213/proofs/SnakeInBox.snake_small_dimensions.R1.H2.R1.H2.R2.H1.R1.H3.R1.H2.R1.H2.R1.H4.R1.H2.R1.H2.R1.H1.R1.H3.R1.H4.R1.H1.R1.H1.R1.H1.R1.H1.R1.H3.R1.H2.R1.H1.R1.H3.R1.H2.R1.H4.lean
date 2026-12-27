import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 13134550210374361710628) (lf 98965710602256)) (node (lf 82208726765350394861289480) (lf 1482805) (lf 1958095) (lf 12080144436)) (node (lf 7895918115861830975622) (lf 106115691372719) (lf 3211535) (lf 16643981419)) (node (lf 55528894308389) (lf 745551) (lf 3244363) (lf 55528894308389))) (node (node (lf 13221568645) (lf 3154436111) (lf 131407143297191) (lf 10201235480)) (node (lf 7748434236364146507923) (lf 1396149973036711974) (lf 203417839222834) (lf 12214689846)) (node (lf 10671579283) (lf 4362592317) (lf 3195173) (lf 10671579283)) (node (lf 1368103) (lf 16040714439) (lf 3211615) (lf 1368103))) (node (node (lf 11208417415) (lf 35737416622121) (lf 8121032745) (lf 117658348077086)) (node (lf 12147925125) (lf 16845873339) (lf 136905574121688) (lf 14362894422)) (node (lf 18144022437905) (lf 1728707) (lf 3309867) (lf 18144022437905)) (node (lf 127005875298439) (lf 1761367) (lf 3457383) (lf 127005875298439))) (node (node (lf 84122371432581) (lf 11879686289) (lf 1941739) (lf 16643981347)) (node (lf 100615582834835) (lf 106115557138605) (lf 1949886) (lf 16643981396)) (node (lf 1319065) (lf 118211393151111) (lf 3309885) (lf 1319065)) (node (lf 8560081976655523119240) (lf 8255168603) (lf 3449251) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 8707908163813707907236) (lf 9664364560)) (node (lf 7674638256168252850316) (lf 1387141674136125476) (lf 16040911023) (lf 125356405981236)) (node (lf 1261025489527685140) (lf 12953575599) (lf 3178773) (lf 16644014200)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 3342673) (lf 88255274414894044026257412))) (node (node (lf 13221666949) (lf 91277957943850287122137102) (lf 1071984270166769830) (lf 10201423896)) (node (lf 46732801122323) (lf 11437260579116744491030) (lf 2007219) (lf 13087801408)) (node (lf 846764701211852940) (lf 869299194305052832) (lf 3211559) (lf 846764701211852940)) (node (lf 56628540153895) (lf 1513254010252525584) (lf 3514795) (lf 56628540153895))) (node (node (lf 22541666164743) (lf 11215841098488869093392) (lf 16712016103) (lf 136350046027806)) (node (lf 30238650343447) (lf 1548349) (lf 2056315) (lf 15436636262)) (node (lf 1297071879269629968) (lf 6778691653) (lf 3309875) (lf 1297071879269629968)) (node (lf 1384489) (lf 188022327394326) (lf 3244397) (lf 1384489))) (node (node (lf 756688309476966532) (lf 1466419) (lf 1941613) (lf 105564391079976)) (node (lf 118208171548823) (lf 864795044787683500) (lf 3162371) (lf 14362173526)) (node (lf 106113677861009) (lf 1035941177349128326) (lf 3350935) (lf 106113677861009)) (node (lf 385069) (lf 1576312102422429726) (lf 3187075) (lf 385069)))) (node (node (node (lf 1597587) (lf 11611185293) (lf 1892455) (lf 86871619387416)) (node (lf 3422724115) (lf 846776247694688404) (lf 130857723298000) (lf 12080611380)) (node (lf 119307280507029) (lf 12819325087) (lf 3408153) (lf 119307280507029)) (node (lf 125906229469349) (lf 1695823) (lf 3473749) (lf 125906229469349))) (node (node (lf 2617434119) (lf 12819226791) (lf 7047274597) (lf 10603487262)) (node (lf 46732801122309) (lf 100617260679318) (lf 1859763) (lf 126456722931776)) (node (lf 52231030431771) (lf 106115624206496) (lf 3375401) (lf 52231030431771)) (node (lf 88858040197222780681601030) (lf 1712273) (lf 3342691) (lf 88858040197222780681601030))) (node (node (lf 1677795333) (lf 106114751783057) (lf 15638241449) (lf 12214255651)) (node (lf 47832447000599) (lf 35738221977645) (lf 13946297033705294348346) (lf 16644595832)) (node (lf 1319071) (lf 15302435010) (lf 3506485) (lf 1319071)) (node (lf 10920940888539839889416) (lf 972895731106496662) (lf 3342703) (lf 10920940888539839889416))) (node (node (lf 9961593105864873598982) (lf 3959873587) (lf 15906676909) (lf 117659019165736)) (node (lf 100615985488019) (lf 35738356211743) (lf 3252619) (lf 126459138850916)) (node (lf 303139) (lf 1477237857751449668) (lf 3522881) (lf 303139)) (node (lf 10994736881380318609442) (lf 1859683) (lf 3416479) (lf 10994736881380318609442)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 13208364209916567142438) (lf 100065759117336)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 129757943038128) (lf 12214501430)) (node (lf 972865490711134344) (lf 12819226783) (lf 3244315) (lf 972865490711134344)) (node (lf 125906229436549) (lf 7449862223) (lf 3408215) (lf 125906229436549))) (node (node (lf 10134560903) (lf 16040583343) (lf 7047274537) (lf 105563719991326)) (node (lf 12147925139) (lf 8254890043) (lf 16712114357) (lf 12885917760)) (node (lf 720663361889681550) (lf 581699) (lf 3522857) (lf 720663361889681550)) (node (lf 100616656707719) (lf 22817710100) (lf 3506533) (lf 100616656707719))) (node (node (lf 2751668233) (lf 97318390276241) (lf 893035) (lf 14362001443)) (node (lf 47832447049751) (lf 11658630518499585720364) (lf 1711436586065690684) (lf 15301640276)) (node (lf 10805829777) (lf 6912925767) (lf 3473719) (lf 10805829777)) (node (lf 128104447402149) (lf 14564384921) (lf 3539315) (lf 128104447402149))) (node (node (lf 113810124955783) (lf 12550840499) (lf 1648378493627121710) (lf 136350717116456)) (node (lf 118208171532423) (lf 11732412989545260630046) (lf 3350935) (lf 15301836900)) (node (lf 1351717) (lf 1477237857751433224) (lf 3457353) (lf 1351717)) (node (lf 128655344124076) (lf 1053968771944571074) (lf 83572547584016) (lf 128655344124076))))) (node (node (node (node (lf 155655) (lf 4094009381) (lf 13134568226422339960868) (lf 100065222246416)) (node (lf 82209907429028706310520840) (lf 33538661834773) (lf 1958063) (lf 13087703092)) (node (lf 1253401) (lf 106115691372703) (lf 3244303) (lf 16644923512)) (node (lf 55528088969221) (lf 745539) (lf 3293515) (lf 55528088969221))) (node (node (lf 11074117765) (lf 7449468967) (lf 1071984270166999238) (lf 117657945423896)) (node (lf 1220629) (lf 1396149973036711958) (lf 2056437) (lf 136351656640566)) (node (lf 12550660251) (lf 35738356162593) (lf 3227941) (lf 12550660251)) (node (lf 30239724216359) (lf 16040714383) (lf 3277151) (lf 30239724216359))) (node (node (lf 13355901063) (lf 35737416605737) (lf 15638257893) (lf 125354929586206)) (node (lf 1237015) (lf 12819325083) (lf 16712106216) (lf 15301640259)) (node (lf 35736342749209) (lf 1859779) (lf 3522863) (lf 35736342749209)) (node (lf 819750800968704134) (lf 52232641372183) (lf 3506535) (lf 819750800968704134))) (node (node (lf 92919001325701) (lf 12953460905) (lf 1958123) (lf 1015843)) (node (lf 118207768879251) (lf 12953559221) (lf 16779165886) (lf 1015892)) (node (lf 12953329809) (lf 127007486173319) (lf 3211583) (lf 12953329809)) (node (lf 1044928033423917192) (lf 6376087579) (lf 3473785) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 9003056068993060733092) (lf 117657408552976)) (node (lf 7674638256168252850312) (lf 1387141674136125460) (lf 16040960177) (lf 126455917625396)) (node (lf 1261021641035644936) (lf 12953575583) (lf 3293461) (lf 1261021641035644936)) (node (lf 99517413531813) (lf 1925327) (lf 3375445) (lf 99517413531813))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 1071983720075411622) (lf 15771828248)) (node (lf 29138736029701) (lf 105015642742935) (lf 2056419) (lf 12885590080)) (node (lf 1302559) (lf 106115624304816) (lf 3260711) (lf 1302559)) (node (lf 56627600613383) (lf 1712335) (lf 3162467) (lf 56627600613383))) (node (node (lf 1677795335) (lf 106114751783081) (lf 15638257833) (lf 10604216350)) (node (lf 47830836387863) (lf 35738222026805) (lf 8389615707) (lf 1925187)) (node (lf 10805829785) (lf 5704818693) (lf 3375413) (lf 10805829785)) (node (lf 22542605918217) (lf 119311441649815) (lf 3211631) (lf 22542605918217))) (node (node (lf 9731940485) (lf 3691421747) (lf 68726792429613) (lf 11274838056)) (node (lf 100615582834823) (lf 1564735) (lf 3187075) (lf 15772336214)) (node (lf 10805780625) (lf 1035945575395639430) (lf 3375425) (lf 10805780625)) (node (lf 483373) (lf 1777873) (lf 3219847) (lf 483373)))) (node (node (node (lf 106662426886276) (lf 15906218149) (lf 13208364209916567371846) (lf 10200834072)) (node (lf 1812127763) (lf 1098981675319574692) (lf 130857723297968) (lf 105565330604086)) (node (lf 119307280507017) (lf 105015642808479) (lf 3473689) (lf 119307280507017)) (node (lf 125905424130181) (lf 6376005711) (lf 3490133) (lf 125905424130181))) (node (node (lf 4764917767) (lf 11745419407) (lf 57731273498665) (lf 92369580261406)) (node (lf 10182836929063844724740) (lf 104465886920854) (lf 1728691) (lf 12885778496)) (node (lf 52231030431767) (lf 106115489988768) (lf 3408169) (lf 52231030431767)) (node (lf 88859811120685952352403462) (lf 14430134419) (lf 3375461) (lf 88859811120685952352403462))) (node (node (lf 22541666230281) (lf 12953460911) (lf 136904835899561) (lf 12885426211)) (node (lf 47832446984211) (lf 68723839311925) (lf 2056379) (lf 1015875)) (node (lf 88521357598865) (lf 13222035588) (lf 3522869) (lf 88521357598865)) (node (lf 10920940892388331929608) (lf 118761685827734) (lf 3482023) (lf 10920940892388331929608))) (node (node (lf 113809185431687) (lf 3691405331) (lf 130307833233580) (lf 125355600674856)) (node (lf 118208171532435) (lf 34638576148511) (lf 3260675) (lf 15301697636)) (node (lf 319523) (lf 1477224662940811272) (lf 3547567) (lf 319523)) (node (lf 1433773) (lf 6913040483) (lf 3441021) (lf 1433773)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 13208364209366475784230) (lf 105563317338136)) (node (lf 14161191059) (lf 1098981675319459988) (lf 1007715) (lf 117659958689846)) (node (lf 972865490711117960) (lf 7084410014100092207262) (lf 3293467) (lf 972865490711117960)) (node (lf 810742502202318980) (lf 6375989263) (lf 3473751) (lf 810742502202318980))) (node (node (lf 11208302727) (lf 16040452239) (lf 8121032805) (lf 10603749406)) (node (lf 10268876933) (lf 8254906427) (lf 16443547829) (lf 688195)) (node (lf 855771900802187414) (lf 811075) (lf 3162411) (lf 855771900802187414)) (node (lf 127005875314855) (lf 186922681532436) (lf 3539301) (lf 127005875314855))) (node (node (lf 84122371432583) (lf 11879686313) (lf 909419) (lf 15301640227)) (node (lf 47832446984199) (lf 106115557187765) (lf 2048238) (lf 15435874388)) (node (lf 12953329823) (lf 5839052807) (lf 3506487) (lf 12953329823)) (node (lf 128104447402121) (lf 136903762043033) (lf 3252619) (lf 128104447402121))) (node (node (lf 783713206245908614) (lf 12148170899) (lf 1958119) (lf 11275305000)) (node (lf 118209782210711) (lf 106115691405495) (lf 3416479) (lf 15435915366)) (node (lf 29140078370853) (lf 647245) (lf 3490121) (lf 29140078370853)) (node (lf 1417261) (lf 1876069) (lf 86871082516496) (lf 1417261))))) (node (node (node (node (lf 9518817198302440767492) (lf 3020201997) (lf 9003074085041039229124) (lf 9664225296)) (node (lf 6493974569610265067656) (lf 29140480991253) (lf 16040714415) (lf 12080283700)) (node (lf 18143619768341) (lf 12953575607) (lf 3522833) (lf 1015915)) (node (lf 88253503491431971867082756) (lf 876635) (lf 3342667) (lf 88253503491431971867082756))) (node (node (lf 13221601413) (lf 4228243471) (lf 1071984270166999206) (lf 125354526933016)) (node (lf 29138736029715) (lf 1396146124410372118) (lf 2007267) (lf 12214829110)) (node (lf 102265185853586) (lf 4362575921) (lf 3309861) (lf 102265185853586)) (node (lf 56628003282983) (lf 1071971074416623758) (lf 3318163) (lf 56628003282983))) (node (node (lf 13356032135) (lf 26941055115281) (lf 136904835916005) (lf 126454441230366)) (node (lf 30238247673875) (lf 16845889723) (lf 16712106200) (lf 15302418532)) (node (lf 35736342749201) (lf 1613893) (lf 3211569) (lf 35736342749201)) (node (lf 1035923583082487942) (lf 188022797295686) (lf 3539303) (lf 1035923583082487942))) (node (node (lf 92919001391241) (lf 11879653521) (lf 1925347) (lf 98967321215016)) (node (lf 87421443301511) (lf 12953559213) (lf 8389599297) (lf 125358687682646)) (node (lf 1319057) (lf 127008023044231) (lf 3277119) (lf 1319057)) (node (lf 1044931881915957384) (lf 52232909938719) (lf 3506553) (lf 1044931881915957384)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 9003074083391570215076) (lf 136349106503696)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 16040927441) (lf 12080472116)) (node (lf 1261025489527685128) (lf 105015911309471) (lf 3211543) (lf 1261025489527685128)) (node (lf 125905692598437) (lf 15705161922) (lf 3391829) (lf 125905692598437))) (node (node (lf 1543577607) (lf 12819243183) (lf 1908841) (lf 136349643374616)) (node (lf 46730922074117) (lf 104465887019174) (lf 2056403) (lf 117660629778496)) (node (lf 52229017165847) (lf 106115624304800) (lf 3309863) (lf 52229017165847)) (node (lf 56628540203047) (lf 14027448465) (lf 3228003) (lf 56628540203047))) (node (node (lf 2751537159) (lf 97318524493969) (lf 136904835915945) (lf 11274616867)) (node (lf 30238247673863) (lf 68723839311931) (lf 8389615675) (lf 1597547)) (node (lf 10805829777) (lf 6778560517) (lf 3391797) (lf 10805829777)) (node (lf 26940786647049) (lf 118761685926086) (lf 3244399) (lf 26940786647049))) (node (node (lf 11611021453) (lf 3959857203) (lf 13429720636300764741676) (lf 13087604776)) (node (lf 118207768879239) (lf 35738356244535) (lf 3195139) (lf 136353804124246)) (node (lf 12953329817) (lf 5436399685) (lf 3408193) (lf 12953329817)) (node (lf 876589) (lf 14564335777) (lf 3342715) (lf 876589)))) (node (node (node (lf 1409359877) (lf 15906349229) (lf 13208364209916567371814) (lf 92369177608216)) (node (lf 10109040946669330530323) (lf 1098981675319574676) (lf 130857723101360) (lf 12214362166)) (node (lf 720660063086346376) (lf 12819292335) (lf 3490073) (lf 720660063086346376)) (node (lf 99517413499013) (lf 6375989319) (lf 3539285) (lf 99517413499013))) (node (node (lf 4765048839) (lf 16040452263) (lf 8121032807) (lf 98966650126366)) (node (lf 10268876947) (lf 855784546461073558) (lf 1126034062429536434) (lf 15772155968)) (node (lf 105014031999119) (lf 1597507) (lf 3424553) (lf 105014031999119)) (node (lf 100617059377319) (lf 117661905731730) (lf 3391845) (lf 100617059377319))) (node (node (lf 1677860873) (lf 11879702673) (lf 16712016041) (lf 1597475)) (node (lf 30238650327047) (lf 68723839311917) (lf 8389615677) (lf 1597564)) (node (lf 10805829785) (lf 1630279) (lf 3359031) (lf 10805829785)) (node (lf 10920940892388331913224) (lf 118211594469526) (lf 3359091) (lf 10920940892388331913224))) (node (node (lf 96217938927759) (lf 92484965266054652776169490) (lf 1957999) (lf 126455112319016)) (node (lf 118209782145171) (lf 34638307647519) (lf 3293443) (lf 15772450916)) (node (lf 417827) (lf 1477237857080344584) (lf 3375433) (lf 417827)) (node (lf 1532077) (lf 106993846205060452603936802) (lf 3383707) (lf 1532077)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 131407277777095) (lf 10201096216)) (node (lf 10403111059) (lf 1499191) (lf 1007667) (lf 125356540198966)) (node (lf 1270064574955216914) (lf 1581121) (lf 3211553) (lf 1270064574955216914)) (node (lf 1026915284316102788) (lf 14027448519) (lf 3490135) (lf 1026915284316102788))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 66527500738601) (lf 13087522846)) (node (lf 12147957909) (lf 94905178124558541550665754) (lf 2039929) (lf 1597524)) (node (lf 855771900802154638) (lf 1614019) (lf 3244331) (lf 855771900802154638)) (node (lf 127004935774343) (lf 186922681532436) (lf 3359079) (lf 127004935774343))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 876643) (lf 15435874339)) (node (lf 84022336846697872777953286) (lf 12953559227) (lf 16779165886) (lf 876628)) (node (lf 10805780625) (lf 6912794631) (lf 3522871) (lf 10805780625)) (node (lf 792726454291169416) (lf 16711884953) (lf 3375481) (lf 792726454291169416))) (node (node (lf 927837190414786694) (lf 12550856883) (lf 16040911055) (lf 100067638165556)) (node (lf 118209782145159) (lf 106115691405471) (lf 3547567) (lf 136354877866086)) (node (lf 55528357437477) (lf 745549) (lf 3162443) (lf 55528357437477)) (node (lf 3288703013) (lf 13134568226422340206660) (lf 9663963152) (lf 3288703013))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 9003074085041039229092) (lf 13087408144)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 16040911055) (lf 117659824472116)) (node (lf 13745439023113) (lf 106115691307167) (lf 3358995) (lf 1925244)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 3211601) (lf 88255274378863047984037892))) (node (node (lf 11074183301) (lf 7449600047) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 46730922074131) (lf 1396149973036613654) (lf 2007251) (lf 12885450816)) (node (lf 1269909) (lf 11806208975238779502624) (lf 3326245) (lf 1269909)) (node (lf 30239321546759) (lf 1712209) (lf 3342687) (lf 30239321546759))) (node (node (lf 1122313) (lf 35737416572945) (lf 128108608659625) (lf 10604077086)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 16712007896) (lf 15435874371)) (node (lf 35736342700049) (lf 5704884293) (lf 3277107) (lf 35736342700049)) (node (lf 1035927981531652230) (lf 188022797295638) (lf 3178861) (lf 1035927981531652230))) (node (node (lf 684626317392527492) (lf 12953460881) (lf 2056427) (lf 100066832859176)) (node (lf 100615985504407) (lf 12685058221) (lf 25770819648) (lf 126458199326806)) (node (lf 1581217) (lf 963883583311200390) (lf 3326271) (lf 1581217)) (node (lf 1044931881915941000) (lf 52232641437727) (lf 3539321) (lf 1044931881915941000)))) (node (node (node (lf 1597575) (lf 12684992677) (lf 9003074085041038983332) (lf 9664692240)) (node (lf 1543675923) (lf 1387141674136010772) (lf 16040927409) (lf 136351522422836)) (node (lf 1261025489527668744) (lf 12819325111) (lf 3375385) (lf 1261025489527668744)) (node (lf 99517145063557) (lf 7315497029) (lf 3424597) (lf 99517145063557))) (node (node (lf 4764803079) (lf 16040468655) (lf 66527500755045) (lf 10201563160)) (node (lf 46732801155093) (lf 104465887019158) (lf 2056371) (lf 125357211287616)) (node (lf 52231030448159) (lf 869299194305052832) (lf 3326247) (lf 52231030448159)) (node (lf 56628540137479) (lf 14027448465) (lf 3309923) (lf 56628540137479))) (node (node (lf 22541666164741) (lf 11879702697) (lf 16712016101) (lf 12080021539)) (node (lf 47830433718279) (lf 68723570860085) (lf 8255135803) (lf 16643981379)) (node (lf 12953329823) (lf 55531042086981) (lf 3473717) (lf 12953329823)) (node (lf 10920940892388331929636) (lf 118761685926038) (lf 3285391) (lf 10920940892388331929636))) (node (node (lf 94567664820356) (lf 3557187603) (lf 13429788191944845393964) (lf 11274977320)) (node (lf 118209782161559) (lf 35738356211759) (lf 3227907) (lf 14362312790)) (node (lf 12953329809) (lf 4765294601) (lf 3440961) (lf 12953329809)) (node (lf 876603) (lf 14497218720) (lf 3391869) (lf 876603)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 13208337187768711561254) (lf 98966247473176)) (node (lf 10134659219) (lf 1098977826827436180) (lf 130857454665904) (lf 13087719478)) (node (lf 972865490711134356) (lf 12819292319) (lf 3522841) (lf 972865490711134356)) (node (lf 125906229502117) (lf 7449731143) (lf 3359063) (lf 125906229502117))) (node (node (lf 9597689991) (lf 12819226767) (lf 66527500754985) (lf 100066161770526)) (node (lf 99516071190675) (lf 4228358203) (lf 16712114405) (lf 136352327729216)) (node (lf 7010483411371519295630) (lf 565315) (lf 3457321) (lf 7010483411371519295630)) (node (lf 127005338443943) (lf 22817710148) (lf 3457381) (lf 127005338443943))) (node (node (lf 2751602697) (lf 106114751766697) (lf 1117020816129425576) (lf 688163)) (node (lf 47830836371463) (lf 68723570810925) (lf 8389500989) (lf 14362001492)) (node (lf 106113677910161) (lf 5839118407) (lf 3408183) (lf 106113677910161)) (node (lf 92919941079177) (lf 16711885015) (lf 3391859) (lf 92919941079177))) (node (node (lf 113810124972175) (lf 12282405043) (lf 1648378493627318350) (lf 11275165736)) (node (lf 100615985488007) (lf 11732417495893935505438) (lf 3326211) (lf 136354743648356)) (node (lf 811043) (lf 1477237857751449608) (lf 3408201) (lf 811043)) (node (lf 1925293) (lf 15504023779) (lf 3342721) (lf 1925293)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 128108608413863) (lf 13087473688)) (node (lf 14161207443) (lf 30239992635415) (lf 811059) (lf 126456051843126)) (node (lf 1270064576834289691) (lf 35738356260897) (lf 3178789) (lf 1270064576834289691)) (node (lf 1026919682631049348) (lf 16040730831) (lf 3539287) (lf 1026919682631049348))) (node (node (lf 11208351879) (lf 1450033) (lf 7047258153) (lf 10603888670)) (node (lf 99516071190661) (lf 12819341499) (lf 25233924200) (lf 14362001475)) (node (lf 1318945) (lf 1630403) (lf 3260715) (lf 1318945)) (node (lf 127005875364007) (lf 186922681532436) (lf 3408231) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 12953460909) (lf 1007723) (lf 1925155)) (node (lf 87421443301523) (lf 12685107381) (lf 2048190) (lf 1925204)) (node (lf 12953329817) (lf 127008023109831) (lf 3522875) (lf 12953329817)) (node (lf 1044931881915957412) (lf 136354006220952) (lf 3408249) (lf 1044931881915957412))) (node (node (lf 927837191354310790) (lf 12282388627) (lf 16040911023) (lf 105565196386356)) (node (lf 6715326495144419672198) (lf 12953575611) (lf 3383707) (lf 15436054630)) (node (lf 29139809902597) (lf 647235) (lf 3195211) (lf 29139809902597)) (node (lf 4094042157) (lf 13134568226422340206628) (lf 92368640737296) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf12268c45f09a1 0x12a414d470b86b2 0x65417382918522 0x9dc157429b8182) (w 0x3040c782908e1b 0x83c10881288e1f 0xbfc18481f88e23 0x16d62f885b48e27)) (q (w 0x1c5613580af0515 0x15d438bc5f50b2d 0x1c6e2fa85548e33 0x17c42f7471d8a1e) (w 0x1024252840e8bdf 0x103e11d807c8813 0x42238fc4b10849 0x12b426d472181a2))) (q (q (w 0x1c9638b850e8e47 0x1c9e02a810d078e 0x1ca606c826b0545 0x14aa395c0d90791) (w 0x12e4384452b8b9e 0x1ae40ad864a8e5b 0xbf418381f88e5f 0x165c2fa858a85fb)) (q (w 0x1282398c3bb060f 0x7e22eac4ff0baa 0xc2c26f47338632 0x17042e9859a8e6b) (w 0x1ce638d854a8e6f 0xc5c159473b8542 0x1cfe18b82ae8e7b 0x16323a0c42d0829)))) (q (q (q (w 0x1cfc34947438be2 0x163e2f0858e8e8b 0x7e206ec50d01b9 0x95c0fc450d8316) (w 0x89411082a08e8f 0x89613183328443 0xa823a4c14b0271 0x9ac146474b8aaa)) (q (w 0x1d3e25c86908e9b 0xe1c2a085a50b05 0x6e4158475183e2 0x1d560c582908ea7) (w 0x177a39dc73b0e99 0x1cea3abc54d0be2 0xc2c09e473b84d6 0x1d6e24f84008eb3))) (q (q (w 0x15323aec20903f1 0x1b44009475f8be2 0x164c2d485508da3 0x1d8e1dd828d0ec3) (w 0x1d962db85d30b21 0x1da620087678776 0x164a3b5c30f03f1 0x5b433f476d8b52)) (q (w 0x1dc60b686ac8edf 0x16f23b9c7430bbd 0x1dde2d987758bea 0x7c204cc099026d) (w 0x5541f745418a82 0x1dee13183308ef3 0x137a3acc15b0eb1 0x18f4009477d8946))))) (q (q (q (q (w 0x15342f885328c7b 0x1e0605d811a8eff 0x14d629a85e10add 0x1429e85db09dd) (w 0x143628682968adf 0xa5a2f0c26b0511 0x17c42bb478384ee 0xb2414a47858b1a)) (q (w 0x1e2613582a08f0f 0x13da3c5c1810801 0x9ec05044f789f2 0x13ec2c683b689f3) (w 0x1e3e2d4859c8f1b 0x6040e747918ab6 0x1e5613e81f88f27 0x1e5e0c0843f0801))) (q (q (w 0x1aba3ccc2fb0659 0xe741c6479b8692 0x12423cec33f092e 0x136a3cfc497041a) (w 0x1e8e26187a18946 0x1e96248879f08e5 0xa923d3c4d303f1 0xe7424b47a98f22)) (q (w 0x15ee2d4857a8f57 0xeda28bc4fd0a2d 0x12e426147ad8692 0x163e2c785f28f5f) (w 0x13be27884ef0009 0x1012278c4ff0e95 0x12dc26145f3896e 0x8c4115832a8e97)))) (q (q (q (w 0x1ece1d384908f63 0xdd23dac4730925 0x48c09d47b7887e 0x1ede02c87b68f73) (w 0x1a723ddc3490d11 0x9dc14947bd8692 0x14e627e85388f7f 0x7e22aec4fd0ab9)) (q (w 0x2bc3a647c1836e 0x13f627e85528f87 0x7c22a9c5950f86 0x65c3df456f8ade) (w 0x14f629e81f08f8b 0xdd23e3c49f0541 0x16041c347c980b2 0x1f2e16d81f88b03))) (q (q (w 0x1f3617382df03f1 0x119c25782c10a19 0x15342f885108a1b 0x1f3e2da85768a9b) (w 0xa523e8c5b50a65 0x7c03447d3804e 0x1f5e10782948fab 0x15e23ecc0af0519)) (q (w 0x1e141dd45798ba6 0x1c7638e810c8fb7 0x123eec7430a21 0x1be2274c4eb09d2) (w 0x13ae25b874f0302 0x13ee27d858d0771 0x14da2c6c7170a95 0x1f7e28985378ba6)))))) (q (q (q (q (q (w 0x1c843f0c7250791 0x1ea41e4472181a2 0x1f8e27e87d88f53 0x4223d3c4670f4d) (w 0xee23f2c3b90fba 0x5d43ec47e78fba 0xd141db47d982e2 0x1fae066810c8fd3)) (q (w 0x18da3f6c2f1054d 0x153414647ef8196 0x60421f81d08fe3 0x13fc2aa82a48fe7) (w 0x1fd6036808889ff 0x138a3fbc2610111 0x17d42ba47f98622 0x16a42dc84028aeb))) (q (q (w 0x1fee2fa85308807 0x28c1dc45558aaa 0x1ffe11980848ffb 0xf22400c4d30ff1) (w 0x1f2a154c2a90f22 0xf7426347cb85c2 0x201639c828a9007 0x107e210841f0f45)) (q (w 0x1fa210c5f50b65 0x1640e947a38466 0x202622784c2900f 0xcc2405c3d70989) (w 0x1124261480d84a6 0x240038100901f 0x1e163c283789023 0x1efa409c4b91015)))) (q (q (q (w 0x1b423e9c2770fa6 0x824148481581ea 0xc1426f48178666 0x206e18383b89033) (w 0x1c1c3e5481d878e 0xb7417281f88e0f 0x207e12f81f885bb 0xcca410c1250251)) (q (w 0x1e6c1dd482384be 0x1d163a28638904b 0x1d12413c7370791 0xa4a3a2c0c30196) (w 0x20a60fa8279033a 0xac2415c1670665 0xdd2416c043008a 0x112426347cf8f9e))) (q (q (w 0x1c6638c8374905f 0x712418c3f70849 0xec08c48338462 0xabc41688328233) (w 0xf4607783d10562 0xd641dc83070791 0x16a42e184169067 0xb722cec59d093e)) (q (w 0x20d619883330602 0x94c0fc82dd0f31 0x1f2a3ccc83504be 0x1674154483584a6) (w 0xb8441142a98792 0xef42c784d88b3b 0x163e3b283fc877b 0xfba2e0c5d30b81))))) (q (q (q (q (w 0x1fec2de47658756 0x8ac07581c48ff7 0xeda411c2ad055e 0xd5421548378b16) (w 0x20ee23a84da9073 0xac2201c4030b25 0x16da2c9c1a10186 0xf7441745b78ba6)) (q (w 0x20f611583308ba7 0x207a11ec0750479 0xcb419982fb0602 0x6841aa8426903f) (w 0x21060df82ac907f 0xb1a421c7170bb9 0xc1415648458246 0xaac02081c2908f))) (q (q (w 0x10842cb48498462 0xd641a483c90802 0x8b43ae442187e6 0x1d7601e84268b2f) (w 0x2032425c0210815 0x12c4149480d8e26 0x11ec215484d894a 0x11ec26d484f87ee)) (q (w 0x1294258829690a3 0x13de27b800490a7 0xccc19883010f95 0xaa61ac82a890ab) (w 0x71203ac0750279 0x1374156848308f6 0x1dae18a876a90af 0x216625d8199052d)))) (q (q (q (w 0xab242dc47509b9 0x8c4158485d846a 0x105242fc2770e1a 0x1f5c14b486187e6) (w 0x218e16084b48faf 0x1c322b8c5730ae1 0xec404648658ed6 0xd641f9841690cf)) (q (w 0x21ae182870c90d3 0x1312436c7a709b9 0xfc042486f8972 0x26c25a40858076) (w 0x16f42ba837490e3 0x16f602082ac8aeb 0x108a439c22f0f4d 0x100c1db487587ee))) (q (q (w 0x137c24187a68807 0xbac26f487789c2 0x127426482a310f3 0x9dc073873e90f7) (w 0x2004399887690fb 0x364352473388f6 0x20d440f487f8c96 0x12ac206481f90aa)) (q (w 0x7e418884de906b 0xd2437c48558f4e 0x8c108819c9103 0x103e1d1840e8047) (w 0xda23d1c03f0f45 0xd0c1fc4369867e 0xd9e19f836687f3 0xed21a8c33d06a1))))))) (q (q (q (q (q (q (w 0xcf41a943b58682 0xdae19f836a86a7 0x1efa230c46108e5 0x12e43c144738972) (w 0x11be22c846e8f07 0x6c2236c45908d9 0x5cc0d941b182e6 0x9d60ba82748367)) (q (w 0x11e20c2c1710309 0x116c23b447988b6 0xfd622e83f488ef 0x6220c3c171030d) (w 0x10c4434418982e2 0x220e06c87ec90d3 0x14320fbc1f70f39 0x3443a2450d8946))) (q (q (w 0x13d627a80048e8b 0x12276c4ed0009 0x141c04a400589e6 0x13ce29d81f0812b) (w 0x8a20f8c53f03e1 0x151c13a42298a86 0x9d62a482748a0f 0xe1a15ec55f0579)) (q (w 0x15fc1c3453b8afa 0x150e2c183868a7f 0xfd21c3c585070d 0x16c41fa45478b5a) (w 0x157e2d783f48a93 0x12821fac5ab07e9 0x1764250457d8bae 0x13462f684d08943)))) (q (q (q (w 0x15f204ac5f50129 0x16a428a457d8be2 0x14162b985048a2b 0xaf2114c5730451) (w 0x17a427942bd8ae6 0x14ee2f4853a89e7 0x14821fac5e907e9 0x17ac27645218bd6)) (q (w 0x14fe2f5853e89db 0x151a291c5db0a45 0x173c00245478bb6 0x7c62e781f0800b) (w 0x146a285c5a50a15 0x169427a451b8b4a 0x150e2d2854289eb 0x149a2b3c5690acd))) (q (q (w 0x15a429745278ad2 0xe261c480128a5f 0x4a1a0c3410025 0x1954009433d867a) (w 0x15ce36680128ad3 0x4a19ac3350025 0xd0c009433f867e 0x15fe33680128687)) (q (w 0x4a2c1c6c50025 0x1aa400945858d7a 0x16a636a80128b4b 0x4a2d5c6c10025) (w 0x1b2400945ad8d2e 0x16c630f80128b5f 0x4a2e7c6830025 0x441c640138c0e))))) (q (q (q (q (w 0x2e005838c8023 0x1f4a007c00f0719 0x5dc2a4438d8972 0x157e0bb855e8a93) (w 0x151a1fac17707e9 0x10c4210454782ee 0x3ac07085a48843 0x6043ad82888baf)) (q (w 0x1b422ecc75f0b6a 0x1c0c005800f0022 0x17a62da83fe8bb7 0x17ae07580e10da1) (w 0x17b617880d90545 0xa2a2f8c1bb084d 0x9ec14b45f58eae 0x1dac15746078322))) (q (q (w 0x8041c787508c3f 0x19561ff840108b2 0x150a336c3590d15 0xa5a341c3e707ca) (w 0x165a34bc277031e 0x7940f182ad061e 0x6ec23d844b0e3e 0x9ac40287288d53)) (q (w 0x6ec21246bd85e2 0x11441fb86c188f6 0x138410588728d8b 0xc2c198832d09be) (w 0x1b3618483308d93 0xa4a36ac0850561 0x9e4148279004e 0xefe08787dd077d)))) (q (q (q (w 0x15ba381c7430775 0xa523a8c1a50356 0x7e2013c279004e 0x13ba128c25d04a2) (w 0x24c08e425d818a 0x4760d488608127 0x73a3abc2791089 0x2823adc17302e2)) (q (w 0x48413d83b301e6 0x9cc15140a18172 0xaba062c0c501e7 0xc2c31b43b38606) (w 0x3243f2479d860a 0x20160d484168fa7 0x2c00780110b49 0x21ce0d382a49053))) (q (q (w 0xca2442c30b065d 0x33412e48878606 0x222606482a284bb 0xadc17b81f10ac9) (w 0x62427a852483e3 0x205607e88148acb 0x2212445c337076d 0x171c2374885829e)) (q (w 0x11ba29dc4590a76 0x9dc14a446f8402 0x8f6189823c911b 0xc1419582e110ed) (w 0x224624f8416911f 0x224e3ce82e30651 0x22560b9817103a1 0x105a1a7c34f0f19)))))) (q (q (q (q (q (w 0x86443048978066 0xc444b4861843a 0x22662ef84be912f 0x226e28a85e5097d) (w 0x12fc08685170bcd 0x227e17582a0913b 0xff2450c47b092d 0x1640e848a387e6)) (q (w 0x229e13b82b0914b 0x1382454c2770559 0x1641bb48ab88f6 0x22be02c810e915b) (w 0x7423f5c0490fd5 0x3c2c148b1802e 0x752459c00b0022 0x42245ac183009e))) (q (q (w 0x1f7c0ea48b78a2a 0x11ec21448b9821e 0x22ee12981f88853 0x43a35ac6b51051) (w 0x1c404048299136 0x12fc2e085e28103 0x1dc1d780889137 0x21dc12f832e917b)) (q (w 0x150245fc30b029e 0x1092120c2410486 0x21da460c47f037e 0x223e182888f04be) (w 0x44005800f0b55 0x1c4c43b46eb8dd6 0x94c389886c9187 0x1f440e8425384be)))) (q (q (q (w 0xfcc0d4840110db 0x231e0d481d0918b 0x105a38ec71d054d 0xfcc219811d072e) (w 0x12ac21143978352 0xc6443b48c989b6 0x233617387cd1197 0xc9a278c4f10a61)) (q (w 0x1f4420045358a6a 0x1f460b88177112a 0x233e17880c90e39 0x23460e987df0219) (w 0x22ea469c1c50561 0x119c26d48bb84be 0x12bc14b446388c6 0x235624484e088cf))) (q (q (w 0x235e17087cb0e26 0xcca46cc35507a9 0x8c094426784ce 0x11941fc48db8532) (w 0x1e9c3fc81f887f3 0x1e92232c26104aa 0x120c26e47f98902 0x120c18c84dc91bb)) (q (w 0x2106189884091bf 0x1902232c465092d 0x222c35d48e18192 0x238e23c84129117) (w 0xab2472c1c703c1 0x6c04448e7862a 0x6d4156401b8116 0x61610381848113))))) (q (q (q (q (w 0x1fb2360c44b0d81 0x107c21247ed8192 0xe841b4441f8846 0x274092441d883a) (w 0x23ae1ed84c491d3 0x205e38982e1102d 0xef2476c3dd0989 0x1d9c1fe43bd8936)) (q (w 0x1c4a1dec3bd0ecf 0x23be249833108e2 0x1d72478c47b04a5 0x11ec477475d8076) (w 0x23ce25b84c491df 0x3bc1e748f587ba 0x23e6030811a91ef 0x23ee2ce87130659))) (q (q (w 0x104a47ec4350ce9 0x108a41dc3591076 0x214c20548ff88f6 0x240e20784e29203) (w 0x67614b87d70339 0x101a481c4af1205 0x100a482c471032e 0x8e442e44038692)) (q (w 0x241e05c857e90bb 0x242615681a110d1 0x16f613b85bd0e19 0x2022485c0410389) (w 0x1cdc20b4809896e 0x137c42e87a6921b 0x1da2487c76b09c2 0xfcc21889118692)))) (q (q (q (w 0x245638b83c89227 0x245e3df82fb0b2d 0x21623e2c2e70f89 0x30448349198182) (w 0x5cc0ba82a0920f 0x247606883c89237 0xec41b980550c09 0xdce19b8339074e)) (q (w 0xccc19682c30b2d 0x181638d85dc8587 0x154248fc26b0515 0x1e0245bc28b116e) (w 0xce448e478180c6 0x1d863b0828a9243 0x4f2491c48309c1 0x12fa492c4e10476))) (q (q (w 0x24a638b89278bba 0x1382495c4e50da5 0x5841f7492d8902 0x440058334925f) (w 0x24ac35349318756 0xb0e16182909267 0x2012497c3ab125d 0xf5249ac33b0672)) (q (w 0xcdc3c5493786d2 0x13f42dd478b8676 0x24ee39281089273 0x1574394493d8792) (w 0x54c0328114927f 0x24d621c893482a7 0xdd2498c6cb1261 0x15ec3db49418af2)))))))) (q (q (q (q (q (q (q (w 0x115433545c38b86 0x25160ac83ee9287 0x251e1e68043079d 0x131a4a4c2d30e29) (w 0xf5c260494b87ae 0x23fe1fb88fe929b 0x253e19b80af0775 0x12944a8c47b083d)) (q (w 0x130a4a9c4490986 0x255e25c895588aa 0x166c2e089350cd6 0x16643a1894f0d02) (w 0xf7430e86bb1242 0x256602a810c9243 0x222a1b0c36107a9 0x22824adc5df0e86))) (q (q (w 0x10d433586c704c6 0xdcc25f842d0882 0x16443a185790bbe 0xdce49586a71116) (w 0x1b1c13186cb11dd 0x110421a86c30cd6 0x12fc0b6842d0876 0x1874445c93312b6)) (q (w 0x3c498437386e6 0x78c12781c691df 0x1b2c477492b83ce 0x1c4c19848ef8756) (w 0x24ce1fb840a9263 0xeea3b9c773097d 0x163414547618ec2 0x25761cf84e092b7)))) (q (q (q (w 0x1a024afc455098d 0x11ec3d2496190de 0x1b2c22484c1096e 0x16d43cb896092c7) (w 0x1b0c33589350b7e 0x1b1c263844f08aa 0x1a5419d833712c6 0x1e5e47783730d9e)) (q (w 0x12e4490880f0d8d 0x16643a1894f0d02 0xf5c35f8339123a 0x1aec1ee861d0d2a) (w 0xdce1b986cf0f2e 0x115a34ac2d30511 0x120424b46c78392 0x237618488dc8f2f))) (q (q (w 0x208a477c27f0561 0x23c445d826304fa 0xdcc36583050662 0xce449483c88d97) (w 0x24d623884089243 0x137a365c16d0d95 0xc5c39f894f895e 0x222c40486ce92c3)) (q (w 0x258e19b83ba9117 0x10b4361878b1285 0x28c0b081168d87 0xdd23c5c3dd12c6) (w 0x58408d8943808e 0xcd405d83370672 0x1db43c580eb01c2 0x10b436185b90af6))))) (q (q (q (q (w 0x1a04445837307ba 0x131c47686bb0972 0x1b2c35346c387ba 0x1b4c36186cf09ca) (w 0x1b2e0dd82b08d87 0x1e2e13b84bb052d 0x12ec0c880b7052d 0x258e0b081149117)) (q (w 0x1e2a4b2c3170569 0xeac3fc49678322 0x2c00885848ff3 0x1d5a36fc6df001e) (w 0x1e9c3e687578622 0x25a6130825503f2 0x25ae05a80bb0b09 0x25b60c882790525))) (q (q (w 0xdd23a3c24b0e8d 0x25be43483590396 0x104c20b82230361 0x88e1fb85f08363) (w 0x13da4b8c15b0d91 0x16c24b9c0a90162 0x18ac005800f0022 0x1c5c06883c68c57)) (q (w 0x3bc1ec83d292eb 0x88e223822292ef 0x148c06d8873030d 0x148e2a0853d09ea) (w 0x1c5c15280350791 0x36c2f385dd0aba 0x5c40ba869490e7 0x156c3c783c68d2b)))) (q (q (q (w 0x15a24bcc72901b2 0x25ee02f80630c0e 0x21c24bec0bf10b1 0x7e42b483f9058a) (w 0x197c0c581b90376 0x1f421fcc4b904ee 0x193432d80590692 0x21c6216844d088a)) (q (w 0xd64413c827082d 0x196432b88710cba 0x5cc3d7880b085a 0x21c606184b902ee) (w 0x16408787df1129 0x217c32f87cc8fbf 0x28c3ef497f90e2 0x8440424981885a))) (q (q (w 0x2e40fc85970ad2 0x51c31885fd061a 0x21632f813f0286 0x7660ec89810c99) (w 0x130a108c19107f1 0xa4c158808503b2 0x9dc4bf8295071a 0x21c4386885f0972)) (q (w 0x10b409f87de810b 0x194c48b87af0666 0x28c108864d010a 0x25fc1c682950526) (w 0x21c4386885f0562 0x21625c82770cbe 0x184c0ecc4b911d9 0xd6420b4085810a)))))) (q (q (q (q (q (w 0x2292108c17702e6 0x21921c6c17102e6 0xd2420043f98fae 0x21c60bb81710fbf) (w 0x15a2452c4e50cc1 0x78a48bc0b7017e 0x20c24bfc18f003a 0x6fc4734831837e)) (q (w 0xec40b5808a91cf 0x26063b983b882d7 0x198a4c1c053021d 0x216042866109ca) (w 0x216042888f0ca5 0x1052493c71b124d 0xa924c2c5590b82 0x5d40b984bf0c0a))) (q (q (w 0x3c00885688c0b 0x34430249878016 0x262e23a84e09313 0x26360bb81750af9) (w 0x195a2f4c5e90a65 0x16fc2da898f90e2 0x196c224865d0422 0x204c32c842d089e)) (q (w 0x236420d42118f5e 0x138426f8475095a 0x229220dc17702e6 0x17f246cc6630422) (w 0x11c02b811502d2 0x14e415288950186 0x194c0ba81730aba 0x5a6042865111b2)))) (q (q (q (w 0x197c46b816d11f5 0x25ea46bc8d90ca6 0x25b40fc4917922e 0x6dc238897b8f96) (w 0xfdc0c881df080e 0x196c32682630976 0x197c216843b0882 0x236432982110cc2)) (q (w 0x77c0db897a9323 0x194c32f826308e2 0x12ec0c8840711b2 0xe34326844707ee) (w 0x184c25f85e70a72 0x844330899111ae 0xe344c7865a871b 0x264425f85df0b6a))) (q (q (w 0x19421c6c2110cc2 0x84433080851312 0x12ec16d896c91af 0x12ec02f891685b7) (w 0x15a409f8098922f 0x11c051801d021e 0x214c42585688133 0x79c01d84bb0c0e)) (q (w 0xb6c3a3845103be 0x64446c86530cbe 0x18c428b80988c0f 0x181425f80c90bce) (w 0x15a404b80850ca2 0x10d41088661003a 0x184c11882330c0e 0x77c01d8917038e))))) (q (q (q (q (w 0xb6c3a3845103ce 0x1984042865f0322 0x197446c86530422 0x55c2fe4099871a) (w 0x225411f80530652 0x179c31885390eb6 0x194c30284bf0192 0x10dc042865111b2)) (q (w 0x844330838d0cba 0x17f40ab80748ad3 0x18c429c889500a6 0x30c06485e70f96) (w 0x197c30284bf0ad2 0x21432888d90ca6 0x19841c6865d086e 0x55e04c864d0422))) (q (q (w 0xe3432e843702d1 0x179c05e82110cc2 0x2643268437097e 0x844330838d0cba) (w 0xbac493891a82d3 0x19440b4861302ae 0x2643268437010a 0x844330838d0cba)) (q (w 0xbac061841a8133 0x15743ba891b054a 0x5d40b985e70bba 0x196c21788d70cb2) (w 0x844330838d0cba 0x12fc04c80850ca2 0x197404c865b085e 0x2161088661071a)))) (q (q (q (w 0x23ec2ce880d0f95 0x184c32f816d0133 0x21646c8653010a 0xd9a0abc3050ef5) (w 0x4520b4c4250742 0x193a108c0eb00be 0xa221c6c0850d2a 0x6f41b3441b89aa)) (q (w 0x108c21283ab085f 0x194c23d88f1092e 0x193432d83f709ca 0x10d4220843b0cba) (w 0x135621683c10cbe 0x1974434877710e1 0x5cc22784490cb6 0x15a632b8803085a))) (q (q (w 0x177c4c684c909bd 0x246c17584d5097e 0x263226ac5690cc2 0x13542ab875f0836) (w 0x214327817102ea 0x5843cc86528837 0x106c328865f09ca 0x106c2b486608837)) (q (w 0x15443b683b88837 0x184c05787d909ab 0x21432786570836 0x15a6164832a8837) (w 0x15a22fec8710cb5 0x1d6c14482eb047e 0x157429c84fd1236 0x214327817102ea))))))) (q (q (q (q (q (q (w 0x106e20d866282eb 0x25422b4c75f1131 0x252c32c46058892 0x24e41c646078836) (w 0x196c32b842d10e2 0xe363038663096e 0x1962303c43f10e1 0x17f2318c41b07ae)) (q (w 0x18c4260842d089e 0x17f61c6854f0b6e 0x17f43ec88eb0c25 0x193c1c6841b0cb2) (w 0x252a1c6c657010a 0x106c32c85fd88aa 0x10fc02c87d08c63 0xf6c32d86130692))) (q (q (w 0x196426184c7096e 0x1a56318864d0836 0x1d6e04287d90c9d 0x23ac25384a907a1) (w 0x19443ad861307b6 0x181c2dd84fd02ea 0x10b422784490cb6 0x194c20d86590d2a)) (q (w 0x195c318864d071a 0xe3632f898682eb 0x5d4330843b10e1 0xf6e1d883ee87a3) (w 0x5d633181751149 0x5b41ec87650719 0x106c32c81750ca6 0x1944175873a871b)))) (q (q (q (w 0x5c40b9881909be 0x197220dc0850c9e 0x11d423d84070e82 0x5cc19784e1041e) (w 0x230c238825f02ee 0x5de0ba86530cbe 0xbac182873b0ca1 0x106c25184ab02ee)) (q (w 0x1dd42db83d10cb6 0x2bc3ec854b0a9e 0x194c0b881730cae 0x193c1c6861302ea) (w 0x5d43298167010a 0x5c6361861c810b 0x151a0b9c33b0abd 0xcec2a441758676))) (q (q (w 0x83e19d83f482ef 0x25b219dc4bb0f89 0xe2c3fc438d8976 0xf460af87988717) (w 0x222a1fac4331189 0x10cc08e441b84f6 0x151e22088fc823b 0x15262df84a31075)) (q (w 0x157e251848709b5 0x15ba2fac5f5097d 0x86c15b808f112e 0xa940e7828d0512) (w 0x157429c84fd0f12 0x15be04281a904d6 0x15bc0e781ff0511 0x6a4135853909fa))))) (q (q (q (q (w 0x89c27881ce8adf 0x4740d4843310c2 0x225c04784f489e3 0xa3420082a50032) (w 0x14c43af85b50e36 0xa741b9826b0a66 0x6a4219818107e6 0x541464607810a)) (q (w 0xdcc13584fd0ade 0x132c250456f853a 0xffc32a838f08de 0x73c2b785bb0802) (w 0x13cc2e3860703a2 0xe5c14e83730a82 0x13c41f981a90866 0x47422d818104d6))) (q (q (w 0x133c250446f810a 0x14ec26684a089e3 0x80423784f1071e 0x15bc2dd840107fe) (w 0x116c1cb829d06e6 0x10cc0e881cf023a 0xeda1cbc3f30352 0x25bc200446f8f0a)) (q (w 0x16443ba85790b6e 0x12861f987ad0b16 0x13c61ac80c70791 0x105229dc0d11065) (w 0x87610e821b0f8e 0xfcc209c3590825 0x16de068810a8adf 0xfa22e3c6f51165)))) (q (q (q (w 0x184e29f86078b42 0xa9230ec3590791 0x2ca139c0d304e6 0x142604284e90a12) (w 0x1592318c1fd0311 0x7f405680af014e 0x1640e981d10216 0x2fc47c4565810a)) (q (w 0x193e49483c68c9b 0x34406980db0a11 0x32c1f283c68ca3 0x19560a1810c8ca7) (w 0x2143a846578196 0x13a604284e88cb3 0x13b2002c0850009 0x21427b44ed810a))) (q (q (w 0x13be04284ee89ef 0x150227ac08509e9 0x21429e4541810a 0x13ce04284f28a7b) (w 0x7c2120c0850481 0x21412e41f1810a 0x196e042897284bb 0x1262042c0850a45)) (q (w 0x792291c23f074e 0x1b4232ec05f0372 0x150232fc0b50176 0x1c7c158466189ea) (w 0x1b940c086708cc7 0x1b0e32d83868d2b 0x1bd60c384f50a49 0x244239dc4b712a9)))))) (q (q (q (q (q (w 0x13dc1c3474187e6 0x1d6e16e882a8ea3 0xc2c30c87290c21 0xa323bdc2eb060a) (w 0x1f3c1fe428d8302 0xa2c00b86f48f0b 0x196c0bb46f58512 0x3723e2c35906b6)) (q (w 0x23c28440dd89da 0xabc0da87948f8f 0x1dac27147958566 0x1f461a387508f9f) (w 0xa8a3ecc1a11071 0x177a3fcc26b01a2 0xf41b3480d89f6 0x20ae2218424807b))) (q (q (w 0x74a41dc18103a9 0x15560d487890aaa 0x43a425c1a90f11 0x32415348618282) (w 0x2bc08548718352 0x22560d481d29117 0x225e156890b055d 0x9ac0ea877f0511)) (q (w 0xa41a9477f8302 0x226605d81148053 0x196208cc0410231 0x137a452c26d04de) (w 0x224415048b3862e 0xf12448c55d0eea 0x1282421c4bf1086 0x1c5c30e44a18872)))) (q (q (q (w 0x6c427a852c918b 0x235e05787028363 0xa2239cc7390511 0x60439c48d98302) (w 0x23e61a483ba8e73 0x6141fe48fb815e 0x9c415041858802 0x2bc1a4870287fb)) (q (w 0x23f632c84168e07 0x242e0be824303a9 0x245e29e81a709dd 0x246e06380cf09ed) (w 0x2262494c03509ed 0x2c4277489980c6 0x254601a81d29273 0x193c1e280330f8d))) (q (q (w 0x5c425f85dd0e2e 0x25be1ca83c892db 0x4f401f82330389 0x8ce0a88965062e) (w 0x117c0f785070ba9 0x2596272867a8a0f 0x13dc1e4804912a1 0x1d0c3d649519236)) (q (w 0x25ee25f85df12e7 0x261e23d831709c1 0x74a283c45d0a0d 0x69c02482a70646) (w 0x8640d943238fd6 0x2a10cc1d103aa 0x3dc27085a50902 0x18e4119831701e2))))) (q (q (q (q (w 0x7423f5c4630d26 0x1241e48035806a 0xd6c1e44989819e 0x59c1618128931b) (w 0xfec17182910046 0x22fc31942c388c6 0x74c0f481b2917f 0x6ce10c86310312)) (q (w 0x7a410182f9064d 0xbe6318818903d6 0x6ca4c7c1790521 0x13d4294852506b2) (w 0x2604056810709da 0x34406380cf0672 0x25ec140864f078a 0x177438b85e70a72))) (q (q (w 0xe4c1c34991897e 0x246c0028507115a 0xf0c06380d1066e 0x18e413b8232800b) (w 0x91c1d440c78d26 0x22b406382f903aa 0x32c06180050702 0x10442c385630786)) (q (w 0x14a427a85250366 0xa0406880cf09da 0x168406583e8800b 0xdec1be80cf09da) (w 0x17744bd83b7000a 0x1d0c2f385390ae2 0x12fc2f2857b0bbe 0x41405380ad1322)))) (q (q (q (w 0x752002c981020e 0x59c449823f131e 0x1406580d105c6 0x28c25f85e70a72) (w 0x6ca002c981020e 0x168c20885210a56 0xa041f482330b42 0x9dc31d838306fe)) (q (w 0x32c083800506e6 0x25ec06180d1019e 0x264425f85e70a72 0x2622002c981015a) (w 0x149c4a884f70c62 0x41e2d383e8818f 0x6ca17cc0590cad 0x13b427a85290a4a))) (q (q (w 0x1641ac835b06f7 0xa5424487cc86ff 0x17540d082690856 0x1ac40bb856507ee) (w 0xfa41f0835906b6 0x28c28b86af0976 0x26441e4839506aa 0x1449080c70b4e)) (q (w 0x1c5c4c080ad014e 0x25ec2f385390bba 0xe0e23184bf0502 0x29c490837f0791) (w 0x14e42ee8717015a 0x22021bfc4bf0bce 0x80c14b84d90976 0x9040ea8179040e))))))))) (q (q (q (q (q (q (q (q (w 0x68c13482710a82 0x5dc27a85650baa 0xf8402c835906b6 0xe0c1bf83e9070a) (w 0xe5405185ef0a2e 0x31c2d389910792 0x2b405380051242 0x14e42ee87171302)) (q (w 0xedc140897b0bce 0xdfe25f85df0e86 0x31c3598347070d 0xa042f385391242) (w 0x194c2ef8743076e 0xbe425f85dd0e2e 0x179c28b897b06fe 0xe544c080a7015a))) (q (q (w 0x177438b80050792 0x20a1bfc991097e 0x150412281d5040a 0xe141f085d504e2) (w 0x6cc0d1807107d2 0x147429485250292 0x13b427a85650a02 0xdb41ad810d02ee)) (q (w 0x145c1db805906b2 0xe542ef87430a0a 0x248406385a70792 0x177438b80ad014e) (w 0xa0425f85e70a72 0x18c40e94071863a 0x1364382408383a2 0x7bc0f6856105b2)))) (q (q (q (w 0xe1c27a845908be 0x194c1db834706b6 0x177c2f7874300e2 0x248406383c9072a) (w 0x177438b80ad014e 0xa0425f85e70a72 0x2604002837f063a 0x42a002c97b1322)) (q (w 0x4da038c3c906de 0x8ac01f81f90246 0x221c159833b120e 0x199c319888d0606) (w 0x12ec06180d10196 0xeea09bc46305c6 0x53c09b407180e2 0x19a209bc0cb0c66))) (q (q (w 0x19cc09b814992ca 0x52209bc00512f6 0x194c45f4149800a 0x19ac1ad84f7070e) (w 0xe5405380ad0cee 0x1c5c09b83c70792 0x52417184bf0bba 0xedc1a380051302)) (q (w 0x1625f85df0e86 0x22ca09bc73f0c69 0x19f431a8137095e 0x3440618981015e) (w 0x526002864f0196 0xeda0f6c0110b9d 0xd2c1dd42458f76 0x2bc34842d9815a))))) (q (q (q (q (w 0x9d627a82748607 0x2bc33f84e50605 0x7b21b6c981000a 0xfbc4ae800b001e) (w 0x118c0b383c107be 0xd1c1db41ed8206 0x7b21bfc653070e 0x2bc1b684bd060a)) (q (w 0x7b21c1c0051302 0xe541bf86350616 0xdb41c1867d123a 0x1a04346897b018e) (w 0x14e44c080af014e 0x1c5c2ef87430bce 0x12f400284bf0bba 0x1d0c16c40c78292))) (q (q (w 0x31e06384bf0bbe 0x31c33280af0771 0x1425f85df0e86 0x5262318864800b) (w 0x6ca0f6c2710a81 0x83c0bb851f0a5e 0x2f413b83f8841f 0x19fc35786930976)) (q (w 0xd5c3a842d988c6 0xc14157436d8696 0xe0e0e0842686ff 0x17521c2c0151161) (w 0xa3a1fcc45f08ba 0xdea280c17b05a2 0x8621bdc0190692 0x23fa10cc36f06b2)))) (q (q (q (w 0x213c37f45078886 0x118c3b5451d8df2 0x1a741bf86ae8a4f 0x1a841e886b286ff) (w 0x1472295c4630c52 0x9040e981a109ca 0xd1c2c085d5099e 0xd5c1ac836f0f8a)) (q (w 0x12fc2f385390bba 0x13d4277828506aa 0x5c401980b10152 0x12fc2ef8743076e) (w 0x14a42f385390432 0x2a4058803309da 0x177c3a183b702e2 0xd242728705097e))) (q (q (w 0x177438b83c5076e 0x12fc2ef87430c9e 0x175426584e68a3b 0xd5c3e283470b02) (w 0x2a427784e7850a 0xcc32d85f70162 0x1c5c1e283b702e2 0x177c3a1864f0bba)) (q (w 0x147628e852b097e 0x1a7431283d10d5d 0x14a410c452b88c6 0xcc2f3853909da) (w 0x193c2ee8717078a 0x12fc2ef8743076e 0x2a4058851d02e2 0x144c083b70692)))))) (q (q (q (q (q (w 0x147625f85df0e86 0x5c41db80190f8d 0x1d0c4c0851d000a 0x1c5c1e280330bbe) (w 0xce32784bf0bba 0xdee1ac836f06f5 0xb2c0e781a30a79 0x9ac144832505a2)) (q (w 0x68c11082288597 0x133c042824105de 0xedc2ea834706da 0xd6423b83b90f8a) (w 0x177c3a1855d06ae 0x174427a85dd07f2 0x9ac25f85e709ee 0x14e4165817b0302))) (q (q (w 0x9ac1fc85e709fa 0x88627784bf0bba 0x14f2165c2b909a1 0x17540d181ff0572) (w 0x5cc0e881d50512 0xedc3d6836f09ce 0x13f429c83590772 0xfe42ef87430bce)) (q (w 0x13bc25f85dd04d6 0x88427b85f709ea 0x36c069800502e2 0x2c40bf874c83ff) (w 0x179c27e81ff0443 0x144b641ff897e 0x1c5c1e281ff1302 0xcc32784bf0bba)))) (q (q (q (w 0xcc00c83b68067 0x12fc2ef87431302 0x7fe23189308067 0x11ec15a803f0389) (w 0x137c27084af0906 0xd1c1ad836c807f 0xf2406b865a8573 0x2a41a382b9070e)) (q (w 0xc961f383e505a3 0x39c18b803f0279 0x192c19283b6807f 0x1a943828161007e) (w 0x177c3a181710c5e 0x260425f85dd0e2e 0xd201fc0050066 0x35c1e48035805e))) (q (q (w 0xf9c1f283870cb6 0xc401681d086af 0x1a9201ac0350792 0x118c35c862f07a2) (w 0x1064113847886db 0x1f140b981a91096 0x1dd41c083e10baa 0x134223bc5d104d6)) (q (w 0x10640bb85d50576 0x133e13587750f12 0x5dc14482cb0ba9 0xddc26781a90396) (w 0xfa41ca83930732 0x196c23b85a704d6 0xfe419280a909ea 0xedc0b8871704d6))))) (q (q (q (q (w 0x15ec2ef87430aba 0xcc4c085dd0bca 0x21cc2f384fd0442 0x1401f84bf04d6) (w 0x12fc2ef87430f5a 0xf240168376807f 0xf22016c3950726 0xe3c1ab80dd0432)) (q (w 0xa0c24e84d908b2 0xa1401a84ed0a52 0xedc0b880a90162 0x1c5c2f785e70a72) (w 0x12fc2ef87430bba 0xf842ea42199302 0x3741e482b90f8a 0x2c438b8171064a))) (q (q (w 0x20aa141c3f90152 0xa0a142c3f708f6 0x260425f85dd0432 0x137c3ce87ea8507) (w 0x102425184a90886 0x13641f88469081a 0xb2e1f283e10baa 0xb429f83250c0d)) (q (w 0xd1c38b83f902e2 0x15ec2f7852b0596 0x5e41a285df0bca 0x1c5c01a828709ca) (w 0x86414185e70a72 0xfc4c084bf0bba 0x1d0c1db80050066 0x1d0c3d684bf0bbe)))) (q (q (q (w 0x106210cc4bf0bbe 0x157423b42838352 0x13f411080a909ea 0x21cc4c0865b0bce) (w 0xb2e25f85dd04d6 0x72c04288790451 0x5c4144817b039a 0xe6c13584fd0aba)) (q (w 0x86c0e741cb8732 0xb5c2a081a30f12 0x132426681cb050e 0xddc14181770baa) (w 0x41c1ca83930732 0x13d41db83250596 0x5c44c080a90cb6 0x14e42ae8033000a))) (q (q (w 0x17942bd87750e2e 0x8842ef8743007e 0x17741fc85e709fa 0x86425f826b10e6) (w 0x1e4c10d8788820f 0xb5c27a85410346 0x1d3414480a9059e 0xfe443981070302)) (q (w 0xfc10c826b0442 0x17742ae853909fa 0x140b884bf0bce 0x18741b781b2807f) (w 0xc41e441078792 0x14941ad804d0106 0x6000802d0a86 0x219407080eb0b51))))))) (q (q (q (q (q (q (w 0x12ec13b88590fae 0x1a4431786f90d4a 0x43a841b388c6 0x41a0e5c3e507ce) (w 0x41e04785250a5a 0x640e586830002 0x6ca0e6c34707ca 0xdec1e441b38146)) (q (w 0x86600c817101ba 0xd1c0008543020e 0xd2000c1710032 0x24413a878b02f2) (w 0x5c40f783f90de6 0x6ca01ac7170146 0x41e4c0803f000a 0x1a2a079c0d301e5))) (q (q (w 0xcb20d9c689050a 0x7be231816d102e 0x6840d482850dfd 0xb8c0f7421b9106) (w 0x1be410d86b90443 0x179c2ae86910c5e 0x86e4c080a3097e 0x69c1e4802f0105)) (q (w 0xbe29084ed01b6 0x11d424f889f09c1 0x8a60d48283082e 0x20c13ac1a10509) (w 0xd6c1b784e90a3e 0x1be425f85e70a72 0xa1c13a8272850f 0x1be425f85e70aba)))) (q (q (q (w 0x9d430e86fe84eb 0x12fc2ee87170786 0x5e4221840a84eb 0x9c414f8241039e) (w 0x1bfc0bb83f70baa 0x1a4437c84bb0e0a 0xfa41f08229039f 0xbc27b84f50b42)) (q (w 0x9d41e4808f01b6 0x179c29c855d02e2 0x12fc2ee87750e2e 0x260400c83450436) (w 0x14019803f020e 0x73c26484da8453 0x1bfc27b84f508f6 0xb41e48283011e))) (q (q (w 0x6411483950732 0x179c29c8171068a 0x15ec2ee87750e2e 0x41c4c084bf0bca) (w 0xedc0028033007e 0xb625f85df0e86 0x7e2083c4630e25 0x118c17e41cf88c6)) (q (w 0x8a623187b483f3 0x1f2a13ac4630f99 0x118c16e428788c6 0xb2e23187a4853f) (w 0x207a16ec4630e65 0x118c2cb42fd88c6 0xdee231885486af 0x1aa21c7c4630c3d))))) (q (q (q (q (w 0x118c005439388c6 0x94623182508017 0x42007c463001d 0x118c129401188c6) (w 0xe6e23188c284a7 0x205a1f4c4631199 0x118c45d447788c6 0x119623184648993)) (q (w 0x23c204cc4630131 0x118c3cc44cf88c6 0x139e231890e89a3 0x1d1a1e8c46307a1) (w 0x118c4b4451d88c6 0x14a623187948a43 0x1f3a296c4630eb5 0x118c3e0452f88c6))) (q (q (w 0x127c11382a088c7 0x6a4141841708f2 0x149428580b2844f 0x1341e480310106) (w 0x6438b800306b6 0x14e40e4803f018e 0xe25f85dd0bce 0xf242ea836f041d)) (q (w 0x31c10c808f0122 0x179c29c81c9007e 0x6425f85dd0e2e 0xfc019800107c2) (w 0x179c29c81c9018e 0x17942bd85dd0e2e 0x372000c003097e 0x1a82018c171011e)))) (q (q (q (w 0x25ba01ac68d006a 0xcc00180010062 0x14e400c80350e2e 0xfc25f85dd0bce) (w 0xd40e681c9018e 0x14e401981710032 0x15ec2ee87170bce 0x31c01f84bf0bca)) (q (w 0x24642eb40018392 0x1a4c30d827705b2 0x1d0c00083b68007 0x2632000c4bf0bbe) (w 0x12fc2ee871701b6 0xadc23684d88063 0x159c2e482f703d6 0xf842ea817702ea))) (q (q (w 0x9cc07981a30c26 0xe5401885090122 0xfc01986510792 0x15740e480c702e2) (w 0x1c5c2ef85ef0bce 0x6400084bf0bba 0x136416481ee8063 0x117c314868d0d66)) (q (w 0xfc063803108b2 0x177c2f780a30392 0x12243834031897e 0x1cbc18584e1065a) (w 0x1a4435c86ff0c96 0xd1c0e4803f0062 0xcc411782868063 0xcb201ac16d03de)))))) (q (q (q (q (q (w 0x21ec2ea408385c6 0x1a0c0e581730122 0x179c29c855d02e2 0xfc00c85e50af6) (w 0x3640e480c70066 0x12fc2ee87170062 0x12ec3c340198002 0xfe437984d904d2)) (q (w 0x177422c845f0d1a 0x62047c5df0bde 0x28c10d808f068e 0xfc00084bf0062) (w 0x1d0c1db81c9018e 0x1aba000c4bf0bbe 0x56c30840038006 0xb8c446401982da))) (q (q (w 0x11dc01a84e08063 0x8840188618806b 0xe29580030976 0x206419884af1045) (w 0x19f433f876f060a 0xfc06380030c2e 0x420880a30392 0x454061861c8007)) (q (w 0xa0c1cc82268063 0xcc01785cb06b2 0x31c0b88539070a 0x1c5c3ba81c9007e) (w 0x40d482730bba 0x12fc00185e70aba 0x173a000c4bf101a 0xbbc2a040038016)))) (q (q (q (w 0xb42728000805f 0x64bd80010392 0xb613b87d709cd 0x16ba019c0110b51) (w 0xfe0058011001e 0x1852047c31906f5 0xcb2002c001000a 0xc2c0414091850e)) (q (w 0xb8c0b382248167 0x3762258428818f 0x120431541738376 0x5de057898082eb) (w 0x55a0e5c67f0c36 0x2bc33e81cd82ce 0x40c00c809883d7 0x11ec2b786b083df))) (q (q (w 0x143426d420f88ea 0xc440e7818b0522 0x1dd410784e10632 0x433487ad0b16) (w 0xd43a187fc841f 0xd625f816d0bbe 0xcc419982e1020d 0xa1c083832c8433)) (q (w 0x86610c824b04ae 0xb94083421b82da 0x98c110c3310666 0x89e183861c844b) (w 0x64422884bb1201 0x92e0638004845f 0x221412bc483053d 0x9ce185826309c2))))) (q (q (q (q (w 0x13842498471020d 0x18940ba826308a2 0xa083c97b000a 0xae2001c011001e) (w 0x1a04139863507ca 0x1d0c38b83b7123a 0x2bc25f85df0bba 0x1408381eb014e)) (q (w 0x18ca083c9810496 0x40c0b88971064a 0xee41db80350cca 0x177c2ee87430e2e) (w 0xd60838001097e 0x98c0bac16d0441 0x24d201ac107006a 0x1362083c451031a))) (q (q (w 0x11a443d82990592 0x114420584090962 0xedc1a284bb0322 0x177c2ae87430bde) (w 0x1a4c06884bf0bce 0x186c35c80a312ce 0x1abc0e580010cd2 0x72e4c0897b006a)) (q (w 0x4ec09482bf05d1 0x30c2d2806f0242 0x1874031806500be 0x52c16e86b10062) (w 0x8bc33f83250c72 0xd1408380a30d4e 0x17743a18717076e 0x1abc00086690bbe)))) (q (q (q (w 0xc601a897b0396 0x79a01ac52710ed 0x12fa037c35300c6 0x240c09e40318062) (w 0x39c18b873f02a6 0xc44c0413d8422 0x52e28e83288063 0x72e00580110afd)) (q (w 0xaa0f5c3191245 0x24a41e4402b80d6 0xbc406c888301e6 0x24ca079c613070e) (w 0x3c0194211888e 0xf7c1f740338016 0xd1411788808443 0x1d0c1dc83b70146))) (q (q (w 0x139433d84bf0bbe 0x1382125c0310002 0x41c0198481011e 0x9ac2f6864b1102) (w 0x139433d86a50d22 0x15743a183b7068a 0x92c25f85e70bbe 0xc2139c0310002)) (q (w 0x5cc37f403189ca 0x192a0b9c35506b2 0x18bc0b0813d064a 0xee41db80a3015e) (w 0x177c2ee87430e2e 0x1b4c12584bf0d22 0x413980310cf6 0xf9c1f280f28063)))))))) (q (q (q (q (q (q (q (w 0x4f61f9840081e7 0x186a125c3191249 0x149c044427389ca 0x62c12d81dc8113) (w 0xb9c0448274850f 0x149c13a87548113 0x139433f42b7862a 0xb963a1854885b3)) (q (w 0xba6127825b039d 0x73630c81cd0c35 0x1a4a17bc15b0c6d 0x19a2183c667044a) (w 0x584183431987a2 0x35e06b898c860f 0xc9625d81910f7d 0xc36189830d039d))) (q (q (w 0x1d120a5c1230295 0x344327431390d6 0x193c061886a8653 0x433286670cd2) (w 0xdbe1d084da865b 0x1efa1c2c5270a51 0xc432743878316 0x30c13b8312872b)) (q (w 0x86406582f68627 0x86630c86930cfa 0x30c43583130c35 0xc144a7813685ef) (w 0xbdc30b867f0196 0x141ca80c30432 0x185c063861a826f 0xc400281370652)))) (q (q (q (w 0x1a4c10d867c826f 0xc4e3d686ae8433 0x28c3a189670436 0x8641e3881d0b32) (w 0xb941db4395865a 0x1f5c1bf879b07e6 0x1ac4386852712ce 0xdfe43582770d96)) (q (w 0xdfc05b80bf0b49 0x30c158886b0372 0xcb410c8277072a 0x1dbc0ab867e86ff) (w 0x55e1bf832d0432 0x18cc185824b0121 0x193c0b680c301b2 0x24600086690cca))) (q (q (w 0xedc1a2822f0625 0x166405187430436 0x1aba10cc3c7103a 0x17c2d2841b041e) (w 0x83e0aa811500c6 0x1ac40de828706f5 0x17c38b83c506b2 0x2fc1dc85a50b16)) (q (w 0x92c10780a3016e 0x3640f7863902aa 0x55c04882190186 0x19fa0dec031026e) (w 0x2440de876f044a 0x246018813702ae 0x4de05c80c10b61 0x102a0abc2770ea5))))) (q (q (q (q (w 0x5cc35241bd888e 0x214c0de86fe82e7 0x220425d819106b2 0xf14051867b068a) (w 0x1d0c38b83b9076e 0x425f85df0bba 0x1a44018809109ca 0x732048c09109ca)) (q (w 0x2440028981015e 0x92c14f814a837b 0x184400c877b0276 0x179c06180d90aba) (w 0xca425f861b0c9e 0x140488031037a 0x66057862e800b 0xee4048800509ca))) (q (q (w 0x1625f85df0e86 0x14ac11183d10d61 0x40c1aa83590f5a 0x418383191086) (w 0x1f20a5c0050062 0x48c1978251001e 0x4ec27083a3053e 0x18cc18587590496)) (q (w 0x132c2be407d8cd2 0xedc3d682b90f8a 0x177c2ee8717078a 0xc40a5826b097e) (w 0x244054810302e2 0xdb2048c773000a 0x89435c41238206 0x30c06c807d02c2)))) (q (q (q (w 0x58404881230c9e 0x260400280310002 0x40b9867a80fb 0x96c249409189ca) (w 0x842091c44b08f6 0xd14440855f031a 0x92c1bd83b70066 0x1d0c43f83590dfe)) (q (w 0x30c14e84bf0bbe 0x58400084e50cf6 0x177438b83c50122 0xc403e864f097e) (w 0x3c0e54005800a 0x1f617d81ce8063 0x452048c2770d95 0x1f209dc05f01ca))) (q (q (w 0xd2c3e8407d8602 0x29c05684f68297 0x6f6051896282e7 0x72e18687b9039d) (w 0x73605480b10cc1 0x1bea0c3c203030d 0x116c0d081bb082a 0x31c35941ef88ba)) (q (w 0x1a34000867709ca 0x80e0028705000a 0x1772107c16709a1 0x84613584bf07f2) (w 0x86600284e50e09 0x1acc423889b03dd 0x206425782110d42 0x433b82190d66)))))) (q (q (q (q (q (w 0x1410182110d42 0x39c0aa81168003 0x187439b8868800b 0x11340b4842683df) (w 0x80e2bb837482d3 0x1b440e7809d058d 0xa4438784a30316 0x6d40dc8275111a)) (q (w 0x9dc15b870d055a 0x12e404482948423 0x22600082770422 0x8660b083dd022d) (w 0xab40ee820b0a4d 0x88e17287ac8437 0x1a2a128c5eb0291 0x9d41c3428792a6))) (q (q (w 0xbee1f9878485cb 0x73c12d803d03c9 0x1c7c2f882390742 0x9f425882b3089a) (w 0x1134261403d8562 0x37c07286d08603 0xc1e23f842481bf 0xc661f783ab0bb5)) (q (w 0x166c0ee85791285 0x7bc30e81790342 0x112c37e83590842 0x4241824f0452) (w 0x8a2194c34907f6 0x1d5a114c483049e 0x3ca196c1cf0f4e 0x1c6c38b83bb015a)))) (q (q (q (w 0x14442878743069e 0xd2402a87270cae 0xc62079c14301a2 0x243448e434f82ca) (w 0x89e11387ac86db 0x8bc13a824f00dd 0x11440c880bd0522 0x8d411884e080df)) (q (w 0x8be13a824f03be 0x79c0ef803b0da1 0xa4438782e90172 0x644228822f071a) (w 0xdfe3c78070845f 0x155c2ad87430a2a 0x45403186d0870f 0x1d0c3f4438d8276))) (q (q (w 0xe661ee895e872b 0xe8605e82750521 0x15ec1ba80150a11 0x100406980db0b72) (w 0xfcc1ac87410842 0x11d43d940158692 0x34e1ac856f06e2 0x73a06dc0290815)) (q (w 0xa5414882790316 0x1c0cf437584ea 0x78c0f2820902d2 0x163c1db419f894a) (w 0x19240a88318878b 0xf7c1a7860d01e6 0x3ce000862d0782 0xdea1f0c7191239))))) (q (q (q (q (w 0x2f410843f99196 0xfcc11142118002 0x1a8c108862c8447 0x149a108c9570002) (w 0xb96156831505ca 0x30c065873f0c91 0x1bdc11386fc882b 0x105425284bb0d82)) (q (w 0xb9220dc00104ee 0x2e406086d10372 0x106c00082770112 0xb96462850e8113) (w 0x255c00080890d45 0x10bc21240898422 0x11ec225855f0846 0x41e082230dfa))) (q (q (w 0x425d86f7094a 0x36446f86488423 0xa5c0f98329095e 0xca600080bd0742) (w 0x1bdc37e801502f2 0xa741b984510896 0x40c04482110002 0xdd40c58228802b)) (q (w 0x437b80bd0652 0x34c23483c48453 0x162c3ba834907e6 0xca63d685910af2) (w 0x84400a806f0451 0x8bc37b40158112 0xa741b9801501e6 0x183200ac0010112)))) (q (q (q (w 0x31c35b406f80aa 0x1bf200ac001002a 0x18740d083550852 0xbc438b871d123a) (w 0x54408686490a1e 0x183418c814700aa 0xf7c37b834f08a2 0xa741b983c101e6)) (q (w 0x226000862d01a2 0x1bc200ac9570029 0xd241e240c78e76 0x2554111868a81e7) (w 0x1a3c39d868912a6 0x181200ac0150002 0x118c183421187ee 0x6ec01e4223839e))) (q (q (w 0x14543b68070807b 0x1c62a585510e2e 0x1bf20b4c1bb02d1 0x8a60d081bb10d2) (w 0x71a117c82d067d 0x68415243758456 0x106e1788978878b 0x1fe4152821f03e1)) (q (w 0x103c08382ca843f 0x4843a4835307d6 0x10643d3885a8597 0x6840da82ab04b6) (w 0x11440c981e303ce 0x166c2e082270dee 0xe4c37e83590c3a 0x17ac03180c30002))))))) (q (q (q (q (q (q (w 0x1066000862d0002 0x11440bc87410ded 0x1b440dc865d03ba 0x226408a80a3016a) (w 0x96c1c986fd02c2 0x8a205ac001070a 0x8a600083490aea 0x8a437b8353020d)) (q (w 0x1b2c15886fd06b2 0x18c02f86d104fe 0x41c280b5008e 0x2d6000862d0832) (w 0xe2c25583670845 0x1bf4225885108f6 0x41e083fb044e 0x79c12d82dc8453))) (q (q (w 0x1bdc22881931256 0x37c07280630452 0xeda114c0c30002 0xf943a1878f05a2) (w 0x25e42ab855b07ce 0xb4c35e82f10e52 0xb44114864885a3 0x1adc38486cf002a)) (q (w 0x18b405a80010d46 0xc443dc42298002 0x16441ac89408623 0xb2c22587ad0dfa) (w 0xe340a9813b008e 0xd243b080a3037a 0x22641a981070dee 0xc6400081610c92)))) (q (q (q (w 0x5841258311039e 0x1b3c16880010c92 0x2d4351826b05a6 0x18b400a87090d6e) (w 0x1bf205ac2290002 0x1c5c37b861d0d8a 0x424288850f0e06 0x2bc1a7860d028e)) (q (w 0x4ee08183c107be 0xc5c26f84af0829 0x1a8c09d80cb0c92 0x400a81030112) (w 0x22600086b7016a 0x22405ac1670449 0x1654097893e8113 0x2bc1dc881d0fca))) (q (q (w 0xc5c3be412f8196 0xe2c315413b92aa 0x6f61aa88fe82a7 0x89630e83c90c4e) (w 0xbb417782070109 0xa8c43d828909b2 0x16642ae84fd0bde 0xb4c13582250b3e)) (q (w 0x8a605880a907f6 0x48c003802111c9 0x41c0c6847106a6 0x92c188837b05d2) (w 0x894114895a8597 0x11540a982cb0186 0x1864169826b06e6 0x2241cc80150276))))) (q (q (q (q (w 0x54e04483990c36 0x34c34f812305b9 0x16fc24f876708d2 0x1ef438187610aee) (w 0x1a7a069c0af0d3a 0x6f630e83c9037a 0x16fc20942259036 0x1a7c23a88d707e2)) (q (w 0x48c2498345080e 0x96c083818d08e2 0x894061824b06f6 0x34c25b80d3015e) (w 0x1c52069c13b08aa 0x34c068807180e2 0xb4c00a80af0112 0x2bc03840d3802a))) (q (q (w 0xe1c10f407181a2 0x9ac068807105ae 0x54c05780d30d26 0x22400a812b0276) (w 0x1894194862681a7 0x11544aa84b712a6 0x422091c0890732 0x144432281538286)) (q (w 0x87e0578703044e 0x31c0a1893b0c39 0x31e057821f0c86 0x68438185bf10d1) (w 0xac43218645043f 0x5406380c30196 0x1abc11386b0818f 0x254c0638745044b)))) (q (q (q (w 0x2244aa84a9096e 0x1ef2114c12301a6 0x143c46b8717037a 0x32c0a181090a22) (w 0x6f605780710c6e 0x4bc00a42cb85a6 0x8a416586930c72 0x115400a80d30246)) (q (w 0x254c06340d38112 0x2244aa84a9096e 0x115400a82d3037a 0x254c11240c78112) (w 0x18e40658955096e 0x34c0918151018e 0x13ec2ab40c78112 0x1f94057831f0ff2))) (q (q (w 0x1c606880af00e2 0xe64317813b0d4a 0x255425b888081a7 0x4be13585ec8247) (w 0x14443a181230775 0x192c06581430212 0x1ae431780af01a6 0x22400a8399018e)) (q (w 0x31e22684c68113 0x34e39587910bd9 0x6ec0b4875d033d 0x48e2268301094a) (w 0x1c5c152883f1239 0x48e39d81228277 0xcca0a8c4710931 0x6f60af819f853e)))))) (q (q (q (q (w 0x222112c13f0665 0xbb40174089816a 0x2d63818510805f 0xfba114c307039d) (w 0x32c0a942cb87ba 0xb460bc840a82a7 0xe5a176c00706a5 0xd243b142ef8eea)) (q (w 0x14e417743018302 0x6041ff85bb0b66 0x94a177c26b07e6 0x25c1584253891e) (w 0xca624f8768863f 0xc060c083490602 0x225a0a5c3370295 0x18ca1a7c2ad0f62))) (q (q (w 0x2114264438582b6 0x10f4332432f865e 0x17041cb438d8d12 0x9ac0c085590a6e) (w 0x1f0c0c387148727 0x153414741878a3e 0xc0621f83008777 0x23f21e4c3931095)) (q (w 0x9b624f826f04da 0x22e2137c1810805 0x47a029c053028e 0x5ec144411f87c6) (w 0xffe13b897c87c7 0xcb2201c4371129 0xce415c432d84ea 0x8760d6821c8573)))) (q (q (q (w 0xe5a177c43305dd 0xd2425043398302 0x104e02c85b6872f 0x43a20ac3530811) (w 0xce220cc14700aa 0x72a19cc7750a6e 0x162a03ac30d00ea 0x143a0e5c5951122)) (q (w 0x127c3d4442f89fe 0x14ca1b6c0d106da 0x8c414244478bb2 0xffc3eb825088b3) (w 0x121c20f425184ee 0xaa220fc3f7088a 0x19ca154c1a90872 0x88a22dc4410876))) (q (q (w 0x1bc2111c2e903ee 0x18f222ec43b086a 0x10c2f8445f8022 0x73a0b4c44d02d2) (w 0x5ec042422d845a 0x51c4ac40858302 0xdcc135808488ef 0x3443f74085853a)) (q (w 0x94010808688f3 0x123e39c872888ff 0x124e084854d123d 0x128606c80d10c21) (w 0x13de0f981f50635 0x13f4425832111b1 0x190c26b0aba 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,13825900596),(2,972878135497531540),(5,1687685),(7,1687687),(8,1687699),(9,657604719426961424),(10,6235476935654773530676),(12,684615318785925141),(13,7674638256168252850309),(17,125355601207437),(19,9003038032051945513128),(20,1613973),(21,7231862348606625349765),(22,134152700993684),(23,14905446628856175190060),(24,13825802280),(25,1687676),(26,1499308),(30,9187518997881305768086),(31,15436726374),(41,257511174986999933356833144849),(55,1116971880478351369),(56,3210116310531607797785),(58,6752283038085205377169),(62,106115691372716),(64,370272078236985594391291418254612587675654),(65,106115624247456),(66,421967749017621098016838501415330152333316),(68,761166618121920597),(71,12819202207),(72,1040432131384615062),(73,1270064574955216919),(74,15237235799160585879571),(76,12953493664),(80,118209647992979),(89,106115020095647),(90,1265567026332999705),(98,1396149973036507155),(99,136904701575337),(105,3210048756537197215775),(107,188022327074823),(109,9003056068993060470933),(110,127006881947814),(111,9150301217023463555192),(121,486445941139456085),(131,125907236135081),(140,972869339471618183),(142,13208364209366676987945),(143,1270067325613359131),(145,9187518997881305858217),(151,11437373174605322559519),(155,815235105438089240),(157,68627683403847415989309820247128350742),(158,13134550211474074664996),(164,100617462055062),(165,32039855016569794759639046),(168,1044961021591421101),(169,10330568530181138620436),(171,824258248953741447),(180,75264155684703895750516887),(181,792717656788680840),(184,548888),(185,15089819494548301324294),(186,12953452697),(187,544992735221162009),(194,7221260807318735326679160785797124),(195,7870337527507329603326250598998020),(196,10773348927599370608644),(206,73752887527039391577047172),(207,106114684666016),(216,487301631484059930168359232224634370834436),(217,810739199237718068),(222,106114684666009),(229,103064763508823717417771046),(230,2150145887743171664255145149112326),(231,12483674284),(236,16711590041),(245,1433759),(246,14905446623357811671084),(247,463926292795146262),(248,32038895686789422668677150),(251,1071984268019105965),(252,106115691282591),(255,106114684649632),(257,1873554624288948232),(263,1581239),(264,16711999717),(268,136899466543252),(269,57128497286855859746668680),(270,108210298305266000844955695),(271,50476453453101349036531737),(272,1117010369292009624),(273,71939646596776409219678377),(274,106115489988641),(275,463926292795531286),(276,8560329705972452130982),(278,105015844151468),(279,896316943107244164),(281,8486326530506013008022),(286,71937838568131166416920721),(288,14905446628855839596585),(290,1531349229711826996),(293,96218006151318),(296,614092012409978152736477315192),(297,15637946545),(299,16040599741),(302,14647012062339038109700),(307,106115489857681),(310,487301963811353665401371977905545115148292),(311,3984965149813551570985),(313,864774699728445464),(314,12685058222),(321,108202919607636518030991401),(322,15504023718),(323,136901278089268),(326,11363649242107862130708),(328,103366241058964),(333,12148121733),(335,12953559214),(340,3800421126440300650518),(347,860288146289795220),(348,32039855025580842439712786),(350,130870721258093759498174490),(353,869294245160321125),(357,136903157612697),(360,9003056068993060732965),(364,864790092891234356),(365,1031430430090764457),(366,15503556767),(370,154488296628246),(372,12483698857),(374,1613959),(375,3984960646211910934569),(379,6752323566078972657687),(380,10330568530181809758233),(381,32644834516288610958344200),(382,106115154485408),(384,454910295165706260),(385,810716108352069653),(387,1044962122311000230),(390,105015642783903),(392,102815075917974),(393,1531349230517133376),(396,136353938669688),(399,824256599484965011),(400,130870020457462092513321001),(401,51513589123186027438915396377709297671),(402,1031427681043259561),(404,31435797935126603016470548),(406,99517480665247),(407,75564985024914070546153631),(410,80273342496835),(412,1052373858783932617113202999337),(413,125906363785389),(414,108311694327940),(415,109411205955716),(416,116008275722372),(417,124804368744580),(423,69520355926840925008314536),(424,1867973),(425,1613956),(427,105015844151461),(432,968389382498336903),(435,117661570228358),(436,126457663250566),(437,126458200121478),(438,31435871731111196889497625),(439,16778911943),(441,1491011),(442,1035927981732978822),(445,11678351519),(447,1062255322732092060519150829588),(449,8560329705973257527431),(450,869287097864093726),(451,11474266673745844420628),(452,113809252466820),(453,15571124431),(454,8412526037911579992116),(455,100617260728470),(457,11474338740137988890665),(458,27986010197),(459,463926292795531305),(460,16711491737),(461,1581228),(464,99517480599705),(473,869295345343127702),(474,14363025554),(477,1265544484197007380),(478,309517654655852341340257353748),(479,3136252754899148898312),(482,1396207697397170198),(484,3800484176835083935785),(488,12953510041),(493,14496825489),(496,31435281358738545006813192),(497,11363464594523139973161),(500,12685058207),(506,31133566403654604560826376),(508,1409183),(510,1396149973305188390),(511,1031424932129742981),(513,89464975227449398050234376),(516,1062977070777794724),(519,131401304367238),(521,10330568524684251570196),(522,1062977070777532548),(524,1261043631469527057),(525,3468379734762796261407),(526,131407277514886),(527,136904701681871),(528,3800484190580992409622),(532,127558852591782),(535,1265541735216627734),(547,89766579484054497595400233),(556,127008962502831),(557,125355600846953),(558,126459139006569),(559,927828393650585630),(560,15906668716),(561,1040433780048076967),(562,1071984268622946449),(563,1130537659036631188),(566,1639370194458083372),(567,468421095859978248),(569,1121499673590669476),(571,1261043631469543441),(572,819741999438700567),(575,7674732831760427630725),(583,2048738790276218430029222100934687),(585,18135916674775919785852948),(592,711652309847171095),(612,12953534641),(615,15503728817),(616,12953510048),(618,20737335316),(627,12282380460),(628,1751936540138848260),(629,1121531005711491109),(630,1769950938648330244),(631,1787965337157812228),(632,1540287703248216083),(633,1751958533056086060),(634,1823994134176776196),(635,864796144030818462),(636,7748447747163028619411),(637,27985092628),(638,3547445),(640,11363487112520941248532),(642,3547409),(643,15504023750),(650,3514649),(651,3547417),(653,3318043),(656,99517681885329),(657,129757941997617),(659,12819292332),(662,12953452718),(663,137454926880940),(666,10957658747848140128288),(667,3481897),(668,3547433),(669,3800421139084684238868),(670,1783483730447679532),(672,1819512527466643500),(675,126455112474729),(681,12581062294478367522841),(682,257522660298858166140035997704),(686,3547447),(687,16443564239),(692,20737630312),(696,3547457),(697,80273342496875),(700,3481929),(702,229256362475570),(705,1026900988382969956),(706,80273342496852),(710,2810165),(713,100617259638807),(718,106115020202144),(722,864771401797632064),(724,80273342496892),(725,963850593599782998),(726,819735405523927094),(727,1035908187637710950),(728,684627416702812184),(730,3416421),(734,104465887043719),(736,3481959),(737,13245217146973293191193),(739,15302508644),(743,810728206269186100),(745,16711999641),(746,227057339220018),(749,16644685944),(752,1387141674270367780),(756,10957852425724613115940),(757,9150409303414520447096),(759,3416445),(761,9187541525778134745284),(762,4464580473187864035348),(766,16711868585),(770,16711999714),(782,188023401275414),(798,711649014467035166),(806,7969808679346279424133),(808,26296571794562482562048004),(810,10330469432297236119560),(811,10330568530181138620424),(812,2150190453584585897409895756611588),(815,1116976830227726456),(817,8781695141205171814550),(822,1035926876180766772),(842,8412679160296561352741),(843,9002835366219214913669),(858,13825998912),(862,26296534923593984560586772),(864,127008761110697),(865,2150158272886700134584118252052486),(867,1117020816129425449),(868,12953321631),(870,106114684674208),(872,1116972980930379896),(874,453139858071396603970599354503),(879,1687636),(885,14362984534),(890,51177306242105847302383458256748167174),(897,1878056575655387161),(901,188023401332823),(902,104465887043734),(903,103366241099909),(904,779213455983067284),(906,11363577188362450542617),(907,3383639),(909,3383607),(910,18740379517029239962648584),(911,1071984270166614182),(912,3210048751038095368212),(913,1949907),(914,2810137),(916,11437373172956055117855),(918,134702322122872),(920,188571948974100),(922,16778797215),(925,16711983273),(926,100616455315606),(927,100617260621974),(929,3416405),(933,16712007909),(934,1387138925356941332),(935,136905640345652),(943,3416373),(945,3136252766445698842644),(946,14497210528),(950,3514709),(951,810736453880905780),(952,963858841211682880),(954,3383655),(955,2941285),(956,118761215746201),(959,257522055762161382530610438152),(960,972870438983245957),(961,1121496924677243028),(964,1396149973036736550),(965,1031424932129833108),(966,27985092676),(971,127557309161648),(973,1026926273861558336),(975,130857454665901),(976,2007278),(977,113260906135695),(979,16845750444),(980,3210048751039303434262),(981,1071984268556165296),(982,22817841237),(983,16712007861),(987,12101519014403300991001),(991,1098981675453816996),(996,12101532525202183102489),(1001,3136194208104395776020),(1002,756695457309204614),(1003,1098977826827509908),(1004,1071983720074371111),(1005,180875367579668),(1006,2793753),(1007,13134550210374361849892),(1008,154487222747158),(1009,15975263202941212065817),(1011,18858287124),(1014,11437274089914821238809),(1016,1265540635704983572),(1017,10920927384338228887560),(1018,7674638263316085088398),(1019,7674624745369370738828),(1020,11437373172956055117849),(1021,2941225),(1022,22818234453),(1023,53199193175658590463164552),(1024,15973441695),(1025,16712007833),(1026,108202698242201285109932073),(1027,10920940892388331929625),(1028,2040037),(1029,16712106199),(1030,25300738068),(1031,16712106215),(1032,963857191877664901),(1033,16711868597),(1034,9150553435095270719608),(1040,56826376431345802895573132),(1042,12544812896396356616212),(1043,31435871780660139646042134),(1044,4464580457792821952520),(1047,16711999704),(1048,8781695141208258961583),(1049,463918596079403028),(1050,9261364533069014925476),(1051,27649548356),(1052,1071983720075149383),(1053,89464348029142593159110664),(1054,869299193432563872),(1056,1040432131183337631),(1060,105014636109975),(1062,124807187701924),(1063,127008962560166),(1064,2048231),(1067,9224227821401236897926),(1068,1031423832416747653),(1070,131403921899695),(1071,100617462079638),(1072,10330316306611035054088),(1073,9003029036947452944562),(1075,792721505079361672),(1076,1612345298226176038),(1078,13171443665532405186568),(1079,16711876789),(1080,93695551328666361425813529),(1082,1071984270167023814),(1083,1556652),(1086,100617461948569),(1088,125352647761989),(1089,11437373174605322436639),(1090,106115489988767),(1092,11437260579116744433689),(1093,10330559516384411435016),(1094,1098981675453816980),(1095,12953510069),(1099,8486358058452854882472),(1102,4464580457792821968904),(1104,127558852673712),(1105,13134568226422474448964),(1106,2150190453584401461496005454520324),(1107,100617462005910),(1108,104465887043750),(1109,1892542),(1111,1261030437799796756),(1113,16778715295),(1114,89464348029139843910148101),(1115,18135842874288826065534996),(1118,7637744768021773295756),(1120,1044962122311065775),(1123,89464348038150891455676424),(1124,130857454854342),(1127,19647073881740212246355976),(1128,257506036793998641153001570312),(1129,69519986937908557700579462),(1130,15503704239),(1132,11363649245956354228265),(1133,4949472500775113761823840770670740),(1134,16778797231),(1136,7895918079571503816727),(1137,906280311455140562511805857838),(1139,127005875388591),(1140,102265185853591),(1141,136905573982361),(1142,16712106137),(1143,100616455241875),(1145,16711983320),(1146,16711983257),(1147,972895731106373785),(1148,186923755413524),(1149,1531279404347858969),(1151,127558852845766),(1154,9003056068993060610221),(1156,108205871442513916022530135),(1157,89464348029149190027550728),(1158,12654934865557425012774),(1160,3837377684775725465620),(1161,463926292660912148),(1162,227054990180374),(1163,17613609726801645310645872814238875652),(1164,125906229543045),(1166,1540278906014588953),(1171,20871848040),(1174,1695934),(1175,14497210521),(1178,1044961020786090148),(1179,8486470663288824971398),(1180,119989023840511190087385094),(1182,3210048738393241862164),(1184,1914087020935282696),(1186,118761215746193),(1187,118761685926023),(1188,93091900179186579986096153),(1189,16712007895),(1190,136905574121687),(1193,2040039),(1194,16712106153),(1200,12282224790),(1205,84122639843412),(1208,1581215),(1209,27985223765),(1210,1860038328989442073),(1211,118210789040281),(1215,8560104494653659848837),(1216,66527433498644),(1217,10330361346455935025169),(1218,11474370266987869519910),(1219,15503646879),(1221,1556591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fe43487fb0fe5 0x109a1ddc3bb021d 0x249c3c443c5878a 0x14260d48868884f) (w 0xd360c1834d0801 0x1214200c30909c1 0x6a41ac836c890b 0x25d4287865686db)) (q (w 0xc842e285088a17 0x14363f884128643 0xdb2247c26b091d 0x2024370436d8872) (w 0x123e178848e8a3b 0x1252294c79f0a4d 0x73a1d3c3a7047e 0xf0c1e2425584aa))) (q (q (w 0xd643e4435586aa 0xe161c286688787 0x6c61ac84f10361 0x6c21e2c1bb1151) (w 0x7720d8c7170eea 0x63c1d0824d0ffe 0x576032815d00d6 0x230421181f7039d)) (q (w 0x133c26e84ab09a6 0x2442126c30508f6 0x1072278c181087e 0x129c26d83cd128e) (w 0xf5c26284c70946 0x14fe23e88748a57 0x245a2a1c4a70799 0x97415245498346)))) (q (q (q (w 0x9ac05280ab0a92 0x14543b6837e84bb 0x5fc1a5876286ff 0x1536118883c8a2b) (w 0x17ea2b0c94706d1 0x18222b1c1470286 0xd24451456580aa 0xe7400783688acf)) (q (w 0xcfc1a083cc8adf 0xf2e1e5836a8aeb 0x15ee243835f0845 0x15fe28380450509) (w 0xf321f1c2d707c5 0xbac29a44b38966 0x12a40c0885703aa 0x202426286d90946))) (q (q (w 0x10e43048145048e 0x46c337804700c2 0x18fc4a986db0f02 0x25ac070858501ce) (w 0xf7437182d301d6 0x39e0b081d90d0a 0x91c02b853503a9 0x160613e84c88a6b)) (q (w 0x39e07383d10d55 0x8c40e281610231 0x131425482af0562 0x39c157c3dd0732) (w 0xd3445240e792a6 0x152c2d9890b11b2 0xd3621883f30a62 0x22c1c587a303c9))))) (q (q (q (q (w 0x9941d8816508aa 0x11c02c85650cde 0x143c459863f0cae 0x39c3108359122a) (w 0x13fc48a834c87a3 0x128c4aa866f00b2 0x1b7435d82d307a2 0x1b8c1ac80e70c42)) (q (w 0x83c355434d8db2 0xb94086434d869a 0x13fe0f5889687a3 0xf440a1863f062e) (w 0x19bc02c888f0d56 0x1a1413b84b912aa 0x10440738621069a 0x32c4b0863e869b))) (q (q (w 0x39c310834d0186 0x11343d78122869b 0x11364a986da8247 0xf641f7434d869a) (w 0x161e27285a48acb 0x12fa2c7c0a91271 0x120449b4597886e 0x12b626f84e1095a)) (q (w 0x153a1b4c39d06d1 0xce6135854b0672 0x23ea2a7c58d1239 0xfba2a9c1810aa6) (w 0x51c4c1458d82b6 0x168e18284e08b43 0xf4a2d3c3d70799 0x13d22d9c3d901d2)))) (q (q (q (w 0x222a2dbc0a7015a 0x1f7447c45bb80b2 0x88c21144138826 0x11ec22584ab09a6) (w 0x6e40ee422390a2 0x3ce24d80f28b8b 0x16aa0abc0eb02ad 0x16aa24dc0e101d6)) (q (w 0x13b202dc06100b6 0x153c38a4061814a 0x14402581b089db 0x6c61af853e80a3) (w 0x1ea2286c26b0a19 0x43229fc1a906b2 0x12e02581af085e 0x231a217c5690e99))) (q (q (w 0x274094454f80b2 0xb3c2a44569812e 0x174613181de8b97 0x175e135833911b1) (w 0x1fa2ecc3970d15 0x150c343407f8476 0x1a1426d8397083a 0x1a241ee88ed0946)) (q (w 0x1994401800711ea 0x8ee2e9868b0732 0x173a20ec4490bb1 0x129c1e7894701c6) (w 0x8ee11d83dd11d6 0x8ec34383970d09 0x23d434485d30d16 0x73a11dc3990cca)))))) (q (q (q (q (q (w 0x58c13342398472 0x10e42e1841682c7 0xeac001426787e6 0xc2c4388634879f) (w 0x113c260441785d6 0x170e1eb88f28983 0x126424b82150471 0x128c46e4239857e)) (q (w 0xbfc264852c8bb3 0x176425184df05ff 0x59c12983328993 0xcc22ecc68f0986) (w 0x1a3c261816704a6 0x13242ec829f0612 0x60c2f488b4853f 0xcae2c0832a8993))) (q (q (w 0x131c12986cd0379 0x10b4126415f82be 0xa7c00084370d16 0x11ec20081c2837b) (w 0x1a2c0de81b30afe 0x421e838d086e 0x15920d9c1c9053e 0xa0dec31d0ede)) (q (w 0xf3c0de424d8902 0x13820d9c1b30d0e 0xcc20dec305049a 0x19f420b838d82ce) (w 0x165c2f3855d037a 0xa7c34581b30c2e 0x6f412f839a837b 0x227409f819e837b)))) (q (q (q (w 0xc2c33e86350192 0xe6c27081f3060a 0x133c23d844100b2 0xa7c0d98617037a) (w 0x6ce2b783d2833f 0x1fa0dec0fb07a9 0x15fc1b3407f8746 0xc5c33e43678a0e)) (q (w 0xe8e06580d10c6a 0xfba0d8c4430361 0x1b445e43d3879e 0x100627286e287df) (w 0x182012c02506a5 0x134c17440618156 0x1612174c49709b6 0x8b220bc0eb01c2))) (q (q (w 0xa52105c2bf0416 0x1c32116c277057e 0x12ec04d822d013e 0x223404b870c8137) (w 0x26c25a82c1058a 0x26e25d827707ee 0xfdc0df8905039d 0xc7a04fc09b0976)) (q (w 0xa620dfc09f04ee 0x12ec0cb8407042a 0x26c04f81bf0452 0x218a04dc27707ee) (w 0x11c414c81cf076a 0x12ec0cc840701b6 0x108c41881c1067e 0x26c13b83f7084a))))) (q (q (q (q (w 0x12ec482409f88f6 0x6fe1b283828333 0x6fc04d800b067d 0x27c47f835f07ee) (w 0x1f5c1c7409b8886 0x9f41ab409f84ee 0x70602183ca837f 0xf0a114c0ef0935)) (q (w 0x82c11c422d8872 0x1d60a680748473 0x153a128c4bb04a1 0x91c02942c58872) (w 0x2c6058851480a7 0x142025c0cd0095 0x10d437f405180b2 0xc0e181862e863f))) (q (q (w 0x64416d84630ba1 0x141a16dc3f70332 0x3c0058365867e 0x8ac21243838022) (w 0x171a115c4ab0f4e 0x1e7c1d583830876 0x79a1c1c42d08f6 0x41c0c683530042)) (q (w 0xe0c2a3845d04b6 0x11643d34021885a 0x88c42884e108b6 0xeac1d2410788f6) (w 0xba41d5800e8707 0x840838547085a 0x10d401f42e98002 0x8dc132807a876b)))) (q (q (q (w 0xed41d583a5092e 0x138404782e906d6 0x41c2a3842d0782 0xed203dc0010042) (w 0x84083807b0902 0xeac2e340018002 0x1f603e82ac80f7 0x36004800d00d1)) (q (w 0x1adc35580010d59 0x41e05f8290811f 0x253211bc5d3055d 0x128c47642af889e) (w 0x136c1cf803285d3 0xba61ee877905d2 0x1be21b5c74f0989 0xabe0c084eb055e))) (q (q (w 0xc0a1cfc7310c39 0x1b8c25e872d1006 0x1bba1d2c67b08aa 0x12dc440839f0bfa) (w 0x15842a143b58dc6 0xf2e1cc862e8787 0xed61d283b50cf5 0x2472063c3d7018d)) (q (w 0xd5638b897506aa 0x9ac2ca858b0aba 0x1bbc0b486a511f2 0x1be43a784a5018e) (w 0xf2c22a86e3096e 0x19ec1d283b50dfe 0x5a62fe867a818f 0x162a1d2c4310111))))))) (q (q (q (q (q (q (w 0xdfc47c855b0276 0x1294401862f0606 0x12dc37c84bd0e5a 0x1d3c13586e308aa) (w 0x1bfc01e86a50dde 0x19ec0638169076a 0xf41d286fe818f 0xe6431780d10d4a)) (q (w 0x31c06185fd0dde 0x1c1425b86f90dc6 0x255433d403d8cf6 0x164285403d807a) (w 0x4ee21f883a818f 0x5f429985b50fbd 0x127c13885491216 0x5a621f82a3054e))) (q (q (w 0x192a0bec9730aad 0xf741b5812f05d2 0x12243d342e982fa 0xbc26f84e103f6) (w 0x5a41ad84f505d6 0xf8405680a70dfe 0x3441b680590826 0xd240be82e90c5e)) (q (w 0xf43698705087e 0x1bfc20f836682fb 0x1be41e0803d06da 0xf7426042e982fa) (w 0x1be425b82e90c5e 0x127c3b1417d82fa 0x123416542e989e2 0x131425184db098e)))) (q (q (q (w 0x1bfa165c16107ba 0x14ac377882f06da 0xc0e165862f007a 0x12dc3a785530df1) (w 0x5f429586ee874b 0x6cc2c6417d8dc6 0x1ae406180c90c96 0x14dc15782c48367)) (q (w 0x9ac0d982a50ab2 0x1bbc1eb88130d22 0x5f4165862f06da 0x6ce01e81a90822) (w 0x143c22283f706a9 0x2bc2dd86f9070e 0xabe068826b0aa6 0xccc01383570521))) (q (q (w 0x28c17181670106 0x1a4410886f90826 0x1bbc37183a5055e 0x6cc37f830307ae) (w 0xf40e4817d0d72 0x1bfa013c2cb0c5e 0x30c08084211082 0x240038275013e)) (q (w 0x1e0c0ce829502f2 0x9dc3a786ef0146 0x1bfa041c6f90d22 0x16442bc822d101e) (w 0x1be4440808311f2 0xb2c317803d0392 0x1d3c37183d70dde 0xc32041c0270d4a))))) (q (q (q (q (w 0x32c386864b0676 0x192a0bec62f0186 0x68432b860f047a 0x1ae442e823f048e) (w 0xb8c13a81d503a2 0x28c3c1829502f2 0x1c5c28785310216 0x1bfc21c817d0c3a)) (q (w 0x1d3c13b80830136 0x16401386a50d22 0x1bbc165862f007a 0x1c942dd402787ae) (w 0x1f6c11640838c3a 0x22cc257823282fb 0x22040c082e88367 0x9c05788090df2))) (q (q (w 0xb2c317803d0dc6 0x165424f87e2804f 0x2bc0c088fb09e2 0x18bc01e836b0423) (w 0x1b8c37c80270596 0x1d8a013c02711e6 0xaec2be403d8652 0x13cc2748271018a)) (q (w 0x5c10381850a3e 0x16d41f9813d1146 0x6160b0811a802f 0x1c22103c4af09b5) (w 0x2342116c0270002 0x1260d580cf0092 0x9dc05f80b7045d 0x8f62518466819f)))) (q (q (q (w 0xde2157c7650065 0x136a15dc1d3074e 0x1641fa8179047a 0x1db447c42e98692) (w 0x15e415d43038b72 0x23e42ca85910a72 0x28c181856708d2 0x154c02c868705d2)) (q (w 0x6a41a483dd0c46 0x23e215dc8090dca 0x16fc14887430146 0x11d4241811d04ea) (w 0x1a1c0bc84390576 0xfec20884570302 0x16f42d5411d8392 0x9d406080b9062a))) (q (q (w 0x47434d878308e6 0x115c0c0868702f2 0x4760e483fb0822 0x130a15dc0b30c81) (w 0x12e421f813d023a 0x40c1ef82110d0e 0x203c37383030692 0xf7c10886870972)) (q (w 0x724161411d8206 0x1ab405786870146 0x684436813c8587 0xc3442082ad0dce) (w 0x1f5c0bc82751022 0x1e0c04f8295033a 0x12e41fd81c904ee 0x9042a48806827b)))))) (q (q (q (q (q (w 0xba61d4846e833b 0x29c02c810502d1 0xdf41744105815a 0x43406480930702) (w 0x15741a48247020a 0x14640b985890a2e 0xbc05680a709de 0x10fc02c85391216)) (q (w 0xec445040938b6e 0x182c32084490a42 0x51c0a186e70dda 0x201c19381a909ca) (w 0x133413882bd0126 0x1a1c374802f033a 0x14e448585710422 0x2b4053843f00b2))) (q (q (w 0x1bb2049c6bf0b6e 0x41634d813d09ca 0x40c1a4843f0126 0x28c108868700b2) (w 0xb340ce81048127 0x1ba435f85b70126 0x84434381030692 0x10fc02c85391216)) (q (w 0x24e05680a70146 0x4f434d80cd0645 0x28c04984e50dda 0x1640818349087e) (w 0x145c2ae82110d0e 0xf6c30540938a72 0x47408785a1027e 0x1bbc28b80590126)))) (q (q (q (w 0x24c2ca88f88127 0x1a6c06482ba819b 0x43c085813f05fa 0x1ab447c85950a2e) (w 0x8443438059019a 0x4162ca87ac819b 0x24e06682c30126 0x12ac1e7852909b9)) (q (w 0x1382066c60508f6 0xdb4345411d8746 0x217444b413d92a6 0x5ce2db83b882d3) (w 0x125a0cec359050d 0x180413283b1049a 0xa7c33f845508ee 0x167c28b80d1097a))) (q (q (w 0x8ec30b819d123a 0x10c4345419d8cfa 0x67439d86890246 0xf043468685002a) (w 0x48e1308254802b 0x202066c4490199 0x74c0c481a5040a 0x20629c850503aa)) (q (w 0x167c240811d0c39 0x13bc29285030102 0x1a0405680a70b6e 0xe4421c804900b2) (w 0x1243f3810e8093 0x1a2c02c8003072e 0xa7c33f8147048e 0x543328617097a))))) (q (q (q (q (w 0x1f8432b40498476 0x9841f740818196 0x1d60ac80750006 0x21c24587d50811) (w 0x1ac00d847f0706 0xe5c2e780770d12 0x70407b80f10006 0x18040ac83d300ea)) (q (w 0xf3c04086350092 0x12f414f867f0d0a 0x199411d861700b2 0x334345866d002a) (w 0x5420e86648037 0x1a1400d844f0d12 0x6c09e867c8037 0x54332823b0c2e))) (q (q (w 0x12043d0880a802b 0xe00a86870006 0x150200ac4a70785 0x9410b401b8b6e) (w 0xc16c868e8093 0x20601d81c680eb 0x1a1203ac0750d21 0x97c0a88087848a)) (q (w 0x21a066c0750736 0x1d0c1e780cd08a2 0xc34784bf0bbe 0x1d4342819f0cca) (w 0x1d4010839a810f 0xe04380030d1e 0x1d602a81411139 0x1382043c0990005)))) (q (q (q (w 0x1bac240848505fe 0x1bbc27280cd8d5a 0x4f604986d6823b 0x6620a8c23509c1) (w 0x27a0acc3f70886 0xb040e74189894e 0x1bbc11686e2833b 0x9ac19c828c833f)) (q (w 0x12a4251832e834b 0x75640486248383 0x2032102c32b069d 0x436f423b815e) (w 0xbf400142458dd6 0xec01c82b2849b 0x1b9c00086da8073 0xa1e447800284ab))) (q (q (w 0x1b5a146c7af0005 0xd6c361429f869a 0x34c35e83e507ce 0x9ac14e83730836) (w 0xaf643780028577 0x1e32161c48709c1 0x4bc15d8557068e 0xdcc16b85ca8577)) (q (w 0x19ba16cc289053a 0x34447042e98692 0x4f609e86e485fb 0x1c7217fc0c90ca9) (w 0x13b433843038286 0xb64152430d8cde 0xb66135855d09fa 0x47a112c2c90449)))))))) (q (q (q (q (q (q (q (w 0x2141e380950262 0x97428d850d02fe 0xa741b9853d0a82 0xa940d187f90e2e) (w 0xf8c13580d10e36 0xdbc00a408584d6 0xc200ac4a30a86 0x2561ee87790756)) (q (w 0x18cc069815f0cd1 0x19d41ac83dd012a 0x89a04ac26b12a6 0x12dc33982370186) (w 0x19d404a866711da 0x2561ee82bd12a6 0x30c06581b30c65 0x254c33a883312a6))) (q (q (w 0xb2098c0af023f 0x28c05780030972 0x168a016c615023e 0x254c182820504ae) (w 0x57e1718002823f 0xd2c2a884f3030d 0xe7c1bf81ad05d2 0x2bc16782d70f52)) (q (w 0x19dc337830d045a 0x19c41ac80d104d6 0x59c04c8003030f 0x199a04cc9530cea) (w 0x19ba04cc099023e 0x19c404c8615012a 0x11c422b40998a56 0xe741af81f7092a)))) (q (q (q (w 0x1d60648074823f 0x223c00180af1051 0x1540a080750cce 0x19e4337839b0042) (w 0x24b401841678132 0x6bc00d41b3860a 0xa1433a401b835a 0x1eb400d81a10ce6)) (q (w 0x222415382710772 0x15743a1833105d6 0x32425f85e70bbe 0x17fc0b781b30cce) (w 0x7ec33b866b02ce 0x19bc1cd802104be 0x1b22010c0990cf2 0xc740108633070a))) (q (q (w 0x5b43b280308043 0x19c4010861507b2 0x26433c866f0002 0x19bc04a86708043) (w 0xf744a984c5002a 0x4c40c38666802b 0x19bc26284b90006 0x185433889530cea)) (q (w 0x80426c4015802a 0x9c400d82d5064e 0xbc44418153093a 0x15742b8814301a6) (w 0x16642f7859f0a2e 0xc200dc359123a 0xcb4290806d117a 0x59400d863303d6))))) (q (q (q (q (w 0x167c28b84770bfe 0x61c068891d0006 0x26433486770cd6 0x19bc4a9867506b2) (w 0xb4333401b8ce2 0xf7433786150036 0x14ac338867b002a 0x13940108668802b)) (q (w 0x5600a86790cf6 0xa00dc0bd0005 0x9ec00140218e1a 0xc62518834805b) (w 0xa04ac0d90a7d 0x654001409985ce 0x34e0c58002817b 0xa098c2930005))) (q (q (w 0xa6c0014167852e 0x62e14a8002830f 0xa0cac2e10005 0xa4400141b38532) (w 0x81638780028403 0xa060c0c10005 0x2dc00140b98172 0x2fe05f8002816f)) (q (w 0xa12bc4b90005 0x63c001425d8976 0x9c613b8002831f 0xa13bc2790005) (w 0x644001427985be 0x65e0cb80028323 0xa0cdc2810335 0x11cc001427b8f7e)))) (q (q (q (w 0x9d613a80028503 0xa148c7830005 0x21f400142938b3a 0xa5e3eb8002852b) (w 0xa0a4c1490005 0x2164001429990be 0xb3e42680028537 0xa050c0a10005)) (q (w 0x16f400142d587d2 0xb7e46d800285af 0xa170c9190005 0x13e400142e392fe) (w 0xba63c5800285cf 0xa186c64d0005 0x229c001432387fe 0xbde17b80028653))) (q (q (w 0xa09bc1370005 0xcb400140918122 0xc9619280028657 0xa15bc2b70005) (w 0x944001432d8742 0xcbe1e2800284a3 0xa0aec15d0005 0x76400140b38166)) (q (w 0x55e0ab800283b3 0xa04dc09b0005 0x27c00142db85b6 0x6660cc8002813f) (w 0xa11ec23d0005 0x1a5c0014107820e 0x33e06780028663 0xa0c4c1890005)))))) (q (q (q (q (q (w 0x474376400382b2 0xcce22686e082b3 0x1342015c0bb0055 0x117a19cc31d0ee2) (w 0xcba19dc00f0016 0x9e40d9432f856e 0x54c35b427984ee 0xa8424f88048697)) (q (w 0x179c2ee855d0eea 0x10ac1af86b48543 0x214427088490956 0x622111c47b0446) (w 0xa820c4c8f701de 0x262c14142a18352 0x1774150877505d6 0xa8610786a28507))) (q (q (w 0x3560d380d50549 0x1bba0c2c3dd0309 0x2ec0c241a785a6 0x128c25488568177) (w 0x51429a88ed05d6 0x1bbc320869505a6 0xce400282910d5a 0x7c00e800707ba)) (q (w 0x23d4004805b0c16 0x2ec03186710872 0xfd2002c9530dce 0xaf436b86950692) (w 0x254c37380050d36 0x18c338804707ba 0x1605d88f50dca 0x8da004c1a70bad)))) (q (q (q (w 0x19c4004869b0452 0x1b9400289530dce 0x1bb40ec86ed0732 0xbcc17a81cc800b) (w 0xf2406a81a508d6 0xe6433882ef0726 0x9ac36b87350c82 0x131415e84a30dde)) (q (w 0x1435683390d36 0x1b9c35f86e90dca 0x23d437683dd12a6 0x2608e80058dda) (w 0x2ca00fc01b0235 0xbf434d405b82b6 0x65c20440b388f2 0xa1437e40bb88e2))) (q (q (w 0x6ca06ac1a10352 0x6ca05ec099017a 0x2bc20c411b832e 0x56e0fe85e0823b) (w 0xee20c2c1970069 0x254c01f41a58b1e 0xbcc394403f8bb6 0x9c415b82ac834f)) (q (w 0x7661928014839b 0x4a211bc30504e5 0x49400e8495042a 0xdc006806900fe) (w 0xec403687f5011a 0x36091812b027e 0xde055804f0775 0x52027c0af116d))))) (q (q (q (q (w 0xb6c2c1406983ce 0x110421d85af002a 0x21a03fc42d086a 0x98c00a408782da) (w 0x48e0c88014811b 0xb605b802d02cd 0x1b420b3c30d0c19 0xb1a071c0e301da)) (q (w 0x12bc0c540ed84ee 0x17c00a416d8946 0x62e22a801480bf 0x6460ba82531005) (w 0x12520f3c3990029 0x78c00a421588e2 0xd9c26787aa83c7 0x94e221850708f6))) (q (q (w 0x190210bc25f042d 0x9d2131c1431166 0x9ce13882ad036a 0xa4631382950c89) (w 0x1384216808902d1 0x431682570986 0x188418b862904e2 0xc5c01080fb0c46)) (q (w 0xad40a881c48113 0xc5446940fb84e2 0x1b5207dc27101f6 0x1b431682810412) (w 0x9c429382370132 0x544496800e82a3 0xc3c006415181f6 0x5142fc82d70a4e)))) (q (q (q (w 0x2082006c0890c22 0x7d404c806d0ad2 0x5a413884e682d3 0x4fc0a8800d026e) (w 0x18440a285f90c5e 0x274076400d8112 0x8140b681cf0b62 0x8413981b502d2)) (q (w 0x3b609b82b7039a 0x149c12c80d30b89 0x3b40dc805d055a 0x18440a285f9001a) (w 0x3609f82710112 0x1760f980d30659 0xe2413287a302d5 0xab4070815d00ca))) (q (q (w 0x9c402e85270292 0x1760068157052a 0x45410d82ab04e5 0x2fc0c78063020e) (w 0x18f2044c13f04e2 0x82076c013028a 0x3b407080b7056e 0x1740ab82950112)) (q (w 0x4324405d801a 0x25dc1ee86410c7e 0xca40e280450232 0x7ba022c2950532) (w 0x190c29382ad0342 0x190431e8323030e 0x30c07780eb01c2 0xa541388291008a))))))) (q (q (q (q (q (q (w 0x2260b386d0808b 0x2de20b830d0c11 0x4305830d0b55 0x3bc15e8089016e) (w 0x22044c0e101d6 0x242205bc00d01de 0x61c3ba86d90a4e 0x165c20b85dd0646)) (q (w 0x3bc13882550002 0xd440bc802a81db 0x1bf412886f70842 0x3b4368860d0dc2) (w 0x44408983dd016e 0x1140a280150112 0x3ac061813f00ba 0x452015c00d01c2))) (q (q (w 0xca40e2803b0036 0x3402e802b0532 0x1cc3fb400d827e 0x149c036800f075a) (w 0x8cc2b180fb0042 0xae006813f04e2 0x6e40c380b90c79 0x1cfc1588149056e)) (q (w 0x50c138802b0042 0x128c13d4021801a 0x6d419580d309be 0xc5c1388273055a) (w 0xc5c13884fe8057 0x28c419402b8056 0x9c431f84e702d2 0x11632286410186)))) (q (q (q (w 0x5a4293892d0015 0x3d407e863d0182 0x840158563008a 0x3609f800d0286) (w 0x7d42974021930e 0x8c094816d11d2 0x6c473832d04ea 0x136a011c09b04e2)) (q (w 0x104021842b0956 0x4fc23d80230202 0xcc2011c021001a 0x112c252822f05c6) (w 0x6ec13886c101ba 0x802011c00d0046 0xc5429382750e22 0x4424384e28057))) (q (q (w 0x9d2020c2df0946 0xac020804391aa 0x8c04b809d065e 0x3404d813f04e2) (w 0x121c26984e28047 0x1ac094800b024a 0x17e411b802b8086 0x18b42d8862f026e)) (q (w 0x254c09f8143028a 0x3bc07e80f5001a 0xaa020c0210046 0x158c06081690a4e) (w 0x3f402086110c7a 0x8401180ef01ea 0xcea010c00d027e 0x1c8c13083d5023e))))) (q (q (q (q (w 0x8e23d8953006a 0x8c32080010c7d 0x254c0a185630c92 0x3401089870122) (w 0x18bc11b88aa8047 0x344a980230c5a 0x4942af80108047 0x6c196809f0e22)) (q (w 0x5240fa8299052a 0x4fc00680210046 0x19240a1862c801b 0x8e07483d48043) (w 0x702015c27100f9 0x6740b64041829e 0x10e25784a3052e 0x52022c25b0029))) (q (q (w 0x114c00a405d81a6 0x1ce228801480d7 0x5203ec44b0029 0x93c00a408984ca) (w 0x19603280148123 0x52031c0630029 0x76c00a4097831e 0x27e0da8014813b)) (q (w 0x5205bc1b70029 0x63400a40d38376 0x3a60c9801481bb 0x52075c1d70029) (w 0x77c00a40ed8372 0x3d60ee801481df 0x5207dc1e50029 0x7240e1401583c2)))) (q (q (q (w 0x41e0e4819a8203 0x3409f824d0b49 0x16c402c85bb113a 0x179c28b80c30452) (w 0xf543688585097e 0x113c1e08341067e 0xf52088c42d00e6 0xf641a0833f01fe)) (q (w 0x16a2088c5750222 0x113c368811989ca 0x47c4b885a4823f 0x7c421341118222) (w 0x9742c289490e2a 0x5e40fe821d0816 0x15cc0d482c50806 0x157402c833d0686))) (q (q (w 0x1dd42f384fd0a72 0x47e2d484bf0bba 0x16c408f81bd0b59 0x18f40888341067e) (w 0x18f41a0833f0046 0x102a011c3650b5e 0x10208fc25d0246 0x102c204847103f2)) (q (w 0xb2416981790b4a 0x9ac05785f5085e 0x6f42d885ad0b0a 0xd0c011811f0b66) (w 0xd0419f85a9067a 0x16ba011c63d0222 0xcfc21a80418a0e 0x1d2c36840238046)))))) (q (q (q (q (q (w 0x8e0888023024b 0xf541e683d901fd 0x139436840ff806a 0x44412e85a9129a) (w 0xb1401585ac8253 0x7440d0884f0b5e 0x102c0bc8199067e 0x44419e834304ba)) (q (w 0x169404385b100b2 0x165c368402b8252 0x178c283828d0b5e 0x44419f802b0a6e) (w 0x102c10981068057 0x1612043c4b70be6 0x21c36885970476 0x4440158343067a))) (q (q (w 0x41e1ec85748057 0xcfc020802b0b62 0x3fc06e89348057 0x4441a0833f067a) (w 0xaa011c0230256 0x492011c0230882 0x1f7a011c0230222 0xae1f988690eee)) (q (w 0x402020c17f04d9 0x1cc08f40ff8462 0xe2408382448203 0x41c0f386d0820f) (w 0x41c1ee86d08223 0x41c26386d0823f 0x47c15e4125823e 0x86208fc1070da2)))) (q (q (q (w 0x89c01e80c30146 0x254c2d785850692 0x44408f8181085a 0x1b44092844f0b06) (w 0x169c002403d820e 0x1b441a0833f007a 0x8442d8403d820e 0x113c0434107807a)) (q (w 0x41c0118582810f 0x12fc21d8582820f 0xf42d8823b0046 0x41c0c5894a8047) (w 0x8e2c280230da2 0x30c06583b30c79 0x130c2c184a9044e 0x16ac01e85b11012))) (q (q (w 0x254c2d785850046 0x1c8411284ec820f 0x2341ac81070b5a 0x161405780230b56) (w 0x16bc0c5803d0b62 0xd64276410792a6 0x8c2d589530b5e 0xf42d8858505a6)) (q (w 0x14410141118b52 0xd2438183590b16 0x160c21888f907e6 0x41c2d281111012) (w 0x2bc19a89530b5e 0x16c401185ab0b0a 0x42d54107807a 0x160a011c5850046))))) (q (q (q (q (w 0x1b4408380870422 0xd0c19e85850046 0x99a011c03d0b62 0x160c1a482270b26) (w 0xdb42d682711012 0xd6401e85b10046 0xa32043c9530b5e 0x21e01180870316)) (q (w 0x1612083c18b0985 0xa1c2d24087810e 0x21e04386d08223 0x8c12b880b0b55) (w 0x1692043c6d1010e 0x16c444e84e500fe 0x21c2d48023007a 0x138423d84ac80ff))) (q (q (w 0xbac03f80c3023f 0x46608c808680ff 0x4642d2830b023d 0x1c7406180c90c7a) (w 0x1fe03f803d0b62 0x157400b83490b09 0x20a42c185e70bbe 0x6bc21a8101097e)) (q (w 0x15cc19a81a9035a 0xf42d88343067a 0x5e03f80870046 0x16bc23d833f0855) (w 0x1fc0d08343002e 0x16a42728110802f 0x5c2d680870046 0x5bc14981fe802f)))) (q (q (q (w 0x16402a808d0026 0x16a400b84e50b4a 0x21c011803d0b62 0x4c0af8162802f) (w 0x8c01e85b10282 0x4c02d863c8027 0x21c2c38023002e 0x404340138b52)) (q (w 0x4e2c280130b56 0x5e044816510cd 0xf602280dd0029 0x2f202dc0990365) (w 0x1fe25784a30182 0x2f638089530df5 0x254c31381910d61 0x11404881ce8203))) (q (q (w 0x27447780128123 0x80204ec06300be 0x78a05fc0bf012e 0x130a088c06906ea) (w 0x3ea035c4b700d6 0x46615982b1037e 0x9f4159809f039d 0x21a08fc38f0a4e)) (q (w 0x1cfc39e827f01da 0x6ac48680d6810f 0xba206bc3590872 0x3a40f141258246) (w 0x34c03e80fa8253 0x90401783fc81f7 0x4640f141378486 0x4fe40685968233))))))))) (q (q (q (q (q (q (q (q (w 0x2de03e80b7060d 0x242067c0cf0311 0x50624884950d8e 0x1cc23880450931) (w 0x5461d58032829f 0xaba02dc18500b5 0x55e27283d902c2 0x6627280191301)) (q (w 0x11c30780890029 0x1fb417f80750342 0xd41fc86a50c96 0x13940398123029e) (w 0xd740b98136802b 0x15740d482830806 0x177c3a185e70a72 0x6ca03ac059097e))) (q (q (w 0x7cc41480a304ea 0xd40068271030a 0x5402c80750d4a 0x139438286d304ba) (w 0x12fc2f385170aba 0x1d64b986f8802b 0x6403a81510029 0x55c31784bf0bbe)) (q (w 0x139420086ff063e 0xf6449786b4802b 0x10d40bb4019802a 0x9a43fe81b280eb) (w 0x18e417582391112 0xd41fc88770d26 0x9740398123029e 0xb140bc823c826f)))) (q (q (q (w 0xd20a8c61b0d26 0x28c257815100b6 0x1ad4240813f09b6 0x4dc30d807504ba) (w 0x179c29c855d00ea 0x10d425f85df0e86 0x1d0c189405b8c36 0x16c1d586b480eb)) (q (w 0x6425f85df00ea 0x5435586b1086a 0x67c272808e802b 0xc6a00ac4bd002a) (w 0xf5411882ab026a 0xcc1af842b0706 0x1c8c27084ab09a6 0x5423d819f10a2))) (q (q (w 0xce35a801989ca 0xcc1af822307a9 0x12f423d808f0e46 0x8aa00ac019002a) (w 0x6623d88a10f3e 0xe6c0f9825f0a59 0x14b200ac0150067 0x1b1a02dc08d0612)) (q (w 0xeac2408497042a 0x4d6046838c80eb 0x4a042c1a70109 0x2e008800f0016) (w 0x3e02f80630045 0x46106821300d1 0xca2011c27f001d 0xcb207ec0ed01fa))))) (q (q (q (q (w 0x24bc005413780ba 0x24b4005413f87b2 0x1de03b800a82a3 0x1cc00583ab0f2d) (w 0x576240849482af 0x105209bc1370655 0x33c4bb416388e2 0x7e0b0801e819f)) (q (w 0xc3c007809101f5 0x1c7c33182ad01c2 0x3ee23d807d01a6 0x2144255857b0015) (w 0x36c13c81ce82cf 0xc091825d016e 0x7da05bc07d07ee 0x200416e88c90122))) (q (q (w 0x46a0b4c07d08f6 0x33a04cc25d0132 0x1340a540cf87b2 0xa142bf80fe809b) (w 0x98403a800a81ff 0x3e607c83608237 0x22a0b3c07d02cd 0x2a03bc14d00ee)) (q (w 0x1de0448077075e 0x1361b8804d06ed 0x43c301804700ed 0x12420440778832) (w 0x126022847101ba 0x47a045c0b5021d 0x18c071410f902a 0x1834037886081c7)))) (q (q (q (w 0x5ae05787e6829b 0x1a8c06487e70b75 0x74a0b6c62d015e 0x11c00b416f914a) (w 0x534064806d0216 0x25c40b5839b0c92 0x1adc31686e1015e 0x192200bc6b70542)) (q (w 0x1b840b6806d92e2 0x1adc10780170d6e 0x125c24085da802f 0x47430683b10112) (w 0x1b8405784fb0a22 0x42e316801700e6 0xef42ed846902b9 0x1bf41d880890862))) (q (q (w 0x144408e81670c1a 0x1b8405783490e06 0x42c37b870905a6 0x22ba085c62d002e) (w 0x576370814d8fce 0x183400581b10235 0x840a381eb06f6 0x2bc108815d0dee)) (q (w 0x18b400b810b0dc2 0x5841ec83188217 0x39c34c410b8216 0x5764b8864281cf) (w 0x206077808100d1 0x59e37882110db5 0x5ae34c82110d39 0x1da085c52b0215)))))) (q (q (q (q (q (w 0xb941a540778a22 0x42c37680cb063a 0x21638d808482db 0x9ac068804f0dc1) (w 0x18b408586ed0d46 0x13e00b870905a6 0x13c0b9c31702a1 0xec41ef8944809f)) (q (w 0x42c02781470c1a 0x10a2027c0170c5a 0x1f4069847b03ee 0xd402283d10dfa) (w 0x143c38d812f0d46 0x5c31680cb0cae 0x882097c10b0dda 0x4bc03783b102ca))) (q (q (w 0x42c02786490042 0x101a037c0170c5a 0xfdc22184710f42 0x60437e86f708f6) (w 0x1641dd816d02f2 0x1d7c04286a3006a 0x1bc17c850f0a22 0x8431686490e02)) (q (w 0x1bb400b82d3009e 0x1b8200bc7090216 0x5e3168017015e 0x34c15880230231) (w 0x2340ba402380fa 0x1022027c0170d6e 0x37423881c705da 0x175201ec073007a)))) (q (q (q (w 0x5042c5846901e6 0x176c1f587ad0902 0xf437b83f30862 0x1bf40b08311039e) (w 0x192400b81eb02d2 0x13c16987010576 0x1b8411686a304d6 0x4a201ec10b0dda)) (q (w 0x89c0e386f700e6 0xf406180df01ca 0x5c0f581690dfa 0xb4c38082bb0c92) (w 0x13c08586ed045a 0xbea01ec6e10d46 0x1bdc234842d0692 0x103c0a78141092e))) (q (q (w 0x4e41f58091039e 0x19408981210622 0xf4023800f00be 0x1bf41ac81eb02c2) (w 0xaec324801702d2 0x13c11682d30e02 0x42c37686e10d46 0x13e49785da807b)) (q (w 0x1bda01ec017007a 0x3d403981791226 0x28c32f80ed0232 0x47c0228161022a) (w 0x5c01e80230dfa 0x11401a40238dc2 0x1bdc03980e900d2 0x17ac07d86fd044e))))) (q (q (q (q (w 0x5c01e80230186 0x8e08586ed0dc2 0x3ac0b1838b0bb5 0x9fc08f809d0562) (w 0x8c007806301c2 0x4e2007c017007a 0x1bda011c12700f2 0x11a4216844304de)) (q (w 0x3c23e8495092e 0x2a416c8104807b 0x94c37b81810602 0x8b4380853f0dfa) (w 0x1b84351826b0162 0x116007810b0dda 0x1a8c02280d900d9 0x197a022c10b0dda))) (q (q (w 0x25cc37b40238046 0xa8c37e855701fe 0x1a8c135800f0a7e 0x196175810b0dda) (w 0x1bdc07f85550df9 0xbac351800f0efe 0xf601e807480db 0x454023806d047e)) (q (w 0x73c3cf842d0046 0x13c1f581eb0622 0x19242ed8481125a 0x1adc38082d30576) (w 0x3c00b8161008a 0x1bb4370822d0d46 0x30c03240178216 0x1b842ed892d002e)))) (q (q (q (w 0x4ec1a48446802f 0xe540184023887e 0x1bdc2b6817908e2 0x51401183270a6a) (w 0xb4c0078057048e 0x192410786b70e12 0x24b417586e102e6 0x12043cf842d09b6)) (q (w 0x176c1d58017006a 0x1834130803c8047 0x1b841d580350046 0x3e00780170bb6) (w 0x1aba00bc17f006d 0x1aaa011c6250322 0x188a01bc6210322 0x9ac04a4005800a))) (q (q (w 0x21c0788012807b 0x1882022c08701ee 0x16c09a404f81ce 0x16e08580cc80af) (w 0x2522032c10b0dad 0x1bbc02d80af09aa 0x1262036c10b00ca 0xec4044811f0022)) (q (w 0x154084860b0186 0x1c0c0458511008e 0x202425186e504c6 0x2bc036869b020e) (w 0x42c032805b0316 0x5bc1454011801e 0x144c0bd875f0a6e 0x47402980170a22))))))) (q (q (q (q (q (q (w 0x10e40578147048e 0x202409e401780b2 0x46085800f0022 0x1aaa023c809053d) (w 0x2bc29d405380ae 0x1a4c00789530d62 0x15602980570022 0x16441ac80511281)) (q (w 0x20941f984310b16 0xa7403586af0f36 0x15c35386b100aa 0x14c057800f12a6) (w 0x6b412440518022 0xc9c23b86f510d2 0x15ac287854b0b82 0xbc3fc89150ab2))) (q (q (w 0x9ac025835901a2 0x152c0ad832680a7 0x21da02ac9150ad6 0x14c0fd805505d6) (w 0x29403084f50a8a 0x9ac02584930156 0xd6436e82d301a2 0x14e240800a8097)) (q (w 0x18241d88089092e 0x9c36d804b028e 0x254c1b980510316 0x9e34c8011001e) (w 0x42c013806b053d 0x13ec03b4027801e 0xd6449e80b3015e 0x1c434f80af0216)))) (q (q (q (w 0x44028802712a6 0x14c232404b801e 0x51c31b86030762 0x44038804b0286) (w 0x9c028800f0316 0x1bc405a81528097 0x190a029c0af0c8a 0x30c06582b1043e)) (q (w 0x14c1ac893d00ab 0x9c05789531166 0x128c03580510022 0x12c0c584c30952) (w 0x89c321405b801e 0x254c459805300aa 0x128c254805b0286 0x9c02584c300d6))) (q (q (w 0x144007818b0022 0x254c4048166804f 0x5aa025c027001e 0x3c025836d1012) (w 0x572028c0270022 0x42c02340539012 0x18e2023c00f00a2 0x20c065805302e6)) (q (w 0x9c00783010096 0x11c057801100a2 0x1560b9805080a7 0x16e49684810a51) (w 0x113c2fd83b10016 0x1543238643002e 0x20c0be80cb066e 0x2bc18082d30096))))) (q (q (q (q (w 0x440078047045a 0x460298051004e 0x14007832103a9 0x191200bc10b0022) (w 0x3c4a986f1091e 0x9e0858011000a 0xdc19088f30db1 0x144a986db009e)) (q (w 0x18840f383dd0216 0x3a01bc00f0022 0x1ac00740479012 0x62c1c5800a8097) (w 0x8a025c00f0096 0x3c0808047072e 0x440258005006e 0x5c31340238216))) (q (q (w 0x5e008800f12a6 0x3c4a988f30de1 0x8c47a8016808f 0x1de2027c04b001e) (w 0xf4027864300f6 0x5c1ee8005008e 0x44007804b0046 0x1d94005403d8216)) (q (w 0xfec190802702aa 0x3c00b83dd007a 0x8b401182d30096 0x42c0088005006e) (w 0xa3c2808040802f 0x16542df84fd0516 0xb4c0b883b909f6 0x18a401b822d0046)))) (q (q (q (w 0x10e4085800506b2 0x4400789530c4e 0xfc447140278096 0x166c20281e90b82) (w 0x1364385846908da 0x17242e684cb07ca 0xb4c0b881a50296 0xd64314822d0046)) (q (w 0x12c4a986270872 0x3c31284b7089e 0x9c0b986110152 0xd142f780170c32) (w 0x143a183b7068e 0xf601b80110216 0x127c1f882d10511 0xf41c8800a8083))) (q (q (w 0xedc1a2804101ae 0x8c169875f0e86 0x254c3138005045a 0x189425b844f0096) (w 0xdc0b98611001e 0x4408580170c32 0xc9c2388522807b 0x4cc0968035009a)) (q (w 0x1c2c30e83e707ca 0xf42b685770b32 0x9c05481730c22 0x8c1698625089e) (w 0x18643148037045a 0x42c0028359002e 0x3c4a986270872 0x189c1cb804b0022)))))) (q (q (q (q (q (w 0x1401b800f12a6 0xb2c025810b0022 0x27c156400f801e 0x3e00a800e8023) (w 0xeac161805b01fd 0x125a00bc3670886 0x644284023811a 0x188a00cc00b0756)) (q (w 0x5431640098012 0xde00a86b6804f 0xf648a87d9054d 0x7b200bc0170df9) (w 0x10615382a30346 0x3bc0f1820b0071 0x1f8417c403981da 0x209a023c3590196))) (q (q (w 0xd640d4853f093e 0x4c03181108097 0x6642588098809b 0xb3c06d404f801e) (w 0x48c12e815f0402 0x136a028c00f00e6 0x23d431040538902 0x16e00a86e080ab)) (q (w 0x3c098405580aa 0x18e007818680c3 0x802032c00f0329 0x3c12b406d801e) (w 0x1c6007825c80df 0x9da03ac00f04e1 0x3c0cb4077801e 0x20e007827480f7)))) (q (q (q (w 0xb3a042c00f0535 0x3c0504087801e 0x25600782d48117 0xb9a04ec00f05c1) (w 0x3c328409f801e 0x29600783288143 0xcb2054c00f05ed 0x3c12840ab801e)) (q (w 0x2c60078198815f 0xa04dc00f0135 0x3c05c4003801e 0x6e007801a8167) (w 0x9e205ac00f0181 0x3c05d40b9801e 0x30600781228177 0x25a021c00f0085))) (q (q (w 0x3c0064097801e 0x34e0078148801b 0xb202ec00f00b9 0x3c0ec402d801e) (w 0x36e007812481af 0x7a05fc00f017d 0x3c09b401f801e 0x38600780fc81bb)) (q (w 0x2da03fc00f00fd 0x3c04c40b7801e 0x3e00780ce8133 0x137a067c5c3004d) (w 0x1dc03082bf0582 0x13402f80690122 0x3042088071005a 0x2534013402d80e6))))) (q (q (q (q (w 0x136016807300e2 0x188c000806b0c59 0xb602a802d009a 0x1360b088f30631) (w 0x176c04c8481040d 0x36432481eb06f6 0x1341ee84390096 0x4fc00a80050036)) (q (w 0x17e067804d805a 0x137c17581cb076d 0x2ec05883450956 0x113c0d481eb06f6) (w 0x12c250843906b2 0x188c000862d0872 0x154016804d00be 0x1e41b18382805b))) (q (q (w 0x110c00c404b88fa 0x5447a802d0dfa 0x189c4a98026809b 0x1c22013c02d009a) (w 0x254024402d802a 0x55a024c07307f2 0x30403880b90122 0x13405187d2809b)) (q (w 0x40c02486490042 0x9c00a85c30dc2 0x1bf40d8803e8093 0x13605a8012807f) (w 0x18c1a980870819 0xfe404a807b08e2 0x84467405580e2 0x16402a81030c92)))) (q (q (q (w 0x170c024801501aa 0xdb436b4049804e 0x1834044815680ab 0x18742cf851708ee) (w 0x1bb406880b70dfa 0xdb400b405f80d6 0xc0c32040178dda 0xa4027406185fa)) (q (w 0x182014c3f90176 0x6a4014864105e2 0x113c4a986e700b2 0x31415c83b6809f) (w 0xf943a1871b122a 0xbc406385110a1e 0xccc014864505f2 0x13c068836d017a))) (q (q (w 0x17c00b8953089e 0xa60138049002a 0x8c040823501dd 0x740424023811a) (w 0xda403383ed0966 0x8c01d854d0762 0x104407780690102 0x5435b803f011a)) (q (w 0x9c08180c100e6 0x21c200ec5c30052 0x136c1758475130a 0xc421c83f109be) (w 0x22140128649081a 0x11c403282170dfa 0xe6c03d800304be 0x7400a86b701aa)))))))) (q (q (q (q (q (q (w 0xa401380710b86 0x1ac44a9808e8007 0x23c1b6806a803b 0xdb40284023819a) (w 0xa406680270046 0x202400b40238006 0x54011801d00a2 0xe01380290006)) (q (w 0xc00a88090d45 0x5e29586e08007 0x58400f80e3022d 0x4a00ec3d90036) (w 0x36c03a809d0166 0x30403980390006 0x147200fc00301ae 0x28c04c4023802a))) (q (q (w 0x532012c00300ea 0x94316801f001a 0x54001800f006a 0x2ba011c8090046) (w 0x16c000862d0036 0x202400180230012 0x5402386fc8003 0x8c001809b02b2)) (q (w 0x6404801f0002 0xc00a81730c91 0xa000c8090002 0x20240008037041e) (w 0xe059804c8003 0x2603f80f90025 0x23e200fc0150ded 0x16fc0c187430142)))) (q (q (q (w 0x8e28482270056 0x1bb200fc001003d 0x7600a862d003a 0xd2423b878d0a21) (w 0x118424a40258192 0x176c0a8848109ee 0x9430683b10112 0x1a8c00f831d0256)) (q (w 0x400a805b003a 0x14c3918008803b 0x22c1fc800b0902 0x1bb400e80098c92) (w 0x92c06e400b802a 0x89c06180d90c92 0x2c00f816100b6 0x7600a862d0d46))) (q (q (w 0x74068822700b5 0x54351801f0016 0x1d418a80108017 0x17404b810e8023) (w 0xc041806c803b 0x564070801d0007 0x7600a800b0022 0x17ac069805d0155)) (q (w 0x20c05f401f8022 0x54008862d003e 0x32c113401f8016 0x7c37b80450c92) (w 0x74005801500b6 0x25c001401d8002 0x2c008801d000e 0x1bf403e80188007))))) (q (q (q (q (w 0x41a001c0150006 0xe001800780de 0x5400180570d6d 0xb2c3104003800e) (w 0xbac01e400780b6 0x11ec42884e10956 0x84086850f0e36 0x34402c81030dfa)) (q (w 0xf2005c00306da 0x14ac14f40118e36 0x5c02a401980b6 0x1c00a83330d32) (w 0x1e00080190006 0x29437e81a10055 0x2ac2f5885102f2 0xd40f980630086))) (q (q (w 0x6c00a86f7087e 0x5e0018001000e 0x21443db84ab1071 0x144c37e857908f6) (w 0x233c17f81a10352 0x5437b83490286 0x4003800300b2 0x1a8c09f862d0012)) (q (w 0x201a004c0150d6e 0x132405385330cb2 0xb3426b83bf0f1a 0xfcc02c843f0692) (w 0x15b200cc0070006 0x91c00c832712e6 0x1c0437e811b0c1a 0x5437b81fb0d9e)))) (q (q (q (w 0x40018007005a 0xf541af85da8033 0x2144391807f102a 0x544175801908f6) (w 0x3400780350c5a 0x2600a86b70012 0x21442558011106d 0x36415486fd08f6)) (q (w 0x5437b834905e2 0x360008003000e 0x4c06f8121013d 0x1c8c428804b00fe) (w 0x176c1cb84810dfa 0x1bdc006864907f2 0xc003801b002a 0x10c428400d8002))) (q (q (w 0x2c37e80a303d6 0x34316836d0826 0x56437b86b70d46 0x1c00180150012) (w 0x5c0ac400b8002 0xbe44b98510801b 0x18b40b98649001f 0x240ac800b001a)) (q (w 0x400a86b70dee 0x14ac004c0070006 0x1404986e48017 0xc004800b097a) (w 0x1892002c001000e 0x254c37882cb06da 0xc00080050012 0xa741b98022801b)))))) (q (q (q (w 0xc00384330352 0x4e002800d0023 0x14cc485802f0081 0xd6c27a878d0aae) (w 0x104c1f080a7015a 0xdcc1a4843f00b2 0x12f405e800d053a 0x4c165862701a2)) (q (w 0xc002800912a6 0x11c321400d800e 0x1a74165862502e6 0xc00680050012) (w 0x1c00283970002 0x3c32240138006 0x1a7c165862702e6 0x1400680130de2))) (q (q (w 0xc003800912a6 0x4435740038002 0x1ab400489530d62 0x16000800b0006) (w 0x1434980a9044d 0x1abc35886ad0596 0x244a9800b0006 0x198001000e)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h36 h41 h44 h58 h59 h64 h78 h81 h92 h110 h111 h112 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u109 := (R u112 (R u110 (R u78 Z2359 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2368 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2370 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2371 78) 110) 112)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R Z2565 u58 58),Z3901⟩,⟨Z374,Z1288,(R u127 (R u120 Z2840 120) 127),Z4036⟩,⟨Z560,Z1584,Z3384,Z4156⟩,⟨Z898,(R u37 Z1879 37),Z3665,Z898⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1141 21),Z2639,(R Z3929 u106 106)⟩,⟨Z455,(R (R Z1363 u28 28) u59 59),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4059⟩,⟨(R u78 Z645 78),(R u64 Z1610 64),Z3489,(R u78 Z645 78)⟩,⟨Z936,(R u101 Z1996 101),Z3752,Z936⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R u36 Z2667 36),Z3971⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),(R (R Z3099 u123 123) u128 128),Z4084⟩,⟨Z782,(R u101 (R u65 Z1703 65) 101),Z3524,Z782⟩,⟨Z982,Z2170,Z3789,Z982⟩⟩,⟨⟨Z178,(R u120 Z1224 120),(R u101 (R u85 Z2736 85) 101),Z4011⟩,⟨Z541,Z1537,(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R Z4121 u106 106)⟩,⟨(R u112 (R u78 Z816 78) 112),Z1809,Z3603,(R u112 (R u78 Z816 78) 112)⟩,⟨Z1038,(R u37 Z2290 37),Z3861,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),Z2590,(R Z3907 u106 106)⟩,⟨Z403,(R (R Z1310 u28 28) u58 58),(R u127 Z2850 127),Z4042⟩,⟨(R (R Z588 u28 28) u44 44),(R u127 Z1588 127),Z3412,(R Z4165 u126 126)⟩,⟨Z908,(R u101 Z1894 101),Z3696,Z908⟩⟩,⟨⟨(R u65 Z70 65),Z1154,(R Z2645 u123 123),Z3934⟩,⟨Z469,(R Z1367 u59 59),(R u121 Z2934 121),Z4066⟩,⟨(R u78 Z718 78),(R Z1653 u92 92),Z3500,(R u78 Z718 78)⟩,⟨Z945,(R (R Z2035 u48 48) u56 56),Z3763,Z945⟩⟩,⟨⟨Z149,(R Z1205 u56 56),(R u120 Z2678 120),Z3978⟩,⟨Z518,Z1500,Z3105,Z4090⟩,⟨(R (R Z801 u14 14) u48 48),(R u36 Z1726 36),Z3560,(R (R Z801 u14 14) u48 48)⟩,⟨Z989,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3813,Z989⟩⟩,⟨⟨(R Z191 u100 100),Z1235,Z2753,Z4019⟩,⟨Z545,(R Z1548 u126 126),Z3317,Z4127⟩,⟨Z820,(R Z1814 u100 100),Z3613,Z820⟩,⟨(R u21 Z1044 21),(R (R Z2406 u48 48) u63 63),Z3866,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1108 85),Z2594,Z3919⟩,⟨(R u1 Z414 1),(R Z1335 u92 92),(R (R u120 Z2906 120) u128 128),(R Z4048 u126 126)⟩,⟨Z595,(R u127 Z1595 127),Z3433,Z595⟩,⟨Z924,Z1958,Z3712,Z924⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),(R u36 Z2650 36),Z3961⟩,⟨Z479,(R (R Z1391 u92 92) u123 123),(R u121 Z2943 121),Z4072⟩,⟨Z740,(R (R Z1657 u92 92) u128 128),Z3508,Z740⟩,⟨Z957,(R u120 (R u112 Z2057 112) 120),Z3774,Z957⟩⟩,⟨⟨(R u36 Z156 36),Z1216,(R u120 Z2686 120),Z3985⟩,⟨Z522,Z1511,(R Z3129 u63 63),Z4098⟩,⟨(R u112 (R u78 Z807 78) 112),(R (R (R Z1759 u100 100) u102 102) u106 106),Z3569,(R u112 (R u78 Z807 78) 112)⟩,⟨(R Z1013 u28 28),(R Z2220 u123 123),Z3825,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z326 u5 5),(R u57 Z1248 57),(R u120 Z2792 120),Z4024⟩,⟨Z550,Z1559,Z3322,Z4141⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1839 36) u44 44),Z3619,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2488,Z3875,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1130 21),(R Z2619 u59 59),Z3924⟩,⟨(R u65 Z437 65),Z1339,(R (R u120 Z2911 120) u128 128),(R Z4054 u106 106)⟩,⟨(R Z616 u92 92),(R u127 Z1599 127),Z3445,(R Z616 u92 92)⟩,⟨Z929,(R u37 Z1972 37),Z3718,Z929⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u36 Z2657 36),Z3966⟩,⟨(R u78 Z491 78),(R u21 Z1456 21),(R u121 Z2976 121),(R Z4077 u126 126)⟩,⟨(R Z772 u111 111),(R u37 (R u1 Z1672 1) 37),Z3515,(R Z772 u111 111)⟩,⟨Z970,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3782,Z970⟩⟩,⟨⟨(R u36 Z161 36),Z1220,(R u37 (R u21 Z2710 21) 37),Z3997⟩,⟨Z531,(R Z1521 u14 14),(R (R Z3183 u46 46) u58 58),(R Z4116 u106 106)⟩,⟨(R u112 Z812 112),(R u36 Z1773 36),Z3577,(R u112 Z812 112)⟩,⟨Z1019,(R u112 Z2256 112),Z3841,Z1019⟩⟩,⟨⟨Z344,(R u121 Z1268 121),(R (R Z2830 u56 56) u63 63),Z4031⟩,⟨Z556,(R Z1579 u63 63),Z3328,(R Z4146 u126 126)⟩,⟨Z883,(R (R u36 Z1844 36) u44 44),Z3656,Z883⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2537 u81 81),Z3895,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1081 21),(R Z2567 u58 58),Z3902⟩,⟨Z376,Z1294,(R u127 (R u120 Z2841 120) 127),Z4037⟩,⟨Z565,Z1585,Z3385,Z4157⟩,⟨Z899,(R u37 Z1882 37),Z3668,Z899⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),(R Z2641 u123 123),Z3930⟩,⟨Z459,(R (R Z1364 u28 28) u59 59),(R u121 Z2931 121),Z4062⟩,⟨(R u78 Z647 78),Z1614,Z3491,(R u78 Z647 78)⟩,⟨Z941,(R u101 Z2000 101),Z3754,Z941⟩⟩,⟨⟨(R u65 Z129 65),Z1193,(R u120 Z2674 120),Z3973⟩,⟨Z512,(R u85 Z1487 85),(R (R (R Z3100 u92 92) u123 123) u128 128),Z4087⟩,⟨Z783,(R u101 (R u65 Z1704 65) 101),Z3543,Z783⟩,⟨(R Z983 u81 81),Z2188,Z3791,(R Z983 u81 81)⟩⟩,⟨⟨Z181,(R u120 Z1226 120),(R u101 (R u85 Z2742 85) 101),(R Z4013 u126 126)⟩,⟨Z542,(R u78 Z1538 78),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R Z4122 u106 106) u126 126)⟩,⟨(R u78 Z817 78),Z1810,Z3608,(R u78 Z817 78)⟩,⟨(R Z1039 u92 92),(R u37 Z2291 37),Z3862,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),Z2591,Z3908⟩,⟨Z404,(R (R Z1311 u28 28) u58 58),(R u120 Z2889 120),Z4043⟩,⟨(R (R Z589 u28 28) u44 44),(R u127 Z1589 127),Z3418,(R (R Z589 u28 28) u44 44)⟩,⟨Z920,(R u101 Z1896 101),Z3707,Z920⟩⟩,⟨⟨Z87,(R u85 Z1156 85),(R Z2646 u123 123),Z3935⟩,⟨Z473,Z1384,(R u121 Z2939 121),(R Z4068 u106 106)⟩,⟨Z724,(R (R Z1654 u92 92) u128 128),Z3503,Z724⟩,⟨Z946,(R u120 (R u112 Z2045 112) 120),Z3765,Z946⟩⟩,⟨⟨(R u36 Z150 36),Z1213,(R u120 Z2680 120),(R Z3979 u126 126)⟩,⟨Z519,Z1501,(R u57 Z3111 57),Z4092⟩,⟨(R u78 Z804 78),(R u36 Z1727 36),Z3563,(R u78 Z804 78)⟩,⟨Z992,Z2205,Z3820,Z992⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1239 57),Z2771,Z4020⟩,⟨Z546,Z1553,Z3318,Z4128⟩,⟨(R u112 Z821 112),(R Z1815 u100 100),Z3614,(R u112 Z821 112)⟩,⟨(R u21 Z1046 21),(R u112 (R u110 Z2472 110) 112),Z3868,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1109 85),(R Z2615 u59 59),Z3920⟩,⟨(R u1 Z417 1),(R Z1336 u92 92),(R (R u120 Z2907 120) u128 128),Z4050⟩,⟨Z600,Z1596,Z3436,Z600⟩,⟨Z925,(R u37 Z1960 37),Z3713,Z925⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),Z2651,Z3963⟩,⟨(R Z480 u14 14),(R (R Z1392 u92 92) u123 123),(R u121 Z2944 121),Z4073⟩,⟨Z743,(R (R Z1658 u92 92) u128 128),Z3509,Z743⟩,⟨Z962,(R u121 Z2106 121),Z3775,Z962⟩⟩,⟨⟨Z158,(R u120 Z1217 120),Z2688,Z3987⟩,⟨Z528,Z1513,(R u127 (R u121 Z3144 121) 127),(R Z4099 u126 126)⟩,⟨Z808,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3570,Z808⟩,⟨(R Z1014 u28 28),(R (R Z2221 u111 111) u123 123),Z3830,(R Z1014 u28 28)⟩⟩,⟨⟨Z333,(R u57 Z1251 57),(R (R Z2804 u102 102) u126 126),Z4026⟩,⟨Z551,Z1565,Z3323,Z4142⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1840 36) u44 44),Z3620,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1060 85),(R u57 Z2490 57),Z3876,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1131 21),(R Z2620 u59 59),Z3925⟩,⟨(R u65 Z441 65),(R Z1340 u92 92),(R u57 Z2923 57),Z4055⟩,⟨(R Z617 u92 92),Z1600,Z3447,(R Z617 u92 92)⟩,⟨(R Z930 u81 81),(R u37 Z1973 37),Z3721,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u36 Z2661 36),Z3967⟩,⟨(R u78 Z496 78),(R u21 Z1462 21),(R u121 Z2981 121),(R Z4081 u106 106)⟩,⟨(R Z773 u111 111),(R u37 (R u1 Z1678 1) 37),Z3517,(R Z773 u111 111)⟩,⟨Z971,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3783,Z971⟩⟩,⟨⟨Z172,(R u120 Z1221 120),(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨Z532,Z1527,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),(R Z4117 u106 106)⟩,⟨(R u112 Z813 112),(R u36 Z1774 36),Z3578,(R u112 Z813 112)⟩,⟨Z1025,Z2259,Z3854,Z1025⟩⟩,⟨⟨(R Z347 u69 69),(R u121 Z1271 121),(R u127 (R u120 Z2837 120) 127),(R Z4032 u126 126)⟩,⟨Z557,Z1580,Z3331,Z4148⟩,⟨Z894,(R u37 Z1873 37),Z3658,Z894⟩,⟨Z1076,Z2541,Z3897,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1082 21),Z2588,Z3904⟩,⟨Z400,Z1296,(R u120 Z2842 120),(R Z4039 u106 106)⟩,⟨Z566,(R u127 Z1586 127),Z3399,(R Z4158 u126 126)⟩,⟨Z904,(R u37 Z1885 37),Z3670,Z904⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1143 21),(R Z2642 u123 123),Z3932⟩,⟨Z462,(R (R Z1365 u28 28) u59 59),(R u121 Z2932 121),(R Z4063 u126 126)⟩,⟨(R (R Z670 u69 69) u109 109),(R u64 Z1621 64),Z3495,(R (R Z670 u69 69) u109 109)⟩,⟨Z943,(R Z2009 u111 111),Z3756,Z943⟩⟩,⟨⟨(R u65 Z130 65),Z1194,Z2675,Z3974⟩,⟨Z515,(R u85 Z1488 85),(R (R (R Z3101 u92 92) u123 123) u128 128),Z4088⟩,⟨Z785,Z1712,Z3546,Z785⟩,⟨(R Z985 u81 81),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3792,(R Z985 u81 81)⟩⟩,⟨⟨Z184,(R u120 Z1227 120),(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨Z543,(R u78 Z1540 78),(R u64 Z3277 64),Z4125⟩,⟨(R u112 (R u78 Z818 78) 112),Z1811,Z3610,(R u112 (R u78 Z818 78) 112)⟩,⟨(R Z1040 u92 92),Z2395,Z3863,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2592,Z3915⟩,⟨Z405,(R (R Z1312 u28 28) u58 58),(R u120 Z2891 120),Z4044⟩,⟨(R (R Z590 u28 28) u44 44),Z1591,Z3424,(R (R Z590 u28 28) u44 44)⟩,⟨Z922,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3708,Z922⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),Z2647,Z3937⟩,⟨Z474,(R (R Z1389 u92 92) u123 123),(R u121 Z2940 121),Z4069⟩,⟨Z731,(R (R Z1655 u92 92) u128 128),Z3505,Z731⟩,⟨Z954,(R u112 Z2046 112),Z3769,Z954⟩⟩,⟨⟨(R u36 Z151 36),Z1214,Z2682,Z3981⟩,⟨Z520,Z1504,(R u57 Z3112 57),Z4093⟩,⟨(R u78 Z805 78),(R u36 Z1728 36),Z3564,(R u78 Z805 78)⟩,⟨Z1001,(R (R Z2217 u111 111) u123 123),Z3821,Z1001⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1242 57),(R Z2776 u56 56),Z4021⟩,⟨Z547,Z1554,Z3319,Z4130⟩,⟨(R u112 Z822 112),(R u36 Z1819 36),Z3615,(R u112 Z822 112)⟩,⟨(R u21 Z1048 21),(R u112 Z2479 112),Z3872,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R Z2616 u59 59),Z3922⟩,⟨(R Z429 u41 41),(R Z1337 u92 92),(R (R u120 Z2909 120) u128 128),Z4051⟩,⟨(R Z612 u92 92),(R u127 Z1597 127),Z3437,(R Z612 u92 92)⟩,⟨Z926,(R u37 Z1969 37),Z3715,Z926⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R u36 Z2655 36),Z3964⟩,⟨(R u78 Z486 78),(R Z1393 u123 123),(R (R u121 Z2945 121) u123 123),Z4074⟩,⟨Z767,Z1659,Z3510,Z767⟩,⟨Z967,(R (R Z2112 u106 106) u109 109),Z3776,Z967⟩⟩,⟨⟨(R u36 Z159 36),(R u120 Z1218 120),(R u120 Z2691 120),Z3990⟩,⟨Z529,Z1515,(R u64 Z3162 64),(R Z4100 u126 126)⟩,⟨(R u112 Z810 112),Z1765,Z3572,(R u112 Z810 112)⟩,⟨(R Z1015 u28 28),(R (R Z2222 u111 111) u123 123),Z3833,(R Z1015 u28 28)⟩⟩,⟨⟨Z334,Z1256,Z2806,Z4027⟩,⟨Z554,Z1570,Z3325,Z4143⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1842 36) u44 44),Z3652,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1062 85),Z2511,Z3881,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1133 21),Z2626,Z3926⟩,⟨(R u65 Z443 65),Z1341,(R u57 Z2925 57),Z4057⟩,⟨(R (R Z640 u5 5) u14 14),Z1606,Z3470,(R (R Z640 u5 5) u14 14)⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),Z3722,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),Z1180,Z2662,Z3968⟩,⟨(R u78 Z497 78),Z1470,Z3052,(R Z4082 u106 106)⟩,⟨(R Z775 u111 111),(R u101 (R u65 Z1692 65) 101),Z3521,(R Z775 u111 111)⟩,⟨Z972,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3784,Z972⟩⟩,⟨⟨Z173,Z1222,(R u37 (R u21 Z2719 21) 37),Z4003⟩,⟨Z533,(R u78 Z1529 78),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R Z4118 u106 106)⟩,⟨(R u78 Z814 78),(R u36 Z1775 36),Z3579,(R u78 Z814 78)⟩,⟨(R Z1036 u92 92),(R u112 Z2268 112),Z3858,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u121 Z1274 121),(R u120 Z2838 120),Z4034⟩,⟨Z558,Z1582,Z3339,Z4151⟩,⟨Z896,(R u37 Z1875 37),Z3661,Z896⟩,⟨(R u21 Z1077 21),(R Z2562 u58 58),Z3898,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),Z2589,Z3905⟩,⟨Z401,Z1305,(R u127 Z2849 127),Z4040⟩,⟨Z567,Z1587,Z3401,(R Z4159 u126 126)⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z3690,Z906⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R Z2644 u123 123),Z3933⟩,⟨Z463,(R (R Z1366 u28 28) u59 59),(R u121 Z2933 121),Z4065⟩,⟨(R u110 (R u78 Z704 78) 110),(R Z1627 u28 28),Z3496,(R u110 (R u78 Z704 78) 110)⟩,⟨Z944,Z2011,Z3757,Z944⟩⟩,⟨⟨Z141,Z1199,Z2677,Z3975⟩,⟨Z516,Z1496,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4089⟩,⟨Z794,(R u36 Z1723 36),Z3559,Z794⟩,⟨(R Z988 u81 81),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3810,(R Z988 u81 81)⟩⟩,⟨⟨(R Z189 u100 100),(R u120 Z1228 120),(R u101 (R u85 Z2746 85) 101),Z4018⟩,⟨Z544,(R u78 Z1543 78),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z4126⟩,⟨(R u112 (R u78 Z819 78) 112),(R Z1813 u100 100),Z3612,(R u112 (R u78 Z819 78) 112)⟩,⟨(R Z1041 u92 92),Z2400,Z3864,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1107 85),Z2593,(R Z3916 u126 126)⟩,⟨(R u1 Z408 1),(R (R Z1314 u28 28) u58 58),(R u120 Z2892 120),Z4047⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 Z1592 127),Z3432,(R (R Z591 u28 28) u44 44)⟩,⟨Z923,(R u37 Z1911 37),Z3710,Z923⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),Z2649,(R Z3938 u126 126)⟩,⟨Z475,(R (R Z1390 u92 92) u123 123),(R u121 Z2941 121),Z4071⟩,⟨Z734,(R Z1656 u128 128),Z3506,Z734⟩,⟨Z956,(R u120 Z2047 120),Z3773,Z956⟩⟩,⟨⟨Z155,(R u120 Z1215 120),(R u120 Z2684 120),Z3983⟩,⟨Z521,Z1507,(R u57 Z3124 57),Z4097⟩,⟨(R u78 Z806 78),Z1729,Z3568,(R u78 Z806 78)⟩,⟨(R Z1011 u28 28),(R (R Z2219 u111 111) u123 123),Z3823,(R Z1011 u28 28)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u57 Z1245 57),(R Z2777 u56 56),(R Z4023 u106 106)⟩,⟨Z548,Z1558,Z3321,(R Z4131 u126 126)⟩,⟨(R u112 Z823 112),(R u36 Z1822 36),Z3616,(R u112 Z823 112)⟩,⟨(R u21 Z1057 21),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3874,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,(R Z2618 u59 59),Z3923⟩,⟨(R u65 Z434 65),(R Z1338 u92 92),(R (R u120 Z2910 120) u128 128),Z4052⟩,⟨(R Z614 u92 92),(R u127 Z1598 127),Z3439,(R Z614 u92 92)⟩,⟨Z927,(R u37 Z1970 37),Z3716,Z927⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1169 85),Z2656,Z3965⟩,⟨Z488,(R u21 Z1449 21),(R u121 Z2974 121),Z4076⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z3512,Z771⟩,⟨Z969,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3780,Z969⟩⟩,⟨⟨(R u36 Z160 36),Z1219,(R Z2697 u100 100),(R Z3995 u106 106)⟩,⟨Z530,Z1518,(R u64 Z3173 64),(R Z4114 u106 106)⟩,⟨Z811,(R u36 Z1770 36),Z3574,Z811⟩,⟨Z1018,(R u112 Z2255 112),Z3835,Z1018⟩⟩,⟨⟨Z335,(R u121 Z1265 121),(R (R Z2827 u56 56) u63 63),Z4028⟩,⟨Z555,(R Z1577 u63 63),Z3327,Z4145⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1843 36) u44 44),Z3653,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1064 85),(R u121 Z2516 121),Z3892,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1140 21),Z2630,Z3927⟩,⟨(R u65 Z447 65),Z1355,(R u57 Z2927 57),Z4058⟩,⟨(R (R Z642 u5 5) u14 14),Z1609,Z3488,(R (R Z642 u5 5) u14 14)⟩,⟨(R Z934 u81 81),(R u101 Z1987 101),Z3724,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u36 Z2663 36),(R Z3970 u106 106)⟩,⟨Z499,(R u85 Z1475 85),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4083⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),Z3522,Z777⟩,⟨Z980,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3786,Z980⟩⟩,⟨⟨Z175,(R u120 Z1223 120),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨Z539,(R u78 Z1532 78),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R Z4119 u106 106)⟩,⟨(R u78 Z815 78),Z1808,Z3596,(R u78 Z815 78)⟩,⟨(R Z1037 u92 92),(R (R Z2273 u100 100) u106 106),Z3859,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z352 u69 69),(R u121 Z1277 121),(R u120 Z2839 120),Z4035⟩,⟨Z559,(R u127 Z1583 127),Z3341,(R Z4152 u126 126)⟩,⟨Z897,(R u37 Z1878 37),Z3663,Z897⟩,⟨(R u21 Z1078 21),(R Z2563 u58 58),Z3900,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
