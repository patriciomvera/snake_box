import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 1153027620231151776) (lf 9076870068535266394278)) (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 128107132035271) (lf 132507192058063)) (node (node (lf 117110136283283) (lf 136354877866086) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 132505178579145) (lf 1007675)) (node (lf 87971199090824) (lf 1548349) (lf 1567320846287716436) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 10847144912193109417990) (lf 117111747322053) (lf 132506789388489)) (node (node (lf 95117487743109) (lf 138549740404776) (lf 95117487743109) (lf 95117487743109)) (lf 3154436111) (lf 14631420108) (lf 62129655382064)) (node (lf 47830836387863) (lf 12148170899) (lf 12470404365078758055954) (lf 141304224653501)) (node (lf 88521357615247) (lf 139101174472877) (lf 712735) (lf 3244331))) (node (node (node (lf 9597689991) (lf 1245208) (lf 9597689991) (lf 9597689991)) (lf 26940786663433) (lf 43435608825863) (lf 62129722662989)) (node (node (lf 927828394321764486) (lf 138550679928886) (lf 927828394321764486) (lf 927828394321764486)) (lf 1450033) (lf 14832738445) (lf 811091)) (node (lf 100615985504407) (lf 1499191) (lf 120960574963908) (lf 17249050865)) (node (lf 88521357598865) (lf 34638307647519) (lf 15436906723) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 1474612) (lf 13745036271621) (lf 13745036271621)) (lf 1044931881915941000) (lf 118211393151111) (lf 132507057627309)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 1071971074416623758) (lf 16712130775)) (node (lf 1253401) (lf 1531963) (lf 1108003719927611542) (lf 3326211)) (node (lf 55528894308389) (lf 35738356260913) (lf 1044961022799544484) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1613893) (lf 9076870067985174806694)) (node (node (lf 92919001325701) (lf 131951999451166) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 936859236700815496) (lf 131957436235982)) (node (lf 117110136283269) (lf 8855234388183685070992) (lf 16174948553) (lf 138555311210682)) (node (lf 120407194820755) (lf 35738221977645) (lf 16980353243) (lf 3195173))) (node (node (node (lf 13221601413) (lf 86871082516496) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 117111478853765) (lf 128108474212521)) (node (node (lf 112161729912964) (lf 116560312827956) (lf 112161729912964) (lf 112161729912964)) (lf 4058562945784431820814) (lf 7315529805) (lf 141303419347121)) (node (lf 30238650327059) (lf 1482805) (lf 14698602707) (lf 1153060609606910140)) (node (lf 720663361889681550) (lf 1135011022429913260) (lf 14832771233) (lf 3178801))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 26391030841352) (lf 56630687948871) (lf 62129722466349)) (node (node (lf 26940249612297) (lf 125357211287616) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622097) (lf 5436465223) (lf 2056439)) (node (lf 118209782161559) (lf 34088551858214) (lf 120960574849172) (lf 141303956250817)) (node (lf 10805829777) (lf 96111964126363120197550110) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 40134925950981) (lf 1736788) (lf 40134925950981) (lf 40134925950981)) (lf 163831125229612) (lf 1035941177416278150) (lf 139104127393965)) (node (node (lf 369322658980085779) (lf 136353669906516) (lf 369322658980085779) (lf 369322658980085779)) (lf 132503030849705) (lf 62127843418185) (lf 16577650871)) (node (lf 2147688470) (lf 4228341811) (lf 8255152219) (lf 3326217)) (node (lf 55528894275589) (lf 35738289143856) (lf 61029808365639) (lf 3277139)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 55531042054213) (lf 128108608659625)) (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 1044949476249731208) (lf 1974385)) (node (lf 954862087049461892) (lf 3959857203) (lf 8855378520966094717072) (lf 68726792364093)) (node (lf 119859250970779) (lf 11658630518499585720364) (lf 16980353229) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427527) (lf 125907840311429) (lf 136904835670185)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 3984911095072614285324) (lf 9445818464107210014896)) (node (lf 47832446984199) (lf 3557179428) (lf 50583239802948) (lf 1007727)) (node (lf 855771350710796430) (lf 35738356211759) (lf 17181671584) (lf 3309875))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 97318121808009) (lf 12027736550504854511622) (lf 13429734148748914294828)) (node (node (lf 2951695233922430500872) (lf 138551351017536) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695672361) (lf 7449731143) (lf 2056419)) (node (lf 100615985488007) (lf 105015642841239) (lf 47834326425623) (lf 3162371)) (node (lf 12953329817) (lf 106115691372703) (lf 55531914428452) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 1966192) (lf 40134926082057) (lf 40134926082057)) (lf 12483674284) (lf 44535120453641) (lf 1957999)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 12396716465226540220432) (lf 17181909238)) (node (lf 88520954929301) (lf 12685107379) (lf 14832853147) (lf 3227927)) (node (lf 99517413531813) (lf 35738154827808) (lf 60480052543558) (lf 3293533)))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (lf 56628540137479) (lf 46734412128261) (lf 136904835915977)) (node (node (lf 7379382255801213173892) (lf 117659019165736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 181425459019852) (lf 62129722499121)) (node (lf 30238247673875) (lf 3959840787) (lf 5704933395) (lf 68726725247036)) (node (lf 2214846487) (lf 139101174472891) (lf 6107619359) (lf 3309863))) (node (node (node (lf 4764803079) (lf 125353990062096) (lf 4764803079) (lf 4764803079)) (lf 1035927981531652230) (lf 1026937276964839556) (lf 9150666052579047833768)) (node (node (lf 113810124955783) (lf 117659958689846) (lf 113810124955783) (lf 113810124955783)) (lf 12819226767) (lf 14832738501) (lf 9445818463007429755056)) (node (lf 87421443301523) (lf 103366241173652) (lf 121510330785989) (lf 8188182590)) (node (lf 35736342749201) (lf 4362592303) (lf 1859683) (lf 3309885))) (node (node (node (lf 13745036271623) (lf 136349643374616) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915957412) (lf 127008023060679) (lf 132507057823949)) (node (node (lf 7674638247921714299016) (lf 126457259802696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 16040730831) (lf 1859763)) (node (lf 6715326495144419672198) (lf 1107989974220161174) (lf 118211594469526) (lf 3252619)) (node (lf 29140078370853) (lf 864796144299327662) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 92918464454791) (lf 98966650126366) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 40136872591368) (lf 7584210991)) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 16174948559) (lf 1024123)) (node (lf 720660063086346376) (lf 16845889723) (lf 1810525) (lf 3277083)) (node (lf 125906229469349) (lf 106115557105825) (lf 131407277777123) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (lf 810742502202318980) (lf 9445602264933595480224) (lf 8781695141208057757862)) (node (node (lf 84122371432581) (lf 117658348077086) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 114912455614601) (lf 132507192058031)) (node (node (lf 99516071190661) (lf 138553901154406) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607889) (lf 114912724066449) (lf 16980599003)) (node (lf 1270064574955216914) (lf 35738222026805) (lf 1567320846287716428) (lf 3293473))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 125907840344261) (lf 132506789388457)) (node (node (lf 112711552868493) (lf 100067638165556) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 1679437) (lf 132507192107241)) (node (lf 30238247673863) (lf 12550856883) (lf 14430150867) (lf 141304224522429)) (node (lf 105014166282395) (lf 139100905971885) (lf 647199) (lf 3260715))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 26940786647049) (lf 56630687899719) (lf 62129722662957)) (node (node (lf 927837190414786694) (lf 109964048269376) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622121) (lf 15906480269) (lf 811059)) (node (lf 118208171548823) (lf 34638307680295) (lf 120960574963860) (lf 141304224686273)) (node (lf 106113677910169) (lf 4228309039) (lf 1876069) (lf 3227973))) (node (node (node (lf 40133315338245) (lf 1490998) (lf 40133315338245) (lf 40133315338245)) (lf 385069) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 1712209) (lf 16712130743)) (node (lf 18143619768329) (lf 4228358203) (lf 1794139) (lf 3350935)) (node (lf 55528088969221) (lf 35738356260897) (lf 1062975421309026468) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 46734412161093) (lf 132506789404901)) (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 8560226109437932765320) (lf 131957436235950)) (node (lf 810731505810817156) (lf 8855301943827497320592) (lf 14027399313) (lf 2072701)) (node (lf 120409073901723) (lf 68723839311925) (lf 139103053766869) (lf 3227941))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 125907571875973) (lf 136905372803273)) (node (node (lf 9961593097067841052678) (lf 125356405981236) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 11879702695) (lf 6241755205) (lf 132507057660081)) (node (lf 47832446984211) (lf 33538661834789) (lf 14430134419) (lf 1153060609606779068)) (node (lf 855771900802187414) (lf 1564735) (lf 17248788641) (lf 3211569))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 26391030824968) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 44532435656713) (lf 126456722931776) (lf 44532435656713) (lf 44532435656713)) (lf 62126769446959) (lf 663631) (lf 2023651)) (node (lf 100615985488019) (lf 34088551858198) (lf 1761367) (lf 17249018049)) (node (lf 12953329823) (lf 106115691405495) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 1753174) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 1035945575865442438) (lf 1080994217999302828)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 44535388905489) (lf 2039929)) (node (lf 1677901832) (lf 4228341787) (lf 745555) (lf 3244303)) (node (lf 10773132750418941878276) (lf 35738289143840) (lf 61029808365607) (lf 3178845)))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (lf 56628540153895) (lf 46734143692805) (lf 136905372803303)) (node (node (lf 110512261177481) (lf 105564391079976) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 647245) (lf 62129856946257)) (node (lf 954862087250813060) (lf 3557187603) (lf 1728595) (lf 68727664902236)) (node (lf 119859250946194) (lf 11658900736126696767532) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 125908377182341) (lf 9150666052579048063176)) (node (node (lf 113810124972175) (lf 105565330604086) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 84022336846697872777953286) (lf 4026966052) (lf 6174711890) (lf 8255299647)) (node (lf 1318945) (lf 35738356211743) (lf 140752254009504) (lf 3326259))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 128104447385737) (lf 118211393167559) (lf 13429788193594314162220)) (node (node (lf 97317584773257) (lf 116561655005256) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446957) (lf 909391) (lf 2056403)) (node (lf 118208171532423) (lf 105015642742935) (lf 5839052823) (lf 3187075)) (node (lf 12953329809) (lf 106115691307167) (lf 59380406452260) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 2031736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 44535120437257) (lf 7584211047)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 12396716465226540187664) (lf 16712122600)) (node (lf 84122774184073) (lf 12685107355) (lf 14698569883) (lf 3277079)) (node (lf 95119098552453) (lf 106115691421873) (lf 60480052543526) (lf 3342685)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 10846928735012546469894) (lf 55531042021381) (lf 136904835915945)) (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 1695949) (lf 62129789829200)) (node (lf 47830433718291) (lf 11289668611578937106450) (lf 6107619411) (lf 141304224768189)) (node (lf 4228128799) (lf 139100906021045) (lf 745503) (lf 3326247))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1630279) (lf 9150666052578913616040)) (node (node (lf 113811198697607) (lf 125356540198966) (lf 113811198697607) (lf 113811198697607)) (lf 16040583343) (lf 15906480325) (lf 1007715)) (node (lf 100615582834835) (lf 99517749035156) (lf 121510330785941) (lf 141304224751857)) (node (lf 35736342700049) (lf 4362592287) (lf 6913040483) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 138548666662936) (lf 22541666164743) (lf 22541666164743)) (lf 8560081976655523119240) (lf 118210990497927) (lf 132507057823917)) (node (node (lf 7674638256168252850316) (lf 131954818023496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 16040714439) (lf 1728691)) (node (lf 7895918115861830975622) (lf 1107986125593821334) (lf 135254360342678) (lf 3260675)) (node (lf 24741763391493) (lf 864796144299262110) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 110510650499207) (lf 100066161770526) (lf 110510650499207) (lf 110510650499207)) (lf 4094009381) (lf 43985364631560) (lf 7449927759)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 14027448465) (lf 8389615707)) (node (lf 87971199107220) (lf 12550824091) (lf 68725718605909) (lf 3326235)) (node (lf 125905424130181) (lf 141300197728433) (lf 128108608413863) (lf 3293535))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (lf 1026915284316102788) (lf 1153027620231053472) (lf 9076843046387410583718)) (node (node (lf 92918464454789) (lf 125354929586206) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 128106595131529) (lf 132507191861423)) (node (node (lf 117108257235077) (lf 138554572243056) (lf 117108257235077) (lf 117108257235077)) (lf 7084346957107568115856) (lf 16174948557) (lf 16980598971)) (node (lf 1270064576834289691) (lf 68723839311931) (lf 1567320846287667276) (lf 3326241))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (lf 96218610196615) (lf 112713432342661) (lf 136904835899593)) (node (node (lf 112711552835717) (lf 105565196386356) (lf 112711552835717) (lf 112711552835717)) (lf 4228243471) (lf 5436448837) (lf 132507192107217)) (node (lf 47830433718279) (lf 12282388627) (lf 14698586323) (lf 139104127525053)) (node (lf 88521357582479) (lf 864795044787683500) (lf 1576309353374924830) (lf 3309867))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 26391030841380) (lf 47833655336967) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 116561118134336) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941189333009) (lf 8707854109071898083468) (lf 679987)) (node (lf 100615582834823) (lf 30239992635415) (lf 117112082825364) (lf 17249050817)) (node (lf 10805829785) (lf 4228309023) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 22541666164741) (lf 1572928) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 3422740499) (lf 126458065109076) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 62127843434569) (lf 16577781975)) (node (lf 17593863946248) (lf 4094124083) (lf 761947) (lf 3178761)) (node (lf 29140078338053) (lf 35738356162593) (lf 1062977070777794724) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 25841275035655) (lf 55530505183301) (lf 136904835916005)) (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 1044945627757707400) (lf 131957436039342)) (node (lf 954846693886673028) (lf 1466419) (lf 132505178546321) (lf 68727732019293)) (node (lf 102265185853586) (lf 68723839311917) (lf 14832804045) (lf 3309861))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 125908377247941) (lf 136905372803241)) (node (node (lf 87420906365063) (lf 126455917625396) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 7315497029) (lf 141303419314353)) (node (lf 30238650327047) (lf 32988906012708) (lf 14698569875) (lf 1139548160517701820)) (node (lf 855771900802187406) (lf 35738356244511) (lf 17181671632) (lf 3244337))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (lf 92919941079177) (lf 12027664488512367419398) (lf 68726792429613)) (node (node (lf 44533509398537) (lf 131954281152576) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605737) (lf 7449747535) (lf 2023635)) (node (lf 118208171532435) (lf 30239925518358) (lf 5839151175) (lf 17248952513)) (node (lf 106113677861009) (lf 106115691405471) (lf 59380406698052) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 1867876) (lf 40133852274697) (lf 40133852274697)) (lf 1532077) (lf 1646665) (lf 1135039063399170220)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 62127843385361) (lf 140754200477928)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 1007707) (lf 3162391)) (node (lf 10773348923201055662084) (lf 292768064666468384) (lf 56631493189671) (lf 3244381)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 55530236715013) (lf 132506789404873)) (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488437388) (lf 745549) (lf 62129856946225)) (node (lf 1237015) (lf 3959873587) (lf 5839167571) (lf 68727664902204)) (node (lf 1302559) (lf 11658900734477227950124) (lf 1135028616763703500) (lf 3227943))) (node (node (node (lf 1543577607) (lf 116557896908816) (lf 1543577607) (lf 1543577607)) (lf 819750800968704134) (lf 954875284611965060) (lf 8855486620552901755048)) (node (node (lf 113811198713999) (lf 109963377180726) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 14832771277) (lf 9445818464107209818288)) (node (lf 84023517438318590189256710) (lf 103915996881045) (lf 5704925252) (lf 1007679)) (node (lf 18144022437905) (lf 4362592311) (lf 17181573280) (lf 3178813))) (node (node (node (lf 7305658333200028598407) (lf 126454038577176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104984289417) (lf 127007486189767) (lf 13429788191944442740780)) (node (node (lf 6493974569610265067656) (lf 117661166649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 647183) (lf 2056371)) (node (lf 118209782210711) (lf 855784546461073558) (lf 47834259308566) (lf 3195139)) (node (lf 864779649745617040) (lf 105015911309471) (lf 130307766132933) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 2064508) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 43985364631620) (lf 62129856897103)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 14027448521) (lf 17181909224)) (node (lf 88520954929289) (lf 16845873339) (lf 16846119067) (lf 3293463)) (node (lf 125905692598437) (lf 106115691421857) (lf 56631426072614) (lf 3211615)))) (node (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 10847144907794660253702) (lf 11953940561512800755716) (lf 128108608430249)) (node (node (lf 7379454317793767399558) (lf 126455112319016) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7449485359) (lf 1794253) (lf 62129789829168)) (node (lf 17044108140551) (lf 12282405043) (lf 5839151123) (lf 139105067180253)) (node (lf 4228112407) (lf 106115557138605) (lf 712783) (lf 3162411))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 47834058006599) (lf 1941613)) (node (node (lf 113811198828687) (lf 126456051843126) (lf 113811198828687) (lf 113811198828687)) (lf 16040452239) (lf 13758931085) (lf 1007699)) (node (lf 118207768879251) (lf 846776247694688404) (lf 117112149942421) (lf 17249050873)) (node (lf 1297054836638023696) (lf 4228341815) (lf 194620404039779) (lf 3211583))) (node (node (node (lf 40133852209159) (lf 1294366) (lf 40133852209159) (lf 40133852209159)) (lf 1044928033423917192) (lf 127007083520135) (lf 139104396091597)) (node (node (lf 7674638256168252850312) (lf 136352864600136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91880723694654925561987088) (lf 13893165199) (lf 1126035161941164210)) (node (lf 7896026202252887867526) (lf 1107989974220062870) (lf 1108003719927611542) (lf 3293443)) (node (lf 55528357437477) (lf 860289795624386718) (lf 1062977070778040516) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 105563719991326) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 43985364615176) (lf 7449927727)) (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 132505178595473) (lf 8389615675)) (node (lf 84122707067016) (lf 16845856923) (lf 68725718556749) (lf 3178785)) (node (lf 125906229502117) (lf 869299194305052832) (lf 131407143297191) (lf 3318163))))) (node (node (node (node (node (lf 141838207991812) (lf 3309923) (lf 141838207991812) (lf 141838207991812)) (lf 1026919682631049348) (lf 1153027620096835744) (lf 9076870068535266164902)) (node (node (lf 110510650499205) (lf 126454441230366) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 1044949476249747652) (lf 131407143362735)) (node (lf 117110136316053) (lf 8855301943827497320616) (lf 14027432081) (lf 16846119099)) (node (lf 102815008776339) (lf 68723570860085) (lf 14832853205) (lf 3178789))) (node (node (node (lf 11074117765) (lf 1179664) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 125908377215173) (lf 136904835899561)) (node (node (lf 112161729937549) (lf 109963242962996) (lf 112161729937549) (lf 112161729937549)) (lf 7449600047) (lf 6241787981) (lf 132507057856721)) (node (lf 47832447000599) (lf 12550824083) (lf 14295916691) (lf 1153060609606910172)) (node (lf 87421577519247) (lf 1135012671898730668) (lf 17248788689) (lf 3326251))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 22542538801160) (lf 56629748359175) (lf 68727060930605)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 1695823) (lf 67076786634802)) (node (lf 118207768879239) (lf 34638307581975) (lf 990909030104334484) (lf 17249018097)) (node (lf 106113677910161) (lf 4228243487) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 40133852209157) (lf 1638472) (lf 40133852209157) (lf 40133852209157)) (lf 483375) (lf 963883583378350214) (lf 130307497500845)) (node (node (lf 5570224147) (lf 131955623329876) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 62127843434513) (lf 16577781943)) (node (lf 17593863946248) (lf 8254890043) (lf 6241869907) (lf 3293449)) (node (lf 55528894341157) (lf 35738221944865) (lf 1892455) (lf 3227987)))) (node (node (node (node (lf 9798992004) (lf 3244397) (lf 9798992004) (lf 9798992004)) (lf 56628003282983) (lf 42336097181701) (lf 128108608659657)) (node (node (lf 92919001391241) (lf 98967321215016) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 1044949476249747592) (lf 131407076245678)) (node (lf 954862087250813074) (lf 3691421747) (lf 16174948497) (lf 68727731888189)) (node (lf 119857371898002) (lf 68723570810925) (lf 16980353237) (lf 3326245))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 117111747289221) (lf 132506789159081)) (node (node (lf 113809185431687) (lf 131953475846196) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 7315628109) (lf 9445818464107210014928)) (node (lf 47832447049751) (lf 4026966066) (lf 1744981) (lf 1153060608667254972)) (node (lf 855771900802154638) (lf 4362592315) (lf 14765654176) (lf 3227955))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (lf 128104447402121) (lf 12027736546106405347334) (lf 13429788193594314358828)) (node (node (lf 44533509529617) (lf 136352327729216) (lf 44533509529617) (lf 44533509529617)) (lf 26941055115281) (lf 647239) (lf 2023603)) (node (lf 118209782145171) (lf 34088551759894) (lf 5839151127) (lf 1157563659344281792)) (node (lf 10805780625) (lf 106115691372719) (lf 59380406698020) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 1884262) (lf 40134926016521) (lf 40134926016521)) (lf 1532079) (lf 40136939708425) (lf 1135037413527748780)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 132503030849681) (lf 12396576851988690042896) (lf 140754200477928)) (node (lf 2147688456) (lf 12819341499) (lf 16846135515) (lf 3211543)) (node (lf 10773348927599370608644) (lf 35738289045536) (lf 61029808136231) (lf 3277149)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 55531042086981) (lf 132506789404841)) (node (node (lf 6198790635083801870468) (lf 116559507521576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 745551) (lf 62129856716849)) (node (lf 17044108140563) (lf 3691405331) (lf 6107603027) (lf 68727664771132)) (node (lf 2214846491) (lf 106115557187765) (lf 745559) (lf 3260711))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (lf 1035923583082487942) (lf 1026932878649892996) (lf 9150634525732254580904)) (node (node (lf 96217938911367) (lf 116560447045686) (lf 96217938911367) (lf 96217938911367)) (lf 16040452263) (lf 15906513101) (lf 9445818464106941382832)) (node (lf 84023517546408279781031942) (lf 103366241173668) (lf 6174711876) (lf 909375)) (node (lf 35736342749209) (lf 35738356146207) (lf 140752254009504) (lf 3244349))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 113812943986823) (lf 139104396091621)) (node (node (lf 7674566190327676371080) (lf 125357748158536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 14027448519) (lf 1859795)) (node (lf 118209782145159) (lf 1107989974220161190) (lf 135254360342726) (lf 3227907)) (node (lf 1351717) (lf 105015642808479) (lf 130307766132901) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 92369580261406) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 360328107062231048) (lf 7584211023)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 132505178595529) (lf 2056315)) (node (lf 720660063086346376) (lf 12819325083) (lf 1126020867820241050) (lf 3326231)) (node (lf 99517145063557) (lf 106115691323553) (lf 60480052314150) (lf 3244383)))) (node (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 10847144912192706764806) (lf 11953940565911115702276) (lf 136905372803301)) (node (node (lf 7379454317793767399556) (lf 131952670539816) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4228243495) (lf 1794255) (lf 62129789599792)) (node (lf 30238650343447) (lf 12550840499) (lf 6107586579) (lf 139105067180221)) (node (lf 88521357615255) (lf 139101174472885) (lf 5839118367) (lf 3195179))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 56630151028807) (lf 68727060930661)) (node (node (lf 783713206245908614) (lf 131953610063926) (lf 783713206245908614) (lf 783713206245908614)) (lf 8781505959783715618958) (lf 15906611405) (lf 1007667)) (node (lf 87421443301511) (lf 103366241058964) (lf 121510330671253) (lf 141304224751809)) (node (lf 1297071879269629968) (lf 4228341791) (lf 15504023779) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 1376296) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915957384) (lf 127008023109831) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645491191848) (lf 16040714383) (lf 16712130791)) (node (lf 7896026205551422750854) (lf 9076653868811560468630) (lf 135254360244374) (lf 3318163)) (node (lf 29139809902597) (lf 1581121) (lf 1062977070778040484) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 109961766567966) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 114912455614661) (lf 13503521126143398363182)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 14027432137) (lf 1007707)) (node (lf 87971199107208) (lf 9224227824150620029082) (lf 1567303803656110156) (lf 3211553)) (node (lf 125905692565637) (lf 1153027620231151792) (lf 9076870068535266394310) (lf 3342687))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e03b8083001d 0xd561aa86cf06b9 0x14c21aec31d06b1 0x174a484c7130d7a) (w 0x3a485c63f0822 0x243e03f890d8116 0xd32488c30f065d 0xd22489c5f50d86)) (q (w 0x7b413483c30416 0x1d4c3ac87870f42 0x245600387510eae 0x245e36786d90c01) (w 0x1ce248cc12702d1 0x2bc06c491b8ce6 0x10da48ec4a10152 0x15042a18657005a))) (q (q (w 0x247e29287030e4e 0xd2a490c0ed0319 0x1b4c2a149238d7e 0xc3c1a549258e4e) (w 0x14ca494c12f124f 0x40c007492b8a2a 0x1be438b492d81fa 0x4e409f800e925f)) (q (w 0x1564366855e9263 0x15122afc4530ab3 0x24d608489338852 0x23423cbc8190f2d) (w 0x1c9a49bc73d0e96 0x72c44649398d92 0x7140bf493b91a2 0xf341e98270927b)))) (q (q (q (w 0xf4e0e1817e879b 0x150a49fc5bb0be1 0x208c3eb4941820e 0x2516411879e9287) (w 0x5fc0e881c510f9 0x252631886f4928f 0x2134429862510b1 0x253622c86049297)) (q (w 0x15724a7c6e906b1 0x10842a0495188b2 0x255637c873892a7 0x1bd24abc45b0ab1) (w 0x7c413849598c56 0x2184083886892b7 0x257e367833892bb 0x9c24b0c76f0269))) (q (q (w 0xc3c198496385e2 0xd224b3c01512cb 0xfba150c2a50542 0xbfc20342a5876a) (w 0x25ae28485b692d3 0x25b64698107114d 0x1cba4b7c6bf0e71 0x1d7c3ba49718cae)) (q (w 0x22bc08388e68ebf 0x25ce339869e8eeb 0x12643d287fd0fb9 0x1b84378497584d2) (w 0x25e637186f092ef 0x25ee08083210671 0x1bca4bec101001d 0xbfc1ff497f8c62))))) (q (q (q (q (w 0x260e1cf872a9303 0x1e9e13487630f4d 0xd524c2c5230a85 0x26261e889878452) (w 0x17424c5c32506b1 0x1c14138498d8d86 0x1dc640f8770931f 0x123a4c8c31d0671)) (q (w 0x1dda4c9c48d0966 0xa0413847778ec6 0x265e32e872e932b 0x3a4ccc45b0ab9) (w 0x88c1aa499b864a 0x267e339869a933b 0x23124d0c1d11149 0x74446349a383a2))) (q (q (w 0x269e31e872e934b 0xd6a4d4c6570d5d 0x15da4d5c6cd0db6 0x16442d649ad8e06) (w 0x26c63628534935f 0x97a3d2c7a504d1 0x1a3a4d9c61d045a 0x1d3435b49b589b6)) (q (w 0x26e625c84a0936f 0x10124ddc6bf0661 0x4f400749bd85fe 0xd6a4e0c147137f) (w 0x4ec00749c38dd2 0x97a4e3c145138b 0x25f24e4c62f05fe 0x78419949cb8212)))) (q (q (q (w 0x273e1da83ea939b 0x4144e8c0ff001d 0x275616b83ee93a7 0x1c52048c09102fd) (w 0x276631e89d78df2 0xd224edc38b125d 0x277e18789dd876a 0x1b724f0c4270bc1)) (q (w 0x1b1419749e38e0e 0x279e075800e93cb 0x27a624c89431029 0x102423a49eb8cfe) (w 0x27be1dd83ee93db 0x1d5a4f8c06f1049 0xa3433649f3903e 0x9c24fac5dd0bc2))) (q (q (w 0xac10149f78746 0x27de1cd89f693f3 0x27cc3ec49fb8672 0x1c524f9c499000e) (w 0xde438449fd8c7a 0x280621989f493ff 0x1f62501c30f0659 0x1aec2e74a05903e)) (q (w 0x282618e833a940f 0xd22505c6630bb9 0xc3c1a44a0d8d86 0x28460f085d0941f) (w 0x6bc0d4837707b1 0x1d863b1876087b3 0x17323b1c32101f5 0x28562988a138d82)))))) (q (q (q (q (q (w 0xce41ea828904e1 0x285e18e835d0676 0x286636e85750e11 0x91250dc0870921) (w 0xc8c1384a1d83c2 0x288637c8712943f 0x1b72511c6c10a69 0x7842e94a258e06)) (q (w 0x232420888c2944f 0x28ae1c084029453 0x28b645d863f117d 0x1c52517c07108f5) (w 0xb041f84a318c8e 0xb5c1244a338d6e 0x28de34a8714946b 0x1c4a51cc4110a61))) (q (q (w 0x1e841344a3b8c7a 0x1c3ab87590f43 0x1d643ab8006947b 0x1d6636285328eaf) (w 0x28fe15982ab07fd 0x219a520c7590661 0x104423c4a4380e2 0x291e27186b6948b)) (q (w 0xd3a524c4b30869 0x14a44f14a4b822a 0x293e0178202949b 0x22aa528c07108f1) (w 0x2072529c8a70822 0x4540b44a558f4e 0x2054411875494af 0x22d252cc67f000e)))) (q (q (q (w 0x1c4a52dc8bb0822 0x290c42f4a5d895a 0x298650f835894bf 0xc7419b4a63845e) (w 0x299e038824894cb 0x298c19183790db9 0x9c2534c22f04e2 0x7f45324a6b844e)) (q (w 0x29be25d843494db 0x29c629986bd0e25 0x22d2539c6bf0e25 0x173253ac8950456) (w 0x1f6424c4a778d76 0x29e61cb82708fb3 0x11d253dc63f10d9 0xbc21a4a7d8822))) (q (q (w 0x2a064d8833094ff 0xce2541c02b0671 0x1b7c3794a858512 0x2a2608f8168950f) (w 0x20aa545c73b0ddd 0x177a546c07100da 0x47c1a74a8f8cca 0x1d4c3a880069523)) (q (w 0x2a423a9c1230ea3 0x48c0b64a93878a 0x2a5e090887a952b 0x128254cc30f0699) (w 0x27ea54dc5930b16 0x149c00749fb863a 0x1554362834c953b 0x2a8621985e0953f))))) (q (q (q (q (w 0x236a551c6c50aa9 0x2a961f8807105ae 0x91a553c02f001d 0x4542ad4aa983c2) (w 0xcbc35f87169557 0x2abe2198548955b 0x2aa2558c9cd10d9 0xc9436e4aa980e2)) (q (w 0xb5c4384ab38a4e 0x2ade04180d6956b 0x80a527ca4f0bb9 0x4541a64ab9804e) (w 0x2af607681a89577 0x283a55fc1430ab5 0x1e7c1344ac18766 0x295433f479f9046))) (q (q (w 0x2b0e291855a94ab 0xdee1be837b0db9 0xdf6323838f0e29 0x250e24c89430fe9) (w 0x602562c2b50185 0xe7453c4ac7812a 0x2b2614483a694f3 0x2b2e135826f074d)) (q (w 0x16ba566c6bd0a69 0x18f434e4acf89ae 0x2b4e31e85de95a3 0xfaa56ac5230a89) (w 0x5041ac4ad78366 0xcc436185ce95b3 0x2b7615a80c495b7 0x2b7e2aa86c10be1)))) (q (q (q (w 0x101420082eb14f1 0x1ca42eb833695c3 0x1bd437886c90d9e 0x1b54140833695c7) (w 0x11ea572c2870e52 0x25143c94ae789da 0x1d1c377494584d2 0x2bae36f861315d3)) (q (w 0x2bb6135826d07b5 0x1b7c30685bf0c09 0x2c004815a95df 0x2bce3a5897695e3) (w 0x299257ac36f074d 0x155a541c31d1506 0x14ac2ae4af78a52 0x3a57cc6e9029e))) (q (q (w 0x1aec3894afb829e 0x1ac4194afd8b9a 0x19cc2fb4aff80e2 0x16ec2f94b018886) (w 0xc7c10283369607 0x14c1ad4b0584da 0x136c3464b0780a2 0x19ec33e89749613)) (q (w 0x2c3636085f49617 0x1bca587c5bf0c01 0xacc11b46198c32 0x1b6c4d583591623) (w 0x2c5610985f69627 0x1140bf4b178ce6 0xd645838b109633 0x2c460a4855d06b6))))))) (q (q (q (q (q (q (w 0xcea58dc6731605 0x2c7608181810042 0x1a7258fc6730be1 0x1aec2f84b218ce6) (w 0x164427f85b69647 0x101c17c83cc964b 0x13e42da4b278802 0x2cae31f87149653)) (q (w 0x2232596c43b0c11 0x7c0bd4b2f8b42 0x18343794b3182fe 0xdbc5644b338dbe) (w 0x11f2564c33b0672 0x2cde0378b3589da 0xf3259cc2ab0809 0x2cee200840705ee))) (q (q (w 0xf2c1e782f904e1 0xd5a59ec401080e 0x2c342aa4b3f845e 0x2d0621d85f4961b) (w 0x1d14395858f0219 0x2d161e582709687 0x2d1e00f8021067d 0x1ca25a4c04f0469)) (q (w 0x19cc4724b4b8cae 0x110c2aa4b4d91ce 0x26561568994969f 0x26525a8c0470c09) (w 0x101c19c833f063e 0x2d56083854496a7 0xcea5abc6d9066d 0x148c5aa4b598db2)))) (q (q (q (w 0x2d7625b85b696b7 0x1a5afc4c30151 0x1b9430247618ec2 0x11f25b0c5bf0c16) (w 0xbb453c4b6380de 0x2d9e119835a96cb 0x10145b4c3cf14f1 0x110c2fb4b6b880e)) (q (w 0x222e2d0888a96db 0xcea5b7c36f07b5 0xadc1ab4b718402 0xd74159835a96e7) (w 0x1c141388b75863a 0x13b44b94b778d92 0x2dee3738b3e96f3 0x2dba5bec6e706b9))) (q (q (w 0x123a5bfc35d16ea 0x2a1419d4b8188ba 0x2e0e1d58354950b 0x20f616b82d51079) (w 0x6ba5c2c5ab0301 0x2e1e1eb8355056a 0x1a825c4c2ab06a9 0x16ec2fa4b8b89da)) (q (w 0x1cb25c7c443171b 0xa041834b918dee 0x2dd450b8b7e9727 0x215a50bc31d0672) (w 0x8125bfc82505b2 0xcec2a28b95884e 0x2e663a58978972f 0x2e6e41a82d911cd))))) (q (q (q (q (w 0x2e762848615091d 0x2e7e46d82d91065 0x2e8647c82d91071 0x2e8e0e583cd0809) (w 0x20925d2c04f06ad 0x163c2a14ba789da 0xe841cc82709753 0x2eb62d088789757)) (q (w 0xea25d7c5bf0bc5 0x17fa5d8c26b04de 0x2e242024bb38b7e 0x8c2a24b89879e) (w 0x2ede1e88354976b 0x2ee641882d91199 0x12225ddc45d1739 0x28143e14bbd8876))) (q (q (w 0x2cf2502c41d0932 0x101a5b5cb6b16ca 0x178a5dfc39d05f2 0x10025e0c7270da2) (w 0x1caa5a9c39f16a6 0x104447e4bc3931e 0xc840af4bc591be 0xa2c1024bc7863a)) (q (w 0x12c56e4bc9804e 0x2b160258ac495bb 0x1bb25e5c6e306b9 0x1b843794bcd8dc2) (w 0x2f463a38958979f 0x26ca4c4c1511311 0x1b8c56c49b38102 0x186636f861895b3)))) (q (q (q (w 0x298a572c3a315c9 0x71c59d4a638dce 0x2c4e3668b129677 0x1a534c6e714d1) (w 0x1d54003475d8eba 0x1e3ad80068eab 0x9a23adc79d04d1 0x1ebc18d42698f46)) (q (w 0x1e8e3d8831a8f3b 0x126218dc7b30635 0x1f5c24c47af8faa 0x1ece3ed84988f63) (w 0x12623eac7dd0931 0x1f9c29044998fbe 0x14863f485208faf 0x16f23edc8050b79))) (q (q (w 0x200c2de47dd9012 0x1f9e40385bc8fbf 0x1db22dec8010b79 0x20843c8476d9042) (w 0x1d6e410875a8f23 0x16f23d7c8210f5d 0x208c3c445bd9042 0x1fa6411880c8f13)) (q (w 0x1ec23aac8230ea9 0x208c3ef47b19046 0x1e2e40f878a8fbf 0x1f0a3cac81f0f29) (w 0x207c3e647c3903e 0x1e7640f879c8f9b 0x1f6a3ebc81f0fad 0x20643e247db903e)))))) (q (q (q (q (q (w 0x1f3e40c87ce8f8b 0x9a2003c819000d 0x20643d942699032 0x1d9e3fe87668f67) (w 0x1f1a3c1c7fd0f05 0x1ff43e847c78ffa 0x1f963fe87e48fa3 0x1fea3f8c7fd0fe1)) (q (w 0x1ff43ae47fb8ffa 0x1f563fe87d48ebb 0x1dea3c7c7bf0f1d 0x1efc3cd477b8f7e) (w 0x1da63df87688f37 0x1e123ddc7bf0f75 0x1efc18d47858f7e 0x1efe53183548637))) (q (q (w 0x2c423fec49d123d 0x2448e48018dd2 0x201636183309007 0x2eea403c1e115b5) (w 0x10a4007480980fe 0x150c2a48527101b 0xe2c43a48198b1e 0xc4c1888a3c903f)) (q (w 0xccc19781df1043 0x188421384909047 0x84102491d8a12 0x124248fc33b150a) (w 0x298e31085090856 0x8ac56dc6e70c09 0x19ac148872a9623 0x152425d86d317a7)))) (q (q (q (w 0x2f562c789250a86 0x24a2185c2ad0615 0xc8419d4929878a 0xeec1f54bd783f2) (w 0x2f6e082800e97b3 0x2f76284862f091d 0x174413c84ad12e9 0x110c4564bdf8b9e)) (q (w 0x19cc4564be1914e 0xb6c1f74be3915e 0x2f9e0a2800e97cb 0xc745f4c1f70675) (w 0x26ac114800e97d7 0x2f4e5e9872697db 0x25025f7c4f90b59 0x7841964a9d953a))) (q (q (w 0xbac17b8b4497e3 0x10125a2c4070802 0x2eac1758bf3879e 0x1afc5f84bf5968a) (w 0x19c439c4bf79656 0x1b4437b860917f3 0xab415c80d497f7 0x2ffe015833697fb)) (q (w 0x9c4582cb05063e 0x101c2008ae5055a 0xb5c1f84c0196a6 0x146428b89f29807) (w 0x301e1cf8864980b 0x12fc604c28d0cd5 0x1b3c394872b066e 0x26c41974c0b8d92))))) (q (q (q (q (w 0x1cac143898e981b 0x85451e498f8e5e 0x19c434e4c0f841e 0x30061cf8c009823) (w 0xce4015828d0409 0x1cbc39586d5066e 0x305610482449827 0x2c1618f8b050671)) (q (w 0x305e17b82eb04e1 0x17ca60cc1190ead 0x306e2dd86730426 0x60a60ec6410931) (w 0x1b5439640e381c6 0x307e369855c8307 0xe52610c2131605 0x20e21cac75b0f6a))) (q (q (w 0x1dca611c885038e 0x1952612c137000e 0x14da613c7d51022 0x145c2994c29895a) (w 0x30b618b834a9857 0x17143634c2f8232 0x30ce0d98a569863 0x5a261ac5c90d8d)) (q (w 0x1b141a54c37822e 0x30ee60285349873 0x54c61ec14d001d 0x310625e80a8987f) (w 0x10da621c3b510c9 0x4240074c45805e 0x312610985f4988f 0x150a2c9c59312a5)))) (q (q (q (w 0x16ec58f4c4b8212 0x313e35f8348989b 0x1d82628c45910dd 0x104423e4c538422) (w 0x8441a64c5580e2 0x316631e869a98af 0x5b262dc3d107f9 0x306262ec05b023a)) (q (w 0x1c40b74c198246 0x3186628886698bf 0x148c52bca570ab5 0x319608f834a98c7) (w 0x1732633c15312ad 0x1be45954c698c7e 0x31b647588e318d7 0x31be3ad87b50721))) (q (q (w 0x2662638c4d30d3d 0x1bf438b499982a6 0x31d631f8a2098e7 0x2bea63bc6e50aad) (w 0xa7439c4afb82ae 0x1bdc5fc4c798536 0x1ce433886b497f3 0x31f63d887e298f7)) (q (w 0x31fe3d7880b0ca5 0x31fa640c41110cd 0x313c63c4c8384f2 0x1ea214dc29b0532) (w 0xb8e1718c4f8eb6 0x1ca45fccbf90d69 0x321e1de8348990b 0x322637284590aad)))))))) (q (q (q (q (q (q (q (w 0x1282329c2790ca5 0xc546434c8b88a6 0x3236035816e990f 0x2b0a647c06502dd) (w 0x2304648c6e902aa 0x325636185f49927 0x325e32584171429 0x2bf632584a515f9)) (q (w 0x2c0a64cc03d0be9 0x173a64dc29d0532 0x134c2f84c9d8b76 0x32861cf8874993f) (w 0x3262651c39f1321 0x1d5c3d64c998076 0x32962dd85cc8f5b 0x329e46889f70679))) (q (q (w 0x174a654c39f14c9 0x1caa655c4ab095e 0xe7c656c33d0daa 0x32c625785cc995f) (w 0x3262659c4590bfd 0x148c2a34cb58b76 0x32e631e8726996f 0x1c5265dc64d0ba5)) (q (w 0xfaa65ec64d04ee 0x171c3634cbf875e 0xe141d683ea8b8f 0x19345038cbc9983) (w 0x32f632f8204940f 0x14ca661c05b1529 0x1941254cc581ce 0x8fc1a64cc783c6)))) (q (q (q (w 0x332e374835c9993 0xd7a666c23306bd 0x75c2e94ccf82aa 0x334e36d855a99a3) (w 0x335625284a91429 0x45466bc43b0ab1 0x336e1db83ee99b3 0x138266ec7010e71)) (q (w 0x2cc27e868108be 0x1f54408865089fb 0x317461b8a3c99bf 0x18f435c4ce1991e) (w 0x32fe1c28cbe99c7 0x339616182cd0f49 0x339e341822f0c01 0x156a674c3cf07fd))) (q (q (w 0x2e5a675c6e915f6 0x24d41908101150a 0x33b60ab855c972f 0x14c2677c6e908b6) (w 0xf541384cf18a2e 0x33d620a847899e7 0x1e9267bc213048d 0x144c2984cf9877a)) (q (w 0x33f62918c8899f7 0x69606f81a501b1 0x185467fc459091d 0x340e3e887a49a03) (w 0x341627b85010941 0x150c2a284b9086d 0x342600581011a0f 0x812685c7050e51))))) (q (q (q (q (w 0x1ca2686ca651506 0x343e13889f70cbe 0x156c2ab805102b1 0x344e64787569a23) (w 0x11e262ecc5d186e 0x77465d4d158812 0x345e521816e9977 0x26e62a189b90a89)) (q (w 0x277268cc27712e9 0xbb41384d1b8d7e 0x10ec2b04d1d85f2 0x104429b4d1f822a) (w 0x158436b86049a43 0x349636d83389a47 0x311e623815310b9 0x24d2693c4a50b99))) (q (q (w 0x10942484d298a46 0x34b622c85589a57 0x3a697c4530aad 0x10e424649999332) (w 0xadc11a49939326 0x123a698c6050bfe 0x121a286c07b0a1a 0x2a4a699c48f0046)) (q (w 0x10e42434d358426 0x34e608085449a6f 0x15625ffcbff0671 0x140c2444a4b9496) (w 0x246a212c087084a 0x15bc38445038df2 0x2c0c11e869c9a77 0x55c2ac4d3d8b9e)))) (q (q (q (w 0x14ac0074d3f88b6 0x10ec55d85589a83 0x84c2f985f70d86 0x2cfa6a1c6731577) (w 0x47c4414b3f87ae 0x2ffc65e83369a8b 0x32f636486cf0e52 0x34f62dd86731a79)) (q (w 0x11d26a3c4d90d19 0xb2466d4d49899e 0x336e21f8c9e8593 0x352e206864b0b99) (w 0xd2a6a6c56b0d8d 0x10da6a7c11f0766 0xfc2264d518976 0x10743e388109aa7))) (q (q (w 0x15c12d48118ca2 0x355e10b83489aab 0x8641a64d598762 0x1e943d0875d1832) (w 0x133426485f09ab7 0x1e4042800e9abb 0x358621d84749abf 0x358e06e801d01b5)) (q (w 0x7aa6b2c22306ad 0x106c29b4d6784fa 0x35ae1c587149ad3 0x16346b6c5870941) (w 0x1d6c40586509adf 0x1c3b981329ae3 0x18ac3a486f4800f 0x37400e80a88ee7)))))) (q (q (q (q (q (w 0x4541aa4d7381b6 0x35de27a85b49aeb 0x6ac0d482b90185 0x1bc26bdc49f1af3) (w 0x13040544d7d8e7a 0x35c06e8285004a 0x35fe31f869c8983 0x3f46c0c07f001d)) (q (w 0x6026c1c17b02fe 0x2d4a6c2c08b0206 0x1d043934b538e8a 0xf6e1ed83589b0f) (w 0x15226c4c6e31af9 0x195c3934d8b8b1e 0x444006809a9b1b 0x363e598817b02fe))) (q (q (w 0x2e246c8cbab0801 0x2eac68e8bf29b27 0x2d9a6cacb3d0732 0x5240bd4b678dce) (w 0x2d460228b509b2f 0x5f26ccc6590bc9 0x17326cdc35b008a 0x5242ad4d9d8c7a)) (q (w 0x36563a18d949b3f 0x1bc26d0c0830301 0x1cec3784da38e7e 0x5244d5855c9b4b) (w 0x36a631286f29b4f 0x1b846d5c52b0ab5 0x36be09f817e9b5b 0x17c26d8c0770382)))) (q (q (q (w 0x3a6d9c675087e 0x32f46054db58272 0xbc2ec8204997b 0x5ec02181809b6f) (w 0x2e562148b949b73 0x36ee3a887c10839 0xcec6deca850409 0xad437382369b7f)) (q (w 0x370e332872c9b83 0x177a061c0c3035d 0x15826e2c65b03fa 0xf5c56c4dc78a26) (w 0x37262df85de95b3 0x17726e5c61f0ddd 0x2dca6e6c60d0b7e 0x5440074b738576))) (q (q (w 0x148c2ae4dcf8296 0x2e565ca85489ba3 0xc743718ba51795 0x374e0278236974b) (w 0x375636f860d0ddd 0x1d826ebc73f12ed 0x31a26ecc11b024a 0x1e2c3ec4c698b76)) (q (w 0x377629185409bb7 0x16ec6efc4110ba1 0x378e01380d49bc3 0x2cd26f2c4270a81) (w 0x2e5419d4de780da 0x37ae1e589949bd3 0x37b61aa82ab046d 0x1cba6f5cdeb14c9))))) (q (q (q (q (w 0x142435c4def8b1e 0xd5402581ae9be3 0x2b9e0368ae69be7 0x37425fac1d317e9) (w 0x14242da4df582ae 0x30ae2b28c2a9bef 0x1b726fcc1270aa9 0xed41a54dfb8b7e)) (q (w 0x37fe1c58bf69bfb 0x150a700c6f90d8d 0x2a9a701c541005a 0x381619f83390642) (w 0x28dc39c4e078a8e 0x38260e285b0946f 0x16ca705c5090b59 0x383e3a08e0d8a1e))) (q (q (w 0xcfa708c4550bfd 0x138c2d74e1383f2 0x385e3728cb29c2b 0x11d270cc1b913dd) (w 0x1b942ae4e1b89c6 0x387e14682029c3b 0x2542710c1c302f5 0x176c2a349518dca)) (q (w 0x389621385449c47 0x197469bcd331a6d 0x16d2713cdf10a12 0x1b842ad4e2989f6) (w 0x38b61878c649c57 0x38be2a184b90a89 0x1bd2718c2d507dd 0xc3c3634e338e96)))) (q (q (q (w 0x38b61e28e2c9c6b 0x152271bc3b51235 0x1442ad4e398b1a 0x11842ac4e3b8aae) (w 0x1b842918e3a9c7b 0x39060a985609c7f 0x177a574c6e115d1 0x138c2d64e438cae)) (q (w 0x391e25d87269c8b 0x362c36685d50dd9 0x197421b4e49924a 0xf341fe4e4b8cae) (w 0x393e369872a9c9b 0x394636486d31c75 0x16c25aecb5d0e5d 0x39563a28e5383a2))) (q (q (w 0xfaa72bc3c50a05 0x109c2a44e59836e 0xc8429580fa9cb7 0x342a72ec13d01fa) (w 0x51c71e4d0b8cae 0x397e0458a629c7b 0x38924abc14712ad 0x16fc2f04e618a4e)) (q (w 0x39963a289829cc7 0x31da733c3b507d1 0x1c9a63bc45f0a46 0x12dc734c5410da6) (w 0x22c2444e6b8966 0x1b9422c86069cdb 0x39c60e885b49cdf 0x37f2518c38d1461))))))) (q (q (q (q (q (q (w 0x39d60938e73861e 0x39de16d84ed0d3d 0x38ea73cc2910cd9 0x186c3794e7b8a52) (w 0x39f616b869e8c37 0x247a73fc52b12a1 0x109c2434e81812a 0x3a0e22984f70c42)) (q (w 0x1ac2742c1d70bc9 0x51c2ac4e878d0a 0x3a2e08389849d13 0x156a746c4271bb9) (w 0xac43474e8f8a52 0x178470f85dc9d23 0x14242484e1f8dae 0x3a56115825c9d27))) (q (q (w 0x5fa74bc0ff1cc1 0x3a6e0a28e9980fe 0x1a826cdc1451b35 0x25c274ec72d0c7a) (w 0x1ba41af4e9f8e82 0x3a8e2c785409d43 0xcea752c22b06b5 0xb40be4ea7820e)) (q (w 0x11c6d34ea98046 0x1bca755c6e9008a 0x1ba45614ead8dc6 0x3ac63098a8a9d5f) (w 0x1cb2759c6e31b51 0x3f419d4eb58af2 0x2540bf4eb783f2 0x3a06740817c9d73)))) (q (q (q (w 0x282275dc28b0405 0xe2c1f54ebd83f2 0x3b0604384889d7f 0x121c69984bb0871) (w 0x156c2328d409d87 0x1a32762c6e50ab2 0xc7c19b4ec78562 0xb944b14ec983f2)) (q (w 0x89c174825e92c7 0x3b3637383569d97 0x124426d804708d5 0x14fc21c4ecf890e) (w 0x159424c4ed1805a 0xf0c4ba4ed3895e 0xa8c10d4ed5877a 0x2c4276bc5f10bea))) (q (q (w 0x12ac23a4ed98b7e 0x3b6e32284e90e26 0x1d8e29381010ec5 0x3b760f0838b0ca9) (w 0x26b255ec0eb1579 0x64a4d6c5890a52 0x13fc2504edf86ee 0x5040604ee189ea)) (q (w 0x30656283550092 0x76013801d04ad 0x3b8e015801f04ad 0x6a2410c821065d) (w 0xbcc12d4ee59dbe 0x1562042c08503e6 0x184476c4ee78292 0x254e2c689529db3))))) (q (q (q (q (w 0x1e2c0988c5703d9 0x3ba63d287a10eba 0xe3c196827d0e31 0xd3401f85548e33) (w 0x205433f4eeb8262 0x3bb628a8b4e902b 0x2fa2777c579125d 0x8bc5874ef18212)) (q (w 0x3aae755817e961f 0xcea779c58f1d15 0x19ac3944ef58db6 0x70c2004ef78b22) (w 0x3bee2918e249df3 0x3bf631e83810e59 0x11d2659c5bf1965 0x7442024eff895a))) (q (q (w 0x3c0e32887149e03 0x744782c107158d 0x2e5e2938b969e0f 0x3b22726c1c31c99) (w 0x136c2334f09872e 0x5da786c6011e17 0x2c42787c14500fa 0x11743024f0d9e1a)) (q (w 0x7cc1304f11845a 0x3c5625b85dc9e27 0x3ea78bc381134d 0x393c5d44187830e) (w 0x1b9c5874e4f8b1e 0x12bc25386a0961f 0x3c6e143866a9e33 0x18fc78ec38b13ad)))) (q (q (q (w 0x3c8604481809e3f 0x1ae273fc13d1cfd 0x2d72791c65d0a0a 0x143c2da4b5d8b22) (w 0x148c5d44f25839e 0x3b4625c8ed09e4f 0x2cfa794c5231c55 0x12d47354b3f8dce)) (q (w 0x37ee36f8dfa9cd7 0x3b2a6fac6e91be9 0x162c3fe4ecb8c2e 0x325e2be8c968ffb) (w 0xb226d3c6e91b4d 0x3ac62342c98372 0x2fd63a28bf4988f 0x2fea76ec27b1db9))) (q (q (w 0x9d45034bfb8d92 0x37a65428de8940f 0x27a713c7411c4d 0x44a04ec09d0012) (w 0x181a04fc10f0016 0x3ada087c6030d96 0x149c68441138642 0x181e2538cd48c07)) (q (w 0x264a57ec4a715f9 0x25924c9c48d005a 0x7c46544cd583c2 0x28462dd8a109a13) (w 0x1cbc65686d31c45 0x27c44264cad8e56 0x326c12249f195fe 0x3cae0f483309d6f)))))) (q (q (q (q (q (w 0x3cb610a805b048d 0x1b72797c6e30ddd 0x12ec39745c18b82 0x291e3388a469e63) (w 0x49c799c07102d5 0x3cde28585b69e6b 0x155279cc4b914fd 0x110c79dc51d0236)) (q (w 0x3cbe3168f2e9e7b 0xd2279fc7ad05c1 0x17ca7a0c36306ca 0x176421b4a0d941a) (w 0x1f400745d9805e 0x3d1622185f09e87 0x49c0b54f478b76 0x197c1d1872e9e93))) (q (q (w 0x3d3636085329e97 0x4427a7c0370435 0x17327a8c00d0012 0x1b042068f538c82) (w 0x12642bd85309eab 0xd327abc7611b76 0x14c27acc12b062e 0x7ba7adc57d14ba)) (q (w 0x40c6d04f5d84ea 0x4f407e817a9b43 0x41c6de8ea69ebf 0x3d860e881809b7b) (w 0x14cc29b84131809 0x1a7a7b1c7110c8a 0x14827b2c2990546 0xec09a45218ad6)))) (q (q (q (w 0x180a7b3c34b0692 0x15625ebc10117ae 0x15627b4c04f00a6 0x3b127b5c043008e) (w 0x25d27b6c00b029a 0x17442e784ad0c86 0x1b9422c8af69edf 0x3b062148ec09ee3)) (q (w 0x113a7b9c9230e71 0x14d27bac7610fa6 0x16744ba4f778832 0xc441974f798b2e) (w 0x141c27d84a09ef7 0x2f4c33287269efb 0x4840db816c9eff 0x2a2e3708a8a9f03))) (q (q (w 0x3ab272cc3bb1cb1 0x1b846d24f838c4e 0x19dc33d88fe9f0b 0x1d743cc821c9f0f) (w 0x32ce3078cb29f13 0x18027c5c6311d59 0x3e362df822b0c22 0xd6c7c7c22304e1)) (q (w 0x3e4636486d50e0a 0x3e4e14682810d65 0x1d9603a87510ec9 0x3e563d087950435) (w 0x3e5e32e85010d5d 0x3e661a686c30be5 0x3e6e10b83c3141d 0x1ba47cec14f0ab5))))) (q (q (q (q (w 0x12e47984f9f8a56 0x3e860f083309e63 0x9627d1c08d001d 0x1c9a7d2c25f0042) (w 0x2e9c4264fa78daa 0x6d442e4ba790ae 0x3eae0e885b69f53 0x64a7d6ca6b021d)) (q (w 0x5e207cc0f90ae6 0x3aba2b9c1471ed6 0x1fac2bf4eaf8292 0x11a42ac4faf8f5e) (w 0x17927d9cec51f63 0xa8c5074fb583fe 0x15ec76a897512aa 0x3ede1c783870afa))) (q (q (w 0x3ee633b84cb0d35 0x5a27ddc4110a69 0x3efe0db8fbd8242 0x3f06135826f0749) (w 0x19fa7e1c1e70659 0x40c5b84fc5853a 0x3f2620589f29f8f 0x10d4011802d0301)) (q (w 0x3a963738ea49f97 0x3f3621481050a91 0x10a42a4801f0911 0x2cb61048b2c9f9f) (w 0x3f4618781270695 0x18227e9c1e11481 0x8243044fd5846a 0x3f6602384669faf)))) (q (q (q (w 0x2d527edc1e10495 0x36e419c8e050db6 0x14c2ff4fdd820e 0x1f342274fdf8c02) (w 0x11947204fe18fb2 0x3f8e0a4835a9c83 0x6027f2c5eb0691 0x283a7f3c17f01d6)) (q (w 0x84c5484fe98426 0x3fae3398d7e9523 0x3fb639c859b1615 0x13ba7f7c1b502d9) (w 0x1b846d44ff198fa 0x3fd666b85f69fe7 0x1bd27fbc64712e9 0x84c1244ff98c4a))) (q (q (w 0xd5c6e983589ff7 0x3ff639b834e9ba7 0x3d827ffc9351b79 0x400e0459001820a) (w 0x16da802c1050301 0x10ec087500783a6 0x402e0358248a013 0x37e2806c38118d5)) (q (w 0x177a807c34d0d8a 0x14743634a4f949e 0x404e3ed86c6a023 0x2c6280ac7350d8d) (w 0x5240bf4b19809e 0xb4076800ea02f 0x406e0db89eea033 0x399a6dec31d1b79))))))))) (q (q (q (q (q (q (q (q (w 0x30e46fc501d8582 0x148c751501f824e 0x408e2918e02a043 0x6dc1f750258b1e) (w 0x40a64d5855aa04f 0x40ae3c9827b0f3d 0xd5a816c14106a9 0x154c1a7502f863a)) (q (w 0x9ec13f85cea063 0xe0c1c487a6a067 0x40de1098a1ca06b 0x40e61888313181d) (w 0x32561098c9513b9 0x40ee1c2838d12e9 0x258618b875512c1 0x2c3281ec1df0495))) (q (q (w 0x1e82586c44b0262 0x15ec389503f8f16 0x1b3c19b50418df6 0x4116038824aa087) (w 0x32526bac3ab1ae9 0x40c610983b52062 0x3272823c05308d1 0x412e31f904983c2)) (q (w 0x1044826c5150a69 0x414610989dea09f 0xcca829c3b50a05 0x8f42f9505583ae) (w 0x41662218c4ca0af 0x25d282dc1d70495 0x3b1282ec6430c82 0x417e0e281431662)))) (q (q (q (w 0x14ca830c4e90d41 0x13423450638a26 0x419660c87a0809b 0x359e2e88d670b99) (w 0xb8a833c3110659 0x1f2420f4c87990e 0x104460650698ec2 0x41b62cb89f2a0d7)) (q (w 0x1044837c57b19e1 0x41ce1898c24a0e3 0x41d60ee82cd0495 0x5aa63ecc7d09e1) (w 0x106c2e850778236 0x112c5c6507983c6 0x167424c507b842a 0x41fe60c8168a0fb))) (q (q (w 0xb84033805d0f59 0x42061d78cdc8f5b 0x2552841c69312a9 0xe1c7bd508586c6) (w 0x42262be8712a10f 0x31c2845c06b09dd 0x1c423e508d8996 0x424614f8248a11f)) (q (w 0x1e84849c2110ead 0x425e16b83e8a12b 0x1c4a82dc07120b5 0x1c5284cc6fb0aca) (w 0x25d484dc6fd070e 0x427e2548654a13b 0xfa2850c6790f41 0x42961c690a385a6))))) (q (q (q (q (w 0x1ece3d987ef0b05 0x12ac3d950a78b3a 0xe401b900ea153 0xdac0c250ab824e) (w 0x42b61d583ea86d7 0x1a6a857c6451f5d 0x42c63228713094e 0x8726a4c4cb1a91)) (q (w 0xebc3d24945928a 0xf4420250b38772 0x2c8e591891aa16b 0x60285bc5151eb5) (w 0x13b47b250b98046 0x42f63728ac2a177 0xd3a85fc2090bed 0x143c35a50c18412))) (q (q (w 0x431648f8176a187 0xe4a863c6bb0be5 0x1d5a864c75b0f6a 0x86458650cb8262) (w 0xa7c15385f2961b 0x283c11e832ca19b 0x9fc35050cf87d2 0x16c092816aa1a3)) (q (w 0xe401f8248a1a7 0x1f2c6ec8555089e 0x3de286ac7b10932 0x160c4aa83850cf2) (w 0x30ac84687af0fd6 0x145429985350956 0x2f9286bc2d707d2 0x190c7bc50d98376)))) (q (q (q (w 0x1cdc34f869d0c0e 0x435a86dc3af0772 0x1fac2c190db214a 0x12ac16b908d0f5e) (w 0x14542998c2b0a6a 0x436e7f08554a1af 0x21b286ec01b0495 0x155286bc85f21ae)) (q (w 0x435c43850df899e 0x1d842258554a1af 0x159467850e19bb2 0xda41b283e899e3) (w 0x32c429847a38f46 0x165c24c4cb1882e 0x327411e8b030cf6 0x194e87088130ca6))) (q (q (w 0x160c2b4c5690d8d 0x43843ae87f30f46 0x30ac26787b28f47 0xca43d1811b0aaa) (w 0x14d420d85330956 0x1e8e83d85bb0a2a 0x438424c8449193d 0x193464e4c9f8a2a)) (q (w 0x4386107823f12ea 0x2c0c12281dd1615 0x1be4363831921c2 0x41dc2aa84cf0b76) (w 0x14542bd8c9f0236 0x12ac3d190e18b76 0x145429a841b0a66 0x438e0dd80748f47)))))) (q (q (q (q (q (w 0x30ac2678c831939 0x46c83b85550486 0x106c29984ab0ca6 0x1b1a329c5150a6a) (w 0x32745ef870d0632 0x41dc2aa8243099e 0x194c2bd8c9f0236 0x106c29984ab0b76)) (q (w 0x194e16185150a6a 0x21ba3d1c7a310dd 0x1e8e3d182d70ca6 0x376461587f30b05) (w 0x14cc29a84ab0aaa 0x125c2c150e58a2a 0x30ac26790d4a1cf 0x14cc29a84ab21ca))) (q (q (w 0x167486a50e98a2a 0x14cc25590e90af6 0x145429a841b0822 0x125c22750e98bce) (w 0x37643e987f30b06 0x123402b816b024a 0x12ac20490e50876 0x14d420d84110a66)) (q (w 0x125e30a85e70a2a 0x1bf412385cb0e29 0x1d743c987a50442 0x5bc09283e70eaa) (w 0xb3420d907702d6 0xda436350eb8586 0xe1438a83eb0b8a 0x58c3ae87a50dfa)))) (q (q (q (w 0x123421d85550236 0x125c875805700b6 0x14d420d84090c2a 0xb0c16685e70a2a) (w 0x170c3d190e921ae 0x14546408534892f 0x133c3d74497892e 0x160c87090d48f47)) (q (w 0x14cc25587a30fd6 0x145429a841b0822 0x3f82640c4cf1856 0x12ac3488c810ca6) (w 0x145429a84110a66 0x194e02d84cf1856 0x1eca24bc49710bd 0x2c8422485970c7e))) (q (q (w 0x376483e50d5989a 0x438637d8716a1af 0x193438a50e98af6 0x84c7ac89f2a1d7) (w 0x104420d90ab1fc2 0x14d47a48c2b0956 0x14546fc84cf0a66 0x88224bc49710be)) (q (w 0x43b6123824b0532 0x328c654802b0219 0x1e142d081bea1df 0x5a403584cf0932) (w 0x327c08d90770aaa 0x32c483c84971856 0x1faa24bc5150b76 0x30ac2c190e50f46))))) (q (q (q (q (w 0x145429985350956 0x327e02d816a8f47 0x113a83bcdd90ec2 0x41dc3e58555000a) (w 0x167424c87b11bb2 0x14cc29a84ab1856 0x14d420d84110a2a 0xeac4aa50e58a2a)) (q (w 0x43ce01f8246a1e3 0x125e42f849721c9 0x43961cf87451825 0xc5c0da836b01d1) (w 0x1da43b08075185e 0x106c85584990ef6 0x3d2461584ab0822 0x133c29985351232))) (q (q (w 0xdae09385151bf2 0x165c76a903321d5 0x43de3f58582a1eb 0x202c781c6fd1e05) (w 0x43e62bd87af12ea 0x88287dc6fd0e29 0x3d740f7824904c6 0x2edc44650fda1da)) (q (w 0x132c24c50ff9182 0x46c6ec8dbb145e 0x1c2c85351018aa6 0x440e2f586c6a14f) (w 0x3de41b1836519ba 0x6fc16c82cf21f2 0x167437c84990f0a 0x429c14c851511a2)))) (q (q (q (w 0x1ebc87c90f6a20b 0xb5c166859d21ef 0x48414c910507ce 0x5c00d824b048e) (w 0x434c2559101191e 0x14cc24b85351856 0x16743d851058a2a 0x49c88290ed0f26)) (q (w 0x12ac88080170036 0x125c61590d30a66 0x2552882c5150a6a 0x43dc1b183652206) (w 0xb6416786f912ea 0x1e6c3c290ed037e 0x91c14c85150932 0x429c87f859d0496))) (q (q (w 0x44141ef82470412 0x440400b801b191e 0x125c08a81270242 0x14d425590d31856) (w 0x2812167c5150a66 0x5ac267807100ca 0x30ac25582cf0aaa 0x125c28a85330a6a)) (q (w 0x125e1c28f02859f 0x1ce2781c201001d 0x264443150a7876a 0x91c7ae8248a207) (w 0xb3e167885e9ebb 0x133c00b846f1409 0x30ac882c55502d6 0x145429985350956))))))) (q (q (q (q (q (q (w 0x3dcc2f7834ea20f 0x7843888332a213 0xb5c457510b900e 0xc4c83b907ca21b) (w 0x441283bc1e10662 0x443283ed0d32202 0x15540b58c810ca6 0x30ac88588a521ae)) (q (w 0x145429985350956 0x41f2329c2cf0f46 0x14cc29a84ab1856 0x3cdc4164c818a2a) (w 0x5a403581b320fb 0x294c3a290d702d6 0x12ac2bc8c2b1162 0x170c28a85330a6a))) (q (q (w 0x12ac61590771902 0x320428a85330a6a 0x41dc8858860a0ef 0x14542998c810ca6) (w 0x42dc24c4653859e 0x32062cb859d0df2 0x43b2167c2cf10c1 0x1e7c26987930be2)) (q (w 0x91c125829912ea 0xc4413b8f78a0ef 0xa6416783310666 0x12ac00d82470496) (w 0x194c03285330a6a 0x79c19942cf8a2a 0xb3c42f46538712 0x5a401c90e2a1af)))) (q (q (q (w 0x1da46ec855502d6 0x16ec70087a2a1c7 0xe43b0844f0626 0x37643e6855502d6) (w 0x12ac2ce84990fb2 0x104420d8c2b0a66 0x43aa3d1c5150a6a 0x142424350eb871a)) (q (w 0x1e92885c6152203 0x1e3c3ee510d862a 0x195c31086b8a21f 0x444e1a286c6a223) (w 0x15ec4ba838521ed 0x43ee1c290faa1ef 0x125e3f484970f3d 0x43dc22490ed0f26))) (q (q (w 0x91c14c82cd05ae 0x12ac00b801b0496 0x104c21e89f28fd3 0xe7c3a28406a22b) (w 0x11241078974a22f 0x446e1b386c6a233 0x181286ec01721b9 0xf3c138511d8466)) (q (w 0x44861ac911f8796 0x448e0e281cf1051 0x1a6a892c79321d9 0x445a893c4c909a2) (w 0xe24199512983a2 0x9e4125512b83b2 0x33ce1eb8cf2a25b 0x1a0c304512f8f7e))))) (q (q (q (q (w 0x44ce2c484a0a263 0x76448a51359aee 0x15289bc1e1061e 0x1e548765139815a) (w 0x44ee12387a12232 0x13e489ec5050941 0x1f1421e841ca27f 0x160c3f587ef0f5e)) (q (w 0x1f543f347c58956 0x10f621e84430fdf 0x28143e084490b79 0x1c3c363843d083a) (w 0x1e823e2c4ab0f8a 0x19528a0c2d1058e 0x15ec3ec5143895e 0xe1c83351458afa))) (q (q (w 0xeb41db87a0a0cf 0xede24990e6875b 0x14cc29a84ab1b75 0x451e0ef8964a1cf) (w 0x2f02653cca71149 0x195c4b8838120aa 0x102c2229114a293 0x45360e2885ca297)) (q (w 0x91a879c03921e5 0x43cc2aa803b006a 0x14cc8548534a1e7 0x14542cb859d229f) (w 0x30606081aea2a3 0x3aea78ccf190f65 0x3c62013c5e3004e 0xfa275dd08d0aca)))) (q (q (q (w 0x19940c14f198712 0x3b4c1898760a2a7 0x14d440383310836 0x15528aac1e10a66) (w 0x133c003c59f000e 0xcc48aa841b0626 0x43cc0f085150a6a 0x1cdc2fb515583c2)) (q (w 0x12628abc2131fd2 0x36ec3b09115000e 0x17da003c5150626 0x25d43ed820f1616) (w 0x8fc23d4dbb8fb2 0x1f243ee841d0bee 0x1b1c2ce8dbaa22b 0x7641c3870f0f8a))) (q (q (w 0x15f40038331065e 0x145429a8c2b0a66 0xb1c16284f0800f 0x1f8c106847b0492) (w 0x1ec44ba844500be 0xc442ce820d940a 0x1f9a162d0f303b2 0x11ec2fb841d0f8e)) (q (w 0x132c26980350076 0x1f1410686c70aaa 0xb1419783870e1e 0x15f400390f303b2) (w 0x145429a8c2b0a66 0xa6489d9076800f 0x92c3618311071e 0x5c1988333048e)))))) (q (q (q (q (q (w 0x15f4003800103be 0x145429985351856 0xb0c16b90f8800f 0x42cc1f4420d8afa) (w 0x15f42b287d5041a 0x454486b8006841b 0x1e86b851522aa 0x132c26987612229)) (q (w 0x1b1c2aa8dbb0256 0x7641c3870f0f8a 0x2594615832f0afa 0x3bac8a385330a6a) (w 0x1c8a88515061e 0x43f2003c00719aa 0x3942aa8b4f08de 0x22ba162c41d0ec2))) (q (q (w 0x1f1c3c647c58e82 0x11ec7ae841d20ef 0x132c2aa80350076 0x155286bc001099e) (w 0x111402f8f5d0076 0x435c3ea8a050f1a 0x12c6e050d78002 0x43e636885dc9b83)) (q (w 0x50487ec1c502f5 0x44ee3a088bea22b 0x30b28aac60b0bb9 0xc5c80a8c2d8256) (w 0x113c1a28554a02b 0x6c2098017048e 0x1f9c80a86c70ec2 0x91a80ac59d0a2a)))) (q (q (q (w 0x3d643b0801b002e 0x456e3328202a2b3 0x1b1a8aac5bf22a9 0xd0c363515d862a) (w 0x45860e88176a2bf 0x5ea8b1c7611901 0x1bf48ae51659b6a 0x7440e588428dfb)) (q (w 0x459e3a68b6aa2bb 0x4545a7516990e2 0x1f341099014a2d7 0x37040d75015a2b2) (w 0x5041e8835506b2 0x218c42e8dc1863a 0x45b60a88354a2b3 0x457411d91591081))) (q (q (w 0x435c80a515990c2 0x145464091450faa 0x8ec2ce8597000e 0x456480ac57d0df2) (w 0xb3c28a892b0a6a 0x8ec2d08865000e 0xb5c3505159a2a2 0x4cc24b876ea2df)) (q (w 0xb3416b90f70b3e 0x1fa412585550586 0x435c001801b002e 0x30ac299857d0a6a) (w 0x8ec167800722b2 0xe346dd41338a2a 0x1bc0de4497870a 0xb3413e83f10496))))) (q (q (q (q (w 0x10f424b820d0e2a 0x1e143e182c50d8e 0x1f64502878f0f36 0x16842ce86f91902) (w 0xb3c00390d70266 0x14cc2be8c2b0a6a 0x4ce11d91590a2a 0x145429990150a69)) (q (w 0xe42099d1510266 0x446475b420da066 0xa8c14f8954858b 0x1be463c8245092f) (w 0xc6416287a48b3f 0x173c386864d0d8e 0x1c3461842c58b76 0x1c542e582c48e1b))) (q (q (w 0xc64072820d0aaa 0x1e923f4c5bb0d8e 0xb645038fc5210a 0x43b41108073048a) (w 0x1b1c38a85c90b3e 0x3f842aa80e50e1a 0x206c37c80050fd2 0xd9418d40738faa)) (q (w 0x17242e586c70e2a 0x1eec039876121e6 0x1be4640879b0ed2 0x14d420d84110b3a) (w 0x145449585650afa 0x4cc11d82cf000e 0x1f541628fe080e7 0x40ec38a42c5800a)))) (q (q (q (w 0xb142aa80e50e1a 0x436a162c6f90b3e 0x1ce418c80e51616 0x7742e490b30d8e) (w 0x1be428a8411058a 0x4cc64b859d0faa 0x145429a80050aca 0x1e72162c0731256)) (q (w 0x172c3638715070a 0x106c3ab90f30b92 0x1be43ec82c50a6a 0x145449585650b3a) (w 0x1cc0998c97000e 0x32ec76a40078476 0x84c2678fe10822 0x4ac7ac8c2d0aaa))) (q (q (w 0x1c64b8515000a 0x458a039c5650266 0x24ac039851521e6 0x458a162c1330836) (w 0x4cc20d892b00e6 0xd3c26790f480e7 0x3bac10885550d7e 0xb142e480730262)) (q (w 0x4cc0038c970a2a 0x14d2003c5150a6a 0x4cc28a87b3082e 0x16744958565000e) (w 0x21940e38826800f 0x4ce1878eea80e7 0x1d3417f8bbf1745 0xb3e0e5885c858b)))))))) (q (q (q (q (q (q (q (w 0x3bda18cc39912c5 0x258c4c78f090e0a 0x445c4b482e515ca 0xf2c4b1431b873e) (w 0x2fca2cfc4070802 0x167c1cc8bab12c6 0x2e477281ae8e1b 0x1afc1964769827e)) (q (w 0x1eee3d387dc8f3b 0x8723f4c6111cc5 0xe243d2481b8bda 0x52c00749698706) (w 0x1e763ce8716940b 0x281e1048b8d1205 0x2b1a5f9c1bb104d 0x30c642e8867038a))) (q (q (w 0x209a65dc62f1be1 0x36ee0d981cf17ca 0x352731c1f90fd1 0x5144c34eb78162) (w 0xba417a8270930f 0xdac09391069dd7 0x23444c4800e86d7 0x21ea77bc8a1111a)) (q (w 0x7444324fe18396 0x206e40d86c6a02b 0x3b5a81dc1f914c9 0xc6485a50858b76) (w 0x42d625585348633 0x1cba86bc3d713ed 0x18bc35b50db8512 0x6c87350f38a12)))) (q (q (q (w 0x3f0e1c48fc2a1eb 0x3a928a8c1cf104d 0xb2c1f75159863a 0x1c42f43b18762) (w 0x45c614f821ca2c7 0x11e27accf59185a 0x8ac76651738826 0x45d642e886f07a2)) (q (w 0x8328bbcdd91901 0x2cac2dd850306c6 0x3af4438917510da 0x1be44319167063a) (w 0x1f543dc9163059e 0x165c37c90b70b3a 0xb0486a420d8b42 0x2cae81d8c5b10da))) (q (q (w 0x88c5db8ee313cd 0x2cac1cb8a7912c6 0xc744c4887122ea 0x834431885d22ce) (w 0x14cc37c90b722c6 0x8362d082cf0a2a 0x1c106836b1081 0x27f2106c86110ca)) (q (w 0x3f824c4c5df0702 0x24ec65189fd9232 0xc6a595c1b322ba 0x435642d831b8e8a) (w 0xc74890814b1ded 0x7dc5a9888d1182 0x45d619f895f03e2 0x43fc0a58be91ded))))) (q (q (q (q (w 0x22344608223063a 0xdac8ba839f14f2 0x2cae0038b2b21aa 0xf345db837f1f1d) (w 0x18bc76790f297d3 0x3b4443f8f8f85fe 0x39946f08c0b0b52 0x2fa444288870e8a)) (q (w 0x3b48ac91211f22 0x43bc81d81d701d6 0x14bc18e8ca91a12 0x24ec4fe839f0a96) (w 0x23022d4c1b322ba 0xb0475d49fd8636 0x22344828c5b1256 0x2fa62d0831b22ce))) (q (q (w 0x43fc77180eb1ded 0xe5c53c89630446 0x1c4fe831b17d2 0x16841068b2b0b52) (w 0x16a486a836b22c6 0x168410680071656 0x373c1aa45a9a2c6 0x26444fb822307ae)) (q (w 0x1c1b549fd97d6 0x2cae114916c86d7 0x3c07580ed0355 0x2ffc0f88cf31656) (w 0x21920d5c31d14ca 0xc642cf45a98b52 0x72c1b588a30633 0x211c45888790e8a)))) (q (q (q (w 0x16848b185a9114a 0xf0c40d420d841a 0x167e1a5834d0e6a 0x16a64fb8cf31339) (w 0xc6240dc05704ad 0x448218cc7450396 0x257c0f881f7138a 0x45a2458c31d067e)) (q (w 0xe0438a886d0c7e 0x7447878ebd1162 0x24c48b048b18df2 0x7dc0f88e4d04a2) (w 0x1bf24e2c85d067e 0x3b547bc85030fce 0xb14438863f0c8e 0x29e438a829710ba))) (q (q (w 0x74428a89c50702 0x165c37c90b70faa 0x168445888630b3a 0x271618d88749163) (w 0x251a21ec43d0d8d 0x3c42e807d027e 0x168445880fd0206 0x22c40e889c49163)) (q (w 0x5da106c20d22c6 0x261a458c07d027e 0x40c00781ab21ae 0x83443241ab81fa) (w 0xbc41e6420d90c2 0x2fa677c8407138b 0xe841cc89631745 0x2fa63a28be918b7)))))) (q (q (q (q (q (w 0x81a6f0c11502f5 0x393612b825f0c46 0x299277bc0110ec1 0xb4c75d4ef993ee) (w 0x320420c867f0a62 0x1ec43aa879f103a 0xfc10e87930f36 0xd3c2f782a3062a)) (q (w 0x14542aa8f730696 0xed4616859d0b2e 0x104c29a4419800e 0x3f262098fc89f23) (w 0x1c28a841b21c5 0x2a146e785a8a1ab 0x44122d4cbeb1322 0x1454640859721aa))) (q (q (w 0x26725f5c6f9216e 0x216a86acb2b140a 0x16a6421831d0b52 0x22f286bc27507e1) (w 0x17842dc85bf1dae 0x22d445d81f90c52 0x14d42048fc90836 0x145464091770f36)) (q (w 0x154c2ce8597000e 0x4212871c1250236 0x3af443650ff996a 0xcfc5ac8988a20b) (w 0x140c33e90f69313 0x215c4cf8854a1ef 0x2fac237816a933f 0x11be28a85350aaa)))) (q (q (q (w 0x23625f5c41b10d9 0x178c31485b91dae 0xe0438a863d0bca 0x3a945f581f92076) (w 0x438c6ec8fc9063a 0x4542a9811b024a 0x1c37c884108de 0x1f543cc84990812)) (q (w 0x16742cb892b0956 0x12ac3d985150a6a 0x14d42ce85971256 0x1cc4889446f8a2a) (w 0x16fc42a85f10bea 0x18a40fc85e10b72 0x3f2420d884d10a6 0x30b42a981310ec2))) (q (q (w 0x11bc1da841906d6 0x14d420484ab0932 0x458c10685151256 0x1ce21b5c59d0b2e) (w 0x2b1c45a446f8cf2 0x7e4308898897d7 0x2d3c8828a5b117a 0x262628a846d0822)) (q (w 0x2172871cac711b1 0x453487191590282 0x5dc044800ea1c7 0x504563887ea227) (w 0x112c3b080e12226 0x3c3c882841b21c6 0x14542aa898917d6 0x14d48a68de1229a))))) (q (q (q (q (w 0x168428a86f91902 0x27ea4c4c36b22c6 0x2f1444281c5170e 0x50444249fb9d7a) (w 0x10442368ebd13f6 0x5dc8b588bc93f7 0x3c2f080890c22 0x22c40fc811316b2)) (q (w 0x27ec43d8a5b038a 0x30c4204851508da 0x168428a89890a6a 0x43da089d16306d6) (w 0x21bc39c82730822 0x45641d58cf310ce 0x3c0a089871d36 0x1be48a6885d10c6))) (q (q (w 0x24ac28a85350956 0x3d1435d891a9163 0x12ac45887b29313 0x3f4081892b0a6a) (w 0x168410685150226 0xdac8b1859d0b2e 0x14547e485348227 0x4c410683b5185a)) (q (w 0x453475c88669163 0x106408a88b113f7 0x165c2ce836b0226 0x44e8b1820d0b42) (w 0x10f2106c4a708f9 0xdae28a86f90af6 0x3e32089c11310c1 0x10663738ed91612)))) (q (q (q (w 0x22ca21ec5b90c11 0x7145f448b197d2 0x2fa613e832c970f 0x42cc39c869507d1) (w 0x1be41c5871506fa 0x1ce47e283e897d7 0x1d0427c85b29863 0x1c5413e81ec9bc3)) (q (w 0x21ba76cc38b0666 0x1f9c363830d1d4a 0xf443a689bc9e1f 0x2c0443749bd90ca) (w 0x21945db82090456 0x1be476c89bd10e2 0x7140a08113000e 0x23424dec4110826))) (q (q (w 0x1eca580c74d0e82 0x12ac24c878f137a 0x1e3e826859d0b2e 0x16843c7814113f5) (w 0x26f62d0885c8f1f 0x26f24fdcc7907d1 0x42a23c7c92b0f1e 0xdaa5dbc59d0b2e)) (q (w 0xdae208914b0626 0x22c23c7c78f10c5 0x45dc42048b1838a 0x165c209836b0aaa) (w 0xdae28a86f9216e 0x3b6642087a30225 0x3b6420e8011001d 0x1ebc3e081510296))))))) (q (q (q (q (q (q (w 0x165c2ce86f9216e 0x1a7276cc11306d6 0x3b5c7874f8d8cf2 0x6c2a983310d86) (w 0x1e8c20e91070002 0x1f5428a8ed91082 0x42dc3d787c10f36 0x1be464085970b3a)) (q (w 0x44c826878f06d6 0x14cc2d0885d000e 0x2edc826436b8a2a 0x217c431892b06d6) (w 0x195c87c436b800e 0x9623c7cd8d0c46 0xcc23d1cfa5040e 0x1e543ec4bb783da))) (q (q (w 0x9ec0f64c818436 0x1f72787c32f1db3 0x1e6c39a86c71f76 0x154c221859f0696) (w 0x11d27e2c30f0a2a 0x3f2424c84a7894e 0x15547c8812b0ec2 0x145409980071f8a)) (q (w 0x16742cb811306d6 0x1b1c2f6844e9f8b 0xd2c3cc87350fa2 0x16742a9859f069a) (w 0x12ac00d89f28b3f 0x155409585350662 0x165c2ce8fc50b3e 0x1454099830f000e)))) (q (q (q (w 0x1454299836b0226 0x44e5848600800f 0x285a099c1250eb9 0xdae18e8a852242) (w 0x3cba2cfc27f18dd 0x5140864f2f8e8e 0x2b227e2c0eb0012 0x186a826c33913ee)) (q (w 0x7d454750b78dc6 0x43de3418600a1c7 0x1ad26bdc1891af5 0x12a423a51058d0a) (w 0x444e3a08d8ca20f 0xc6a8a5ca8f04e1 0x2d5c8a5516183a2 0x98415589f71d92))) (q (q (w 0x7e404a862904ba 0x452e3a386f49d93 0x29bc2ef51638c5a 0x296c29a51698bc2) (w 0x45b625b85aca2d7 0x3e328bac6710c01 0x19e47c4517798f2 0x3bb28bcc73900ce)) (q (w 0x1b7c30d517b824e 0x177c0168a6e8c37 0x19cc7a24a6f8bc2 0x1b3c537833aa2fb) (w 0x384007517f8d96 0x460e14b8270a303 0xce419f831f12b5 0x177c2118e7892b7))))) (q (q (q (q (w 0x2f4436590430bc2 0x46160fc863112fe 0x25227fbc6451fed 0xa2420351878e7a) (w 0x1ce28c4c1cb1746 0x133434e518b8546 0x138c6b044cd8d42 0x384c5ab8a6e9ac3)) (q (w 0x46360fc90429c27 0x16248c7c5910941 0x464e33283cca323 0x3e324fdc3b913f5) (w 0x1740b551958596 0x46666268854a32f 0x43a608cc110c01 0x454739519b8ce2))) (q (q (w 0x467e00d8c0ca33b 0x24428d0d05310c5 0x1b2c2f051a38716 0x469e583800ea34b) (w 0x21928d4c2ab0471 0x15ec4ba51ab8e96 0x189c37951ad8afa 0x17262e48534a35f)) (q (w 0xeb28d8c7830f49 0xf5c1af43ad8eae 0x106611584192367 0x1ae28dac5050b6d) (w 0x3b0c6f846b98a02 0x5fc7f38be6a36f 0x46e609d835a97cf 0x28f28ddc62d0de9)))) (q (q (q (w 0x32c43d94a3d8432 0x466e21d919a9963 0x7b28dec6630941 0x46fe19783310712) (w 0x106281fd03f03d9 0x44d42d844198dce 0x119c3045135964a 0xc8c87b8270a383)) (q (w 0x1b9c679835f0db2 0x303487a8332a387 0x108c87c8726a1eb 0x9ec86450f98cc6) (w 0xffa8e3c363238b 0x472617f865f223e 0x1a828e5c4e90f65 0xb4c7ca51cd87ce))) (q (q (w 0x47463138e32a39f 0x316c20389c50801 0x40ac10e49c58396 0x40ae0ef913698b7) (w 0x101c20082ad131d 0x474e36f8d7ca26f 0xf628eac6df0de1 0x21828ebc68709be)) (q (w 0x2b8c65e51d9873e 0xf32571c39f1b46 0x32f688b840115ca 0x360a6d1cf0b1a61) (w 0xd6a6c1cd851262 0x1e548a04f0b81d6 0x44d288bd0ed0496 0x72c6c951db9fc2)))))) (q (q (q (q (q (w 0x374a6c9c87f07a2 0x201a8eec357147e 0x1bb278bc3331e2e 0xa2c06d51df8c4a) (w 0x478e0e58876a3c3 0x25d28f2c6810d6d 0x456c2f051e78cf2 0x8042f0515b8bba)) (q (w 0x13c30251e98856 0x47b64b1825ea3d7 0x18128f7c2b1161d 0x447c76651f18226) (w 0xc741158d0923e7 0x44462849110a3eb 0x12828fbc31321cd 0x10c04c51f98cba))) (q (q (w 0x259476c8910a3f7 0x1e8e11187a29db3 0x384a8fecd0b1a39 0x108c5054e1383f2) (w 0x479627b91e49417 0x3b264498ec91095 0x9c28ffc68304e1 0x339c39792018cbe)) (q (w 0x480e39586d10e0a 0x1ac2708c6811c21 0x1a1435752058556 0x481615b92048d5f) (w 0x466a903d05110c5 0x15e451c519b8412 0x37263058dc8a413 0xc1a905c4f50b59)))) (q (q (q (w 0x483606f80d7055e 0x5ba907c14102fd 0x25a2908c06b0376 0x1f5485952138eba) (w 0x1c9c3688a4ea42b 0x48662548c26a42f 0x2f4a90dc05b02d9 0x39f290ec727096e)) (q (w 0x8bc8d9521fa432 0x199486d8a8ea367 0x436e14485e2951f 0x25a28abc44322ad) (w 0x76419652218596 0x165c8409118a447 0x46ce37391b2a44b 0x1812913c05f0491))) (q (q (w 0xaf48e0522988c6 0x310205bc0bd016e 0xc7477840bd8052 0x48ae3708d7c9883) (w 0x3f1a659c6e51965 0x1d047914fc7863a 0x44463a091109e47 0x3842673c6e719cd)) (q (w 0xfcc6f54e118c2a 0x348e3728d229bd7 0x35ea814c6e92051 0x461c8c24d7b801a) (w 0x22c64588890a30b 0x47223b4c00d0ed1 0xad405b51c98e86 0x389e8888e26816f))))) (q (q (q (q (w 0x364a7acc0051eb1 0xef466e4d938e8a 0x6ae0d589fca45b 0x19aa4fecc051ead) (w 0x10dc395829112b2 0x12ec37a85d51c06 0x163c39386cd0a82 0x256639e86f10d92)) (q (w 0x37023b4c49f0ed1 0x72c1624dc18386 0x27163a289c4858b 0x3ac27abc74523b5) (w 0x108c2504eb18dbe 0x48be0d985b0a3b7 0x21c2918c5890b59 0x1a44f952339836))) (q (q (w 0x486434f49f389d2 0x48d66798356a433 0x1cac39787052401 0x13dc34286b6a403) (w 0x48e6036816ea46f 0x3c6c203523b8376 0x1b541af4f1b8e52 0x19cc7ba523d8d92)) (q (w 0x9fc34e523f8cee 0x490e2748f78a483 0x27ce23a89f308f1 0x5b2922c1df0661) (w 0xa92923c06b0376 0x20c0bc5249907a 0x493618a87a0a497 0x4312927cd8910c5)))) (q (q (q (w 0x43160e2831d0282 0x246a600c1d11801 0x27dc4ad5251a18e 0x48c691884a0a4a7) (w 0x16c2524c47f1491 0x1b2487b52558b12 0x37241448a4ea4af 0x117400742898b7e)) (q (w 0x49660c58576949f 0x3eb25e1c9f71785 0x9bc3418ecb1fb2 0x3eb6368872a9d97) (w 0xcba92dc59d1ee9 0x78478b525d8706 0x497e00388689e2f 0x2082930c3130661))) (q (q (w 0x498e329833303d2 0x1d74932d0b307dd 0x142c2d7526785ae 0x16c2935c58f24d3) (w 0xdc110526d8b1e 0x49c63818bd2a4df 0x27848ad802b1b15 0x49ce2df860f084e)) (q (w 0x182c32b82891d3d 0x49de27d85aea4eb 0x54493cc07b2271 0x1ada93dc23308ba) (w 0xac2a4527d8d06 0x4a062198aa124ff 0xbae20182eb131d 0x90e1f882430665)))))))))) (q (q (q (q (q (q (w 0x44bc2df860f151d 0x48478b887d1192 0x22944618169022a 0x201c47c528398be) (w 0xb0c9325285915e 0x44ac3ae824312d2 0x445c1888330a4cb 0x8cc22e9278a22f)) (q (w 0x8bc186835ea4f3 0xe845d5832f223e 0x9c2943c6e70702 0x49944625289845e) (w 0x199416b9284a4cb 0xeac53483ef0cbe 0x1b5431e835906b6 0x3eb4395872f0da6))) (q (q (w 0x4a0c12183810dce 0x1c03292650b1e 0x5bc092811b022a 0x499c438424390be) (w 0x7242d75267a256 0x21f446188310a16 0x49942c7874124ce 0x317c0358065000e)) (q (w 0x5bc092811b0242 0x48841f752658486 0x499e859922187d6 0x201493985d11135) (w 0x19c00b8015112a 0x9cc44f92670eba 0x224c43b912f0e82 0x5bc1219265112e)))) (q (q (q (w 0x49408d8121000e 0xb5c3e24243822a 0x724859913507de 0x1ac032882d0eba) (w 0x44bc453827302de 0x223c452887918be 0x48408d81250486 0x90e0b48863022a)) (q (w 0x1994271916f2509 0xd6c53485b30cbe 0x1cac31e86d30daa 0x163c3738def1f5a) (w 0xfa416188208f8b 0xc340ef83590756 0x1f141c0832f0666 0x1f1637381b32256))) (q (q (w 0x1bdc41183ab08dd 0x3e9c393838106b2 0x49d433288cd1bde 0x44bc78b82731192) (w 0x21a43e2887d0b1e 0x454c1ad47c58dce 0x9240f0820910da 0x44bc43882d70496)) (q (w 0x460c1104a698dce 0xd6c3c98aed0646 0x77c104875506aa 0x222416b824b0492) (w 0x20841dc846ea2a7 0xccc43886bf03be 0x454c5348381065e 0x179c895858f0e82))))) (q (q (q (q (w 0x77c8764a698dce 0x10242a98478a2a7 0x49cc33285e31186 0x75c0f088c90b7e) (w 0x1d0489788cd222e 0x1f144348a6910fa 0x48400385e721a6 0x45412181630236)) (q (w 0x496c2aa47c590c2 0x21b2534c6c50626 0xcc40f0886724e6 0x1c4869925f14d2) (w 0x179c3e2816b00ca 0x229c935882ca22f 0x1c403591171152 0x6cc00387c502d6))) (q (q (w 0x90e431885f0486 0x27823e2c0b3035d 0x48f288bc5bf0c1e 0x100c395898f045e) (w 0x2212897d287131f 0x37bc31e8665100e 0xf3c1e58bab04e2 0x454090912f07a2)) (q (w 0xbaa897c7450b1e 0x20e2175c7450b1e 0x447a92dc9f124e6 0x3cdc17588d70cca) (w 0x7841c08def24b6 0x1945348331065e 0x44bc0b5807100d6 0x434c3a2858f0bce)))) (q (q (q (w 0x6bc89a80b694d3 0x263c5d591b30db2 0x454090887907a2 0x1d142c786e70a96) (w 0x1ac83e88a6816f 0x29a405b816b00e2 0x1a8205bc7450b1e 0x217a4c7c27d04ea)) (q (w 0x1ac41440b7816e 0x5bc0b4812110ee 0x29a60d981cb03a6 0x218c121925f016e) (w 0x90e3c181bc816f 0x81a05bc0b71081 0x41f612c8fa5051a 0x9c2897cec704b5))) (q (q (w 0xb2c931525b855a 0x49ae27f8490a4cb 0x3c3611586e71e19 0x1a6a939c3811cb1) (w 0x351c300528389d2 0x1ca414682589a8f 0xd5436a83f7223e 0x4a16386822b1d4a)) (q (w 0xfc40b782c11aa9 0x7ec5504d55a0aa 0x163c90150558b7e 0x21a2901c6e710d2) (w 0x480c584528b8b1e 0x48f43008b110576 0x8ac373872b1f5a 0x136c8975203a516)))))) (q (q (q (q (q (w 0x245c1988b1103ae 0x2c46115830d0db2 0x5400b88050ba1 0x21b443892670eba) (w 0x201602b8b110832 0x1a5c34a85810961 0x3de42cb80170026 0x1afc3f8875d0e72)) (q (w 0x222419892670596 0xb0412d880503ae 0x2c441af83ab07de 0xe241c192030e82) (w 0x49402b8d550702 0x5a40b781150236 0x8ac7df80070e16 0x4a2c2d840138dce))) (q (q (w 0x12b47bc4805800e 0xcac23785d10b9e 0x3072256c6bf0d86 0x1e848ca859d0b2e) (w 0x12b47958dd90eae 0x49408d86530706 0x307493283e8983b 0x1b446a34c1d824a)) (q (w 0xa34145872d01be 0xbcc11586e704b6 0x21c460e886c9a8f 0xd7c20c83ab1aab) (w 0x209a897c22b0dce 0x5ac02b8cf31a8e 0x4a2c1af91b3225e 0x351e00386e70456)))) (q (q (q (w 0x2c445a88fa31e19 0x2c4637386d9064a 0x96c02b8d5502d5 0xccc1f481d70582) (w 0x10646a383ab0702 0x2c44373822b06be 0x130c06b44198a96 0x62c0d3866b1efa)) (q (w 0x69e382837f0e5a 0xb9c0588de304b5 0x209c04281a704e2 0x544115800f20aa) (w 0x7cc74a40858296 0x5440a5800f19e6 0x4a2c0428868834f 0x1a7c4384085834e))) (q (q (w 0x11c4160810f0ce2 0x10ec26780391eea 0xc4c0eb855504b6 0xe0419783330d8a) (w 0x15c0078011010a 0x4540a8814b02d6 0x8ac2f380070832 0x1d0442e854b1622)) (q (w 0x4c0d981bb100a 0x12b2009c8611f7e 0x21619983310622 0x4e05b801310c9) (w 0x69e91d90d911b5 0xaa220cc96924c5 0x2ac20c82cb0cf2 0x1d5c3cc876b043e))))) (q (q (q (q (w 0x3bf435040ab8eba 0x10ec23883e717f6 0x14741898555065e 0x5402e80ab8156) (w 0x3074042816902d6 0x21b4433859d010b 0x33cc13981a710e2 0x8ec2f3835f0756)) (q (w 0x3efc308861d0c2e 0x1c373822b2516 0xbcc40d816a834f 0x87e1d58cf3183a) (w 0x2c4056868d2381 0x72410f87c5035e 0x21b4433923b104e 0x8ac373854b10e2))) (q (q (w 0xc3419881d70db2 0x184430e8617034e 0xee41f192628163 0x19c02e80ab034f) (w 0x21c443688670b3a 0x5a40dd816b0bce 0x185c11d80b1022a 0x18449458fbf0c3a)) (q (w 0x2ae00380b70456 0x48ec7df85e70109 0x4ca042c59d0ca6 0x3cac1f181690236) (w 0x1740d340b1865e 0xd7c08a816902d6 0xeac85980b1061a 0x21fc4428653010a)))) (q (w 0x1c94580ab1112 0x185c11586e70476 0x2dc3088fbf0c3a 0x4a0a009c01310c2) (w 0x2162cb84990c82 0x2ae19981e71041 0x7a479584151319 0x163))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,712789),(9,42041521078740698099796686454336700441),(14,792726454290980997),(19,71335072983970160288530573),(38,1035941177416278159),(57,88521356869648),(66,123314603060304324365762633),(72,905311496300576913),(78,900812294652559497),(79,116560313385109),(85,3726512548007116849156),(88,55530236583941),(91,76473081297127651217694774),(94,13221855373),(96,510088726914237362483756187792),(97,510088726582195969156782882950),(113,1270064574955216919),(124,14161494171),(135,1071984270166769830),(137,609139043437913678974176051366),(193,1139540462862303411),(195,63475505413779753958277267),(210,62870636590030026458628232),(213,76471310414200725021384857),(262,418877101442629640),(289,1823975993040371728),(308,220455974060076),(324,596758434119240263244606505128),(333,3691388975),(336,30239925592079),(338,35737819283488),(354,1085473625216458911),(356,35737282273297),(359,12953329694),(369,33852284393686771224117264),(373,76472417272899889874075793),(389,8855301951524280041616),(396,1139516820879122591),(397,1139516820744904864),(426,104465886920854),(430,1107989974220185750),(437,1107986125795016852),(445,1108009767241474203),(446,563017031214342189),(458,4575067281746565644332),(470,19647369056666438735020036),(472,508942495712141344),(475,191323345494095),(486,106115691282591),(489,869282149525799048),(492,58035154740059337426911374),(493,609124534630761649470730125462),(524,14905424110857367175174),(530,923348437818286213),(542,9076870067983295496291),(567,67077793103919),(587,8388993063),(588,224306412503116),(595,418877101442646084),(608,66800826099900788803485832),(614,62129655373872),(638,8892371093253319286929),(641,68727060881470),(646,8892375589155761168519),(656,1801487135586017298),(684,14430027926),(687,118211393167510),(692,441403896880578610),(697,968361891083747463),(713,1139527817807634633),(719,4021678471983831351342),(724,453140764507470868012605882392),(734,213861857525859),(736,9224480048822248685746),(739,4501496501875354517541),(740,454917993894920229),(748,1049450876786745509),(769,1026937826452086931),(771,55531042119757),(780,16711999689),(781,16711999657),(809,55529699713069),(855,77380144848956864553672879),(860,77380144848956864352297136),(894,563003834994483255),(902,9445872482560169549984),(908,563000534513369133),(936,213856219611140),(937,14351814601070975533060),(938,216055242866692),(939,218254266122244),(940,6174711859),(941,213858904293420),(942,222652312633348),(943,3318039),(944,224851335888900),(945,959366236768223379),(946,21762140573662811898560516),(947,3318025),(948,932333094467477639),(950,3186967),(952,3252503),(953,136905372541121),(954,8855126288044705611828),(955,3350807),(957,3350811),(961,3318049),(962,3350817),(964,3219749),(965,3252517),(967,77380587593330983257538729),(968,3186983),(970,3252519),(971,3285287),(973,3350823),(974,563000534983155748),(975,216057927548972),(976,217707194990636),(977,574473093752453557095543177385),(978,222105241501740),(979,224854020571180),(982,18610672678221916912980718385530798089),(983,213861052039244),(984,216060075294796),(985,558497487125069900),(989,3763586205429203845164),(991,1040435979809554582),(993,3252549),(995,3318085),(998,3252551),(999,3285319),(1000,3318087),(1002,222657145061452),(1003,14647120165776485146642),(1004,217709342736460),(1005,218259904036963),(1006,224307217989731),(1007,216060880781411),(1010,3318097),(1011,222108194734179),(1012,1040457421158686884),(1015,3763586205431351590988),(1016,3318109),(1021,3318111),(1022,9445872508950864896200),(1024,69521167673649411661299865),(1025,539804728798110070748749037703),(1027,59380406329385),(1028,1085494517279432839),(1030,959377234770149510),(1032,277331515718200808123054522372),(1034,14462751817976295047214),(1036,1139527817203187846),(1039,138542827675701),(1040,2213848004917117108228),(1041,2213848004917117394950),(1054,1080943079768596521),(1093,136350046027863),(1112,76471273421624583263797288),(1155,84122438606985),(1156,563009333223923780),(1157,4612194980716322824228),(1158,905307647540011142),(1159,110511187443849),(1160,4026982453),(1161,463909248217432086),(1162,2028384578034299038793861311807492),(1163,1071984270166614182),(1164,47832447057945),(1165,67077793439806),(1166,1085493418573504648),(1167,8412530547011919970441),(1168,102265185853589),(1169,67624126308374),(1170,9445872506202152935572),(1171,34088551882774),(1172,47832447229983),(1173,6174728277),(1174,99516071190662),(1175,8389361724),(1176,87421443301508),(1177,959382182840926341),(1178,959382182841196677),(1179,141303955292224),(1180,1153060609405583580),(1181,1134995625105424414),(1182,87421443293320),(1183,60480052568134),(1184,990909030104211609),(1185,192970331111500),(1186,30829748429675369062522886),(1187,689133215487098910),(1188,140754200109225),(1189,8596867351469420511256),(1190,74357498236005668642955430),(1191,968378385771675798),(1192,1040449725517078678),(1193,117112082899145),(1194,8389509182),(1195,118210990121095),(1196,16980582613),(1197,846776247426293908),(1198,84122639433780),(1199,135802303979668),(1200,212942311368808125136680042500),(1201,106115355779241),(1202,3691421732),(1203,30240126607365),(1204,1819489987679658030),(1205,1153054010523590816),(1206,7379386762146062336052),(1207,7382482995),(1208,9445872508951536042172),(1209,62129319837744),(1210,3320765255823988736044),(1211,17181909207),(1212,17181909175),(1213,117110606307475),(1214,959366236432547972),(1215,136905708085417),(1216,9445818439365111021737),(1217,9445872513898734166197),(1218,120960709206164),(1219,855784545856987271),(1220,4169459613248057319486),(1221,1107989974219931795),(1223,62127776047141),(1224,103366375415956),(1225,70126110207819738898407560),(1226,105015844151461),(1227,9445872508950931939516),(1228,74356870952117822689525892),(1229,100617327526020),(1230,855784546259771542),(1231,8855473066865012113432),(1232,810736453880905780),(1233,954851641956925504),(1234,963858841211682880),(1235,1153060607593250925),(1236,77380587593335931865440464),(1237,116010759012502),(1238,139102919516314),(1239,140754468602061),(1240,5704810547),(1241,1040442026653720711),(1242,131407076188334),(1243,8892402627796627103920),(1244,981901830849675412),(1245,8254824484),(1246,1294423),(1247,968358042658717828),(1248,118207768879236),(1249,968374537145335958),(1250,139101174309023),(1251,100615582834820),(1252,8892235973167320187016),(1253,117110136283270),(1254,55529364168745),(1255,35738154885152),(1256,959350843269759108),(1257,117108257235078),(1258,508942496181854240),(1259,8389492796),(1260,15905824828),(1261,68725651284021),(1262,35737819299878),(1263,35737819324454),(1264,8560320698775009566884),(1265,9076816018191502762162),(1266,5570527285),(1267,83023128215684),(1268,201766424133708),(1269,33854018585810625662386222),(1270,108307264643142),(1271,35737349390367),(1272,900803498021822473),(1273,2292135137996457148764911801876486),(1274,76171182117838041390874820),(1275,139100905971886),(1276,810742502202318997),(1277,67074571862063),(1278,2535548814156867580247910194921476),(1279,138555311210687),(1280,623994323909329235074650570885),(1281,32989040255012),(1282,824246153117745284),(1283,9298194932881452474438),(1284,100617461989524),(1285,9335097462319832735945),(1286,495452588020785190),(1287,34088551882790),(1288,463926291520200745),(1289,59380406575172),(1290,486444291267928132),(1291,9076662876011016405140),(1292,76171403451734880096239771),(1293,8560226109437798129797),(1294,454892702644117542),(1295,100617327853740),(1296,8389492828),(1297,6644473924),(1298,9335160511064878760114),(1299,486444289657053225),(1300,8412616123095850721344),(1301,9445602264932790042685),(1302,8855464076159572877366),(1303,360328107062009881),(1304,563017031214440493),(1305,633898146676441610708996030496),(1306,508942494772543496),(1307,4612235519708495314993),(1308,454914145604223049),(1309,130300517498972),(1310,255033179546521786635035754500),(1311,1153027620096827559),(1312,50583239565348),(1313,109953914445833),(1314,454910296508121096),(1315,9445818460804647608401),(1316,954878033323925636),(1317,968382775697006630),(1318,9076816018191838306482),(1319,1040442028197036164),(1320,328801260268757017),(1321,8412616116498780954676),(1322,33854018585804027250196524),(1323,1108003719926251545),(1324,277332120254906584634660798468),(1325,8412616117598292582454),(1326,563017029805252677),(1327,109962437271561),(1328,9076653868811292082326),(1329,1085493417767665797),(1330,103366375415972),(1331,328789163828887577),(1332,869287097864478745),(1333,1040433780048076967),(1334,1031427681043259565),(1335,70126147164364328548991125),(1336,68726725247061),(1337,68726725247027),(1338,8523296573793340145704),(1339,67627213692996),(1340,106115557138606),(1341,125352715100269),(1342,454910296977907782),(1343,954875284611965093),(1344,46733808017444),(1345,103366375415941),(1346,99517749108884),(1347,16712007911),(1348,30238717501465),(1349,1139547611097530583),(1350,756683907134595081),(1351,77380587552798587014054061),(1352,3800308532600386084889),(1353,30239120154649),(1354,247715573369208839),(1355,6715326459403781218327),(1356,30240126844950),(1357,139103053717710),(1358,8117526758668903694468),(1359,391851654179504150),(1360,8560320698775009263749),(1361,47833453846550),(1362,594271667546310231512334934025),(1363,108312969494662),(1364,3726571094801937383449),(1365,135254360342551),(1366,68725651243061),(1367,1031445275242299525),(1368,125348352532521),(1369,9224480046622218576019),(1370,131945757810729),(1371,62870046267194771252543621),(1372,810742502202318989),(1373,968334399936847913),(1374,720663361554112654),(1375,1108003719927292057),(1376,292764215905927199),(1377,135254360367254),(1378,113260906021007),(1379,905316444572688532),(1380,9298023809293577765012),(1381,138551351550127),(1382,8255086660),(1383,120960172220576),(1384,130299712094256),(1385,1044961022799282285),(1386,118211795779732),(1387,88515048620092),(1388,9187302805307445731481),(1389,8560329705973257527462),(1390,113260906135695),(1391,495452589698629654),(1392,9445602264933125587089),(1393,9445872513347166314664),(1394,1153060604975915181),(1395,508946894765105169),(1396,136905372795095),(1397,16712081639),(1398,105565935476894),(1399,1121523316177813670),(1400,963857191877664901),(1401,16711868609),(1402,1135012672032972972),(1403,135254628819142),(1404,118210789040275),(1405,118209782145156),(1406,68726255394893),(1407,900799093062967305),(1408,141303418421312),(1409,60480052568102),(1410,1026924081684324520),(1411,1107994922022486151),(1412,131957435981998),(1413,4095641104608263618604),(1414,56630687752199),(1415,8781695141208258961583),(1417,8486452634044358377606),(1418,495452588557656105),(1419,508963387439767593),(1420,91819959591047),(1421,62129320009766),(1422,815249399827603589),(1423,62129319985222),(1424,62129655570480),(1425,508967237945180222),(1426,1153060606586724512),(1427,9445818439364976574623),(1428,140753663287456),(1429,855784545857036423),(1430,9076870067985173766183),(1431,138549069316183),(1432,87971199107205),(1433,16711999717),(1434,508946894630821896),(1435,508946894631018513),(1436,9445602264932722991264),(1437,1153027620096696465),(1438,9445818439364976763040),(1439,1040432131183337631),(1440,109408319979558),(1441,626473224863418306177092698244),(1442,9445602263833748177041),(1443,103366240837765),(1444,819750800968704151),(1445,9445872513900143747260),(1446,1080990368634101844),(1447,463918595878494230),(1448,9076843046387410083975),(1449,1139516820744831124),(1450,959382182505652377),(1451,124807187701924),(1452,124806717800596),(1453,968391031027835033),(1454,1153060606586618016),(1455,130303671771268),(1456,8892371100950437871782),(1457,360328106927792145),(1458,1085473625753428145),(1459,1040432131183132807),(1460,869299744128032949),(1461,9445818439364641202336),(1462,495452589698654246),(1463,864796144500588702),(1464,1031423832416747653),(1465,1108016912255041711),(1466,1107986125795221654),(1467,9335183005420965167254),(1468,508963387641036817),(1469,1040435979809603759),(1470,1040435979809628310),(1471,8855121781692070961176),(1472,8560329696077853819015),(1473,100616455241791),(1474,1157546610537955464),(1475,1139516819939516569),(1476,9445602261084432236694),(1477,508966136420106257),(1478,56631627399206),(1479,463926292795432998),(1480,1139540462862303355),(1481,8855301943827497287845),(1482,66498779297098099254927508),(1483,959377233696587923),(1484,16711688375),(1485,8855391997672062066729),(1486,1085494517279801480),(1487,8855337954475728314409),(1488,8855464055267173736489),(1489,1153027619291496607),(1490,1121500773102297223),(1491,8855337958878606925848),(1492,139102516822164),(1493,139101174472878),(1494,98966650413108),(1495,1062976521021980836),(1496,138551150149807),(1497,9076870068535266418886),(1498,959382179284066437),(1499,88255274419400942658322436),(1500,8855301925678172479529),(1501,1085494517279293575),(1502,936859236566106183),(1503,9445818439364506919072),(1504,77380587570812985120686244),(1505,9445872497403442348204),(1506,9298185943824139460677),(1507,7896021713497137275014),(1508,125355601207437),(1509,1121500773102297238),(1510,140754200363223),(1511,16712007895),(1512,16712081609),(1513,77380587633869427754893516),(1514,9445872508401713062036),(1515,959376683940782227),(1516,35738154696735),(1517,959350843269857414),(1518,1085478024403820680),(1519,250093509938992619872183500836),(1520,8486403092793753395252),(1521,1080990366486618164),(1522,508942496181780497),(1523,824246703007793284),(1524,490925348289396781),(1525,1819522976518250549),(1526,7785350250756039655556),(1527,140753663393999),(1528,454896551270432809),(1529,79169199546393),(1530,139101174423697),(1531,4612194980714644938793),(1532,77380513806358535904559166),(1533,1130530513351917630),(1534,7047444454062500708488),(1535,103366241173637),(1536,77380587534764394274947225),(1537,508942496047636512),(1538,3136320334185749331972),(1539,139100905971776),(1540,1080994217999302821),(1541,77380587620358628872519861),(1542,46733808074805),(1543,31131979875570177766735876),(1544,609136625549358410579149946928),(1545,77380587534779238151790760),(1546,91812442480676),(1547,106115355779217),(1548,1787959290313760772),(1549,508963389520142377),(1551,1130538760830238870),(1552,495452590638030889),(1553,8412584580857035210768),(1554,25993897505195122300600324),(1555,37480722248671019093557292),(1556,59929558425677),(1557,745557),(1558,47832917008403),(1559,34088551653395),(1560,906208985126926689974234890300),(1561,10805764121),(1562,4501460462632102674469),(1563,17594266624019),(1564,45633893752854),(1565,3136297815087563980804),(1566,968361341193601156),(1567,118208171532420),(1568,959367338091946117),(1569,12885418039),(1570,1026932878649893029),(1571,7933059317931674083358),(1572,463924642386993193),(1573,990909030104211589),(1574,62129320009798),(1575,167679415926828),(1576,118210990497894),(1577,15089684372816524361732),(1578,3726625152843020312601),(1579,247725470047715335),(1580,130299712094288),(1581,252558206272996199300352745478),(1582,1787951594202193945),(1583,40134926139417),(1584,118210855485512),(1585,1108003720127578137),(1586,279253416822431769),(1587,118210990170247),(1588,563012082741321796),(1589,68727060865084),(1590,9298185950420471021628),(1591,2361457992901419450412),(1592,62127776325680),(1593,68725651243067),(1594,68727060865116),(1595,127008023158991),(1596,8187682863),(1597,77380144848943668265959486),(1598,4132476041012858945552),(1599,37480832969667857997201452),(1600,222852783928999253625931096070),(1601,37480832969667857997201457),(1602,633901773564598933445542281278),(1603,277317913642401565425711497232),(1604,127008023134409),(1605,981902929958609095),(1606,22542136057873),(1607,22542136057861),(1608,118211795673247),(1609,9298127404178158354486),(1610,463909248888660009),(1611,68726255427661),(1612,56631425687559),(1613,56631627227183),(1614,59380540940324),(1615,22541666271239),(1616,106115557138556),(1617,1139516820879220884),(1618,59380540940356),(1619,475422778704764485921533329460),(1620,1139516820879220900),(1621,55531578957860),(1622,633901773121805020831254225044),(1623,77380587498735597255950484),(1624,307039658735700300257789886542),(1625,1071983720276877513),(1626,56631627014151),(1627,990910129817288852),(1628,1153060609606778989),(1629,9445818463005349118121),(1630,77380587377135658537844895),(1631,68723839295520),(1632,562985691508899871),(1633,247720521641435143),(1634,50583239319571),(1635,454889953395154949),(1636,2029367050631890780169),(1637,968378385771700374),(1638,74357461157846294518218887),(1639,74356870862035935812698271),(1640,90716957876292),(1641,135254360088726),(1642,55529028624425),(1643,14429634631),(1644,14428987415),(1645,56631426146377),(1646,7382483003),(1647,33853944789827131569438764),(1648,17531121683047830052397081),(1649,9445818460806795624557),(1650,1819489987478298665),(1651,8892375605650314944687),(1652,9445602263833748308143),(1653,118211594346628),(1654,9076766473646994022535),(1655,968389382095954055),(1656,6107603012),(1657,105015642783903),(1658,454903699236519941),(1659,463901000940683272),(1660,1819488887765319724),(1661,116004651442244),(1662,127008023158985),(1663,8560329699926614810760),(1664,8892371093253386739848),(1665,179774043832364),(1666,132505782591689),(1667,8412674679794329354372),(1668,9334921796642577686697),(1669,9445872508951535780027),(1670,8412562074958963245224),(1671,77380587633869974691815598),(1672,74356870952107377262002322),(1673,14646899459703970086918),(1674,108306794856456),(1675,109953914503193),(1676,27203708975711765798461486),(1677,67624327634982),(1678,132504104681649),(1679,1108003719926571031),(1680,55531511914569),(1681,8560329699925943435414),(1682,116011094679700),(1683,486444291670548557),(1684,968391031363379333),(1685,8560226111637156855941),(1686,127008023060630),(1687,1108003719927685321),(1688,609136625549358428175966994566),(1689,1044949476249747589),(1690,463901000940642329),(1691,70126110207823587592184006),(1692,959382182505652371),(1693,138555311235258),(1694,508966138433806377),(1695,118210990366855),(1696,118211661054084),(1697,968336049204289577),(1698,7895918079571503816727),(1700,5302198340),(1701,563005485335814217),(1702,67076786708530),(1703,292764215704543257),(1704,1067478469435760772),(1705,12027664488512367419431),(1707,463904850171019311),(1708,463906499438460975),(1709,2089231806845254059076751080964100),(1710,56631426162767),(1711,92918531629193),(1712,114912320364612),(1713,7674638256168252850309),(1714,9076653868811560542377),(1715,88255311515560969450618884),(1716,55531511914501),(1717,563017030878896181),(1718,121510330745036),(1719,14832804046),(1720,33853944789819433645621292),(1721,62871669684270893737582734),(1722,100616454529047),(1723,140751381536928),(1724,62265583384414002768642182),(1725,8080394567646404829328),(1726,16980582646),(1727,563012083211083824),(1728,905307647540011140),(1729,905323041642504345),(1730,905323041642455173),(1731,1139548160853377244),(1732,16980582583),(1733,139102516707476),(1734,9445872513900143747292),(1735,524947029589566527259999912080),(1736,9445872482560639352992),(1737,76471937657550122584178718),(1738,1139543209829392544),(1739,968374535937269908),(1740,8892375604549394137252),(1741,9076622340863711936647),(1742,130298906689604),(1743,1108003719927488665),(1744,815239503753126021),(1745,40878608940755437874414784485063458950),(1746,139104933036273),(1747,968382783818088601),(1748,136905708314825),(1749,135254359851155),(1750,136903627292819),(1751,720663361822457991),(1752,87421443252359),(1753,508963389319012425),(1754,716156463525970052),(1755,1049447026616762533),(1756,87971199090823),(1757,725163660230008894),(1758,68916630855267512113897604),(1759,8412530547011919970436),(1760,7121267470700773630105),(1761,9335178527112722612397),(1762,8892375604550803300525),(1763,1108003719121911891),(1764,1085497268072390820),(1765,1153058410315260133),(1766,1121526065091354820),(1767,100615985488004),(1768,1108003720128938134),(1769,74357424264358147099312296),(1770,140754200355045),(1771,139104932782273),(1772,1842020078028251140),(1773,161084493905996),(1774,120960709206212),(1775,454917444139032612),(1776,1139543211641528480),(1778,1031445275242807497),(1779,508946894630887441),(1780,66498779297103047728365716),(1781,869299743725363377),(1782,69520245214845237038596230),(1783,1153060608667197628),(1784,9445818463007429697712),(1785,7010586994713040175239),(1786,968391031162069127),(1787,140753663238304),(1788,391858252256043033),(1789,9224493560170953719986),(1790,35737819299862),(1791,4612194980714980483113),(1792,68726054076466),(1793,120960574963845),(1794,887312492832915590),(1795,66498779337639292866560134),(1796,140752253608089),(1797,140753663393993),(1798,1153054010523254929),(1799,1139543211641143441),(1800,9076883578784056991945),(1801,70126147101307335890870441),(1802,14765260881),(1803,8781695141208057897161),(1804,35737349382161),(1805,114903864623172),(1806,1040449725517054102),(1807,70126147096801536703266948),(1808,869282149525799060),(1809,71637304411861567680061588),(1810,1031441426750709908),(1811,76473450466220498577047728),(1812,140751381201041),(1813,136903627784342),(1814,30240126787609),(1815,117112082899092),(1816,292768063391268881),(1817,16712007873),(1818,549493036112338997),(1819,549501283858915383),(1820,117111747281044),(1821,135254360342663),(1822,118211392774279),(1823,136903627808903),(1824,9076838533990616129671),(1825,9335137996365948010660),(1826,17181671505),(1827,9445872513898734264517),(1828,633901773859715320026251288724),(1829,9335137999112780685444),(1830,596741507091464576815783280772),(1831,1153060607123488916),(1832,16846086279),(1833,140752253886617),(1834,139102986444953),(1835,563012082740944927),(1836,35738154688537),(1837,1031445275242733716),(1838,968373436022988947),(1839,1085493417767805061),(1840,1031441426146295955),(1841,1040457421158785193),(1842,1139548159443738805),(1843,35738154885168),(1844,9445872506202152935620),(1845,1153060607123661005),(1846,7674750867053080682629),(1847,8781695141207319584934),(1848,140751448580249),(1849,35737819324438),(1850,391848905400557593),(1851,508967235931873297),(1852,1135039063399170237),(1853,135254628819079),(1854,508967236401635369),(1855,1040449724912705683),(1856,68916188124400893555818644),(1857,8892362086054467592393),(1858,1062977070777794597),(1859,77380144848956864486310063),(1860,118210788794503),(1861,990910129817165977),(1862,1031445275377049801),(1863,135254628819094),(1864,131407076245681),(1865,1085495067035598984),(1867,1031441426146336915),(1868,905311496300576903),(1869,905324141154082951),(1870,76473782453557429774450736),(1871,1139543212245614780),(1872,7932955736241568268438),(1873,139102516822212),(1874,1040432131183288470),(1875,959366238378950809),(1876,108312164221061),(1877,7932924198398115102855),(1878,16712007863),(1879,118211795673241),(1880,139104932995303),(1881,136904567234743),(1882,1139548160517439581),(1883,53199193144132843315757192),(1884,905316444572688534),(1885,68177304985648),(1886,1031424932129874068),(1887,562985691710398496),(1888,7859249834636969386117),(1889,71637415128354257066598598),(1890,127008022642820),(1891,131957436039345),(1892,626466878298031264889001279512),(1893,4888635188481643205678709427503273),(1894,1040435979809603750),(1895,72241878047169870420320452),(1896,125359158239381),(1897,224307687694414),(1898,3320765255824324354092),(1899,88859848212345678522023942),(1900,10773348929249242054660),(1901,4612235519709502054470),(1902,901253294632539205489865859109),(1903,119859586490514),(1904,14631444681),(1905,792726454291046533),(1906,65893504545896808691417230),(1907,118210789040281),(1908,16617114660564635238629881849370001412),(1909,132503634845865),(1910,463918596079820822),(1911,14832083004),(1912,959366238378991749),(1913,1139528917520392345),(1914,116010624778388),(1915,224859053506566),(1916,1139511323186806948),(1917,1031442526463664276),(1918,1139548159443050557),(1919,490936345016475718),(1920,1153027620231053465),(1921,1031423831544316038),(1922,7859218298442515480729),(1923,7859218305040390627481),(1924,1031430430090764457),(1925,9076622340864584360083),(1927,88255274419400942389862404),(1928,74357498236005667703169159),(1929,8560081978854747472005),(1930,8560320698774741164228),(1931,9445872497398072647721),(1932,292768064196706349),(1933,5192923331761425220952177470046368),(1934,68726725025845),(1935,563012082606809141),(1936,761196308224704645),(1937,1139543212446818480),(1938,140753662845073),(1939,139102651064468),(1940,136903627808918),(1941,55528894382085),(1942,463893304023654407),(1943,136905372393641),(1944,1153060606586691772),(1945,40134926082070),(1946,391853303446970393),(1947,1153042464376094865),(1948,995412079304810661),(1949,47833453633555),(1950,463918595274121235),(1951,2271751207637107473949635981131780),(1952,33539064520742),(1953,761192459464155268),(1954,495452590436966473),(1955,495452590638293065),(1956,47832447000584),(1957,9445872508950931742893),(1958,6644531285),(1959,10846928735012546469897),(1960,116560313360519),(1961,508962289807368260),(1962,508962288800735305),(1963,9334957830937220923422),(1964,10847144930335655264275),(1965,563017029335531597),(1966,88255274414892394825711620),(1967,968373436425642131),(1968,106113140949128),(1969,309519165997522238921828179974),(1970,62127776063527),(1971,688320656035437137980463185938),(1972,14429773959),(1973,14429528199),(1974,127008022716563),(1975,279804977871408416812245041188),(1976,127008291610825),(1977,60477300727830),(1979,46734747738117),(1980,391854952915779628),(1981,4027015221),(1982,14631444625),(1983,77380587633869427217891501),(1984,391848903789715464),(1985,136904567087273),(1986,139104932995287),(1987,131956831281231),(1988,30829305680793252013326340),(1989,136902688039081),(1990,62129655119919),(1991,5192893615154893952986959507366057),(1992,46734747705349),(1993,8892402627796626940069),(1994,17531416839961858464342022),(1995,77380587593335931865243849),(1996,495452587550883862),(1997,56628540252207),(1998,1108003719927488659),(1999,14429905043),(2000,55528894382121),(2002,1044931881915957381),(2003,1153060608667254963),(2004,86863633391633),(2005,1153042464846127257),(2006,1153060608063275196),(2007,418884249006489676),(2008,8486470661089399062662),(2009,7933027803179575722116),(2010,8707908163811694452869),(2011,37782363340203725060235317),(2012,7584186447),(2013,55531042127945),(2014,47830903545881),(2015,47833118138393),(2016,105565801316527),(2017,454899300049502253),(2018,954863736451145863),(2019,1031424932129742981),(2020,27203967239142594794635270),(2021,7822338331541218001049),(2022,990909029500002437),(2023,8117526773515532419205),(2024,391847256133115929),(2025,454914145603985449),(2026,4990062091780815668180820811907206),(2027,9076870067985174806567),(2028,963883583378350217),(2029,454892702644117512),(2030,959370086870941849),(2031,9076870068535266394247),(2032,869294794445602846),(2033,9076766458802244731033),(2034,4095641109555126394930),(2035,87971199082632),(2036,463904850171043881),(2037,563012082741321776),(2038,36876037869833034429464607),(2039,139625333820366856),(2040,3320778767723590647824),(2041,136904567349449),(2042,968356390639558694),(2043,37783101318059662709833774),(2044,140754200338633),(2045,463901001410486280),(2046,61026586640406),(2047,564565040962565718358415966361),(2048,959372833770766469),(2049,959377234501771397),(2050,959354691828908165),(2051,1153042464846127249),(2052,1071984270166507591),(2053,216195324652494865),(2054,103912238358629),(2055,3210048751038498021398),(2056,549493036447842323),(2057,14647264289761727758386),(2058,10805780544),(2059,968374535937269896),(2060,108312298430598),(2061,35737349382169),(2062,97311141625911),(2063,391851654649405465),(2064,139102651064516),(2065,120960709206149),(2066,139102651064453),(2067,292768063861022745),(2068,118209782268054),(2069,17531453764973553806098438),(2070,855784545655709849),(2071,1107989974220185766),(2072,463918594737496105),(2073,55531914371117),(2074,1842007985816510510),(2075,3800484172986658979881),(2076,31131795439656287464644612),(2077,1031427681043259561),(2078,238717171281231877),(2079,30225285519868054475153412),(2080,68726725238869),(2081,135802303979684),(2082,328789163828871193),(2083,1035941177416278183),(2084,486445391383273513),(2085,4612194981816908029993),(2086,7084410011351044702356),(2087,55531176370249),(2088,463906499438485545),(2089,563012082741026871),(2090,8560329707623531487365),(2091,4058747620857078947877),(2092,508963389520404553),(2093,743134073912107033),(2094,34156176249234388490338350),(2095,127008022716569),(2096,508966136688746544),(2097,14160724053),(2098,17531453733450004876681220),(2099,68723436593188),(2100,30226244885681618611650564),(2101,454910296508039221),(2102,3210084791379046744068),(2103,68725584339012),(2104,563005484866117705),(2105,212942009211234776664934236164),(2106,454899299512557576),(2107,2662693),(2108,454917444138770437),(2109,463926292795170823),(2110,71637415128336662732808358),(2111,1787959290783539204),(2112,7382507579),(2113,563012083143811134),(2114,88859848225856477404135430),(2115,8389091381),(2116,563017030879060045),(2117,831920190025657129628539756553),(2118,7583948848),(2119,360328106927792153),(2120,283753167957860360),(2121,14646962515047495122948),(2122,143617668984422448746939432964),(2123,508942496182009897),(2124,8389492827),(2125,68726724976693),(2126,309517654139239919536151314476),(2127,13429788191944442781740),(2128,1783487582295244844),(2129,508942496182009901),(2130,563012080190865453),(2131,67077591801911),(2132,558497487125069893),(2133,391843405828792327),(2134,105007723020320),(2135,37783101318061312782794830),(2136,563017031214809165),(2137,222105711403052),(2138,51132995616845),(2139,136904701305001),(2140,887297097791078533),(2141,508946893221715985),(2142,127008023158934),(2143,91816603738182),(2144,91813382119446),(2145,9445818464107209556113),(2146,68915524041608742856499348),(2147,67627347927078),(2148,4575080794195117850668),(2149,14647106637931078631428),(2150,56631426015279),(2151,19647332235249081842548777),(2152,508950742452011053),(2153,47831507476487),(2154,7010587002960048545924),(2155,292766964148117536),(2156,508942496181723153),(2157,8707894651363545030829),(2158,37936372719621),(2159,47834259382294),(2160,68725651497020),(2161,9335097462319832473769),(2162,9335079442971306139816),(2163,30226281806193013062418436),(2164,68725584339004),(2165,563017030409134125),(2166,88859811120683203371794438),(2167,76472380379407893694447762),(2168,12818817134),(2169,9445818464104860745897),(2170,247613700556333186100230242310),(2171,74357830281905344559308966),(2172,77380587552798586611278025),(2173,68726725025851),(2174,87421443293332),(2175,88859848225856477404135447),(2176,1085495067035615428),(2177,103366240927798),(2178,77380144848943670346776751),(2179,490934695480574020),(2180,463909798443147286),(2181,1085494517279801540),(2182,1819484489450373164),(2183,161085299392611),(2184,1139543212245459120),(2185,1139548160853319900),(2186,100615985504404),(2187,1040457422299799716),(2188,2089311044680134223620899460161575),(2189,441397847553171506),(2190,74357498236005667501957255),(2191,106115691372716),(2192,9076667379610442629270),(2193,88520953937936),(2194,118478493701241618152095750),(2195,62129655373895),(2196,1139516820744962201),(2197,35737685041193),(2198,490917101146767368),(2200,74357830277398994273820838),(2201,139103053660364),(2202,140754468544672),(2203,9445872497404247769248),(2204,59847953106111429574983815),(2205,1157564204669861942),(2206,132505782591694),(2207,16175022289),(2208,1783487578738401321),(2209,13429788191944442880044),(2210,1783494178157273166),(2211,30240126869509),(2212,77380587593330983257538613),(2213,16712081640),(2214,10805780510),(2215,558495837522116686),(2216,10805780496),(2217,727939572700690847966047551493),(2218,1085497268072390852),(2219,3800421132487614701609),(2220,1040432131384615062),(2221,626467786025566774630070681732),(2222,106113676853272),(2223,4501446951832817950759),(2224,1139516820744904857),(2225,16712081577),(2226,5903674260050381160580),(2227,1085473625350774944),(2228,70126147164364328548991108),(2229,8412616117598292688950),(2230,140753394958541),(2231,508966136890007593),(2232,10847144917140509089798),(2233,382846105198592005),(2234,9076843046387410321519),(2235,67077793480751),(2236,166076572471844969664863742670963793272838),(2237,3800421139085892444185),(2238,508963389319077961),(2239,74659729681894429093699748),(2240,8993669139),(2241,12483657775),(2242,1121522214786998441),(2243,139104932667561),(2244,1153027619291439263),(2245,67074370428967),(2246,1112515014659842217),(2247,139103053758670),(2248,16980353230),(2249,9335119980315754881183),(2250,62129655259183),(2251,40133852315655),(2252,8486186883178939596824),(2253,1044962114592628775),(2254,83017490423861),(2255,382838957232398341),(2256,819723859242311745),(2257,68723839262773),(2258,1112516666678870180),(2259,9076694401208206639236),(2260,1035927981732978822),(2261,17249017920),(2262,37782363340203724858834988),(2263,136905708314793),(2264,158883322904620),(2265,8523220018653901873302),(2266,1153054010523623584),(2267,5192893615759873389646585097928880),(2268,9076622340864584392851),(2269,140754200436905),(2270,1139541013222342862),(2271,88255274473445787856863236),(2273,596757225156310956348273844374),(2274,4575080794195117850661),(2275,4575080795294830805029),(2276,76473450488728050480898217),(2277,37480869791098411579719753),(2278,4169450593402942365729),(2279,2292073234949162710815533139550214),(2280,136904567169193),(2281,16980582631),(2282,17181909223),(2283,591805161882311353947127013526),(2284,139101174472756),(2285,1031444175261343941),(2286,5192905994554511962466671706652840),(2287,1153058410315161801),(2288,62870636653088118829883534),(2289,869287097864093726),(2290,77380144830941916221218992),(2291,34156249986664490223484972),(2292,8560320698774204096645),(2293,74357498236005667501695111),(2294,8560158547195238596744),(2295,8560329707621518287023),(2296,74357793388417197140197542),(2297,8523265057399156080806),(2298,9335092938926110187689),(2299,247613700556333182251805229060),(2300,1139543212782469326),(2301,7379382259649973657732),(2302,77380587593330981445533873),(2303,1085498917339480236),(2304,9445872508950931800238),(2306,9445818463007429484711),(2307,819711761392771113),(2308,995351048691007561),(2309,140752254001353),(2310,4868293345967529398097962876371080),(2311,824246703410585736),(2312,35736879570961),(2313,19647295310230786880356356),(2314,3320765255824458637356),(2315,5192923327529889708908190853595304),(2316,2515298598551167508531403343396908),(2317,184665178586136583),(2318,77380587633869427754893521),(2319,20605326119331164229889256190248321065),(2320,14905478154053499658272),(2321,270245118056177705),(2322,2231320098346717336479525887090727),(2323,328789163828887559),(2324,74357498236005668105797767),(2325,16980582615),(2326,7382458423),(2327,17181671457),(2328,1153060606788092108),(2329,1080920542196195369),(2330,9076622340864987152543),(2331,77380144830928721678827695),(2332,40134322102289),(2333,40136536694801),(2334,1130507972356915350),(2335,34156249905595844747378692),(2336,508967235126427693),(2337,34155364502413805531545644),(2338,29140413915141),(2339,292756517445353489),(2340,8855085709464745353248),(2341,5903647236803349586053),(2342,1783455692431409196),(2343,16980582454),(2344,508967237945114662),(2345,1139510223205376148),(2346,140754468692128),(2347,75868987556423631027691686),(2348,9224362949183414952095),(2349,105015844151468),(2350,35738087759922),(2351,1736791),(2352,3557064723),(2353,3726535069854014488582),(2356,120959769247889),(2357,1044947826982289544),(2358,140754468642976),(2359,10847144912193109417993),(2360,77380587588826833874542796),(2361,103908211154969),(2362,76473450461726246073434280),(2363,120960171901073),(2364,69822882498108619129757831),(2365,8523301086194899755143),(2366,77380144830941916288123055),(2367,990909029164556421),(2368,8560320698775479427205),(2370,5192923326320926833658235689705622),(2371,76473081355685993326493749),(2372,1040433780786299047),(2373,16980353108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2192099c4b3086d 0x1b441440138026 0x5bc08a81211b26 0x2fd438681b302d2) (w 0x69e30e8745138a 0x5a408a92872509 0x21e210fc70d0366 0x6cc4e2821f1f7a)) (q (w 0x4c0d387450e1a 0x1b4c6c34013816e 0x1a8205bc65d0b26 0x1cb431e91952486) (w 0xe041c4838307ce 0x4e0098862834f 0x210210fc1512365 0xf9c74e40138026))) (q (q (w 0x42ac62d44ad8702 0x3d2448883c3077a 0xc3c4b2834b069a 0x45e47a444c3824e) (w 0x407c222834f185a 0x407a3b5c1271246 0x49c7b986712012 0x21823e2c1272182)) (q (w 0x4c11d85e70986 0x206e3a29134900b 0x37942a485270215 0x130a4c6c4270b1e) (w 0x49c18789651992 0x6cc94592689623 0x20b4003812702d2 0x223c79a806b114e)))) (q (q (q (w 0x179c4028f491622 0x44c57740138026 0xe2486b83328227 0x4e0098840900b) (w 0x1d14577d15d2269 0x163c8ae85b09623 0x2a3e5479216983b 0x12cc26b8f7d0a21)) (q (w 0x332626b84a098b7 0x383a6a3c2db07e1 0xb541254d558392 0x378e21684a09b27) (w 0x486a74ac7552249 0x7647744e9d824a 0x2d440074ee983c2 0x28ce1c08a329e1b))) (q (q (w 0x33927bac40914a1 0x33961f883eb075e 0x3ba27d1c5251bc5 0xc3c6a74ee9861e) (w 0x2a5e0938a969a9f 0x3ef6014802301ad 0x1a8434f86492141 0x40263ec914109d2)) (q (w 0x42861e1820b141d 0x261c0bf83ab1b75 0x12824c3c14500fa 0x12b43ea87030946) (w 0x19e41f483ef12d2 0x1da42718e7d0e6e 0x16848a6885d0b5e 0x261c42f82d70b2e))))) (q (q (q (q (w 0x163c00788710b3a 0x12b6009810501fe 0x16ba4c3d1151379 0x36ee2a185251efa) (w 0x435e16b82db1055 0x449686b883d113d 0x12b625689870025 0x44da02ac4df00a9)) (q (w 0x5143a28b891756 0x261e80a800f10ca 0x15623180550c11 0x163c07f8105130d) (w 0x366a4c3c4ad0026 0x3aa4007512f8dce 0x149c36d912f22f3 0x21f2897cd8b1752))) (q (q (w 0x480e72a91c18b42 0x163c4c3912f0282 0x2572256c4ad0026 0x45e24c3c013000e) (w 0x4c6c58ba90a4e 0x261c5d486db1b36 0x44be25680130dce 0x12b489781411759)) (q (w 0x2bb418544ad8026 0x2fec0d383ee8617 0x219c4318911076a 0x1f403f804721ae) (w 0x7146d8893d1632 0x21c400785a110ba 0x69e2c780ff020a 0x5ec5fdc1c51379)))) (q (q (q (w 0x69e00984ad034e 0x219486bc745226d 0x44be43189110702 0x714459892910f9) (w 0x163c256912f03a2 0x47020d3c013034e 0x45e60e8912f838a 0x21e24c3c1a7130d)) (q (w 0x69c4c385a121fa 0x4fc4de41a78026 0x261e07f8105001e 0x57c0e290b9001d) (w 0x2ea42938d8b0a96 0x128290dc013130e 0x16ba921c4b309b2 0x13c304924317f6))) (q (q (w 0x1b5c292921b00a2 0x261c5d48d8b0d9a 0x69c009858f095a 0x12b60988c56834f) (w 0x2fec4c3c74124d9 0x69e0d3801317f7 0x21ea62bc1d11b29 0x486e0e28d958b42)) (q (w 0x10dc7515243930e 0x1c0d38868a4cb 0x499e1878bf0834f 0x101420382b31755) (w 0x4a0e1d09216a4db 0x3ffa942c0ff0a85 0x15027ffc6cd0d9e 0xd32943c58b0a4a)))))) (q (q (q (q (q (w 0x4a36187928b8426 0xa22947c0ff1e85 0xd5a144c6570c16 0x41f2948c6cd0db6) (w 0x185c53586b10cae 0x4a56093928ca527 0x3eb45e186c92261 0x44c61cf89831e96)) (q (w 0xf7294bc1f1066d 0x1ad294cc26b04da 0x210a94dc65f0506 0x2d2a94ec12f024e) (w 0x110c23d529f8da2 0x1e3c3818de2a543 0x7444c3478f9b1a 0x4a962048a26a547))) (q (q (w 0x21b4953c58f1e2d 0x3d1c5238a2ea553 0x223c31b88ad17c2 0x1502523c8a71156) (w 0x4aa442f52ab8da6 0x178c4fc8546a553 0x1ad43428baa93f3 0x4ab61cc8d1d09f2)) (q (w 0xe645d58d1d2209 0x4ac61098b8ea55f 0xc746548bff0409 0x45746f052b3873e) (w 0x163c87252b58b42 0x362c0178ea6a56f 0x36f6083831d1b7a 0x19746f48c450675)))) (q (q (q (w 0x2ea44928d8b0db6 0x2eac9004c458b1e 0x3bac7438270a403 0x195c368870521c6) (w 0xe041974e878c46 0x163c381872b1dd7 0x197428286b4a573 0x4ae617f92b90942)) (q (w 0x1c0c6c386a320f9 0x3d1c42646a38b1e 0x3bac6f752bb90aa 0xadc35184a10cba) (w 0x480417f830f2572 0x3932351c8610b1e 0x26743178af123f6 0x2fd488f87a30446))) (q (q (w 0x1e8e13582ff0632 0x48043d186a310c5 0x1a8e2a592a30b1e 0x41c3fe91f91249) (w 0x2cac00747a38b1e 0x3bc421b51f999e6 0x25040838d8b0db6 0x380c9324ef18b1e)) (q (w 0x197c1d251fb8b1e 0x15dc6c3872b06e6 0x49962c787030a4a 0x403a3c7ce870f1d) (w 0xe7c8c64e87824e 0x46361098e86a01f 0x3a1e10984431d0d 0x1a1c11884630c11))))) (q (q (q (q (w 0x4ae618c88888463 0x260c0fc86d5066d 0x3ac08552bd873e 0x4b062c78e52a57f) (w 0xe7c94b866b1bdd 0x2f4e2c78bd30daa 0x232a94bc4ff0b59 0x47ea961c8552546)) (q (w 0x1a3c35a51fb8da6 0x163c7248ba8a58b 0x378c8de8e689c93 0x3d2c5e14e698b1e) (w 0x4b1e05c84e0a37b 0x364a964c2c307dd 0x4a140074d9380de 0x304e1cf8c12a50b))) (q (q (w 0x4b228f2c61523c9 0x110c70d52c98772 0x109c6f18895255e 0xa244fc889d0812) (w 0x1b4c38183a1073e 0x195c6c689710da2 0x36c1478d728513 0x2f0419a85469c37)) (q (w 0x4b2e1778270866b 0x2182966c5a11111 0xa0c18352cf980e 0x4b4e22b84a0a5a3) (w 0x3b3296ac63d0bb9 0x4aac39552d78466 0x4b6611884a0a557 0x183c43352db801e)))) (q (q (q (w 0x4b7e1098f98a5bb 0x1a7a969d2d30911 0x427e3398b21213e 0x16ec10785971edd) (w 0x4b7e33992dea5c3 0x19d633a8449127d 0x178c2f285bf0c71 0x92c204863d03ae)) (q (w 0xb640378b630d42 0x36042444b6388da 0x101415c8baa9b03 0x23c0e680dd080e) (w 0x271c0be52e385fa 0x2543148490a5cb 0x1dd475e52e7884e 0x432a974c8bf115e))) (q (q (w 0x5c20f412b8256 0x1b1a865c47b08ea 0x1b5c50552eb8a9a 0x18a4213848aa5db) (w 0x8a44be92528917 0x25f66208355133a 0x16844218b2b1409 0x17c24becc4112fa)) (q (w 0x17da2a6c6c10a9a 0x18a44f052538876 0x4bc66798b2aa5df 0x3a5c2138a4f0919) (w 0x164a527d055012a 0x123426b84a125da 0x109c04a92e7250e 0x46f4174927c8b27))))))) (q (q (q (q (q (q (w 0x293c0fc8012a4fb 0x4a9c4644a4fa22e 0x261c95189a11126 0x4a9c42352ed8e82) (w 0x1d04976884510a6 0x261c951912ea5db 0x4bce95b884aa25f 0x291a897d2ed225e)) (q (w 0x163c90082ed2552 0x4aa689786eb0e82 0x224c46492a71149 0x47ea954c7412552) (w 0x163c4c182ed1e46 0x232c74388c2a3f7 0x46f48fd88931166 0x1d042c7912f2552))) (q (q (w 0x22ac95888a6a3f7 0x4bd644788a3115a 0x1d0442292a710a5 0x225495388d6a5ef) (w 0x39d444852f98e82 0x23dc94a88baa5f7 0x2fec97b92fb254e 0x32525fdc74125ea)) (q (w 0x6cc51952f58886 0x261c27c86851c9e 0x1e8e3a087a3020e 0x212442a92b110a5) (w 0x407a519c84d108a 0x224444a8443076a 0x40c443752fb913a 0x1e8c51992fb10c6)))) (q (q (q (w 0x163c3a091bd17f6 0x382a3d1d1fb17f6 0x2fee3a08a338b1e 0x4bdc42347a38f46) (w 0x1e8c5fd8636a3f7 0x4adc45947a38dd6 0x273c5ec887aa5ef 0x41c0e28e4f0702)) (q (w 0x230a97dc7410366 0x2684961889322ae 0x37940b092a3130e 0x163c32b8d870da6) (w 0x455c42249a18f46 0x2684423884d2586 0x195c6c386d31bca 0x224a4d0c58f0f46))) (q (q (w 0x3a1c44342898512 0x4a34452515790fe 0x37846f152c39196 0x4b0c1d081cb13f2) (w 0x2684093828922ae 0x1c0c3688def0b42 0x195c6c386d31bca 0x26863a087a30b1e)) (q (w 0x455e9568de313f1 0x268445992ad8742 0x1c0c36887411bde 0x1e8c32b8d870da6) (w 0x3a1c42549a18b1e 0x224c45988cb1186 0x37bc4d0839f1282 0x361c3698de50e82))))) (q (q (q (q (w 0x26862c787a30cae 0x6cc6f0913d0b65 0x37bc1c083b507d6 0x195c6c387030e82) (w 0x3dd4424513d8b1e 0x228c22192432292 0x44f444888bd116a 0x361c3698de50e82)) (q (w 0x26842c787a30cae 0xfac0d98de0a27b 0x110c5285243876a 0x22f445a88492587) (w 0x10246f192431122 0x268489e8941066a 0xe0436987031bca 0x163c3a08def1b0e))) (q (q (w 0x40f23d1c7a30cae 0x1f0c278841f05aa 0x12943d887d90fc6 0x16742cb847908f6) (w 0x1c140b883da9343 0x3e9c4928fc10d92 0xf6e32b8e9f2226 0x4a8c4c392ed038a)) (q (w 0x40f63a0858f02c2 0x1b44369870322ad 0x195c74f91130742 0x1d042c792ed1096) (w 0x195c3a092aca27b 0x1c0c36986d11d3e 0x45228abc58f2226 0x229422180711a2a)))) (q (q (q (w 0x217c95491571186 0x163c3d1903d227a 0x176c4924d158e82 0x41c7538d8b188a) (w 0x249618e87410b1e 0x3d2c81ed2b310c9 0x1e8c68a858f0e82 0xcd42218f74a27b)) (q (w 0xe7c36988c31096 0x195c74f91130512 0x1e8c68a8925227a 0x4aa2144c7410b1e) (w 0x345614488cb22ae 0xbb468a839f19d1 0x1e8c14488cb2402 0x20e2144c7410b1e))) (q (q (w 0x33a63a0882d254e 0x4aac32e8105086d 0xfc41c08def1c9e 0x163c42f8ce905aa) (w 0x261c0e781b30e82 0x163c4c381c507b6 0x26821edc3df0e82 0x4a9c97c844300e2)) (q (w 0x33a63a08691000e 0x10541f483af181d 0x2e3483a8a510582 0x22ac52380711e7a) (w 0x1bac67488a717c2 0xf6c8fd885f0e82 0x22ae1c087a30512 0x1d0445692a711ed)))))) (q (q (q (q (q (w 0x9c41559234915b 0x16846748a4710f2 0x197c36486d50e0a 0x22b44558def0e56) (w 0x1d042c7885f23f6 0x1e8c14483db0dd6 0x1b40e4882a8cbf 0x10246f184791bc2)) (q (w 0x223c43b84432292 0x1d0444e8895108a 0x22ae2c791130e06 0x3784456c1c913e1) (w 0x452422189a11bc6 0x211c42688551086 0x170c3a08691000e 0x163c88985a10e06))) (q (q (w 0xfc416a88329343 0x21fc6f081b30392 0xe042048de32586 0x163c88987031d3e) (w 0x27e686d89f8948f 0x27e4523ca4710dd 0x1b4c2d088ab1342 0x195c74f91130da2)) (q (w 0x163c3d183db0cbe 0x249442043db8512 0x41b232fc7a307b6 0x16ec83d84151aba) (w 0x28bc4368415894a 0x219c2218f3d2586 0x197e42f865f10de 0x48f434282ab0d69)))) (q (q (q (w 0x21dc6e791bd19e6 0x22b423c48ab9e96 0x215442184431bc2 0x13e44558a47109a) (w 0x168420484331bc6 0x444c3698703066a 0x249432f86571d3e 0x163c3d1828907b6)) (q (w 0x478c44942898e82 0x1d045198288866b 0xf6e3a08e0a8513 0x226a05bc58f016d) (w 0x4b0232fc89f20b2 0x316454747a38e8a 0x22ae2d985b909c6 0x19cc2d08f45066a))) (q (q (w 0x224c44f87450cbe 0xa2431c889d112a 0x214a32fc58f0dd6 0x22b6960885720b2) (w 0x249646690591191 0x41642d08c230b65 0x28bc271887109da 0x163c2218925115a)) (q (w 0x197c144886f10ce 0x3d148ae88aa915b 0x4b0442b86730b42 0x394c42648ab8b1e) (w 0x456a455c58f1156 0x16e410a84991dee 0x12942ce8f450bee 0x4b0c79e8a2f0812))))) (q (q (q (q (w 0x249633985970886 0x1a6c31e92831bdd 0x21fc0e585b309c6 0x21c433989250b42) (w 0x480a455c58f1156 0x212a4d0c58f1c12 0x233446189a1124a 0x18e4456886f1156)) (q (w 0x22ae32f86eb0512 0x4a0427189ed22b5 0x249442581c50b5e 0x41647a288c90b72) (w 0x19cc22185a110fa 0x1d1446588cd1186 0xa2431c865f1156 0x304a32fc58f0dd6))) (q (q (w 0xeac0d648ab8b1e 0x2ec39c833510ee 0x272c5e186730b42 0x100a05dc58f0942) (w 0xb045bf83ab03a6 0x6b63398b210e72 0xe7c62f81b3226d 0xeac0e982ea915b)) (q (w 0x19cc5908739173e 0x64c05d81ad115a 0x198c33288710202 0x1c1437b88ab195a) (w 0xe7c6f7863d0e06 0x163c73286d31282 0xd7205dc2890cbe 0x5ac45e8115223e)))) (q (q (q (w 0x1c445586651e6a 0x2ec44e88d910aa 0x37bc36486d31282 0x197c2c7839f1cca) (w 0x21f40e485b28177 0x138c27688310b42 0x110c4d0884b145e 0x224c46588cd1186)) (q (w 0x2ee2c782890176 0x1aec1048b830e71 0x2b7c7a285f7022a 0x19cc2218b151166) (w 0x224c46588cd1186 0x2ee14480bb0e8a 0x1d843e49059083d 0x64e12582150036))) (q (q (w 0x226a0d6c10717a9 0x31fa175c89f189a 0x165c39b8c831e32 0x3d1c64e840d1f0e) (w 0x22bc47c81e11422 0x214c0e28e148cbf 0x19cc82c88851cfa 0x163c385865f0b42)) (q (w 0xb5c0c98a669157 0x4b0c517865f094a 0xbac4558f3d00e2 0x2ec003870b0886) (w 0x19cc84041938512 0x28740f0867525c2 0x236c45388d705ae 0x2ec1448193112a)))))))) (q (q (q (q (q (q (q (w 0x197e08390c48327 0x3cf49618415145d 0x22fc444865f10ae 0xbac47c92b10b42) (w 0x411442944158886 0x12a46138dbd04fa 0x2c8473e85971176 0x40c433990590b3a)) (q (w 0x110c175841505ae 0x64c05d82890e16 0x313491285f28327 0x19cc69e86430c82) (w 0x236c46b82eb8b76 0x2ec1448193112a 0x1a7c25487b08327 0x86c16987931642))) (q (q (w 0xebc1dc83b51f2a 0x165c35d803b1236 0x19cc7a28adf0bee 0x1056221889f0b3a) (w 0x13a410a801b20d1 0x4b0c5178a670496 0x197e2218f3d00e2 0x1e1413f81bd07e1)) (q (w 0x39f42548499184e 0x2c8432f8e770b2e 0x21c416b859d0ce6 0x1c38584150b42) (w 0x32c12544158b86 0x9fc13e84ef07e2 0x132c3d88c270fc6 0x165c5908e7d0952)))) (q (q (q (w 0x236c065c67305ae 0x64c2e18415112a 0x21bc05d82890e16 0x64e2048bc08177) (w 0x42cc3f190d909dd 0x190c32087d50f62 0x4baa20ac69d0d3e 0x44643808cdd06d2)) (q (w 0x2c0c2cb86430c82 0x16ec3398d3d189a 0x1f8c845824a86d3 0x132c61387b104fa) (w 0x165c590869f0952 0x1e8c42b465f8ce6 0x4b04429489f919a 0x168460e48ab9192))) (q (q (w 0x212c0d688a4915b 0x163c4558f17115a 0xd8c4e688a4835b 0x22cc88c8dbd19ba) (w 0x313460d8b030b2e 0x19cc69e86430c82 0x6b43a2884b1192 0xbac42f41ad913e)) (q (w 0x217c0d6887110da 0x391434f41ad8512 0x154c0b542eb8ce6 0x313458182eb0482) (w 0x21c42c7885f0ce6 0x3cda120c289035a 0x197c4428ba10396 0x21c412088c90b42))))) (q (q (q (q (w 0x217c05d846d0e16 0x90614481ad0b1e 0x1d1446683691191 0x90642f82890482) (w 0xda62488047090d 0x105232fc28910e1 0x11b433a86730b2e 0x197c16b80bb035a)) (q (w 0x197c065885f0482 0x2ec236870b0482 0x415c17541ad90be 0x19cc199832f0d86) (w 0x109c9558381259e 0x2192120c8710b1e 0x90612082eb8e8a 0x21c232fd20b0941))) (q (q (w 0x170c236870b0196 0x5441af40cb8482 0x217c06581ac8483 0x2ee43780bb0512) (w 0x1b345d583f51ac9 0x4a8c43240cb8db6 0x163c95a86a2835b 0x22ae2d088428513)) (q (w 0x212c3a08289058a 0x21920d6c0bb035a 0x32c95542898f46 0x4aec2d08b10924b) (w 0x214c42b884b0ce6 0x16ca0d6c1ad0512 0x1a8c27c8289859e 0x1a8e194858f0b42)))) (q (q (q (w 0x168443082c510b9 0x21943a080bb0d46 0x1a8e39b8f46858b 0x1cd67b9873522bd) (w 0x5a44d0c5531899 0x163c2d881b310e2 0x72c2d849f98e8a 0x1d144fc85a1110a)) (q (w 0x6b616281ad0b1e 0x1a6c7b286411901 0x6b60d68864858b 0x3d1c398854f0d8d) (w 0x30e45a747318b76 0x27e41a2873093f3 0x154c7b94731971e 0x19cc62683b51467))) (q (q (w 0x4aac0828d50948f 0xfac1c08def1c9e 0x6cc3a0858f076a 0x163c3a08e0b130e) (w 0x222482c887e951f 0x39cc4d088709623 0x28cc62649a1951e 0x1cc446d86731467)) (q (w 0x2f8c5194b83876a 0xb6c4444a33915e 0x6cc0e2912307de 0xed42d08a331e0a) (w 0x2ec54789a11706 0x168444249a1835a 0x17c2519c987038a 0x1ce4547c6bb0aa6)))))) (q (q (q (q (q (w 0x23e433983b51ee6 0x26860d689a11466 0x2dc284920b2461 0x1d041da8731109a) (w 0x215a05bc8530b1e 0x268442980b7148e 0x44fc2d640b7835a 0x382c3a0858f0ffa)) (q (w 0x4992398c7410b1e 0x27440bd49a18e82 0x9d45904a339662 0x112c82e8f6f1f2a) (w 0x313433a8b030b2e 0x291e2dd88bf0ce6 0x165c2258e150589 0x313433a81c51606))) (q (q (w 0x2e0e45f887b0ce6 0x4454598928f02fd 0x2c440e28b8f8282 0x3c8a68e9a9623) (w 0x2547e692e501fe 0x8ec2d08b831622 0x211a588c86d0b1e 0x25f47ca8f6f03ce)) (q (w 0x8ec1d583af0772 0x3bf4590497d9092 0x72441282db07da 0x246c37b85af0366) (w 0x210c16284e312fa 0x2c0c2d085970896 0x163c11d8c4d0cea 0x2c82162c6730b76)))) (q (q (q (w 0x112c7ca905d05a6 0x313433a8b030b2e 0x25f61dc83af0ce6 0x2c4442982c510ad) (w 0x6b405d80b70e62 0xed4884901e816f 0x194c7ca42c5824e 0x1cdc581893f0896)) (q (w 0x2c4616283b9075e 0xcac363854f02d1 0xe0c3958bdf0dee 0xfbc1f58c9b0702) (w 0x2684250432b8b76 0x6cc6f085b30a0a 0xf7c2ce85970656 0x2c4419487410b1e))) (q (q (w 0x310486a8bc28657 0x33d24d0c8b510fe 0x48ec4164b8380ce 0x2e7e43c88a71aaa) (w 0x22d443f8cf31341 0x355491d88269343 0x2e7c7a589a110ba 0x8ec195858f0e82)) (q (w 0x2dc0d685a1058a 0x1d042c78e0b0176 0x326c7ca432b90da 0x112c35f8fc3082a) (w 0x416448d8b0319ba 0x165c4388673189a 0xb1411d8b110b3a 0x3c08088189343))))) (q (q (q (q (w 0x222446d8c411656 0x1a8c523897d115e 0x8ec1d583af0772 0x473a351c2c50b42) (w 0x337422584151936 0x313482c85971606 0x1a8c43886730cea 0x1056162823b1342)) (q (w 0x496092844b15bd 0x6b405d841510d9 0x444a05bc0b70656 0x164a0d6c58f0f1e) (w 0xd1c2fb432b8c52 0x112e339841595be 0x19cc39c86bb1e89 0x6b63a081ac8b27))) (q (q (w 0x19d64668b872599 0x1a8e4618b8710fd 0x1a8c221844b0ce9 0x2ec05b81ad0656) (w 0x1d1460e444b878a 0x19d61e2844b1096 0x17dc90182092059 0x1e8c46688b30ce6)) (q (w 0x1a8a3c7c58f0886 0x6b4195878f0b42 0x22aa3c7c0bb016e 0x19d43c7884b138a) (w 0x233233ac0bb0756 0x3d14351478f8f46 0x19cc39c85a10d76 0x6b419586a38f1e)))) (q (q (q (w 0x22b23c7c0bb016e 0x19d43c7884b0e8a 0x11d4207875c8ceb 0x16bc27189691ef2) (w 0x2c341878d590886 0x1e3e1c483b5185a 0x19cc456ca8f1235 0xcbc92e878f11b6)) (q (w 0x39cc18785a1229a 0x4540bf478f876a 0x10247518513169e 0x138c23d847500ae) (w 0x25f62c784430b5e 0x25f443f8b8f1169 0x163c3c785a1229a 0x2dc0d686750656))) (q (q (w 0x22b4739478f8176 0x2c82456c673076a 0x1e4c16987b10c92 0xec324c21b1f2a) (w 0x110c2ce8adf0bee 0xee41d786730b2e 0x149c940810a92fb 0x18a46f28e5b0dae)) (q (w 0x25f448d49a18b1e 0x26844268f450d76 0x1e3c42b8673115a 0x2ec11d8675035a) (w 0x262233ac329016e 0x23323c7c673076a 0x1a8a456c8af22c2 0x2dc0d6832b0896))))))) (q (q (q (q (q (q (w 0x6ac452444b8176 0x480c72a81c51162 0x163c33a823b0896 0x43f496641ab8176) (w 0x27e408a85930eea 0x3bd44a0444b876a 0x1a8e453896d03f2 0x4ba43bac97d0b25)) (q (w 0xcac0d586a30896 0x163c33a823b000e 0x6ae05d80b7035a 0x4bba195c7452579) (w 0x215a225cde50dae 0x4bc442146a38f1e 0x4041d1800f0b42 0x212475e8c412076))) (q (q (w 0x212c225884d0d46 0x6ac42381f90656 0x2ec33a858f035a 0x1cdc56f41ab816e) (w 0x110c0938fd10ceb 0x233495c88be8d47 0x13a4033847a8f1f 0x86c3c987b10eaa)) (q (w 0x17dc35d8739053e 0x167409285971e8a 0x1684351878f0ce6 0x6b411d84431e7a) (w 0x26340fd844a8d47 0x43e492a865e8f1f 0x236c3a281cb0c52 0x6b42c788cd259a)))) (q (q (q (w 0x17b42a687349163 0xd344588673082a 0x1a8c093830f1fa2 0x1cd67ab88b48a9b) (w 0x16c2458c31910fd 0x22c42138de5124a 0x1cd62c787450e6a 0x3c67982290481)) (q (w 0x1b6c29381f503f6 0x21f46f2844b0d9a 0x168439a88c31166 0x15362c786a30a9a) (w 0x19d60938675203d 0xcac45183191759 0xe8c8fc887c8d47 0x310481d85a10202))) (q (q (w 0x1a8c45288b31d7a 0x15342c784430cea 0x230c0fc844a8d47 0x1e3c4534735914a) (w 0x153435187350656 0x2dc0d5858f02c2 0xc4492e454d8176 0x202c1f0909e8d47)) (q (w 0x1cd6351875b065e 0xb4c1c48be91641 0x1aec48d87350f1f 0x1a8c32485f30d86) (w 0x48648ca47358ce6 0x1cd4131c2630596 0x112633985970892 0x1674324c3b90c91))))) (q (q (q (q (w 0x17dc2f886bb1236 0x4942cb86a30892 0x1c2c73a88710ce6 0x2dc0d685c30476) (w 0x11260d5854d0176 0x229c416850b0915 0x7e422588668917 0x10ec02b81bb0916)) (q (w 0x112e56f816b02d2 0x246c2ce83af0c91 0x154c2fb85f10d76 0x1dd409285970896) (w 0x112416288710ce6 0x2dc0d6858f0476 0x2de0d5854d0176 0x334419e40bb90de))) (q (q (w 0x152431e86db0812 0x6ae083872d1282 0x1f12162c1a70175 0xee41f44449876a) (w 0x1b3430e8f108897 0x45e46dd448b8dae 0x44bc44f8b371062 0x362c20481611186)) (q (w 0x1b4c7328893020e 0x1536162858f1282 0x153421092d91031 0x2ec46481ab13ee) (w 0x1b5c36681071b16 0x25043698e650a4a 0x261a0d5c2c50b1e 0x6ac1628dbd25f6)))) (q (q (q (w 0x192656b85ae8a9b 0x34c419e8c5b0702 0x1b340838009005e 0x250429286d70db6) (w 0x1cd61da86eb0c76 0x12cc1c083b50c91 0x1cd46a884370e5a 0x41c6c58dbd0176)) (q (w 0xb142c789410da6 0x36ea0d5c54d0356 0x168459b882f2246 0x6ac45f8891116a) (w 0x10242c78dbd0a9a 0x6ae16281071b16 0x12ce3968c090679 0x12cc40c92d913ed))) (q (q (w 0x6ac2108bfb0967 0x1b4c36d86d70a4a 0x41c4a08d8b0d9a 0x6ae162858f0176) (w 0x3cd4461454d9082 0x1cd695b88930c93 0x4bcc39a903d25ed 0xb143a08f4b0356)) (q (w 0x297c7a447358b1e 0x227e0d587759082 0x229643b8dcf2365 0x22c618e8b3f10b9) (w 0x218c4208fbf237a 0x2ec3a08735113e 0x1cd60d582c50b1e 0x1b4c3358f310a8d)))))) (q (q (q (q (q (w 0x32bc732872f051a 0x21942c78745073e 0x163c87288648a8f 0x6dc552489f858a) (w 0x2ad412549259f02 0x3cd4433496d80e2 0x214151822092fb 0x299c3ae87610f32)) (q (w 0x21c416b859d198e 0x1c40b5811b10da 0x217c4be886721a6 0x179c39a889f1082) (w 0x12ca39ac1ab0176 0x1b6c36b85250842 0x2ea46c586cd0da6 0x1d0462244218b1e))) (q (q (w 0x15c5dd89ca8967 0x6cc2a684b302de 0x163c05d874112d6 0x902259c735058a) (w 0x49a441342418466 0x153648c81b30376 0x218c42e9279104d 0x5a403581151396)) (q (w 0x209a48ccfbf02de 0x272c431885d24f6 0x153442f89190376 0x12cc42084211f7e) (w 0x6ac162858f0176 0x36e20d5c89f0e6a 0x362c217800f22f2 0xb140838ef10c06)))) (q (q (q (w 0x16848ae44b38356 0x12cc425831b0a9b 0x46f2259c1ab058a 0x11c04c473584de) (w 0x47b489881d31f4a 0x29ac432831b05fe 0x185c3a08f4b0e6a 0x6ac162858f0176)) (q (w 0x151c39ac4b302c2 0x3d643b04547858a 0x19c39b80850f36 0x16743b5816b2156) (w 0x2b9c4174085824e 0x10ec80f88b5117e 0xffc1d582bb0c12 0x19a453589631786))) (q (q (w 0x3eb460581d30e0a 0xc6c7328bd30e5e 0x2ec3a291f5073e 0x19a60d582c50b1e) (w 0x22cc8ac81512381 0x230c466800f010a 0x40408486691192 0x179c25987350a8e)) (q (w 0x6ac11d82c50176 0x1d04284927c8967 0x3b1c4d945478c3a 0x204087848f09ea) (w 0x3c334c45d045a 0x151c21081010212 0x163c05d84b30c3a 0x3b2a210c1ab058a))))) (q (q (q (q (w 0x185c8de927d09f2 0x152c3a0858f1e96 0x12ce0d582c50176 0x36e439ac38115ad) (w 0x1b6c217800f0672 0x250477886031b16 0x10841da88410b1e 0x210244fc2c50356)) (q (w 0x227e162889f020e 0x3c6dc8d9b2435 0x362c36686db085e 0x163c4a08ef10c06) (w 0x21242d085a8885f 0x6ac162870b085e 0x544455442f913e 0x424424800f22b2))) (q (q (w 0x227c21781070202 0x10be0d582c50176 0x1e7c40e82d30cfd 0xe043c9879b1cce) (w 0xc541518339043a 0x3dcc2ce803f061a 0xed480f834f0696 0xb1405d85e7024e)) (q (w 0x10bc21081ab0476 0x1e6e373902e8b53 0x218c3cd8cf310b9 0x16841d1839b14d6) (w 0xb1405d85a92206 0x21443345a98356 0x2162f3886d10e2 0x218c42e815122b1)))) (q (q (q (w 0x16a47df80851396 0xb1405d84b3085e 0x21621081ab0476 0x10865d4848b1031) (w 0x42400785470cd1 0x18742c784210202 0x2ec16281ab010a 0x1b6c711872c810b)) (q (w 0x176c19e41ab8daa 0x6ac19c44218e5a 0xbac65641ab867e 0x214162858f180e) (w 0x122e21985e2885f 0x198c33292db04e1 0x1cbc36487050e06 0x21942df839f1cca))) (q (q (w 0x10bc080810905d6 0x2ec04282c50b1e 0x3c11889f685d7 0x14942198de30842) (w 0x1b3436986db0a4e 0x16fc08389411b16 0x481492b44218b1e 0x16fc889860b0cae)) (q (w 0x12ce55a8e66885f 0x10ba2a3c2eb10be 0xe044fb85470e82 0xb142c780850176) (w 0x214162858f0356 0xb1421088408357 0x218a2a3c0bb010a 0x217c2a389251162))))))))) (q (q (q (q (q (q (q (q (w 0x2ec042858f085e 0xb144fb83810356 0x804245442f85d6 0x168418e88a48917) (w 0x87c42145a99122 0x3c10f885c8bb7 0x218c373831d1566 0x122c2d48841124a)) (q (w 0x10bc3a087210e36 0x10842df838113ee 0x2ec04282eb058a 0x3334007421f8356) (w 0x1c141ea8dcf1566 0x1b9c18e827110ee 0x16fc44885a90b42 0x176a1eac0bb010a))) (q (q (w 0x1d54070800f0b42 0x179c14b926f0f26 0x175c60840e19092 0x9c4382872d0c7a) (w 0x1a402f820901c2 0x1b9c18e824b048a 0x16fc42b884905ae 0x75c2c78e9f0176)) (q (w 0x2140fe820107aa 0x8041ea896d058a 0x3a7c19f81d703fa 0x10842c781ab043e) (w 0x2ec04282eb058a 0x214210877481c3 0xd6a0d5c2c50176 0x218c11986e7063a)))) (q (q (q (w 0x1c40b581151396 0x3840d5854710be 0x38643380bb058a 0x3c6f1822d2451) (w 0x362c36685270a4a 0x184482a85bf1752 0xac412d41ab820e 0x29ac1388b51122e)) (q (w 0x1b3c190831f001e 0x163c1958864843f 0xbae04280e1058a 0x218c30884491081) (w 0xbac0d58ebd0657 0x2ec04280e1058a 0xcac37386dc87ab 0x7e410f85df0e3e))) (q (q (w 0x87e2df861121c6 0x21041da876b10e1 0x40ec431823b0bce 0x6b41ea853d043e) (w 0x6ac3088e6320aa 0x2ec04280e1058a 0x121a070c86705d6 0x4040078ee108ba)) (q (w 0x8042c78b95250e 0x17745278665058a 0x38488b84270c1e 0x21605d80850b7e) (w 0x313c17040bb90e6 0x110c8c6886281c3 0x2ee4ac80ba8357 0x7a43cf83830659))))) (q (q (q (q (w 0x3f0c10e8f890f26 0x283c616834b0262 0x7846ef4131861e 0x87e0848b70835b) (w 0x5aa162c5230aad 0x1a045d942eb822a 0x66c0ce81688657 0x6dc1dd8ebe833b)) (q (w 0x1086699800e87ab 0x2242217c9e50a65 0x82c84a453d85ae 0x16a631e8d6a8a8f) (w 0x237a2ebc5870b5d 0x176e47588fd123a 0x8d2334c2171605 0x1c6e30085ff00a6))) (q (q (w 0x2efc5938b651745 0x1dd61598b388ed7 0x67c07983730319 0x3a40cc72b01e7) (w 0x120490e881da3d2 0x1442448c50918ce 0x1ff624e849f0ffa 0x1ff42848de52439)) (q (w 0xe9244fc5890e06 0x1b2c3958f7f1122 0x6240c58e8f0ab2 0x1c0c24e89ad1032) (w 0x16b428485b10396 0x149444f48918b12 0x3672458c8e9114b 0x1c9c48084110b76)))) (q (q (q (w 0x3a3c88986e511f6 0x22440cf88dd0a22 0x22c400388f3135a 0x16b4381849d093e) (w 0x22462c485b10392 0x14443538a8b10d5 0x1624393849d093e 0xb6c15246a78e06)) (q (w 0x23c441b88b91163 0x477c37086e3118e 0x16243538509243a 0x4a8447246a78e06) (w 0x3ac4427883500da 0x127c28887fd11a6 0xfb23fec4e3093a 0x20d447383b505b6))) (q (q (w 0x1b8c44f88b7118a 0x142490e91df0d9a 0xe0435380070ffa 0x6cc38188910e56) (w 0x7240e281cb0b5a 0x21a21f6c5890b62 0x1ff600386a7810a 0x4692448cd4711e1)) (q (w 0x11fc2408e8f1e06 0x20da44fcc670ab2 0x487444f88c71122 0x6cc1f687fd0a12) (w 0x6241c085ad0392 0x72c0c583a5033e 0x1cac39382910b62 0x9c20c4c7030b12)))))) (q (q (q (q (q (w 0x15643729047057e 0x1a94435849f1d1e 0x6840c485110d56 0x127c0c5819f0346) (w 0x7241f687fd093a 0x1cac14885ad0b62 0x62638185890e4e 0x1ff40c489ad10d5)) (q (w 0x142c0ea418987da 0x16242d883df0b5a 0x24840be418b8312 0x1564241872b06e6) (w 0x62438189ad1032 0x67e2c485b10b5a 0x67c0d0c00710d5 0x67c4d2418b8316))) (q (q (w 0x228a0cfc5890b62 0x68e19988471512 0x68c7ab896510f1 0x48742f0838103ae) (w 0x1ba423f84810e56 0x260c2ad85590d96 0x16c40d981d51032 0x26b42d6850b0a12)) (q (w 0x62c0cf81a10a52 0x162400381890e06 0x156400684688317 0x1cac1b980f3031a) (w 0x1b9440c8e8e831b 0x6844d6818d831a 0x16c4381849f0316 0x6320c5c1890b12)))) (q (q (q (w 0x16242d88703093e 0x21a20c6c9ad0312 0x214463419f914a 0x168447041a3918a) (w 0xdcc49043a59102 0x1c0c2928ba90aee 0x63439583a50b12 0x62c0c485890e06)) (q (w 0x62c285819e8313 0x6262c485ad0312 0x62e0b68d1f08f5 0xd4033830f20e5) (w 0x6360b4816f065e 0x43d20cfc6a710d5 0x20a21b9c6c50626 0x20c21f6c1bb036e))) (q (q (w 0x11fe1f6887d036a 0x1caa240c7450311 0x1b446944838196 0x447c20046a5906a) (w 0x1a9e654839f03fa 0x21a2355c96307fd 0x3ac5a148198176 0x28fc1ab83550d92)) (q (w 0x447c1ff91fd0612 0xc741cf874503fa 0x2fd46518ca90056 0x22467cf90ee90f3) (w 0x1cbc5e083a11571 0x13fc2118663098a 0x4094675489f8e8a 0x6cc0b748a58a46))))) (q (q (q (q (w 0x21a4452886a91bb 0x53c89048199032 0x1ba418e8d0921de 0x3ec1e5819091e7) (w 0xc94295814f06b2 0x1ba42ad43cb8dd2 0x98402b816e922f 0x4724250855f0c66)) (q (w 0x1ca40f985910cca 0x245c3698bed0906 0xd6489083f507ee 0x6cc91586e91d4a) (w 0x1d1418c83cb0e1a 0x120e3748cd30902 0xd4619183510d55 0xdfe1ff837f12c5))) (q (q (w 0x95c0b3c05702cd 0xfdc1a986ab851a 0x6cc394837f223e 0x120418c818f0e1a) (w 0x63e3a28351022a 0x3c0f9801d0529 0x1aac397401d8e3a 0xffc88f8353003a)) (q (w 0x6cc0c7870512c6 0x55c08a87450e1a 0x120c24083190796 0x137426d82be803b) (w 0x63e2c885570942 0x16b426b84b70941 0x329215fc18f0aae 0xafc7d343198822)))) (q (q (q (w 0x32c1118357031e 0x741fa83f91756 0x1d1438688f3013e 0x1ba440c852f0902) (w 0x32e8638738803b 0x21020c7c4db0d69 0x2064003886b003a 0xafe0d08818803b)) (q (w 0x10821a8c5790eb1 0x13d42298d3f1f3e 0x2064297889086ff 0x3f4c52943cb857e) (w 0xfd642f886d0a6e 0xfd2241cfd310a5 0x15e400e88190796 0x439478b88608797))) (q (q (w 0x21b43a2801d0796 0x14d431e8a1287eb 0x104460683810e5e 0x223c44a889b0d57) (w 0x439440c874507ea 0x209a1e5c01d0796 0x1d660b483f59f52 0x4a243044891933e)) (q (w 0x55444848f38b7e 0xc470f8561022a 0x3034199840903ae 0x23cc31c92170c7a) (w 0xe041cc83a1014e 0x136426b809d226e 0x37842d984e309f6 0x27c6eb86e90e8a))))))) (q (q (q (q (q (q (w 0x741e588790a5e 0x27615f849b1032 0x4543698cb91121 0x13e426b85590aae) (w 0x2e9c4b9409f89c6 0x3a7a053c85716fe 0x21540538657255e 0x2252053c745108a)) (q (w 0x22460b78a8d13e2 0x6cc3a2809f014e 0x2d8a04fc1d30396 0x21344128857174e) (w 0x27c93a8891108a 0x1ba404e81b303a6 0xf2c43c82bf1bae 0x75c0c9409d803a))) (q (q (w 0x1cbc1c08333181a 0x1d1404e84a10cc6 0x218440c83cb0902 0x27600e83cb10f2) (w 0x741e5887910c1 0x6d460b8826813f 0xec1af8c250646 0x5bc0b582490412)) (q (w 0x11ba053c2c10682 0x290c0534193878e 0x146419783810806 0x29040ef85330d8a) (w 0x2256521816a814f 0x2ebc4434917822a 0x309488f8c990cca 0x3f2248cc3d10682)))) (q (q (q (w 0x47443384a1098e 0x102436085171232 0x77c29b8533198a 0x29c44a8a4103ae) (w 0x12043a2885f122e 0x16442bc82bf0dd2 0x1c00e83cb013a 0x224204ec09f1032)) (q (w 0x210404e81b303a6 0x164444f409d803a 0x34bc2bc9062813f 0x27c053c4a12416) (w 0x74240874510f2 0x206404e82bf0dd2 0x20e478b882c813f 0x43fc44e43cb991a))) (q (q (w 0x391a43cc43b08b2 0x21e42ae84890da6 0x45408b875d0f32 0x5a402b805900c2) (w 0x226c19a882b02de 0x164427f90e50796 0x6cc0e9809f014e 0x12041a0874507be)) (q (w 0xafc04e86e9003a 0x1ac7f7401d9032 0x2c946bb84a080b3 0x2742408745003a) (w 0x74440d401d9082 0x1d142d8409d803a 0x29e72a801c813f 0x2cd42088b6311d9))))) (q (q (q (q (w 0x20dc46a84ed00de 0x3624003889911e2 0x1c345fa8c57013a 0xafe00e81d10e8a) (w 0x1d1438686a71801 0x239219ac01d03a2 0x2e6c41a81a716f2 0x1c46988e7112e)) (q (w 0xf2c15f88e08797 0x1d143868bf5066a 0x274053858f18ae 0x363a15fc01d03a2) (w 0x2fd419a82bf0292 0x274053858f0e1a 0x763a2801d03a2 0x276088809b0301))) (q (q (w 0x1822053c7751691 0xafe37285570dae 0x14dc362832f14a5 0x469478d83810a66) (w 0x18e483185570d92 0xf2e36b8556866b 0x22da240c5e1234a 0x2e6c45488e5206e)) (q (w 0xcd4353c8e3112e 0xcd631c802b0902 0x22ba386ca1110bd 0x1044386888f25be) (w 0x218c433886d10de 0x60401084810d4e 0x29c15f8639066a 0x2ca42da84d709b2)))) (q (q (q (w 0x51c09e809d0942 0x48ac7e58d8f022a 0x15e40e8801d0e8a 0x3a04ec5890b22) (w 0xf141a740a7828e 0x74404e85b0866b 0x163c8c88e290e8a 0x1d142d881d10e8a)) (q (w 0x38a48c8409d83a2 0x100489b82ad0612 0x30041cf8ae523fa 0x1d140e8809d2252) (w 0x141c77180a8813b 0x2eac971926d17fa 0x101c20281810742 0x7443a282fd011e))) (q (q (w 0x3d440b98fb0855b 0xc6c9518e4d2526 0xaec3ba826f04d6 0x2743a282e5080a) (w 0x44cc7d5417383a2 0x27415681730a22 0x24e42ad41738e8a 0x12dc088813d0a56)) (q (w 0x5cc2c88fab1cd6 0x74404e87450636 0x5ec6dc89be82e7 0x3c820b9c1d102e6) (w 0xb943ba81731dc6 0x5ce04e81d10e8a 0x7443a28bab16b9 0x1d140c481730942)))))) (q (q (q (q (q (w 0x2e2c31e872882e7 0x249c45a882f117e 0xc261d58559022a 0x229c4568b8b1059) (w 0xc6c00e83df0612 0x101c1608401055a 0x1ca431e8b29013a 0x5cc0e885b509ae)) (q (w 0x10044b183790e8a 0x1d1404e8bab080e 0x1dd412b42ad83a2 0x224790802b05ca) (w 0x51c09e800f055a 0x5cc2da84d70ab2 0x44d43a281d1013a 0x128204ec74503a2))) (q (q (w 0x244442341738312 0x228a184c169055b 0x7418488b7181a 0x1ca41cf83810b1e) (w 0x123c20484390baa 0x39447b581150912 0x35dc2af858f0366 0x3c77084a12416)) (q (w 0x1d140c4809d1916 0x211c66a88528613 0x740b48849108a 0xfe410382570366) (w 0x3cc421183a1073e 0x454021804f0912 0x1d1459284ff013a 0x1b2460f442388b6)))) (q (q (q (w 0x2122353c7270903 0x1cac1c0816f055a 0x2c940d9809d003a 0x122402b84811cca) (w 0x1d142c886a70976 0x3c211845b09fe 0x30cc2af42ad8612 0x1d140b943099aee)) (q (w 0x1c3600481588847 0x1c9e166838d07e1 0x1dd61c683851ef1 0x488a40cc3d1129d) (w 0x1b4c2ad481b871e 0x2a82416c6c91057 0x17d2423c20116b2 0x32d40b680370072))) (q (q (w 0xc940a780fa90f3 0x1b6c2ab488f8a56 0x16747d748918d9e 0x22e400388b6912b) (w 0x227e00388c6913b 0x13b45b148a38346 0x1e9c4098654914f 0x22a63a389788cab)) (q (w 0xca41c0895d0671 0x22be30685e0915b 0x101448bc3231a39 0xe2c1f449199ba6) (w 0x24e63a48978924b 0x75c35f85a90bc9 0x16a61c58333065e 0x18ca4a7ca7912b5))))) (q (q (q (q (w 0x97417f89631e12 0x1b047dd495b84ae 0x340c22641ad835a 0x327413c824492bb) (w 0x1834089496383ba 0x25ae32b8dc88227 0x129a4b6c67112a9 0x1a6486544a78956)) (q (w 0x12bc7d749738c7e 0x250e4a185a492fb 0x25d24c3c6630bc5 0x111c2fb4989899e) (w 0x1464299498d8432 0x35e426e81a8933f 0xf147f449a18ab2 0x140c6ba8ade934b))) (q (q (w 0xe0477749ad8ce6 0x26fe62782dc9367 0x242620586451211 0x27162f98d530be1) (w 0x16d24f2c74b1291 0x1b7c0894a118396 0x12d625a85b08227 0xfc2521c21314cd)) (q (w 0x3192523c2db0376 0x28dc7334a4f878a 0x15fa51bc6f9076a 0x3ee47db4a538b2e) (w 0xdc0b54a5f8e22 0x15e44d385cc94d7 0x2a360a18558934f 0x27d2484c57d1211)))) (q (q (q (w 0x18fc4034a8f8c4a 0x2ae63a586f0954b 0x15523b4c1c50ed1 0x15d42504ad78d7a) (w 0x2b7e2df845f0dba 0xdea588c31d16e1 0x27d2592c7630a4e 0x143c8034b279e2a)) (q (w 0x4142a24b2b8e9a 0x2cfe08383389673 0x176671785d90a89 0x117c1954b43867e) (w 0x2d260e58d768657 0x387a5a7c02f24fd 0x19642ee4b59884e 0x2d665ac8e2496c7))) (q (q (w 0x4140108b85169d 0x2de616b892496cb 0x148c017802b0a89 0x287e50f9120805f) (w 0x33da5bfc4db0ab1 0xec0b64b8780e2 0x47ac6984b8b80ba 0x3560d980d4971f)) (q (w 0x2e56372845f0aad 0x46d25cdcd6f169d 0x17454a4b9f8b1a 0x2e862df8ada952b) (w 0x151a5d1c5271a71 0xa2c05e4bad870e 0xa2e252841e817b 0x2ebe3a3861f0de9)))))))) (q (q (q (q (q (q (w 0x16b25d9c4e52395 0x22ba5dfc4f90e8e 0x116488548af8b7e 0x2ce62148b389783) (w 0x2f0e29381010a85 0x2a2a5e9c39f1cf1 0x9d4199462b8c56 0x3bc0074a8b84ee)) (q (w 0x16ac85c402b8056 0x3a9a5eace030a8a 0x3c24280f50bb2 0x16ac0bd8db90302) (w 0x1522242c54316aa 0x3a9c6dc8db70b56 0x1b6c293800f150a 0x3bd45ea4485890a))) (q (q (w 0x38c2242c48516ca 0x198435c4b658372 0x157609e855c8d73 0x35b25eac42d1c71) (w 0x16d45efc5b109f2 0xe0438a4be1973e 0x18fc7f582c1080e 0x7145f04be38df2)) (q (w 0x109c5474be98e8e 0x2a3e36686cb12a6 0xf7215ec2bd0189 0xe348d643dd86de) (w 0x35fc6358677070a 0x73c7064bed85ae 0x2fee16b901a97eb 0x42a5fecc3f1d89)))) (q (q (q (w 0xeec2814c018012 0x302677785b2980f 0x26b2605c2f1040d 0x1c4a608c5f70412) (w 0x250a609cff70afe 0x19c23e4c1d8332 0x308e18a8546983f 0x402a48bc91707fd)) (q (w 0xf0c6374c3385b2 0xb443504c39877a 0xdee1bd8a18987f 0x28661768bab23f9) (w 0x1b72622c0eb0ab5 0x150c2b78ec501ea 0x16fc3728523188a 0xcae372832a81eb))) (q (q (w 0x3d2622c65922a9 0x1ba42b040f58016 0x137c15e4c4f82aa 0x19c02e8756857b) (w 0x315e3748d9e89bf 0x30e262cc3c512a9 0x1f0c8654c39876a 0x31fe16d8e1898b7)) (q (w 0x2862591c6731645 0x10ec2f847438e86 0x144c36085571433 0x183c15b86049903) (w 0x1a3437284590b7e 0x248c85346898d12 0xcae305832a9907 0x1142646c45108f1))))) (q (q (q (q (w 0x326e23a847d0072 0x972651c28f0151 0x3872605c25f1816 0x53c1ad4ca988ca) (w 0x430a656c6e9064a 0x2ed2181c3030e9a 0x279c7944bb5820a 0x188c35949e79c7e)) (q (w 0x32e62c684a0995f 0x30022e9c27b0ba5 0x40642bb4c01801a 0x9dc1f74cc58a82) (w 0x33362198cb6998f 0x148c70189e71309 0x334615d868c930b 0x33a601484bd0869))) (q (q (w 0x104431f8a131f75 0x33ae0a183d29427 0x33d61b7828324b5 0x27ca67bc52b02b1) (w 0x5ba681c51b0a3a 0x8248ba496792ce 0x9243388fd69a13 0x131268ac2d71cfa)) (q (w 0x42fc6674027804e 0x156c2ac86db0876 0x202c32744c582aa 0x176c482464f8eb6) (w 0x45c08e83ac8bb7 0x45c08e8756875b 0x161424a85809a3f 0x1b9c22e911c8b03)))) (q (q (q (w 0x161670884a088bb 0x7f42ef829114c9 0x278a698c60f0b7e 0x34c48b4452d8a5a) (w 0xd7a4f1c5bf03fa 0x1b9c1178b0f0576 0xdbe1b78990961f 0x3c41b780f716f9)) (q (w 0x26440758b7c81e3 0x3c436e837506f2 0x3c618e85bf0dce 0xa4419e810113c5) (w 0x8bc13881fd0bbe 0x3c4005831d0b7e 0xdbc18e8f0a86df 0xa4419e49e38dce))) (q (q (w 0x9c2698c1fd0bbe 0x18044f18d3116e6 0x16fc37380f106de 0x29bc5b840f1863a) (w 0x3a1b7c20123d2 0x17840168a6f08ba 0xc742df81fd1a62 0x2c1c56d49e381e2)) (q (w 0xc742df86e70466 0x16fc1b780f1001e 0x2d8c250436f863a 0xde436e85251bc6) (w 0x17f4233805106be 0x339c6e28271063a 0x1a04373836f0b7e 0x2d8e1198f028bfb)))))) (q (q (q (q (q (w 0x2d8c673caa1001d 0x17f43028b638466 0x1b9c1b785bf01e2 0x3c1008ce68bfb) (w 0x16fc5b1860099cf 0x2d8e373836f01e2 0x2b6c0288b0f1611 0xc742df8ce70466)) (q (w 0xdbe5b1836f01e2 0xdbc2fe845d1039 0xdbe07885bf16c6 0x17f62df80f119cd) (w 0x207637384652239 0x12841cd86810cd9 0x2a9c218833d0bbe 0x2b6e2df800f005a))) (q (q (w 0x293456d8f030bc1 0x17fc11789e304e2 0x3c418e86e70c0a 0x16fc1b7881d0bfa) (w 0x43dc38f866c95b7 0x14a413886dd045e 0x10c419e84a1149a 0x8042f085df14de)) (q (w 0xc7437389e3001e 0x16fc40e85fd01e2 0xdbc56d845f08b2 0x3c4305887081e3) (w 0xde4331870886df 0x14a45124379893a 0x128421889868bfb 0x32b400747098402)))) (q (q (q (w 0x1b9c2fe87090e3f 0x3c42fd831d0b7e 0x1e6a4c3c45f08ca 0x16b23cdc0f10bf6) (w 0x183425f84b70e9e 0x278e4c380f10c16 0x289610084310bc5 0x3c29589ff0db9)) (q (w 0x16fc37389e3144a 0x261c24e8465063a 0x29414a49e38f36 0x469c53c81fd0cce) (w 0xf3c88f8deb195a 0x1b9c3cd89e3063a 0x178a052c0f10bf6 0x2dc45ff802d1cf2))) (q (q (w 0x1b9c65691a70402 0x17ec305831d0b7e 0xb64c380a501e2 0x2c1c1ad83d102b5) (w 0x29618e86e71d9a 0x1ebc6ec851b0aa9 0x13a427287c10f92 0x4114517801b0516)) (q (w 0x2a12333c2d714a2 0x3b341ad911f01d6 0x213c33388c5014a 0x238421d831d0dce) (w 0x3f1c4e3835a8f37 0x170c44b88d30f36 0x1844307831d0dce 0x1e6e01680f10bf6))))) (q (q (q (w 0xc747e391b9234d 0x214482288d4930f 0x6824f1c0071132 0x23523cdc79b005a) (w 0x27fe44c885114a2 0x1e6c473800711e1 0xb6078860b005a 0x33cc1af80511409)) (q (w 0x1e6e18e820103fa 0x2944bd8b691d99 0x199c42040a5863a 0x14bc21d85c310ce) (w 0x261c1b7802d10be 0x184430786e70bf6 0xec0b5466781e2 0x1e4434e82a30442))) (q (q (w 0xa2c2f187c10c7a 0x411451781d70036 0xb5c038840914ce 0x226442888d513fe) (w 0x179c2e183410cce 0x10ec308860f0b7e 0x1b9c4c3802d0a5e 0x199e1b780f10bf6)) (w 0x107c000801b21d9 0x1ec43d787930f82 0x13ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(9,1139537711398584407),(14,16980123831),(19,4787215711312213236697871265726632),(21,98417364869254),(22,8523427202930069397685),(23,118211795525765),(38,1035941177416278159),(42,609136323133350497794323972231),(44,184664628830322705),(57,88521356869648),(66,139102516093015),(72,905311496300576913),(78,139102650900633),(79,139102986444960),(82,4685766521162992578605157371396248),(83,968358042658816132),(85,3726512548007116849156),(88,55530236583941),(91,9335088446317437706327),(93,16980287575),(94,13221798029),(96,510088726914237362483756187792),(97,510088726582195969156782882950),(101,60480052248614),(106,6493907013966452817953),(112,33852062992223840661471248),(113,1270064574955216919),(120,1044962122512392373),(121,103914654621847),(122,8523427206779434082451),(124,14161494171),(135,1071984270166769830),(137,75264487748623469882228902),(146,495452589698260999),(149,1787976884513071108),(152,2069055869756940962659333069717544),(153,1026935627428962436),(179,75318694191126),(185,140754468585676),(193,1139540462862303411),(195,63475505413779753958277267),(196,17181941979),(197,609131486839204220631032995848),(198,25994598616594405698813977),(199,77380144848943670346965168),(201,67077792981023),(206,4228112409),(207,139102583201876),(208,1753173),(209,9335016377178527531072),(210,62870636590030026458628232),(211,139103724535895),(213,6715078761425551040537),(214,454910296507981865),(262,418877101442629640),(271,1031441424804364421),(280,9076838540037728886919),(288,74357461157846294518292615),(289,1823975993040371728),(305,307043285955912527111264935983),(308,220455974060076),(324,1153042464846127134),(325,11953940565911451246596),(333,3691388975),(336,30239925592079),(338,35737819283488),(342,9335020885730789572740),(350,131402243891334),(351,1071983719337214118),(354,135254360367302),(356,35737282273297),(359,12953329694),(369,33852284393686771224117264),(373,10133643272),(385,1085498367919267985),(388,1153039716000014361),(389,8855301951524279926928),(396,486445391383535689),(397,1139516820744904864),(405,1085494519158989007),(410,30239120154646),(424,14831755315),(426,104465886920854),(430,1107989974220185750),(436,1044949476249731207),(437,1107986125795016852),(439,1040457420286369904),(441,30226281761150422068125702),(444,1130533813967495359),(445,9298267022916855414939),(446,563017031214342189),(447,1044953324943122615),(458,4575067281746565644332),(466,117661972545620),(470,19647369056666439204921348),(472,508942495712141344),(475,191323345494095),(485,135255165690054),(486,106115691282591),(489,869282149525799048),(490,562985691106238489),(492,58035154740059337426911374),(493,139104395952329),(494,860291444891828382),(502,711647910324084761),(506,86871082541081),(522,4058747614811174461495),(524,14905424110857367175174),(528,8560226109437932355718),(529,139102047011009),(530,923348437818286213),(535,50583239622709),(542,9076870067983295496291),(548,8560329629548272869401),(549,35738154827823),(558,8560329705973458854023),(567,67077793103919),(575,864777999537676313),(576,138003139313814),(577,68914379942610169181315096),(578,77682081052344510833696916),(581,8707894651364685815941),(587,8388993063),(588,224306412503116),(595,51132458672198),(598,391843407506776071),(601,1080899648723804201),(602,140751515787424),(608,66800826099900788803485832),(609,3763527634444456624153),(610,74356870862035934537171047),(614,62129655373872),(623,1787969185918369801),(638,8892371093253319286929),(641,68727060881470),(646,8892375589155761168519),(656,1801487135586017298),(662,9076816018189959184531),(670,6715371509694444519473),(675,17531453724441157293981700),(678,106113677320216),(684,14430027926),(686,9076766473646993776787),(687,118211393167510),(692,441403896880578610),(697,968361891083747463),(704,191323345494100),(706,74357830277398995616235721),(713,508963388580765758),(719,4021678471983831351342),(724,8560320682276428455989),(734,213861857525859),(736,9224480048822248685746),(739,4501496501875354517541),(740,454917993894920229),(745,486444289657118765),(747,120410819133600),(748,8597142120531425009812),(749,76167344708617620161200200),(766,9335160511064878801074),(769,1026937826452086931),(771,55531042119757),(780,16711999689),(781,16711999657),(789,1139547611097391305),(804,60453374922304118847774745),(807,37480832969673354212917292),(809,55529699713069),(810,37480722248663321169739820),(815,1153042465517306057),(819,69823915655410327760576577),(820,495452590638030895),(826,463918595073040409),(836,8855513641600037798089),(849,4362559541),(850,7822320286348798533641),(851,77380587570808036982833302),(853,77380587498685013277876277),(855,77380144848956864553672879),(860,77380144830927622167199917),(894,563003834994483255),(900,76473007717344430653874309),(902,6715326495144419672197),(908,563000534513369133),(909,609138438975003871658447847592),(911,968374536339767428),(915,562985690569449504),(920,16980517077),(922,103914653884478),(929,1139543212245393585),(936,213856219611140),(937,14351814601070975533060),(938,216055242866692),(939,218254266122244),(940,86871082475542),(941,213858904293420),(942,222652312633348),(943,3318039),(944,224851335888900),(945,959366236768223379),(946,21762140573662811898560516),(947,3318025),(948,113810125037703),(949,9445818439364506812575),(950,3186967),(952,3252503),(953,136905372541121),(954,4612077873380773568558),(955,3350807),(957,3350811),(961,3318049),(962,3350817),(964,3219749),(965,3252517),(967,4169428067157662908461),(968,3186983),(970,3252519),(971,3285287),(973,609135717674208432355775127711),(974,563000534983155748),(975,216057927548972),(976,217707194990636),(977,139102516682905),(978,222105241501740),(979,224854020571180),(982,18610672678221916912980718385530798089),(983,213861052039244),(984,216060075294796),(985,558497487125069900),(989,3763586205429203845164),(991,1040435979809554582),(993,3252549),(994,8560329629548071542809),(995,3318085),(998,3252551),(999,3285319),(1000,3318087),(1002,222657145061452),(1003,14647120165776485146642),(1004,217709342736460),(1005,218259904036963),(1006,224307217989731),(1007,216060880781411),(1010,3318097),(1011,222108194734179),(1012,1040457421158686884),(1015,3763586205431351590988),(1016,3318109),(1021,3318111),(1022,16979533911),(1024,69521167673649411661299865),(1025,539804728798110070748749037703),(1026,35737685041184),(1027,59380406329385),(1028,1085494517279432839),(1030,959377234770149510),(1032,277331515718200808123054522372),(1034,14462751817976295047214),(1036,7932969247040450322582),(1037,562979093835259945),(1038,8560329705974398378119),(1039,138542827675701),(1040,2213848004917117108228),(1041,2213848004917117394950),(1045,138005219827862),(1046,16846086294),(1054,1080943079768596521),(1059,8560320691626036068485),(1084,3800484196624749502471),(1093,136350046027863),(1095,968374535534575763),(1096,14430027955),(1098,418884249207865420),(1102,117661972742198),(1103,117660629770304),(1105,1139528366354800704),(1106,139102651064503),(1107,614090803484090946724127121425),(1108,16712081591),(1109,86871619854360),(1110,815249399357276221),(1111,1121523316177797284),(1112,508942495712018449),(1134,10804731912),(1145,609138438938101360918879723692),(1155,84122438606985),(1156,563012081533165641),(1157,4612194980716322824228),(1158,905307647540011142),(1159,110511187443849),(1160,4026982453),(1161,463909248217432086),(1162,2028384578034299038793861311807492),(1163,77380144655278989490184371),(1164,42540285934636425535326247629790445728),(1165,67077793439806),(1166,1085493418573504648),(1167,8412530547011919970441),(1168,102265185853589),(1169,67624126308374),(1170,562985691710398512),(1171,34088551882774),(1172,47832447229983),(1173,6174728277),(1174,99516071190662),(1175,8389361724),(1176,87421443301508),(1177,959382182840926341),(1178,959382182841196677),(1179,141303955292224),(1180,136905372475575),(1181,1134995625105424414),(1182,87421443293320),(1183,60480052568134),(1184,990909030104211609),(1185,405371250698453022),(1186,30829748429675369062522886),(1187,689133215487098910),(1188,140754200109225),(1189,8596867351469420511256),(1190,74357498236005668642955430),(1191,869294245563146388),(1192,1040449725517078678),(1193,117112082899145),(1194,8389509182),(1195,118210990121095),(1196,16980582613),(1197,5030607094577097779253734966329480),(1198,212949263467218826628199448582),(1199,135802303979668),(1200,212942311368808125136680042500),(1201,463926289976598566),(1202,3691421732),(1203,247727118711201797),(1204,1819489987679658030),(1205,1139543212379906212),(1206,16040042558),(1207,7382482995),(1208,9445872508951536042172),(1209,6571810230749138735093132105924657),(1210,3320765255823988736044),(1211,17181909207),(1212,17181909175),(1213,117110606307475),(1214,490943492714561614),(1215,136905708085417),(1216,9445818439365111021737),(1217,9445872513898734166197),(1218,136903963369685),(1219,74357387411402396527804569),(1220,3320756245875954925612),(1221,1107989974219931795),(1222,495452588758982663),(1223,62127776047141),(1224,103366375415956),(1225,70126110207819738898407560),(1226,105015844151461),(1227,9445872508950931939516),(1228,74356870952117822689525892),(1229,100617327526020),(1230,855784546259771542),(1231,6174711827),(1232,64985666478546918411731078),(1233,954851641956925504),(1234,463901001746030623),(1235,77380587354569826074599492),(1236,77380587593335931865440464),(1237,116010759012502),(1238,55314481129413839055151174),(1239,140754468602061),(1240,5704810547),(1241,14832607357),(1242,131407076188334),(1243,8892402627796627103920),(1244,981901830849675412),(1245,8254824484),(1246,1294423),(1247,19344953156848290564997136),(1248,118207768879236),(1249,968374537145335958),(1250,98531513046213137300832328),(1251,100615582834820),(1252,8892235973167320187016),(1253,117110136283270),(1254,55529364168745),(1255,35738154885152),(1256,959350843269759108),(1257,117108257235078),(1258,508942496181854240),(1259,8389492796),(1260,15905824828),(1261,68725651284021),(1262,35737819299878),(1263,35737819324454),(1264,8560320698775009566884),(1265,64684910803700450654027812),(1266,136902688121001),(1267,1121514519010648196),(1268,201766424133708),(1269,33854018585810625662386222),(1270,108307264643142),(1271,35737349390367),(1272,900803498021822473),(1273,2292135137996457148764911801876486),(1274,76171182117838041390874820),(1275,139100905971886),(1276,3800421132488084480022),(1277,67074571862063),(1278,2535548814156867580247910194921476),(1279,16949685410072639938180678445359767560),(1280,623994323909329235074650570885),(1281,32989040255012),(1282,824246153117745284),(1283,9298194932881452474438),(1284,100617461989524),(1285,9335097462319832735945),(1286,495452588020785190),(1287,34088551882790),(1288,140751448580255),(1289,563012082606973001),(1290,486444291267928132),(1291,9076662876011016405140),(1292,109408789782626),(1293,8560226109437798129797),(1294,454892702644117542),(1295,9076667379610174193814),(1296,8389492828),(1297,6644473924),(1299,486444289657053225),(1300,8412616123095850721344),(1301,9445602264932790042685),(1302,8855464076159572877366),(1303,360328107062009881),(1304,563017031214440493),(1305,959354691829022854),(1306,508942494772543496),(1307,563012080190849079),(1308,454914145604223049),(1309,130300517498972),(1310,255033179546521786635035754500),(1311,1153027620096827559),(1312,50583239565348),(1313,3800358072196757004313),(1314,454910296508121096),(1315,508942496047505425),(1316,954878033323925636),(1317,968382775697006630),(1318,9076816018191838306482),(1319,30239925461017),(1320,328801260268757017),(1321,1567303803454783564),(1322,33854018585804027250196524),(1323,1108003719926251545),(1324,277332120254906584634660798468),(1325,8412616117598292582454),(1326,563017029805252677),(1327,37783101245999318751961141),(1328,9076653868811292082326),(1329,1085493417767665797),(1330,103366375415972),(1331,328789163828887577),(1332,869287097864478745),(1333,21442154643463),(1334,1031427681043259565),(1335,70126147164364328548991125),(1336,68726725247061),(1337,68726725247027),(1338,8523296573793340145704),(1339,67627213692996),(1340,106115557138606),(1341,125352715100269),(1342,454910296977907782),(1343,954875284611965093),(1344,46733808017444),(1345,103366375415941),(1346,99517749108884),(1347,16712007911),(1348,30238717501465),(1349,3557171245),(1350,118210788843673),(1351,76171514226791410088714441),(1352,3800308532600386084889),(1353,30239120154649),(1354,328793011515498503),(1355,819741999438700567),(1356,30240126844950),(1357,139103053717710),(1358,8117526758668903694468),(1359,391851654179504150),(1360,8560320698775009263749),(1361,47833453846550),(1362,563012082606710825),(1363,108312969494662),(1364,3726571094801937383449),(1365,135254360342551),(1366,68725651243061),(1367,1031445275242299525),(1368,125348352532521),(1369,9224480046622218576019),(1370,131945757810729),(1371,62870046267194771252543621),(1372,16712122561),(1373,968334399936847913),(1374,720663361554112654),(1375,1108003719927292057),(1376,292764215905927199),(1377,135254360367254),(1378,113260906021007),(1379,905316444572688532),(1380,9298023809293577765012),(1381,138551351550127),(1382,8255086660),(1383,120960172220576),(1384,130299712094256),(1385,1044961022799282285),(1386,118211795779732),(1387,67625804152854),(1388,9187302805307445731481),(1390,113260906135695),(1391,4990044760015396988735327860834459),(1392,9445602264933125587089),(1393,9445872513347166314664),(1394,1153060604975915181),(1395,508946894765105169),(1396,136905372795095),(1397,16712081639),(1398,105565935476894),(1399,9445872486958886010904),(1400,963857191877664901),(1401,16711868609),(1402,1135012672032972972),(1403,135254628819142),(1404,118210789040275),(1405,118209782145156),(1406,68726255394893),(1407,900799093062967305),(1408,141303418421312),(1409,60480052568102),(1410,1026924081684324520),(1411,1107994922022486151),(1412,131957435981998),(1413,4095641104608263618604),(1414,56630687752199),(1416,1031424932129702021),(1417,8486452634044358377606),(1418,495452588557656105),(1419,508963387439767593),(1420,91819959591047),(1421,62129320009766),(1422,815249399827603589),(1423,62129319985222),(1424,62129655570480),(1425,62129319755838),(1426,74357276793990548076806291),(1427,76171182117838041390915780),(1428,140753663287456),(1429,132505916678289),(1430,9076870067985173766183),(1431,138549069316183),(1432,87971199107205),(1433,16711999717),(1434,508946894630821896),(1435,508946894631018513),(1436,959382182840967301),(1437,1153027620096696465),(1438,9445818439364976763040),(1439,959370086871089305),(1440,109408319979558),(1441,70427788251393435224154260),(1442,9445602263833748177041),(1443,103366240837765),(1444,1153035317550784671),(1445,9445872513900143747260),(1446,1080990368634101844),(1447,120960574595205),(1448,9076843046387410083975),(1449,1139516820744831124),(1450,959382182505652377),(1451,124807187701924),(1452,574473397090807682966138028164),(1453,968391031027835033),(1454,1153060606586618016),(1455,130303671771268),(1456,8892371100950437871782),(1458,292768063391260689),(1459,1040432131183132807),(1461,9445818439364641202336),(1462,495452589698654246),(1463,864796144500588702),(1464,1031423832416747653),(1465,1108016912255041711),(1466,1107986125795221654),(1467,9335183005420965167254),(1468,4612194960923569856553),(1469,1040435979809603759),(1470,1040435979809628310),(1471,131406069620886),(1472,8560329696077853819015),(1473,454903699236659205),(1474,1157546610537955464),(1475,3800358072196287201305),(1476,9445602261084432236694),(1477,328784215422476295),(1478,56631627399206),(1479,609136625549358428175966994583),(1480,1139540462862303355),(1481,8855301943827497287845),(1482,127008023134415),(1483,959377233696587923),(1484,16711688375),(1485,117111814135941),(1486,1085494517279801480),(1487,1153054010053861536),(1488,8560329707622524969126),(1489,117111143178387),(1490,1121500773102297223),(1491,8855337958878606925848),(1492,139102516822164),(1493,139101174472878),(1494,2535452245765937192140834678652932),(1495,16712081637),(1496,138551150149807),(1497,4575301488171192819785),(1498,959382179619610757),(1499,88255274419400942658322436),(1500,8855301925678172479529),(1501,1085494517279293575),(1502,936859236566106183),(1503,136905372696783),(1504,1085494518219350212),(1505,120960574726291),(1506,9298185943824139460677),(1507,7896021713497137275014),(1508,125355601207437),(1509,1121500773102297238),(1510,140754200363223),(1511,16712007895),(1512,16712081609),(1513,8855504620655411175605),(1514,125908377247892),(1515,959376683940782227),(1516,35738154696735),(1517,959350843269857414),(1518,1085478024403820680),(1519,9445818450361502498976),(1520,140753663336608),(1521,77378373619193386508279909),(1522,508942496181780497),(1523,824246703007793284),(1524,1121528812661891225),(1525,1819522976518250549),(1526,309519165702410366387248021545),(1527,140753663393999),(1528,454896551270432809),(1529,79169199546393),(1530,1153054010523197585),(1531,4612194980714644938793),(1532,77380513806358535904559166),(1533,508942494772486169),(1534,127008022716548),(1535,103366241173637),(1536,98966248267911),(1537,508942496047636512),(1538,3136320334185749331972),(1539,563012082741026847),(1540,1153035864554577980),(1541,574473094121388434720839237764),(1542,46733808074805),(1543,31131979875570177766735876),(1544,55312968442354950076031046),(1545,57823953419935821990947779400650145838),(1546,91812442480676),(1547,106115355779217),(1548,1787959290313760772),(1549,508963389520142377),(1550,3320801285721727180823),(1551,360328106927661061),(1552,495452590638030889),(1553,16624611785777595736539140),(1554,25993897505195122300600324),(1555,37480722248671019093557292),(1556,59929558425677),(1557,745557),(1558,47832917008403),(1559,34088551653395),(1560,906208985126926689974234890300),(1561,508929300431577105),(1562,4501460462632102674469),(1563,17594266624019),(1564,283760315320401964),(1565,3136297815087563980804),(1566,968361341193601156),(1567,508966136889843753),(1568,959367338091946117),(1569,12885418039),(1570,1085494519158907076),(1571,7933059317931674083358),(1572,463924642386993193),(1573,990909030104211589),(1574,62129320009798),(1575,968389381894627487),(1576,118210990497894),(1577,15089684372816524361732),(1578,3726625152843020312601),(1579,118211594346649),(1580,68726859161631),(1581,119989577323913041765015622),(1582,1787951594202193945),(1583,40134926139417),(1584,118210855485512),(1585,1108003720127578137),(1586,279253416822431769),(1587,118210990170247),(1588,563012082741321796),(1589,68727060865084),(1590,9298185950420471021628),(1591,2361457992901419450412),(1592,62127776325680),(1593,68725651243067),(1594,68727060865116),(1595,127008023158991),(1596,8187682863),(1597,77380144848943668265959486),(1598,4132476041012858945552),(1599,62126769299473),(1600,1108003713215946835),(1601,495431697299857430),(1602,633901773564598933445542281278),(1603,277317913642401565425711497232),(1604,127008023134409),(1605,981902929958609095),(1606,807167736395659413863899660294),(1607,22542136057861),(1608,118211795673247),(1609,9298127404178158354486),(1610,463909248888660009),(1611,68726255427661),(1612,56631425687559),(1613,98531217821736868141146180),(1614,59380540940324),(1615,22541666271239),(1616,106115557138556),(1617,112162870763652),(1618,59380540940356),(1619,475422778704764485921533329460),(1620,1040449725516660871),(1621,55531578957860),(1622,118209782268051),(1623,72846562344935913623519401),(1624,307039658735700300257789886542),(1625,1071983720276877513),(1626,56631627014151),(1627,990910129817288852),(1628,121510666346702),(1629,9445818463005349118121),(1630,77380587377135658537844895),(1631,68723839295520),(1632,562985691508899871),(1633,247720521641435143),(1634,75565981279712186098425990),(1635,292768064733552672),(1636,119860794851527),(1637,968378385771700374),(1638,8449599695888791535749),(1639,74356870862035935812698271),(1640,131957436039359),(1641,135254360088726),(1642,55529028624425),(1643,14429634631),(1644,14428987415),(1645,56631426146377),(1646,7382483003),(1647,33853944789827131569438764),(1648,17531121683047830052397081),(1649,9445818460806795624557),(1650,1819489987612450848),(1651,70126147164364877029589126),(1652,116561655931021),(1653,968380033428299912),(1654,9076766473646994022535),(1655,968389382095954055),(1656,6107603012),(1657,105015642783903),(1658,12819341489),(1659,64987548150027427373047942),(1660,1819488887765319724),(1661,116004651442244),(1662,127008023158985),(1663,8560329699926614810760),(1664,8892371093253386739848),(1665,2292127711867563191954186176897030),(1666,132505782591689),(1667,8412674679794329354372),(1668,9076843046387409870887),(1669,9445872508951535780027),(1670,8412562074958963245224),(1671,77380587633869974691815598),(1672,74356870952107377262002322),(1673,14646899459703970086918),(1674,4990044759108074997808507285479432),(1675,109953914503193),(1676,27203708975711765798461486),(1677,67624327634982),(1678,132504104681649),(1679,1787946096174227460),(1680,55531511914569),(1681,8560329699925943435414),(1682,116011094679700),(1683,486444291670548557),(1684,968391031363379333),(1685,8560226111637156855941),(1686,127008023060630),(1687,1108003719927685321),(1688,70126147164347284642439316),(1689,1044949476249747589),(1690,463901000940642329),(1691,70126110207823587592184006),(1693,138555311235258),(1694,508966138433806377),(1696,118211661054084),(1697,968336049204289577),(1698,7895918079571503816727),(1700,5302198340),(1701,563005485335814217),(1702,67076786708530),(1703,292764215905869849),(1706,1139543211641135249),(1707,463904850171019311),(1709,2089231806845254059076751080964100),(1710,56631426162767),(1711,92918531629193),(1712,114912320364612),(1713,7674638256168252850309),(1715,88255311515560969450618884),(1716,55531511914501),(1717,563017030878896181),(1718,121510330745036),(1720,33853944789819433645621292),(1721,62871669684270893737582734),(1723,140751381536928),(1724,62265583384414002768642182),(1725,8080394567646404829328),(1726,16980582646),(1727,563012083211083824),(1728,62871559102898836952203396),(1729,905323041642504345),(1730,905323041642455173),(1731,1139548160853377244),(1732,16980582583),(1733,139102516707476),(1734,9445872513900143747292),(1736,9445872482560639352992),(1737,328798509677707281),(1738,100066162040886),(1739,968374535937269908),(1740,8892375604549394137252),(1741,9076622340863711936647),(1742,130298906689604),(1744,815239503753126021),(1745,40878608940755437874414784485063458950),(1746,139104933036273),(1747,968382783818088601),(1748,136905708314825),(1749,135254359851155),(1750,136903627292819),(1751,720663361822457991),(1752,87421443252359),(1753,508963389319012425),(1754,716156463525970052),(1755,1049447026616762533),(1756,87971199090823),(1759,8412530547011919970436),(1760,7121267470700773630105),(1761,9335178527112722612397),(1762,8892375604550803300525),(1763,1108003719121911891),(1764,1085497268072390820),(1765,1153058410315260133),(1766,1121526065091354820),(1767,100615985488004),(1768,1108003720128938134),(1769,74357424264358147099312296),(1770,140754200355045),(1771,139104932782273),(1773,161084493905996),(1774,120960709206212),(1777,1031444175731146949),(1778,1031445275242807497),(1779,508946894630887441),(1780,66498779297103047728365716),(1782,69520245214845237038596230),(1783,1153060608667197628),(1784,9445818463007429697712),(1785,7010586994713040175239),(1786,968391031162069127),(1787,140753663238304),(1788,391858252256043033),(1789,9224493560170953719986),(1790,35737819299862),(1791,4612194980714980483113),(1792,68726054076466),(1793,120960574963845),(1794,887312492832915590),(1795,66498779337639292866560134),(1796,140752253608089),(1797,140753663393993),(1799,1139543211641143441),(1801,70126147101307335890870441),(1803,8781695141208057897161),(1805,62871669742819887916654734),(1807,70126147096801536703266948),(1808,869282149525799060),(1810,1031441426750709908),(1811,76473450466220498577047728),(1812,140751381201041),(1813,136903627784342),(1814,30240126787609),(1815,117112082899092),(1817,16712007873),(1818,549493036112338997),(1819,549501283858915383),(1821,135254360342663),(1822,118211392774279),(1823,136903627808903),(1824,9076838533990616129671),(1825,9335137996365948010660),(1828,9445872513349582495892),(1829,9335137999112780685444),(1832,16846086279),(1833,140752253886617),(1834,139102986444953),(1835,563012082740944927),(1836,35738154688537),(1837,1031445275242733716),(1838,968373436022988947),(1839,1085493417767805061),(1840,1031441426146295955),(1843,35738154885168),(1844,9445872502353728020686),(1846,7674750867053080682629),(1847,8781695141207319584934),(1848,140751448580249),(1849,35737819324438),(1850,391848905400557593),(1852,1135039063399170237),(1853,135254628819079),(1854,508967236401635369),(1855,1040449724912705683),(1856,68916188124400893555818644),(1857,8892362086054467592393),(1858,1062977070777794597),(1859,3800421132487614603289),(1860,118210788794503),(1861,990910129817165977),(1862,1031445275377049801),(1863,135254628819094),(1864,131407076245681),(1865,1085495067035598984),(1866,252556090025577527100190015492),(1867,1031441426146336915),(1868,905311496300576903),(1869,905324141154082951),(1870,391835709717291015),(1871,1139543212245614780),(1872,7932955736241568268438),(1875,959366238378950809),(1876,108312164221061),(1877,7932924198398115102855),(1878,16712007863),(1879,118211795673241),(1881,136904567234743),(1882,1139548160517439581),(1883,53199193144132843315757192),(1884,905316444572688534),(1885,68177304985648),(1886,1031424932129874068),(1888,7859249834636969386117),(1889,71637415128354257066598598),(1890,127008022642820),(1891,131957436039345),(1892,626466878298031264889001279512),(1894,1040435979809603750),(1895,72241878047169870420320452),(1896,125359158239381),(1897,224307687694414),(1898,3320765255824324354092),(1899,88859848212345678522023942),(1900,10773348929249242054660),(1901,4612235519709502054470),(1902,901253294632539205489865859109),(1903,119859586490514),(1904,14631444681),(1906,65893504545896808691417230),(1907,118210789040281),(1908,1764713253186938012756388855562244),(1909,12684009522),(1910,463918596079820822),(1911,14832083004),(1913,1139528917520392345),(1914,116010624778388),(1916,1139511323186806948),(1917,1031442526463664276),(1919,490936345016475718),(1920,1153027620231053465),(1923,7859218305040390627481),(1926,74357498236005664011919492),(1927,88255274419400942389862404),(1929,8560081978854747472005),(1931,9445872497398072647721),(1934,68726725025845),(1935,563012082606809141),(1936,761196308224704645),(1937,1139543212446818480),(1938,140753662845073),(1939,139102651064468),(1941,55528894382085),(1942,463893304023654407),(1943,136905372393641),(1944,1153060606586691772),(1945,40134926082070),(1946,391853303446970393),(1948,995412079304810661),(1949,47833453633555),(1951,2271751207637107473949635981131780),(1952,33539064520742),(1953,761192459464155268),(1956,47832447000584),(1958,6644531285),(1959,10846928735012546469897),(1960,116560313360519),(1961,508962289807368260),(1962,508962288800735305),(1964,10847144930335655264275),(1965,563017029335531597),(1966,88255274414892394825711620),(1967,968373436425642131),(1968,106113140949128),(1969,309519165997522238921828179974),(1970,62127776063527),(1971,688320656035437137980463185938),(1972,14429773959),(1973,14429528199),(1974,127008022716563),(1976,127008291610825),(1977,60477300727830),(1979,46734747738117),(1980,391854952915779628),(1981,4027015221),(1982,14631444625),(1985,136904567087273),(1986,139104932995287),(1988,30829305680793252013326340),(1989,136902688039081),(1990,62129655119919),(1991,5192893615154893952986959507366057),(1992,46734747705349),(1993,8892402627796626940069),(1994,17531416839961858464342022),(1995,77380587593335931865243849),(1996,495452587550883862),(1997,56628540252207),(1998,1108003719927488659),(1999,14429905043),(2000,55528894382121),(2001,1031441426817859781),(2007,418884249006489676),(2009,7933027803179575722116),(2010,8707908163811694452869),(2011,37782363340203725060235317),(2012,7584186447),(2013,55531042127945),(2014,7674732831760427630725),(2016,105565801316527),(2018,954863736451145863),(2019,1031424932129742981),(2020,27203967239142594794635270),(2022,990909029500002437),(2023,8117526773515532419205),(2024,391847256133115929),(2025,454914145603985449),(2026,4990062091780815668180820811907206),(2028,963883583378350217),(2029,454892702644117512),(2030,959370086870941849),(2031,9076870068535266394247),(2032,869294794445602846),(2033,9076766458802244731033),(2034,4095641109555126394930),(2035,87971199082632),(2036,463904850171043881),(2038,36876037869833034429464607),(2039,139625333820366856),(2040,3320778767723590647824),(2041,136904567349449),(2042,968356390639558694),(2043,37783101318059662709833774),(2044,140754200338633),(2045,463901001410486280),(2046,61026586640406),(2047,74659582035878196790231193),(2048,959372833770766469),(2049,959377234501771397),(2050,959354691828908165),(2052,119687825511375798970826793),(2054,103912238358629),(2055,9335165016312028504233),(2056,549493036447842323),(2057,14647264289761727758386),(2058,10805780544),(2059,968374535937269896),(2061,35737349382169),(2062,97311141625911),(2063,391851654649405465),(2064,139102651064516),(2065,120960709206149),(2066,139102651064453),(2067,292768063861022745),(2068,118209782268054),(2069,17531453764973553806098438),(2072,463918594737496105),(2073,55531914371117),(2074,1842007985816510510),(2075,3800484172986658979881),(2076,31131795439656287464644612),(2077,1031427681043259561),(2079,30225285519868054475153412),(2080,68726725238869),(2081,135802303979684),(2082,328789163828871193),(2084,486445391383273513),(2085,4612194981816908029993),(2086,7084410011351044702356),(2087,55531176370249),(2088,463906499438485545),(2089,563012082741026871),(2092,508963389520404553),(2093,743134073912107033),(2094,34156176249234388490338350),(2095,127008022716569),(2096,508966136688746544),(2098,17531453733450004876681220),(2099,68723436593188),(2101,454910296508039221),(2103,68725584339012),(2104,563005484866117705),(2107,2662693),(2108,454917444138770437),(2110,71637415128336662732808358),(2111,1787959290783539204),(2112,7382507579),(2113,563012083143811134),(2114,88859848225856477404135430),(2115,8389091381),(2116,563017030879060045),(2118,7583948848),(2119,360328106927792153),(2120,283753167957860360),(2121,14646962515047495122948),(2123,508942496182009897),(2124,8389492827),(2125,68726724976693),(2126,309517654139239919536151314476),(2128,30240126918697),(2129,508942496182009901),(2130,563012080190865453),(2131,67077591801911),(2132,558497487125069893),(2134,105007723020320),(2135,37783101318061312782794830),(2136,563017031214809165),(2137,222105711403052),(2138,51132995616845),(2139,136904701305001),(2141,508946893221715985),(2142,127008023158934),(2144,91813382119446),(2147,67627347927078),(2148,4575080794195117850668),(2150,56631426015279),(2151,19647332235249081842548777),(2152,508950742452011053),(2153,47831507476487),(2155,1139531664957341856),(2158,37936372719621),(2159,47834259382294),(2160,68725651497020),(2163,30226281806193013062418436),(2164,68725584339004),(2165,563017030409134125),(2168,12818817134),(2169,9445818464104860745897),(2171,74357830281905344559308966),(2173,68726725025851),(2176,1085495067035615428),(2178,77380144848943670346776751),(2179,490934695480574020),(2181,1085494517279801540),(2182,1819484489450373164),(2183,161085299392611),(2184,1139543212245459120),(2186,100615985504404),(2189,441397847553171506),(2191,106115691372716),(2192,9076667379610442629270),(2193,88520953937936),(2194,1080956279209861169),(2195,62129655373895),(2197,35737685041193),(2198,490917101146767368),(2202,140754468544672),(2204,59847953106111429574983815),(2205,1157564204669861942),(2207,16175022289),(2208,1783487578738401321),(2209,13429788191944442880044),(2210,1783494178157273166),(2211,30240126869509),(2212,77380587593330983257538613),(2213,16712081640),(2214,10805780510),(2215,558495837522116686),(2216,10805780496),(2217,727939572700690847966047551493),(2218,1085497268072390852),(2220,1040432131384615062),(2221,626467786025566774630070681732),(2222,106113676853272),(2225,16712081577),(2226,5903674260050381160580),(2227,1085473625350774944),(2229,8412616117598292688950),(2230,140753394958541),(2231,508966136890007593),(2232,10847144917140509089798),(2233,382846105198592005),(2235,67077793480751),(2237,3800421139085892444185),(2238,508963389319077961),(2239,74659729681894429093699748),(2240,8993669139),(2241,12483657775),(2242,1121522214786998441),(2243,139104932667561),(2244,1153027619291439263),(2245,67074370428967),(2247,139103053758670),(2248,16980353230),(2249,9335119980315754881183),(2250,62129655259183),(2251,40133852315655),(2252,8486186883178939596824),(2253,1044962114592628775),(2254,83017490423861),(2255,382838957232398341),(2256,819723859242311745),(2257,68723839262773),(2258,1112516666678870180),(2259,9076694401208206639236),(2260,1035927981732978822),(2261,17249017920),(2262,37782363340203724858834988),(2263,136905708314793),(2264,158883322904620),(2265,8523220018653901873302),(2267,5192893615759873389646585097928880),(2269,140754200436905),(2270,9445872508950931742894),(2271,88255274473445787856863236),(2272,105563720179776),(2273,596757225156310956348273844374),(2274,4575080794195117850661),(2275,4575080795294830805029),(2278,4169450593402942365729),(2280,136904567169193),(2281,16980582631),(2282,17181909223),(2283,591805161882311353947127013526),(2284,139101174472756),(2285,1031444175261343941),(2286,5192905994554511962466671706652840),(2287,1153058410315161801),(2288,62870636653088118829883534),(2290,9445818460256972906672),(2291,34156249986664490223484972),(2292,8560320698774204096645),(2295,8560329707621518287023),(2296,74357793388417197140197542),(2297,8523265057399156080806),(2299,247613700556333182251805229060),(2303,1085498917339480236),(2307,819711761392771113),(2308,995351048691007561),(2309,140752254001353),(2310,4868293345967529398097962876371080),(2311,824246703410585736),(2312,35736879570961),(2313,19647295310230786880356356),(2314,3320765255824458637356),(2319,20605326119331164229889256190248321065),(2320,14905478154053499658272),(2323,328789163828887559),(2325,16980582615),(2326,7382458423),(2327,17181671457),(2329,1080920542196195369),(2331,77380144830928721678827695),(2332,40134322102289),(2333,40136536694801),(2335,34156249905595844747378692),(2336,508967235126427693),(2338,29140413915141),(2339,292756517445353489),(2340,8855085709464745353248),(2341,5903647236803349586053),(2342,1783455692431409196),(2343,16980582454),(2344,508967237945114662),(2345,109408789782566),(2348,9224362949183414952095),(2351,1736791),(2352,3557064723),(2353,3726535069854014488582),(2355,454896551404675113),(2357,1044947826982289544),(2360,77380587588826833874542796),(2361,103908211154969),(2363,120960171901073),(2368,8560320698775479427205),(2370,8117526774611822297220),(2373,463901001544704022),(2374,463901001746030614),(2376,116011228913830),(2378,3800421122591875735577),(2379,140752253984969),(2380,105015575683230),(2381,77380587593335930254500013),(2382,711652309847171095),(2383,9445872508951536099516),(2386,887268506998317097),(2392,3800484190580187258921),(2399,810731505945059460),(2401,3800421132488487018521),(2402,633898146602645627224366383278),(2403,8781587041620981964935),(2404,35737282355232),(2405,1085469776657350801),(2406,131951999451223),(2408,8855301950424768430248),(2409,65894131933376791251583111),(2410,1044961022799544429),(2411,1040435979809603719),(2414,128108608659528),(2419,8449568166842304110745),(2426,3800421132488285806633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f443e879b0bc5 0x13944ff90990b32 0x29442048a2f09d2 0x230c46388d100e2) (w 0x212c46788930346 0xd04052836f0cce 0x183c2df85e70b86 0x261c21d86110c1a)) (q (w 0x14bc37380f10bf6 0x12fc25040a5805a 0x15be666848b0ade 0xde42f1879b0321) (w 0x3a8456f8575085a 0x3c0a78763164a 0x148c4e586dd0ade 0xb4052846508be))) (q (q (w 0xc742df86e70bf6 0x53c2b0402d81e2 0x2963738523005a 0xcf438e84bf1cf1) (w 0xde666682010916 0xde22b7c6e719d9 0x29400743798212 0x148c36e856f06f2)) (q (w 0x182c18e85bf0dce 0x23ca052c02d01e2 0xe5c53c837996e6 0xc743738991150a) (w 0xde4138456f805a 0xc744bd8a8506ea 0x1b9c5598101005a 0x1b9c12045758b7e)))) (q (q (q (w 0x226451a88f08483 0x447c53c8a6c8b33 0x228c4aa88d08ccf 0x1b761d58671119e) (w 0x166238ec95510e9 0x1c413187950442 0x226446a88f12012 0x1ce437f871d010a)) (q (w 0x131c43989552102 0xaec33386dd19a2 0x179c2e183410756 0x19c4019860b0c22) (w 0x16fc37382330c12 0x183c30680a5005a 0x6dc42e403381e2 0xc7401983568443))) (q (q (w 0x22aa019c6e70466 0x216c4aa83ab0482 0xcc42c8851010a 0x19c405280f10c1a) (w 0xc7401682330c12 0x2d9a019c6e70b7e 0xc7401980a5828a 0x3c0848b108067)) (q (w 0x199a019c5750066 0x182418e92d716e6 0xb42df86e70466 0x2df45ba86668483) (w 0xe741bc42638dce 0x3c5ff839714f2 0x15bc120826301d6 0x906016831d0dce))))) (q (q (q (q (w 0x43c2131c15716cd 0xdec44742bb8ce2 0xc74373886b0a56 0x3a1bcc5bf000e) (w 0xc747e380a5814a 0x3c0ab89e286f7 0xc7419d8b7103ae 0x18441b782d70c1e)) (q (w 0x15be1bc837b01e2 0x3a841048a671081 0xcf41c083e90756 0xd7a2bac2d7063a) (w 0x82402a860919a2 0x92c122800f00ae 0x16fc37381d70402 0xb4078860b063a))) (q (q (w 0x1542ba81a080ab 0xb5c1bc837b0ade 0x4b74078405586de 0x184442f405580aa) (w 0x21a402a80f106f3 0xaec1af40558066 0x213c53382090c12 0xb5c37388d311d6)) (q (w 0x3d8c6158c268577 0xeac34e83e904fa 0x13a4304835f0ce2 0x345401d820909ca) (w 0x1c40b58a67208a 0x210416b831d0dce 0xaee18e82bb10ce 0x217a1afc0fd06f5)))) (q (q (q (w 0x183c2df85c30576 0x18441b78033005a 0xaee02a835f01e2 0x22640db815510ed) (w 0x225c422800702d2 0x55446a436f822a 0x5ac0db807110fe 0x1c420811502d2)) (q (w 0x234c799884e86f7 0xaec08a836f06f6 0x1844307805506be 0x219202ac03301e2) (w 0x3be202ac0550482 0x27dc19b40f1845e 0x1c2407886090d0e 0x17f40ab800f0402))) (q (q (w 0xb418e85bf0dce 0x1c428405580aa 0x68443440f1909e 0x1560198055045f) (w 0xcc02a814f045d 0x1542ac822e80ab 0x2ee2016c02d0066 0x13ec06c4033907a)) (q (w 0x207c43240558166 0xaee2088a148483 0x1a54269856513d5 0x12bc1f48739053a) (w 0xe2c49786f91ad6 0xdbe191899486bf 0x167a1bdc1c50bad 0x1c4c38b856f86c6)))))) (q (q (q (q (q (w 0xe401b8a9e8aeb 0x167e2d088808b33 0x32f22fec1d31c51 0x1b760e5839f0e8a) (w 0x195c8aa8f3912d5 0x30c425789e88e3b 0x159437c892f0e2a 0x255426986f90e2e)) (q (w 0xd2c8b8834c8ec7 0x21167478f7c8f37 0x441a447c6550d35 0x129c3ae8a21081e) (w 0x103e33e8b0b0f4a 0xe341f482790e29 0xc547f286fc9147 0x27e42cb840f0a9e))) (q (q (w 0x1cdc5868443185a 0x28842548efe881f 0x71490744a7894e 0x2de2f380b68a9f) (w 0x3922455c58d252d 0x42442348f38e7a 0x20660aa8818908f 0x333a2aec52b0ab9)) (q (w 0xf3c33349878dd2 0x26460a28eaa8ccf 0x1daa089c5bf0225 0x8ec453476b8e9a) (w 0x35c15780c4914f 0xbfc12c40c581be 0x1d340e88df6855f 0x1804155871a932b)))) (q (q (q (w 0xe044ec49e38d66 0x27a627c84e093b3 0x280a3f7c7ef0d8d 0x27e61c789d704fa) (w 0x1ebc3f586f91825 0xcac7b891da93ff 0x1b844bf4a159782 0x1bec2b28716944b)) (q (w 0x28d688f83568df7 0x153244fc89f1189 0x10ac2f0454d82c2 0xd8c1a54a6d8c1e) (w 0x183c4a6436586ca 0x37ba4a6c6e50b7e 0x29244f14a9f8e82 0x1b942ff820103f2))) (q (q (w 0x182c8aa8dc90b7e 0x292630f8ae893c7 0x16d2559c06502d5 0x11c7d944b5896a) (w 0x2a340e28b3102fe 0x2fb463a4adb8286 0x1c04288e495bf 0x2c3637488bc95d3)) (q (w 0x39442ab84ff08d1 0x1b4c364849b0b5a 0x2c461c583f0961f 0x2de43480b710e9) (w 0x225e4508085112d 0x2c9614f82a70bed 0x2d8e23d828b08f1 0x16d2458c1bb1161))))) (q (q (q (q (w 0x26125b4c4b51992 0x12e469b4bb98b56 0x144c90444b9890e 0x14942c38de49783) (w 0x304e0468f1297db 0x28fa616c1fb04c1 0x1b6c58e4a3f9762 0xd42cc4b1d976a)) (q (w 0x30c67708d328b33 0x161c4a04cbd9ee2 0x8477a4ccd8a4a 0x469a667c107176a) (w 0x334618e810301fa 0x14cc28b85191f91 0x51c74c4ced8a6e 0x270e18e89c29a2b))) (q (q (w 0x301269cc021001d 0x104429b8fbb095e 0x15ec2be8c7c9a7f 0x193481989d69a8f) (w 0x2460e680909aa3 0x31720e6c64b2111 0x2bf423e4d53836a 0x2a8c1a5440d881a)) (q (w 0x2bf65b98dd29547 0x1c4a17dc2fb2595 0x2346954b73a35a 0x387c01089e09a57) (w 0x1b0c62449e18dae 0x126432890409893 0x1be42ba4d599026 0x359662e87d88aeb)))) (q (q (q (w 0x5b412480cf09e1 0x1f84228803d007e 0x13243ec87af0f9a 0x1c462a907114a2) (w 0x3b9a3d7cc970822 0x196c65747e188be 0x30b60468c2c995f 0x35926acc7a71ab1)) (q (w 0x35962cd819b0b46 0x29f47dd843b1b8d 0x2d7e1498b5e94fb 0x84c64a8cd9069d) (w 0xf2c70b4d6f876a 0x47c0db81688797 0x363e02282389aeb 0x3fba6cfc123232d))) (q (q (w 0x6e45f24dbb80da 0x473438a4be58766 0x26fa6dec4e90c8a 0x9e634d869f04f2) (w 0x1326ecc1271ff9 0x3f419c404d89ba 0x2c1468e4ddf8642 0xe7e17f839f0e86)) (q (w 0x21823a1c7411351 0x133c2f849a994f2 0x34762848f8e94f3 0x1ce252ec4ab14b9) (w 0x37861da82131a36 0x21d233ac4430ce9 0x37647cc4deb810a 0x38363ab90089bdf))))))) (q (q (q (q (q (q (w 0x37162df860b1b89 0x1c0418a83bd06d9 0x1b9422c83ca9c23 0x38563a089ae8797) (w 0x3a70bc6cd142d 0x32a40074087810e 0x387631f8a269c33 0x2c7270fc1471951)) (q (w 0xc5c611417582ea 0x308e18e8ea6963b 0x1dce433877310e1 0x36d46d7c07f1b5d) (w 0x428403582e29b6b 0x40dc7a0827f048e 0x84c0f0904924ce 0x8e6159823885c7))) (q (q (w 0x48c711d02b12c9 0x283c94683bd0232 0xf0c6ab4e298426 0x38c64b38c189aaf) (w 0x31ca71cc29b0551 0xa7c8e24c73870e 0x39161a6834b06ca 0x14dc00d85cb1021)) (q (w 0x3602408c96514e2 0x28f26c0ce7f08b2 0xc3c493834d053e 0x391e22b8486947b) (w 0xc9473f852b1001 0x345475c8b31001e 0xc4c80848018292 0x14c02284889a2b)))) (q (q (q (w 0x39368d685329c93 0x30b46958c130cdd 0x7417f862f1be2 0x287a609c5090e9a) (w 0x1ba46658355147e 0xdc46e94a3fa23e 0x47721b8cbb10752 0x12fc33743a9922e)) (q (w 0x2bf418e8370922f 0xfe46f886b50c2a 0x2bf6284874d003a 0x30b630a84591a65) (w 0x127c90582c50b29 0x165634789b50936 0x213a4dac45309c1 0x161c0b4885b14e2))) (q (q (w 0x3a3c2d681150af2 0x18f433089b50942 0xf3c05f85950d6a 0x7440e983f7223e) (w 0x2459e83a90366 0x743a68a110dd2 0x2cf66098509185a 0xfcc14885950d69)) (q (w 0x1d3400e911f079e 0x24621f9c6e90a12 0x1652176c2ed07f2 0x7435a8afd04d6) (w 0x1d3420286e90a12 0xa4448b8e0a87f3 0xfe22cac01d0e9a 0x1ba43a683f305da))))) (q (q (q (q (w 0x298c00f8a0885db 0xa442ca83710402 0x1ba400e83a905da 0x1d346098509185a) (w 0xbb41f98b3c85db 0x8bc176c509185a 0x3a4a1b8c74d1156 0x1524235801f0c2a)) (q (w 0x142425085871f9e 0x442a1d4c4290012 0xfdc6f643f388aa 0x484510888c87ef) (w 0x288447a43f98eb2 0xfe4510885a88ab 0xfdc35a863d08aa 0x72c0e9857915e2))) (q (q (w 0x136c4ca85b51c16 0x7400485090e9a 0x10a41d483f31826 0xfd61fa816c87ef) (w 0x210402b885d0242 0x12240458b4910d6 0x10a41d483f71d82 0xdc411785090e9a)) (q (w 0x3a12045c87105da 0x2dac43042ed8812 0xea68b3886086e3 0xfde284874d0b69) (w 0x209c090805910bd 0xfe63178059859e 0x1156022804306a9 0xffc192835301f5)))) (q (q (q (w 0xa44007907d0322 0x19bc040894f04da 0x109c29c848f1da2 0x479476784db1c16) (w 0xbfc8798cbb246e 0x1d3400e83f914d2 0x74c0e584a10a12 0x210207dc22f07ee)) (q (w 0x14243a685b503a2 0x8ac15740fb81f6 0x19bc135828d0d1e 0xbfc31790f31976) (w 0x2102136c74d003a 0x2fb413685b500b2 0x26542c38b2b093e 0x8bc07d85090e9a))) (q (q (w 0x166045887110d6 0x322a07dce8f0941 0x1ba40a78af91d1e 0x39ec2af84a084db) (w 0x3a157c6e902ae 0x22c02c82af04da 0x198430a92c480b3 0x28fc13582f90d72)) (q (w 0x126c284874d003a 0x22ac11742af95f6 0x1d340458059055e 0x35444ba405990e2) (w 0x16602c88668117 0xcca157cd0f10c1 0xd4e1c789d704fa 0xfe61df83c712e9)))))) (q (q (q (q (q (w 0x16565e18b4f001d 0x1b34293815b06d5 0x19be00f800e82b7 0x21aa35ccae911dd) (w 0x1ef41e447598ffa 0x10b433643c98f3e 0x18342df88af0bbe 0x4b244b48ce48f7b)) (q (w 0x14b629684a0915f 0x280421984bf1b99 0x12fe30685bf2502 0x128248bc73d0311) (w 0xe2c43244318862 0x253e85b88629233 0x28067dd85190eb9 0x12842c885070b6d))) (q (q (w 0x28fe0a98ca88a0f 0x2104242c1070909 0x253c4bc86df0de6 0x46ac3784a6390c6) (w 0x1b7c53188611e3e 0x37fc4a7885e94c7 0x75c485886694d3 0x242e43088691412)) (q (w 0xc7408180fd0149 0xe343d340a59082 0x1864052890a95d3 0x218c5318a6910c2) (w 0x29636f8ab910ca 0x21b2485cb3310d9 0x16ba052cb33014a 0x276a531c155108a)))) (q (q (q (w 0x403419c4a698af2 0x2e644324af1863a 0x2bd46864afd90c6 0x2e945b3815115da) (w 0x6ec6014af5863a 0x56c57880551072 0x2e4c5e4802f1736 0x2b2c50485d9123e)) (q (w 0x3c54181090702 0x1b7c30186f315ea 0x186418e81610e16 0x413c434402f87be) (w 0x156436886b10ce 0x5542ac85fb1385 0x17ee80d888082b7 0x2212541ca1310cd))) (q (q (w 0xb5c2fd8a832036 0xbc02a86f302b6 0x253c052861915fa 0x217c43186df1666) (w 0x37fc432402f929e 0x217c5cc805590da 0x21844a788631666 0x48ac117402f805e)) (q (w 0x230a052c02f10ea 0x56e46488c5035a 0xbc43a89590149 0x2bec70c402f90e2) (w 0x3c11989aa814b 0xe0c5f840a5814a 0x2ec43545fb8622 0x3a524a7c8690177))))) (q (q (q (q (w 0x117c08749ab9716 0x184c7564af18d02 0x2542017c863005e 0x4543cd461395f6) (w 0x26e65ca89b892a3 0x38bc6b64af58b0e 0x2cae1be909c95fb 0x348a59ecaeb10e1)) (q (w 0x39cc4ef81150412 0x2dae09e8ec49693 0x47525c5cc7510e1 0x19e456f4b938e96) (w 0xd3a56fc2d71afe 0x20c258ec34b163a 0xba5f8c8cd166e 0x433a609cb931886))) (q (q (w 0x114423b4c43861e 0x32ee1c58c4288ef 0x21b2672c0a71d89 0x121442f886915be) (w 0x2cf436f86f30de2 0x2ccc30d91d310ea 0x2de444d44859082 0x2ccc24288611e3e)) (q (w 0x304c8e98875167a 0x12165c988650c36 0x339244dc38f1759 0x375c43a4b3d96d6) (w 0x2e4e1da8cba96d7 0x45925c0cb511701 0x2eb60e08db11b42 0x8ba0d6c1ad10d1)))) (q (q (q (w 0xb5c8134c138176 0x49c6a24cbb8766 0xed489283ee99cb 0x138405a82349a1b) (w 0x1be48534d0f821e 0x21f42d088c69a57 0xd042d591d71a56 0x2d3c77a4d338ce2)) (q (w 0x36fa625cc4b0212 0x92a6a2cd070db6 0x23344188aff05b2 0x200e4018d0d1126) (w 0x8d2686c127248d 0x23c26b6c6091596 0x18226d8c8ed18d6 0xed439c86712182))) (q (q (w 0x182609384630df2 0x12cc4648c6b1199 0x128c3ba4dbf90be 0x1ce425088710cf2) (w 0x1be443283b50c12 0x148c6df8dcd90d6 0x21c26dfc6d70a4a 0x1ce42cb859d23ce)) (q (w 0x21ac43283b5070a 0x37345ab8db704e6 0x21926dbc6f90702 0x592259cdb70966) (w 0x12406b8aff08fe 0x32a45dc81150086 0x1d2c6df84b3147e 0x35f443a86f30de2)))))))) (q (q (q (q (q (q (q (w 0xbc242861b15d6 0x128c25e81330dbe 0x150442f8437093a 0x1d2c625800f1b7e) (w 0x2ccc6be86f110ea 0xbc36f8bc315d6 0x1864430861b090a 0x14e429f8b428267)) (q (w 0x17e4963885c82cb 0x219423186090b42 0x279c007886b0942 0x121401786df0212) (w 0x34942a2443790ea 0x16342c38165086e 0xe042c786030b4e 0x2ffa0b2c6df0de6))) (q (q (w 0x38142a284378db6 0x2bd2259c603001e 0x34ac32444bd8a46 0x273c43245f98ce2) (w 0x138405780b908fe 0x38fc2318db10bf2 0x169c2c685870942 0x186c2c7887510be)) (q (w 0x594575802f090a 0x2e65f888c2815f 0x2e605c883d1ccd 0x343c05a92d11685) (w 0x186c017834109ba 0xa405c80df1f7a 0xbc2a284090046 0xa6301800f0212)))) (q (q (q (w 0x358c2598acb25a1 0x180c00781090c36 0x2d47ea40b995d6 0xd0436f80b909ba) (w 0x2e6250861b005e 0xd0436f8d6d086d 0x470221bc6d7005e 0x2b2c1ec847f139e)) (q (w 0x2e421b84dd0966 0x57469980290dae 0x42425084bd1b62 0x217c0b280af001e) (w 0x58401783410c06 0x161c575861b090a 0x21d42d585a70b1a 0x9bc69d40298b1e))) (q (q (w 0x368c190871b1bf6 0xbc1a086df001e 0x200a057c60d0b7e 0x2a490681d708fe) (w 0x121401783070f7a 0x1b7c30685bf16a2 0xc34672834c8173 0x8248eb80b91a62)) (q (w 0x3f7c2318113171e 0x378c5ca80af0462 0x12fc4fa85390a7e 0x16ac01485bf0c1a) (w 0xbc1a086df0b4e 0x161c575861b090a 0x2332014c58f0b1a 0x20e2057c8c918ea))))) (q (q (q (q (w 0x2bc5c588ed1a1a 0xa1405440b989f6 0x2ba054c0dd01ae 0x26f443540afa492) (w 0x16d40d980af0392 0x1214017885f0172 0x375443a8aeb0c36 0x31dc014858f0af2)) (q (w 0x2ae42c685870942 0x218430c81330dbe 0x2752057d25f0053 0x2e61da85b10366) (w 0x15e48c78cfb1729 0x21d439e89170172 0x21c4208802f15be 0x21a4433886b10da))) (q (q (w 0x186405788650c1a 0x2a1c30d885f0052 0x2be37f89428053 0x2bac36f8ab90051) (w 0x2c743238a728053 0x19dc7fb40b98696 0x376647907e81af 0x217a089c94513b9)) (q (w 0xbc187861b1f42 0x17f428340298052 0xa4485402f83a6 0x251414b91f08053) (w 0x14b2099c5e70412 0x1dcc461415d864e 0x8c663a886c82cb 0x2172137c38f0f41)))) (q (q (q (w 0x3e0c43142859c5a 0xc9e829886e860f 0xf664268f8b1091 0x133c4e287cd2289) (w 0x1d2c0e88be2886f 0x123420485cc88c7 0x22ac32f4485812a 0x21d439e858f0312)) (q (w 0x12f639e86f48967 0xf64014905310a9 0x219c31884bd10ea 0x313421d848487b3) (w 0x21b2242c5bb0c7e 0x21d43188485060e 0xc1e43a886720a6 0xc1c242c02910dd))) (q (q (w 0x219c31884bd07b2 0xf664f28864860f 0x21c2183c30710ce 0x156a183c30722c6) (w 0x16ba25ec52b029a 0x12fe28581c914d2 0x21ec25f8a47105d 0x12fe1c590531cb2)) (q (w 0xa425f89111179 0x244445f44bf8716 0x219c183838b097e 0x219c43a8f8b22c6) (w 0x1bb4370822e897f 0x219c31884bf0e7a 0x31321ecc86707b2 0x16ec63a8673086e)))))) (q (q (q (q (q (w 0x1c47688ef11e2 0x28948b1918710ea 0xa41ec8861230a 0x1cf437643d990ce) (w 0xf661ec8868886f 0x21bc25fd05310e1 0x3e2c432802910c6 0x2522270c86713ca)) (q (w 0x12cc43384e10e8e 0x31d21ecc86707b2 0x82458d44b3a35a 0x190c0f38c9c89c3) (w 0x14b63708af68a0f 0x496229cc2871f69 0x127493845298a52 0x18263dc83928bf3))) (q (q (w 0x7f60fe839d066d 0x17e2306cfdd10c1 0x50c710458b8b16 0x186e5ff88608c33) (w 0x36ea324c06702d5 0x114c546465f823e 0x1c6e77085ae8dbf 0xf0c4ff47b997da)) (q (w 0x255491690b10b3a 0xcc23dec6f90b2e 0x172636186c10b92 0x320a401c007112d) (w 0x141470a4839876a 0x225e6f19154907b 0x492a455cbcb10c1 0xc8443041c18382)))) (q (q (q (w 0x19e463c869e8643 0x25261098dee9217 0x384a4e7c27d1641 0x13a423e46118c22) (w 0x3942aa49d594ba 0x1d5c5928d030fde 0x42c46bf847108e6 0x31e4237890b2012)) (q (w 0x17c2ce86f90cf2 0x1f7468a455580d2 0x45bc63787a7144e 0x42c42748673187e) (w 0x40244ff875714ba 0x1be42aa8ff713ae 0x165c034805f0b3a 0xaa615082a88aab))) (q (q (w 0x21820f8c1f110c1 0xcec4304337866e 0xd761ae88608677 0x218219cc33910c1) (w 0xe744304397872e 0x41e0838860873b 0x218219ec33d10c1 0xca4085433f867e)) (q (w 0x44619481108217 0x218207ec0fd10c1 0x40c43041018202 0x42608488608207) (w 0x21820fbc1f710c1 0xc7c430431d863a 0xe6e1cd8860863f 0x21820fcc1f910c1))))) (q (q (q (q (w 0xca410142018402 0x81e19482068407 0x21821d1c3a310c1 0x299443047ef9282) (w 0x279650488609283 0x21824f3cb4710c1 0x2d6c43049f596aa 0x289657288609413)) (q (w 0x2182513ca8510c1 0x27dc4304a479592 0x285e50b886093ef 0x2182532cb7510c1) (w 0x2b844304a6996e2 0x2a165ab886094e7 0x2182543c3291761 0x2a744304ab9960a))) (q (q (w 0x2b265e38860953b 0x218248fc91f10c1 0x180c4304adf9996 0x2b865cb88608c07) (w 0x218249ac93510c1 0x272c4304ae59942 0x2bae5d288609397 0x218257acd8510c1)) (q (w 0x381c4304b05988e 0x2d0e6f488609667 0x21825a3ce0510c1 0x397443049839306) (w 0x2d56779886096a3 0x2182496c92d10c1 0x3a044304b579d4e 0x2dc6694886096b7)))) (q (q (q (w 0x21825bacebd10c1 0x3d7c4304b8b9d16 0x2e5e6d08860971f 0x3d425d2cbd710c1) (w 0x3c1c4304bb18652 0x2f1e62088609773 0x21825e5d04310c1 0xca47e04bd79f8e)) (q (w 0x2dde5bb886097e3 0x21821b5c36b10c1 0x37044304b7d96fa 0x30fe8ac886097ff) (w 0x2182620d04d10c1 0xc6c4304c47a076 0x2d4e5a988608637 0x21824afc95f10c1))) (q (q (w 0x360c4304c4ba2fe 0x320e764886098ef 0x218264ec32922b5 0x2cfc4304ca1a3d2) (w 0x32a68078860967f 0x69a571cae310c1 0x3ffc43041a78652 0x122e24588609997)) (q (w 0x218267dd1bd10c1 0x211c43048ad915a 0x256e4ad8860908f 0x4a3b5c76b10c1) (w 0xca495f40138652 0x2f0e5e188609a07 0x21825e9cbd310c1 0x25ec4304ba39746))))))) (q (q (q (q (q (q (w 0x199e333886092f7 0x218236ec6dd10c1 0x1c244304ce799ce 0x302e1948c0a8e13) (w 0x9a686cd3110c1 0xca460040278652 0x87e10f88609803 0x2182016c02d10c1)) (q (w 0x278c4304ccd999a 0x270e4e1886093c7 0x21824f0c32913c1 0x33444304d0f9dea) (w 0x333e667886099a3 0x2182611cc2310c1 0x5d44304d259c2e 0x16562ca886082eb))) (q (q (w 0x21821cfc39f10c1 0xca45ac4d299bbe 0x2d666e288608653 0x21825d6cbad10c1) (w 0x7f44304d2b9a8a 0x1846308886083fb 0x218620d89b11e55 0x5e00b80151501)) (q (w 0x23a6474802911c9 0x29b24d8c123193d 0x16fc3078c9d0b7e 0x19cc4e247e98fd2) (w 0x45dc5954a6d8b76 0x1be431f8fb92082 0x168c2cd83f89657 0x327664b8b2a87f3)))) (q (q (q (w 0x250a52fca5f0a6d 0x327e37c873909a6 0x34c626584cf08f5 0xcca699cc1902d5) (w 0x30ac4a14d3ba33e 0x358e6158c1c9a8b 0x35b634886eb114d 0x2cb61248b2d08f5)) (q (w 0x41926bfc1d90665 0xef4187834d2142 0x360e0ef81d9141e 0x42641b18c791a31) (w 0x25544eb8fb90d3a 0x8da68cc6f92162 0x5fc1ad8b19049e 0x23a400388ee849f))) (q (q (w 0x6462b881909b0b 0x272c67386d71c49 0x2e8c2438491008e 0x121e1c28ae8808f) (w 0x15c622c8e6d1b01 0x151e2a392270eb9 0x2aba574c1d115e9 0x18fc68c4aaf820a)) (q (w 0x3a673c67315eb 0x3e7c2918cef2046 0x2bde6288af699df 0x11bc2e685a320b9) (w 0xd2c35f86c3062a 0x31461e288f711fe 0x2484079810b1571 0x31442848bdd0b5e))))) (q (q (q (q (w 0x221c2ac8115028e 0x3b46338f6b08b6 0x150c2bb8409198a 0x2bdc3648e030a82) (w 0x148c2b18f71117a 0x240a079ccef1d1a 0x20e44aa88cb055a 0x221c4da83c50ce2)) (q (w 0x3ac0078c670092 0x4547e788bd0a86 0x157c27a8b9508a6 0x12822bbccef0a46) (w 0x148c4a9857701e6 0x15de291895281e7 0x340c2af8cc50941 0x15dc29186c91c06))) (q (q (w 0x2b0c7018d029243 0x272c63385231242 0x2f419b495398ce 0x12435680d91946) (w 0x3dac36785590a1a 0x272c2848e3b08b6 0x382c2d7874d03aa 0x2dc44a985770a12)) (q (w 0x29b205ec5230a82 0x329432087b10f96 0x7562d1859b01b3 0x14360ea8c691119) (w 0x14344428e5711f9 0x11b42a582ad10e2 0x15de33988388a1b 0x21c2356c8c911f2)))) (q (q (q (w 0x3662d1859b01b2 0x36443e85771111 0x11b42a5850d0d5a 0x3c22d8559022a) (w 0x22fc0ea887a81b3 0x102405e80d91176 0x152c5b885411786 0x33bc746852308da)) (q (w 0x56205ec95301e6 0x30044908ac301d6 0x2f66778953017a 0x3a06cce3b001d) (w 0x3f3407f80f392ae 0x2f62918543017a 0xa1643182851081 0xc54286c6f91fd9))) (q (q (w 0x23e649788748d5b 0xa1444883390702 0x3ac2bc8c8b029a 0x161c250855f027a) (w 0x2f42c7858d04da 0x23dc63a88fe850b 0x31a446049219206 0x19ba4a9c8bb117e)) (q (w 0x3894337c4891ed6 0x19ba4abc523084e 0x3164442453f8a7e 0x18fc438466f91fa) (w 0x7544824a6d994a 0x254c3378a6d111a 0x10244ab846d0a96 0x19c449085230a8a)))))) (q (q (q (q (q (w 0x3c6338049136a 0x255c29f85450852 0x157c5ca8d2f0dd2 0x148c2508ee11916) (w 0x16342c3858f0af2 0x25b20eac285017a 0x12444389b5078a 0x1514214800f18ce)) (q (w 0x163c48188bd0a7e 0x7542848285017a 0x1ba42298b950abe 0x21da214c5231a5e) (w 0x21de4aa83c51842 0x19bc43b8c211141 0x5640218bdd10c6 0x3a0c14280bd0b1e))) (q (q (w 0x1ba4229855f03aa 0x10e21485231a5e 0x148c29f8933001d 0x10c633815988a6) (w 0x7542848285017a 0x27a402481588087 0xa1405e80430ce2 0x754229855f0a12)) (q (w 0x10c71e81588087 0x7542848285017a 0x2f42c3858d0942 0x16242c88c8a8087) (w 0x1d745c186508093 0x1d6c3d290991016 0x86418a84a71616 0x19f41a7834b0bde)))) (q (q (q (w 0x284205ecc2f12aa 0x1f120acc5090e9a 0x31241a441d58e6e 0x40947259020850b) (w 0x68a214c043153e 0x152c042889d003a 0x223464988f48a7f 0x32440d1466f91d6)) (q (w 0x68e00e88c510fa 0x22cc2c781cb013d 0x19bc0d188b710f6 0x27c29f8874813f) (w 0x1d147f08d90813f 0xd620d1c875003a 0x1ba40aa855b0db6 0x68c43e88b3113e))) (q (q (w 0xf1c1e1809f0a5e 0x27e1d582970772 0xcea0d1c6891965 0x17bc525453f9122) (w 0x73c5cb48778876 0x2486367833a9143 0x20465388c291021 0xd32142c2130509)) (q (w 0x44b21a6c211025a 0x135c2da493383b2 0x255e2d18a5492a7 0x1c5c6b584af0ca1) (w 0x16c12546518716 0x26d649086f092db 0x8241ad8d6b0639 0x18fc33986f91606))))) (q (q (q (q (w 0x29b62bc922e9497 0x26d64da86cd0bb1 0x602538c5271a0d 0x46ea54fcfe717b6) (w 0xa9c5074ab98e92 0xb1c34f82a78546 0x2e0e392866c95ef 0x1daa5cbcc051f75)) (q (w 0xa4c018476b8396 0x21aa018c1ff0bc6 0x276c40141ff810a 0x2c7a149c8991126) (w 0xcb42ed89030d86 0x19b42f181d70f3a 0xcb629785c3010a 0xee4254878f0ca9))) (q (q (w 0x39f484086c31642 0x17c416b9097125e 0x23bc47888c70ce6 0x902196c5c3065a) (w 0x15e4196886b010a 0x11b443985790526 0x396c24d843b0c42 0x274c00786d70062)) (q (w 0x1244312860f08ae 0x243c97384270912 0x3c80185231d2e 0x3a5c487848908ae) (w 0x2e0c19e4241884e 0xc412082010916 0x115c4e9800f1cb6 0x122436b86db0936)))) (q (q (q (w 0x3a5c48784910c42 0x41c0be4031884e 0x148c018846b00a2 0x109c24484910c1e) (w 0x5f2120ce97121e 0x148c23580510a76 0x109c24484910c1e 0xa4e74b8031121e)) (q (w 0x22fa196cb0708d5 0x6cc48883f10a7a 0x14440f832d02fe 0x4bc54c432d88d6) (w 0x217c4a3812f8426 0xd6c431886b10de 0xcb429186db0d9a 0x90414980270cc6))) (q (q (w 0x12842358e4900a2 0x1224310860f0062 0x1b3421392e70922 0x148c29286d70db6) (w 0x14947708e97121e 0x163477092d2804f 0x1fc6f2842717da 0x9c59c8e97001e)) (q (w 0x18842139100804f 0x1fe4b288628063 0x16ac0d4847f02dd 0x136c35b874d0353) (w 0x1284049825109ba 0x42c681820301da 0x17747128021051a 0x109c36586cd234a))))))))) (q (q (q (q (q (q (q (q (w 0x2fb42848621004e 0x90648e80570b1a 0x25a128c74d1a39 0x27840e98e25003e) (w 0x9c21382510b6a 0x1d3448e85090c42 0xa4e2df858484a3 0x80c126835b00fd)) (q (w 0x16d203fc1d71f26 0x24c0d4820391ba 0x1ada0d4c0570a12 0x36a126c5b501a6) (w 0x25c12686a90b56 0x1fc2f28b5f0352 0x398407680eb01de 0x14247678027001e))) (q (q (w 0x137412884270c42 0x1634120829308d6 0xc6018891d17da 0x23400f89e11c49) (w 0x16a4425407f884e 0x128442d83f304a2 0x2fb42c6807f0062 0x9c213858f123a)) (q (w 0x2472018c0430c42 0x2460083290102 0xc631080270062 0x1b5c29392810215) (w 0x109c01885410a92 0x391a018c621004e 0x3a03fc4a109ee 0x3b621380311746)))) (q (q (q (w 0x1fe03f850106d1 0x3be65086d71269 0x3bc213807f01d9 0x22e2018c6210062) (w 0xc203fca9719ca 0x49c4a4403197da 0x1c8c35789f681db 0x42e57d8ade81df)) (q (w 0x3bec5b88101001d 0x8fc81c83308353 0x9367fb8d188483 0xfa2128c03f1f29) (w 0xa4e169869d04fe 0xca64ba91ad21c1 0x280a196c9d70c8e 0x27ac4aa436984ea))) (q (q (w 0x2a021f9c5a3078a 0x17742ef840903ae 0x11ae3e58c9a88af 0x1b842968e7b08d1) (w 0x242c7b290c688d3 0x331c1f5447f8ce6 0x16b45878cc88917 0x131227bc6d30aae)) (q (w 0x168c24c44c58dd2 0x1f2c4e245018b36 0x337439c879f0d76 0x31e414c90c68a4b) (w 0xa424f84688533 0x145c2058dda88d3 0x14cc29b801b03da 0xec493449f9482))))) (q (q (q (q (w 0x19cc640452d941e 0x189437084368a77 0x46547dc84b2886f 0x1be429eca3121f6) (w 0x29122a4c63f0a83 0x1ec423545858876 0x1aec6ce872c88d7 0x9fc2e9458d8dee)) (q (w 0x11f42648a448b53 0x33b426384a08993 0x16ae2bc85910b12 0xcba2e9c591132d) (w 0xc3c08f89651c8a 0x178e3d1822e8bb7 0x21547f483c515dd 0xa41ec885f15c6))) (q (q (w 0x2144078808510b2 0x3c623687450bc6 0x1ca436486d30aad 0x3c404e88408aaf) (w 0x1d1427f89ae81e3 0x19ac94c83fe89ff 0x122404b862f04aa 0x17f41568439001a)) (q (w 0x1d1490587251422 0x108c27a84531d86 0x2c38642558086 0x18a40b3848e87ff) (w 0x12242ea848e82cf 0x9540068167012e 0x4540d983ff055a 0x157c6bb85fd1422)))) (q (q (q (w 0x13fc211845309ea 0x3c40b087450682 0xe0448891d8812f 0x1d14229855701e3) (w 0x3c43974167812e 0x25c0b384230b22 0x482a04bc22f0e8a 0x3c63a280970b1e)) (q (w 0x16b20b3cbed1cd1 0x163c3a2858b1dc2 0x1d1407881671c16 0x5a204bc0970b1e) (w 0x72c1a0807f0366 0x3c6681855880ff 0x16b426b807f204a 0x1d142c785b11ca6))) (q (q (w 0x150c29180ba80ff 0x3c203fc58f00fe 0x148c2d6854309ae 0x21640428851204a) (w 0x163c729807f12b2 0x274117407f8e8a 0x21a2078c84100fe 0x15b42d2407f80fe)) (q (w 0x367c2d590d682cf 0x1fc187832f0702 0x48e4414407f81e2 0x6cc0e981cb04ab) (w 0x1c2c2ed80f100fe 0x25c43380f107be 0x3c61c0891080ff 0x1d142c8865d0e5e)))))) (q (q (q (q (q (w 0x10442e485cc855b 0x10e62ed887f110a 0x1fc3a282ad02e5 0x12840788f30855b) (w 0x1fc3a290210312 0x2564439808510d6 0x1734331886c88a7 0x14dc2bc872f0c7a)) (q (w 0x1b0448883810e8a 0x1c0c39544f58a6a 0x15e427a84a109ff 0xe0403f87450a6e) (w 0x162427f44f59222 0xe0403f87450942 0x72c2d944ff9222 0x198c25b8e2d110a))) (q (q (w 0x1d1427f85910e5e 0x12de42089110702 0x2d7425085890bf1 0x10e227fc7450396) (w 0x172c27a44398b86 0x12dc2e184ff0872 0x1c2c4b289110702 0x25c156807f07be)) (q (w 0x3c45ae44399082 0x5cc71688810396 0x1fc3a288410872 0x464472a417388a6) (w 0xe9203fc07f02e6 0x68436e8b53020e 0x5ce03f809d03a2 0x253c8128bc301b1)))) (q (q (q (w 0x163c4c186c90da6 0x68603f874510d2 0x1b4c3648b9509ed 0x2a2412a887e874b) (w 0x1cbc8b684a084ab 0xe9403f91d90e8a 0x1d140c4807f1306 0xc848ec8338874b)) (q (w 0x213469088528873 0x156c3648b4b04aa 0x4764295843901d6 0x17f42bc81a100fe) (w 0x16442508b290366 0x25c0b98189074a 0x224419c40eb8e8a 0x3ac086800f08c2))) (q (q (w 0x684297807f23b2 0x6241d285910942 0x256a075c1730e8a 0x26040fb89e70472) (w 0x1adc35a86570c6e 0x15645bf845f073e 0x13e4075800907fe 0x476404b83410942)) (q (w 0x62403f8af302e6 0x3ae1d285910e8a 0x3ac0e58b290941 0xe942c887450312) (w 0x229c208885281d7 0x215c412810d88fa 0x27c40b58239909a 0x135c42f8559022a))))) (q (q (q (q (w 0x72c508831b09c6 0x5cc0d0807f15e6 0x3ac25085fd012e 0x1d141d285910312) (w 0x4541fa823884ab 0x27c427184d70ab2 0x20945d3810c8473 0x4364f8884d10ae)) (q (w 0x4340b6811f10b9 0x8e42da81b313e2 0x6840b9809710be 0x3ac25085fd15e6) (w 0x1d141d285910312 0x36ec413410d84aa 0x8e642e8867023e 0x32a442a853b0a65))) (q (q (w 0x215c69088530c22 0x9540868239109a 0x164407584a10bfa 0x1d140c483a50af2) (w 0x68403f852f23b2 0x9c203fc09702e6 0x25e24d8d73016a 0x217205ac5470f49)) (q (w 0x1fc11740eb878a 0x8ba086c1a10a5e 0x271c692417392b2 0x308c08387ef169e) (w 0xf0c8c58a0e8343 0x323c3ae88ae8473 0xc6e6af885e84ab 0x42c484083b91ef1)))) (q (q (q (w 0x1be451886730a06 0x1f6463e8c5a873f 0xfd63399250874b 0x2dca1e5c6150795) (w 0x311c42f43ffa1f6 0x11861da835e8873 0x1d4a24dcacd214d 0xdc3cd44b78232)) (q (w 0x1e4425b8a9902d6 0x33e227aced90f0e 0x366227bc3c313f2 0x13d2218c4a10862) (w 0x74479044ff861e 0x95679682548a77 0x71e60b81c70809 0x151e086801d1171))) (q (q (w 0x1d609b800300e9 0x3c4e0845b1ba1 0x9c6658ae1126a 0x3d822abc5231772) (w 0x148c0838d07176a 0x2d422abc86b0aae 0x2d1c00783970322 0x41c30c8a091716)) (q (w 0x51c7b5817c8323 0x10cc2ab456d820e 0x21ac504856d0322 0x122668284888323) (w 0xfca130c26110bd 0x275c58e82130c8e 0x217443183c5066a 0x44497857d0af6))))))) (q (q (q (q (q (q (w 0x26a414b838110be 0x186408a886913ce 0x365c0bd818110ea 0x40c29d81d116a6) (w 0x3a0c8c19110d6 0x21ac0c881d1171e 0xfce7b5817e8323 0x3562085c6670215)) (q (w 0x7e442f453b9eb6 0x51c0e883f283f3 0xcea0c8c86b0322 0x2b7a1f9c0fd0642) (w 0x5245324557a23e 0x162e8d7885e8adb 0x36e40bd8ac90671 0xce60e881910a96))) (q (q (w 0x16460c88b3f24bd 0x6022d6d25f0321 0x16441908db91a72 0xce619f83390386) (w 0x2ba40078ae10b59 0x16460e88ac71b72 0x38bc6f184fb1c35 0x33345ab82050a8a)) (q (w 0x167c0c845459142 0x29cc15c8545000e 0x2b2407b89a9182e 0xe740c8854b02be) (w 0x5ec6dc8339072e 0x26a07bcbad03a2 0x7447b08ccf1b72 0x164407b815f845e)))) (q (q (q (w 0x57a07bc1910a96 0x57e2c881910a96 0x2f542d380970941 0x20c03b8d2b153a) (w 0x1c2cf8f61199a 0x3dc1fd815f175a 0xce41cb839d0322 0x3d0a04bc59103a2)) (q (w 0x8bc7b08ba5199e 0x25c2c881910a96 0x110c3398c10812f 0x3c0ba8f6081ef) (w 0x167c04b813b028a 0x64400380970282 0x267448f817682bf 0x26a40e8831d02be))) (q (q (w 0x25c19c839d223e 0x3d8422a859482bf 0x15e42d08bff1102 0x57c5ba89e50e2e) (w 0x1c1ce911f0702 0x21d437c80970322 0x93204bc33923b2 0x140c916859d0786)) (q (w 0x8ba0afc6730b2e 0x152c04b8177820e 0x70c6d740978322 0x93603e885e8323) (w 0xae6187928b10bd 0x21b219cc97910c5 0xa42a2c86f17c6 0x1d2c19c45919ff2))))) (q (q (q (q (w 0xa42a288708673 0x189c8b1874b0a9a 0x451449545459c66 0x21bc15c812b0b3a) (w 0xce42a28f910052 0x1642095c0970a2a 0x1dcc2a688670e96 0x2bcc435412b8256)) (q (w 0x21b2095c12b0573 0x4f46d64545989a 0x221c23188888a9b 0x2dac43544638052) (w 0x21d2095c12b000e 0x4ac4348b6b0176 0x4ae09588688177 0x1b3459c84e11815))) (q (q (w 0x9c04a863112fe 0x9c43680970256 0x167476a44e18256 0x38cc31388848b23) (w 0x1f44a3813f08c6 0xf7c07f8105001e 0x341a03ec12b0176 0x36e4007852723a2)) (q (w 0x4ac0b0915d1e42 0x1f6270869100fa 0x1f603e85a10571 0x45743a580f10801) (w 0xce47f483ab078a 0x1f442f809702c2 0x2ee013886c80fb 0x217a03ec07d0909)))) (q (q (q (w 0x21b2078c30717ee 0x21ac30f88632562 0x2ae44bb86f510be 0x1f43b987491272) (w 0x1f603e8871090a 0x5fa082c25d10bd 0x283a095c14703a2 0x272442f413f8412)) (q (w 0x3a12ec20910e2 0x15444f942b99cfe 0x1f0454c84e50516 0x3ba43a8889b15ee) (w 0xc3c25681df03c2 0x25941c3851b0a3a 0x1f6c70043079222 0xce60f0830f0f42))) (q (q (w 0x40ca1b1c36319b9 0x471486483310d86 0xa5617c829488c7 0x429c17cc4d314a9) (w 0x11ba270c6bf095b 0x12a40574595813e 0x3d9439c901b0b3f 0x3e5414f82cb232a)) (q (w 0x19522d3c4cf007e 0x2b2c6e945ad8952 0x21022eac31d0c36 0x20c41342218442) (w 0x4ec42e81b9001e 0x6cc0bd8db90302 0x2c644e1822e8bb7 0x176c083892d1f8a)))))) (q (q (q (q (q (w 0x1c41a45db8366 0x5dc62045e3906e 0x2b6c18e845507ae 0x1da41ef81b31d36) (w 0x5de2ed854f0bb6 0x176c0bb892d2229 0x5440068ee482ef 0xa048f0454f815a)) (q (w 0x2a4022835b1796 0x2418e854f093a 0x260568cf302a2 0xfd48408e7d0b4d) (w 0x219c33985931646 0x138c287850b10e2 0xa0c14780da8153 0x21bc05680a90012))) (q (q (w 0xeac0d9834117e6 0xc745b38cf304e6 0x21040bb822102a2 0x6cc0a88df302ee) (w 0x2cca004c1770442 0x8dc1178acb1396 0xd741aa8b130dd2 0x248482d8866815b)) (q (w 0x3c4e58b430baa 0x2b40aa814b045e 0xc7411d892f0af2 0x3a056c70b07be) (w 0x5540a5822f178e 0x3c0c383a682a3 0x272c5e38a2712be 0xd7436686e9045e)))) (q (q (q (w 0x257a0a8c31d02a2 0x8dc1178acb1396 0x61e1ae83550dd2 0x143c0d282c10159) (w 0x248448f8bc90702 0x29a430d88710baa 0x8bc007839f1396 0x61c0aa814b10d6)) (q (w 0x54442f831d10de 0x1d8a056c3df0e16 0x75c635824507ca 0x272c30d833b0702) (w 0x52c104822f001e 0x2df4766886d02aa 0x217c05685e7005a 0xf7c18e870b02a2))) (q (q (w 0x2fcc00481770442 0x1ba40aa835c815b 0x88405688750eb2 0x3e7c00740ad82ee) (w 0xc744fb861b0297 0x1ebc1e5886682a3 0xb4436854910e2 0x152c42f82370bce)) (q (w 0x250c8388866830f 0x21b43598c970c5e 0x21c41ff8caf0c7a 0x21bc05485030cfa) (w 0x134c0c38c3f05e6 0x21d437c89550ce2 0x32444e1886902a2 0xeac0ca83410a96))))) (q (q (q (q (w 0x2a6679827307ae 0x8bc3ac89cb148d 0x5440aa80a882a3 0xf7c18e8bf3015a) (w 0x210400481770442 0x5dc42040a982ee 0x37c2878870815b 0x33d428180a1003e)) (q (w 0x2b2c1d58cf31882 0xf7c18e861b0baa 0x299411b40a190de 0x21d20a8c31d06b6) (w 0x281437180290142 0x286371802902a2 0x21c462691af10d9 0x2841ec8f2f0886))) (q (q (w 0x21bc371886b02e6 0x2c6c43840a18052 0x3e0c8b1820910da 0x2840aa89c302a2) (w 0x1b8c0568bf310de 0x2405488730052 0x260bb81b30442 0x41ba050c4950b49)) (q (w 0x420c51040a98812 0x16cc604857907c6 0x1692056c1b309c6 0x409400741519856) (w 0x1d0a0bbc5231c76 0x174a0c3c5090c42 0x21444e41a58e82 0x32640b542819172)))) (q (q (q (w 0x102c3ec8ced09be 0x14dc6158db30a32 0xa12179cf4d0a66 0x34fc18c43d98876) (w 0x1276317885e87ff 0x14a22a4c9cb10d1 0x1ae46c245298e0e 0x164e04b88648a9f)) (q (w 0x49da05bc007016d 0x48ac0b945a78392 0x16ce0188a8e82e7 0x366a2e9c31d1469) (w 0x10c71345d58dc6 0x17e61c588ac8bb7 0xba2fec67d0cd1 0xa7414c402f8312))) (q (q (w 0x35e33c80d68533 0x2920d0c0970341 0x1be44fd40a595f6 0x18be3748a628c23) (w 0x25ca077c72501dd 0x16ec43c46378c8a 0x18b6316885e8cc7 0x217a178c2f110bd)) (q (w 0x7cc42f42f585ea 0x7c60f8885e83e7 0x217a172c2e510bd 0xbfc42f42fd85fa) (w 0x189e313885e85ff 0x217a318c63110bd 0x18a442f46238c46 0x185e30b885e8c53)))))))) (q (q (q (q (q (q (q (w 0x217a30ec61d10bd 0xba442f43018602 0xb9e173885e85d3 0x217a047c08f10bd) (w 0x25442f40938126 0x226044885e812b 0x217a03cc07910bd 0x7dc42f40818102)) (q (w 0x88e111885e83ef 0x217a112c22510bd 0x8b442f4227844e 0x8ae115885e845b) (w 0x217a0fac1f510bd 0x23442f41fb83f6 0x94e129885e811b 0x217a114c22910bd))) (q (q (w 0x95c42f425984b2 0x97e12f885e84af 0x8d212dc25b10bd 0x8ec11b42358476) (w 0x81611d8204846f 0x18ea182c23b0609 0x8ec31c463b8476 0x18d611d86348c73)) (q (w 0x1ef204dc23b0135 0x1a44453423b800e 0x19ae333835c8cd3 0x1abe1c7893313ad) (w 0x97a359c1f90bc1 0x45c26f46b785fe 0x181611586048d93 0x2312366c0950919)))) (q (q (q (w 0x1b7646488c3004e 0x1aca37bc31d167d 0x1b9c30247038c46 0x1c1e316914a8c0b) (w 0xf44386c22b06a9 0x1b0c38885ce8e47 0xf22394c3310666 0x31e4070472b86a6)) (q (w 0xc5415184e081c3 0x429c875834b069e 0xcc2270c6f9076a 0x1c7a396c16b002a) (w 0x22438f47438042 0x1d4e36291f68e3f 0x14d43c7c4ab0839 0x1e762848cfe8f23))) (q (q (w 0x41476681f3223d 0x1e8e65a8a6a83e7 0xffa3d7c6e91fc5 0x5c8b943ff887e) (w 0x1f0625b8e448f7b 0x1af437f85a3229d 0x200e4cf875c8fdf 0x232a41bc67b127d)) (q (w 0x2166014885500fa 0x217e17a82e904e1 0x4d43c3800303d9 0xe0c1c4875f0eb6) (w 0x864197833112d2 0x4d618783490696 0x21e604a849d091d 0x447c23380510f7d))))) (q (q (q (q (w 0x10406d40518c0a 0x17b454c404181be 0x37e36081271bf2 0x15fc16e864520c1) (w 0x1e9c3ad87f30f52 0x3fe07f817a8bdb 0x3fa3dfc0892001 0x115400740ff8276)) (q (w 0x2142a7489397ce 0x153e43a854b0026 0x2f9c44cc24d001d 0x1e7a44dc7bf01fe) (w 0x7ec12c48a7a10e 0x1aec50c8558915b 0x249c39c88af822a 0x4aa46ec673078a))) (q (q (w 0x55c1aa412b849a 0xe24851491d8452 0x24ae047817e923f 0x1082499ce032509) (w 0x16fc34484d91702 0x11643728cb30c1e 0x40e401d8e948843 0x3e84058816b0626)) (q (w 0x1366554807103c2 0xf601c803d02d5 0x1eba344c38b1399 0x3da411b49358456) (w 0x253e3138bce9293 0x1b6c29385d5001d 0x16fc0fd8aa08a4f 0x18c437945d586f2)))) (q (q (q (w 0x11c3658b2692b7 0x257e21386251b52 0x31924b9c43315a9 0x2f3a4b7c3c512de) (w 0x24e601489390c6a 0x251a4bfc24d128d 0x8247fa4981812a 0x6ba4c1c6732052)) (q (w 0x7ca4cbc559009a 0xb9410382710646 0x8ac12f810505e2 0xc8c42f41f38c3a) (w 0x2c8a103c7af04be 0x39fc210499d99ae 0x27262198a08935f 0x484a4f0c2a31289))) (q (q (w 0x40c53449e78252 0x27ce8028be693e3 0x1bc408389b50de9 0x26d631686f48de3) (w 0xcfa4fdc6271d59 0x1762501c10303ee 0x3ab40838c230a4e 0x469c6fa800e8a4f)) (q (w 0x1c7e115871e8bb3 0x180c19081f90675 0xd6415982369433 0xace192814f195a) (w 0x274a293cbd70a4d 0x5ec0bf8a27849a 0x9848d48104948b 0xd6c1b7825e948f)))))) (q (q (q (q (q (w 0xbd4130436f86aa 0x103c20a895494c7 0x7e44f2440f8886 0xed451b8762882b) (w 0x8ac30b825e93cb 0x2a3e00d896494e7 0x22412983f3001d 0x12bc6b84253849a)) (q (w 0x8ac1bc8ba0952f 0xe148d881bc9543 0xdbe1b78104837b 0x2ae61ab8cf504b1) (w 0x2b1e1dc867d12a9 0x256a564c0051041 0x43344c44adf8dc6 0x16ec5858739127e))) (q (q (w 0x79c2e7493f8df2 0x135c0c749898c9a 0x26a411185d2831f 0x7c4130439d873a) (w 0x116112804504e2 0x43da0c7c18f0ac1 0x283226bc617044e 0x3c8c53f45d38426)) (q (w 0x1b4442f85dd1c86 0x195c4b88d8d06ea 0xad405f43758c46 0x3c9471e8a8d057e) (w 0x1ad205fc45f13d2 0xafe347929b060a 0xc16086801d1169 0x2314086801d116d)))) (q (q (q (w 0xe042048c0c8bbb 0x174a4b8c9712292 0xf14142c28510ee 0x21de94f8e428ba7) (w 0x27a632b802d13c5 0x3ca506c6810795 0x74420340f39cbe 0x4fe1d5813e94ff)) (q (w 0x96204cc2250131 0x198435a4045808a 0x269444646618a0a 0x2f7a570c9031182) (w 0x2b8e0e88e71173e 0x226a574c1cb17c1 0x196c6e4489b83a2 0x161c7704aef83ea))) (q (q (w 0x177a2c3c5b50b62 0x3a332c66503ea 0x98257bc24d0112 0x2bda143c287051a) (w 0x7c44a0428d864a 0x4ec07e8a16961f 0x2c663ae92209627 0x55c4e14b1b875a)) (q (w 0xe8c58749c38452 0x2c7e36191be961f 0x11f2599c27721a1 0x14d400a85171766) (w 0x2ce654789650a6e 0x1e1a58ccc2f1631 0x203a59fced90f82 0x15a2407c1ed0f16))))) (q (q (q (q (w 0x19c1d645698ace 0xfc40b7816905a6 0x1942169c1b707d6 0x8644894651901e) (w 0x2cfa10cc447025a 0x203e4b28911061e 0x127a031c0631669 0x1c64408449fa35a)) (q (w 0x38c40b44719861e 0x421c6b88f1c9023 0x2cd628c8e349227 0x16ec331844d1dad) (w 0x298e0f88a62967f 0x14da5a1c4171ea5 0x18f45a3c5e50812 0x2b4e2dc8ad296a7))) (q (q (w 0x14e0828053148d 0x2d5e17e809304c1 0x2594843838f207d 0x1c7c1b74b5d9222) (w 0x16fc40e822b0292 0x10ac15c4b5f86f2 0x8b422c861d0d9a 0x4e457b42b9929a)) (q (w 0x1e4c4a88a7c8d9b 0x3d54602875509ca 0x23f429a8f2b0a32 0x254646f830f178a) (w 0x25442e18b39101d 0x216c48288df1b3e 0x24d618e8934901f 0x29bc25d8e79067d)))) (q (q (q (w 0xde40fc85df0bc2 0xc7c19d49518b7e 0x7e426b8a6f04e2 0x29f630b85bf16b2) (w 0xcfa5b3c31f066d 0x178453784bb17a6 0x16fc1bc81f90bbe 0x1e40a9913896d7)) (q (w 0x1d5a03cc465045a 0xb4a0a9c7951eb2 0x12ec73c422d8716 0x2dc610a922685a7) (w 0xbb619882ed0a6d 0x234442d8d751119 0x2dd615a823696e7 0x139402f844108f5))) (q (q (w 0x110611f896480bf 0x1e843ed8b350ead 0x1c3e48883870e1e 0xa9c16383c10551) (w 0x1e82154c30f0416 0xf064cf875718e6 0xaa41e08cd50e1d 0xc3c40d9147069a)) (q (w 0x249c4f38c428553 0xd3456083b30416 0xeb41f743b3861e 0x6dc4028169191e) (w 0x183c50543ad85ae 0x1334277470f8b7e 0x2cdc6b68a5a899b 0x2a1453744ef916a))))))) (q (q (q (q (q (q (w 0x240c52188de93cf 0x290e18f8a4c9417 0x28bc34f863b2335 0xb642768d6d14ce) (w 0x50c0e042d98dd6 0xc5c28c86c68383 0x11ec2688e7c8c77 0x224a268c07109ca)) (q (w 0x12c5ba48939662 0x449c7d787128097 0x2b060328f48949b 0x212259ac41d0a69) (w 0xd7259bc8b3012e 0x15f46b84b758292 0x21525bec7170e2a 0x232c4438097023e))) (q (q (w 0x2e06187881a96ff 0x9fe38b827f0e25 0x2e0e464809710a5 0x1eb25cfcd330f41) (w 0x25a441047ad80da 0x47408b80670eba 0x2e86402816902de 0x20140b481171635)) (q (w 0x5a40b7811d00ce 0x18a40fd8260822f 0x15c12b411d811a 0x2e9660c8a989637) (w 0x9961328cdf2135 0x262e57d898b001d 0x2e9e29181071c5d 0x24725d6c4731875)))) (q (q (q (w 0x32b457b491d87a2 0x81e30b822b040e 0x2ed64b291c51221 0x1d525dcc1551085) (w 0x3d9c3b78537151e 0x2f0e4cf830f0a5a 0x2064374815519a5 0xa5467485e4978f)) (q (w 0x43220fac65b03ea 0x1e1424c429586c6 0x310c29692128cb7 0xcc25e4d0a1076a) (w 0x2ee25e9c32f238e 0xa7452a4bb98292 0x2f6e1bc85de853b 0x2f3a377c6270ddd))) (q (q (w 0x33cc530462d8c5a 0x26164c2886894c3 0x16fc305865708ad 0x2f7e242887297bb) (w 0x17ec2838c0f1439 0x382c2344be785ae 0x15a42c144698e8e 0xed48ce899c97ef)) (q (w 0xa400682b297ff 0x104c328400d8dc2 0x300660388428ca3 0xf544444c0790ae) (w 0x3c7c44243d590ae 0x162c600838b1cb2 0xbec33043d587aa 0xafc38282710d1e))))) (q (q (q (q (w 0x14140d28d8717e2 0xa45df84a10cba 0x21d215fc9170e7a 0x292455842fba456) (w 0xeac262465d8716 0x3964281867310ba 0x468c431865d10e2 0x2104014886f0716)) (q (w 0x292c43644c585f6 0x414c43181550b16 0x21bc383887107aa 0x1b8401484c505f6) (w 0x6cc5ec914c85f7 0x128440f85050b6e 0x2efc3a38469057e 0x481a15fc3df0af2))) (q (q (w 0x453444943d59b12 0x5241d583bb001a 0x21d443892070a06 0xa443782bf07aa) (w 0x36cc1dd8942857f 0x21b407885bb0a06 0x15ec2be886f10e2 0x253c9158875103e)) (q (w 0x5844c282bf0e0e 0x15e42a5802905f6 0xafe28485ae81e3 0x24aa078c0f110e5) (w 0xb9c75b42fb839e 0xa4824885485cf 0xe3c6bf446990a6 0x18c631886f4898b)))) (q (q (q (w 0x370a32ec01b083d 0xc8c11182711756 0x55440c83550daa 0x8c65b466187a2) (w 0x29840c18287003e 0x8ac11186331756 0x206448e83551316 0x60e37483d102aa)) (q (w 0x1b9472085d5001d 0x197419842878a46 0x3c76388ac8c67 0x2074656860108be) (w 0x1ba42df822b0c0a 0x1a3e2098c1e8cbb 0x169232ec3790cb9 0x43443146d5887e))) (q (q (w 0x38b44314705803a 0x72c42e8979115b 0x15e4420874b0b62 0x2b442f2491790e6) (w 0x124621584910042 0x189424884e30d3d 0x3c448b88648923 0x4ac3df89d0922f)) (q (w 0x24763a68be08257 0x21cc03e80f110c9 0x1f443240f1922e 0xa847b28e38922f) (w 0x19840c142a18786 0x9be1c3826e8307 0xed473981231631 0x148c7ce831a8cc3)))))) (q (q (q (q (w 0x464711431b8dd2 0x2ab41c38f331b3e 0x1b6c0258ea09257 0x3ea025c04d189e) (w 0x14e433649858abe 0x14e6314811d0bca 0x10406d82bd0605 0xf4488f828f0522)) (q (w 0x143c0e98b45080a 0x2a9c74940418e9a 0x1274007808d04c2 0x3c8c64585da851f) (w 0x12e2148c7410312 0x116465e40498092 0x1164115810e857b 0x12e02581ae821f))) (q (q (w 0x50c1e98a270c31 0x5f401582568607 0xae57b830b08ca 0x3a3c0e28ee50095) (w 0x1347cf86e90292 0x1a0405f430b9dce 0x4b40948756817f 0x30bc3518d5a825b)) (q (w 0x55402543d3861e 0x83c14c82488097 0x262e10a85f68d03 0x21924e8d22b10e5) (w 0x31d44644a4ba346 0x162c1184aa793b6 0x45ac45b4ab18dc2 0x3c4558887495a3)))) (q (q (q (w 0x2746438887313a2 0x80a558c9191559 0x1cf40388e7d09c6 0x1c1443284850ce6) (w 0x80e4e8887110e6 0x4a3239ec92b1179 0xc3c3d092451832 0x3e6c40d8fe9077a)) (q (w 0x25e439e8863061e 0x21d455880290e96 0x21cc4e880f10406 0x1cf61d589968407) (w 0x80e43382031081 0x21c240dc1491305 0x21d44a7807d154e 0x21cc07886e11afa))) (q (w 0x51c2ad492b8406 0x206c4594aa7801e 0x2ac682884849037 0x21f40a181c5132d) (w 0x232c7f483ab078a 0x1f401488cb1036 0x1037 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,712789),(4,100609676443681),(6,1121514516997365801),(9,1139537709519003701),(11,46732801024005),(14,16980123831),(19,125908377215129),(20,2040039),(21,179610424022711321011207694980944493571381227534024744),(22,127008962437172),(23,140754468479121),(24,132506520821961),(25,1080969473349263401),(30,4764934151),(32,1085473625350733969),(33,14430150857),(34,70124560519167615516966952),(35,70126147105815334437290036),(36,626467785988650778932023001289),(37,569517405213632626800811302953),(38,126457260597391),(40,38552297673994586739378987887391768616),(41,70126183936238790938525736),(42,8412580057467071143977),(44,106115153920072),(47,508950193501446151),(49,508946894630821893),(57,88521356869648),(58,378437858284409979196753579760189488308230),(60,8523364123394603802664),(62,16711688345),(63,139102650900535),(64,110510113611816),(66,139102516093015),(67,905303799182205062),(68,84121834528808),(69,309515538814257543411032080430),(70,110510113595432),(71,84122371432488),(72,905329638242435217),(73,110510650499112),(74,110511187370024),(75,12953264180),(76,495228912380657396922425835560),(77,7379346223155702169641),(78,139102650900633),(79,68177841610799),(80,1576307153814790174),(82,1040449723704688772),(83,968358042658816132),(84,108310284689493),(85,3726512548007116849156),(86,9445295977820555059233),(87,553990038401679390),(88,55530236583941),(90,1480759518735630159382039777918980),(91,68177841938519),(92,309519165370229344977742381060),(93,117111478493284),(94,2535578530157792087139863077527574),(95,9445818460257509826713),(96,510088726914237362483756187792),(97,510088726582195969156782882950),(98,515045321926098099812703469702),(101,60480052248614),(106,6493907013966452817953),(107,4612194986215491715130),(108,1108003719927185540),(110,1787959291387576345),(111,3800475183379724541977),(112,36876369830154420143587344),(113,1270064574955216919),(117,10603716663),(118,463918594066292761),(119,626470506219318860588716105780),(120,118205553811509),(121,8892362086053661843602),(122,8523427206779434082451),(123,6752071343060437098569),(124,14161494171),(125,1108003719659225238),(126,84122639949876),(127,959367336682528915),(128,117107988783156),(129,84122639835188),(130,1044926384022028328),(131,117108257234996),(132,117107988668468),(133,8449577165794013380660),(134,16980123703),(135,71939646596770362039918632),(136,954845044417790005),(137,2068966729309031234143860690321414),(139,34154847921511150764941337),(142,1031434827398684712),(146,495452589698260999),(149,7933059324528878067752),(150,1787959290716413956),(151,3800421122591875735583),(152,2069055869756940962659333069717544),(153,40878629223165041525382561119007465478),(154,140212952265822135254851976336274465472536),(159,105014568083509),(165,118209782005892),(168,1576307154284560414),(169,119989651124386389173518340),(172,132504641609887),(173,68916594038346598693904425),(174,9076816011044274528403),(175,563012082741207095),(178,1121506265894813760),(179,1576327495316783134),(185,2072825),(186,7859002109165579575348),(187,1139545960085102738),(193,344406966260182120898303607895873081827368),(195,1139543212849668297),(196,17181941979),(197,609131486839204220631032995848),(198,25994598616594405698813977),(199,5192905997880644498999327881298070),(200,905329638645112967),(201,67077792981023),(206,4228112409),(207,139102583201876),(208,990909028292042804),(209,8855477612803018834121),(210,139104395829436),(211,139103723774005),(212,8449577176790337634356),(213,6715078761425551040537),(214,954818651239129129),(222,2535462151099381950183547049541648),(224,7932816108158431928453),(227,9445602264933461123217),(230,563017030409297997),(234,8560329642743888797721),(248,95118829191208),(249,571997214338024133840117080104),(250,4888635187877106481869654819446824),(251,90718635196456),(252,125905154768936),(253,125905155432488),(254,1031430429486719028),(255,139102583955577),(256,125905155432500),(257,8855405539261833740341),(258,1026915284114505769),(259,8892371093251708624936),(262,418877101442629640),(268,463910897484816391),(271,1031441424602669108),(272,86871619674145),(273,100617059360808),(274,96218475716648),(275,127005338427432),(276,100616522227752),(277,127005875298344),(278,37783101155916330551205913),(279,1753300),(280,125352715100252),(282,819750800901324841),(283,1035923583015108649),(284,67073900716079),(285,563012083210969143),(288,31131795408129440671145988),(289,1823975993040371728),(294,84121834545192),(295,4990049712076604849407683971981462),(296,21460573363691889757585447),(297,1049422835011190824),(298,255035295092896613544600215570),(299,792724804889280552),(300,1044931881714614312),(301,8560081975006121230376),(302,7416460387133629464615),(303,1044931881714384936),(304,1044931881580167208),(305,1040449723704950919),(306,309518863434048459936100737077),(308,220455974060076),(310,968386083561070739),(311,1783494176009527342),(316,279807697290302658488111005712),(319,68727664771117),(320,1139528365683712054),(322,968330548894687273),(323,69823915659921622358442024),(324,1153042464846127134),(325,11953940565911451246596),(326,824257148368265256),(327,8892235963819927584808),(328,9335137996365008281776),(329,508967235394977837),(330,4575287961427445661740),(332,6912614447),(333,3691388975),(334,33854018585804027250221100),(336,4169459600601525927983),(338,35737819283488),(339,61026586763311),(340,309519165739267809244168396831),(342,1139543209828343861),(343,77380587633869974691758132),(345,74357424376948135702872105),(348,8523427204579470811176),(349,486444291267928137),(350,1044962121573015685),(351,132505916743840),(354,135254360367302),(356,35737282273297),(359,12953329694),(361,1135039063399112893),(364,4868350293625306349178532969783313),(369,277329702366310821784260517913),(370,106114751782952),(371,52896408282395678191190056),(372,132503030849576),(373,10133643272),(374,71335183677888220447023154),(376,106114751766568),(377,4169428082003217555481),(378,132503030833192),(380,4132570628148563394604),(381,84122707042344),(382,106114751537192),(383,132504104607784),(384,132503030603816),(385,7933059324529280753704),(386,139101644267592),(387,2535581001202573302397006304944169),(388,1153039716000014361),(389,69521167628613414112403497),(396,486445391383535689),(397,7933059319030782959656),(398,12282388532),(399,12550823988),(400,12013690932),(403,1035896641355784247),(404,309510702373046261654355296300),(405,1085494519158989007),(406,309519165112046997085994041390),(410,30239120154646),(411,103366039732276),(412,20771256442958580881072569323023048741),(413,97867541938228),(414,846774597487591476),(415,103365100077108),(422,247725470047789063),(424,14831755315),(425,8389042221),(426,104465886920854),(430,1107989974219931700),(431,563006032876912693),(433,7382474811),(434,33539064520726),(436,270246217769164845),(437,1107986123714625588),(439,74357498019799896817729576),(440,9445818439364641030196),(441,30226281761150422068125702),(442,633901773564567414846831263784),(444,128108608659496),(445,986405430342443161),(446,563017031214342189),(447,1044953324943122615),(458,4575067281746565644332),(459,106115557187636),(461,139100906020916),(462,9076667382909312073768),(463,563012082741207105),(465,139100905906228),(466,2271877490820774509193168880713744),(468,1085473625350602804),(470,4169256923773947600921),(472,508942495712141344),(473,2398324456701556940804),(475,191323345494095),(480,309512818251381413798393987076),(484,19345137664825822487609374),(485,1085498367583903945),(486,106115691282591),(489,2089249140121608737693235998302212),(490,9335173954233459712041),(492,896272954856759337),(493,139104395952329),(494,860291444891828382),(502,711647910324084761),(505,90170222338100),(506,62129319690278),(507,132504641609888),(508,41785670074399),(511,31133566480225695843794948),(518,563005483926495240),(519,4612149937022662271020),(522,1031424929914322984),(524,14905424110857367175174),(528,8855477612803018793106),(529,139102047011009),(530,923348437818286213),(532,1139543211306033340),(535,50583239622709),(536,72846340952475784269037701),(539,1139547610292084937),(540,1031427681042202664),(542,9076870067983295496291),(544,247727119315296265),(548,8560329629548272869401),(549,35738154827823),(553,1139527816665554997),(554,104465886683271),(555,8707908163813706997813),(558,8560329705973458854023),(560,563006032876855349),(561,37480426938620308894425134),(564,75264044670914798226317336),(565,252566972018359216770139103300),(567,67077793103919),(571,6612318096553315727870111797805062),(575,62129319837743),(576,138003139313814),(577,68914379942610169181315096),(578,2039910),(579,1842040971433844782),(580,8892312538760978399368),(581,35738289020960),(584,75264081785093075309019184),(587,8388993063),(588,224306412503116),(589,495442692818870327),(590,132506789158952),(591,20771215885573059106647384723894403112),(595,68724644716614),(598,302091223272010553594334265388),(601,309519165702374333741468598316),(602,17181548704),(603,1751930493294796804),(604,70126110248358183530209478),(606,135254359924883),(607,1080932636958400567),(608,66800826099900788803485832),(609,3763527634444456624153),(610,68723033874473),(612,3726625152293264719880),(614,831929862539041211283751174160),(616,4169319985165457760281),(619,9076883578784056729640),(620,30528070413127668145135641),(623,1787969185918369801),(624,37783064393052364340650006),(631,495231026303565594915571572753),(634,252569993189088508187565563908),(635,1819522973162725429),(638,8892371093253319286929),(639,30831297996714905113403396),(640,27381039135),(641,68727060881470),(643,508963389520125997),(646,37782732234544006310494239),(656,1801487135586017298),(658,272377941655830038214613516332),(659,75264081839173109174968372),(660,990912328974688415),(662,34088551882759),(668,5111761500557608279217540900626472),(669,20771662165439751099645084773223088172),(670,37783433377477285139619905),(671,968382782542872628),(672,4612194984565687361601),(674,125351909711942),(675,139102583791702),(676,81922609545268),(678,136903627317395),(679,5608368711288796930101),(682,309519165185860993329194672137),(683,7932969247040047595572),(684,14430027926),(686,1108003719121936531),(687,118211393167510),(692,53882311630898),(694,9076766458802043297844),(695,4021678473083544305710),(696,8523364150336397279385),(697,968361891083747463),(698,4612100384781706362926),(699,508963387104223254),(704,191323345494100),(706,896271856888782856),(707,140751784190112),(709,136905708314664),(710,9335043396577402855492),(712,3320805788220970688556),(713,10268180532),(714,558513432124334127),(716,47832446869511),(719,4538389981776369532958),(723,120960171892881),(724,55529901105197),(725,1139532207464456198),(726,37480722248666069948809260),(729,9298280545261884973257),(734,213861857525859),(736,9224480048822248685746),(739,4501496501875354517541),(740,55531981676597),(745,968330548424810527),(746,1040457422299242536),(747,120410819133600),(748,74356870965618727242055812),(749,76473450466222147844489392),(750,139102448681024),(753,117661972430864),(758,1393950397992113286391435367804322752152010768),(764,6567730009708702474301),(765,454899300452180009),(766,56631627276335),(769,1026937826451808308),(770,8560329705973257527336),(771,55531042119757),(772,14905527693099577851948),(774,959370085461598260),(776,68723839303727),(777,8523364151435908800644),(779,132506789404712),(780,968380033428299924),(781,103366039478324),(782,128108608430120),(785,132506789388328),(787,136904835899432),(788,128108474212392),(789,1139547611097391305),(790,136905372655656),(791,8117535766968140030097),(792,140754200109096),(793,97926681115943859833446450),(794,8855486620552901754921),(795,802222928558244474498472001585),(796,9150666052579047833641),(797,549493036313665555),(804,40133852315653),(807,37480832969673354212917292),(808,1393962651314441756737212027210701869062357029),(809,55529699713069),(810,37480722248663321169739820),(813,158885470650444),(814,8855477612803018645544),(815,328793011448389649),(816,34154552728569975138361348),(817,463926289104052231),(818,9335097462319832473640),(819,1031430430359216180),(820,9150616447001911697425),(821,9076829514694921470004),(823,9297717506788045537310),(826,463918595274367001),(832,56628003282952),(836,563005483121025065),(839,382849953690755077),(849,4362559541),(850,7822320286348798533641),(851,77380587570808036982833302),(853,77380587498685013277876277),(854,309516142465384498046771232799),(855,562979093499682824),(857,8560320698773867495464),(859,8892375584755567099944),(860,1139537163924217958),(868,14647043574342290169865),(870,716156463525994536),(874,105784809650930487317291038),(878,7084238830028674629696),(879,968387732828315801),(887,1153058410315161640),(888,9445854479157917065268),(891,959370087005102132),(893,8389353532),(894,563003834994483255),(897,8892362092100639424552),(898,2072769),(899,16712081448),(900,76473007717344430653481012),(902,1040435979809374248),(903,1139537714687353033),(908,37783064348007572443684917),(909,120960910434464),(910,76473450461726246140805320),(911,69823399006939383589814312),(913,8523265057397880832040),(915,562985690569449504),(916,563005485000073252),(917,309504354959009894547738443806),(918,238718269719232517),(920,16980517077),(922,103914653884478),(926,69521167628600769728659519),(929,7932924201697455186054),(936,213856219611140),(937,30226281761146573642842116),(938,216055242866692),(939,218254266122244),(940,16980295801),(941,213858904293420),(942,222652312633348),(943,3318039),(944,224851335888900),(945,4612190477665109000252),(946,21762140573662811898560516),(947,3318025),(948,113810125037703),(949,132504104460340),(950,3186967),(952,3252503),(953,136902150586440),(954,4612077873380773568558),(955,3350807),(957,3350811),(961,3318049),(962,3350817),(964,3219749),(965,3252517),(967,11953940570858649591812),(968,97926681156481205154676740),(970,3252519),(971,3285287),(973,88859811125191751070040070),(974,8892375605649576894600),(975,216057927548972),(976,217707194990636),(977,463926289573814279),(978,222105241501740),(979,224854020571180),(982,2271810629665761341916591599796233),(983,968374537145335961),(984,216060075294796),(985,558497487125069900),(988,1031445275242733728),(989,3763586205429203845164),(990,382846105198960645),(991,959372833770741800),(992,7890164364295306433560184872968196),(993,3252549),(994,8560329629548071542809),(995,3318085),(998,3252551),(999,3285319),(1000,3318087),(1002,222657145061452),(1003,14647120165776485146642),(1004,217709342736460),(1005,218259904036963),(1006,224307217989731),(1007,216060880781411),(1008,1040449725315604633),(1010,3318097),(1011,222108194734179),(1012,76473081517822177854128181),(1015,68177976008735),(1016,3318109),(1021,3318111),(1022,16979533911),(1024,968384433085481113),(1025,1824008432324231172),(1026,35737685041184),(1027,59380406329385),(1028,1085494517279432839),(1030,959377234770149510),(1031,23021394106327939531700381530293673336005835792424),(1032,1787959292192882713),(1034,14462751817976295047214),(1036,968380035039117471),(1037,616559126706310405571415023657),(1038,8560329705974398378119),(1039,138542827675701),(1040,2213848004917117108228),(1041,2213848004917117394950),(1045,138005219827862),(1046,16846086294),(1051,56631627472966),(1052,60477502054422),(1054,16980517069),(1058,1108003719860109457),(1059,1044961021926613044),(1068,136896043286552),(1071,132503634845736),(1072,55531041890309),(1083,77380587593332633128894628),(1084,8892267502764704342056),(1093,136350046027863),(1095,2515298598550835377058386100469804),(1096,14430027955),(1097,7010586994712637522066),(1098,418884249207865420),(1099,72846488535441621319852238),(1100,689131016531509288),(1101,959372835784171560),(1102,117661972742198),(1103,117661972824128),(1104,84122371399732),(1105,563017027993190445),(1106,139102651064503),(1107,1769983376590487596),(1108,16712081591),(1109,1121500773102043188),(1110,100059115151385),(1111,968341547232583703),(1112,508942495711961105),(1134,7932608915081540313119),(1140,116556286443604),(1145,1139547610292068500),(1148,16912187452),(1155,84122438606985),(1156,563012081533165641),(1157,67077793251375),(1158,905307647540011142),(1159,110511187443849),(1160,4026982453),(1161,309518863433985402392948359212),(1162,2028384578034299038793861311807492),(1163,16711360576),(1164,105561505374261),(1165,67077793439806),(1166,132505446916256),(1167,508942496181952557),(1168,135800693096500),(1169,67624126308374),(1170,562985691710398512),(1171,34088551882774),(1172,47832447229983),(1173,8855405539259685707816),(1174,84122639843380),(1175,8389361724),(1176,87421443301508),(1177,990909030103982214),(1178,8523364136589279526952),(1179,141303955292224),(1180,75264044954692161681940521),(1181,1134995625105424414),(1182,87421443293320),(1183,37782732347149391365619756),(1184,103366375276596),(1185,405371250698453022),(1186,30829748429675369062522886),(1187,689133215487098910),(1188,1035946123473510441),(1189,8596867351469420511256),(1190,1040457422434017446),(1191,136904567349288),(1192,623994323872435739229776412712),(1193,140751381520544),(1194,8389509182),(1195,33854018585793031328595999),(1196,16980582613),(1197,136905708085288),(1198,212949263467218826628199448582),(1199,76171514195260164309327924),(1200,212942311368808125136680042500),(1201,463926289976598566),(1202,3691421732),(1203,247727118711201797),(1204,1819489987679658030),(1205,1139543212379906212),(1206,216195324518277127),(1207,60476830769177),(1208,77380587593330983256629301),(1209,1031442526463230085),(1210,3320765255823988736044),(1211,17181909207),(1212,17181909175),(1213,117110606028852),(1214,490943492714561614),(1215,5645379300720558538782),(1216,7416280250841894813726),(1217,968374535265853543),(1218,1108003719524982934),(1219,7932955736241568268447),(1220,563005485335617581),(1221,495452588557541383),(1222,495452588758982663),(1223,62127776047141),(1224,968374535937269895),(1225,70126110207819738898407560),(1226,132504641609881),(1227,69521167628617262470258838),(1228,74356870952117822689525892),(1229,100617327526020),(1230,968356390840885310),(1231,6174711827),(1232,64985666478546918411731078),(1233,954851641956925504),(1234,463901001746030623),(1235,77380587354569826074599492),(1236,106115557081140),(1237,138847336004556071919163742092154506379268),(1238,55314481129413839055151174),(1239,8855477612803018793113),(1240,30239321432071),(1241,14832607357),(1242,140754200436776),(1243,8892402627796627103920),(1244,8523377664984375509140),(1245,8254824484),(1246,1294423),(1247,19344953156848290564997136),(1248,118207768879236),(1249,968374534258720808),(1250,98531513046213137300832328),(1251,100615582834820),(1252,8449577176787116400692),(1253,117107988676660),(1254,55529364168745),(1255,508963385963290661),(1256,1080982116122402856),(1257,117108257235078),(1258,4612235519709502054408),(1259,8389492796),(1260,15906349181),(1261,68725651284021),(1262,35737819299878),(1263,35737819324454),(1264,33551454891329966674599942),(1265,4888650045273899197649841059971124),(1266,563006032876896311),(1267,574473397053909695616869638196),(1268,626470506440724837014913581108),(1269,33854018585810625662386222),(1270,108307264643142),(1271,35737349390367),(1272,1031422181471461428),(1273,959367336682528904),(1274,959382182505422900),(1275,139100905914420),(1276,68723168157741),(1277,136904567087144),(1278,2535548814156867580247910194921476),(1279,309519165296541460521439150126),(1280,14942317610001244405764),(1281,846760851511083048),(1282,824246153117745284),(1283,9298194932881452474438),(1284,968391031027605556),(1285,623991300413715605804110127129),(1286,1085494518219399369),(1287,34088551882790),(1288,140751448580255),(1289,563012082606973001),(1290,1085494519158989001),(1291,9076662876008936013876),(1292,7859213776699468972072),(1293,8560226109437798129797),(1294,454892702644117542),(1295,9076667379610174193814),(1296,8389492828),(1297,6644473924),(1298,1153060604707446836),(1299,959350843269783592),(1300,8412616123095850721344),(1301,9445602264932790042685),(1302,8855464076159572877366),(1303,360328107062009881),(1304,563017031214440493),(1305,959354691829022854),(1306,9076667379610442629286),(1307,563012080190849079),(1308,454914145604223049),(1309,130300517498972),(1310,255033179546553311831286497284),(1311,1040449725516734599),(1312,50583239565348),(1313,9076816018191838306356),(1314,959354691829022760),(1315,70126183859667699789512744),(1316,136905372770519),(1317,105561505325109),(1318,309521886228293913816385290311),(1319,30239925461017),(1320,328801260268757017),(1321,1567303803454783564),(1322,33854018585804027250196524),(1323,1108003719926251545),(1324,277332120254906584634660798468),(1325,8412616117598292582454),(1326,68727664648261),(1327,37783101209961175884161077),(1328,9076622338665963839638),(1329,8892375573758436868136),(1330,1107986125392363572),(1331,328789163828887577),(1332,1031422181135917108),(1333,21442154643463),(1334,17180631073),(1335,70126147164364328548991125),(1336,8412674674293281546372),(1337,8892371075659052679208),(1338,8523296573793340145704),(1339,67627213692996),(1340,60480052543567),(1341,125352715100269),(1342,609139345632466079588280598568),(1343,1153027620096835737),(1344,46733808017444),(1345,900788652534964309),(1346,124807187562548),(1347,138551150108725),(1348,30238717501465),(1349,3557171245),(1350,118210788843673),(1351,37936842579973),(1352,3800308532600386084889),(1353,30239120154649),(1354,328793011515498503),(1355,33853944789828779494457388),(1356,30240126844950),(1357,139103053717710),(1358,8117526743274465820724),(1359,959354691828908166),(1360,1040457421293019176),(1361,391851654649405462),(1362,563012082606710825),(1363,9076766473643973820548),(1364,3726571094801937383449),(1365,135254360342551),(1366,68725651243061),(1367,1031445275242340485),(1368,1121432045034577961),(1369,22541666271237),(1370,131945757810729),(1371,62870046267194771252543621),(1372,609136623999638260204197675048),(1373,968334399936847913),(1374,720663361554112654),(1375,1108003719927292057),(1376,391843406902665221),(1377,135254360367254),(1378,113260906021007),(1379,68726389481519),(1380,2213848004917117214724),(1381,138551351550127),(1382,8255086660),(1383,120960172220576),(1384,8412670170695935344694),(1385,1044961018638082147),(1386,118211795779732),(1387,67625804152854),(1388,9187302805307445731481),(1389,968387183005393049),(1390,113260906135695),(1391,136902688038952),(1392,76170812957737546322190377),(1393,1153054010053763225),(1394,106115556671540),(1395,508946894765105169),(1396,1153054010053763231),(1397,1121500773101920308),(1398,105565935476894),(1399,1085494519158644776),(1400,8892375605649576943782),(1401,16711868609),(1402,68727060938853),(1403,84122438541352),(1404,118210789040275),(1405,118209782145156),(1406,995412629731786900),(1407,900799093062967305),(1408,141303418421312),(1409,60480052568102),(1410,7933059301438864654366),(1411,1107994922022486151),(1412,131957435981998),(1413,4095641104608263618604),(1414,1112515566226948150),(1415,1139511322648936488),(1416,562985691106377760),(1417,9076662876009137332276),(1418,495452588557656105),(1419,508963387439767593),(1421,792724804888494089),(1422,2287643987311497232388),(1423,88255274626574772458553348),(1424,62129655570480),(1425,62129319755838),(1426,56629546967087),(1427,76171182117838041390915780),(1428,140753663287456),(1429,4612194980716322848821),(1430,4990062091780815136696132941717512),(1431,138549069316183),(1432,87971199107205),(1433,62127776178221),(1434,97926681120450758465617924),(1435,819690320177823768),(1436,37480869755060266966884357),(1437,1153027620096696465),(1438,127008022667396),(1439,443777057683087131073410541561476171431961),(1440,109408319979558),(1441,508962289807433805),(1443,8707908163809546305621),(1444,70126220901793321844138037),(1445,9445872513900143747260),(1446,1080990368634101844),(1447,120960574595205),(1448,968358592548855860),(1449,8560320664683168890965),(1450,1139528917520162868),(1451,8560194579840212541480),(1452,1085494519158644788),(1453,68916188110876350577016884),(1454,37782621459499023270739972),(1455,74357461333504272507281448),(1456,8892371100950437871782),(1457,97926681115942210632744964),(1458,292768063391260689),(1459,103366643712052),(1460,140752119718048),(1461,594281042772628935630511308840),(1462,495452589698654246),(1463,864796144500588702),(1464,463910897015136263),(1465,9298023791149689307191),(1466,9076766462650870865972),(1467,9335183005420361007156),(1468,4612194960923569856553),(1469,1040435979809603759),(1470,2535603291679657116643798167175212),(1471,69519064258370819819208727),(1472,562980193548214313),(1473,1026875694917255192),(1474,1157546610537955464),(1475,3800358072196287201305),(1476,9445602261084432236694),(1477,990910129816936500),(1478,56631627399206),(1479,968361891083739188),(1480,1139540462862303355),(1481,562985691240636457),(1482,127008023134415),(1483,30528513243084474560856068),(1484,16711688375),(1485,117111814135941),(1486,1085494517279801480),(1487,17531453733450004876558340),(1488,22065294523412635845910553),(1489,117111142899764),(1490,14646962521644497838084),(1491,968391031631585332),(1492,139102516822164),(1494,210474290304396232176787570692),(1495,16712081637),(1496,116558232870965),(1497,4575301488171192819785),(1498,4575080792545649139758),(1499,88255274419400942658322436),(1500,968374535332282392),(1501,1085494517279293575),(1502,936859236566106183),(1504,995411522904301641),(1505,227806962269857431056342564888),(1506,9298185943824139460677),(1507,118210453495967),(1508,2398324456701556834308),(1509,135802303840308),(1510,140754200363223),(1511,16712007895),(1512,16712081609),(1513,4575080795294293966894),(1514,125908377247892),(1515,1031424930250530868),(1516,35738154696735),(1517,8707903660214080274472),(1518,9335137995816191041589),(1519,983142),(1520,140753663336608),(1521,77378373619193386508279909),(1522,508942495712010257),(1523,279805582444886084833369014276),(1524,1121528812661891225),(1525,1819522976518250549),(1526,125908779966665),(1527,140753663393999),(1529,79169199546393),(1530,1153054010523197585),(1531,12839492375537953374258),(1532,77380513806358535904559166),(1533,508942494772486169),(1534,127008022716548),(1535,7932608915082211418165),(1537,508942496047636512),(1538,3136320334185749331972),(1539,72541379032620912450478104),(1540,1153035864554577980),(1542,46733808074805),(1545,2072790),(1546,91812442480676),(1548,1787959290313760772),(1549,508963389520142377),(1550,3320801285721727180823),(1554,25993897505195122300600324),(1555,37480722248671019093557292),(1557,745557),(1558,8892371093253386739845),(1559,34088551653395),(1560,1044954973807886469),(1561,508929300431577105),(1562,4501460462632102674469),(1563,17594266624019),(1564,283760315320401964),(1566,968361341193601156),(1570,1085494519158907076),(1573,74659729681894429093560372),(1577,15089684372816524361732),(1578,3726625152843020312601),(1579,118211594346649),(1582,1787951594202193945),(1583,40134926139417),(1584,118210855485512),(1585,1108003720127578137),(1586,279253416822431769),(1587,118210990170247),(1589,68727060865084),(1590,9298185950420471021628),(1591,2361457992901419450412),(1592,62127776325680),(1593,68725651234869),(1594,68727060865116),(1595,905311496703254580),(1596,8187682863),(1597,77380144848943668265959486),(1598,4132476041012858945552),(1599,62126769299473),(1601,626466878298031200566765748248),(1602,633901773564598933445542281278),(1603,277317913642401565425711497232),(1604,127008023134409),(1605,981902929958609095),(1606,807167736395659413863899660294),(1607,22542136057861),(1608,118211795673247),(1610,463909248888660009),(1611,68726255427661),(1612,56631425687559),(1613,98531217821736868141146180),(1614,563012082606972981),(1615,4612091389677952024606),(1618,59380540940356),(1619,475422778704764485921533329460),(1621,55531578957860),(1622,118209782268051),(1624,307039658735700300257789886542),(1626,56631627014151),(1628,121510666346702),(1629,4169256924873459228697),(1631,68723839295520),(1632,562985691508899871),(1633,247720521641435143),(1638,120410818682932),(1640,9076694401206528942132),(1642,55529028624425),(1644,14428987415),(1645,56631426146377),(1646,7382483003),(1647,33853944789827131569438764),(1648,17531121683047830052397081),(1649,9445818460806795624557),(1651,68727060881509),(1652,116561655931021),(1653,968380033428299912),(1654,414377900197355526),(1656,6107603012),(1657,105015642783903),(1658,12819341489),(1659,64987548150027427373047942),(1661,9445872508950931685428),(1662,127008023158985),(1663,8560329699926614810760),(1664,8892371093253386739848),(1667,8412674679794329354372),(1668,9076843046387409870887),(1669,9445872508951535780027),(1670,70126147164345635039248436),(1671,116009483796532),(1672,74356870952107377262002322),(1673,14646899459703970086918),(1674,549493036447866899),(1675,109953914503193),(1676,68727060938860),(1677,67624327634982),(1679,1787946096174227460),(1680,55531511914569),(1681,8560329699925943435414),(1683,486444291670548557),(1684,103364361871412),(1686,127008023060630),(1687,1108003719927685321),(1688,5302198280),(1690,463901000940642329),(1691,70126110207823587592184006),(1693,46733271146501),(1694,508966138433806377),(1696,118211661054084),(1697,968336049204289577),(1698,387356302433157150),(1699,37783064352511172675223568),(1700,5302198340),(1701,563005485335814217),(1702,67076786708530),(1703,292764215905869849),(1704,68726255534125),(1705,1787951594135035921),(1706,1139543211641135249),(1707,56628540227631),(1709,2089231806845254059076751080964100),(1710,56631426162767),(1712,114912320364612),(1713,3173222829532423397399),(1714,342308209048150041),(1715,88255311515560969450618884),(1716,55531511914501),(1717,563017030878896181),(1719,968330549096013865),(1720,33853944789819433645621292),(1722,35737819144217),(1724,62265583384414002768642182),(1725,8080394567646404829328),(1726,16980582646),(1729,2029380561430840123417),(1733,139102516707476),(1734,9445872513900143747292),(1735,1035927981531652233),(1737,328798509677707281),(1738,100066162040886),(1743,40135865606151),(1746,139104933036273),(1747,968382783818088601),(1749,135254359851155),(1753,508963389319012425),(1754,7416311780993062330500),(1756,87971199090823),(1758,37783433377460240830177313),(1763,1108003719121911891),(1765,1153058410315260133),(1767,100615985488004),(1768,1108003720128938134),(1772,499947391085232153),(1774,120960709206212),(1776,495452588222111785),(1777,1031444175731146949),(1779,508946894630887441),(1781,117106310848599),(1787,140753663238304),(1788,391858252256043033),(1790,35737819299862),(1791,4612194980714980483113),(1793,120960574963845),(1796,140752253608089),(1797,140753663393993),(1798,2292135137996457094706871322853380),(1799,1139543211641143441),(1800,32989308706842),(1806,4612194980715181809705),(1807,1040449725516685447),(1812,463901001746030617),(1813,136903627784342),(1814,30240126787609),(1818,549493036112338997),(1819,549501283858915383),(1821,135254360342663),(1822,118211392774279),(1823,136903627808903),(1825,9335137996365948010660),(1826,37479061866044756433608726),(1828,936859236566360199),(1830,37782068178787746623897644),(1836,35738154688537),(1839,1085493417767805061),(1843,35738154885168),(1847,8781695141207319584934),(1849,35737819324438),(1850,391848905400557593),(1852,1135039063399170237),(1854,508967236401635369),(1855,1040449724912705683),(1859,3800421132487614603289),(1860,118210788794503),(1863,135254628819094),(1864,131407076245681),(1865,1085495067035598984),(1869,905324141154082951),(1870,391835709717291015),(1871,1139543212245614780),(1872,7932955736241568268438),(1876,108312164221061),(1878,16712007863),(1879,118211795673241),(1881,136904567234743),(1882,1139548160517439581),(1885,68177304985648),(1889,71637415128354257066598598),(1890,127008022642820),(1891,131957436039345),(1897,224307687694414),(1898,3320765255824324354092),(1899,88859848212345678522023942),(1901,4612235519709502054470),(1902,901253294632539205489865859109),(1903,119859586490514),(1904,14631444681),(1907,118210789040281),(1909,12684009522),(1910,463918596079820822),(1911,14832083004),(1920,1153027620231053465),(1926,74357498236005664011919492),(1927,88255274419400942389862404),(1931,9445872497398072647721),(1934,68726725025845),(1937,1139543212446818480),(1939,139102651064468),(1941,55528894382085),(1942,463893304023654407),(1945,40134926082070),(1946,391853303446970393),(1949,47833453633555),(1951,2271751207637107473949635981131780),(1952,33539064520742),(1956,47832447000584),(1959,10846928735012546469897),(1965,563017029335531597),(1966,88255274414892394825711620),(1970,62127776063527),(1971,688320656035437137980463185938),(1972,14429773959),(1973,14429528199),(1974,127008022716563),(1976,127008291610825),(1977,60477300727830),(1979,46734747738117),(1980,391854952915779628),(1981,4027015221),(1982,14631444625),(1986,139104932995287),(1988,30829305680793252013326340),(1990,62129655119919),(1994,17531416839961858464342022),(1995,77380587593335931865243849),(1997,56628540252207),(1999,14429905043),(2000,55528894382121),(2001,1031441426817859781),(2007,418884249006489676),(2011,37782363340203725060235317),(2012,7584186447),(2013,55531042127945),(2020,27203967239142594794635270),(2024,391847256133115929),(2025,454914145603985449),(2028,963883583378350217),(2029,454892702644117512),(2031,9076870068535266394247),(2032,869294794445602846),(2036,463904850171043881),(2040,3320778767723590647824),(2041,136904567349449),(2043,37783101318059662709833774),(2045,463901001410486280),(2052,119687825511375798970826793),(2054,103912238358629),(2057,14647264289761727758386),(2058,10805780544),(2059,968374535937269896),(2061,35737349382169),(2062,97311141625911),(2063,391851654649405465),(2064,139102651064516),(2066,139102651064453),(2072,463918594737496105),(2073,55531914371117),(2074,1842007985816510510),(2079,30225285519868054475153412),(2080,68726725238869),(2082,328789163828871193),(2085,4612194981816908029993),(2088,463906499438485545),(2089,563012082741026871),(2092,508963389520404553),(2095,127008022716569),(2098,17531453733450004876681220),(2099,68723436593188),(2101,454910296508039221),(2104,563005484866117705),(2107,2662693),(2108,454917444138770437),(2112,7382507579),(2114,88859848225856477404135430),(2115,8389091381),(2118,7583948848),(2119,360328106927792153),(2120,283753167957860360),(2121,14646962515047495122948),(2123,508942496182009897),(2124,8389492827),(2125,68726724976693),(2128,30240126918697),(2130,563012080190865453),(2131,67077591801911),(2132,558497487125069893),(2134,105007723020320),(2135,37783101318061312782794830),(2136,563017031214809165),(2137,222105711403052),(2138,51132995616845),(2141,508946893221715985),(2142,127008023158934),(2147,67627347927078),(2148,4575080794195117850668),(2150,56631426015279),(2153,47831507476487),(2158,37936372719621),(2159,47834259382294),(2163,30226281806193013062418436),(2164,68725584339004),(2165,563017030409134125),(2173,68726725025851),(2178,77380144848943670346776751),(2182,1819484489450373164),(2183,161085299392611),(2184,1139543212245459120),(2186,100615985504404),(2189,441397847553171506),(2192,9076667379610442629270),(2193,88520953937936),(2197,35737685041193),(2202,140754468544672),(2205,1157564204669861942),(2207,16175022289),(2208,1783487578738401321),(2209,13429788191944442880044),(2210,1783494178157273166),(2211,30240126869509),(2214,10805780510),(2215,558495837522116686),(2216,10805780496),(2217,727939572700690847966047551493),(2218,1085497268072390852),(2231,508966136890007593),(2233,382846105198592005),(2235,67077793480751),(2237,3800421139085892444185),(2238,508963389319077961),(2240,8993669139),(2241,12483657775),(2244,1153027619291439263),(2248,16980353230),(2249,9335119980315754881183),(2250,62129655259183),(2252,8486186883178939596824),(2256,819723859242311745),(2257,68723839262773),(2258,1112516666678870180),(2259,9076694401208206639236),(2262,37782363340203724858834988),(2265,8523220018653901873302),(2267,5192893615759873389646585097928880),(2271,88255274473445787856863236),(2273,596757225156310956348273844374),(2274,4575080794195117850661),(2287,1153058410315161801),(2295,8560329707621518287023),(2296,74357793388417197140197542),(2297,8523265057399156080806),(2303,1085498917339480236),(2307,819711761392771113),(2312,35736879570961),(2314,3320765255824458637356),(2319,20605326119331164229889256190248321065),(2323,328789163828887559),(2325,16980582615),(2326,7382458423),(2329,1080920542196195369),(2332,40134322102289),(2333,40136536694801),(2335,34156249905595844747378692),(2336,508967235126427693),(2338,29140413915141),(2339,292756517445353489),(2342,1783455692431409196),(2343,16980582454),(2345,109408789782566),(2351,1736791),(2352,3557064723),(2353,3726535069854014488582),(2355,454896551404675113),(2357,1044947826982289544),(2361,103908211154969),(2373,463901001544704022),(2374,463901001746030614),(2376,116011228913830),(2378,3800421122591875735577),(2382,711652309847171095),(2386,887268506998317097),(2392,3800484190580187258921),(2401,3800421132488487018521),(2404,35737282355232),(2406,131951999451223),(2410,1044961022799544429),(2426,3800421132488285806633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c660e28b691519 0x80c4958ab11035 0x276c43a4ab190e6 0x206c558924f168b) (w 0x3c443982031256 0x1b844ad420390e2 0x18c63a586309037 0x24ae43789a510b9)) (q (w 0x43224adce290909 0xf0c23492670c86 0x3fa48ef894b077a 0x212c42d873f0de6) (w 0x1b84014895b10aa 0x80c236887110e6 0x335447b446993a2 0xa4465874b23be))) (q (q (w 0x214a321c6e11c52 0x190c42a904b1fe6 0x2744439802908d2 0x8c2234c20310e2) (w 0x22ca118c8711fe6 0x24dc4bc88750e0a 0xcc2858a1a8c87 0xce312842b0922)) (q (w 0x3c423482310c85 0x23fa118c20310e6 0x37fc43a44699fd2 0xa482888f71afa) (w 0xa47f983b508d2 0x4dc0b544698dc2 0x49845f38bfb00ca 0x83c10a879f0ede)))) (q (q (q (w 0x7842fd8507143a 0x11a4014886f10da 0x8c47f982d70a96 0x856439820313a2) (w 0x301c7158c671a81 0x10dc019885b15f6 0xa442a867307be 0x2124021884f0906)) (q (w 0x8c423480f1042a 0x21c4439820313a2 0x5244c188708067 0x3fcc46492331166) (w 0x1f440d816110b2 0x12147599206842b 0x80c01982151036 0xf5443a423190e6))) (q (q (w 0x121482888bb1bfe 0xcc118881b042a 0x21d2118c8730406 0x6cc601838b1afa) (w 0x206c37082311002 0x21cc1018033042a 0x21cc316803390e2 0x9646c782608407)) (q (w 0x210434882e2842b 0x1214101803310da 0x8c601988730c3e 0x187c101893910c5) (w 0x80e118803310e6 0x2f320d6c1ad10d9 0x21cc01982030e92 0x3e14019420390ca))))) (q (q (q (q (w 0x3c45a2423190e6 0x221a101c2030462 0x2192118c8bd1922 0x1a44171c46d0ee6) (w 0xf5610188730066 0xf544ed862b10e9 0x21cc019820301e2 0xf565c989028407)) (q (w 0x245c3708da51689 0x3c443980330406 0x9ac34380508067 0x1b9c11591f10c02) (w 0x266a028c5bf06f2 0xf3c1728b7b023a 0x18742df845d23e2 0x6fa078c6e70456))) (q (q (w 0x16fc5ed411d8cd2 0x8ac1bc86008407 0x34546ad43cf8b7e 0x11760468dce886f) (w 0x1be4497897d0e29 0xccc13e865088d3 0xe2c78e8c0d20d6 0x120e11591c284fb)) (q (w 0x1a8433c80c9137d 0x3260f385cb0d36 0xdba0f3c2f104e1 0x185c115835b051a) (w 0x25fc519428d8dce 0x445451389f286df 0x4ec57b4485838a 0x7ec93585388277)))) (q (q (q (w 0x2ada0fdc6290856 0x302062c0c509ba 0x19b2060c14107a2 0x9842ef82f185e2) (w 0x10141418a1e8923 0x1f442b44018802 0x487c5904405919a 0x141e16b86730b2e)) (q (w 0x23e0e7808f13e5 0x218a0e7c5b323bd 0x8bc2298539803a 0x21b41678be288a7) (w 0x21bc37a86271252 0x2e64431874b0052 0x219c0e7886c8b67 0x218c2d98e872096))) (q (q (w 0x1d2c014886f1732 0x73e43a807d1082 0x1b8c377905910d9 0x18c4433917b10c6) (w 0x21043a5802910de 0x2e2420045b380fa 0x1b8c42e82cf07a2 0x3bb443181150242)) (q (w 0x2104014886f1d0e 0x2a94436440180fa 0x219c94a88631d66 0x73c43485b30802) (w 0x1d2c420845310ea 0x21bc019886b00fa 0x21d20e7c8730052 0x1006439817382e6)))))) (q (q (q (q (q (w 0xa443789fb0a89 0xcc43584432342 0x73c432802910de 0x2b7c8d0445390e6) (w 0xa4437845310ce 0x114e0e7886510e6 0x10022a2c0f710dd 0x2c82229c87108a6)) (q (w 0xebc2ce85971fee 0x21bc16b85030772 0x100422988710052 0x21ac43881cf10ca) (w 0x1f520e7c8730066 0x20400744018dfe 0x1f4461408d811a 0xcc4354453909a))) (q (q (w 0x232c5cc88bc8b67 0x1f443e45fb8052 0xc3c945812f253a 0x21f403e8842825f) (w 0x1f45cc88488c57 0x21cc4da81ce80fb 0x36343688e428c5b 0x73c3a3862c8c63)) (q (w 0x6ac437462d90e6 0x18b443980290b66 0x232c94a88b28357 0x21cc01481ab0ee6) (w 0x18b42d981cf0d22 0x78493082548c87 0x2f4473a88b484ab 0x73c43986430356)))) (q (q (q (w 0x21cc5cc81ab8b66 0x1b8c6e5464390ca 0x73c439873b0356 0x2f7c316825510da) (w 0x6cc5f041ab8c86 0x21cc0e7873b0356 0x165c2ce84688357 0x1946308882284ab)) (q (w 0x21d412ac38b04a9 0x16cc321852f0356 0x190e0e48be08357 0x16cc00381ab10d1) (w 0x16ce538800e8357 0x4144439802907a9 0xcc609887487ab 0x7140e5884a8d0f))) (q (q (w 0x21ac42c812f17c2 0x21cc3a380330356 0x4be38583d5039e 0x214a1eac9791165) (w 0x1b8c376861f139a 0x1f41ea838b1092 0x21cc0d581cf0e8e 0x25e45f48d9480fb)) (q (w 0x21ac343812f00fa 0x18b443981cf0e8e 0x21ac00388690066 0x2b6412740338066) (w 0x1b8c01481c50282 0x4be39b823a80fb 0x1e4c133821d1e81 0x4643da87550726))))) (q (q (q (q (w 0x6ae13d8e45096e 0x9bc0e7c9451749 0x6ac37c83870472 0x367c1988f2b04f6) (w 0x73c3d04393861e 0xc3c15382a0839f 0xa9e29689448543 0x48b41878d571769)) (q (w 0xbcc31943d58ce6 0x42c431f87111bce 0xf5437c8d19037e 0x1f0c4888e2d1022) (w 0x48b43d287830f42 0xf561878d570ce6 0xf3a13bc2772481 0x21b443183cf8dce))) (q (q (w 0xf423d44b790de 0x554391461f80ba 0x75c58d816e8c5b 0x197402846338662) (w 0xe841e681c680a3 0x25920e3cb3b0732 0xc3c8a389110f82 0x299c01d88228733)) (q (w 0xb1c848846e8743 0x13441c5832c8cbb 0x6643cf877f037e 0x27541be8f33210e) (w 0xcb603886f90cba 0x21d2343c6b91205 0x4dc32441ff83fe 0x3b6c76a46b98006)))) (q (q (q (w 0x2b5c6d9851b06fa 0x49c7e880df1bf2 0x1b94631451b8886 0x2c32376c07f1206) (w 0x2e6c12b46ef8dca 0x8ac17e8cad014a 0x240c460883f172a 0x11d402b84092042)) (q (w 0xb1421d8ae708f6 0x1bb629186ed0dde 0x74c2d785d71971 0x1fc481883f172a) (w 0xbc41745d78a46 0x295a017c745003a 0x138c27685d70dde 0x19ba376c5230dda))) (q (q (w 0x259c3304705822e 0x4602388c8650cc3 0x19c1188c2508ca 0x5bc0b4811700ba) (w 0x1bbc1628705204a 0x1bb4432852f0e22 0xef406489648ddb 0x10ec23a834b08f6)) (q (w 0x2b0c16288fd022a 0x1b944468f6d050e 0xc3c03f89031c5a 0x10246f340c990ca) (w 0x21d4017d021005e 0x138c27685d6850f 0x32643282870192 0x11f41f18163124d))))))) (q (q (q (q (q (q (w 0x21d481084091222 0xb1621d82c4850f 0x19bc810840908ea 0x6dc29782870dde) (w 0x21d42c785ae850f 0x6cc064828709c6 0xe4c48840c98dda 0xe4e4b3828789fe)) (q (w 0x100c397919315a1 0x309443d83810a32 0x1740b4846d031a 0x326a23dc16f00ce) (w 0x1f4c2d1859b1f92 0xbf423d8c370ec2 0x1d1400e882f03a6 0x5bc033805d2472))) (q (q (w 0x13942748bac88f7 0x19c2d5847b0baf 0x11ee2ee816f00ba 0x20fc36282fd0c65) (w 0x1445e292390a6a 0x240c46088eb0456 0x11b41c9886508f6 0x1fc45fb43938192)) (q (w 0x7b43c3878d0b7a 0x267c29a8fbb0956 0x309418992610a32 0x175a23dc68f0c3e) (w 0x201423d805d00ce 0x21a40b4816f022e 0xe4e06483930cc2 0xa1e2ee8b39050d)))) (q (q (q (w 0x240c47586e5101d 0x21d2143c46d050e 0x14e6432847b8a72 0x13945cb4287850e) (w 0x283c2e48b431eca 0xf8c1c481cf09ea 0xc3c4888b391b3e 0xf9c75d44f58d46)) (q (w 0x115a2d5cc0d0a6e 0x16fc1bc869b0c7a 0x104425b886d0ce2 0x13d627a85ab10de) (w 0x13d427284e91a89 0xe4c14381b710d2 0xba064c86b0192 0x472017c86500fe))) (q (q (w 0xe6408f815b0efa 0x3ccc23686eb021a 0x20ba03fc03318be 0x664277887b038e) (w 0x1fc432801d0e8a 0xbc2ee8f3318be 0x231a017c46d0066 0x324017807f8a8e)) (q (w 0x45421d8dd0805f 0x4084204816b14a2 0x3aec676411d80e2 0x21a4799803b02b7) (w 0xee16b8a6709a2 0x2f2208ec6e50239 0x21aa0e3ce730232 0xbc437803b023a))))) (q (q (q (q (w 0x73a017c8750192 0x2a544b38239210e 0x12da01dc6f906fa 0x31e47c6868d0c7e) (w 0x2172064c6f9052e 0xec143c8631922 0x5a436487a08727 0xdf41ccd08702de)) (q (w 0xe4e1c986f90326 0x1e0c5478063037d 0x421c6cf87a5039e 0x18e37c823913f2) (w 0x1e0c0df82c515cd 0xdf406490870f4a 0x8c45ca86ef0df2 0x326291839300c6))) (q (q (w 0x24446cf838f039d 0x31d40eb8728858b 0xbf418d886d04ae 0x218c413822b00a2) (w 0x3240da8e2d10de 0x3261c9846d10ca 0x3240db8461050d 0x133c76940c98726)) (q (w 0x24bc3e386370f4e 0x35ac5888cbf0c22 0x1be41be838b17d6 0x326064886a85fb) (w 0x18e2308e2d00c5 0x21bc431862d10b9 0x7b488786c68637 0x309418992610a32)))) (q (q (q (w 0x5a40b7805d00ce 0xe4e37c837d1426 0x219418d81930731 0xbc37c837d0076) (w 0x8b41c982fc89df 0xee01784ef0076 0x187c26791ad0781 0x13b4573868f1216)) (q (w 0x8b684386f906fa 0x127a17ec0630635 0x229c3d582dd211a 0x1be41be8a13210e) (w 0xe1c2cd85ec8727 0x1444718c6d18ea 0x64c1c988e5116e 0x11b443282fd036a))) (q (q (w 0xec06480630e16 0x18e01786f906fa 0x20d42b18f7d1811 0xebc846832908d2) (w 0x36f43a7861107ca 0xf7c1c581bb06be 0x1bac37c837d00c6 0xcc01780c90e16)) (q (w 0x324117803b0366 0x421c5cf403b805e 0x326187924500c7 0x3247998199050d) (w 0x1c437c865d06fa 0xbf6017803b18be 0x8b6434822d0659 0xc441df819706d9)))))) (q (q (q (q (q (w 0x8b20cbc6f9070e 0xec0178c5f05fa 0xb5c1c583a0805f 0x5ac3d28783037e) (w 0x21aa01dc071210e 0x2c0c8df402f805e 0x204426f821b0626 0x1e84864878b0f2a)) (q (w 0x63402e806706c6 0x63210dc67302de 0x2ba10dc21b04ee 0x11fc2ca84e509d2) (w 0x19cc019821b015f 0x17403388208437 0x45c339829502de 0x2a2c4e78332822f))) (q (q (w 0xbf6339822d84ee 0x1aec2f8847102dd 0x45c339847f0326 0xbc339821b045a) (w 0x86e2ee88ea822f 0xcb67bd903f0665 0x1afc18883c90e71 0x19cc1ea8295065e)) (q (w 0x2c8c37f86d486db 0xe4e33983b5214e 0x9462f882510be5 0x1aec19783e31235) (w 0x1fec1c982510d86 0xdb41c9d0810f4a 0x8b401980af0ce6 0x19cc1c9436d8ce6)))) (q (q (q (w 0x45c1b6802e8727 0x1b0c188825086db 0x18221d0c295065e 0x1bfc197849f8faa) (w 0x64c27284e90d7e 0x19cc1d0826708fe 0x1fc47a44ef9c5a 0x19cc11684ee80ff)) (q (w 0xbc08b836d036e 0x11fc2388b24822f 0x6341c583d50792 0xdf4281908702de) (w 0x674281418d8df2 0x1db435c81ec833b 0xcc43bf877d0f12 0x13b43618447037e))) (q (q (w 0xf2423f90cd164a 0x1be41be850307aa 0x6343398d190c7e 0xe4a116d087033a) (w 0x63437c837d158e 0xbc08b822d033a 0x636223898a822f 0x634116c2951045)) (q (w 0xcc17e80af0ce6 0x2c842748edc86db 0x49841b682d71cfa 0x1e9c3af8813026e) (w 0xbf441183630f4a 0x634714807102d6 0x2be01980af0ce6 0x2bc0c6c19902d5))))) (q (q (q (q (w 0x45c017807118be 0xec0dd83c8815f 0xdf432e8c5f210e 0x140c71486f9033a) (w 0xbc08b80af00e2 0xee019854f005f 0x2be3ca91530ead 0xd8c1e485071f29)) (q (w 0x1aec19785950e72 0xbf45b681250d86 0x168482c859d22fa 0xbc01d86750ce6) (w 0x42bc4eb403b8066 0x45e2ce8007125e 0x242c4ea8ff71499 0x1be4276806d15ce))) (q (q (w 0xc8c17281e6824b 0x6761e8835707fa 0x1cc373822b10ca 0x45c1c0812510c6) (w 0x421c003859d0b2e 0x1ce4de84c310de 0x1c5f587f114a5 0x1cc78e89db0c8a)) (q (w 0x6fc85d8a6680e7 0x45e3c087a12282 0x45c533829f1249 0x48405787a12282) (w 0x3cd4869816b0236 0x1cc0388c5f098a 0x2c941e44073a10e 0x45e843850306a6)))) (q (q (q (w 0x486039851b0886 0xe2c19786c322f9 0xec03985a10242 0x196c0df402f805e) (w 0xbe01788708077 0x2552039ca3f001d 0x5ba090c3c905f2 0xa645d04125831a)) (q (w 0x25d45928954831b 0x165c25383531616 0x79e84384430b3a 0x11e2017c02f1081) (w 0x54363879b0aa2 0x2d743ed8001151e 0x9bc3ca8965061e 0x13a460e43239222))) (q (q (w 0xa841d8908d0dfe 0xdb6019829b0b2a 0xdb44a283831221 0xed46fe891f0a5a) (w 0x1ce21b6c30f13ba 0x17c76a43938fde 0x1b1c48a8f670a2e 0x9bc3b887db0c76)) (q (w 0xdf44888965210e 0x2424850830f0df2 0x17e8a382a91426 0xec684387a70a01) (w 0x259484383070671 0x3de2183d0a11702 0xdf42aa89d50cba 0x90c5f543398df2)))))))) (q (q (q (q (q (q (q (w 0xbc21488748487 0xf56435830f1dd6 0x96c69180570b09 0x7d408a820911fa) (w 0xeac1e6834b141e 0x25941c081d70806 0x86c446893b1222 0xf7c3a682ff055a)) (q (w 0x7d630b830f08da 0x232429b85c9134d 0x20a212dc21b1452 0x128442f83010a52) (w 0x82457882592322 0x25ac12d89dd2476 0xc3c2368741034a 0xe0471681f50c2e))) (q (q (w 0x96e4b281d71222 0x20fc104830104b1 0x96c468923b13ba 0x185c187896503ae) (w 0xf544378e2d03ea 0x7d6431802f10d6 0x1d0c40e86d904c5 0x185c17f86b704b2)) (q (w 0xf36432825b8456 0x21b21eac8a510e9 0xdd43a088690d56 0x2bc48c8846d0e82) (w 0x21d401786170456 0x21ac0fa886f07aa 0x1d0438e837483eb 0xcc2a781f486eb)))) (q (q (q (w 0x82421d8b6083eb 0x75c204824714a2 0x1c432b896b22aa 0x1c464789aa87ab) (w 0x11c60f092611552 0x21ac08e83d50359 0x21d40fa802f10de 0x327a0d6c0330a9e)) (q (w 0x31cc1de864b0aca 0x2c416241f5a136 0xe3c32689d68163 0x21bc1e6886a858b) (w 0x31e424b8248871f 0xb3c5f043cd8df2 0x1142262c8650e9a 0x367c34787bd0996))) (q (q (w 0x229c3e5886909fe 0x6b437c823913f2 0x11440fa80b088a3 0x6b437c82391c5a) (w 0x6b42308e2d098a 0xba058c863005e 0xbaa0fac0b1071e 0xc341898ea109be)) (q (w 0xebc1a9832f0f42 0x8c4115835f0756 0xe2c72c86110682 0x9f637c827c871f) (w 0x1a4413e838f10d1 0x498c01e8478871f 0x35c418985cb09be 0xd4c19783330f42))))) (q (q (q (q (w 0x1be46b584af0c22 0x120a228c38b125e 0x185c57785d51b9e 0x13b637d857e8907) (w 0x23b487587a70fe6 0x220c1af83af0906 0x9f41c788e111de 0x24bc3088e59095e)) (q (w 0x2c40fa838b1ad6 0x6b437c802f0d22 0x7d684381208163 0xf3435786910192) (w 0x1c40d6802f115a 0x468c43140c98162 0x3260d680c904fb 0x1c41e686af03e9))) (q (q (w 0x6b40178691024a 0x3241a080b100e2 0x3f6c1f28470871f 0x24bc25783af1ae2) (w 0xe3c1c58d6b06be 0x1abc1e680c90682 0xbc34880b100e2 0x218a058c1ad0df2)) (q (w 0x7d2064c0b10986 0x462442e41f586a6 0x21bc30b822b04b2 0x1684432874d05fe) (w 0x426c4be8c72871f 0x2c41c780c888e3 0x16840fa40c9805e 0x32479a8071079a)))) (q (q (q (w 0xbc34880b1035a 0x32684384508163 0x1c12a41f58d22 0xbc0fa80b0871f) (w 0x188c43b40b1835a 0x24441c08406835b 0x2c0471682ad1276 0x2194017847b05fe)) (q (w 0x1b1c28f893e83eb 0x28f45ae85bb1a96 0x355c4fc86f90c92 0x35c484c4407861e) (w 0x10fc27587d508a3 0x2a3c795847908fa 0x204460c8163037e 0x1e943d084070f06))) (q (q (w 0x27e41878d57210e 0xeac28644079c5a 0x7b41fe85bb1a96 0x1d743c5838124c2) (w 0x421c3d287a11042 0x494033805d06a6 0x19f41e3895480bb 0x1740d9839880cf)) (q (w 0x11c202ec06706a6 0xe661c386fb0b46 0x31ea1e3c691080d 0x158c84c863d227e) (w 0x25543fd867b0b4a 0x101e37c83c90f4a 0x1b0c19782cf1455 0x19f44aa83ab219a)))))) (q (q (q (q (q (w 0xd4c843874d080e 0x101c17f805c880f 0x2c401783c705fe 0x19ec0a8405d83ea) (w 0xf243d289550ff6 0x17602e886482a3 0x11e421f80a109e1 0x1fec26f8a8f08fa)) (q (w 0x25a43d08d5b0fca 0x2444617827b0706 0x355c71683b512ca 0x3262050d23b061e) (w 0x4dc0008cb5163e 0x7d63c584df02d6 0xf1e337842910d1 0x46fc1c0908507fe))) (q (q (w 0xc00283131592 0x1d7c3c5879503ea 0x2c401787a50f42 0x453c1e3400580ba) (w 0x1af437f838119b6 0x27c39c83e90d76 0x1a44050867d0532 0xcc02e80b1005e)) (q (w 0xbc34880a1000a 0x21ac058805d0d46 0x6dc0c6901a800b 0x8846aa8874831b) (w 0x14cc2bc81f597e6 0x174017828710d2 0x2014435832f0d8a 0x2840c680050712)))) (q (q (q (w 0xbc34880b100ba 0xbc348805d0192 0x17614088c0800b 0x28601981e7016d) (w 0x4322002c0b1000a 0x17a488d40c99516 0x41120c6c2952192 0x30920f3c1d91516)) (q (w 0x49140c6819901ce 0x5ac62f90c90622 0x1a040f384471046 0x1ce20c6ce2900e2) (w 0x1fec53385ef02ce 0x6dc4b483e307ce 0x111c21f8823031a 0x1c434081e718be))) (q (q (w 0xcbc3618c9882cf 0x33c124418d9046 0x1b1c3c285eb037e 0x250c145856b0f92) (w 0xd9c92281991ac6 0xa54864867b0622 0x1a040c684d918be 0x1c40b581e71c52)) (q (w 0x59c5288a2f094a 0x13c41db899e8503 0x2dc486e875716c6 0x1e843e387e50fe2) (w 0x48ec351896907ce 0x28bc52884a50502 0x63426c8c5f02ce 0x5ac0f38e290d02))))) (q (q (q (q (w 0x1254228416780e2 0x1ce43fd867b0b4a 0x49437c87a50792 0x6340b3838b070e) (w 0x5ac714868109b2 0xbc34881e700e2 0x2c405080050162 0x9ec4b240059082)) (q (w 0xda4733402f9222 0x10342c840a18712 0x165c0a985990a5a 0x421c19181e90f42) (w 0x2c637c823912ca 0x1ba40a783252241 0x59e2dd898882a7 0x1be463c84971439))) (q (q (w 0xebc2578f78831b 0x1d8c4eb892f0c22 0x1bc340897483cf 0x7a625383a504ca) (w 0x7a40f09067127d 0x1c2cb859d094e 0x1bc1d241e98886 0x129c0f481670d5e)) (q (w 0x110c00385970b3a 0x59e864891080df 0x7a632a84cd0d41 0x5ba132c01d11f9) (w 0x1a7416e80cf019a 0x1e7c3d586550d36 0x21bc0788050819b 0x59c348886304ca)))) (q (q (q (w 0x169428b852082cf 0x1e5c3ef87fb0d8e 0x14b410e87930f32 0x38b42698c2f141e) (w 0x1c0418883bd245a 0x19c41b1832e843b 0x59c188821d096e 0x4234254894282cf)) (q (w 0xa6c71682a10d3a 0x4dc396421d8cf2 0x218c55082648503 0x87425b868b1612) (w 0x59c14b85950dfe 0x6aa0b3c0330d22 0x24447958bd30a5a 0x5ba132c30f12ca))) (q (q (w 0x171c198428b806a 0xa2e14581688543 0x21d216ec61d1cdd 0x99423d4363803a) (w 0x60c45a426582ce 0x8c467e8a9b10fe 0x172c29a821b0cde 0x131c2d184cb0d36)) (q (w 0x1fc34880330dd6 0x1904693869a8307 0xcc40c1849e8463 0x8741188167065e) (w 0x1afc35d86bd0dfe 0x99413386790b2a 0x2194019800502ce 0x5bc145807482cf))))))) (q (q (q (q (q (q (w 0x8ac431407582d2 0x21ac16e88668307 0x60e338886f0306 0x8761da82a713bd) (w 0x3dc4118cee119fd 0x139c20042658c3a 0x1a7c8df86410542 0x18418980e70d3a)) (q (w 0x1d9c03a813705b6 0xa2c0b781690ebe 0x1ce400a89ba80eb 0x5bc03a83bb1a3e) (w 0x219a03ac78b02d2 0x163c3dc42a199fa 0x21a415088d511da 0x132c44742a78cde))) (q (q (w 0xa9c61585a50926 0x21a4150886a854f 0x42341f3842e8543 0x2d0c61587d50b06) (w 0x6dc15382a10b92 0x8740c180750366 0x1e943d087f30ffe 0x1d643786a30f4e)) (q (w 0x11ba0c1c0030501 0x406c34f908d0b3e 0xb2c8ca86790772 0x1d6002816700ea) (w 0x2364343804311c9 0x230c12d88b482cf 0x232c0ac888684b7 0xab4464428191b2)))) (q (q (q (w 0x391409181ab10c2 0x86c488896517ba 0x38b4140830f098a 0x2c042848a108357) (w 0x6ac46f88d1111a 0x16445e41ab9c5a 0x2c048db42819196 0x14244328a1505fe)) (q (w 0x185c12d84590086 0x21c403f81ab0502 0x348a0d5c075000a 0xfb212dc22b02aa) (w 0x24c046816f1eda 0x3dc47708cff00ae 0xa0646d88f10c3a 0x20fc150c7412269))) (q (q (w 0x75c12c83011066 0xfbc0d981bb12ca 0x8241c1821d0536 0xc3c1da89df065e) (w 0x15c3ce421d800a 0x37da153c61702de 0xa9c0d9825b2276 0x23212dc4590c2e)) (q (w 0x96c43d879d15f2 0xa4212dc4590c2e 0x185c12d901b0582 0x21ac140886710ea) (w 0x21bc1408617043a 0x1d60d58075000a 0x6ae46d804311cd 0x8764718aa1116d))))) (q (q (q (q (w 0x1d212dcaf90841 0x219a03ac0330a9e 0xbc03a4281800a 0xab618d8864854f) (w 0x219216eccf3130d 0x28d4432401d803a 0x218c11586050db2 0x116430e86e504e6)) (q (w 0x1f0c3f6431b90de 0x12ac20e8c2b0b06 0x8740f2842f181a 0xe2443786530666) (w 0xa0422c8cfd0636 0xa9c002807510de 0x1a1c009886a80eb 0x21d401980750027))) (q (q (w 0xc3c92281c680eb 0x25341048d82838f 0x4646e390e6854f 0xa9c4718e45022a) (w 0x33544b289b1065e 0x491422c86e5000a 0x1d44378cfd061e 0x71e03a81c70502)) (q (w 0x22ec0eb84090fd1 0xa9e7e98a410a6e 0x108c3878f171175 0xa9c3a285790612) (w 0x33f410d801d1166 0x10940aa8984803b 0x2be41d680a510ba 0x34c2db42a788b2)))) (q (q (q (w 0x1d045ce91910bb6 0xa9c4388a0d0c2a 0x34e22c88270a16 0xa9e0db92c919c1) (w 0x218c377921101a5 0x1d44378281003a 0x164464401d838e 0x7443a40759176)) (q (w 0x4e43a80330026 0x49c54c84411e91 0x19cc17e83a0803b 0xbb41c08eb481a7) (w 0x71e22b86d1065e 0x10c140c3051185 0x217c24e829085db 0x4714339836110e2))) (q (q (w 0x25940178d57052a 0xc16140830f1222 0xc6e3a98f0f0661 0xbf406684a504f1) (w 0xa8443840cd8ce6 0x129461342798502 0x3e3435d86ff1aba 0x33414c859508fe)) (q (w 0x1e42066c03305fa 0x1d443e3880301ce 0xa8618d87870f1a 0x15a485484cf106d) (w 0xc4c073899f0a6a 0x168c59f431b8b76 0x1d743aa87990f96 0x5c150831b184a)))))) (q (q (q (q (q (w 0xc6e0b4816f0516 0x1aec6ae84a91a89 0xa642ca847f1f1a 0x152c019827901a6) (w 0x25c41a881c686cf 0x1d43a0849d0cae 0x2b321a8c28110e2 0x34c1338595019a)) (q (w 0x2e32066c03306a2 0xa42133c03d0f46 0x2ac231836110be 0xa040698871093a) (w 0x19f404f83928157 0x33443082670156 0xc6c0d98367036a 0xbb410d854b060a))) (q (q (w 0x21410d40ab8066 0x2ac03fc07f000e 0x124c20e40ab8066 0x1e941e487c70a4a) (w 0x83c8638594819b 0x1fb41db8d4481a7 0x14d4255841d0f86 0x39e61280e7133e)) (q (w 0x1f2c2fa85a30899 0x30dc87387550d82 0x1d4c198823f01ce 0x5a40b7828b191e) (w 0x1a0411640e79c52 0xbf4339800100ca 0xa540668c0c836b 0x34e33980d2819b)))) (q (q (q (w 0x34c14a8f7b0199 0x9e433982fd036a 0x86c07381b31c52 0x1fc2a580ab05da) (w 0xc4406440cd8066 0x491469d86810496 0x1e3a064c06503be 0x1e942178c0d0f8e)) (q (w 0x1d4c19840d3a192 0x27c06540e79e5a 0x71a04fc67d041e 0x21c403a86210cae) (w 0x1c041df87390ce6 0x39c0ec80d30622 0x32404f8281019a 0x1fc176821b1c52))) (q (q (w 0x118a064c0ab0066 0x7847d083330622 0xcc055809f0192 0x126437f8d4c8157) (w 0x19ec2f584f30962 0x29e2064c9df061e 0xed485385250d76 0x3240dd89668197)) (q (w 0x160406586730c9e 0x1fc45478f2b0032 0x25a481a875d0fca 0x355c617852d0d46) (w 0xed405089651222 0x326055854b061e 0xeec80d83f505c1 0x5a40b7813700c2))))) (q (q (q (q (w 0x1132030c0010006 0x3361288ed70cf6 0x6dc09b872d0d86 0xc0008f9500c2) (w 0x1e4c3d287d10ebe 0x186351879f0f56 0xf464c8a6b0be9 0x1b0c189875d01a7)) (q (w 0x1d6c3c38061237e 0x5aa030c6a30f4a 0x7940698c250eca 0xcbc19986c30626) (w 0x20141c4901b0376 0x332030c0611516 0x1e7c3c987a50fa2 0x152c0648060819b))) (q (q (w 0x99c06640d38156 0x152c35180e78ca6 0x32406985bb0156 0x1fda064c0050026) (w 0x133c4e285a50f9a 0x406c35d86ff0be2 0x19f414c83b90e72 0x14d428b85a481a7)) (q (w 0x1e9400d867b0ff6 0x2844b283d30196 0x1a8c0698d4f076a 0x33632980cc826f) (w 0x4dc03085bb01cd 0x152c06980c90d46 0x32600980050156 0x3362dd86a30199)))) (q (q (q (w 0x332073c19f0065 0x4dc069806104ce 0x2ac06480e7000e 0xa82030c0050026) (w 0x5a40b78017006a 0x234c45288b48193 0x34e0218868819b 0x39e0559051019a)) (q (w 0x2c8434f84a903d1 0xf6a09bc2d70ce6 0x21c43a083092322 0x1e943f28867026e) (w 0x27c90886a32256 0x1d7209bc0330156 0x16ec83c826724c2 0x44ac3d2813703c2))) (q (q (w 0x2ac04f80e70d46 0x18401987590066 0x4e43a80050026 0x18c60c80371531) (w 0x24441379087039e 0x3cac290901280c3 0x9bc13480610006 0x24441878353210e)) (q (w 0x21aa055c6f90472 0x421c39540e7855a 0x1be411c8060826f 0x259c073406186a6) (w 0x67c03080e6833f 0x72c2c3419f8026 0x71e6188bfc836b 0x1845478a5f0155))))))))) (q (q (q (q (q (q (q (q (w 0x2ae00980e71222 0x3edc26584d501a1 0x6fc16f85210e32 0x1f743c187a90d8e) (w 0x9a400180150032 0x3cac3d387a50eb6 0x24444b2823900c2 0x421c1a986f9061e)) (q (w 0x4c0cf80ab01ce 0x3db42104003800a 0x22e407888ec8033 0x23140ac888080c3) (w 0x17dc267844c8157 0x439687d1068e 0xc3c6ab8b5d09ee 0x1ddc0c181ec81a3))) (q (q (w 0x1f2c3e983310f12 0xf4866844d0d86 0x34408b8137099e 0x346431f850306a6) (w 0x10c055403d8ce6 0x1d3420140d190ce 0xafc46140e785fe 0x327c0d983ab01ce)) (q (w 0x15e42bd857d1022 0x244438c87a10702 0x421c1a9830f1aae 0xf4438886b01a2) (w 0x37dc3a6886481cf 0x3240c1c1b310ce 0x19f44aa829f1606 0x421c06880e702a2)))) (q (q (q (w 0xf4438886b06a6 0xe00980050006 0x1c34078845d03e5 0x403446b403d87a2) (w 0x72c3738051033a 0x230c4de8a75116a 0x22d2028c69111b2 0xfda064c8c300b2)) (q (w 0x8ea068c0591fc2 0x4bc7e840e783aa 0x217401e886281e3 0x3c4028886510de) (w 0x1a4400280130006 0xdc0c1816c807b 0xef41e18a99128a 0xde7e8812713f2))) (q (q (w 0x32443880d110c9 0xf4438803700a3 0xde0018013000a 0x27e41de872d086d) (w 0x3f4409380df1f36 0x2eda01ec6f9061e 0x43342a986c30e5a 0x421c3c587a7022e)) (q (w 0x42c431f87d90932 0x165c339837d1a32 0xf42ce86f90a06 0x29743258ca481a3) (w 0xf4068805081bf 0x4c0028003006e 0xde03088ee8007 0x10c47284590439))))) (q (q (q (q (w 0xf401b88c6807b 0x146021886a807b 0x238445b861d021d 0x3464338805111ca) (w 0xf6348803d0c7e 0x11646188af90149 0x21bc30e80619ee2 0x2194348803710c6)) (q (w 0x38b4433803d193a 0xde00280030026 0x22da01ec2ff136d 0x218a068c8b90086) (w 0x38b443280f180b2 0xde0018005006e 0x140c858837d07f1 0x322087c6f90ce6))) (q (q (w 0x10c462412f9c5a 0x60e0688059118e 0x10ec5408b8d03d9 0x3d3c749848f0812) (w 0x142424e8057002e 0x1e843c58795024a 0x60c1a98067210e 0x43c438812f1c5a)) (q (w 0xc0098005006e 0xde28c80e8802f 0xe00185a1002d 0x21a200bc013071e) (w 0x184419640e980a2 0x3c7460683330b96 0x4be1c58d3b06a6 0x5c09780e910cd)))) (q (q (q (w 0xe0098003000a 0x1400bc05110cd 0x46b416b908c80a3 0xccc30881e11226) (w 0x276c2be83530d46 0x676434812f8716 0xf220cfc45904b5 0xdcc64f805b079a)) (q (w 0xcbc874857d03c2 0x421c1a98aad0666 0x218c02c8918839f 0x21ba0eac013000a) (w 0x156421d8459022e 0xb1c846411782aa 0x19cc0a890b11a8a 0x54684383530df2))) (q (q (w 0x45c442819f110d 0x6445e41178d22 0x54408b887b1176 0x73c0ea8691193a) (w 0x144434819d045e 0x6600280130006 0x2594031823f1b05 0x648a3823900c7)) (q (w 0x4c00186f906a6 0x67c55288e28033 0x344348810f11ca 0x38b40ce822f0306) (w 0x133c33d85f6822f 0x19c12083c1235a 0x19402d8d011196 0x421c1a9812500ae)))))) (q (q (q (q (q (w 0x38b443880f10a12 0x16c2be880280cf 0x4943d283b100ca 0x421c03381518326) (w 0x8bc00c811706a6 0x1be40018005033a 0x169200cc0510026 0x25543fd8c2b0cee)) (q (w 0x3512033c3c90f4a 0xb1c33c908d2162 0xd4c37c80c900ce 0x42840314067a10e) (w 0x19a031c353228e 0x421c03180c902a2 0x64469812f06a6 0x1be4001800500a2))) (q (q (w 0x192c49f40198026 0x201c83381210b2e 0x784344818d058a 0x18e1c5865080a3) (w 0x19e438803100e9 0x1d625783531225 0xe2c4978d6b0c22 0x14637c805100ce)) (q (w 0x34543ae8065015d 0x1e9c3d085030fba 0x18c84381370f4a 0x18e37c837d21a6) (w 0x167403590b11fe1 0x18c32e86791216 0x14455286f90b2e 0x219c92f85a1003a)))) (q (q (q (w 0x1400980030032 0x1ba44c240039082 0x11640e3400582aa 0x6630e80139ee2) (w 0x203200ec0a10195 0x12740468e931776 0x18e1bf8e9080a3 0x68c210852b1a5d)) (q (w 0x336458a40658dca 0x397c2334067a51a 0x2be14689c7028a 0x2a845af84db11e2) (w 0x45e00186e7079e 0x48604a8ec704bd 0x274c0078bd502b9 0x2bbc29182711c3e))) (q (q (w 0x16fc26b832b0baa 0xf7453f412f8dca 0x417c17f874d1e02 0x229c2d18814826f) (w 0x1184432415192aa 0xc37284d7026e 0x6362ea8b3c82bb 0xc097837510e9)) (q (w 0x1804338922c825f 0x277c29682090266 0x2334099c3b50142 0x4bc45f8905013a) (w 0x4be37285bf0006 0x1e720c9c74d15c5 0x21ea0cec617012a 0x11841af83bb20be))))) (q (q (q (q (w 0x218a0cfc003040e 0x40720d1c003040e 0x71e0d28f230702 0x117c74784a110ea) (w 0x68c7398b49022a 0x68e30b86e5033e 0x1d3409b8a8714fd 0x4de001820705fe)) (q (w 0x21f41e28aab124d 0x23120e7c003157e 0x73c28985231f76 0x4dc46488b31186) (w 0x67410386e50e16 0x27445941cf8006 0x4dc46841d59182 0x77c04e886483bf))) (q (q (w 0x68e0d181cf0006 0xd7c1dd905f1111 0x187411841cf8006 0x1c7c80b41df812a) (w 0x68c43841e19322 0x22120d1c86f10d6 0xd7c63583bb20be 0xd520f2c0030716)) (q (w 0xbec3d78da70056 0x8ac0a4905f195a 0x3dc40ef402b8006 0xf7c015886283bf) (w 0x21ac43781a30d22 0x7a41b6886683d3 0x68c43781e503be 0x7820f2c86b0006)))) (q (q (q (w 0xae001802b03a2 0x7a634881e190c6 0x249c0f6c0110259 0x31ac1e28b3d04de) (w 0xc82f886d10ba 0x7a60f486f90472 0x4ac2ae85850435 0x5fc0bd805715ee)) (q (w 0x22341e28927022a 0x74446f88fd20be 0x7a40ea8865013a 0xc0ef86e503ca) (w 0x68c348886b0056 0x67c0e7412b90de 0x23340ae88b2833f 0x8e40a8415d8b7e))) (q (q (w 0x22241e289f90df2 0x57409b905f117e 0xae4097870b033e 0x4ac0018379022e) (w 0x78208bc86f10d6 0x16fc37283790266 0x21a448483b0825f 0x8e482f886710ba)) (q (w 0x218c00186f913f2 0x2192015c6910056 0x45c348886b025e 0x27443a412f8256) (w 0x634015812f0267 0x21ac08b812b0572 0xa32015c86f0006 0x24ca08bc003138e))))))) (q (q (q (q (q (q (w 0x8ac1469291028a 0xb140f3412b8006 0xeac2bc812b1176 0xac1c5835f125e) (w 0x23042428b2e8257 0xac04280030256 0x1214966412b8066 0xc015812b117e)) (q (w 0x178c0dc83ee8257 0x29cc1dd82c10602 0x271c0a080891102 0x4ac473889d051a) (w 0xac00180070a96 0x2d3c48c8eee8257 0x271c4688089020a 0x214115828d1136))) (q (q (w 0x4be30b80030066 0xc09781931165 0x22fc44d88cc825f 0x1ada097c003025e) (w 0x185c115828d0276 0x4bc473889d113e 0xc003854b0256 0x4e40bd412b8056)) (q (w 0x14600181c500a2 0x214097c81f1221 0x21f209bc02b0066 0x20244ca89d300a2) (w 0x2c446140518006 0x2c6095802b13f2 0x2c209cc1930005 0x4e446885a100a2)))) (q (q (q (w 0xac042812b026e 0x21d2028c8710066 0xac058c461034e 0x3c0409f8258826f) (w 0xbfc3a688812312 0x185c09b889f0b42 0x152c095805111ce 0x1460158003000e)) (q (w 0x28b41dd84851109 0xe2c4eb835f0c7e 0x2232095c6910006 0x23c242883f18fe) (w 0xac042812b1182 0x16d2047c0330006 0x3d9444684e3038a 0x23f409885a113be))) (q (q (w 0x1d3c04783b508c2 0x21434886eb07be 0x23e001802b0066 0xc44d848510f9) (w 0x4c6498836e8257 0x21ec0e881378f7e 0x4ae001812b1166 0x4ae09581951379)) (q (w 0x219209ccdb51301 0x23c00181c5026e 0x23c095892910ba 0x152c11780510056) (w 0x175408b40518056 0xee403a8d6a811f 0x1be41c5892f06be 0xcc2e1854b00ba))))) (q (q (q (q (w 0x214047812f0d22 0x1d601980510056 0x136c7ec91ef04bd 0x8ac1e78aa123e2) (w 0x23e2df83790dce 0x24bc4de85791c11 0xc2a5805d0716 0xcc37580850e9e)) (q (w 0x1d4047812f07be 0x9c01980850a96 0x1d6001802b00a2 0x26f40ca81c50261) (w 0xac02885d500ea 0x291400140758006 0x136c0578002822f 0x48404740af879e))) (q (q (w 0x8ac1e784db015e 0x170c001889d043a 0x1d4058808f86f2 0xac2a5800700a2) (w 0x26540fd8138815f 0x8e419140b1812a 0x168444080b111a6 0x86c4d1889f0df2)) (q (w 0x1d404780af0bba 0x1c2a580510b86 0x146437802b0006 0x27aa03ac191153d) (w 0x70c03a408f8546 0x50c36f80fa80eb 0x2c62f38050815f 0x103a07dcdeb0065)))) (q (q (q (w 0x22cc461802f805e 0x2342090c051071e 0x214090805d025e 0xbc43f41218066) (w 0x45c498812b0b42 0xf7c02881d10f7e 0x45a017c0030242 0x2cbc0e187bf1262)) (q (w 0x2140018121005e 0x954432402f8066 0x1d44de40518a5e 0xc017809500a2) (w 0x12144de402f81f6 0xbe4358003005e 0x8ba03ac7fd10e9 0x228c3d3402f805e))) (q (q (w 0xeec5ec8501032e 0x219207dc38b0df2 0x35842d7411784fa 0x237443e8a8d038a) (w 0x24441c08429119a 0x23442c790210812 0x22cc02188c31496 0x27b46ee41218006)) (q (w 0x7142d7843b09c6 0x3ec43d412b951a 0x15e425788b50256 0xe2c6b5892f01a2) (w 0xc37c91a3158e 0xbc2a5802b0a5e 0x21d439888708257 0xbc2a5802b17fe)))))) (q (q (q (q (q (w 0xac090812b10c6 0x3ea090c02f0a96 0x35ac1c58717095e 0x3e5c25040fb8df2) (w 0x21c43a0849d0312 0x2ffc33888750abe 0x355c050846d0196 0x4542a5802b061e)) (q (w 0x429a095c02f1ce6 0x14d423c86bd0bde 0x25a43ae8a8f002a 0xfa40dc8f3e825f) (w 0x14b40508d3b17b2 0x2867398129076a 0x277c050812f10cd 0x4a44b283b50a5a))) (q (q (w 0xac1878d571ce6 0x2f62050c02f0a96 0x19cc00e8199025e 0x4ac43489650142) (w 0x277c73981210252 0x152c015830f1aae 0x7601783b50a5a 0x1bfc5e183b7229d)) (q (w 0x1d743f885190c76 0x4d42dd8f2b0832 0x355c296801d10d2 0xc0b0830f076a) (w 0xbc2a5802b0242 0x7608b886510c6 0x2862be857b193d 0xf1446e825d141d)))) (q (q (q (w 0x45e0018095005e 0xc04a8ceb10b9 0x152c0158117005e 0x4cc0014117805e) (w 0x14da095c02f0243 0x14343eb857d14ba 0x1b1c197838704de 0xd2c2cd85eb0252)) (q (w 0x152c1e28955141e 0x27e437c830f1aae 0x2af40884129805e 0x50c49e804d003e) (w 0x217454686190606 0xc0e8802f0162 0xac08b812b0252 0x218c00e802f0a96))) (q (q (w 0xe040d28870803b 0x26144f78bd905b6 0x1ba4432887522a2 0x25480b81b30292) (w 0x136001802f003a 0x13448c8bd910c9 0x7404a90170366 0x405c8a6802f0006)) (q (w 0xbc001801d012a 0x156c5e0886c809b 0x12844348b4b17de 0x207c0d284290e82) (w 0x6e41f5882d0702 0x3a3c1dd8867104e 0xbc0a482fb0dd2 0x2bda058c003003a))))) (q (q (q (q (w 0x740a486e91b56 0x219208bc02f0006 0x21c2026c04d0162 0x2c64f7882705b6) (w 0x13405889831199 0xbec08b90170366 0xac001801d0292 0x405a015c02f0a96)) (q (w 0xc00e8117229a 0x405a015c02b005e 0xbc00181d1022e 0x21ba00ec02b003a) (w 0x74431886520a2 0x74161844a8057 0x1284282874e805f 0x1bac56785b10b5e))) (q (q (w 0x1360018a8d0066 0x207c01780fb10e9 0x218c8a383b2805f 0x52a058c85d003a) (w 0x5e4041807780ee 0x21ba041c0030292 0x3abc5d840fb933a 0x31477341178006)) (q (w 0x274c7cf8111004a 0x1ba47478f7d022e 0x454441380830292 0x7400183bb16ca) (w 0xc00f8076818b 0x45444138083018a 0x2c400e83bb16ca 0xaa03bc85d0006)))) (q (q (q (w 0xae001807720be 0x3a3c026857911f1 0x50c40f802b0dd2 0x1360018077038a) (w 0x3b7c3f091b30185 0x241c48789a10616 0x71400e81790ae6 0x50c3748e8f1f3e)) (q (w 0x20e0018c570db6 0x6bc4c384dd1589 0x2c67cf89a11dbe 0x3df426080b32321) (w 0x44400f80b10c5e 0x3a3c36d80831762 0x1ba46488f9f18ae 0x50c546804d0056))) (q (q (w 0x219403b8003038a 0x19cc033801c8057 0xc4ca802a809b 0x21c4026886e80cf) (w 0x22f203bc067009b 0x21c403b887b021e 0x27400e8ae100ce 0x3a03bc02b0006)) (q (w 0xc73f8809185a 0x34b2041cf711dc2 0x2232058c927022a 0x2c41e288851c3a) (w 0x21c44d785710812 0xc04e801d0106 0x1dc7b88ee10056 0x22ec51692a48107)))))))) (q (q (q (q (q (w 0x75403389af0ae2 0xc01583df0106 0x1dc7b88ee1003a 0xc0e8880080cf) (w 0x218a033c0670056 0x2a340ac8459009a 0x136015800300ce 0x1b7c02680910181)) (q (w 0xc03381430386 0x1cf47f4404d8056 0x1de495801c80cf 0x50c00e804d00cd) (w 0x21bc01580030386 0x249a033c86300ee 0x19a03bc11501d6 0x42f203bc077217a))) (q (q (w 0xc03380770286 0x20e22f8a8c80ef 0x4512048c1210055 0x249c1e085a3025a) (w 0x22241a690a1078a 0x748a38b81061e 0x16c42bc83c0813b 0x1d3442e90a1069a)) (q (w 0xc3c4349147013a 0xac0e8801d1702 0x27600180770122 0x249c59e81ed2011) (w 0xf142d1859b0732 0x7402688d31102 0xc03b809100ce 0x17c43f40b1813a)))) (q (q (q (w 0x152c00181610552 0x27403385e7009a 0x17e048801d0162 0x2764aa84d31a89) (w 0x1b9474780830941 0x21c2058c0030286 0x19c05884b50e9a 0xac001805f0386)) (q (w 0x38d41de87ba8167 0x2cac85086f9013a 0x2afc05885130946 0x17c0ca80b310d2) (w 0xc03b80911702 0x1b942f3801d0a96 0x36a02fc86300ce 0xbdc56e84a10146))) (q (q (w 0xacc0a98cad08be 0x26c0078f7d15f2 0x3a3c598817f1322 0xac026801d03a2) (w 0xc02f81490dd2 0x20641928892809b 0xac1e881490386 0xae02f8003009a)) (q (w 0x21aa026c03303fe 0x468c463405f8056 0x218c02680510056 0x19e0c9887080a3) (w 0x2ec43340778006 0x24420783068123 0x745528b810a5e 0x13402f80770006))))) (q (q (q (q (w 0xce2028c86300a2 0x1441174077a10e 0x3e8c5d440518056 0x1bc0f340919b16) (w 0x17c00e8d9303b2 0x9c433804d0716 0xdec44b409b8006 0x217431e886f0b4e)) (q (w 0xbc4eb806f0af2 0x26c413850f125e 0x74013887110ce 0xe2c019805f010a) (w 0x1a244368003009a 0x2de2017c04d003a 0x741c58c030336 0x9c43386690486))) (q (q (w 0xe2c0178c0300aa 0x58437583df009a 0xbe019801d0006 0x3fc4f98e9b1219) (w 0xbc0338864809b 0x13443380770006 0xc017901503fe 0x17c00380510056)) (q (w 0x1c4348033003a 0x35bc437400380be 0x28644908aa6803b 0x148c013810703f2) (w 0x3a015c0031392 0x1b9470f845f0aba 0xce3398de0805f 0x1360018b5510e9)))) (q (q (q (w 0x9c293405183fe 0x1da444540558006 0x23cc0488aaf153a 0xc43581070b1e) (w 0x13643a804d00a2 0x9c4028c0031485 0xcac26b87031bc6 0xc37285bf16b2)) (q (w 0xfc706923e80bf 0x30bc1a7867706ca 0x20e47338597203e 0xb5c5608127076a) (w 0x183c5938046807f 0x19e00185bf084e 0x39e4248897b1e19 0x80c2ea86b30976))) (q (q (w 0x7e437285bf06f2 0x204246406f8006 0x109c0d4862908b6 0x4544ce40778006) (w 0x20633983b51072 0x1052026c04d1081 0x21ba048c9c31396 0x217451f809b8102)) (w 0x35d4793854910e2 0x1cc400185230a5e 0x28e0268875013b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,968386083561070751),(3,712789),(4,100609676443681),(6,1121514516997365801),(9,1044962121573015711),(11,14294892616),(12,1040449724912754728),(14,1035946116157726761),(19,125908377215129),(20,2040039),(21,1031442526463270952),(22,127008962437172),(23,8523364151436311208068),(24,132506520821961),(25,508963387104223273),(27,382833457862197267),(29,27203708975713413388025872),(30,8892402627796627103784),(31,4169356009563759124505),(32,1085473625350733969),(33,14430150857),(34,70124560519167615516966952),(35,70126147105815334437290036),(36,626467785988650778932023001289),(37,569517405213632626800811302953),(38,125908376584216),(40,1108009767845683387),(41,70126183936238790938525736),(42,1121522215592321177),(44,106115153920072),(46,963870384137904182),(47,8892371100950437994536),(48,1044962121573015735),(49,72241878047170419706224817),(50,1080990919531618505),(51,9298240004069145616585),(55,623994323872435740879917424680),(57,8523364151433089925252),(58,8322490455),(59,1031442526463664168),(60,8523364123394603802664),(62,9187527988037794652313),(63,1139528361791397952),(64,968336049204371511),(65,1040449725315408025),(66,139102516093015),(67,905303799182205062),(68,84121834528808),(69,309515538814257543411032080430),(70,110510717607976),(71,33854018585810625662386215),(72,8449577176789129003048),(73,110510650499112),(74,110511187370024),(75,12953264180),(76,495228912380657396922425835560),(77,1035946119379034167),(78,9335020892319268659225),(79,558512881160020009),(80,4612104900477438115870),(81,8449577176785169686583),(82,1040449723704688772),(83,968358042658816132),(84,108310284689493),(85,8892285517155562684446),(86,9445295977820555059233),(87,9076766470348660269209),(90,1480759518735630159382039777918980),(91,68177841938519),(92,309519165370229344977742381060),(94,2535578530157792087139863077527574),(95,9445818460257509826713),(100,900781502957617206),(101,272377941655803012768088834092),(102,9335020885173718286390),(104,905323586431647798),(105,14430052436),(106,6493907013966452817953),(107,4612194986215491715130),(108,1108003719927185540),(110,1787959291387576345),(111,563017030543646797),(112,36876369830154420143587344),(113,1270064574955216919),(115,70126220496422627613007897),(116,13489586260),(117,10603716663),(118,463918594066292761),(119,626470506219318860588716105780),(120,106110388863030),(121,8892362086053661843602),(122,8523427206779434082451),(123,6752071343060437098569),(124,14161494171),(125,1035946121862455358),(126,84122639949876),(128,117107988783156),(129,84122639835188),(130,1044926384022028328),(131,117108257234996),(132,117107988668468),(133,8449577165794013380660),(134,16980123703),(137,2068966729309031234143860690321414),(142,76473081454778371885309977),(146,2080579592),(150,1787959290716413956),(169,968380035039068307),(172,132504641609887),(173,37480869755063016953872390),(175,563012082741207095),(178,1121506265894813760),(179,8486060786787486957640),(185,2039932),(186,7859002109165579575348),(187,1139545960085102738),(193,60752654893663379243139126),(195,1139543212849668297),(196,17181941979),(197,609131486839204220631032995848),(199,5192905997880644498999327881298070),(206,8892371093252916584488),(208,990909028292042804),(210,139104395829436),(213,1080982115585785928),(214,77380587593330981109792808),(218,1153038616085667999),(222,2535462151099381950183547049541648),(224,7932816108158431928453),(227,9335137996364336078903),(230,563017030409297997),(239,1040449724912705576),(248,95118829191208),(250,72845897883789157422342169),(251,90718635196456),(252,125905154768936),(254,1031430429486719028),(255,117662039375993),(256,125905155432500),(257,1062976521021718568),(258,1026915284114505769),(262,418877101442629640),(266,70126183859674299409661992),(268,463910897484816391),(269,116556554731584),(271,1031441424602669108),(272,86871619674145),(273,100617059360808),(274,96218475716648),(275,127005338427432),(276,100616522227752),(277,127005875298344),(279,1753300),(282,819750800901324841),(283,1035923583015108649),(294,84121834545192),(295,4990049712076604849407683971981462),(297,1049422835011190824),(299,792724804889280552),(300,1044931881714614312),(304,1044931881580167208),(305,1040449723704950919),(306,1040449724912566312),(308,220455974060076),(310,968386083561070739),(315,62129789444141),(319,68727664771117),(320,139101643276352),(322,968330548894687273),(323,118211794616350),(324,1153042464846127134),(327,8892235963819927584808),(328,9335137996365008281776),(329,508967235394977837),(333,3691388975),(334,33854018585804027250221100),(338,35737819283488),(339,2398337962552636727321),(343,77380587633869974691758132),(349,486444291267928137),(350,1044962121573015685),(356,35737282273297),(359,12953329694),(361,1135039063399112893),(364,4868350293625306349178532969783313),(366,7932924208294994952351),(369,136902687457344),(370,106114751782952),(371,52896408282395678191190056),(372,132503030849576),(373,10133643272),(376,76171182140342293417566248),(377,4169428082003217555481),(378,132503030833192),(380,4132570628148563394604),(381,84122707042344),(383,132504104607784),(384,132503030603816),(396,486445391383535689),(398,12282388532),(399,12550823988),(400,12013690932),(403,1035896641355784247),(404,309510702373046261654355296300),(405,1085494519158989007),(410,30239120154646),(411,103366039732276),(413,97867541938228),(414,846774597487591476),(415,103365100077108),(426,104465886920854),(430,1107989974219931700),(433,12953510012),(434,33539064520726),(437,1107986123714625588),(440,9445818439364641030196),(444,128108608659496),(458,4575067281746565644332),(459,106115557187636),(461,139100906020916),(462,9076667382909312073768),(463,563012082741207105),(465,139100905906228),(466,2271877490820774509193168880713744),(468,1085473625350602804),(485,1085498367583903945),(490,626470506182461405077612863513),(492,896272954856759337),(505,90170222338100),(506,62129319690278),(514,1121528256127303704),(518,563005483926495240),(532,1139543211306033340),(536,72846340952475784269037701),(540,1031427681042202664),(542,9076870067983295496291),(548,8560329629548272869401),(553,1121506263210393624),(554,104465886683271),(564,562999437082345532),(565,252566972018359216770139103300),(567,67077793103919),(571,6612318096553315727870111797805062),(576,138003139313814),(579,1842040971433844782),(580,8892312538760978399368),(581,35738289020960),(588,224306412503116),(589,495442692818870327),(590,132506789158952),(595,68724644716614),(598,302091223272010553594334265388),(601,309519165702374333741468598316),(602,17181548704),(604,70126110248358183530209478),(606,135254359924883),(607,1080932636958400567),(612,3726625152293264719880),(616,4169319985165457760281),(623,1787969185918369801),(624,37783064393052364340650006),(630,12839496876388197695548),(638,8892371093253319286929),(640,27381039135),(641,68727060881470),(668,8322023478),(669,20771662165439751099645084773223088172),(670,37783433377477285139619905),(671,968382782542872628),(672,4612194984565687361601),(674,8486326501365263294537),(676,81922609545268),(678,136903627317395),(683,7932969247040047595572),(684,14430027926),(694,9076766458802043297844),(695,4021678473083544305710),(698,4612100384781706362926),(699,508963387104223254),(709,136905708314664),(710,9335043396577402855492),(713,10268180532),(724,55529901105197),(726,37480722248666069948809260),(729,8412674674293281439876),(736,9224480048822248685746),(745,968330548424810527),(748,74356870965618727242055812),(764,6567730009708702474301),(765,136896043286582),(766,56631627276335),(769,1026937826451808308),(771,55531042119757),(774,959370085461598260),(777,8523364151435908800644),(779,132506789404712),(781,103366039478324),(782,128108608430120),(785,132506789388328),(787,136904835899432),(788,128108474212392),(789,1121483172929060888),(792,77380587593332633129156772),(794,8855486620552901754921),(796,9150666052579047833641),(797,549493036313665555),(801,1153054010053484689),(814,549501280100622344),(815,328793011448389649),(817,463926289104052231),(818,9335097462319832473640),(819,1031430430359216180),(820,9150616447001911697425),(821,9076829514694921470004),(826,463918595274367001),(832,56628003282952),(835,1035945570361876582),(839,382849953690755077),(850,7822320286348798533641),(851,77380587570808036982833302),(854,309516142465384498046771232799),(857,8560320698773867495464),(870,716156463525994536),(878,7084238830028674629696),(888,9445854479157917065268),(891,959370087005102132),(894,563003834994483255),(899,16712081448),(900,76473007717344430653481012),(909,120960910434464),(910,76473450461726246140805320),(915,562985690569449504),(920,16980517077),(922,103914653884478),(938,216055242866692),(939,218254266122244),(940,16980295801),(941,213858904293420),(942,222652312633348),(944,224851335888900),(945,4612190477665109000252),(949,132504104460340),(954,4612077873380773568558),(957,3350811),(961,3318049),(962,3350817),(965,3252517),(976,217707194990636),(978,222105241501740),(979,224854020571180),(982,2271810629665761341916591599796233),(984,216060075294796),(985,558497487125069900),(993,3252549),(994,8560329629548071542809),(998,3252551),(999,3285319),(1002,222657145061452),(1004,217709342736460),(1005,218259904036963),(1006,224307217989731),(1007,216060880781411),(1011,222108194734179),(1025,1824008432324231172),(1037,136903627710504),(1045,138005219827862),(1052,60477502054422),(1054,16980517069),(1058,1108003719860109457),(1059,1044961021926613044),(1068,136896043286552),(1071,132503634845736),(1084,8892267502764704342056),(1096,14430027955),(1098,418884249207865420),(1100,689131016531509288),(1104,84122371399732),(1105,563017027993190445),(1106,139102651064503),(1108,16712081591),(1109,1121500773102043188),(1111,968341547232583703),(1112,508942495711961105),(1140,116556286443604),(1156,563012081533165641),(1165,67077793439806),(1166,132505446916256),(1168,135800693096500),(1169,67624126308374),(1174,84122639843380),(1175,8389361724),(1178,8523364136589279526952),(1181,1134995625105424414),(1183,37782732347149391365619756),(1184,103366375276596),(1185,405371250698453022),(1187,689133215487098910),(1188,1035946123473510441),(1191,136904567349288),(1192,623994323872435739229776412712),(1193,140751381520544),(1194,8389509182),(1195,33854018585793031328595999),(1196,16980582613),(1198,212949263467218826628199448582),(1199,76171514195260164309327924),(1200,212942311368808125136680042500),(1201,463926289976598566),(1206,216195324518277127),(1207,60476830769177),(1209,1031442526463230085),(1210,3320765255823988736044),(1211,17181909207),(1213,117110606028852),(1219,7932955736241568268447),(1222,495452588758982663),(1223,62127776047141),(1225,70126110207819738898407560),(1227,69521167628617262470258838),(1228,74356870952117822689525892),(1236,106115557081140),(1238,55314481129413839055151174),(1241,14832607357),(1244,8523377664984375509140),(1246,1294423),(1248,118207768879236),(1249,968374534258720808),(1251,100615582834820),(1252,8449577176787116400692),(1253,117107988676660),(1258,4612235519709502054408),(1259,8389492796),(1260,15906349181),(1262,35737819299878),(1264,33551454891329966674599942),(1265,4888650045273899197649841059971124),(1266,563006032876896311),(1267,574473397053909695616869638196),(1268,626470506440724837014913581108),(1271,35737349390367),(1272,1031422181471461428),(1274,959382182505422900),(1275,139100905914420),(1277,136904567087144),(1278,2535548814156867580247910194921476),(1279,309519165296541460521439150126),(1280,14942317610001244405764),(1281,846760851511083048),(1282,824246153117745284),(1283,9298194932881452474438),(1284,968391031027605556),(1285,623991300413715605804110127129),(1289,563012082606973001),(1290,1085494519158989001),(1291,9076662876008936013876),(1296,8389492828),(1297,6644473924),(1298,1153060604707446836),(1302,8855464076159572877366),(1304,563017031214440493),(1307,563012080190849079),(1308,454914145604223049),(1309,130300517498972),(1311,1040449725516734599),(1315,70126183859667699789512744),(1316,136905372770519),(1319,30239925461017),(1322,33854018585804027250196524),(1324,277332120254906584634660798468),(1325,8412616117598292582454),(1326,68727664648261),(1328,9076622338665963839638),(1329,8892375573758436868136),(1330,1107986125392363572),(1331,328789163828887577),(1332,1031422181135917108),(1334,17180631073),(1335,70126147164364328548991125),(1337,8892371075659052679208),(1339,67627213692996),(1341,125352715100269),(1342,609139345632466079588280598568),(1345,900788652534964309),(1346,124807187562548),(1348,30238717501465),(1350,118210788843673),(1352,3800308532600386084889),(1353,30239120154649),(1355,33853944789828779494457388),(1361,391851654649405462),(1369,22541666271237),(1370,131945757810729),(1372,609136623999638260204197675048),(1373,968334399936847913),(1375,1108003719927292057),(1377,135254360367254),(1379,68726389481519),(1381,138551351550127),(1385,1044961018638082147),(1386,118211795779732),(1389,968387183005393049),(1394,106115556671540),(1396,1153054010053763231),(1397,1121500773101920308),(1398,105565935476894),(1401,16711868609),(1402,68727060938853),(1404,118210789040275),(1405,118209782145156),(1406,995412629731786900),(1407,900799093062967305),(1408,141303418421312),(1410,7933059301438864654366),(1411,1107994922022486151),(1413,4095641104608263618604),(1415,1139511322648936488),(1417,9076662876009137332276),(1418,495452588557656105),(1419,508963387439767593),(1420,1153041365803983001),(1422,2287643987311497232388),(1424,62129655570480),(1425,62129319755838),(1428,140753663287456),(1430,4990062091780815136696132941717512),(1432,87971199107205),(1433,62127776178221),(1434,97926681120450758465617924),(1435,819690320177823768),(1438,127008022667396),(1440,109408319979558),(1443,8707908163809546305621),(1445,9445872513900143747260),(1446,1080990368634101844),(1448,968358592548855860),(1449,8560320664683168890965),(1450,1139528917520162868),(1451,8560194579840212541480),(1452,1085494519158644788),(1453,68916188110876350577016884),(1458,292768063391260689),(1459,103366643712052),(1461,594281042772628935630511308840),(1463,864796144500588702),(1465,9298023791149689307191),(1466,9076766462650870865972),(1467,9335183005420361007156),(1470,2535603291679657116643798167175212),(1471,69519064258370819819208727),(1473,1026875694917255192),(1474,1157546610537955464),(1475,3800358072196287201305),(1477,990910129816936500),(1478,56631627399206),(1479,968361891083739188),(1480,1139540462862303355),(1482,127008023134415),(1484,16711688375),(1489,117111142899764),(1491,968391031631585332),(1495,16712081637),(1497,4575301488171192819785),(1500,968374535332282392),(1502,936859236566106183),(1506,9298185943824139460677),(1507,118210453495967),(1509,135802303840308),(1511,16712007895),(1512,16712081609),(1514,125908377247892),(1515,1031424930250530868),(1516,35738154696735),(1520,140753663336608),(1522,508942495712010257),(1526,125908779966665),(1529,79169199546393),(1530,1153054010523197585),(1532,77380513806358535904559166),(1533,508942494772486169),(1534,127008022716548),(1537,508942496047636512),(1538,3136320334185749331972),(1545,2072790),(1546,91812442480676),(1548,1787959290313760772),(1549,508963389520142377),(1557,745557),(1559,34088551653395),(1561,508929300431577105),(1562,4501460462632102674469),(1563,17594266624019),(1564,283760315320401964),(1566,968361341193601156),(1570,1085494519158907076),(1573,74659729681894429093560372),(1577,15089684372816524361732),(1578,3726625152843020312601),(1582,1787951594202193945),(1583,40134926139417),(1584,118210855485512),(1586,279253416822431769),(1587,118210990170247),(1589,68727060865084),(1591,2361457992901419450412),(1592,62127776325680),(1594,68727060865116),(1595,905311496703254580),(1596,8187682863),(1597,77380144848943668265959486),(1598,4132476041012858945552),(1601,626466878298031200566765748248),(1602,633901773564598933445542281278),(1603,277317913642401565425711497232),(1604,127008023134409),(1605,981902929958609095),(1606,807167736395659413863899660294),(1607,22542136057861),(1608,118211795673247),(1610,463909248888660009),(1611,68726255427661),(1613,98531217821736868141146180),(1615,4612091389677952024606),(1618,59380540940356),(1619,475422778704764485921533329460),(1621,55531578957860),(1622,118209782268051),(1624,307039658735700300257789886542),(1629,4169256924873459228697),(1631,68723839295520),(1632,562985691508899871),(1633,247720521641435143),(1638,120410818682932),(1640,9076694401206528942132),(1646,7382483003),(1647,33853944789827131569438764),(1649,9445818460806795624557),(1651,68727060881509),(1652,116561655931021),(1656,6107603012),(1657,105015642783903),(1658,12819341489),(1659,64987548150027427373047942),(1661,9445872508950931685428),(1667,8412674679794329354372),(1668,9076843046387409870887),(1669,9445872508951535780027),(1670,70126147164345635039248436),(1671,116009483796532),(1672,74356870952107377262002322),(1673,14646899459703970086918),(1675,109953914503193),(1676,68727060938860),(1677,67624327634982),(1680,55531511914569),(1684,103364361871412),(1688,5302198280),(1690,463901000940642329),(1691,70126110207823587592184006),(1694,508966138433806377),(1697,968336049204289577),(1698,387356302433157150),(1699,37783064352511172675223568),(1700,5302198340),(1704,68726255534125),(1705,1787951594135035921),(1706,1139543211641135249),(1714,342308209048150041),(1715,88255311515560969450618884),(1716,55531511914501),(1719,968330549096013865),(1722,35737819144217),(1724,62265583384414002768642182),(1725,8080394567646404829328),(1756,87971199090823),(1772,499947391085232153),(1776,495452588222111785),(1777,1031444175731146949),(1779,508946894630887441),(1790,35737819299862),(1793,120960574963845),(1797,140753663393993),(1798,2292135137996457094706871322853380),(1799,1139543211641143441),(1800,32989308706842),(1807,1040449725516685447),(1819,549501283858915383),(1821,135254360342663),(1822,118211392774279),(1823,136903627808903),(1828,936859236566360199),(1830,37782068178787746623897644),(1836,35738154688537),(1843,35738154885168),(1852,1135039063399170237),(1859,3800421132487614603289),(1860,118210788794503),(1863,135254628819094),(1870,391835709717291015),(1871,1139543212245614780),(1876,108312164221061),(1878,16712007863),(1879,118211795673241),(1889,71637415128354257066598598),(1890,127008022642820),(1898,3320765255824324354092),(1904,14631444681),(1907,118210789040281),(1911,14832083004),(1939,139102651064468),(1942,463893304023654407),(1949,47833453633555),(1952,33539064520742),(1956,47832447000584),(1965,563017029335531597),(1966,88255274414892394825711620),(1972,14429773959),(1973,14429528199),(1976,127008291610825),(1977,60477300727830),(1979,46734747738117),(1980,391854952915779628),(1982,14631444625),(1988,30829305680793252013326340),(2007,418884249006489676),(2012,7584186447),(2020,27203967239142594794635270),(2031,9076870068535266394247),(2032,869294794445602846),(2043,37783101318059662709833774),(2045,463901001410486280),(2061,35737349382169),(2063,391851654649405465),(2066,139102651064453),(2072,463918594737496105),(2073,55531914371117),(2080,68726725238869),(2082,328789163828871193),(2089,563012082741026871),(2098,17531453733450004876681220),(2104,563005484866117705),(2107,2662693),(2108,454917444138770437),(2112,7382507579),(2118,7583948848),(2119,360328106927792153),(2121,14646962515047495122948),(2123,508942496182009897),(2124,8389492827),(2130,563012080190865453),(2131,67077591801911),(2134,105007723020320),(2136,563017031214809165),(2137,222105711403052),(2138,51132995616845),(2142,127008023158934),(2147,67627347927078),(2158,37936372719621),(2159,47834259382294),(2165,563017030409134125),(2173,68726725025851),(2178,77380144848943670346776751),(2182,1819484489450373164),(2184,1139543212245459120),(2193,88520953937936),(2207,16175022289),(2209,13429788191944442880044),(2210,1783494178157273166),(2215,558495837522116686),(2216,10805780496),(2231,508966136890007593),(2233,382846105198592005),(2235,67077793480751),(2238,508963389319077961),(2241,12483657775),(2248,16980353230),(2250,62129655259183),(2252,8486186883178939596824),(2258,1112516666678870180),(2259,9076694401208206639236),(2262,37782363340203724858834988),(2296,74357793388417197140197542),(2297,8523265057399156080806),(2303,1085498917339480236),(2314,3320765255824458637356),(2323,328789163828887559),(2325,16980582615),(2326,7382458423),(2339,292756517445353489),(2342,1783455692431409196),(2345,109408789782566),(2351,1736791),(2361,103908211154969),(2392,3800484190580187258921),(2401,3800421132488487018521),(2404,35737282355232),(2410,1044961022799544429),(2426,3800421132488285806633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d4058c10d10c9 0x242051c0a30167 0x28c43180918006 0x21643a808510d6) (w 0x109c31491a51571 0xc21c831d03f2 0x2ee01888668147 0x1ce291843300e5)) (q (w 0x4040b386e502ed 0x236c1408f270102 0x21d429780bb0086 0x10c06640c18006) (w 0x30643a852f0182 0x21d2061cab50549 0x3ec43840c58e62 0x35d4793811d160a))) (q (q (w 0x2c4066c003076a 0x214060804d10ea 0x2294431404d818a 0x1360ff8875009a) (w 0x21ca006c00d0bb1 0x4244b94085929e 0x13602688728163 0x7e43a086230c61)) (q (w 0xe6c68540c18006 0x256402640db8006 0x74c04c404d90ea 0x211c12c821504c2) (w 0x188c17f874d17c2 0xac03b81f900be 0x13c0be402b8006 0xa0c007824d04ae)))) (q (q (q (w 0x27d418f83a70866 0xcfc687833b07e6 0x7e4026870b020e 0x11a02fc8410006) (w 0x18a4023cbed1dc2 0x210203bc003084e 0xc02f8099812e 0x3ee1d583d880bf)) (q (w 0x3c07a802f1bc5 0x272450485231c3e 0x21ac00e802f8006 0x3ec4cb401d80be) (w 0x270443e8559038a 0x272401788cb0ba6 0x9c02f801d118e 0x75c19e401d8006))) (q (q (w 0x82c4ee8245061a 0xe041c2829d14aa 0x255481887631146 0x9e00183b50df2) (w 0x333425084c70d22 0xc026810717aa 0xe147fb86a0805f 0xb5c1f78e67015a)) (q (w 0x255401385970cf2 0x131c385802f0e9e 0x41c5ea8ccd0942 0x9e00183b5009a) (w 0x15e449783810c19 0x71402684f90b5e 0x333425085a110fa 0xbe001810717aa))))) (q (q (q (q (w 0x16d433484fb1061 0x714017874f119a 0x9c36e85a110fa 0x746668bd50942) (w 0x1c2c29785c3020e 0x2104001805f009a 0x740018098803b 0x80c16985e0803b)) (q (w 0x7e4026870b06f2 0xb944d440278006 0x3dac7b48bcb04ae 0x4432017c0031c76) (w 0x17e1a7834b0416 0x26619081010675 0xbfc13080571e91 0x3d600181f90c46))) (q (q (w 0x14bc05d81ab11e1 0x18f484c8c9e81f7 0x1b2c21d85df094e 0x4544358ac30ab2) (w 0xed46ba88a3017a 0x13407d81f90df2 0x2fca07fc0030c46 0x21ac42e886f00f2)) (q (w 0xd24186833d0a92 0x295414e82a3054a 0x3fc3b18381070a 0x228c6ba81f90a5e) (w 0x1be485384d3076a 0x1e64388003009a 0x166c2f784a70749 0x25bc549865f0b46)))) (q (q (q (w 0x7403c886481ff 0x2b0c4e5892080f3 0xc058410f8006 0x43c0a6800f0163) (w 0x23fc07f8889005e 0x21ac291802b00de 0x14bc2e180fb00f2 0x741a0804d0e16)) (q (w 0x2362015c00303f2 0x1124551834f0bde 0x49c37c83b5214e 0x188c07a88c300f3) (w 0x236a07dc04d0062 0x278207dc0fb00ee 0x228c1a78315088a 0xed48538dfd1546))) (q (q (w 0x3fe09386f90cea 0x3d4432804d01f6 0xae00e802b10e2 0x426431e820310dd) (w 0x121c33b87ff0b4a 0x429c6ba850308de 0x7e437c83b5146e 0x150a07ac003009a)) (q (w 0x148c2bc802f0a92 0x14bc432886b0aea 0x7e428183c30006 0xbe00180f5009a) (w 0x2194437806f10d5 0x1a44017804d0e16 0xde446c402f81ea 0x49c07f857700f2)))))) (q (q (q (q (q (w 0x1be026802f00ee 0x12ec1d582f107f9 0x80c3e280270d66 0x57c46c85bf06f2) (w 0x1c2c461887f0396 0x1bc348807703f2 0xc017804d0b42 0x21bc1bc80e6804f)) (q (w 0xbc0138675009a 0x262013c01d0056 0x133c4ae402b8006 0x236464a92c9197e) (w 0xbe661872718be 0x1be49648cbf0959 0xbc2f3872700df 0xbe438804d0062))) (q (q (w 0xc5438b8a970e29 0xf941f383490d7e 0x2e1c7fd82750586 0x219c43780710426) (w 0x29541058a6680ef 0x34c4451838507ce 0x1be41da89e5214e 0x1dc2f3886700e2)) (q (w 0x21c402685c30062 0xc9c026402f805e 0x134385806680ef 0x2b5451f85488133) (w 0x21ac42e852300e6 0x219c82281d70056 0xb5c65d80770132 0x9c297802f0d22)))) (q (q (q (w 0x2362017c003003a 0xc407680790c16 0xfc4384073809a 0x3a1c437407380e6) (w 0x1dc305844880ef 0xbc01f887100e6 0x21c2017c027003a 0x9d4643403f8176)) (q (w 0x84c5c38ffb0d02 0x41dc20f407380e2 0x423c00d8a5d1eba 0x2e1c7fd8073019e) (w 0xc37c80710426 0x1ce62f803e8037 0x1cc0d9891d10c9 0x6e00d8c5e80e7))) (q (q (w 0x2ff2039c07310e1 0x2b4c2f940798162 0x2e1c33981d71a32 0x134039886f0426) (w 0x5c23686910c72 0x74013802f00e6 0x49403c885c80e7 0x5c039886b00e2)) (q (w 0x832039c01d004e 0x423a03ccfaf14ba 0x9fc66f84a914ba 0x34c403c86f91442) (w 0x14bc2e1803f00e2 0x26602685970df2 0x1c2c437806710cd 0x13407680990d22))))) (q (q (q (q (w 0x5b44ea803a80cf 0x167403380710cd2 0x1be42d085970132 0x1cc093802f004e) (w 0x17a00ec04d003a 0x3a013c7d51daa 0x3abc420402f82ae 0x17e7fb916e8077)) (q (w 0x68200ec01d10c5 0x210400186f71366 0x4b52033c04d003a 0x18e42048d190b72) (w 0x179c961867322fa 0x33d422a407388da 0x2661148259020a 0x21c2048c09110d5))) (q (q (w 0x28c43380910a8a 0x188c026802d0452 0x87c015800f0132 0xc0fc8439063a) (w 0xc0048c5e8123 0x54c10f802e8133 0x21ac43281fd0aae 0x5c04c8003063a)) (q (w 0x5e033801d0122 0xbe4978a9713ad 0xb401f839f10dd 0x230a01fc003009a) (w 0x28e348803100b2 0x392422a8bbd1359 0x2e8c770821f001e 0x21942138bed0cce)))) (q (q (q (w 0xb4026886710de 0x28c4388003063a 0xfe00e8017007e 0x21c462f81b30751) (w 0x21ba051c00310ca 0xc348802d00e6 0x5c01f80990146 0x134033801d0122)) (q (w 0x38fc61e855a802f 0x1ce41e2862b003b 0x1b8429186f90ce6 0x2cdc524840510b2) (w 0xc00b80b1009a 0x19e5248016807f 0x212442a8e3710ad 0x1cc2a680d880e7))) (q (q (w 0xa402686f900ce 0x5c37085230162 0x218a01fc86b007e 0x3c25e82210186) (w 0x1b840b08a491c7e 0x19e00b80b1129e 0x2b2c73c86a90429 0x1b2c8d285df085a)) (q (w 0x189c2c58bcb0dea 0xa4026870b03f2 0x21aa039c003002e 0x112033c03f00ce) (w 0x1bd45e583fb072e 0x3c022c0030de6 0x189c01588c7108e 0xc00b81f9129e))))))) (q (q (q (q (q (q (w 0x2a4c00e885c8147 0x5c05886e10a46 0x5c014886f0426 0x218c03380a3007e) (w 0xf7c039401d90d6 0x1d1c3788840807f 0x3a1c43340678006 0x74033886f0147)) (q (w 0x5c018803f0052 0x109c31280468063 0x13201fc003002e 0xa44378031097e) (w 0x114a018c863002e 0x5c026870b12be 0x11403940478006 0x211c0fc802b001e))) (q (q (w 0xae00180170c4e 0x5c026870b12bd 0x2ebc00b40458006 0x110c58b840480cf) (w 0xac00b804710b2 0xfc461404780ce 0x3a1c0228866807f 0xac00e804700ce)) (q (w 0x5c014886f0062 0x344fd401d90c6 0xc7410f86e310d6 0x3600e8003002e) (w 0x2442b8c5f11b5 0x2814455402b8006 0xeac43f803195d6 0xa446c85030b42)))) (q (q (q (w 0xc442140478006 0x215428185a10756 0x11c62f80030052 0x87c006802b0012) (w 0x1540338045063a 0x74048804d002e 0x2e64466402b8006 0x13407b803e8063)) (q (w 0x19c018800d0bf6 0x5c00e83410056 0x3600b801d1732 0x158200bcb531441) (w 0x291a00eca6f0dae 0x3a22015c00f0112 0x18a404a802b00a6 0x27dc5b382708063))) (q (q (w 0x9840828a25044a 0x27da01fc003049a 0x2245018105044e 0xfcc01f800f0056) (w 0x34434403f8006 0x11e0018592808b 0x1afc86387330691 0x1561128104809b)) (q (w 0x2d1a033c00d24bd 0x19c43540739476 0x344f3833e8113 0x1ec04340918006) (w 0x21e0018ae480f7 0x9c434189e90eb1 0x3443a874101b6 0xcda058c00316b2))))) (q (q (q (q (w 0xc19d40bb8006 0x33e001835c8187 0xcfa06cc0030679 0xc07e40e78006) (w 0x3d6001810081db 0x42207bc0030205 0xc1c840fb8006 0x3fe00181ea81fb)) (q (w 0xc7a080c0030639 0xc1cd41038006 0x43e00181ee8213 0xe8a088c0030401) (w 0xc4a041178006 0x4860018a08823b 0x2892094c00306e1 0xc4fb412b8006))) (q (q (w 0x4c60018a64825f 0x2a12099c00314d1 0xc15741358006 0x4e60018602826f) (w 0x186a09dc0030729 0xc5a8413f8006 0x5160018b5a8283 0x2e3a0a5c0031715)) (q (w 0xc5eb41518006 0x5760018b7682a7 0xdaa0afc003194d 0xc1d441678006) (w 0x5e60018c6e82ef 0x31da0c6c0031895 0xc64141918006 0x65e0018cfa8327)))) (q (q (q (w 0x25ea0cdc0031871 0xc333419f8006 0x69e0018a168347 0x1c220d4c0030add) (w 0xc6b341ab8006 0x70e0018d0c835f 0xb20e7c0031395 0xc4f1402d8006)) (q (w 0x756001857483a3 0x24b20ecc00319a1 0xc0ba41e18006 0x7960018b5882eb) (w 0x33320f3c00316a9 0xc08341e98006 0x7ae001876a820f 0x14fa0f6c0031141))) (q (q (w 0xc07741ef8006 0x7ce00186b281df 0x25a0fcc00303f1 0xc33540978006) (w 0x7f60018d2883f7 0x220fbc00303ed 0xc0d040098006 0x7c600181f08343)) (q (w 0x15b20ffc0030de1 0xc1f942018006 0x8360018252840f 0x10e2107c00313d1) (w 0xc085421d8006 0x87e0018a028217 0x2c3a110c0031625 0xc53142258006)))))) (q (q (q (q (q (w 0x8c600189c2845b 0x27c211cc0030739 0xc4a8423b8006 0x9060018b6a847f) (w 0x2dfa121c0031705 0xc59b42518006 0x9560018a7c84a7 0x24d212bc003174d)) (q (w 0xc5ba425b8006 0x7e410380308007 0x4bc12680548063 0x7e410380910056) (w 0xc40c6801c80ab 0x4140278053001a 0x7e4103802b049a 0x217c08180c3045e))) (q (q (w 0x81c015824d04c2 0x188c0fc85e7001a 0xb242438500803b 0x74420402b8afa) (w 0x25c6b78864803b 0x14ea00ec01d0112 0x133c45186c5062a 0x32541da89dd158e)) (q (w 0x2102027c6f90426 0x2e4200ec871003a 0x19c43418739025e 0x3432b820f0e3a) (w 0x83e0289182820b 0x742058c0b110dd 0x93600681e523fe 0x292412680b11201)))) (q (q (q (w 0x195c3a0886b01b6 0x21ba058c875000e 0x81c079818d04aa 0x3ce00681f90c46) (w 0x25541c2838d05f1 0xa5c11a418d8ec6 0x19c43008fdf031a 0x444218424d92aa)) (q (w 0x182c0a18e8f17fa 0x932088c6e50656 0x21bc2df860b0dca 0x7405880f3076a) (w 0x45474740f3808a 0x196410484a1069e 0x255433881d10c02 0x1b94088887d078a))) (q (q (w 0x232c2df860b0656 0x74058800d01e6 0x1c4358045012e 0x83c4ba401d808a) (w 0x410487d84a10afa 0x18f432c84d31442 0x255433881d11146 0x7942df800d076a)) (q (w 0x2c6372832b0df2 0x24200ec01d1081 0x80c1bc803f0e42 0x74438403f83f2) (w 0x3ce85a8532803b 0x66c01741119a8a 0xc54726402f877a 0x5e2101c3490d8a))))) (q (q (q (q (w 0x91c14b8f4104f6 0x18f4104823513ae 0x340e88fdf0c02 0x746372860b0b7e) (w 0x6b48c884f901dd 0x188c0fc87410182 0x5a077c8750183 0x344348d750142)) (q (w 0x228c58540a1876a 0x6b637c83b51072 0x7e42a580a10039 0x45ca077c0ef0c46) (w 0x1e8421f875d09be 0x21a2107d1ad0f4a 0x2a444ee86c50222 0x152c0068de10cf6))) (q (q (w 0x9c2088c213076a 0x61c888812b0562 0x240c095c74101b6 0x41443a4235942a) (w 0x44411a83b510de 0x2c4027886e820b 0x41400685c310d2 0x13e044801d01de)) (q (w 0xf410a82b704b1 0x2854284886505fe 0x11d2058c62303f2 0x3f242f7827f1a8e) (w 0x166c5498219017a 0x230c43e811f0cbe 0x255433d8c2f0df2 0x2444ec86b081df)))) (q (q (q (w 0x19c4077874d05fe 0x11431181f912aa 0x15ec039409181d6 0x3ae0f5886480e7) (w 0x30405888750122 0x2a4a048c01d009e 0x255464f84d3011e 0xf14075885c811f)) (q (w 0x5c2be8091011e 0x7e42a586f900e6 0x30443a80450c46 0x21f200bc01d009e) (w 0x2342039c88d021a 0x34d4446408f8256 0x23c08681591206 0x15e4144408f942a))) (q (q (w 0x14243a681d50123 0xa142e983c310ca 0x13c0478a1510de 0x453a047c01d002e) (w 0xd2433d86c51856 0x21c20183ab0e72 0x4340e58a0b0582 0x2a4c026807310ca)) (q (w 0x86c58085e70426 0x13600e800d009e 0x84410585a314b1 0x2a4c5598f73185e) (w 0x230a043c11f078a 0x2c646588d107aa 0x2c4060c10d10e9 0x23c00b804f009a)))))))) (q (q (q (q (q (q (q (w 0x6c469404d803a 0x80a00dc00d0b86 0x3fec3408275005e 0x84c0388b871a62) (w 0x13c2e1801b10ce 0x13400e8017011e 0x311405489428037 0x9c402884a10946)) (q (w 0x219a017c1d10d06 0x152c0174051811e 0x1b9419581e50b7e 0x21bc02880711a62) (w 0x13400d8045010e 0x22400e804f002e 0x15ec4a1401790e2 0x218a00dc1d50afa))) (q (q (w 0x6641b24017802e 0x1b040798942803b 0x2c542f98c2b099e 0xbe1098a930ce6) (w 0x84426983151c19 0x25bc2cd8ab3185e 0x47c1e28a9318ca 0x5c04088e4809b)) (q (w 0x19401f404f801a 0x34427821b009e 0x13e43a80170d22 0x64c018808110a9) (w 0x230a028c10d002e 0x450c29840818102 0x13a4205880b0d36 0x10fc10b89750eb6)))) (q (q (q (w 0x2c8c1fa86bd0dfe 0x48b41da82931236 0x22bc7b9408f8ce6 0x50c4a340a98e72) (w 0x83405483c500e6 0x204047884b00aa 0x14408685c30ce6 0x21bc027801710ea)) (q (w 0x4bc18680d880a3 0x1804104822713ba 0x1024425849b0ce2 0xde40f98a6f007e) (w 0x1442df86e500ca 0x7e400b8691001a 0xfe0278875021a 0x22440a3823b001d))) (q (q (w 0x1aec2f8843b0ab2 0x2662027c6730e72 0x1b2c36b842b097a 0x18f442185df0bca) (w 0x5c4aa8d19078a 0xe0409a85de80a3 0x15638987170c7a 0xfc31481f900a1)) (q (w 0x5c01888550ce6 0x14619380168063 0x2a340e2895315b5 0x232c02783c510fa) (w 0x25c3a7820700a2 0x1a44375870b03f2 0xc401f8841002e 0x19411f4031810a))))) (q (q (q (q (w 0x3401f870b0062 0x2ca018c0170d22 0x35ea01fc0170136 0x291c38d808d029a) (w 0x15e442e8c670396 0x25bc4328b5700aa 0x28437c80170ce6 0x152c0fc8629007e)) (q (w 0x32a027c86f0062 0xa4c4348217011e 0x170c1da905307ea 0x14600b8673001a) (w 0x16943fa8f770ea9 0x1bfc2f884cf1286 0x30bc09186bb0d7a 0x19cc4b78f730e72))) (q (q (w 0x152c02880b280ab 0x7543f584ec8103 0x3464323875b0336 0x19cc37c90b1245a) (w 0x21600b85030786 0x61408c8317006d 0x263461582f3041e 0x191c43382690ef2)) (q (w 0x19cc916896f1a32 0x20404285030786 0x13c00b854b00a2 0x37f201bc86f0062) (w 0xe14708877b01c6 0x13e4ba8499062a 0x4bc138810301b1 0x20cc43f81c905ce)))) (q (q (q (w 0x237c33288b11aea 0x33a453780171186 0x177c25d84350046 0x14600681f303f2) (w 0x2064b78d091525 0x128427485631285 0x17fc21d845f08ea 0x1b942a586710cee)) (q (w 0x20e49169064810b 0xed48ca80850526 0x9c4081815e810b 0x20c40e4866505ce) (w 0x204042807311a2 0x1b9401880511bce 0x102431e824114de 0x10d4011801119d2))) (q (q (w 0x340fc85df0976 0x7cc00b869100ca 0x8e01b85bf06f2 0x15ec7dc8ed50691) (w 0x28451088c50afa 0xc341048017001a 0x9ac13981c323e2 0x12ec011870b0cda)) (q (w 0x9042ef81f30c7a 0x1b94032837914de 0x7e401880370b7e 0x152c00b8691001a) (w 0x5c019886e8047 0x3a3c0d540318046 0x16fc0a1808317fa 0x19443340378dca)))))) (q (q (q (q (q (w 0x19600b869100a3 0x301429885651765 0x4ec59984e908e6 0x20e2040c6790cee) (w 0x20443440858332 0x914125821100d2 0x21433c813b04f6 0x3484b83ef003a)) (q (w 0x8c00b82d7076a 0x2172040c03f00ca 0x204420803f006e 0x346c237403790ea) (w 0x56a040c3b50416 0x19453384d10422 0x5c16b800d10d2 0xde011803f006e))) (q (q (w 0x424a01fc28111bd 0x4b4491834f0c76 0x139463840658fb6 0xde01b80b2810b) (w 0x23e3c181bf18bd 0x28616882c70f49 0x6fc363834502d9 0x30143ec87810dfe)) (q (w 0x263c0ed84e90eae 0x299c108820b0f4a 0x1c40508085208a 0x5aa042c04d011e) (w 0x14443740a98232 0x11da058c0170d22 0x2d4000806921ba 0x15ac36383170162)))) (q (q (q (w 0x1f4c3ee916f01ae 0xfbc1c28487015a 0x423433c9097214a 0x170c37589550e9e) (w 0xf7c385854b0d22 0x8c71b82d7076a 0x2c600b80370df2 0x16c406b85790e25)) (q (w 0xed437c89550b36 0x2d601488728167 0x27f2018c0b10062 0xc5c7ad804d1566) (w 0xd2c42a82110d8a 0x232c1288097066a 0xf1428185a311ca 0x1be400685c3032a))) (q (q (w 0x8c01b80170062 0x19cc9298a8c8163 0x25c465887d0426 0x23945a68aba8197) (w 0x38e6a1885481af 0x3be4aa86771a89 0x35c071802f10dd 0x32c2a58691001a)) (q (w 0x5c01180310162 0x2c648480ee805f 0x21604787e70109 0x1c405480b1077a) (w 0x8447ad89fc811f 0x30bc2d18ab30d8a 0xf1408f8c651526 0x14401740b18df2))))) (q (q (q (q (w 0x2cb2028c0170d22 0x19c484c86930d2a 0x1be44ea8955193e 0x1b1c1a182488197) (w 0x1dfc3c187df0142 0x19740ea81bf0ace 0xef44ff83bd0df2 0x275469881250196)) (q (w 0x19a40388c5f0cba 0x170c4628097109e 0xc437c854b001a 0x179c01180370dd6) (w 0x5c01786e50b7e 0x104c64640a180a2 0x1f34032800100d2 0xf142d1859b0fb2))) (q (q (w 0x16d40a1884480cb 0x448c3a7887d1062 0x24240328841012e 0x1bac372854b0bce) (w 0x212034c6910e16 0x32c1de80710152 0x2424032806900e2 0x1b9402880a10cd2)) (q (w 0x1bac01785e70b7e 0xdc011854b0b86 0x240200bc031002e 0xba011c8cb15e6) (w 0x218c0448017016a 0x140c8588d64802f 0xd62017c6730df2 0x4040b48115215a)))) (q (q (q (w 0x5c004821d0702 0x54c103800e8063 0x8c4420801703f2 0x5545304037802e) (w 0x1ba411c886480a3 0xda032c017043a 0x22400b86e90062 0x4da018c08900ca)) (q (w 0x88410091a70902 0x1ba40808153138e 0xde3a080db002e 0x1a7c59082770b59) (w 0x170c60192c92102 0xc400b82d70012 0xebc09d40658ce6 0x4444310806280d3))) (q (q (w 0x18e00b802d030e 0x20945a5850f17f1 0x2f645b282c10702 0x1d0400483bb13de) (w 0x21601880170cae 0x1a140c786d3026d 0x143c6aa86b52322 0x1d0416082d5104a)) (q (w 0xe044158b4a8143 0x210c05080b587e2 0x1ba400480851772 0xdc32b80170062) (w 0xde3a080db07be 0x162463d8f7d104d 0xe043d08e9f0e02 0x31742458b650582))))))) (q (q (q (q (q (q (w 0x1d041dd89ef17b2 0x2496480370cae 0x63a042c031002e 0x3a7c5a591910da6) (w 0x195c3a080170dd2 0x2bfc0c588328143 0x6c40e484e301f2 0xadc15a804b0d6a)) (q (w 0x45c09782dd19e6 0x40416082d50142 0xc43748009005a 0x5543a080db0cae) (w 0x21740aa80b5002e 0x1d040318037010a 0x5c374800910ea 0x9ec034403790e2))) (q (q (w 0xeac4c38209048a 0x221c96483ef0097 0x4044f783f100ca 0xb5c00b8009005a) (w 0x2cd201bc0370062 0x200c62f85190afa 0x469c77340638eba 0x5c374810102a6)) (q (w 0x210400b86e90442 0x170c031406587be 0xf840c640638062 0x1e940318f2d12da) (w 0x1e843c5810f0f86 0x1be42e18b7d191e 0x1949648cbf0e4e 0xc400b8009008a)))) (q (q (q (w 0xb5c4b6806280d3 0x1e2c3e1810f00d2 0x4b2464787a10f4a 0x170c0328727197e) (w 0xc400b80450012 0x7642ac4037806e 0xde01b8088808b 0x2192031c841008e)) (q (w 0x1c41754065806e 0xc400b805903f6 0x1a600b86e900ca 0x192042c3bf19b9) (w 0x21f2044c01706c6 0x5c01688cb005e 0x209a017c0370062 0xaac15a816901aa))) (q (q (w 0x7c10482371866 0x4540ab8133004a 0x68c0fd810b06ae 0x1ba40348089005e) (w 0xb4080800d045e 0x360318031002e 0x3400b8bc710d5 0x512006c06700ca)) (q (w 0x3aa468380af0d9e 0x41c09082570286 0x5e420800d0a46 0x5f44c9845b03c1) (w 0x5ba00fc095093a 0x4fc00740258f5a 0x7dc061402d833e 0x3d40d3402f81f6))))) (q (q (q (q (w 0x8c40178afb001e 0x96a017c6e90202 0xfd41f788e505ae 0x82400183ab0012) (w 0x1ba4080814906b6 0xde006886c8063 0x38200fc00d003d 0x27bc1f58cc10056)) (q (w 0xc540d6402b8df2 0xac0cc8dfd09c2 0x41c48758c971a42 0x327a015c3b50df2) (w 0x326a031d071192e 0x1ecc3fc86070f9e 0x163485384d30b4a 0x19620885790aca))) (q (q (w 0xa94245829b0049 0x9c2012c3b5185e 0x504073837703e2 0x19e10f800f01da) (w 0x1a63748045034d 0x2261dd848b054d 0xb340ee8c1505b9 0x14d2050c10104e6)) (q (w 0x5a428c80e5186a 0x924122805b0eae 0x1f4c2268b8c80b7 0x174462a8761047a) (w 0x105c30385bb0cc6 0x205c3ec80850cfe 0x317404485a30b36 0x323c5fd901b186e)))) (q (q (q (w 0x8e40164085a592 0x22608086e90462 0x22a057c1f7001d 0x319418a86c3192e) (w 0x3dcc151859b0b46 0x22e54983c5023e 0x17143db86fd01f9 0x2c742b58cf11832)) (q (w 0x1c4c13f819b193e 0x22c37c892f1ad2 0x2a4404340b5992e 0x2a46294087878a) (w 0x3740df806b1866 0x1ae24c87d90f0a 0x2a620d8a2320f1 0x114061c14902cd))) (q (q (w 0xf5c1aa40458292 0x11b407840cb8446 0x437c038844e81ab 0x46c28e8f3b02da) (w 0x12470540d79d3a 0x1cc43a08509093a 0x1cd40d24049801a 0x4644250913f0b6e)) (q (w 0x116374804481b7 0x3b0c25c8afb0d4d 0x142422c8615057a 0x2ba06ec00d0e82) (w 0x7c22d8053027a 0x142443c849d012a 0x7a44dc401f8086 0x602029c523020e)))))) (q (q (q (q (q (w 0x2f8204ac17b0d9a 0x1d0460984290e6a 0x23c40f38856815f 0x11a2071c0af01c3) (w 0x3962cd8501090e 0x39442e801710d5 0x17f44aa867b01be 0x5e37c83b50a5e)) (q (w 0x2104437805310d5 0xed40718875002e 0x2bec0984017806e 0x79c81288490dd2) (w 0x3843a0819710d6 0x3bba029c8750b1e 0xec42881a10bf2 0x5c02988630202))) (q (q (w 0x38f400740178a5e 0x69410f81fd0942 0x383a01dc7410312 0x2ca44138053a322) (w 0xe041f581b30372 0xed443887410076 0x62458c885c8077 0x2cc444c40e18e82)) (q (w 0x7140a1815102fe 0xec070888881c7 0xee43a884101c6 0x2fc8c88bf5104d) (w 0x3863a08b6510de 0x36a072cb19110d 0x62407080e5017e 0xed46b788710e82)))) (q (q (q (w 0x72427e8052817f 0xec05f884080a7 0x218a01dc86b10ea 0x2ee40984045808a) (w 0x2fe1c0812f17b2 0x3212034c14900d1 0x11442040db8e82 0x7a01dc86b0076)) (q (w 0xac433401f833a 0x38c42e803710d2 0x18a00fc341003e 0x7c022402b8756) (w 0x25d200bc03b002e 0x166c0c6801f81be 0x27bc4aa8c7909a6 0x1be48758cbf0776))) (q (q (w 0x5c4354045806e 0xd44b0401790e2 0x92412289dd002a 0x1384161820b0332) (w 0xed46b7818d00de 0xdc01d86f921d6 0x6342f38948802b 0xc100835b0756)) (q (w 0x2437481492592 0xec00a88630202 0x1ab200ac86b002e 0x664270834b01be) (w 0xed437c90eb008a 0x544204017806e 0x1c9427c9104802b 0xd609787412322))))) (q (q (q (q (w 0xee0f781710ab1 0xd609782ef0069 0xf200ac015008d 0x210201ec509093a) (w 0x1244754015802a 0x12443a406f8086 0xed4057887481c3 0xaec31e80da815f)) (q (w 0x15e401a850f0602 0x219c01281f517e6 0x384057886910ea 0xed401b801502c2) (w 0xb341b28956804b 0x406c4b78e592592 0x4a01ac1b7023e 0x4e5b989030c2a))) (q (q (w 0x185422c81c71a6d 0x21bc00685090086 0x540b08d6f0026 0xd2009c02507be) (w 0x493201ac3b51522 0x27741a789631832 0x16ec109809f20f2 0xb54152409f876a)) (q (w 0x33c463e40af8376 0x3154072c4c90c0e 0xdc46f8bc500e2 0x14c41940e7801a) (w 0x1044072405390fe 0x39c029807118aa 0x21a404f886f015e 0x940098035018a)))) (q (q (q (w 0x3512009c037002a 0x255400b84d3192e 0x2d02012c3b5006e 0x4543638559068a) (w 0x219c02780bd0ad6 0x134c2dd8ac701be 0x1be44518955002e 0x21a40218037076a)) (q (w 0x42f200bc015004a 0x5c270886f022a 0x4c01b802510d2 0x1ec20484888027) (w 0x18f41368c8b194a 0x20d41c080db034a 0x406c5b28e590582 0x37447285090776))) (q (q (w 0x5e3a081890086 0x5c42e883d0009 0x10c45b88eb00de 0x184c21d8a06802f) (w 0x2c2958af9195a 0xa444608231051e 0x1ba4028400b893a 0x406c02488c1111a)) (q (w 0x2c16082f505d2 0x960db80848017 0x20f4431800510b9 0x5c005802510ea) (w 0x57411585c0800b 0x3c295814f195a 0x1ba41188225027e 0x218c005c00d0202))))))))) (q (q (q (q (q (q (q (w 0x3e72c838110ea 0x2c16e8223025d 0x5e080822510ba 0x4c007887510c6) (w 0x264469400f802a 0xd60048d16804b 0x54002800f10c6 0x112002c013006e)) (q (w 0x8b4530400f836e 0x55425e80cb011a 0x127443186e910ba 0x12614388b6808b) (w 0xbc434404f801e 0x4852027c3df009e 0x296c03190711a92 0x325c37c90eb116a))) (q (q (w 0x35244ba4051801a 0x18c20890710772 0x325c37c90eb10fe 0x33c015886680a7) (w 0x1ba465f805302aa 0x11402780510012 0x4c002800f006e 0x15ec401402b802a)) (q (w 0x11664b8663127e 0x221a027c61500c1 0x1146304061808a 0x13c03081550ab2) (w 0x32fc9648c8f0f4a 0x11b406988630012 0x92027c6f921d6 0x3c024885d1922)))) (q (q (q (w 0x31544334025802a 0x16c1f083290996 0x6341d589870412 0x1e943d08053008a) (w 0x2465f92c9191e 0x9464b80510202 0x43ac007802b009e 0x1be40098037002a)) (q (w 0x21c0704005800a 0x4e0ac8864801f 0x1400a800f00e6 0xf2c14288e4801f) (w 0xf144b78671007a 0x9602180ab118a 0x24417f8ce31441 0x142424e88650e9a))) (q (q (w 0x1d3404880b48057 0x22c015850910fa 0x540078013004a 0x24ea007c037000a) (w 0x2f840d98a890e62 0x28e2009cb010436 0x1b142d1859b1962 0x1ca012ca4f0d86)) (q (w 0xfc009802501d6 0x3c01b8005002a 0x354400f8a548027 0x166c15186c3062a) (w 0x25bc5498a4f0b46 0x21a200fc6f9006e 0x2174432874d15d2 0x540028013003e))))) (q (q (q (q (w 0x230c0f5887e804b 0xf0c6a4801a8057 0x7c01580630822 0x4c0128037002a) (w 0x22ca007c005001e 0x11b40c14013805e 0x4e00988c48037 0x3f84417806d0249)) (q (w 0x1d345f0808903a6 0x1043528124803f 0xbfc00f88b71102 0x317a009c01303d6) (w 0x21a45f0801f8366 0x32400988650e9a 0x3c00280150036 0x3c00285388027))) (q (q (w 0x11ac2dd81ae8037 0x1443240258d1e 0xac00780d48057 0x1b4092885c807b) (w 0x1e2c3f1802509e2 0x34846a491450f62 0xf4064841120e2 0x325c007800503d6)) (q (w 0xac01b80150036 0x5dc43140258026 0x1f6463e8d53059e 0x10448388c551a92) (w 0xac01280d50192 0x54009801b192e 0x21ac0078005006e 0x15c1608a72800b)))) (q (q (q (w 0x454004816d07de 0x8ac1ab83ab06b6 0x21c2007c1010dce 0x2bf47014005800a) (w 0x28fc5fe8b95039e 0x3dac67b40138a46 0x21ca00acc891d8a 0x1d1c4bb4005800a)) (q (w 0x16438886b000a 0xc1008b6f00cd 0x6e04b82310dd2 0x960838b850295) (w 0x252015c9bd0009 0xac11781c5020e 0xf642080050a96 0x376427085ef203d))) (q (q (w 0x112201fc839076a 0x407c2f786870c2e 0x49c1da8f73069e 0xfa020c54b00ba) (w 0xfe01b8005024e 0x2dc343404590c6 0x142a58041001e 0x37c5638f788083)) (q (w 0x1465f86f921d6 0x24007886f006e 0x21d2007c041008a 0x12020c54b00fe) (w 0x3ac01540458b42 0x3e439803d001e 0x16ca01ec0750009 0x36e40c8817b02ea)))))) (q (q (q (q (q (w 0x3408381c50302 0x152c117802b1082 0x37c7bc4049800a 0x13e00286f9006e) (w 0x1f4c02780d71a25 0x1474e87a70f42 0x43ac00492c9197e 0xfc43180370df2)) (q (w 0xf6007803d0092 0xfe01e80410009 0xf4020c0471081 0x10346988026808f) (w 0x1d340da886700e2 0x49c2cb802b10ca 0x2252013c005006e 0x9c0ee827f1956))) (q (q (w 0xdc2cb86f9000e 0x162013c863000a 0x21f43a68129003e 0x8bc0758027008a) (w 0x152c01e803f008e 0x3e439800f000a 0x2f44007401f8e0e 0x21549588848804f)) (q (w 0xdc013886703fe 0x3c3a38029000a 0x4ac4474402b803e 0x14c201ec037000a) (w 0x221c0e285b10af2 0x10442d092f510aa 0xa4002803d0a2a 0x1bac01388670e8e)))) (q (q (q (w 0x218c01b801f001e 0x4ac4433402b8056 0xac42c825317a2 0x7c0078005006e) (w 0xa405188d88057 0x20ec3218886807b 0xf474392470b42 0x218c3a38029024e)) (q (w 0x7c0078005004e 0x497c00240278056 0x3c1718027804e 0x218c0148076807b) (w 0x3c002803d02ca 0x16013802b003e 0x21c400288a9001d 0x37f2007c033000b))) (q (q (w 0x4ec81986c30332 0x27bc0409097003a 0xdc00282d70776 0x29c17d401d90c6) (w 0x4544413815103da 0x218c0028c1317ca 0x217443a8841003a 0x36408480f8803b)) (q (w 0x5fc6bc86db0042 0x119455f80f70382 0x21bc04186e517fa 0x38c0a18a8d001e) (w 0x21d46098841038a 0x21ba00ec863003a 0x158c2d2401f83be 0x6cc2da80b31dc2))))) (q (q (q (q (w 0x1ffc00f82d707de 0x19dc51b8385090e 0x1482989550cf2 0x1a44385874f076a) (w 0xfaa00fc3df000a 0x21aa010c92f14da 0x34200fc01d003e 0x1a4445d8a2d0a82)) (q (w 0x213a013c00d000a 0x214c021863f0a7a 0x14013801f10a2 0x7e006801d0df2) (w 0xe0410f8b3d10dd 0x23dc0418510804f 0x6f431f80c7110a 0x16d425a80b322de))) (q (q (w 0xb5c1f781b3015a 0x19e41c2838d004e 0x1a4482989550042 0x1d3c00683b5000a) (w 0xf7c00286910e16 0x210400f801d10d6 0x1a4435401d90c6 0x2a00fc01d07be)) (q (w 0x9e3748009017e 0x156421d84592331 0x344298851000a 0x213c9138a008057) (w 0x78c0158ac3109a 0x28410490b3048a 0xeac5dc8843130e 0x9c16b83ef13de)))) (q (q (q (w 0x7c42888530dd2 0x740048101000a 0x12cc436401f801a 0xe141c686790cee) (w 0xeac018802112aa 0x143748eaf0006 0x21d44358841001a 0x1a4400e801f0e9e)) (q (w 0x21ba00ec3df000a 0xa440d8863001e 0x21ba00fc01d10d6 0x1431f88690632) (w 0x18d41068025006e 0x25dc5e7801f10ce 0x14348922b10ea 0x3400e886b0052))) (q (q (w 0x48ac2818874803f 0x7c4248855076a 0x744358029000a 0x2bb4102803a803f) (w 0x93c07b81d90036 0xc10080c300fa 0x40437080290292 0x7c420800d1d5a)) (q (w 0xe1ef801d10d6 0x24c22c861d091d 0x6e002809b0a16 0x6c00c8d751051) (w 0x6e00288b10136 0x274434805510dd 0x760018005076a 0x35d41c080650a6d))))))) (q (q (q (q (q (w 0xd3a00fc4110006 0x11f401c81631f12 0x1044617868f08ea 0x1a6453b90a68043) (w 0xfa416580210d2e 0x219c208801f07d6 0x742f3809d10d2 0xdc1da88750036)) (q (w 0x6e43180050006 0x21745fe8891027d 0x7c434401d88b2 0x21bc00e8867019a) (w 0xdc80d90970702 0x1a441da800f10ea 0xc00d800505ae 0x29ec84c400f90c6))) (q (q (w 0x121c3ff8d750b4a 0x255433c867713ca 0xc00283b520a6 0x3e431800d001e) (w 0x21d40059273002d 0x12c42e400b8006 0x2fec9648c0307de 0xc002800b05ae)) (q (w 0x2e00780090202 0x3ee48ca91ad01d1 0x28c401b863f18ea 0x1be40048005197e) (w 0x21a200bc00f0016 0x31d47dc9195235a 0x32fc51880370c7e 0x2400283df005e)))) (q (q (q (w 0x2600586f9001e 0xc00480170069 0x2194001c86b001e 0x1d6c3c380fe8013) (w 0x218c06080088017 0x2be409f80a4801f 0x219200bc10108b2 0x3e001800f06c6)) (q (w 0x143398af5006d 0xaf400a401b801e 0x21bc30e801904ca 0x4c6884015812e) (w 0x25c43485230272 0x2400a886f0dca 0x54541800d0036 0x6c0048037000a))) (q (q (w 0x350c0024009801e 0x2e41e181a8802b 0x442bc892f1442 0x72c5fe81150e36) (w 0x238c05888850ab2 0x11b40218f7108b2 0x90c464800f000a 0x3400a88f70006)) (q (w 0x4c09288848023 0x90c46b807111c6 0x23a009c00d0006 0x235c16c8013009a) (w 0x22ec00a88f70022 0xc00286910486 0x460068009001e 0x1aa009c0030081))))) (q (q (q (q (w 0x73404590410152 0x1be431f8fb90006 0x1e200ac005001e 0x34c43380712132) (w 0x1be431f8fb9002a 0x24008801318ea 0x464318005001e 0x3447d8af31191)) (q (w 0x5657988728027 0x22cc0148c1b0045 0x540028013119e 0xe00180110012) (w 0x284c437801710cd 0x98c01688688013 0x3464339810110de 0xdc31f89d70702))) (q (q (w 0x24001800f000a 0x275c68c83810ce6 0x1400780370c7e 0x1d4001c86b0006) (w 0x1b0c00081128013 0x297465585cd0016 0xe141c686791ef2 0x18fc51089d712aa)) (q (w 0x1482986f90006 0x601b83b50012 0xfbc1c280ad00bd 0x423433c8597212e) (w 0xed400082d712aa 0x1a441ef874f0006 0x1bac004870b000a 0x32ac3ba400190c6)))) (q (q (q (w 0x2431f86f922ee 0x472005c0050006 0x275c1c0800b03ae 0x1401b863f1442) (w 0x16a2000c0010012 0x1c4ff817914ba 0x18fc37c91771f72 0xd9400280030012)) (q (w 0x275c00081270b2e 0xc00480050c7e 0x218c00080370082 0x21948f9886e800f) (w 0xb405d822903e2 0x3464339822f0202 0xdc31f89d70702 0x24001854b000a))) (q (q (w 0x173a000c0070002 0x75c1198b07087a 0x21bc08e86e7005a 0x3464338822f0202) (w 0x18fc69e80070a96 0x401b8c6b0702 0x21cc00280090006 0x12001c1730003)) (q (w 0x34436800319ce 0x802910de 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h112 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R Z1655 u92 92),Z2642⟩,⟨⟨Z177,Z3970,Z177,Z177⟩,(R u85 Z1103 85),Z1850,Z2838⟩,⟨⟨Z495,Z4151,Z495,Z495⟩,Z1227,Z2049,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z617 u92 92) u108 108),Z1500,(R (R Z2352 u14 14) u48 48),Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z962 u17 17),Z1749,Z2685⟩,⟨⟨Z285,Z4032,Z285,Z285⟩,(R u21 Z1141 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z519,(R u121 Z1271 121),(R Z2086 u33 33),Z3199⟩,⟨Z752,Z1541,(R u63 (R u47 Z2401 47) 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3918 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,Z995,Z1772,Z2765⟩,⟨⟨(R Z348 u69 69),Z4063,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1182,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨Z544,Z1341,(R (R Z2164 u108 108) u122 122),(R u112 Z3304 112)⟩,⟨Z808,Z1570,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩⟩,⟨⟨⟨Z152,(R (R Z3944 u14 14) u78 78),Z152,Z152⟩,(R Z1041 u92 92),Z1809,Z2795⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,Z1205,(R Z2009 u111 111),(R u121 Z3028 121)⟩,⟨Z565,Z1447,(R Z2222 u111 111),Z3327⟩,⟨Z898,Z1608,(R Z2591 u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1712,Z2646⟩,⟨⟨Z181,Z3977,Z181,Z181⟩,(R u85 Z1107 85),(R Z1866 u108 108),(R (R Z2853 u117 117) u127 127)⟩,⟨Z505,Z1231,(R u112 Z2054 112),(R (R Z3155 u117 117) u127 127)⟩,⟨Z657,Z1511,(R u112 Z2358 112),Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,Z1753,Z2689⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4039,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1154 u151 151),(R u37 Z1908 37),Z2900⟩,⟨Z524,Z1288,(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨(R Z772 u111 111),(R Z1551 u78 78),(R u112 Z2476 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1782,Z2769⟩,⟨⟨Z370,Z4071,Z370,Z370⟩,Z1190,(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨Z548,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2169 u108 108) u122 122),Z3308⟩,⟨(R u112 Z812 112),Z1574,Z2551,Z3641⟩⟩,⟨⟨⟨Z157,(R (R Z3950 u14 14) u78 78),Z157,Z157⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1814 u97 97),Z2799⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4121,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1215,Z2023,(R u121 Z3041 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u21 Z1458 21),(R u37 Z2284 37),Z3359⟩,⟨Z903,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z3703⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z944,Z1726,Z2677⟩,⟨⟨Z185,Z4018,Z185,Z185⟩,(R u85 Z1111 85),(R Z1870 u108 108),Z2859⟩,⟨(R Z510 u78 78),(R u57 Z1242 57),Z2060,Z3178⟩,⟨(R (R Z668 u69 69) u78 78),(R Z1521 u14 14),(R u112 Z2369 112),Z3498⟩⟩,⟨⟨⟨Z87,Z3903,Z87,Z87⟩,Z981,Z1757,Z2693⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u85 Z1159 85),(R Z1931 u166 166),Z2907⟩,⟨Z532,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u47 Z3225 47) 63)⟩,⟨(R Z776 u111 111),Z1558,(R u112 (R (R Z2484 u108 108) u111 111) 112),Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R Z1791 u33 33),(R Z2776 u53 53)⟩,⟨⟨(R Z376 u136 136),Z4077,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1195,(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨Z555,Z1379,Z2185,Z3317⟩,⟨(R u112 Z822 112),Z1585,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨Z161,(R (R Z3957 u14 14) u78 78),Z161,Z161⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1825,Z2806⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1219,(R Z2035 u48 48),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z592,(R u85 Z1478 85),(R u101 Z2311 101),Z3425⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,Z956,Z1730,Z2681⟩,⟨⟨Z189,Z4024,Z189,Z189⟩,(R u21 Z1130 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2875⟩,⟨Z515,(R u57 Z1254 57),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u47 Z731 47),Z1530,(R u47 Z2395 47),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3910,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z988 u81 81),(R Z1763 u97 97),Z2698⟩,⟨⟨Z344,Z4055,Z344,Z344⟩,(R u85 Z1169 85),(R u101 Z1936 101),Z2911⟩,⟨Z539,(R (R Z1337 u92 92) u122 122),Z2148,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z785,(R u63 Z1562 63),Z2488,Z3603⟩⟩,⟨⟨⟨Z146,Z3937,Z146,Z146⟩,(R Z1037 u92 92),Z1799,Z2791⟩,⟨⟨Z402,Z4107,Z402,Z402⟩,Z1201,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨Z559,(R Z1390 u92 92),(R (R Z2218 u108 108) u111 111),Z3322⟩,⟨Z894,(R Z1601 u127 127),Z2583,Z3665⟩⟩,⟨⟨⟨Z173,Z3964,Z173,Z173⟩,(R u21 Z1080 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,(R u112 Z2045 112),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z613 u108 108),(R u85 Z1488 85),Z2329,Z3446⟩,⟨Z924,Z1646,Z2621,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z930 u81 81),Z1656,Z2643⟩,⟨⟨Z178,Z3971,Z178,Z178⟩,(R u85 Z1104 85),Z1851,Z2839⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,Z1228,Z2050,(R u121 Z3137 121)⟩,⟨(R (R Z640 u5 5) u14 14),Z1501,(R (R Z2353 u14 14) u48 48),Z3473⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,Z1750,Z2686⟩,⟨⟨Z289,Z4034,Z289,Z289⟩,(R u21 Z1142 21),Z1905,Z2886⟩,⟨Z520,(R u121 Z1274 121),(R u121 Z2093 121),Z3200⟩,⟨Z753,Z1544,(R u63 (R u47 Z2402 47) 63),Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1001,Z1773,Z2766⟩,⟨⟨(R Z349 u69 69),Z4067,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1187,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨Z545,Z1352,(R (R Z2166 u108 108) u122 122),Z3305⟩,⟨Z809,(R u63 Z1571 63),Z2541,Z3635⟩⟩,⟨⟨⟨Z154,(R (R Z3945 u14 14) u78 78),Z154,Z154⟩,(R u21 Z1044 21),Z1810,Z2796⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1206,Z2011,(R u121 Z3029 121)⟩,⟨Z570,(R u21 Z1449 21),Z2276,Z3328⟩,⟨Z899,Z1609,(R Z2592 u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,Z1723,Z2674⟩,⟨⟨Z182,Z3978,Z182,Z182⟩,(R u85 Z1108 85),Z1867,(R (R Z2854 u117 117) u127 127)⟩,⟨(R Z506 u78 78),Z1232,(R u112 Z2055 112),Z3158⟩,⟨Z660,Z1513,Z2361,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,Z1754,Z2690⟩,⟨⟨(R Z322 u5 5),Z4042,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1156 85),(R u37 Z1910 37),Z2901⟩,⟨Z528,Z1293,(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨(R Z773 u111 111),Z1553,(R u112 Z2477 112),Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1785,Z2770⟩,⟨⟨Z371,Z4072,Z371,Z371⟩,Z1191,(R u47 (R u37 Z1960 37) 47),(R u121 Z2936 121)⟩,⟨Z550,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,(R u112 Z3309 112)⟩,⟨(R u112 Z813 112),Z1580,Z2560,Z3644⟩⟩,⟨⟨⟨Z158,(R (R Z3951 u14 14) u78 78),Z158,Z158⟩,(R u85 Z1060 85),(R Z1817 u97 97),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2024,Z3052⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u47 (R u37 Z2287 37) 47),Z3385⟩,⟨(R Z904 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2607,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,Z1727,Z2678⟩,⟨⟨Z186,Z4019,Z186,Z186⟩,(R u85 Z1112 85),(R u37 Z1873 37),Z2862⟩,⟨(R Z511 u78 78),(R u57 Z1245 57),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1524 u14 14),Z2372,Z3500⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z982,Z1758,Z2694⟩,⟨⟨Z335,Z4050,Z335,Z335⟩,(R u85 Z1166 85),(R u101 Z1932 101),Z2908⟩,⟨Z533,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u63 Z3226 63)⟩,⟨Z777,Z1559,(R u112 (R Z2485 u111 111) 112),Z3561⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1031,Z1796,(R Z2777 u53 53)⟩,⟨⟨Z396,Z4103,Z396,Z396⟩,Z1197,(R u47 (R u37 Z1972 37) 47),(R u121 Z2940 121)⟩,⟨Z556,Z1384,(R u47 Z2188 47),Z3318⟩,⟨(R u112 Z823 112),Z1587,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z163,(R (R Z3958 u14 14) u78 78),Z163,Z163⟩,Z1076,Z1831,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R Z2036 u48 48),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z593,(R u85 Z1481 85),(R u101 Z2320 101),Z3427⟩,⟨Z921,Z1634,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z957 u17 17),Z1732,Z2682⟩,⟨⟨Z190,Z4026,Z190,Z190⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z516,(R Z1256 u17 17),(R u57 Z2076 57),Z3188⟩,⟨(R u47 Z734 47),Z1533,(R u63 (R u47 Z2398 47) 63),Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,Z1765,Z2699⟩,⟨⟨Z345,Z4057,Z345,Z345⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z541,(R (R Z1338 u92 92) u122 122),Z2150,Z3301⟩,⟨Z794,(R u63 Z1563 63),(R u57 Z2490 57),Z3604⟩⟩,⟨⟨⟨Z149,Z3938,Z149,Z149⟩,Z1038,Z1800,Z2792⟩,⟨⟨Z403,Z4110,Z403,Z403⟩,Z1202,(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨Z560,(R Z1391 u92 92),(R (R Z2219 u108 108) u111 111),Z3323⟩,⟨Z895,(R Z1603 u127 127),Z2586,Z3666⟩⟩,⟨⟨⟨Z174,Z3965,Z174,Z174⟩,(R u21 Z1081 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u63 Z2823 63)⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1224,(R u112 Z2046 112),(R u57 Z3111 57)⟩,⟨(R (R Z614 u92 92) u108 108),(R u85 Z1490 85),Z2335,Z3449⟩,⟨Z925,Z1647,Z2630,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z932 u81 81),(R Z1657 u92 92),Z2644⟩,⟨⟨Z179,Z3973,Z179,Z179⟩,(R u85 Z1105 85),Z1860,Z2842⟩,⟨⟨Z500,Z4163,Z500,Z500⟩,Z1229,(R u112 Z2051 112),(R u121 Z3138 121)⟩,⟨(R (R Z642 u5 5) u14 14),Z1504,(R (R Z2355 u14 14) u48 48),Z3475⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z968,Z1751,Z2687⟩,⟨⟨Z292,Z4035,Z292,Z292⟩,(R u21 Z1143 21),(R u37 Z1906 37),Z2888⟩,⟨Z521,(R u121 Z1277 121),(R u121 Z2096 121),Z3204⟩,⟨Z755,(R Z1547 u78 78),(R (R u47 Z2404 47) u48 48),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1774,Z2767⟩,⟨⟨(R Z352 u69 69),Z4068,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1188,Z1957,(R u57 Z2928 57)⟩,⟨Z546,Z1355,(R (R Z2167 u108 108) u122 122),(R u112 Z3306 112)⟩,⟨(R u112 Z810 112),(R u63 Z1572 63),Z2547,Z3637⟩⟩,⟨⟨⟨Z155,(R (R Z3946 u14 14) u78 78),Z155,Z155⟩,(R u21 Z1046 21),Z1811,Z2797⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1213,Z2017,(R u121 Z3039 121)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R u21 Z1452 21),(R u47 (R u37 Z2278 37) 47),Z3351⟩,⟨Z900,Z1614,(R Z2593 u122 122),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z942,Z1724,Z2675⟩,⟨⟨Z183,Z3979,Z183,Z183⟩,(R u85 Z1109 85),(R Z1868 u108 108),(R (R Z2856 u117 117) u127 127)⟩,⟨(R Z507 u78 78),Z1235,Z2056,Z3166⟩,⟨(R (R Z665 u69 69) u78 78),Z1515,(R u112 Z2366 112),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1755,Z2691⟩,⟨⟨Z331,Z4043,Z331,Z331⟩,(R u85 Z1157 85),(R u37 Z1911 37),Z2903⟩,⟨Z529,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨(R Z774 u111 111),Z1556,(R u112 (R (R Z2482 u108 108) u111 111) 112),Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1018,(R Z1787 u33 33),Z2771⟩,⟨⟨Z372,Z4075,Z372,Z372⟩,Z1193,(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨Z551,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u47 Z2181 47),(R u112 Z3310 112)⟩,⟨Z820,Z1582,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨Z159,(R (R Z3953 u14 14) u78 78),Z159,Z159⟩,(R u85 Z1062 85),Z1818,(R Z2803 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,Z2030,(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u47 (R u37 Z2290 37) 47),Z3422⟩,⟨(R Z906 u17 17),(R (R Z1630 u64 64) u160 160),Z2610,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,Z1728,Z2679⟩,⟨⟨Z187,Z4022,Z187,Z187⟩,Z1128,(R u37 Z1875 37),Z2863⟩,⟨Z512,(R u57 Z1248 57),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z724,(R Z1525 u14 14),(R Z2380 u78 78),Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3907,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z983 u81 81),(R Z1760 u97 97),Z2696⟩,⟨⟨Z336,Z4053,Z336,Z336⟩,(R u85 Z1167 85),(R u101 Z1933 101),Z2909⟩,⟨Z534,Z1331,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z782,(R u63 Z1560 63),(R u112 (R (R Z2486 u108 108) u111 111) 112),Z3598⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z1034,Z1797,(R Z2778 u53 53)⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,Z1199,(R u47 (R u37 Z1973 37) 47),(R u121 Z2941 121)⟩,⟨Z557,(R Z1388 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R Z824 u78 78),Z1591,Z2579,Z3661⟩⟩,⟨⟨⟨Z164,(R (R Z3959 u14 14) u78 78),Z164,Z164⟩,(R u21 Z1077 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2812⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1221,(R u112 Z2042 112),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z596,(R u85 Z1482 85),(R u101 Z2322 101),Z3428⟩,⟨Z922,Z1635,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z959 u17 17),(R Z1735 u33 33),Z2683⟩,⟨⟨Z192,Z4027,Z192,Z192⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z517,(R u121 Z1265 121),(R u57 Z2080 57),Z3192⟩,⟨(R u47 Z743 47),Z1537,(R u63 (R u47 Z2399 47) 63),Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,Z1770,Z2753⟩,⟨⟨Z346,Z4058,Z346,Z346⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨Z542,(R Z1339 u122 122),Z2152,(R u112 Z3302 112)⟩,⟨(R (R Z799 u14 14) u48 48),(R u63 Z1566 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3608⟩⟩,⟨⟨⟨Z150,(R (R Z3940 u14 14) u78 78),Z150,Z150⟩,(R Z1039 u92 92),Z1801,Z2793⟩,⟨⟨Z404,Z4111,Z404,Z404⟩,Z1203,(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z562,(R Z1392 u92 92),(R Z2220 u108 108),Z3325⟩,⟨Z896,(R Z1605 u127 127),(R Z2588 u122 122),Z3668⟩⟩,⟨⟨⟨Z175,Z3966,Z175,Z175⟩,(R u21 Z1083 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u63 Z2824 63)⟩,⟨⟨Z488,Z4146,Z488,Z488⟩,Z1225,Z2047,(R u57 Z3112 57)⟩,⟨(R (R Z615 u92 92) u108 108),(R u85 Z1493 85),Z2346,Z3469⟩,⟨Z927,(R Z1653 u92 92),Z2639,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z934 u81 81),(R Z1658 u92 92),Z2645⟩,⟨⟨Z180,Z3974,Z180,Z180⟩,(R u85 Z1106 85),(R Z1865 u108 108),Z2851⟩,⟨Z501,Z1230,(R u112 Z2052 112),(R u121 Z3150 121)⟩,⟨Z656,Z1507,(R u112 Z2356 112),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3896 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1752,Z2688⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4038,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u21 Z1144 21),(R u37 Z1907 37),Z2897⟩,⟨Z522,(R u121 Z1280 121),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨Z761,(R Z1550 u78 78),(R u112 Z2475 112),Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1775,Z2768⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,Z1189,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z547,Z1358,(R Z2168 u122 122),(R u112 Z3307 112)⟩,⟨Z811,(R u63 Z1573 63),Z2548,Z3639⟩⟩,⟨⟨⟨Z156,(R (R Z3949 u14 14) u78 78),Z156,Z156⟩,(R u21 Z1050 21),(R Z1813 u97 97),Z2798⟩,⟨⟨(R u1 Z421 1),Z4120,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,Z2021,(R u121 Z3040 121)⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R u21 Z1456 21),(R u37 Z2281 37),Z3357⟩,⟨Z901,Z1620,Z2594,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3813,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z943,Z1725,Z2676⟩,⟨⟨Z184,Z4017,Z184,Z184⟩,(R u85 Z1110 85),(R Z1869 u108 108),(R (R Z2858 u117 117) u127 127)⟩,⟨(R Z508 u78 78),(R u57 Z1239 57),(R u112 Z2057 112),Z3168⟩,⟨(R (R Z666 u69 69) u78 78),Z1518,(R u112 Z2367 112),Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,Z1756,Z2692⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,(R u85 Z1158 85),(R u37 Z1913 37),Z2906⟩,⟨Z531,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2117,(R Z3210 u122 122)⟩,⟨(R Z775 u111 111),(R u63 Z1557 63),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R Z1788 u33 33),(R Z2775 u53 53)⟩,⟨⟨Z373,Z4076,Z373,Z373⟩,Z1194,(R u47 (R u37 Z1969 37) 47),(R u121 Z2938 121)⟩,⟨Z554,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u47 Z2183 47),(R Z3312 u127 127)⟩,⟨(R u112 Z821 112),Z1584,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨Z160,(R (R Z3954 u14 14) u78 78),Z160,Z160⟩,(R u85 Z1066 85),Z1822,(R Z2804 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1218,(R Z2033 u48 48),(R (R Z3100 u92 92) u122 122)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u101 Z2310 101),Z3424⟩,⟨(R Z908 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,Z1729,Z2680⟩,⟨⟨Z188,Z4023,Z188,Z188⟩,Z1129,(R u37 Z1879 37),Z2869⟩,⟨Z513,(R u57 Z1251 57),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u47 Z728 47),Z1527,(R u63 (R u47 Z2394 47) 63),Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z985 u81 81),(R Z1761 u97 97),Z2697⟩,⟨⟨Z343,Z4054,Z343,Z343⟩,(R u85 Z1168 85),(R u101 Z1934 101),Z2910⟩,⟨Z538,(R (R Z1336 u92 92) u122 122),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z783,Z1561,(R u112 (R Z2487 u108 108) 112),Z3601⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R Z1036 u92 92),Z1798,Z2790⟩,⟨⟨Z401,Z4106,Z401,Z401⟩,Z1200,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨Z558,(R Z1389 u92 92),(R (R Z2217 u108 108) u111 111),Z3321⟩,⟨Z883,Z1596,Z2580,Z3663⟩⟩,⟨⟨⟨Z172,Z3963,Z172,Z172⟩,(R u21 Z1078 21),(R (R Z1841 u52 52) u164 164),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,Z2043,Z3105⟩,⟨(R Z612 u92 92),(R u85 Z1487 85),(R Z2325 u111 111),Z3430⟩,⟨Z923,Z1640,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z960 u17 17),(R Z1737 u33 33),Z2684⟩,⟨⟨Z193,Z4030,Z193,Z193⟩,(R u21 Z1140 21),(R u101 Z1895 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z518,(R u121 Z1268 121),(R u57 Z2083 57),Z3193⟩,⟨Z751,Z1539,(R u47 Z2400 47),Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1771,Z2764⟩,⟨⟨(R Z347 u69 69),Z4061,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1180,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z543,(R (R Z1340 u92 92) u122 122),Z2161,Z3303⟩,⟨(R (R Z801 u14 14) u48 48),(R u63 Z1569 63),(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z151,(R (R Z3943 u14 14) u78 78),Z151,Z151⟩,(R Z1040 u92 92),Z1808,Z2794⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,Z1204,(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨Z564,Z1393,(R (R Z2221 u108 108) u111 111),Z3326⟩,⟨Z897,Z1606,(R Z2589 u122 122),Z3670⟩⟩,⟨⟨⟨Z176,Z3969,Z176,Z176⟩,(R u21 Z1085 21),Z1845,(R Z2829 u53 53)⟩,⟨⟨Z489,Z4150,Z489,Z489⟩,Z1226,(R u112 Z2048 112),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z616 u92 92) u108 108),Z1496,(R (R Z2351 u14 14) u48 48),Z3470⟩,⟨Z928,(R Z1654 u92 92),Z2641,Z3757⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
