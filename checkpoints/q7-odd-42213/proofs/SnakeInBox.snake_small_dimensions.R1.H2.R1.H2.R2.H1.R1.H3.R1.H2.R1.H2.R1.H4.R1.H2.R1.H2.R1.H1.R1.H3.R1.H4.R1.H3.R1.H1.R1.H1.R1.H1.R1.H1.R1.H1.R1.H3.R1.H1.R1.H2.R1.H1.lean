import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2715733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369177608216) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 13758931085) (lf 8523735143)) (node (node (lf 92918464454789) (lf 14227767331) (lf 92918464454789) (lf 92918464454789)) (lf 11879702671) (lf 990910679573102740) (lf 1153060609606910172)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297269) (lf 68725718556701) (lf 3277083)) (node (node (lf 102265051635858) (lf 16644923512) (lf 102265051635858) (lf 102265051635858)) (lf 1597507) (lf 123709622460577) (lf 3424599))) (node (node (node (lf 1089541) (lf 10469228572) (lf 1089541) (lf 1089541)) (lf 101716168335497) (lf 16040730831) (lf 892977)) (node (node (lf 113261375774854) (lf 16912449571) (lf 113261375774854) (lf 113261375774854)) (lf 3288670225) (lf 999917878962176150) (lf 140204578824415)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 8254873627) (lf 139103322218653) (lf 3506473)) (node (lf 8117414157133615939732) (lf 117111747289221) (lf 1892455) (lf 3457393))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 123709085573265) (lf 141303956054201)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1117012018962530456) (lf 3187075)) (node (node (lf 963853893275631750) (lf 14227955796) (lf 963853893275631750) (lf 963853893275631750)) (lf 8389107757) (lf 53332689936415) (lf 3277119)) (node (lf 123156108116120) (lf 127008023044231) (lf 843817) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1925150) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 8043744303020015894674) (lf 17114816731)) (node (node (lf 15944596496389) (lf 139650057355316) (lf 15944596496389) (lf 15944596496389)) (lf 105015777091763) (lf 16846119067) (lf 3293449)) (node (node (lf 119309428007061) (lf 15772418144) (lf 119309428007061) (lf 119309428007061)) (lf 8523341883) (lf 1008928926708973774) (lf 3424585)) (node (lf 55528894275589) (lf 1925327) (lf 1007723) (lf 83572547584016)))) (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 1695823) (lf 69826438291503)) (node (node (lf 756688309476966532) (lf 15033172003) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040452263) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 99516071190661) (lf 15033172035) (lf 99516071190661) (lf 99516071190661)) (lf 101716973658265) (lf 105181121531399715726917660) (lf 3490077)) (node (node (lf 51129237069845) (lf 17047576702) (lf 51129237069845) (lf 51129237069845)) (lf 1614019) (lf 9445746396616225063072) (lf 3277149))) (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 13893165199) (lf 1007667)) (node (node (lf 97317584773257) (lf 98967321215016) (lf 97317584773257) (lf 97317584773257)) (lf 97318457409704) (lf 123709622509781) (lf 1153061709118554302)) (node (node (lf 47830836371475) (lf 15033172040) (lf 47830836371475) (lf 47830836371475)) (lf 16845873339) (lf 139103053652125) (lf 3244331)) (node (lf 34636696870935) (lf 954875284410613892) (lf 131407143297191) (lf 3359091))) (node (node (node (lf 1543577607) (lf 11274616862) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 1728595) (lf 16711876792)) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (lf 1387137825643986964) (lf 8255152219) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 139652204838996) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916399665309) (lf 69825364451359) (lf 3408193)) (node (lf 417827) (lf 4899528773) (lf 991333) (lf 3391869))) (node (node (node (lf 22541666164743) (lf 11274616867) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 46730922074117) (lf 14228570196) (lf 46730922074117) (lf 46730922074117)) (lf 101717107859607) (lf 68725987057755) (lf 3178773)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216705567) (lf 1585320401457348688) (lf 3260747)) (node (lf 125905692598437) (lf 6241787981) (lf 2056427) (lf 12214992912)))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 6375989319) (lf 140203773255855)) (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 119311441748119) (lf 1720444884831944766)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 833265998702641304) (lf 123709890977949) (lf 3522847)) (node (lf 10478164998020038557708) (lf 1613893) (lf 59930162274341) (lf 3408225))) (node (node (node (lf 9463472261) (lf 10469572636) (lf 9463472261) (lf 9463472261)) (lf 828759099802173576) (lf 53331750412361) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 11274879016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 123709622509721) (lf 141304359002361)) (node (node (lf 100615582834835) (lf 1925192) (lf 100615582834835) (lf 100615582834835)) (lf 16845856923) (lf 1826911) (lf 3457327)) (node (lf 52231030431767) (lf 47834058006599) (lf 130857387475110) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1597470) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 6107619411) (lf 8389615707)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 14967087323) (lf 3326211)) (node (node (lf 153933305790472) (lf 14362173526) (lf 153933305790472) (lf 153933305790472)) (lf 139100905971885) (lf 69825364353055) (lf 3522881)) (node (lf 1466531) (lf 12101424440460528091144) (lf 8120999977) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 1490979) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 117112149942421) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 15436529766) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 53332555767885) (lf 3277079)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015844192430) (lf 193520556802128) (lf 3359055)) (node (lf 125906229502117) (lf 7315496973) (lf 8389500973) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 7449731087) (lf 7449976881)) (node (node (lf 918828892453707908) (lf 1335403) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703017) (lf 122609976631495) (lf 141304358985919)) (node (node (lf 7822122132367603810436) (lf 16643981379) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1116994424494424216) (lf 123709890928845) (lf 3309863)) (node (lf 103914654638229) (lf 55531042086981) (lf 129757741858980) (lf 3514795))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (lf 385059) (lf 6510223437) (lf 1728691)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 136903762026649) (lf 141304291885280)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 53332690001999) (lf 3506485)) (node (lf 88521223381137) (lf 56630687883271) (lf 6913040457) (lf 3449251))) (node (node (node (lf 11208351879) (lf 15033171998) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 14295916691) (lf 114248139091603012690067514)) (node (node (lf 46730922074131) (lf 12080472116) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571348) (lf 14967070931) (lf 3514795)) (node (node (lf 119307817394327) (lf 139652339056726) (lf 119307817394327) (lf 119307817394327)) (lf 1135011022429913260) (lf 140202833862871) (lf 3293509)) (node (lf 29139809902597) (lf 1794253) (lf 598057) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 1335363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 990910679573217476) (lf 139105067180221)) (node (node (lf 99516071190675) (lf 16912924796) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552431766) (lf 53332555702301) (lf 3408153)) (node (node (lf 10404369013426501148690) (lf 136354877866086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 21475344444) (lf 123710025113761) (lf 3490133)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 139104127393965) (lf 85772107743256))))) (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (lf 96218610196615) (lf 15906611405) (lf 8523735119)) (node (node (lf 92919001325701) (lf 14228414548) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 1761367) (lf 1153060609606910140)) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (lf 101717107875993) (lf 68725718491165) (lf 3293467)) (node (node (lf 119859250954395) (lf 16912449643) (lf 119859250954395) (lf 119859250954395)) (lf 565315) (lf 141302345441441) (lf 3490135))) (node (node (node (lf 872488965) (lf 10469269532) (lf 872488965) (lf 872488965)) (lf 101716705222821) (lf 14027448463) (lf 663601)) (node (node (lf 44533509398543) (lf 16912769148) (lf 44533509398543) (lf 44533509398543)) (lf 401425) (lf 972895731106496662) (lf 140204578824383)) (node (node (lf 17044108140551) (lf 17047249022) (lf 17044108140551) (lf 17044108140551)) (lf 12819341499) (lf 139103053717709) (lf 3522857)) (node (lf 8117414157133615939724) (lf 125907840311429) (lf 6912794663) (lf 3482023))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 123709085556881) (lf 17181909208)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 33538661834773) (lf 1117015867454570648) (lf 3195139)) (node (node (lf 963870385950048390) (lf 15772319828) (lf 963870385950048390) (lf 963870385950048390)) (lf 8389107741) (lf 69825498701855) (lf 3326271)) (node (lf 1335331) (lf 963883583311200390) (lf 8121016393) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 16643981342) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 1744981) (lf 17114816699)) (node (node (lf 29139004497941) (lf 1491011) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957927) (lf 9224371956933029675162) (lf 3293453)) (node (node (lf 119307817394313) (lf 136354475212896) (lf 119307817394313) (lf 119307817394313)) (lf 4228243487) (lf 1144037465621479630) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 1941739) (lf 9663922192)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201137176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 5436465223) (lf 140203773452495)) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (lf 12819226767) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (lf 136901614280873) (lf 105181121517887267174711324) (lf 3522845)) (node (node (lf 51131384569883) (lf 138555109113976) (lf 51131384569883) (lf 51131384569883)) (lf 1630403) (lf 15504023779) (lf 3293533))) (node (node (node (lf 2483134469) (lf 12215091228) (lf 2483134469) (lf 2483134469)) (lf 828759099802173604) (lf 16040845519) (lf 679987)) (node (node (lf 6493974569610265067656) (lf 12215189544) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318457409680) (lf 136903762043093) (lf 1153061709118423230)) (node (node (lf 47830836371463) (lf 15301640264) (lf 47830836371463) (lf 47830836371463)) (lf 12819325107) (lf 9298167940976811344076) (lf 3260715)) (node (lf 52231030431771) (lf 1026932878448541828) (lf 130857387704518) (lf 3391859))) (node (node (node (lf 4764803079) (lf 12080021534) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 5839167571) (lf 140754200232120)) (node (node (lf 14161207443) (lf 13087703092) (lf 14161207443) (lf 14161207443)) (lf 11363464594523139899412) (lf 6241869851) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 123159664394326) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100906021045) (lf 69825364418639) (lf 3440961)) (node (lf 811043) (lf 40136939708425) (lf 827465) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 11275624488) (lf 40133852209159) (lf 40133852209159)) (lf 15906218149) (lf 1531270608053633044) (lf 1711436586065690716)) (node (node (lf 46732801155093) (lf 14362787926) (lf 46732801155093) (lf 46732801155093)) (lf 105015642841255) (lf 68725718605909) (lf 3162391)) (node (node (lf 7969822190145161576596) (lf 15301697636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11732696719070832476190) (lf 193520556818524) (lf 3293515)) (node (lf 99517145063557) (lf 7315529805) (lf 1941613) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 122610110881991) (lf 1720444884026638398)) (node (node (lf 117110136348821) (lf 15436636262) (lf 117110136348821) (lf 117110136348821)) (lf 1116994424628740264) (lf 139103053766869) (lf 3178789)) (node (lf 88521223397525) (lf 46734412161093) (lf 13134568224772871192612) (lf 3440993))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 828759099802157192) (lf 5436465225) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 116559507521576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 136903762043033) (lf 141304359002337)) (node (node (lf 118207768879251) (lf 16643981384) (lf 118207768879251) (lf 118207768879251)) (lf 9224227824150620029082) (lf 53332690034775) (lf 3375413)) (node (lf 10551960982613777399830) (lf 56630687899719) (lf 1071983720075411622) (lf 3375481))) (node (node (node (lf 10134560903) (lf 589854) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 5839151123) (lf 8389615675)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 14832853203) (lf 3350935)) (node (node (lf 153933305774088) (lf 15772336214) (lf 153933305774088) (lf 153933305774088)) (lf 139100905971869) (lf 123710025195735) (lf 3547567)) (node (lf 1859747) (lf 12175328519692063703106) (lf 6778593321) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 1491107) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 121510599237829) (lf 141304224768237)) (node (node (lf 46732801122309) (lf 1491051) (lf 46732801122309) (lf 46732801122309)) (lf 855785096552530086) (lf 68725987057749) (lf 3293463)) (node (node (lf 17044376608787) (lf 139653278580836) (lf 17044376608787) (lf 17044376608787)) (lf 139650796044462) (lf 123710025212121) (lf 3375445)) (node (lf 125905692565637) (lf 100344827939109294114897932) (lf 139104127590605) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 100949364644900102929432590) (lf 909393)) (node (node (lf 1171471) (lf 1925283) (lf 1171471) (lf 1171471)) (lf 401453) (lf 118211661586583) (lf 141304358887647)) (node (node (lf 7822230218758660702340) (lf 16644595832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1531963) (lf 139103322218709) (lf 3326247)) (node (lf 121508719730829) (lf 55531042021381) (lf 125909249589412) (lf 3539297))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 483363) (lf 6510223433) (lf 137454121795762)) (node (node (lf 5570224147) (lf 126455112319016) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 136904298930329) (lf 141304291852512)) (node (node (lf 118209782145171) (lf 123159530176596) (lf 118209782145171) (lf 118209782145171)) (lf 4094074925) (lf 69825498701911) (lf 3522869)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 6913040425) (lf 3506553))) (node (node (node (lf 13355835527) (lf 15301640222) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 14698602707) (lf 17114833147)) (node (node (lf 29139004465171) (lf 15772057652) (lf 29139004465171) (lf 29139004465171)) (lf 828761849185206420) (lf 16846151899) (lf 3547567)) (node (node (lf 119307280507017) (lf 125359358771296) (lf 119307280507017) (lf 119307280507017)) (lf 1135011022429847708) (lf 140202833862863) (lf 3211591)) (node (lf 55528894308389) (lf 1925325) (lf 8120770601) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 1597603) (lf 92918464454791) (lf 92918464454791)) (lf 91277957943850287122137102) (lf 990910679573217428) (lf 141304224653533)) (node (node (lf 117108257235091) (lf 17047142526) (lf 117108257235091) (lf 117108257235091)) (lf 855784546461073558) (lf 68725987057693) (lf 3424537)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 175926021685296) (lf 141302345490593) (lf 3539285)) (node (lf 8412526040113556504708) (lf 14027432077) (lf 1067481769849749676) (lf 10200793112))))) (node (node (node (node (node (lf 286727) (lf 12215058456) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 15906480269) (lf 8523735087)) (node (node (lf 92919001391241) (lf 14362001443) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 1540282755446358086) (lf 1153060609606779068)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 105180088500219139439820828) (lf 3326235)) (node (node (lf 119859250946194) (lf 16913358972) (lf 119859250946194) (lf 119859250946194)) (lf 581699) (lf 9445746397716005191888) (lf 3539287))) (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (lf 101716168319113) (lf 14966972615) (lf 1657385143260282928)) (node (node (lf 44533509398537) (lf 17046683683) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 47830836387863) (lf 14227767368) (lf 47830836387863) (lf 47830836387863)) (lf 12685107379) (lf 121510330736797) (lf 3162411)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 131407143526599) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 286750) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 123159329751244) (lf 17181909176)) (node (node (lf 14161191059) (lf 139649252048936) (lf 14161191059) (lf 14161191059)) (lf 1387141674136125476) (lf 6376104027) (lf 3219847)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 68723570810909) (lf 69825364451415) (lf 3350935)) (node (lf 303139) (lf 1035941177349128326) (lf 8121016361) (lf 3309947))) (node (node (node (lf 1122313) (lf 16912449566) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 51132995510293) (lf 16846119099)) (node (node (lf 46731190542357) (lf 1597622) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957911) (lf 1810525) (lf 3326223)) (node (node (lf 119309428072601) (lf 138553498501216) (lf 119309428072601) (lf 119309428072601)) (lf 8523341871) (lf 1843297) (lf 3195211)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1958123) (lf 9663963152)))) (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 7449747535) (lf 140203773452463)) (node (node (lf 9887797121270329483268) (lf 15301640227) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 122610110882003) (lf 1720444884832075870)) (node (node (lf 117110136316053) (lf 15301640259) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 123709890978005) (lf 3359007)) (node (node (lf 10478020865789331144716) (lf 139654620758136) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1728707) (lf 8634112179769926238370) (lf 3318163))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 16040714383) (lf 1666398938913718322)) (node (node (lf 7674566190327676371080) (lf 11274838056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 119311441764505) (lf 1153061708313116862)) (node (node (lf 10256524826167014998022) (lf 15435874376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16845889723) (lf 8265136760400524181660) (lf 3309867)) (node (lf 34636696838159) (lf 1026937276495052932) (lf 130857387704486) (lf 3424627))) (node (node (node (lf 1543626759) (lf 1490974) (lf 1543626759) (lf 1543626759)) (lf 1925307) (lf 6107603027) (lf 2056315)) (node (node (lf 12013756563) (lf 12080185396) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 6376087635) (lf 3293443)) (node (node (lf 153933305790484) (lf 125358687682646) (lf 153933305790484) (lf 153933305790484)) (lf 139100906021021) (lf 52232641437727) (lf 3473729)) (node (lf 1351843) (lf 44535120437257) (lf 827433) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 12080021539) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 1531274456545656852) (lf 1711436586065690684)) (node (node (lf 29139004465157) (lf 15033876576) (lf 29139004465157) (lf 29139004465157)) (lf 105015642841239) (lf 51133398294557) (lf 3211543)) (node (node (lf 7969822186296669536392) (lf 15772450916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866551) (lf 1585320401457348688) (lf 3342667)) (node (lf 125906229469349) (lf 6241755205) (lf 8389501029) (lf 9664266256)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 5302181903) (lf 1144045712696787118)) (node (node (lf 95118293049477) (lf 876579) (lf 95118293049477) (lf 95118293049477)) (lf 3288719377) (lf 122610110881943) (lf 141304358985967)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 1116994424628740248) (lf 121510733455517) (lf 3227941)) (node (lf 103914654638235) (lf 55531042054213) (lf 130307497435301) (lf 3473761))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 6510223439) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 136904298930389) (lf 141304358969569)) (node (node (lf 100615582834823) (lf 16912449608) (lf 100615582834823) (lf 100615582834823)) (lf 1548349) (lf 69825498701915) (lf 3391797)) (node (lf 10551960982613777399822) (lf 47833655336967) (lf 843877) (lf 3408249))) (node (node (node (lf 11208302727) (lf 14227767326) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 14430150867) (lf 8523833435)) (node (node (lf 15944596496403) (lf 125356405981236) (lf 15944596496403) (lf 15944596496403)) (lf 101716973625493) (lf 16846135515) (lf 3416479)) (node (node (lf 101715094462613) (lf 136353804124246) (lf 101715094462613) (lf 101715094462613)) (lf 139100905906333) (lf 140202833862875) (lf 3178821)) (node (lf 1351717) (lf 1695949) (lf 991305) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 548899) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 121510599237781) (lf 141304224768221)) (node (node (lf 83418980732527781374738436) (lf 1925302) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552530070) (lf 53332555767837) (lf 3326231)) (node (node (lf 32437673631771) (lf 15435915366) (lf 32437673631771) (lf 32437673631771)) (lf 175926021685296) (lf 123710025179345) (lf 3391829)) (node (lf 125906229436549) (lf 14027432133) (lf 139104127590573) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 14027448519) (lf 7449747505)) (node (node (lf 9961593105863934074886) (lf 16643981347) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288670225) (lf 122609976533143) (lf 141304358887615)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 123709890928797) (lf 3408169)) (node (lf 6936696433977169445004) (lf 97926681079912863791333380) (lf 1062975421309026468) (lf 3391845))) (node (node (node (lf 13221601413) (lf 10469859356) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 53331750363153) (lf 2039929)) (node (node (lf 82814444134824463330082835) (lf 11275165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824083) (lf 1117015867454570708) (lf 141304157634784)) (node (node (lf 118209782145159) (lf 125358553464916) (lf 118209782145159) (lf 118209782145159)) (lf 4094074909) (lf 53332690001951) (lf 3277117)) (node (lf 123705863938193) (lf 127008023109831) (lf 991335) (lf 3539321))) (node (node (node (lf 11208417415) (lf 15435874334) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 14430134419) (lf 16980599003)) (node (node (lf 46731190509587) (lf 136351522422836) (lf 46731190509587) (lf 46731190509587)) (lf 846776247694688404) (lf 14967070875) (lf 3383707)) (node (node (lf 119307817394325) (lf 126458870415456) (lf 119307817394325) (lf 119307817394325)) (lf 1564735) (lf 140202699612375) (lf 3293511)) (node (lf 29140078338053) (lf 1695939) (lf 893035) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 589859) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 972894631594852500) (lf 141304224653501)) (node (node (lf 99516339626131) (lf 589891) (lf 99516339626131) (lf 99516339626131)) (lf 101717107974313) (lf 68725718556749) (lf 3490073)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 21475344432) (lf 141302345474265) (lf 3359063)) (node (lf 1368103) (lf 14832738501) (lf 1135037413930401964) (lf 10200834072))))) (node (node (node (node (node (lf 548871) (lf 10201096216) (lf 548871) (lf 548871)) (lf 100616656707719) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 684626317392527492) (lf 14362632278) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745419407) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 105181121531399715726983196) (lf 3391773)) (node (node (lf 1286173) (lf 17046683755) (lf 1286173) (lf 1286173)) (lf 680003) (lf 9445746397716005191840) (lf 3178845))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (lf 101716705222793) (lf 16040714439) (lf 1007699)) (node (node (lf 97316510998665) (lf 17046986878) (lf 97316510998665) (lf 97316510998665)) (lf 97318390276241) (lf 999917328870719638) (lf 1153061709118554334)) (node (node (lf 47830433718279) (lf 14362001480) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 139103053717661) (lf 3195179)) (node (lf 8117414157133615890572) (lf 1026937276964839618) (lf 127008828350631) (lf 3539313))) (node (node (node (lf 1105927) (lf 1335326) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 114912791199888) (lf 140754200232120)) (node (node (lf 10403111059) (lf 12215287860) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 6241869907) (lf 3227907)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 95509714816837451367415836) (lf 52232909938719) (lf 3375425)) (node (lf 319523) (lf 1035945575395639430) (lf 6912811049) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 17046683678) (lf 13745036271623) (lf 13745036271623)) (lf 12684992677) (lf 1531274456545771588) (lf 9372081034554964132026)) (node (node (lf 29138736029701) (lf 1491016) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091751) (lf 53332555817045) (lf 3358995)) (node (node (lf 6789122479188201341064) (lf 139653010145376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341855) (lf 1585320401457348688) (lf 3244363)) (node (lf 95119098552453) (lf 1679437) (lf 1925347) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 5436465167) (lf 131407143362735)) (node (node (lf 86321394720901) (lf 15302156388) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 119311441748167) (lf 1720444884832075838)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 136901614182553) (lf 139103322218715) (lf 3440927)) (node (node (lf 10478164998020038606868) (lf 139654889193596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1859779) (lf 1876069) (lf 3375457))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 828755251310133384) (lf 1712209) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 13087604776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 136904298930391) (lf 1148555359906676926)) (node (node (lf 10256777031044682629126) (lf 876616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824091) (lf 9298167940976811278492) (lf 3326251)) (node (lf 52228882882575) (lf 1630279) (lf 127008761233574) (lf 3506547))) (node (node (node (lf 4764917767) (lf 548894) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 5704933395) (lf 8523849851)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 101716973740197) (lf 8255135771) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 126458199326806) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996946589) (lf 69825364418591) (lf 3506497)) (node (lf 1368227) (lf 4899512329) (lf 8121000009) (lf 3506557))) (node (node (node (lf 40133852209157) (lf 12080930868) (lf 40133852209157) (lf 40133852209157)) (lf 15906218125) (lf 119311307530437) (lf 1711436586065559612)) (node (node (lf 46731190509573) (lf 15302312036) (lf 46731190509573) (lf 46731190509573)) (lf 100617327796375) (lf 68725718605853) (lf 3227927)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551833775) (lf 193520556818512) (lf 3490125)) (node (lf 125905424130181) (lf 7315628109) (lf 8389501005) (lf 116557896908816)))) (node (node (node (node (lf 1335431) (lf 10201423896) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 7449862223) (lf 7449976913)) (node (node (lf 112711552966797) (lf 1925155) (lf 112711552966797) (lf 112711552966797)) (lf 401455) (lf 119311441649815) (lf 141304358985951)) (node (node (lf 6641530511650192507012) (lf 1597547) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1116994424628641944) (lf 139103053766813) (lf 3309861)) (node (lf 88521223348365) (lf 46734143692805) (lf 129757741859012) (lf 3490145))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 53331750395977) (lf 1859763)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 123709622493337) (lf 141304224751841)) (node (node (lf 118207768879239) (lf 17046683720) (lf 118207768879239) (lf 118207768879239)) (lf 4094124085) (lf 53332690034719) (lf 3424565)) (node (lf 10551960982613777367054) (lf 56630687948871) (lf 8121016421) (lf 3424633))) (node (node (node (lf 13355786375) (lf 14362001438) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 14698586323) (lf 8523833403)) (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 14832853147) (lf 3449251)) (node (node (lf 101715631349911) (lf 138552827412566) (lf 101715631349911) (lf 101715631349911)) (lf 851282596235411612) (lf 123710025162959) (lf 3227973)) (node (lf 29140078370853) (lf 1679555) (lf 991273) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 1597475) (lf 40134926082057) (lf 40134926082057)) (lf 3288719375) (lf 119311307415701) (lf 141304224768189)) (node (node (lf 86321931657363) (lf 16644489336) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 68725987057741) (lf 3375385)) (node (node (lf 10404369013426366930962) (lf 15772467302) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 175926021685296) (lf 123710025179297) (lf 3424597)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 130307497500845) (lf 139647641436176)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 14966989007) (lf 893009)) (node (node (lf 113809185431687) (lf 16644333688) (lf 113809185431687) (lf 113809185431687)) (lf 401449) (lf 999917878962176198) (lf 141304358756543)) (node (node (lf 17044108140563) (lf 16913031292) (lf 17044108140563) (lf 17044108140563)) (lf 4228341787) (lf 139103322218701) (lf 3424553)) (node (lf 8117288054694580748428) (lf 125908377247941) (lf 129757741613220) (lf 3285391))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 6510223377) (lf 3080313)) (node (node (lf 10134659219) (lf 15771959336) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 1008925627905638552) (lf 3162371)) (node (node (lf 819738705199775878) (lf 126458065109076) (lf 819738705199775878) (lf 819738705199775878)) (lf 8389107765) (lf 69825498701903) (lf 3244351)) (node (lf 123705863905425) (lf 127007486173319) (lf 843849) (lf 3162491))) (node (node (node (lf 13355901063) (lf 876574) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 14698569875) (lf 16980598971)) (node (node (lf 46732801122323) (lf 138550545711156) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 14698569883) (lf 3178761)) (node (node (lf 119307280490633) (lf 15033262176) (lf 119307280490633) (lf 119307280490633)) (lf 4228341791) (lf 140202699579599) (lf 3342663)) (node (lf 55528894341157) (lf 1794255) (lf 909419) (lf 3539327))) (node (node (node (lf 84122371432581) (lf 1335368) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 990909030104334484) (lf 139104127525053)) (node (node (lf 117108525670547) (lf 1597512) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974297) (lf 51132995575837) (lf 3522841)) (node (node (lf 120409073885339) (lf 16643981419) (lf 120409073885339) (lf 120409073885339)) (lf 21475328048) (lf 123709890961569) (lf 3408215)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 1957999) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121232cc5e10cb1 0x14e424249918766 0x1ee43c94993876e 0xbd24cbc6fb132b) (w 0x7ac16f49998566 0x193c348499b821e 0x267e2258486933b 0x1e724d0c6270d21)) (q (w 0x1df4245479d8f96 0x268e0a886f70dba 0x14f424549a58a7a 0x26a607582c6934f) (w 0x1df24d5c55f093d 0x1f2c3e449ad8faa 0x19ac4d8c791135f 0x10041fe81a49367))) (q (q (w 0x1a4036800a936b 0x26e631b85ac936f 0x1a9a4ddc6010d1d 0x3040c049bd8c62) (w 0xc9c0c241938326 0x1bda4dfc19f034e 0x270e24389c1935a 0x7a4e2c62b090d)) (q (w 0x11e423d804101fe 0x272632d8680938f 0x7a4e5c44b08d1 0x1f4a4e6c0f90212) (w 0x27463e389cf8faa 0x193c2a7866f0d22 0x275607182c693a7 0x269a4ebc62b067a)))) (q (q (q (w 0x1ac44e449a7824a 0x237446f88e113b3 0x24cc25c892493b7 0x24a24efc80b13bb) (w 0x202c49989e18976 0x1e443e5870693c7 0x1f4c3ea87b28e0f 0x1f543b949e58c7e)) (q (w 0x1f2c3a449e78efa 0x27ae32d868493d3 0x1f4c4f6c7d50f1d 0x11aa4f8c56f13df) (w 0x27ce225848513ce 0x1ea636e87a90c59 0x27d6184830d1181 0x190a4fbc6b50c95))) (q (q (w 0x1ee439b49f98d62 0x27f63e5877493f7 0x27b43be49ff8f22 0x28063cc879693db) (w 0x28162b78a038e9e 0x15b2503c9e90e69 0x5e2504c7dd1402 0x1dda190c4cf0642)) (q (w 0x189c34644cf8f72 0x15a2506c4851417 0xc3c46e456993fe 0x1a0a4fac9f51152) (w 0x1f543a34a0f8cb6 0x284e35989ea9423 0x93a50ac6ed0259 0x1ac449b4a1783ca))))) (q (q (q (q (w 0x1bca50dc9351433 0x1b6438446f38d9e 0x1cb43c6876a943b 0xbda50fc23d07a6) (w 0xadc16c4a21840e 0x2896080801e9447 0x105620a84191419 0x1cbe11e86d30e5d)) (q (w 0x289e39a87cb0f69 0x81c17c4a298c7e 0x28b63c885709457 0x18a517c2bb05e9) (w 0xd4c3424a31840e 0x28d61ae837c9467 0x11ea377c7b10ddd 0x14941f24a378a4e))) (q (q (w 0x280c1be4a398a2a 0x6bc0d6856f1477 0x22a418188c6835b 0xc2417f88aa835f) (w 0x1b4c37a41af835e 0x28f6130824e8deb 0x7a51fc7cb0e69 0x23da48dc89f1236)) (q (w 0x24ca520c303061e 0x1ce2521c8b1061e 0x291e3bc8a458f32 0x249a524c46b0592) (w 0x15c2525c9330966 0x8242d84a4d93fe 0x29461a982d8949f 0x93a529c20105f1)))) (q (q (q (w 0x26842354a5586da 0x1b7436a87d30eea 0x1f4a52bc78f0f22 0x296e1be8a599422) (w 0x11b252eca0706fd 0x1e643bc4a5f949a 0x298e358864494c3 0x8ba532c30b0c89)) (q (w 0x1eda533c1cd039e 0x29a63a587b78f72 0x18fc23589fd0f69 0x19543484a6b8896) (w 0x29be31c82f694db 0xf92538c65d09c5 0x18ac2354a738a2e 0x29de396823c94eb))) (q (q (w 0x28ca53cc20b0461 0xff41f24a7b8a42 0x5f42714a7d89a2 0x29644dd445f88be) (w 0x4dc099801e94ff 0x211c428801e9503 0x2a0e27d819090a3 0x7a528c2b314a1)) (q (w 0x15ba542c1350262 0x23ea52bc54314ae 0x249a543c923150a 0xba44734a89877a) (w 0x2a2e32484550942 0xb1c4fdc9fb0f99 0x13ec1a2866f151b 0x28e44e34a8f81c6)))))) (q (q (q (q (q (w 0xb344fd866e9473 0x18ec0ed864d1523 0x239c18282e31162 0x4545124a93868a) (w 0x34c54988cd144b 0x24d42cb847d1256 0xf94291840307fa 0x20c432484e509a2)) (q (w 0x73c49884551472 0x2a4e27d8a92952b 0x76c14f8a5d0599 0x874138824e952f) (w 0x2a5c4588205043e 0x24d432f8677067a 0xffc200892b1526 0x18ec26d83e5073e))) (q (q (w 0x7c08080c3119a 0x11ec23c80d30082 0x2a2c51c8831152a 0x249422a86490c86) (w 0x73c1c589310786 0x19c2138c5a700c2 0x3ec00f46778bda 0xc1c4754a8b8216)) (q (w 0x2a5614f837e9527 0x28e41d084d50a5d 0x11ea54bc47d08f6 0x2a2c53ec47d14fa) (w 0x136c34b86669517 0x128254cc249048e 0x2a0254dc4551516 0x2a0622a8155152e)))) (q (q (q (w 0x2a5e40183011009 0x2a76183830d118d 0xc1c4744a97952e 0x19d431d4a9f901a) (w 0x554099847b057e 0x7a550c4551536 0x2012551c10301ee 0x1f22552c8010412)) (q (w 0x19c41bc8aa793d2 0x1cd43e5871c9553 0x2aae151837e8e3b 0x11ea556c3ff0bf9) (w 0x204a557c63b0cea 0x18ac1634ab18b9a 0x2ad629e87fa9567 0x128402080bf003d))) (q (q (w 0x135426d847908f6 0xb8c1884ab788aa 0x2aee29d856a9573 0x1ae255ec5d91001) (w 0x115451c4abf8d5e 0x1840e7838b0786 0x2b062ec880a9473 0x139423c4aa5954a)) (q (w 0x2b161a1837e9587 0x1e02560cac11001 0x2b263ec8ac78f72 0xd9c1be4acb890a) (w 0x1e4c3dc8760959b 0x2b3e32d86a68ec3 0x1b1a03ac0750fc1 0x2c3948ad18f62))))) (q (q (q (q (w 0x166c13585fc95a7 0x9ac1194ad58b2e 0x93a56bc5fd04ca 0xb6456cc34b06a2) (w 0x2c568876695b7 0xcb43334ad187a6 0x2b7615d863b05ea 0x17bc27b89b30acd)) (q (w 0x1a6417a49b38c4e 0x19ba56fc2bb0c76 0x2b8e2b88ae19362 0x2b5250bca1705b5) (w 0x1ec43b34ae5874a 0x2ba615982da95cf 0x1212575c5cb1025 0x29342334aed8a76))) (q (q (w 0x2bc615a824e95df 0x18ea579c5f30b31 0x93c57ac2bd0cbe 0x16641d181e9003e) (w 0x93a57bc5f30b2e 0x29ca57cc34d06aa 0xa1c0504a738a52 0x2bf64f7869095f7)) (q (w 0x2bfe1b385430ade 0x342368c6d30da1 0x99455646d3856e 0x7b42cc82330b36) (w 0x198431d4b018616 0x17f412086b9057e 0x2b5422d83a9001e 0x7a581cb0107ca)))) (q (q (q (w 0xae431d4b0581fa 0x199622d8665160f 0x119c584c3910b2d 0x2c363c8856a9617) (w 0x15aa3c1c7990f05 0x2c462798b0f8f1e 0x2c4436e877d0909 0xb3c55c4b118896)) (q (w 0x288e07e8a229573 0x2942589c99b003e 0xae41274b1581fa 0x2c660878a50962f) (w 0x2c3e3be86dd161d 0x2c762988b1b890a 0x11a258fc65d0c75 0x93a590c4f501e2))) (q (q (w 0x197432f83e50bf2 0x29cc57c86890d0a 0x2c9625f86429647 0x15c2593c43b0add) (w 0x2cae3358b299362 0x2cb62b58a0306f1 0x23ba597c4930c85 0x112c2424b318bda)) (q (w 0x2cd650383789667 0x10ec2b84b37858e 0x2cee570856a9673 0xdc259ecb0f134d) (w 0x1ab4331828505ce 0x19141e184250d4e 0x1ab259fc0610716 0x2cbc3534b41965e))))))) (q (q (q (q (q (q (w 0xb9c1b8832d165f 0x2cfc3228b41050a 0x2d0e2558642967f 0x2cfa5a2c29f06f9) (w 0x198c1274b3f8b52 0x2d26553866c968f 0x22d25a5c33f06fe 0x23ac1048b4d8bb2)) (q (w 0x17644734b4f924e 0x15ba5a9c8ab16a3 0x1e5c346866d0c2e 0x1b5436c87d30f92) (w 0x1d1c3a4874f0dba 0xa7c45846178c9e 0xcfc30b837f16ab 0x17c43364b57919a))) (q (q (w 0x8f45adc33f16b3 0x1b3c39688451096 0xd942ef83d30ed6 0xe1c22889b306c2) (w 0x1f24242899d0d1a 0x1b7436a877d0fa6 0x15bc204878f0f22 0x2d5c21d83c315fe)) (q (w 0x14ec32783af0716 0x1cb609289a48d9f 0x2696454884b00ee 0x1845a983010d9d) (w 0x1cb443346cf969e 0x1b3c462893700ee 0x19b2367cb4f075e 0x1f4c3e4868d0c32)))) (q (q (q (w 0x1e3c3c886dd0daa 0x10ec30b856f06fe 0x193c46388e7067e 0x82418588fb0a76) (w 0x23a230bcb4f0d9e 0x1b6c37f46cf8412 0x22ca4d9c1530dff 0x24943678b4f8bb2)) (q (w 0x2cfc55286171686 0x2d5e21f856e8c2f 0x239a30bc6170c89 0x2d7e2368b5d872a) (w 0x20a25b0c39508cd 0x8244634b6381ca 0x2d9e26787cc96cb 0x17ac1c8866b08da))) (q (q (w 0x11a25b4c5990b36 0x1de45b5c66f0c4e 0x1ce436b86d90f9a 0x29845af4b6d8e6e) (w 0x2da433788ef0f9e 0x87447d864f067e 0x82427985a70c8a 0x2d7e5328b6501d6)) (q (w 0x2d9636486c70015 0x7540ed8b6912e5 0x2db416382cd0c52 0x11a25b4c4f3067e) (w 0x1f3431586d70eee 0x2dbe5b6866f058e 0x2d7c2d38b691189 0x185c55280eb167e))))) (q (q (q (q (w 0x11a44f38aec96d3 0x18ac23449e78896 0x2dc639a87750592 0x13cc5b9c33f16dd) (w 0x193c30b8aa501d6 0x13840684b6996d2 0x7d431d801f0cce 0x92412382cf05aa)) (q (w 0x19a40e782110622 0x176445c42cf8c8a 0x23125bac5cb09c3 0x1dc0a94b778bb2) (w 0x10ec2f68b2a96f3 0x13842e988c50c9e 0x2ab42cd4b2b89e6 0xb3c11f82490b32))) (q (q (w 0x1840e7838b0422 0x150c42542cf8cd2 0x22a418082ce955b 0x12fc24784970bb2) (w 0x118c2d385650c86 0x185c5af8b691656 0xb3e3228aa5167e 0x185e29d8b0f15d9)) (q (w 0x24aa595c53b1621 0xc044734b5f8bda 0x2da41678645119a 0x14ec2a18856859f) (w 0x2dee02181f696d3 0x2df6466839511a9 0x5325b9c0eb16e5 0x2d744774b7f823a)))) (q (q (q (w 0x209c03b883096bb 0xfc0a9801f01fa 0xacc16c82d701a6 0x83458b82f49703) (w 0xe5445c4b83839e 0x2d765ae82091162 0x2b725c2c5431099 0x7c1d483d907b6)) (q (w 0x2b762cb85990086 0xb5a5c3c0430759 0x265438f4b898566 0xcb431d471f8ae2) (w 0x93c5c182b9132b 0x1c8a5c5c20d039e 0x1d841e847238db6 0xadc00f43d18ae2))) (q (q (w 0x266e16c899b0ec3 0x1ae25c6c205049d 0x2e463348b8f8aca 0x2b725c9c68b059e) (w 0xe2c3248497091e 0x1b6e36d873a95bb 0x1cee1cd83971255 0x2e22569cad30479)) (q (w 0xffc1d44b9583e2 0x2c042cc859b006e 0xc0456e4b0183da 0x18ec33382470422) (w 0xea422e82b707b2 0x165c2cc8043003e 0x2b7603081cf0716 0x86a5cbc30115d1)))))) (q (q (q (q (q (w 0xa7c038843f0e3e 0xf4238fc5d90fda 0x22c43f3843b00e6 0xa1c13e80af0e3e) (w 0x18ec56e8663049e 0xadc1ed83f50802 0x7c1d4808908ba 0x10c0ea81ed03e2)) (q (w 0xe2c2cb85990722 0x1840fe81cf075e 0x15c421d88b087a3 0xa1c13e80af0e3e) (w 0x17f4127840507f2 0x178c0fe81cf0cc6 0xa1e5bb893683fb 0x1f2436a879103fa))) (q (q (w 0xadc31d864d0cd6 0x7d400f808908ba 0x73c1c581d503e2 0x7f62f5866900c2) (w 0x2e5c108823f0bf9 0x166c1ff83a90082 0xf442f18b0103fa 0x19a403081cf0716)) (q (w 0xf460758b7083fb 0x11b40ea83910b35 0xf46075877507a2 0x18a438fcb6d058d) (w 0x2dcc19f80eb15bb 0x23325ccc8a916e7 0x13cc5cc85d916e6 0x198c15e863a9733)))) (q (q (q (w 0x2e762798b729737 0x7f45cc8209118e 0x118c55285a71726 0x172c4b941fd89e6) (w 0x2a925cfc9371733 0x297a5d0c4f316e6 0x23345be8ba38876 0x2e96394823c96fb)) (q (w 0x1bec0a9807716b9 0x297c2b887930dae 0x11a25aec4f30876 0xc045c04ba796ce) (w 0xcd41a188e70412 0x1b5c37c87cd0ce2 0x73c3ba87770daa 0x12421a8ad08eef))) (q (q (w 0x1e440a9814d0ae2 0x19ac3e486d50df2 0xe64313844d089e 0x1ddc23684690e76) (w 0x21f449788fd09e6 0x239a1ccc92b0bda 0xe6239dc8b10412 0x2df4030838b16ba)) (q (w 0x1d9c1e9439989e6 0x7f41cc8aa48eef 0xd2412743999742 0xc2c4cd8349869e) (w 0xb640f587609337 0x2a9c338476185be 0xd742f68aa896bb 0x2aa64c4896d0d5e))))) (q (q (q (q (w 0x13cc55483491055 0xca450b4aa9866a 0x2aa450bc5e90c66 0xc2c32484930ec2) (w 0x73c1c58209040a 0x19ba554c5a900c2 0x1f242338b7d8c4e 0x2d525c0c6d50eea)) (q (w 0x1e8c3d04b558876 0x2ea629886ae8f43 0x2eae49585cd1161 0x2eaa5d6c5cb1171) (w 0x34c5548baf96ea 0x172c46a4aa981ca 0x2aa45d9c8cd1763 0x7f45d083991726))) (q (q (w 0x1ac44b941fd954a 0x172c50d439992e2 0x196c5974a1b8732 0x2cbe49b89351553) (w 0x2aa45c9c5cb12e1 0x286e50d8b2f1732 0x3ac470830b0ec1 0x16a450d4bb581a6)) (q (w 0x93c2fb85989437 0x1984331821d07ca 0xa1417386a70422 0x190c3228b410926) (w 0x2ede03081cf0716 0x16642cd83ff1605 0x2ee60e7821d0442 0xffc1d480371605)))) (q (q (q (w 0x93a581c5990b36 0x7bc0f4801f1736 0x2ee4324848f1606 0x17644618209040a) (w 0x24d44c2898f176e 0x1840e785650716 0x2c0e1de85a70b52 0x7c127845d15e9)) (q (w 0x297a57ac1ef03d2 0xcbc0d2884309ea 0x116c020803d0c76 0x2ed412783e50752) (w 0x19cc2fa85f30722 0x16642cd867d0cf6 0x1764462820515ea 0x1ac44c489370876))) (q (q (w 0x169c03081cf0716 0x118c50d8b03077a 0xe4427a8ba29737 0x23842cd884301d6) (w 0x814532821d1646 0x2e8e4c48645039e 0x2ed639a87cb0df1 0x2cbc5548ba316ed)) (q (w 0xe2c50d8b031736 0xef423185a70b52 0xb4c13381f69437 0x10c1d483fd0d12) (w 0x87455c4aa98b2e 0x2aa62f98aa89573 0x19742f483e516ea 0x73c1c58ab90c76)))))))) (q (q (q (q (q (q (q (w 0x2c0e322821d08c6 0x2aa4597c5cd1255 0x2ae431d865d07ca 0x8744588931039e) (w 0x190c2478b030c8a 0xef423185a70716 0x1dd453a82c89553 0x1282581c6d50e6a)) (q (w 0x1a2c2b282e90ac6 0xef455281fd1436 0x10ec57f884896ef 0x19745bb88e716a2) (w 0x286c2d3863b0c9a 0x87455c864103fa 0x22c25bbcaa51552 0x165c5d74b9b975a))) (q (q (w 0x2ddc22e801f0086 0x169c03081cf0716 0x17cc5d74b77843a 0x19cc31d845b07ca) (w 0x87455c8b770bc6 0x2aa41de85a70716 0x7c0f98baa9553 0x73c4738b8b0576)) (q (w 0xdcc17a4ab99262 0x197c473820d16ef 0x2ae63458ab90c76 0x2dda5d1c03f05b1) (w 0x9041c5801f0576 0x2ddc0f98b7496ef 0x22fc455820d1716 0x2ae434581cf0bb2)))) (q (q (q (w 0x2aa43248497091e 0x169c55281fd1436 0xb620f9c38b00c2 0x172c4774aa984ce) (w 0x178c1d485969573 0x239a57acaf507b6 0xe2c57a8b779572 0x118c2d38061039e)) (q (w 0x2dda57ac2050412 0x7cc1048af503de 0x2bd607582c883e7 0xafa5b1c0eb16c5) (w 0xd9c52b4bb7819a 0x2ee61048b7694af 0x138c31d832f049d 0xf9433d86730bea))) (q (q (w 0x2ee457bcaf70b32 0x169c102838b00c2 0x2ee610488f5039e 0x2bde47a8af716ed) (w 0x1924249848f1771 0xe2c57b4bb9877a 0x2eee1c88a5e95ef 0x23d41f28af31571)) (q (w 0xe2c57b845b11ce 0xef42d38061039e 0x213255cc2050412 0x10fc3f64a5794ae) (w 0x2bc52b8af78876 0x13740d280a116c6 0xf422283e50082 0x19f433d83910752))))) (q (q (q (q (w 0x16642cd8af30bc6 0x8841858ab916ee 0x15941c58bb9043e 0xef423185a700c2) (w 0x286c102820903e6 0x2eea10fcaa503fa 0x2ddc415859b09ea 0x2c8a110c43b16c6)) (q (w 0x2994473822111ea 0xe2c1048205043e 0x2a941de85a7039e 0x1764455421f83e6) (w 0x1b543ba846c8443 0x15c42cd87910722 0x209c27a80e51736 0x2e2226ec43b0bb2))) (q (q (w 0x17d45d74a578602 0xe2c45f8a730d0e 0x19cc2cc8b7494e7 0x125c2478b8b14e6) (w 0xe2c1de8b230c92 0x169c26e820d15f2 0x29ce2ec81cf117e 0x116c1f28af3175d)) (q (w 0x2eba55cc8bf0716 0x2ae431d86730b32 0x8345398b2305c6 0x13741de81cf0716) (w 0x8842ec88bf0b4e 0x137610f81f3154a 0x29ce03b80730fcd 0x2ae60a989970ae1)))) (q (q (q (w 0x1662591c3011331 0xe442354b9b8bea 0x23345d580eb0b36 0xd4c52b88e69773) (w 0x15ac27a88311772 0x1f4c3ba87971342 0x1d3c36e86d50db2 0x150c1be87470e92)) (q (w 0x22c414f885306ce 0x7f450d85a709ba 0x7ce10f81f3154a 0x1be210fc6290d21) (w 0x13c423344dd93fa 0x1b0435f800a9437 0x2c4e1858b129773 0x8245ddc5d91185))) (q (q (w 0x7cc5dec93511f2 0xfc58241f383fa 0xc041a48a5705b2 0x32c31d41fd8566) (w 0x2efe25f8648960b 0x176449a4bc18602 0x2f1609288649787 0x8245e1cbc31185)) (q (w 0x1d542e6839c978f 0x48400586bf0d82 0x534235806900da 0x112c37b877302a6) (w 0x25c25e4c4f101d6 0x2f2e0ea81db0b36 0x122a5e6c4f50ad5 0x14f44254bcf823a)))))) (q (q (q (q (q (w 0x1e4430f857097a3 0xe4423387750daa 0x13cc2f58b310b2e 0x2cc621d88e68c3f) (w 0x1f2436a87910ae2 0xa1458e86ae97a7 0x19344158b130422 0x19c433583350686)) (q (w 0xe2c463861f17a6 0x169c2d48061039e 0x187e1d7844b09e6 0x7c06280bf15bd) (w 0xc0452b82d9007e 0xd745914adf8566 0x5341bc8b1d823a 0x1dd436a86f90e92))) (q (q (w 0x14f459e4bd388d2 0xdb4430824e967b 0x17a45a348619646 0x32c26c8460968f) (w 0xbc45a3863b0d5e 0x34c5cb826710c2 0xacc56f833517a6 0x2ea2178c463039e)) (q (w 0x1e5c337856b0c9a 0x1d3c36a86d90f92 0x212a430c37f0e92 0xe2c30f820d05e2) (w 0x112c2d385a900c2 0xbc61d784f3167a 0x210c072834317a5 0x238447d820d03fa)))) (q (q (q (w 0x73c1c582f11312 0xbc622584f300c2 0x187e23484dd0299 0xbc61d78b2b05e1) (w 0x2ea60e281c915e9 0x2c32178cb9d05e1 0x23aa586c6d50a62 0x7cc5de82cf05e2)) (q (w 0xd0c1bc4bd3954a 0x53408e8b2306ba 0x19ba5eac6f90e92 0x1f2423486270686) (w 0x20d45ea86d50eea 0xe2c5e9820d03fa 0x254c2798061039e 0xb3c1788ba111a2))) (q (q (w 0x2f4e55281f3177a 0x7f60e7820d03f9 0x266e0e7899b0421 0x25342f586271615) (w 0x1dd433b86710cde 0x7f44754b0b8f92 0x23445e980e5106a 0xe2c17889531742)) (q (w 0xb3c0f98aa500c2 0x76c4a642f1977a 0x76e07583d116e2 0xdf42b581b110ad) (w 0x1be43a48791029a 0x22d414f81db0daa 0x23ac07585a70412 0x76e07583af13ce))))) (q (q (q (q (w 0x76c4ac8b3d10cd 0x219a0edc6b1075e 0x2f2436e877d134e 0x23ec10488c50bb2) (w 0x76c35888a51242 0x2ea45e443d1875e 0x1dcc23583830e66 0x1e25b8c44b01d6)) (q (w 0x1b0436f8b71087e 0xe0c1e6800b0d7e 0x15bc09081270052 0x5340a98ba908d6) (w 0x1bdc39987730f1e 0x14ec576877d0dba 0x3ac1d7844b07a2 0x2ec23543cd83b6))) (q (q (w 0x1d54376839d025e 0x1c9439386c10d8a 0xd941b3833b047a 0x17341be837f06c2) (w 0x1bdc3a38773029a 0x1b4034829f01d6 0x1afe3dc86fa87a3 0x1c9e0a686c18e96)) (q (w 0xd9c08f8b7186fa 0x6b40974ba190ae 0x1e4c36b86fb029a 0x180c21a841b0ade) (w 0x1bb43b383d30a7e 0x1b0c36386c50d92 0x1b743b88ba1136e 0x2544075806907a2)))) (q (q (q (w 0x176414f8905110a 0xd9c42b41ad875e 0x1bec36b874b06fa 0x22d414f81ad02a6) (w 0xf344ac88eb0412 0x3ac0ed84f109ce 0xd9c42541ad8d62 0x1d1c14f837d03b7)) (q (w 0x1df410486dd1152 0x23842258aed118e 0x7a1e6c3af11a2 0x5321e8cb151632) (w 0x2c8c16c811d01a6 0xdf41bf835d066a 0x1df436e86f70e8e 0x209c421829f15da))) (q (q (w 0x824159830107a2 0x1840e783af0716 0x22ac1b38b4487a3 0x1df436e874711f6) (w 0xd4c589884d134e 0xebc1c583d11056 0x6b41e68061039e 0x2a940f982f10d62)) (q (w 0x185c43343d18896 0x112c1e884f5167a 0x2a9417886b1075e 0x15945e088ea87a3) (w 0x2a940d683cd08c6 0xbc40f983d10d62 0xbc632d86a8835b 0x1dd21e6c44b15d9))))))) (q (q (q (q (q (q (w 0x6b459243d193d2 0x6b62b2846303e6 0x21320f9c4631649 0xe2c1e146c5824a) (w 0xef45a68a888ecf 0x27a65a789248eeb 0x2c4e102820d16a5 0xdf458ac36710a5)) (q (w 0x10ec58cc8b1053e 0x2c963a3878f0ade 0x7640a98bb50591 0x1b1c00589b701ce) (w 0x21f411e87290d92 0x54a4dbc5d9119a 0x2ef60738ba180de 0x1b1c36b800b0df6))) (q (q (w 0x1ca42b786c90f26 0x22a4458823d0876 0x93c12889b710d2 0xd942f4865f0bbe) (w 0x49c31d868d06c2 0x189c31584531342 0x121424583870892 0x2c9436e877d0fa6)) (q (w 0xc042d383af0a76 0x1840e7821105c6 0xbc41438aa50c8a 0x73c589821105ce) (w 0x1b1e2d4864500c2 0x2132364ca110ef9 0x1b743be86fb934e 0x10ec394c56f0f1e)))) (q (q (q (w 0x23ec29d879391ce 0xe2c1e18425159e 0x1b1c1048483075e 0x1b1e55285a900c2) (w 0x284610481ad11d1 0x1b1c50884ab11d5 0x2492508c2090c86 0x1dd43b34b138bb2)) (q (w 0x1b1c50889e90956 0x1b1e32181ad00c2 0x27a23bac36710a9 0x2c744d04a118412) (w 0x1df43e98aed0916 0x6b45084b1d8a76 0xf92508c1ad11d2 0x144c126c2bf049a))) (q (q (w 0x2abc23d83fd0192 0x93431d4aaf88fa 0x11e433a85230a26 0x2abc05f801f0082) (w 0xef425584550942 0x169c03081cf0716 0x249a126c53116d2 0x2c9645a8aaf8bb2)) (q (w 0x2c945b4c4550941 0x2f06104864905d2 0x8245e084ab1649 0x936298853b049a) (w 0x1b743be89a71091 0x10ec2b7878f1793 0x26da5e9c3af0bb2 0x2684315836106ca))))) (q (q (q (q (w 0x4843be87d315da 0x1d1c58c4bd5824e 0x2f541288b8a9633 0x1df4576848b0892) (w 0x169c1d78b190dba 0x22c447e892f07c2 0xcec4db4bd58412 0x35c161836106ca)) (q (w 0x5341be837f00d2 0x1b7437b874702a2 0x2f5408e848b0efa 0x22c449788fd053e) (w 0x8241d78bd3119a 0xb0e030838b0786 0x26de1278673160d 0x190425582c31649))) (q (q (w 0x2a943638a11049a 0x269c42942c38412 0x2c645e9c6dd0efa 0x271a58cc3af0bb2) (w 0x11244138bd58a4e 0x1df439a8aed13ae 0x1e3c3c886dd0daa 0x22a4458843b0ade)) (q (w 0x2c661c583af1632 0xf9423c839f16e9 0x18ec2f4865d0cea 0x2c94212849904e2) (w 0x73c1c58b191782 0x9340d685a700c2 0x82455286c71422 0xb0e161864905c6)))) (q (q (q (w 0x1e441bf861d0add 0x1a3439a86d50e92 0x1f4c576862713ae 0x213224cc33d0efa) (w 0x2c661bc87d386ce 0x15bc3cb86d90e9e 0x231c473833d0876 0x23aa5e0c24d1056)) (q (w 0x2f0429389c708aa 0x2f0603081cf0716 0x2bb4415844917a9 0x1e3c36e877d0932) (w 0x231c473843b0ade 0x73c1d7838b1782 0xb0c508824d00c2 0x23aa24ccaa50d8e))) (q (q (w 0x249a3c9c3af0f26 0x12ac3c94bc18876 0x2a9412682c30932 0x23ea126ca110d8e) (w 0x1b1c12682c38d62 0x1e4e10482868933 0x1b1c358824d0932 0xc2c56c8760849b)) (q (w 0xa1c24cc1cf040a 0x18451286b11312 0xf924c4c38b039e 0x11f423d83fd0a26) (w 0xe2c1e184ab08aa 0x19241808b5097ab 0x8441598ada97af 0x8345a84adb839e)))))) (q (q (q (q (q (w 0x28945eb864115b6 0x9341c581cf00c2 0x2f5e10b86c71422 0x2f5e5eb85d91261) (w 0x8843c787d51639 0xef4592853b0ade 0x22fc4588bd50876 0x73c0308a25075e)) (q (w 0x23d424c4b1d8716 0x26245eb8b1d0412 0x1b1c508824d144a 0x93603081cf0716) (w 0xadc23f8037003d 0x98c16d82330c72 0x1b1e512876103ca 0x18ec0f58459003d))) (q (q (w 0x1b1c5788a2505b6 0xf7c1f0899b0a5e 0x285c25583c307aa 0x81418587610c92) (w 0x18451285a70412 0x214a363c38b039e 0xe942cd49898bb2 0x2bc63198abe9337)) (q (w 0x159412686c716a5 0x2bc416c4b1d841a 0x1b040a84bd58c8a 0x2f6603b837f17af) (w 0x93c1948323157d 0x12ac1e183e1084a 0x191432482d904ce 0x84418082b3172e)))) (q (q (q (w 0xe2c51286c7163a 0x16a403081cf0aca 0x6b458986c7849a 0x289436788b2944b) (w 0x19b2363c1ad0d8e 0xa7c5a546cf867e 0x2afe0738152944b 0x1d9a589c5cb1279)) (q (w 0x1a2c5c74b1d80c2 0xebc37d4b8f849a 0x21325edc8eb0df7 0x1e3c5eec56f0a7a) (w 0x23ac5ed877d0dba 0x18a43374bdb8876 0x1cd43e48bdf858e 0x2f8e3c88be18daa))) (q (q (w 0x2f6e1de8bdb11cd 0x2f96156835d166d 0x1b541ae874906f1 0xb1c32687350d5e) (w 0x2a3e071833f151e 0x10bc04580af0fd1 0x2a0c03280a50522 0x1c240a9837f0ae2)) (q (w 0x1b6437c87490f22 0x13ec3e487cf0daa 0x2a3c58687348117 0x13ec071833f058e) (w 0x19bc57d808a814b 0x38c27d80a50c52 0x12ac51c408b867e 0x22c41580a5963a))))) (q (q (q (q (w 0x23e447a88fb17b6 0x93455285a900c2 0x2a22045cb8f1422 0x17b4270442f8876) (w 0x1bf452282c689c3 0x14f443246d9829a 0x28e64f6856e8e13 0x2cf44294a458916)) (q (w 0x10be1d7842f0876 0x1202541c12510a5 0x1cb44324a8f874a 0xebc49a8b0d80ee) (w 0x22c10488c3154a 0x25c259ec24d12ae 0xb342e98bcb073e 0x1be41f286d50e6a))) (q (q (w 0x38c31d8153156e 0x1dc42082e3067a 0x115449a80a50c92 0x230c59e83bd0956) (w 0x1840e7838b130a 0x824508824d0b4e 0x20e24c2caa50116 0x11e4413839f0ba6)) (q (w 0xf9459d84e509f6 0x17a43268ab7014a 0xb8c250863b0a62 0x1154138864905d2) (w 0x73c1c583bd0956 0x28440d685a700c2 0x261419f808b0412 0x1dc3968820956f)))) (q (q (q (w 0x271c41a8831104e 0x1840e783af0716 0x6c410c88488e5b 0x54c1bc837f059a) (w 0x1be43a48737029a 0x1f243e686d50dae 0xcfc272866f1676 0x1a6433342198e5a)) (q (w 0x17a45c582f50482 0x2c9234cc6330c62 0x1cd4163862b0912 0x1be436e86d50efa) (w 0x1a6408e814d0dee 0x169c1d782190c82 0xf7c3268631067e 0x8244c28ab7163a))) (q (q (w 0x2a941268a110116 0x31c0d288208433 0x166400f826904ce 0x10ec41846d7874a) (w 0x31c52281a50e5b 0x7c13482670a7a 0xe2c1d285990dae 0x2d7a36bc11d075e)) (q (w 0x2c945a386d709c2 0x11fc2f585650d72 0x19bc33684e50c62 0x1dc42444e18c9a) (w 0x269c59246d790a6 0x1df437c81510dae 0x1f1c3e486dd0daa 0xcfc1d7811d09c2))))))))) (q (q (q (q (q (q (q (q (w 0x1e44217857089c3 0x139433787c90daa 0x138434c864108f6 0x2c741ef821901a6) (w 0x1840e786310c9a 0x824508824d0b4e 0xcfc552808b041a 0x212210ccab7130a)) (q (w 0x1df45d589a70bb2 0x1d1c23786dd15aa 0xbac1bc86490c76 0x2c94357835d05ce) (w 0x2312175c5650d72 0x15c2217c8b50a76 0x1d243c8837f16aa 0xbaa270c985067e))) (q (q (w 0x1f2c3e4866f0c9a 0x16a42d383af09c2 0xf84508824d154a 0x22c1de842507aa) (w 0x18ea270c985067e 0xbaa34cc4590576 0xcfc27084fb0432 0x169c1d7808b130a)) (q (w 0xf84508824d0b52 0x2a941de842507aa 0x23444d288cc8433 0x1b1c55283af0432) (w 0x22c4634219877a 0x22e36382190412 0x23e41828b0d1185 0xb3c3228957126a)))) (q (q (q (w 0x2a941d783bd0116 0x2d0c1e1408b849a 0x26cc3cd42198716 0x14c453e856b01a6) (w 0xba445484a100ee 0xf0c2558455060a 0x231c46d80610716 0x236c052882909f6)) (q (w 0x19241388ab711be 0x2a941c583c30956 0x8640d686c7049a 0x22e0308a110116) (w 0x2963e7873917bd 0x51425c8a970c91 0x280c2b841ad8116 0x9362ec88cc8433))) (q (q (w 0x22a2138ca9d0115 0x231c10482cf8bb2 0x10ec51c42eb919a 0x23a447384e1879a) (w 0x1b5614386c78a76 0x1b5436bcb4d1495 0x83435884b30c7a 0xf841d7849915b6)) (q (w 0x273432484b30786 0xe2c0458061039e 0x2eec5808b928933 0x126449a85a70716) (w 0x12cc1e183e105d6 0x1841c582710c92 0x19120d6c1ad0116 0x22c0a281ad152e))))) (q (q (q (q (w 0xbae21d8a44835b 0x3c424cc4f513cd 0x263c0d088410dab 0xcc44a389570a56) (w 0x159432f83290cc6 0x10bc27088c48343 0x138645988b51162 0xc1c36ec4b30c91)) (q (w 0x2b239bc08b0e6b 0x11844db407f80fe 0x10c00785991736 0x18ea1d3c3a70752) (w 0x7dc15c800f08c2 0x166c33985f5049e 0x1b5441c47c78b2e 0x20c21ccc399129a))) (q (q (w 0x2e7a36ac8270ba6 0x126636a80f10932 0x24da36ac5d91495 0x69427286170b96) (w 0x112c0ae8499030a 0x236c2ec892a91b7 0x18f402282670daa 0x9040ae8163001e)) (q (w 0xe6424c86d4808b 0x13845c58045012a 0x1ac4324863d02b2 0x2f1c1ea83a70f8e) (w 0xb0410683af060e 0xf7c0078461039e 0x6b410487370786 0x1841c585a70116)))) (q (q (q (w 0xe6424c86d6808b 0x18ec0d0824f012a 0xc401c816705de 0xe6183863d039e) (w 0x19d431d82b90309 0x2be4551819d034e 0x256030838b039e 0x2540aec4990731)) (q (w 0x118402280390dae 0x1ac4324863d001e 0x2f1c1ea83a70f8e 0xf0c1ef83af060e) (w 0x834045873700c2 0x169c0d682c10412 0xdca01cc1cf0716 0x172c4a6404582f6))) (q (q (w 0x185c49b40959496 0x17ec34384e516ea 0x3441b986310482 0x57457c8aa3008a) (w 0xaec17a80950896 0x1f1c01c8a85003e 0x73c5e386b1074e 0xf5410682c10c7a)) (q (w 0xe2c1e1864907be 0x8242d3873700c2 0x22c18383af035a 0x1f1c2e6893c8073) (w 0xe44a388b3074e 0x1cdc1e183d507be 0xb04030838b039e 0x169c0d68209041a)))))) (q (q (q (q (q (w 0xe604583070c8a 0xf0a022c4b90c91 0x11401c83e10dba 0x22c030838b060e) (w 0x2bcc5bd85968073 0xea42cd415d8be6 0x18ec15f800f03ee 0x58e0ae83e50cba)) (q (w 0x5740b1845b07c9 0x58e2e688ee82bb 0x9243218aa102ba 0x184108823f048e) (w 0xb042598649061e 0x290a0bdc1cf0716 0x2a840ae817b175a 0x84411f82470492))) (q (q (w 0xef43248643061e 0xe2c31e81cf0966 0xb0404585a700c2 0x1b1a0aec039035a) (w 0xc3c02288eb075e 0x2d4c0ae80390116 0xe4161417b8072 0x2b3c18782868343)) (q (w 0x10940bd81a10c8a 0x1841c5815d0786 0x23e20aec08b0b52 0x2c8201cc15d0072) (w 0x57622584f5149a 0x1c7a0bdc43b1269 0xb2a0d0c34501e2 0x2c3c24541ad96da)))) (q (q (q (w 0xd9c34842c38a7a 0xe9e1a28b3a8733 0x2a6a24cc30f0089 0x18ea270c38b077a) (w 0xe2198c331065e 0x1e6405246759722 0x1b1e59080f10ef2 0x2c6a36acac70909)) (q (w 0x13cc1d7844b0a7a 0x2f042b846dd8072 0xcfc58587cb0f22 0x13cc2d386dd0e3f) (w 0x23c03f46dd8072 0x1c7e279871e8e6f 0x98c1acc32706b1 0x1de605881a7033e))) (q (q (w 0x198c108836d0d5d 0x216a1b6c1cf048e 0x17f42cb87c78b96 0x1cdc1d487790122) (w 0xb0433481cf1546 0x20c00f409188c6 0x208421d815c8ef3 0x1b1a46dc1b910a6)) (q (w 0x1b1e19f844b09e6 0x1841c5809110a5 0x10a420e83d507c2 0x14ac46d86c71042) (w 0xe2c1e183d507be 0x118c334856500c2 0x169c04586dd0e3e 0x10fc3f140918072))))) (q (q (q (q (w 0x14ae27987970ae2 0xd741bd82a30fc5 0x193458d85310d5e 0x1e643a787cf0cde) (w 0xebc19f80910a56 0x1c7c22584f30b52 0x169c01c86750dba 0x10ec4ee86488123)) (q (w 0x1d3c3cc87970ade 0xa7c31e853d06fe 0x23a410488b310aa 0xe419f808b008a) (w 0xc1c1878b528a57 0x14ae048808b0a56 0x14ac49c8a930089 0xf0a048c0910116))) (q (q (w 0x2a7c324452b884a 0x2182363c4b3028a 0x22ac108829f050a 0x73c3248307061e) (w 0x192236ec4f30966 0xcfc36e471f860e 0x1f8e21d88528dbb 0x1aba36ec0610db9)) (q (w 0xa142708a8b1502 0xc1c18782110492 0xe2c0e7804508aa 0x19a42b285a900c2) (w 0xef404584b30072 0x138436e86c689c3 0x22c2d486750122 0xc3432440918072)))) (q (q (q (w 0x19242ec89f489c3 0x19d627088cd0c7a 0x1b1e048808b0966 0x9c236ecbd11621) (w 0xebc36e42718122 0x9c402288cf0072 0x24436388d10116 0xd6e133835a8123)) (q (w 0x8245cb8adf06da 0x1841c581cf03fa 0x1de20fec5a90b4e 0xdb616d8233056e) (w 0x24f236ec205169d 0x1e6458087cf0cee 0x15c40fe87970422 0x15942d3843b0d72))) (q (q (w 0x13ec19a8425139a 0x249436e83491066 0xf0c1f080390cd2 0x24403086c70716) (w 0x22c1388045039e 0x8441428bd483fb 0x73c3b082d90566 0x1d863348af08dbb)) (q (w 0x2ccc29e87e30ae1 0x1f2c3bf8791012a 0x7d4326866f0f92 0x18f400f84610c76) (w 0xb6c27984e1008a 0x2b540fc4095939a 0xb6c04a800f0752 0x8fc14282050ec2))))))) (q (q (q (q (q (q (w 0xf7c02285a7075e 0x109436e81fd066a 0x1b1c1e183e107aa 0x24404581cf139a) (w 0x16a42b2866904e2 0x25601c838b00c2 0x18ec5c180cb08c1 0x99c12783290646)) (q (w 0xe2c0e782b3172e 0x98c1b641fd8b4e 0x1abc191824f04ce 0x7f41088a170d72) (w 0xf7c21286dd012a 0x2444e683c307c2 0x73c3638271008a 0x15942d480610716))) (q (q (w 0x24601c86690116 0x84404ac30f0c89 0x2440458061039e 0x9c6183864483fb) (w 0x190a1b6c0910116 0x169e47483c38972 0xe2c5a0852b0d59 0x18f459586d68a57)) (q (w 0x169c32183af0966 0x2441b681fd040a 0x14ac47d80390116 0x2441b681fd050a) (w 0x190a01cc5a900c2 0x2a34336408b8976 0x7f625786428123 0x19121b6cb3f11f5)))) (q (q (q (w 0x1e4c1b6452b8602 0x82447d436d967e 0xffc2cc45a7850e 0x12ec27046c78b36) (w 0x1b762ec89288daf 0xdb42d386b50072 0x1de609288588ec3 0x682393c72706fd)) (q (w 0x82447641a18a02 0x169c35a8761116e 0xe621b6c03906da 0x2d9c33743998a9e) (w 0xd1407885011396 0x1d8625586488b4f 0x20aa3c9c3bd097d 0x14044e5479781ca))) (q (q (w 0xb5a3f1c0e50f93 0x994341863304c2 0x236e300868c90c3 0xdca4c2c50108d1) (w 0x16ba4c7c23f0482 0x340a049a58b16 0x2e8c52b49b3801e 0x117425149b78566)) (q (w 0x4ec48d49c78276 0x1dc03887ec939b 0x52e37f814a80e3 0x14044f3cba70cdd) (w 0x2846072864f13eb 0x90415a81f905ad 0x17c03082f69487 0x293621386149497))))) (q (q (q (q (w 0x192253ec58b0b59 0x14442c34a81895e 0x17b433645118aa6 0x17fc1d785b2950b) (w 0x5bc019816a9517 0xb64191835a951b 0x26b43d9435b85b6 0x2da254dc4871527)) (q (w 0x17fc2d54a9d8952 0x176c2e2892c953f 0x24fc225894e9543 0x28f613f8a3c9547) (w 0xb5a552c0370b35 0x18dc16d4ab78c6e 0x2bc61fc858895bf 0xdca368c6d10015))) (q (q (w 0xd9c4e94b018646 0x29561b78a5493a7 0xb6a585c5010cdd 0x6240d94b0d83ea) (w 0x1dcc387846b08ce 0x1df43c087d50f72 0x1c3e2258395090e 0x1aa43bec28905e5)) (q (w 0xbda3c0c65b06de 0x2c3e1598999050a 0xdec588ca590d25 0x2c3c5804b1b8c02) (w 0x2aa416d4b019332 0x2cae14f8b1a9553 0x2c6e2a783671635 0x274a1e8c3d106f5)))) (q (q (q (w 0x1d424e9c3430a02 0x1f7c1bd87518ea6 0x2cf652a89989667 0x153c1cc8ac9090d) (w 0xaa25a0c64f167f 0x2c0416c4b4d84c2 0xa843f04b018566 0xacc3c08ad88543)) (q (w 0x28462258a108fc3 0x4625aac0c50c75 0xbca08cc015001a 0x146c23d4b5f80ba) (w 0x2dee1d78a9e96eb 0x25e25c5c0f11309 0x162c2d54b8f8b82 0x2e4e2ff85b29723))) (q (q (w 0x1b563ec854f0da9 0xd9c3278b330731 0x1c463a98710973f 0xe625d1c64f0d1d) (w 0x29a41be4ba78c9e 0x2eee1b38bad8c7e 0x2f0649a83431061 0xe741e98ae70ead)) (q (w 0x2e9c1b38a5a8eaf 0x16602c8afa94b7 0x199a15fc1d1057d 0x179430945e98bd2) (w 0xf161c583c48c27 0x11822c6c38f0b19 0xe241d44461871a 0xeae1c483aa8753)))))) (q (q (q (q (q (w 0x8421d6c3890759 0x73c10a4211839e 0x84e0e78212842b 0x18521e3c38b078d) (w 0x178c2fd46158bca 0x17f62f185fc8bf7 0x7da0fcc1cd03f1 0x7340fd41f7839a)) (q (w 0x199e1c48b8683f7 0x28f2573c32f176d 0x17945264a3d839a 0x7fe0e381fe949b) (w 0xeea1cec3830739 0x7140f143bb870a 0x2a1e4538a8683c7 0x1cda4dbc301136d))) (q (q (w 0xc1432447378372 0xd461a8886095f7 0x290a430c5e315ad 0x152c20a424b8496) (w 0xe9e27d83a6882b 0x2a366c6cd0015 0x1b2c00546c38d86 0x2f637380bc8017)) (q (w 0x8f2365c7250479 0x1cc413d423d8e56 0x1b9e3b183d284f7 0xf4a392c76507a5) (w 0x1dac1e9472b8ed2 0xf4e3b683d28e63 0x106a1f9c76f07e5 0x1eac316441b8ee2)))) (q (q (q (w 0x1d963d6862c8ec7 0x1962316c7af0c59 0x1efc32c47698f8a 0x1c363ea870c8cb3) (w 0x106a05ec7d50179 0x1f2c3b1441b8faa 0x9ee3d1827a8ec7 0x1bf23b2c7b90ec9)) (q (w 0x1e641f946fd8f32 0x1c2e3a9870a87e7 0x1b2a375c7c10dd5 0x1f0437346cb8f82) (w 0x19663e086588dcf 0x1c92361c7c30d85 0x1ec438a47258f86 0x2e3cf800a8e2b))) (q (q (w 0x1caa11ec79f0479 0x1e34370472b8f3e 0x1b8e3c686e28dc3 0x1d62381c78d0e05) (w 0x1e343ae47538f1a 0x1d763c6878a8eb3 0x1cc2366c78d0d99 0x1d143a147318f1a)) (q (w 0x1b963a286e48e87 0x1c6a382c7450e09 0xf7400f471b8e8a 0xe361c6801e87bb) (w 0x7a1c4c389003d 0x245c00f474590ee 0xe061c0801e8ed7 0x7a1c5c38b003d))))) (q (q (q (q (w 0xf5c00f438f871e 0xf8e1f1801e87af 0x7a3b6c8af003d 0x23fc00f476f921e) (w 0x1e2e481801e8ee3 0x7a3c6c91f003d 0x241c00f47999246 0x1e8e472801e8f3f)) (q (w 0x7a3d5c913003d 0x242c00f47ad9012 0x1ec6465801e8f5f 0xf9200fc82f003d) (w 0x21ec1f2401d803a 0x4e00983e48f73 0x1ee200cc01907c9 0x74c2c643e59136))) (q (q (w 0x1ee60e88ae68b1b 0x1daa3a2c1c30e89 0x21e41c0476b9132 0xe3e0e9838e8703) (w 0x1dba3b6c86b0ed9 0x21fc3b8476f911e 0x1e2e441878a8ee3 0x1e623c6c8a30f19)) (q (w 0x221c3cf4799914e 0x1e8e43987a28f3f 0x1eb23d5c8930f55 0x222c3d747ad8ffe) (w 0x1ec643787b08f5f 0xbe200fc825003d 0xabc56947bf9706 0xb1c0ec87c18562)))) (q (q (q (w 0x7448d41d9859a 0x1f0e4c080130032 0x1f1609a81310711 0x246a3e5cbe10e91) (w 0x16ba3eac1350262 0x9b434248098412 0xaaa417c5fb104b 0xadc16d42ab84fe)) (q (w 0x295417a487783da 0x18fc534837890f7 0x223e19e888786ce 0x2b3c355828d06e1) (w 0xed45b243718cb6 0x2266243848b08a6 0xb6a44dc60111ad 0x24aa457c2b303d6))) (q (q (w 0x1a02465c5c90baa 0x5cc05e482f905e 0x29a431f40bd8562 0x4d409887b082e7) (w 0x23fe10485ac91cb 0xb5a481ca5d0589 0x92c15a8907807e 0x113c2268ad08497)) (q (w 0x242e072846c889b 0x243e27a80e514bd 0x244e33889b11671 0x54c26ec4dd08d9) (w 0x247e27a80e5122f 0x28fc4fe8a75058d 0x26c656e8b6e9247 0x1aaa521c4ab0c8d)))))))) (q (q (q (q (q (q (q (w 0x2eec42a4a698cb6 0xad412582d894eb 0x29b629a8a6c95a3 0x2b4e21a843907a5) (w 0x15aa56bc6310945 0xa7c53a4add8a6e 0x4bc00586f094eb 0x29b44f7856a8de3)) (q (w 0x15aa573c4e70a6a 0x2b725b7c4e70a6a 0x47c0a64b8389ce 0x26842344b8781b2) (w 0x1e443c789fd139e 0x15743e14bb78ad6 0x2f2e1b38862978f 0x1cf25e8c54310c5))) (q (q (w 0x1a121a3c347047a 0x144c3e1473d8806 0x196c50786850806 0x1e6c3a88acc97ab) (w 0x1b325edc5430ade 0x10e42b84bdf81aa 0xda61b4869097cf 0x15c25f4c07702a1)) (q (w 0x193c5424beb89e6 0x19ae2f0866a97db 0x27325f7c6530cdd 0xe0c23349cd827a) (w 0x9e43494bf1870e 0xacc18b427984ea 0xf4a18bc2df05ba 0xa2456c46f58dea)))) (q (q (q (w 0x19aa5f9c1cf0bca 0x954338466b8bba 0x2fbe19c8bee97eb 0x2fde03680e902a5) (w 0x142a5fcc6ff0f79 0x2d943c480d901aa 0x1a3206ac7770e56 0x6da3c4c5e10bbe)) (q (w 0x11fa13bc27504ee 0xd841bc4bfb88aa 0x2ffe021838897fb 0x300619c835f06f1) (w 0x2ee06c80bb08d1 0x4c00e80190edd 0x2fd612b8bf49807 0x11fa602c6fd0299))) (q (q (w 0x1a42603c4550226 0x7345ff4c0986ba 0x302e1b1837c97ff 0x2082606c6ef025d) (w 0xff42974c0f8a4e 0x265c0a8452f88fa 0x2ff619c8bfc9823 0x304e149829914ed)) (q (w 0x7400980190f3d 0x273c348495392a6 0x1d041b54c158e8e 0x25bc2e989328e83) (w 0x30664e684a0982f 0xde260dc75106f1 0x1d2c1bc4c1d982a 0x1b040a94c1f8d7e))))) (q (q (q (q (w 0x308e4e786929843 0x1a1a588cb1106f9 0x28042b84c258cbe 0x11f41fe83aa984f) (w 0x3c0808c2988f6 0x92e12583729857 0xc045c489b703f1 0x30b600c8bfe83f3)) (q (w 0x1cc25a4cb4906f1 0x1dda617c53f0a6a 0x214a29ac53f0a6a 0x308c3c74c318a86) (w 0x1154255847a9847 0x30d62ff86929867 0x283a501ca030ad5 0x17645974c378d62))) (q (q (w 0x30e635f8148965f 0x15aa61dc4f30ad5 0x73416b4c3d89f6 0x265c2b74c3f83a2) (w 0x23e2621c1531883 0x2d741bf4c4589e6 0xb725aec3410be2 0x2c7c1f24c47856a)) (q (w 0x31261c7838b03a2 0x16bc2d582890421 0x16362f3858c9897 0x127c1c786970c75) (w 0x27fc2344697938e 0xb624ffc56b138f 0x9ac3434907920e 0x313e1468612989b)))) (q (q (q (w 0x15aa39ec73d186d 0x29fc1be4c519402 0x11741c64a7f8c9e 0x15ac4f7868c98a7) (w 0x3156327868c93df 0x315e18087e103f1 0x315c341826b14ad 0xc04358865b0fc2)) (q (w 0x295e1b38b108fc3 0x316642b8c578a86 0x302a62dc4210c29 0x2fc44804295852a) (w 0x302e1ff83aa97e3 0xbca62ec0650459 0x15ba62fc20106de 0x17ac3384c618a82))) (q (q (w 0x31962ae849e98c7 0x27f44d78b7d1309 0x31a63da863e98cf 0xdb42d64c6b93fa) (w 0x31be34585ab18db 0x17c212849d0ecd 0x2cc0188098893b 0x1adc32340318162)) (q (w 0x1202638c4bb0133 0x1f743494c738a36 0x31de25d89f698eb 0x5b25c9cb930d25) (w 0x121a63cc2f700aa 0x27b42434c7b8c4e 0x291263ec56b13db 0x189c59d443d887a)))))) (q (q (q (q (q (w 0x1e444fe8b8b068a 0x84a5c5c4f30ad6 0x84e03082890b52 0x16a609c8a6f0945) (w 0xf1263fc53d18f9 0x128c640c4a1084a 0x18043494c8388ba 0x321e09b816e990b)) (q (w 0x322659d862718f9 0x322e5dc87550739 0x287a594cb290ce1 0x1a4420986050cae) (w 0x26b44e784850d26 0x323e29886aa991b 0x16b2648c9ad133d 0x31d2649c5ab0072))) (q (q (w 0x31d64c886010f06 0x166264ac53d0add 0x26b42434c978b16 0x326e2c585969933) (w 0x128a3bec28d0ef9 0x83c4d24c9d88aa 0xacc5af8b22993f 0x1e3c3138c9896bf)) (q (w 0x184a64cc56f15fe 0xe544854ca18856 0x2bf657e856a9217 0x1a32651c58b1925) (w 0x49c3684ca58c06 0x1ddc1e988990242 0xec420a841a9133 0x10564e789ad0c06)))) (q (q (q (w 0x2e5220dc0d31551 0x43c586434f869e 0x13dc2f78912972b 0xd045fa837e9227) (w 0x193c4f2868e97eb 0x13142668468994f 0x2a4e549863e899b 0x1ce2654c58b0c75)) (q (w 0x1dc48f4c05980a 0x11e4020847a9957 0x137626e814c995b 0x2402516cb811459) (w 0x17fc6514caf88d6 0x172c349890d1963 0x1e0c63a87dd1222 0x32ce29d8bcc98eb))) (q (q (w 0x23f265ac7b30c7d 0x173c47e4cb78baa 0x32ee65b89189973 0x47465eca930911) (w 0xb7a65fc387070a 0xde2660c30903da 0x176c4564cc3867e 0x331e07882c6998b)) (q (w 0x1a1a664c26b03ed 0x1c540f14ccb8a4e 0xe9465c890c999b 0x29ee35b8a7a9973) (w 0x333e25084250945 0x29a2668c4ab0941 0xff423e4cd38d62 0x14bc23d4cd588f6))))) (q (q (q (q (w 0x1e444d786768a5f 0x8ca33bc33f1672 0xef44d54cd78522 0x27f43c88b3899b3) (w 0x33762df88fc99b7 0x1ad43214cdf9222 0x338e25d864899c3 0x1202672c54f109d)) (q (w 0x17c2504ce78a32 0x11542558ce9893e 0x24342e588fc99d7 0x33be1d4859a99db) (w 0x7da678c05d0945 0x17644564cf38bee 0xe1c075846a99eb 0xc343224cf78706))) (q (q (w 0x1a9c62786aa99f3 0x12b40838a368d4f 0x18c46744cfb88aa 0x2bc6578868899fb) (w 0x2fc6272851d17e1 0x33fe45685db11f9 0x22b2680c7bb0c7d 0x5cc1bf45d18ba2)) (q (w 0x340e13785fc82e7 0x29c2682c58b0b35 0x18c43404d078aa6 0x34261fa83f908f2) (w 0x17f21a0c34116b1 0x116c6744b5984da 0x343635b86429a17 0x23f2687c33f0ce1)))) (q (q (q (w 0xe1c1c2848518ea 0xcfc1624c758a76 0x344e29e884e9a23 0xb7a68ac5310add) (w 0x2bcc1d4867d0082 0x7b43b0859b0b32 0x27c43494d178616 0x346e1ae83789a33)) (q (w 0x347603e80830701 0x127a68fc53d0ad5 0x116c2504d21878a 0x32be0868cae9a47) (w 0xbdc17c82b91479 0x824181822f0462 0x170c2ed8911115a 0x4e4692c8e3122a))) (q (q (w 0x23f4471871f1232 0x166c01a83809a4f 0xbe431b82bb00aa 0x3312694c8e305ea) (w 0xaec17b4cc58606 0x244445682091a3a 0x34ae47185c30bb6 0x246447e8d270272)) (q (w 0x23f466288e30e3e 0x3316471871f1232 0x18d42cd8cc90b2d 0x24641818cfe9a4f) (w 0x34be4718d2d860e 0x1ecc4d68d130909 0x24141c383850c7e 0xde2689c909198a))))))) (q (q (q (q (q (q (w 0x4344648d31867a 0x1d444fe846b1202 0x6c431f87bd0f6a 0x32d44d68489090a) (w 0x6ec069884f105a 0xe1465f816f02da 0x24146978383070e 0x284a0d8cd13198a)) (q (w 0xcf448e882d17e2 0xd741bc8335067e 0x3394490491d9a52 0x1ef43a88d13123a) (w 0x26b424287b513fa 0x331448283850f66 0x24760d88d2f070e 0xe0c1c380d3195d))) (q (q (w 0x22b414e87ea97e3 0xcd40f681bf06fe 0x2fc416c82db02d6 0x238c48e88c90566) (w 0x1ef43a88d131a5e 0xa7631f87b513fa 0xa740988d1d19fd 0x8ba0d8c8e30362)) (q (w 0x192448c429d8412 0x31e20d8cd2f0362 0x180458847eb826a 0x346c17d491d853e) (w 0x162c0f7859a97e3 0x33742ec8911115a 0x4d4098838111fa 0x29543df4c7991c6)))) (q (q (q (w 0x32be471891510f2 0x326c657826b0b35 0x238c65b8919060e 0x31d2657c58b18f2) (w 0x241413587bf06ba 0x12cc64d859b1212 0x6c448a83070976 0x24842c588e318f2)) (q (w 0x34ac69241b1995e 0x337c0d88cba98eb 0x31e635886468363 0x191a0d8c1b119d9) (w 0x174448c4caf8972 0x11e22e8c3070606 0x1acc4e44cb78a36 0x82417b4cbb8a36))) (q (q (w 0x15402b85a8997f 0x33961838044998b 0xe1c1c2853d0909 0x246463a88fc99db) (w 0x238c696804518eb 0xe942e8890c99ff 0x21e44718cff0f8a 0x32e43e245d18362)) (q (w 0x6c443c88e319fe 0x32e402289189973 0xa7445645d18ba2 0x199c2e980371973) (w 0x6c4471890d075a 0x174447e85bf1222 0x10c2ec8cb8875b 0x93a333c8e3006e))))) (q (q (q (q (w 0xbdc17c82b9051a 0x245443c820903d2 0xffc2cc8cf511c6 0x162c33387c50752) (w 0x16fc48883ad1946 0x192425d890911fa 0x17440d888e310f2 0x24121d6cc750363)) (q (w 0xeb408e81390912 0xe1431f87b3135a 0x6c448c88e3070e 0x7b407c82da8363) (w 0x17461488bac875b 0x6c2333c26903ed 0xb620d8c8e31a5a 0x7b457447c585fa))) (q (q (w 0x743c5487985fa 0x24364a180190026 0x129425083c118a5 0x250e1418614922b) (w 0x314e0f682b505ad 0x190a63ac44b1979 0x10c0fb4cb9896a 0x33d6182864a997b)) (q (w 0x309267fc58b1011 0x1b42612c24f15f2 0x2e02689c0df01e6 0x743d64d1d89e6) (w 0x206640c80130032 0x341e287845b1a0d 0x93a692ca5505e1 0x1a14340826d0646)))) (q (q (q (w 0x30c16882be9a53 0xfc019822885a3 0x1f063e082c69a57 0xeea632c45b18c9) (w 0x7246884d2d8816 0x1e0c4cf4d11838a 0x724225853b0c5a 0x2cd4688462d8396)) (q (w 0xc1c580886d067e 0x2114345836710e2 0x4b430186f4966b 0x159c34684f109ce) (w 0x1d94316878f0fb2 0x2400281c90f52 0x14ec44a88750396 0x119a37acaff0896))) (q (q (w 0x30d465147658792 0x164c096888d06ce 0x1a1c39285eb0dda 0x1d9427284f108ca) (w 0x2c0443682c5066a 0x26444cf88711122 0x26b44e78415079a 0x1e3c36d89fd0f3a)) (q (w 0x140e4879b0f22 0x21d40e581c50012 0x14ec34580d3112a 0x1bd432a864d0896) (w 0x325442244658876 0x2214440843b08ca 0x190425984b910fa 0x34c59a88a1028a)))))) (q (q (q (q (w 0x164e183887088cb 0xd9c1518a3b16ad 0x1f9404288688ddb 0x192237ac2a3053e) (w 0x119623285938b26 0x21b419f8a5d1a21 0x1bd445084e10ecb 0x86c38e8d108f3b)) (q (w 0xc34187886d10d2 0x1ce20e3c1c5038e 0x21dc3a2471d984e 0x21a251dc07d0106) (w 0x21b451d8aff8bb2 0x172c446871d1a22 0x21f4440843b09e6 0x1bd40e3879d0972))) (q (q (w 0x1ac445080d300ca 0x2bfa0e3c465114a 0x344419a886d1982 0x22343a886db06fe) (w 0x13cc2b885cb0f36 0x12e443e88810876 0x5b418687648deb 0x7b444646f58dea)) (q (w 0x208c07885cb10da 0x6e4119887d1102 0xc3c0b681670972 0xa8c14f87e510d2) (w 0x22840e386f50522 0x34c23288a50d62 0x222425d8592838f 0x16fc43e41c7838e)))) (q (w 0x314439c44659122 0x326237acd1109e6 0x228435888a50876 0x2224440853d0dea) (w 0x12ec25c887d110a 0x211408e85930966 0xb27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,515044718053547161499015979150),(28,1121523314164293729),(34,136903493353625),(44,13825794191),(56,79167588868105),(58,5608458756888971116553),(63,62870046267194771252543621),(69,140754200305817),(72,37783433354932895502188564),(74,140754199847065),(76,1139547610023657656),(82,15790975927630359339028),(93,12544200348019135275027),(94,1022563257384520706310814203923),(106,1382790497486574173689316830798016512346079236),(140,954848893111279751),(165,1950072384023330824),(174,3579060210201847570461),(177,15302311977),(185,8120664112),(189,138546787393617),(201,102265387180181),(208,562996686222671901),(214,309512818251412942844479176724),(215,101715093651496),(216,1253443),(227,9482747934316630925333),(236,419245489656327939787882393942537349005318),(237,98964569841716),(241,10773348923201055662084),(249,9445854485206170533973),(251,810742502202318980),(252,75264044833085625088704680),(253,1026919682631049348),(254,140754200305879),(255,1324114368627269638),(264,819750800968704134),(265,131404995559591),(266,1035927981531652230),(268,176478126571600),(271,1720444882952634419),(272,12215189577),(286,14794766160564486242338),(293,5152296597718583112220062627725461),(294,12080021545),(312,140754199961753),(315,10551960975468025602070),(316,1720444882952527919),(317,128452426897000134244352014),(323,17047027838),(330,175925014814737),(334,8523224525001905701000),(336,684626311486185496),(341,105015240130704),(351,837769598330101906),(353,3579082729298824781846),(359,98967321387060),(360,837771247731761301),(373,3579091736498281168918),(376,1153061709319880894),(395,74960337607122626161082516),(400,1270082716897075218),(408,124258908332187),(416,208915598884909),(419,2515281252579394438835855339831324),(420,8633927506343123763357),(423,8449437548707872874653),(424,9445872477612233072813),(428,1135011022027194523),(429,76169374120719644240347284),(436,14093884496543291498527),(438,1121523314164293758),(440,9445881522747390509238),(448,80273342496835),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(460,1720444884831887391),(462,11953940561512800755716),(467,4612235510914549719069),(468,116561924366468),(469,125358017388676),(470,69217792390006045798506643),(477,12027736546106405347334),(481,140754200207513),(482,126457663250566),(483,126458200121478),(486,12618144956902162473030),(488,187470893776944),(489,15053020595190753755202),(491,923326993851793540),(494,932334193106534532),(497,986377388634980484),(498,119860593524899),(505,129661279064764051601522700),(522,124826276771591383612514377),(525,828761849185280021),(535,9371909852130196578344),(542,29319919505393919335776273),(550,2150145892881844370974053398265860),(559,9224371956933029240979),(560,981902380739747986),(562,1884195),(588,136903493230745),(590,14966907031),(614,1531276106215890964),(615,3449173),(622,3394583752915957235732),(624,136903694655641),(648,77379554476576516559077533),(661,140754199961781),(663,623989487689483388551901184148),(666,119688342092277903713206338),(692,1535780805556273232),(710,15436906723),(713,9482747934316698181667),(723,4612235505416387600413),(724,65289927250955564112724121),(744,11879260222),(756,1144052860663316666),(765,130307430383788),(766,138554371571884),(777,131407076245678),(778,139654017433774),(779,4685909894469455069254),(783,3394583760612538630164),(790,38387896215215459742801942),(812,14352134411077055889466),(818,1017933926738911415),(819,810740302977540228),(821,208915598762076),(826,136903694426164),(827,4612140935322240884789),(843,42706621913894438075605797736637579396),(844,1126024165952250003),(851,9445881521098660233422),(863,3449113),(864,2629913),(865,14499438098204019703812),(866,100061396803607),(867,125909249663140),(868,2810177),(869,14352044302795457003554),(870,14942159955973048942596),(871,1711436586065690677),(872,15089733908562725355524),(873,7748447747163028619411),(874,14130777965448451899423),(875,136904298635417),(876,2213848007114865426452),(877,3547445),(878,15033172009),(880,3318025),(881,3318029),(882,3350799),(883,14352044320389790793794),(885,3186967),(886,572010485298487313),(887,3252503),(888,212945635287622766310694371332),(889,3318039),(893,12618469262805248434201),(894,3514649),(895,3547417),(897,3318043),(898,3350811),(899,2892061),(900,1134975282328625239),(901,3547421),(902,3383583),(903,2048756128993477216217928327995414),(904,3547423),(906,3252517),(909,3350823),(911,136903694672025),(913,3547433),(914,14499618272979467206722),(915,270242367599198228),(916,55009703884202126200061977),(917,14794766178158820032578),(918,85768417189916),(919,15089914065743839068194),(920,14942340130748496445506),(922,136903627563161),(923,7674552683927042113669),(925,127004800778280),(926,77380661434362020442513596),(928,14757962747159198941214),(929,3350847),(930,80273342496803),(936,3547457),(937,3318085),(939,2150183033198643116711202311913476),(940,3318087),(942,3318109),(944,136903627808952),(945,1878068121400131634),(947,117661570228358),(948,14905536733288342437946),(949,80273342496875),(950,756685010740740136),(951,1026900988382969956),(952,80273342496840),(954,116556756058175),(955,14610298737421724516418),(956,1008859098927800343),(958,1076461478293684399),(960,77380661434325732129390767),(961,3514711),(964,210015244607582),(965,954843394345042004),(966,1134987379439861884),(969,69823731201487537983512728),(971,819740899792855061),(972,1143994578694602878),(975,963850593599782998),(976,3481969),(977,100065357119620),(980,1860053722890649650),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(984,810728206269186100),(987,3449209),(988,100067639189659),(991,70730683699002957085638806),(992,419245489656327939787882393938688118669316),(993,1117012568181407864),(994,6936800029964349284500),(995,15301419038),(996,12544348967910376710164),(997,11843372695856515293204),(1001,12214853695),(1002,9150409303414520447096),(1008,5172640921855320734684142732902562),(1009,12544348967910376710169),(1013,65288783485265699161669767),(1028,1040455772025577641),(1036,981897982155882520),(1042,9445872513899875238061),(1047,9445872513899271258316),(1064,80273342496798),(1072,9298226478423836270728),(1083,8449437547607555735699),(1084,1031424932129874068),(1085,631420148985217471730276384918),(1091,69827109027871),(1095,572023676686557213),(1100,3813571724292565617873350145786860462323998724),(1101,1035926878865449012),(1111,6789226077374068719749),(1125,1867897),(1133,1720444884832018526),(1138,6752319063033396625460),(1151,1071983720075288745),(1153,270245118056202276),(1155,846777897163571333),(1157,102762421323924269040902169),(1158,981901280825409620),(1159,3579051200253008257049),(1161,563003284903239740),(1162,69823657410009289765077124),(1163,3394583752915957219336),(1165,1116972980930379896),(1166,572013783833624617),(1167,3579051193653321211912),(1169,15384967400829514850324),(1185,139654017433777),(1193,981902380337037398),(1218,12544348966810663755796),(1220,335902),(1223,17047216301),(1224,12618036868861838114889),(1225,12618036870511105556559),(1226,1017928977325973682),(1227,2892057),(1228,855785096552554646),(1229,1031448573777313925),(1230,1720444885033271358),(1231,1540282755446382614),(1232,1720444882952806462),(1233,3468379737509561810952),(1234,127008962560166),(1235,12618009843414641926169),(1236,11363577188362316300313),(1237,9408812373322977894598),(1238,3383639),(1239,3416445),(1240,4612100396326377136148),(1241,117657945956485),(1242,7564052382712138514580),(1243,1121499673590669445),(1244,130857387319462),(1245,1720444884832018494),(1246,1153061708313116883),(1247,66498963579883003948712076),(1248,2810137),(1249,1265563178176757782),(1250,1540282755446104086),(1251,1589821251701587988),(1252,1153061709319864540),(1253,1531274456680013844),(1254,9150553435095270719608),(1255,3383679),(1256,3137917),(1257,4686035992510107738141),(1258,11363464594523139842073),(1259,1387154318519672857),(1260,1148557009912430812),(1261,71334740735372763992096820),(1262,977365239832674376),(1263,977347095474798616),(1264,1121515614495309896),(1265,977347096280104984),(1266,3137657),(1267,37783433282889047305846804),(1268,14228455508),(1269,1153061709319733436),(1270,1589822351347433494),(1271,4686022494356415168604),(1272,210562987049040),(1273,3468379745758919294996),(1274,37783433251362199170162708),(1275,1148554809278398648),(1276,140204713124056),(1277,3121461),(1278,3416405),(1279,3579091739247865643028),(1280,3514721),(1281,176478126587996),(1282,176478126587984),(1283,2629941),(1284,1724931989905834064),(1285,1720444884026638419),(1286,115465033918161135642271814),(1287,1153061709319864508),(1288,38388006850642804537008153),(1289,1148557008301686972),(1290,14462382474972792766470),(1291,621503028255454755554388623508),(1292,1157564209166270536),(1293,12544222866021097775172),(1294,3514653),(1295,2150158270771006118241827568320546),(1296,6789226075724801294471),(1297,846777897163399315),(1298,563017030878797865),(1299,3088693),(1300,2531449),(1301,7010591510957722353799),(1302,37782510945685361694113852),(1303,855785096552300691),(1304,59848580340445931772117127),(1305,9445872513898734067869),(1306,21476401200),(1307,9335025395928627650708),(1308,188572754493520),(1310,1053947328648847525),(1311,3416373),(1312,101716168220792),(1313,1153058408234655928),(1314,3579091736498750930966),(1315,2793781),(1316,25692699239112873404039188),(1317,896317493198864519),(1318,139654017376430),(1319,1071983718196240553),(1320,9334881264245931221140),(1321,7010591510958125162646),(1322,9408893424920318804130),(1323,572017632124207135),(1324,3137857),(1325,572025877991653407),(1326,20737130544),(1327,3579082728199984545812),(1328,3514709),(1329,140204713124024),(1330,140754199945385),(1331,101166412488840),(1332,1153061709319749822),(1333,544983389372448788),(1334,1720444883154198590),(1335,950360688727212182),(1336,9335052421375286984858),(1337,756683907134595081),(1338,954832948111769641),(1339,14905446625006743552034),(1340,8523224521153614774407),(1341,9335178538108174377117),(1342,130857387729062),(1343,572025879065509936),(1344,136904298913976),(1345,47833587851287),(1346,1711436586065633340),(1347,1143998428126150782),(1348,1040445326731427912),(1349,1040455769877504071),(1350,7969822190145161576581),(1351,8449599696438547349637),(1352,37783433282875301464145940),(1353,2809977),(1354,21475328041),(1355,136901613223960),(1356,1157563659545469103),(1357,1697908742404325398),(1358,1013431976379195542),(1359,127008761233519),(1360,15436029993),(1361,1035945576267300947),(1362,1031448570488758405),(1363,3121473),(1364,828761849185280148),(1365,21475328017),(1366,810717758425391156),(1367,14362001449),(1368,125354526449688),(1369,1387154318989631508),(1370,684600476050317336),(1371,1022420481855627428),(1372,3579082725447514095624),(1373,1585336894333091927),(1374,92369177878552),(1375,1261037034399662085),(1376,11275534360),(1377,972894631594852445),(1378,175930249445405),(1379,3449175),(1380,3137879),(1381,1724930340168548422),(1382,175930383663135),(1383,1153061709319880926),(1384,8412562077158187901096),(1385,15053020599039849799746),(1386,9298212981371668365508),(1387,1130522268155822230),(1388,9335106447525834768546),(1389,5132029041279524382573637607260294),(1390,1585320401323122719),(1391,1022418282630906004),(1392,1589839396126556220),(1393,4612235510914415722556),(1394,76170960743396707854286981),(1395,572010485097603134),(1396,828762948898160788),(1397,125354526711832),(1398,12618144956902162448454),(1399,3579082728200118861892),(1400,633901772974231069891986161824),(1401,1139536614974398628),(1402,11363577184513824161817),(1403,9664471121),(1404,9335106447525364908189),(1405,136903694672041),(1406,4686022487209388245054),(1407,11274887203),(1408,9371774752393350267028),(1409,15384967400829044949012),(1410,1126024163603177619),(1411,1126024165750956215),(1412,129757741858885),(1413,14020088513048594579485),(1414,8449437547608159715461),(1415,828762948898250902),(1416,572017632124321840),(1417,125358553333833),(1418,8523415615),(1419,8633900483645847994530),(1420,175934075297852),(1421,4685936913316628004895),(1422,117661570228391),(1423,1139534965237235890),(1424,12544222866021097578525),(1425,1121500773102297238),(1426,14362673238),(1427,193520556818505),(1428,4612172460519632535612),(1429,4685936917165053018153),(1430,436900847075967036),(1431,1867817),(1432,12214607953),(1433,210560637960240),(1435,279256165802983444),(1436,193520556802121),(1437,4612235510914550038588),(1438,631420148985217473379543826582),(1439,4686022481711024300054),(1440,4686035992509906411542),(1441,140754200223957),(1442,21475344425),(1443,1148555905367113890),(1444,563017030878871612),(1445,563017030878797872),(1446,97318457376933),(1447,116559507521609),(1448,1490985),(1449,1491112),(1450,1126024163603161235),(1451,193520556818449),(1452,138554371571901),(1453,1711436586065240109),(1454,68725651144749),(1455,9187334333803909259399),(1456,12544240884268099321929),(1457,810733700538114069),(1458,14647012050793696116740),(1459,3121493),(1460,999917878962200726),(1461,114860497212360430753120276),(1462,11400650838089163833364),(1463,1585336894333083733),(1464,279249566853939220),(1465,563000536660877337),(1466,9335065929974743187604),(1467,1867958),(1468,1261048030589820948),(1469,127008760520775),(1470,1711436584052219964),(1471,153941761531924),(1472,15385147558010427047996),(1473,1585320401255964703),(1474,100064081748063),(1475,1261054626988498963),(1476,846777897297813668),(1477,4612122919273994035229),(1478,70730683680981960566825122),(1479,136354877866025),(1480,130857387729094),(1481,945856013818933400168695578686),(1482,8449437547608159789189),(1483,1121496924677243028),(1484,139653278580809),(1485,1139536614974136484),(1486,563003285439946777),(1487,4686035992508430155807),(1488,1261048029516038149),(1489,1720444885033402430),(1490,14610298719827390726178),(1491,1720444885033213983),(1492,1387155418031349785),(1493,15302197320),(1494,8120680496),(1495,1867944),(1496,125356405760052),(1497,15302295604),(1498,2531609),(1499,38386973864503724162400276),(1500,14351864145614343290884),(1501,69827108929567),(1502,1261048031395127301),(1503,9187487472685860454552),(1504,138548934672445),(1505,16912810108),(1506,1134975281656963095),(1507,77078171589914098054824056),(1508,124827789418116226006450201),(1509,136347965653055),(1510,1585320401457291293),(1511,1540314091997552710),(1512,1116962534630105183),(1513,15237447501881532792857),(1514,633902378470284644474674446456),(1515,176473294159880),(1516,2693494877130267500566),(1517,572010484359102495),(1518,1585367130902814800),(1519,1002751380351690879196421210116),(1520,15385147558008749203476),(1521,13023964316573926596628),(1522,860285939145416724),(1523,193520556802125),(1524,1261048030589820950),(1525,1585335794821406800),(1526,1711437685778587708),(1527,208915598639163),(1528,11806740463773598007356),(1529,1139542110049312935),(1530,1711543788650594349),(1531,1261054627659587589),(1532,3088665),(1533,990910129817288852),(1534,175930384293947),(1535,108312969494662),(1536,175930249535519),(1537,8634103167071704154212),(1538,169876224393236),(1539,8117535783463230546077),(1540,1720480069539807326),(1541,130307430326404),(1542,14647102120587555913734),(1543,1139532216054038556),(1544,194065480204296),(1545,14905446625006944854050),(1546,1445725307562344510),(1547,136354743648297),(1548,614085362838499057492575682680),(1549,29058646076),(1550,572024229194088508),(1551,18858098748),(1552,176473294143496),(1553,1589840494832894014),(1554,626468995135826796303411855517),(1556,8412688192243149996164),(1557,8412688192243150266515),(1558,70730204155725630730969234),(1559,122408425186410819356295234),(1560,69825498701896),(1561,1121517267924459668),(1563,1148557009912430780),(1564,1896029188494884872),(1565,1585335794821480533),(1566,1585335794821480477),(1567,103366442524835),(1568,154487894032464),(1569,3579091732646768836616),(1570,1135007168165814357),(1571,846779546430898324),(1572,626461136084909589234153734276),(1573,8523413684433464918150),(1574,9335178522162772680869),(1575,131407076245695),(1577,8449455565305607004329),(1578,1720444885033402462),(1579,572017632325533727),(1580,7895778481180013936688),(1581,139654017458350),(1582,792726454291169289),(1583,9408668240540568248489),(1584,1585320400517718047),(1585,1711498158918041660),(1586,1148538315999994054),(1587,126035128795221417840058388),(1588,3407993),(1589,2793593),(1590,9187550532427432124542),(1591,1148554810150936802),(1592,1139547610023395481),(1593,9335065929974743072916),(1594,544983389372465174),(1595,1148554809278136473),(1596,1148557009912266936),(1597,1540298698834763798),(1598,3579091739247999860758),(1599,3579082729299630088214),(1600,69521204589670402033369222),(1601,8486475169633473290374),(1602,1720444883556876350),(1603,65289927187891973176492167),(1604,37782510954696409709248534),(1605,2028429149014349121198275170451460),(1606,4605276764553147228974948024151162194055495714),(1607,1153061709118160991),(1608,1860038328989687830),(1609,1121527164602957921),(1610,1585320400987488287),(1611,129757876101284),(1612,38386973864500975047532566),(1613,129757876101316),(1614,972895731307823254),(1615,1040457421293019271),(1616,131407076384942),(1617,1121527164602982497),(1618,1720444884831944783),(1619,572025880273862718),(1620,1126026915805282482),(1621,29319587400947447055491097),(1622,990910679573217413),(1623,1153058408100200601),(1624,1121523316177100897),(1625,12987079838376353505309),(1626,3375225),(1627,9335065929974743187652),(1628,140754200305877),(1629,1148557009039925461),(1630,887308094182588581),(1631,8523224525002509721750),(1633,175930249560117),(1634,65289927187904617560219783),(1635,11363577188362316300317),(1636,1067452079008948356),(1637,9335178530960543547549),(1638,14647165178680061501444),(1639,972895731106570390),(1640,9187478466036428849302),(1641,1148557009912316094),(1642,972894631594926228),(1643,828755251175686193),(1644,9408879927867479834831),(1645,187473242849353),(1646,843843),(1647,1884227),(1648,140204444491992),(1649,136904298659993),(1650,136903493345433),(1651,8302007727800557535380),(1652,999917878962176135),(1653,1121518367436087431),(1654,1540284404713676831),(1655,8449626715836684468356),(1656,7969961829224420794503),(1657,71637304344289428509073540),(1658,1153058408301519017),(1659,1531270607046877209),(1660,140754199945369),(1661,1139528917520195737),(1662,1130525566757953671),(1663,1040457421293019305),(1664,3506297),(1665,138554371571853),(1666,127008962543780),(1667,1139534415481462938),(1668,77380587498748243787522253),(1669,999919528296767623),(1670,139104932864216),(1671,1711436585126035509),(1672,169333179719715),(1673,123615801299355078483943430),(1674,193529012559952),(1675,636377653938286083874718392489),(1676,4685968444013859700798),(1677,21476401212),(1678,15385147560759206117436),(1679,1585320401323089951),(1680,69521425955105635693084806),(1681,999919528296767638),(1682,633902378470239620021729198242),(1683,8449559153044570308740),(1684,633901773896631326170330546338),(1685,6789194545579406041221),(1686,12027736547755672788998),(1688,175926021627933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715733,get4 s2715733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd644685cd10d1 0x2e5c3a281f503d6 0x21b443881350262 0x71e06981c70b26) (w 0xd9c0bb80a30369 0x1da438087e51776 0x208c398872b0372 0x2f345c1840b07d2)) (q (w 0x28042428c950ad6 0x1eec3888763135a 0x18fc3de87b50f66 0x72c00481c90896) (w 0x14f444a88750476 0x1c762ea887c8b27 0x2a4c24389e51341 0x22323b1c54f06ce))) (q (q (w 0x17142db886910f2 0x2c342da888c8ecb 0x221409e813b0e8a 0x21123b4c3010566) (w 0x474580479d824a 0xc040a9815101a6 0x2a4e35c86449477 0x121c31383991089)) (q (w 0x1d1259ac9ad139e 0x2b644db82d9017e 0x2c8c5af82f30402 0xc0415988970386) (w 0x62c051837a979b 0x6cc04ec09d02ee 0x1b943888845036e 0x1cac1e987850e02)))) (q (q (q (w 0x2684536840d090e 0x8e400480050d26 0xd7444a88750476 0x15bc1f48747179a) (w 0x14ec59a878f0ad6 0x1c04372809c8147 0x103c265872b07a6 0x142b7856b07d2)) (q (w 0x21d411d82390012 0x28040db81b3112a 0x1f7c3ee87510e22 0x34ac457409d8a86) (w 0x132e02982308317 0x1adc444809d0145 0x221404ec3010c8a 0x62c26587450276))) (q (q (w 0x2c32051c11d0602 0x4d409887450212 0x29f4448418b8566 0x28c4348b2f0b82) (w 0x9fc1b78845114a 0xacc587877d050a 0x2b42051c35d0602 0x4741ae8373013a)) (q (w 0x1d1409e8885108a 0xc0415982d9017e 0x225c0518ad9136e 0x1f8204ec68b0386) (w 0x2b6416b8a5503ca 0xacc0e188970146 0xcb45aa42858602 0x82412787450b1a))))) (q (q (q (q (w 0x225c0e181e5040e 0xbdc12583738566 0x26dc16b88a5013a 0x225c0518ad905b2) (w 0xa1418082b30386 0x92e2ec887c813b 0x2740f6828590d2 0x70c0518ad905ae)) (q (w 0x27618082b3112e 0x26dc19a829f0e4d 0x2d7c06980bf0e8a 0x1ff45e68869023a) (w 0xc0404e8b230316 0x1da458d88448147 0xcd4106829f1122 0x225c05182d915b6))) (q (q (w 0x21a415982f316be 0xc0404e8b23179a 0x2294358852a8147 0x2745e686f50146) (w 0x11ac1ca887c813b 0x22340a686f913fa 0x2d044528a55069e 0x4f442288850896)) (q (w 0x43c440874516be 0xc0444b81c30226 0x34c08e809d1142 0x307c0a640a3817e) (w 0xd0c069811d0227 0x27445080a31046 0x132e1808b5f06ba 0xd0c0a68c670df1)))) (q (q (q (w 0x1d1408a88810a02 0x2fc05188230996 0x47404e88a101a6 0x32c1948b068147) (w 0x162c1068745049e 0x22445af82f303ea 0x174c2e3835d111a 0x54437e874f06f2)) (q (w 0x2aa444b81c300ee 0x2e5c15982d9066a 0x132e08e80a30602 0x8c435f80651475) (w 0x29541bc8a3d0e96 0x70c179835d0646 0xcd418082b3112e 0x1bd62c68b048dcb))) (q (q (w 0x8041048745142e 0x21e40f586e500ba 0xb640e184cb10d2 0xc040518b971552) (w 0x1192051c87d0566 0xacc05182f70412 0xe442cf44658602 0x1dc2e98917111a)) (q (w 0x9b4450850110fa 0x208c191824f04ce 0xacc1a4835b01a6 0x1194434809d1646) (w 0xc040518b0f112e 0x171c43e44cb8386 0x4543a2820f1122 0x21a426588810202)))))) (q (q (q (q (q (w 0x70c1a4835b08ca 0xbdc587809d112e 0x28c59183010566 0xdce0f6837286b7) (w 0x65e0598197015d 0xb5c17b83730509 0xacc1ad82d9136e 0x28c5918301161e)) (q (w 0x2cf420d84688147 0x22343c8818b13fa 0x112c29e85cb0ad6 0x2204442887d09e6) (w 0x225c0e184b90966 0x27445083010566 0x192405187fd108a 0x31dc444435b8602))) (q (q (w 0x28c3fe830106b6 0x28c36b87fc86b7 0x1dcc06989ca86e7 0x112c08e87a91602) (w 0x220444284f30c5a 0x72432480450966 0x28c3fe83010396 0x22841ad88a50c9e)) (q (w 0x2761b98889013a 0x1d12051c13d1441 0xeb417b8109040e 0x62e159818b10f2) (w 0xd6e09a81310e89 0xa741b9c5b71121 0x22341ad81eb0106 0x27444e82fd0316)))) (q (q (q (w 0xbdc10483728837 0x62c44682b30836 0x62e04e889d05fa 0x7b4127858d1329) (w 0xdce44b81c303ca 0xbf4159832305ad 0x18fc5fc81528837 0x98c119806508cb)) (q (w 0xdcc20d824f05ae 0x1ff444b81c3018a 0x266458780d30316 0xbf415982f70412) (w 0x241a1b9c09d113a 0x8cc20d824f04c6 0xdcc3a281eb0066 0xbdc5878999040e))) (q (q (w 0xbf415988970386 0x7ac019822e86e7 0x53437e8d008837 0x22741b9811d0997) (w 0x34c0c587fd013a 0x16de092876286e7 0x17410486f50281 0xde41ae82f505e6)) (q (w 0x285c31f87bd0ea2 0xbf415981c3066a 0x2274241837310f2 0xacc16c818b013a) (w 0x229462f837305fa 0x227415988450b6e 0x62c3fe82fd013a 0x4ec45787448317))))) (q (q (q (q (w 0xbf4051837305ee 0x1d9444841c38566 0x62c44281c30412 0x62e1b9809d113a) (w 0x121a0e1c9cf1341 0x83453e43738a62 0x21a42ed887c8c5b 0x27444e818b0daf)) (q (w 0x62e2a18bb6813b 0x2272372ca0b090d 0x1b5c44e46f58e3a 0x1c762ea889c8e23) (w 0x2e6a395c1f50751 0x274438476383e2 0x18ec2d284a6813b 0x1d962f58c968b4b))) (q (q (w 0x27da3b4c3ff0751 0x1ad432247e1895e 0x236c6588890912f 0x14ec34649958d1a) (w 0x109c3b349cb8c9e 0x59a50bc5ad1417 0x1d12510c13500fa 0x59c17b80830576)) (q (w 0x10f23a2c2091442 0x1cdc42287e50a7a 0x10743a2811d06b6 0xebc1e387670852) (w 0x34421adca210906 0xf1e04e886d147e 0x10f604e8d1110d9 0xf1c19f87491529)))) (q (q (q (w 0xc14434809d10da 0xf1c3da863f113a 0xf1c634473790e2 0x14e43a183d28e8b) (w 0x15bc48984e906d6 0xcfc59c8c9506f2 0x223465185ff1396 0x12d444485cb0876)) (q (w 0x21d411d82390c92 0x1d2404e886d112a 0x1cdc1e387d70f22 0x8e64408745113a) (w 0x21f411c85bf1121 0x7140e481ac8473 0x192a0d6c09d10da 0x9c443843c78976))) (q (q (w 0x6b2138c745113a 0x12ec44484f3038e 0x8e404e886d067e 0x19243a2889d04e2) (w 0x21c43a2889d060e 0x2bfc1828896835b 0x298423484f31112 0x21b4075844b0e72)) (q (w 0x9c63fe843d013a 0x21f221ec7330879 0x1ea432788a504e2 0x112c0e581c9087a) (w 0x9c64388239035a 0x227421eca291751 0x8e40d687fd04e2 0x21b20d6c09d10da))))))) (q (q (q (q (q (q (w 0xb1211cc09d087a 0x18fc19e87bd0db6 0x7140e481bb1046 0xb22138c09d10da) (w 0x3c421ec63f144e 0x27443681c9038a 0x1b941b3812c8c97 0x1b9c301854b0d26)) (q (w 0x14243c386eb0cb2 0x11a423584c907da 0x21d411d8009000a 0x15944e789ad112a) (w 0x72c0e487a90472 0x4b632581ad0896 0x82467f858b142d 0x173c448888d0397))) (q (q (w 0xc0c510887d0b86 0x34c43885d710d2 0x1ff42418271025a 0x33fc446412d8472) (w 0x173c1ad823b9122 0x2274438887d0b86 0x9c644e86d71112 0x21c21adc4f117cd)) (q (w 0x1ff413887110606 0x222459088230472 0x274436889d025a 0x164c42242718896) (w 0x7140e4843c8993 0x9c4069809d10da 0x1ff409688890992 0x32d444e81ad0472)))) (q (q (q (w 0x4b644e8c6b113a 0x53211cc3050c89 0x1ce437e80eb0f3a 0x1ff404e886d1752) (w 0x21c4322830704e3 0x71c3fe443d825a 0x7140e48ba90592 0x8ea0e2c09d10da)) (q (w 0xebc43e83951322 0x29841e6846b10e2 0x71c3998739135a 0x9c429d844b038a) (w 0x2224452824b10d2 0x4b421e86b70d62 0x31c2096c1ad1142 0x148434241c5860e))) (q (q (w 0x72635b8cb8838f 0x6b4450812d1102 0x21c41828284825b 0xebc576423b8c8a) (w 0x22344ca8cff0c4e 0xa142df85cb1122 0x21c43c789ad139e 0x14ec43e843b0ade)) (q (w 0x228411d86b1114a 0x4b60968889035a 0xb120d6c5270d09 0x4b437a423b9452) (w 0x9c620f8588825b 0x142a142c36706f1 0x2a2c372441f87d2 0x2bec438443d8916))))) (q (q (q (q (w 0x4b444284ab0993 0x21a2284c24b10d2 0x21c2264c24b0992 0x14d2285c645060a) (w 0x1ac44528543181a 0x13cc27888a10a16 0x10ec59c814d0ade 0x22243fe887d01d6)) (q (w 0x1426484af0966 0x21b444a88750012 0x22040968885013a 0x1ce450086fd0a12) (w 0x21b2002c24b10d2 0x1424440809d1752 0x12cc2644005800a 0x4b444280050ffa))) (q (q (w 0x262ac8586800b 0x15c2002c0050e39 0x21f204ec68509ca 0x10c1d44005800a) (w 0x92e28f8af0825b 0x132622a84a916e9 0x201a284c10b0a5d 0x101468141b18362)) (q (w 0x164e1808b5e8a17 0x6c22e1c45519a1 0xbf445745cf99ee 0xfde1fb8d088c97) (w 0x28821d6c3090759 0x36c05e46598606 0x1b5e00a8c82817b 0x2d72375c65b0e79)))) (q (q (q (w 0x152c20a46f58536 0x1c4629d8c98882b 0x30aa1d6c2b70759 0x1ac4375471d88b2) (w 0x105621984148dd7 0x10ce27384f107a5 0x38600280e117bd 0x202a39bc01d1859)) (q (w 0x267a038c07100ea 0x18cc08e82ed191e 0xbb60028c8a80eb 0xb3239ec6b3159d) (w 0x145c5194743948e 0xffc34447458cba 0x1ea618086468f3b 0x1f960a689c1133d))) (q (q (w 0x18ac3378b671309 0x25b460147fd8c52 0x208e32d863a900f 0x8ba422c121090d) (w 0x1222434c07d040e 0xeac23f486d8766 0x150c29e895890e3 0x215c29d886690eb)) (q (w 0x18342d8487590ea 0x220634a863a90fb 0x2b3a138c2710b0d 0x189c65248858d62) (w 0x22362548cb69113 0x1f12448c9f111b5 0x21dc38e47c58566 0x184252471d8202)))))) (q (q (q (q (q (w 0x1514346487780ba 0x151c24346558caa 0x1d7c1dd4895824a 0x15142a58a1e8ebf) (w 0xabc4d4489d800a 0x110c22080129143 0x22be0928150914b 0xfa62b783e90ad5)) (q (w 0x2ee20ecc00503b1 0x140054995800a 0x1b0e00286c28017 0x1b42226c0050899) (w 0x145b246d1800a 0x1b3600286cc9353 0x1cba4e0c00514ed 0x145d2472f800a))) (q (q (w 0x1b2e00286ca93e3 0x1bc211ec0050479 0x1450f46f1800a 0x28860028c12943f) (w 0x3521a3c005068d 0x1464640d5800a 0x22660028898944f 0x344a3e0c0050f81)) (q (w 0x10c450f4005800a 0x206c25689549453 0x12ac25c880e9477 0x81c1184a3b9476) (w 0x263c0fd4a7780fa 0x3dc081891a94fb 0x150c10f8b3695a3 0x281c1624af186ce)))) (q (q (q (w 0x6d402686d0940f 0x3b40c480db0366 0x6cc02681b495ff 0x37c0028177009b) (w 0x1c143c38aff083e 0xfa420683d30dce 0x1c342ef856b0ade 0x163a78a010e8e)) (q (w 0x1d2c3db863f1232 0x29b44ce869306f2 0xd9c2a186910cae 0x1b344e0417795e2) (w 0x107e09584868367 0x241448084e51865 0x280467685cf0ad6 0x1d3c00289ad13fa))) (q (q (w 0x5dc1bc87470e92 0x1a4432b8af101a6 0xd9c349899d14da 0x26e417b40058a86) (w 0x1c160758b3682ef 0x1f7a47fc58b11fd 0x161b380051836 0x241603c89950dbd)) (q (w 0x2bc60f186cd0e2d 0x2bfe47d888511f1 0x27fa04cc4af0131 0x1eba582c53309ce) (w 0x258400e80130032 0x2cbe36883d29637 0x2cd622e813b0941 0x8aa3cec3fd0f39))))) (q (q (q (q (w 0x20ca5aac231006a 0x18a40d04b5d81c6 0x9b40d345a78b4e 0x73c5c6426f84de) (w 0x2d9617f8b0e96bf 0x14125b3c13916d1 0x2bc2282c6e70f0e 0x1b9e16282c7005a)) (q (w 0x1f92361c6c31429 0x91c1ab4787824a 0xbf45c44a15847e 0x82c1e085ae95e3) (w 0x21ec1008b1696d3 0xbfc5864b1785f2 0x29543574b8d8212 0x2ea619e8cc6974b))) (q (q (w 0x121a5dbc393165d 0x16625dcc54f024a 0x178c1ed8597025a 0x15c3b3412d8bce) (w 0x16b403085aa87b7 0x5c25e6c5e70bca 0x26ea5efc16f017e 0x17c450f4be78c9e)) (q (w 0x300e085817097f3 0x2f3a3afc6d10ebd 0xea25e7c2fb075e 0x32f42cb4c0d8082) (w 0x178c1218c138b32 0x40c0b342438bce 0x306e25787668bc7 0x32b2446c4551119)))) (q (q (q (w 0x128260fc51b08aa 0xacc1794c2794de 0x25dc2df89309857 0x30d60758786985b) (w 0x314619b833b0e5d 0xbea62fc5c71261 0x28d2633c35d023a 0xab41624a358522)) (q (w 0x31de0308cf098d3 0x5ca641c0610789 0x17044bb4c8b867e 0x190a647c8bf191b) (w 0x83c2d589611836 0x179c1f08c8f1926 0x22fa1f0c5e5060a 0x16b44bb830518be))) (q (q (w 0xf862f285e707c2 0x25de2d68bcd0421 0x25da1f0c3e111e9 0x32342f382490bca) (w 0xf843224249917e 0x17946498c2c87c3 0xf8435b89610bce 0x258614d8a1e917f)) (q (w 0x179c2f28c6f1859 0x179e2e589308bcb 0x22fc1f084b50d71 0x25b409685e50c92) (w 0xc2c124412d8bce 0x23d2124c12d0602 0x25b41248243060a 0x248a096c12d0bce)))))))) (q (q (q (q (q (q (q (w 0x280c1bf424381d6 0xf86610837e8493 0x2f9a2f2cacb11b5 0xe5423545e79666) (w 0x23d601f81f6917f 0x248a4b6c0d7165d 0x1bc24bbc0eb072a 0x13a456946f18176)) (q (w 0x1b42501c56b0ade 0x1d9a565c121024e 0x193c46d4b3380be 0x30b614d8376979b) (w 0x29aa62fcad30add 0x13c42b84c8d8722 0x32662608586991f 0x32961b283611381))) (q (q (w 0x17544984cb5985e 0x287a096c12d1302 0x20c2f1440d881a 0x24c601b83a88bc7) (w 0x2c824c0c43b0acd 0x1b6c4fe8ba90c56 0x2c2e1a18b0a996f 0x122265ec6b314d1)) (q (w 0x330656586d10772 0x19b2219cacb0865 0xf2c1764cc78ca6 0xf2c3ab4cd18052) (w 0x12240a784110052 0xf2e0148152829f 0xfb44cf84cd029d 0x53e225846908d6)))) (q (q (q (w 0x10462ee85e10d9d 0x212a266c0eb1095 0x77c1664ced824a 0x28841ba41df8676) (w 0x41417f8a5086eb 0xce619c8cc699e3 0x331e1cb83b1165d 0x33de4218cf111f5)) (q (w 0xbd2680c20f0b5d 0x23e2604c64d1812 0x207a681c81d05fe 0xcec1664cf799ee) (w 0x195c1b44d0983ae 0x195c18e869086d3 0x13f427587768caf 0x256c29088388d23))) (q (q (w 0x24a429088309a23 0xd7c1b189f09a27 0x11ac1f682ec9a57 0x19fc2ce4d2f88d2) (w 0xe4c1da8cc68cff 0x199e01d8666998f 0x34ce0e881cf05e5 0x6323a9c7530e2d)) (q (w 0x4d43c6418d811a 0x34de306873c9a6b 0x93a69cc5f503ed 0x4b4572424f825a) (w 0x1efe09687be95cb 0xd2257cc12d15f1 0x4b456a4349825a 0x2b6e0968ada95ab))))) (q (q (q (q (w 0x295251ec12d1479 0x4b456c4a55825a 0x2cf60968b3c95b3 0x4a43dc12d10f5) (w 0x4b400c4013825a 0x76096801c8033 0x3492694c12d1a51 0x4b46124d25825a)) (q (w 0x229609688a4984b 0x2e9239bc12d0e6d 0x4b45af4ba5825a 0x4b60968b1696bf) (w 0x1e8a58bc0130f61 0x1eaa69dc013003a 0x34f6009801d0032 0x2c5e00e8019162d))) (q (q (w 0x34fe0e881cd05b5 0x3506009801d0ed9 0x350e46380eb1009 0x14f4266c4cd0ff5) (w 0x351e31482c49a8b 0x352619b833b1381 0x352e40880eb11a5 0x20626a6cd470cdd)) (q (w 0x18343058d290a3e 0x196c3ff873d14d2 0x3c44014d4f8d66 0x1ab26a8cb630ff2) (w 0x2140b846ad8bfe 0x35560f68d049aa7 0x8a26abc11d18e9 0x2be44f545d18ba2)))) (q (q (q (w 0xdbc6944d598d66 0x3576092814c9ab7 0x287a515c1351455 0x7b45784d5f86c6) (w 0xbc4215856095e3 0x29540964d6194d2 0x209c67888a8825b 0x6400f4d639156)) (q (w 0x1a226b2c013003a 0x1e5c4024d6784ce 0x3f408787ac8f2f 0x33b44014d698ff2) (w 0x34d669a88f899db 0x32fa697c02f1a5d 0x94c1bf4d6b8576 0x350600c8d409adb))) (q (q (w 0x210a69dc0191a75 0x29444214d6f89ea 0x32fa6b8c0d301ca 0x18dc4044d738566) (w 0x102c1e94d75997e 0x15bc5b783e91596 0x35de1c2853b01d2 0xbca6bcc8090f55)) (q (w 0xccc1274d7b8412 0x2ede1cb8bb69afb 0x35fe06c80e90da1 0x1a3a6bcc38f1af1) (w 0x293447f4d818c0a 0x16dc4254d8399fe 0x74465f88929b0b 0x362612c81e29b0f)))))) (q (q (q (q (q (w 0x16ba6c5c2c9058e 0x29342d64a17942e 0x20fc072881a9b1b 0x364629e88629b1f) (w 0x2a1c42180e5103d 0x21626c9c0d31602 0x20426cac8211966 0x29326cbc83701ca)) (q (w 0x32fc4dc82f9051a 0x36661048d759aea 0x28044cf8d770909 0x2d026bbc44b0f06) (w 0x153c4314d9b824a 0x32cc27a89c69b3b 0xd0c4fa49c78896 0x2edc23549f58c9e))) (q (q (w 0x368621d87109b3f 0x71a4f5c6b113d5 0x1b545d341c78d6e 0x1a3465888d68dab) (w 0x7a45cd48db91b6 0x110422187c29963 0x16e62dc89789b47 0x93a5b0ccdb16c1)) (q (w 0x2e6c1274cdb8bea 0x9f456c8c53156e 0x31ba55bc22f0466 0x14f44294c538c1a) (w 0x20c03e878c9b4b 0x36a629e885a9b4f 0xb7a6d5c7690b31 0x2d821a4c1050692)))) (q (q (q (w 0x1d443d34b6189ea 0x1a3c2ff85ac8f4f 0x2b7c33e85989b5b 0x299c55b4adf85be) (w 0x52c3c24a6783da 0x166402087688297 0x1ac453247698b36 0x36be1b2899c956f)) (q (w 0xb7c15a81e5049d 0x11c36641e585b2 0x33063bf8cc09b63 0x2b525fcc5ef17f1) (w 0x4944314db38752 0x36de2ff85b09b6b 0xb1a6dcc60b0ecd 0x82450b4dbb938a))) (q (q (w 0x33fc02f81ca9b7b 0x346e68d82f49b7f 0x16e26e0c02f1245 0x1a744dc45b98412) (w 0x370e1048cbf05f2 0x271a6e2ca4b0715 0x1e1c4324dc781e2 0x9f410a47098e12)) (q (w 0x9f629e8786842b 0x14045d489fb1a1d 0x37263018a1e9753 0x34aa6e5c43f0ae1) (w 0x26a46954ccd999a 0x1cc15183e09b9b 0x15a62b484689b9f 0x27126e8c5550f85))))) (q (q (q (q (w 0x1c244b24dd38a62 0xee41db8b2e8e13 0x36de1d78db6965f 0x93a6eac2a306f9) (w 0x10ca6ebc2a7054a 0x112c23584690736 0x10ce07587e48737 0x2c426ecc29b06fd)) (q (w 0x18dc5c94ddb8c0a 0xbe44bc835d197e 0x12142dc83af0766 0x11ac3b989ad139e) (w 0x16e64c6844b072a 0x32125c9c5211ab1 0x29546b04c8586ce 0x283c34285f50a2e))) (q (q (w 0x1e1e2a78786941f 0x27f44918d2f0599 0x14f42194d2f947e 0xa5c62b4433824a) (w 0xcdc36689c10c0a 0x3566002812b0676 0x367a6b0c3051b31 0x1e3c4fe84150b9e)) (q (w 0x2c1421d856f0f22 0x7144ae44158896 0x1e1c4264d9f91e2 0x377e64a885c9bbb) (w 0x31c26f0c9fd0f22 0x147c69d4de3861e 0x182c69b8d290a1e 0x2bfc478865b14d2)))) (q (q (q (w 0x19a447d887311da 0x21326f2c5310472 0x14f442e4de78472 0x37ae11c88e69bd3) (w 0x34a26f6caf90d09 0x29a46a78d370a1e 0x190a3ffc7ff0cb6 0x31c445b4d4f93c6)) (q (w 0x10ac5344c719002 0x312a6f7c65b0d52 0x52c4cf4df19416 0x52e0a5886c9be7) (w 0x2eda6fac50f1a81 0xa2417c4bb78706 0x37e62ff8c929bef 0x3526fdc6db0599))) (q (q (w 0x2dbc03480d5886a 0x54463e856f06b6 0x1e1437f80e90896 0x14ec4cf89ad0f1e) (w 0x2dbe307824e8f0b 0x246a6fec26703ed 0x34e42cd4dff841e 0x172c4b74d398b2e)) (q (w 0x17602e85ae9c03 0x209a701c5d71161 0x18342d64e058bae 0x38262eb88009c0f) (w 0x16ba705c2830c59 0x17ec3434d8d9b1a 0xe141c189f29c1b 0xbb437f83ca93e7))))))) (q (q (q (q (q (q (w 0xbb631f8a6b0f7a 0x381a1e5cbb50599 0x1a125dac24f16be 0x1e1c4314e078a2e) (w 0x38466ae88629c1f 0x214a709c00510c5 0x87c1644e158f0e 0x38662dd892a9c2f)) (q (w 0x166270dca59043d 0x1a1a70ecc1304c2 0x212270fc65d0a2e 0xc1c25f4e218f0e) (w 0x284a711c6450c86 0x367c40a4e258a42 0x1bfc6ae88489c4f 0x191e18386469c53))) (q (q (w 0x2be2715c5c112b9 0x3492716cd250c1a 0xd547164e2f8c1a 0xbc630982f09c63) (w 0xd9c19d8a270e8d 0x38ce29d8005159a 0x336a6e4c6051b91 0x112c4ff4cdb8cbe)) (q (w 0x118c71188e69c6b 0x334a71bc5650906 0x17d452a82c71ba6 0x13943428681066a) (w 0x1bdc30f8a3f135a 0x196c6ae81250df2 0x21fc49b88e710a6 0x2eac71b8d4f0896)))) (q (q (q (w 0x196c5074dd39432 0x26b403a82f8941f 0x1e0469287470512 0x2be41aa837f06de) (w 0x239c1838a0f066a 0x120c43f880b1062 0x14a434040758aca 0x3ac03a47818be6)) (q (w 0x353c49b829f01e2 0x28646e980eb1756 0x1a46f940759162 0xd940ec4a0f824e) (w 0x38dc70a8d4e83b3 0x144294a1980ea 0x374e2e0892c9a4b 0x28640758e371a9d))) (q (q (w 0x353e62b884c9433 0x214a62fc72f18bd 0x24b465185ff18ae 0x2c5414f853b123a) (w 0x247635b89291162 0x17fc3008ca311e1 0x1d448e8a189be7 0x17040ff40759756)) (q (w 0x1c6465282590436 0xdf41bf86cd06ca 0x1d3c3908127028e 0x35dc06c80e90f0a) (w 0x51e29d829f0cd2 0x310a03ac0751199 0x3254424471980ee 0x350457c8e068e43))))) (q (q (q (q (w 0x328c3c0860b0c1a 0x196c43585cb1172 0x247621d815d104e 0x247445dc5bf1175) (w 0x162248ec5d9118a 0x1a2250cc4bb0376 0x2eae57c868519b6 0xbc266dc4bb19c1)) (q (w 0x139469442f19bde 0x385619183569c0f 0x187c6698d371c0d 0x212461a81250a62) (w 0x22dc32d886b0896 0x34dc04588009a6f 0x231448e88bb116e 0x336c4004d378bb2))) (q (q (w 0x231445b8d3701d6 0x1c6248ec91d0bb2 0xea469c4cdb8876 0x34e603b83e09a6f) (w 0x359e2fa8d671735 0x2002703c2670b39 0x247648e85d91c42 0x120c2318e231155)) (q (w 0x176448e808b8116 0x3ac0458800923b 0x3522045c5d9123a 0x4ac20a491d852e) (w 0x22f442487110252 0x10ec35888c50a76 0x176404586b7116e 0x10566ac87108253)))) (q (q (q (w 0x4a407980df1092 0x22b446288b70876 0x1adc35885d9117a 0x1d603a82cf0116) (w 0x24ca045c60d0c59 0x28141bf412980ea 0x386e70d8b369ab3 0x32544314e2386ee)) (q (w 0x1aac6f78dd09c6f 0x1a0450a85f31a52 0x1acc32d889f1426 0x37be2ec88c09ba3) (w 0x38e603a81298252 0x33e06784df08c1 0xcce15c8b070666 0x2e3226fc4ad16cd))) (q (q (w 0x12a460f4b678566 0x28ae1818a2a971b 0x21a260fc2fd1ae5 0xc0c53b48698606) (w 0xe1e1c3844c94ef 0x1b0a226c4511129 0xe143af46c38362 0x22561c28cd08ebf)) (q (w 0x792668c3051b85 0x14043fe41e5987e 0x1d5e1c187568ffb 0x2fe2663c385198d) (w 0xe145974bf98bba 0x11462288b04870b 0x288a582c6331811 0x12c44a4b2f86a6)))))) (q (q (q (q (q (w 0x1ffe35987fe912b 0xc04604ca63126d 0x176453188c49ae7 0x35ce03a83011ae6) (w 0x37d20f9c48303e5 0x12fc56c8a130dd6 0x31bc186860b0c1a 0x22e42c5864314c6)) (q (w 0x231443586b10b96 0x118c6b988e716a2 0x24da45cc0750906 0x25f44628df58b8e) (w 0x9f613e884c9c77 0x52a71ecd7311cd 0x52e22580770d8a 0x23c40a58a9714c5))) (q (q (w 0x38f44558e3b0582 0x52e03a88b91ae6 0xf342b7840b0ebd 0x1bfc5638a0117ee) (w 0x14ec3ef87d90fba 0x139462681f89173 0x2c142ff89ff1946 0x2b645c488b90d26)) (q (w 0x266417b835d039e 0x1f9408e8121161e 0xacc180844b141e 0x164a45cc53b0b42) (w 0x29440fc8d69131e 0x1a2c4e387f906a6 0x271c41841f98602 0x7e60fc859399e2)))) (q (q (q (w 0x197c58380c507b9 0x2b6c5f9824f136e 0x185464f89a5039e 0x328c3b1877d149a) (w 0x1a2c45c81f90b16 0x21620fcc3010566 0x7e43c3852b0d6e 0x197c4f186488cbf)) (q (w 0x1d4180814b03f2 0x9f440241f99ba6 0x13d44ff427d91da 0x7e60fc88e68cbf) (w 0x358c0e289c7116d 0x7e471088011156 0x7160a580750582 0x2efa0fcc30d078d))) (q (q (w 0x358a1e3c48308c6 0x22dc29d83c70cbe 0x3884638465f8896 0xc04160865f0aca) (w 0x52c0e285d91156 0xc1413e414b80ea 0x37aa0e2cc09061e 0x52c0e2827d8d6e)) (q (w 0xc146ee8804838b 0x12fc57d465f861e 0x120c23188e70efb 0x1dc245cc27d028a) (w 0x9ec07b809b1462 0x4742d181670bc6 0x121c20f83af0776 0x1f643ed8ac715da))))) (q (q (q (q (w 0x1a4c04281b90eb6 0x188c3f68725143e 0x32545ab84350c36 0x27fc2788a270f1e) (w 0xd9c19d833708a2 0x202c4188853000a 0x6c432f844b125e 0x239c6e3853b1172)) (q (w 0x23b44f18afa8137 0x9ec04d88cc84f7 0x7140a5827d1172 0x7162da88ee8137) (w 0x24dc47385931015 0x2adc13e88b904f6 0x299204dc14b0136 0x379461a427b8d6e))) (q (q (w 0x12fc2b285bf1bce 0x231c47d86b10c86 0x9f60a2848308c6 0x12fc1ddc6b70c89) (w 0x9f41828afb083f 0x9f60a2848308c6 0x114618783051009 0x72e6b081350395)) (q (w 0x25cc40f85bf12fa 0x298c2c9c48311f6 0x26c13e84510b96 0x1cc0a9427d8296) (w 0x197e1828ddc8b47 0x1922392c6b7097d 0x120c231865f083e 0x1c4442d441f828a)))) (q (q (q (w 0x10ec4b48d61023a 0x1a2c477895b0b7e 0x26b43c78dde8cbf 0x378423583c9079a) (w 0x1a2c0e5844b0876 0x72c71385bf0906 0x192425f865f0b7e 0x107c22885cb0906)) (q (w 0x2f723adc68b08c6 0x23b421d89fd0f22 0xf2451c83cc8fb7 0x14ec21d87db08d6) (w 0xf26225875b11da 0x1adc25d82391009 0x107c22886490792 0xf362df88148793))) (q (q (w 0x52c04d83c904f9 0x19240af872484fb 0x299c0f68a6515be 0x172c32f415f8616) (w 0x120c0af8b990793 0xeec55b815f88c6 0x52c04d827d0616 0x206c707898c8137)) (q (w 0x18cc17d414b8136 0x258c5c98dd084fb 0x25bc4bc84330116 0x26b427288bf10da) (w 0x1be437b861f13fa 0x1e1c0928d5d131a 0x24cc44f844b10c6 0x26c46e881b11ee))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc08e8c908777 0x24cc22588bf0b72 0x38e41dd88f71482 0x26c431898d0a9e) (w 0x1d9c1468a2a883f 0x23fc67f8d830c1e 0x25bc49985bf12f2 0x38e424188f7083e)) (q (w 0x4b220fc09b0776 0x32c4305876700be 0x25bc2c588ff19fe 0x24cc2df85cb12f2) (w 0x10ce44f88f71482 0x120c71c83bb083e 0x3e46ff43bb8136 0x2b6458082f7120e))) (q (q (w 0x264408e897916ca 0xbfc159889f090e 0x3e4107838c883f 0x2c1458082f70c76) (w 0x25bc5b3858b0faa 0x25e44fe87dd117e 0x107c2df877f0f06 0x2634159889f0896)) (q (w 0xeec47b814b05fe 0x26346ce809b1266 0x2bcc498414b8136 0x162c0f68d5514ce) (w 0x16e604d8932883f 0x187e2dc809b1bdd 0x1da45da834b188d 0x25e40f6858b1736)))) (q (q (q (w 0x187c2e585bf12de 0x26c44f84630b72 0x25e204dc14b0776 0x172c2df896f083e) (w 0x273c51f8e168297 0xde21ddc7470e92 0x2dec349441f9c36 0x20f43c288268b73)) (q (w 0x19a46b880e5105a 0x31f230fc0d314a2 0x207c3fc853b09ea 0x34c528844b0c3e) (w 0x22aa30fc11d1b2e 0x238c47d88f3028e 0x294430f8b00828f 0x2b0230fc0d30602))) (q (q (w 0x187c476861f028e 0x25ca0a3c09b00ea 0x33dc6c98b6116ce 0x187e6788145126e) (w 0x32cc6ca872d1929 0x187c24389ad0f1e 0x33c4225848310ea 0xc1c0698b01023a)) (q (w 0xd9c387895a8c3f 0x1ebc42c8b670a9e 0x187c4948967106e 0x2c0408e8131026a) (w 0x26c069807519e2 0x22aa0a3c147060e 0xa7c6a7416382c6 0xa1c0b188ab1be6))))) (q (q (q (q (w 0xd1a0a3c14711da 0xde414982990cae 0x288410d416386fa 0x1f745e581628437) (w 0x3ac0728d770e9e 0x25fc04d86691036 0xdd2072c53b1182 0x1b0c366836706d2)) (q (w 0x31f43a889cf009e 0xcd43cd878f0c2e 0x3bc06e8cb309ea 0x33c4159883f05b2) (w 0x26c069844b05fe 0x51429d891912fe 0x2634072812911ee 0x13e0a388c112c6))) (q (q (w 0x33e402786b103e5 0x37602786b11c72 0x39606e8c171181 0x162c199808b049d) (w 0x120c5c780ef94aa 0xd4c44f865b08c6 0xc5c07281f111ee 0x26c0698d8f06a6)) (q (w 0x374460804f1c72 0x2cf408e8c7e8253 0x218c41f8aa909ea 0x112c17f8cf10566) (w 0x227c71c809b01a6 0x10fc10c8dd4828f 0x4a40a388f682c7 0x31ba06ec0dd009e)))) (q (q (q (w 0x38ac094c58b0c16 0x365c3a287811636 0x39467c86b10cb6 0x1ac445b809b1c72) (w 0x13e02780dd12c6 0x18cc16c830116a5 0x1e5a06eca7b06a6 0x1adc06980dd0a56)) (q (w 0x7e403a804f0136 0x1d603a804f0d6e 0x1d44b785d31181 0x2cfa06ec0751266) (w 0x19344c68863024a 0x23741a98a331c4a 0x206c6c780eb0a42 0x1d4027809b0896))) (q (q (w 0x1f545b28ad881cb 0xbfc1598b6705b2 0x227c04d80d311ee 0x38e403a80e501ba) (w 0xdf4364899e81cb 0x218c092854f06ce 0xa7c359898d1036 0x1d402780e51182)) (q (w 0x2d9c3ea8b00828f 0x34c0a388f705fe 0x39435980dd0136 0x13e71c8075009e) (w 0x375a03ac0eb118d 0x37617982310572 0xd9c311861b1621 0x1144531881f082a)))))) (q (q (q (q (q (w 0x205c40180df01e6 0x133429e804f0362 0x1d2072c09b1a96 0x120c07284bf15f6) (w 0x1d6027809b08c6 0x1adc02782391a85 0x164a03ac09b00ea 0x25435889370b96)) (q (w 0x2560278075028a 0x2b9c31184391c65 0x24bc4298367082a 0x5140d8844b1252) (w 0x26c07980df00ea 0x72c42640e5812a 0x1a2c02780750906 0x10520a3c85d012a))) (q (q (w 0x72c47641f38876 0x197c0a381f312ba 0x6c402784830b96 0x3cc06f8075028a) (w 0x39404a868b0136 0x23cc0e583c8828f 0x13c241814712ea 0x39404a868b00ea)) (q (w 0x235204ac0e50b7e 0x16fc2e588d70396 0x231c1878a63119a 0x13c03a8483012a) (w 0x1d602780751bc6 0x13c03a830b078d 0x24a430f88e6812b 0x1d404d804f156e)))) (q (q (q (w 0x1d455b815f012a 0x13c03a827b009e 0x2562fd8c2480eb 0x1cba072c1630fe9) (w 0x7920a3c29b052e 0x1d4499415f95b2 0x26340f9886282c7 0x37c4b1891912fe)) (q (w 0x3bc47b41cb81e6 0x72c32d8bb5069a 0x120c46e80f1107e 0x32c444f809b08c6) (w 0x25bc2df89790b16 0x1d402781630b96 0x72c43c88f68397 0x34c0b185cb12de))) (q (q (w 0x58e03a804f0136 0x23fc6c1860f0ecd 0x23dc219865919fe 0x16fc4bc85cb12de) (w 0x3c441f81bb1266 0x13c0b180eb1036 0x2374241809b01a6 0xbf447b409b80ea)) (q (w 0x26c03a804f02c7 0x72c0a589328397 0x1d402784630136 0x1d609082ec809f) (w 0x380a04dc5d71091 0x387c39b414b8baa 0x3bc2fa8b9b0b2e 0x22c32d858b15f2))))) (q (q (q (q (w 0x72e0a5804e81df 0xa341d78d570f7d 0x162c106862d0b5e 0x153c2dc848483e7) (w 0x3ac0a641f986ce 0x9ee181812c8433 0x17fc17d835d0d25 0x4742d785b10c6e)) (q (w 0x273c5768487075e 0x16b2143c53b135a 0xe6a176c1cf03a6 0x1e242b788950816) (w 0x273c500815315da 0x13c437f89fd135a 0x1ed43d987bb0242 0x29ac3f289ff0f7a))) (q (q (w 0x14ec4f9844b0c7e 0xd1e3178684862f 0xbcc31b82b91769 0x13a1bac20914aa) (w 0xa346c1439b9196 0x208417d80ef078f 0x33fc47f84270412 0xb245da88e081df)) (q (w 0x14f407782ad0572 0x7340ea85f309ea 0x34142cb8469090a 0x1b6c4fe89ad050e) (w 0x1ed43d98391023a 0x18fc5358c750f7a 0x82422584630906 0xebc027858b1962)))) (q (q (q (w 0x3be1cd81cb19fe 0x20540a7812700e9 0x26b43de86ff12ea 0x11a41f683830f66) (w 0x112c31f87b513fa 0x3bc2ea85bd14d6 0x1d6027839b0b1e 0x257c4088779029d)) (q (w 0x163c535838300ea 0x27f43de86ff0736 0x18fc3d989ad0f6a 0x35142424075809e) (w 0x72c2258cff075e 0x18fc3d989ad0736 0x3ac40a40ef809e 0x352c2de80ef11ae))) (q (q (w 0xdd203ac04f00ea 0x31d46c1811d1b0e 0x33fc1d785a103e6 0xe6c027858b1962) (w 0x24b2077c1cb0606 0x3bc0a7c5d50b7a 0x239a03ac04f00ea 0x1d402781f38baa)) (q (w 0x8dc19b86e680eb 0xe0e2ea88cc846f 0xab450983c705f5 0x75416682c9066a) (w 0x11a41c884e51a0a 0x82447f844b14d6 0x33fc1d78c75023a 0x1ef436d839b0396))))))) (q (q (q (q (q (q (w 0x13c31f87b513fa 0x207c0fc87fa8793 0x1d41e480eb0ffe 0x121429889cf0b16) (w 0x3bc31f87b3135a 0xe6c0e58cff075e 0x31d4676804f0896 0x13c67f80ef075e)) (q (w 0x13c0a7839b0396 0x1d602785d511ce 0x1d40278c8d1aa9 0x13c0a781cb0736) (w 0x34c43c88e681df 0x17541cd81cb00ea 0x532027c0ef009e 0x384a03ac37918ce))) (q (q (w 0x2f2c20f40ef867a 0x357409289c283f3 0x24a21e4c8630737 0xfb649989251972) (w 0x532205cab11001 0xeec1be44159386 0x48460282c88777 0x297468444338562)) (q (w 0x1b341b28ca51a92 0x1a429d84330776 0x376c4e043bb80da 0x48420a443f994a) (w 0xcdc711441588a6 0x75c3668ca5087e 0xa7c034806d0776 0x10fa1ddc53b082a)))) (q (q (q (w 0x1f02266c3370676 0x7860ef82cd03c2 0x1cc469684c70909 0x2474266452b8eb2) (w 0x131c0938486899b 0x20c2263c7310a56 0x1c62295c6850a4e 0x1734495843b1b52)) (q (w 0x1c84714879a8b27 0x164e2c988b10876 0xfb649486b707d9 0x25bc49e81c912b5) (w 0x185e02785cd0b73 0x230445981c9116d 0x13c2c986170c37 0x195462f440b8816))) (q (q (w 0x28fc4e7879b1a12 0xd9437c86f70dfe 0xeec588815306c2 0x14aa1b0c29f0a76) (w 0x1c9a1ddc335067a 0x196c35883bb1506 0x23f44978361126e 0x17fc14f85d9124a)) (q (w 0xfb21b0c04f1946 0x102c02783610bb2 0xeee22b8b0686c3 0xd84295c5d91265) (w 0x1b346a482c686c3 0x49c037862906ca 0x5340a9868d0d26 0x1e3c37f86db139e))))) (q (q (q (q (w 0x10bc2b784150f36 0x22f44568483118a 0x144c2918d40882b 0x93c1dd8d40885f) (w 0x10bc3408d670be6 0x196c04581290d62 0x22c42ff843b082a 0x22cc455861b1926)) (q (w 0x13c1b088c110d6 0x22a21b0c40b0b16 0xd861b083bb849a 0x2b02205cc950ff5) (w 0x116451b436186c2 0x265c0a6441581fe 0x4942c9c56f085f 0xfc24046178a7a))) (q (q (w 0x215230dc3a51336 0x494265461f809e 0x272232fc84b0caf 0x187a361c65b104a) (w 0x195c04d461f8cae 0xab417d465786c2 0x6b60d687f88d93 0xd861b086571c11)) (q (w 0x195e1bc891d06f9 0x49404d470f994a 0x17cc1cf859c8e43 0xe642a78c7a8e4b) (w 0x120c3be89448e5b 0xd74364472f809e 0x364419e8b2d058e 0x1b261048239107e)))) (q (q (q (w 0x8241828cd11ae9 0x49436488630e6f 0x1b2629384e5023a 0x24da3a2c2391b21) (w 0x1d1443186b11672 0x1e6c2b58d1f0a76 0x1394364814d0dfe 0x32fc18288628d93)) (q (w 0x1d66319811d024a 0x1bdc4d689cf0879 0x1d6411c898d029a 0xd1c34287450cb6) (w 0x17c404443d8412 0x9ac0fd47599b7a 0x2dc23adc22b16aa 0xbcc1ae875b0522))) (q (q (w 0x18bc31b858b0d0e 0xc1439b811d0eb2 0x1d023b9c2090906 0x10ec499423d847a) (w 0x1bfc3cd8863192a 0x10f43b98db5029a 0x10f61b0872f0d92 0x1b2628985230f85)) (q (w 0xf26163862b0791 0xf223a0c9430459 0x93a3a2c7450472 0xbcc191827f84fe) (w 0x1d64131863703a6 0x82418287370456 0x1dcc6c883c88ee7 0xcd416681d50e8a)))))) (q (q (q (q (q (w 0x10f61b08483087a 0x1cda3a2c2391c21 0x1bf43a28e1116fe 0x10f61b0843d0e72) (w 0xdf466582910eb5 0x1bf419e874f106e 0x7ec3b9814d0226 0xbcc1ae89b3131e)) (q (w 0x47431786370b16 0x8e45318d750eb2 0x1cbc21e8963060a 0x10f61b082090906) (w 0x47421d853b0b25 0x298c6ba88cd11c2 0x10f446e88d3060a 0x34ea21ec3610412))) (q (q (w 0x182c69485130a46 0x21cc3348aff14d2 0x2c9a2c9c8fb0cb6 0x2c9a2c9c5930a62) (w 0x21f2397c79b0a76 0x23ec2c982050df6 0x1bfc4d6879b0e5e 0x239c362814d0dee)) (q (w 0x7822c9c04f11d2 0x96421f46fb852e 0x187426382c7063a 0x15ac20989a10592) (w 0x271424583e90ade 0x1e6c39786e5090e 0x1bfc51f89ad139e 0x1b140a686f90dee)))) (q (q (q (w 0x164c35888fb0a76 0x23dc46388f311da 0xd842d0843d11c6 0xc7635b823884b3) (w 0x28fc1e444139b6a 0x26321e4c14d0df2 0x1a14509864d0732 0xe6602789450a36)) (q (w 0x196c35585310791 0xa14089898d06ba 0x273c3a78399066a 0x218c6ae86f70dfa) (w 0xe6618e88dd0826 0x30821e4c367083d 0x70c37b441380ca 0xd9c2a78d5d0736))) (q (q (w 0xe64359898d10c6 0x72447441c3863a 0x13c12c81c311ee 0x148c6b241c386c2) (w 0x2aec42142598a26 0xe662728527106e 0x1d616382ad00e9 0xdfc0a9829118b9)) (q (w 0x9f21cdc2cd03aa 0x2024526828d16fe 0xe6434283470b5a 0x28043de86ff0412) (w 0x303c342427d8f76 0x187c19e827d0cb6 0x18fc3de86ff1aba 0x1b6c3a882090736))))) (q (q (q (q (w 0x9f631f87bd0dfe 0x9f41a3c3350735 0x1ef43a886ff0db6 0x329213ec2090c7e) (w 0x9f432f43998536 0x1d619e807484fb 0x9943438ccb04b1 0x2ed430581d5045a)) (q (w 0x18dc15c89b90592 0x196c10482ad03a2 0x10f6132822c84b3 0x211c52a8ccb04d6) (w 0x82412c82fb1042 0x19442a83470cb6 0x1d40a68153023a 0x1bfc36d8d5d0412))) (q (q (w 0x13c31f87bd0ea2 0x162c0f7899a84b3 0x1aec12c865e868f 0xd840e1827d0c7a) (w 0x16c44dc8bce84b3 0x2684346835d0bfe 0x26b429d82870c4e 0x1484419427d939e)) (q (w 0x109c3a042878a36 0x26e4164880903aa 0x10fe10482ad0c6e 0x187430c850707e5) (w 0x22742a280290046 0x87c3ae86cd0d1e 0xb2438782970c52 0x754427885f10ce)))) (q (q (q (w 0xd741be8291045a 0xcec19b843f05f6 0x48409380650736 0x19a40a68153023a) (w 0x273c3dd8565009e 0x1bfc03a8d5d0f66 0x18fc3de86db0ea2 0x1bec1bb40238412)) (q (w 0xe3c1c58808843f 0xfce0f3829c8737 0x38b21e3c3c711fd 0x1a04410884704da) (w 0x8c509865b0d66 0x1b6c6ae8075050e 0x18fc3de87510dfe 0x8e32f8209009e))) (q (q (w 0x1acc5c986c31c5d 0x8c0e140758a36 0x782011c25906c2 0xe641bf42599a92) (w 0x8d46a4439986f2 0x1b3411ac70f0732 0x1bfc6ae884c8733 0x70c011863f0f7a)) (q (w 0x70e2ea880a8047 0xae417d443f8046 0x82413e44c794aa 0x16cc31b82f28a0f) (w 0x26841d785ff06ba 0x273c243848b0dca 0x1c443fd4545935a 0x204440f811d0876)))))))) (q (q (q (q (q (q (q (w 0xc7453189df0e6e 0x206c2288afb0472 0xd840118805087e 0x35b41664023809e) (w 0xcf40d643618676 0x149c6f641ad866a 0x18bc3268dac887f 0x26b44e7872c8b27)) (q (w 0xebc2ff8a0c8c33 0x25ba30eccff11fe 0x741c4461f8ba6 0xe941cf83e50032) (w 0x39c03483988cbf 0x49c1cc406981ae 0x1b321ccc0d701ce 0x214a346c15100d6))) (q (q (w 0x1f1a37dc54f0baa 0x273c2db88530c3a 0x1bec31f87b3135a 0x18742db884c8c3b) (w 0x1ac1da89a28b6f 0x8d430c8746876b 0x218c09283b50d9a 0x25fc48c89331b3a)) (q (w 0x8c06b80e70b6e 0x186629588c08b6f 0x16de2db861d8296 0x23721dac1270769) (w 0x21622dbc5b71b0a 0x273c4d681c90e5a 0x23bc2e5873a8e1f 0xebc2ff8df30b62)))) (q (q (q (w 0x14ec283848b0dca 0x273c4d682170e1e 0x1cbe39b82388e1f 0x1c3c08e8125109a) (w 0x162c2e585b88e1f 0x23b439789290eb2 0x29f22dcc1c90c7a 0x194179829d1366)) (q (w 0x1d640a886370b16 0x120c18282090e5e 0x15ba39bc5b70d16 0x47439b47419662) (w 0x16e429d87410e5e 0x120c38786f70f1e 0x3722dcc5b7009e 0x1943f78231146a))) (q (q (w 0x1bdc3c7815116ae 0x9f408e853b0e8e 0xc74104872f1276 0x16e44748883060a) (w 0x22da06ec5b7009e 0x7241f6827d8bb2 0x3742db863d009e 0x17fc6518bae863b)) (q (w 0x273c4d6853b0dca 0xe6421d8a0487db 0x16e629d88ad1162 0x1e242dc81251311) (w 0xfb61f6853b139e 0x22c449788fd00d1 0x1d1c0a8856f0876 0xfb429d878f0dee))))) (q (q (q (q (w 0x24bc47e839880d3 0x1e3c034856f0876 0x8c29d83ed0e8e 0x1a618e80dd0b6e) (w 0x27a218ec72d10a9 0x1a606e8069009e 0x121c31388db1761 0x15bc3c789cf135a)) (q (w 0xb3a06ec53b0876 0x233406e811d0e5e 0x13c46781c911a6 0x1a603485b7118e) (w 0xa6c14b806b0365 0xd5c1bf81510636 0x9b43a886ff066a 0x146c35987bd0d0a))) (q (q (w 0x20dc31f865b1976 0x20fc421883d105a 0x227c03a898c81bb 0x17544b141b38baa) (w 0x1a406e81b30637 0x8c06b80e701c6 0x3742ea88f681bb 0x219c423807481bb)) (q (w 0x49442688591042 0x8c071806901ba 0x3742ea894481bb 0x1a449b40dd809e) (w 0x239c43f80748367 0x38bc21f40758366 0x6ce32d85270d86 0xa8c14a8d4902e5)))) (q (q (q (w 0x1ef43a886cd120a 0x117c00e43578c7e 0xfb619d8d2a8733 0x37441880751251) (w 0x326203ac02301c6 0x122c3f78531037a 0x19e241804b00ce 0xa7c0b983ed1759)) (q (w 0x22bc03389a906ae 0x1bfc4a08901024a 0x18fc3d989ad0f7a 0x1acc1438855128a) (w 0x1d44a488331276 0x38c034804f01ba 0x19e01180d701ce 0x22bc4d3804b06ad))) (q (q (w 0x37621a875e80eb 0x1d2143c0e31c09 0x1ecc4d687bd0dfe 0x85c41080758c7e) (w 0x35c07385d5050e 0x38c41f882d107a 0x14f44f68c94850f 0x175421d8863024a)) (q (w 0x120c2618a370892 0x19c14380d30aca 0x1d442942878046 0x1d610b88fd125e) (w 0x32544d3804b01b9 0x1eec50087b3135a 0x35c07381510136 0x1c8431f87bd0dfe)))))) (q (q (q (q (q (w 0x35c07385a100ea 0x1d60118067050e 0x1d603a82871265 0x15bc1f4804b01a9) (w 0x269c2268d1f02a2 0x280442a81250a7a 0x1ecc3dd86ff135a 0x25044a2863f0f7a)) (q (w 0x13c33480751202 0x19e033802301ce 0xa7415389b303f5 0x1cbc1048cff0462) (w 0x1cc46287f7060a 0x1bfc0a8806500ee 0x15bc522879b075e 0x219c092848310ea))) (q (q (w 0x7244b389370876 0x1a447d806900ce 0x21ac2ec887e80eb 0x222c0d9409b8366) (w 0x31040a840d5906e 0x49429e80770876 0x26c41088271062 0x38c11c80d501c6)) (q (w 0x158204dc6b10392 0x285a06ac3d507b2 0x10fc5af80dd802e 0x328c322860d0622) (w 0x1a141a686c30b16 0x20bc32d86b10a4e 0xd341b888ed01aa 0x26c41585270d0a)))) (q (q (q (w 0x72403a865b0d62 0x19c01180e30906 0x1ac411c89e88047 0x13c03380691292) (w 0x13c01188e90046 0x19e1c188dc8047 0x2fa445440758046 0x1bfc35888c70472)) (q (w 0x233421d856f0f36 0x212c29e812511c2 0x1d40e488d300d2 0x8e011804f119e) (w 0x6c44ca86e901e9 0x206c01181c280d3 0x1e3c20540758046 0x724408843b0a0e))) (q (q (w 0x207c55e804f101a 0x8c402802300ea 0x356204dc0231016 0x6b406ac43b053e) (w 0x202c32d82391002 0x200c55a88050d62 0x1d404d81c91022 0x8e011804f101a)) (q (w 0x1d668481d91c45 0x214204dc5d5107d 0x47409a8a870e5a 0x273c16382ad197e) (w 0x1ef43d986db135a 0xbe207ac3030c7e 0x3d43ea8cbf17ca 0x121207ac2090606))))) (q (q (q (q (w 0x367403a41ad9516 0xa7c1bf8749147e 0x263448d88c1008e 0x5140d885d512fe) (w 0x3ec085833d01ea 0x1d6083809b01a6 0x381404dc3031b31 0x8c00f883f026a)) (q (w 0x4d41078bf081eb 0x1b6c16382ad0ee2 0xcf431f87bd0ea2 0x41c03a80f51266) (w 0x8c06980fb0216 0xc0c3f58dbc80eb 0xa8c3f340f58906 0x3d40a541b3853e))) (q (q (w 0x37bc25b86390c6a 0x11ec31c863501ea 0x35aa07ac51b096e 0xc6a0ecc3030262) (w 0x1d603a802301ea 0x47449b872d10a5 0x380a07ac9cf135a 0x18fc3d980f50136)) (q (w 0x10b403140f58046 0x1d407a893280c7 0xefc03185b280eb 0x26840d6869280c7) (w 0xa7c5dd884a81eb 0x2374470809b1152 0x2a6a04dc0750046 0x212c31f84490a9e)))) (q (q (q (w 0x26c08e88e5195a 0x234c46e851b096e 0x1d6011807511c2 0x20aa04dc98f0555) (w 0x23dc47d884d111e 0x8c143c107035b 0xc6e1d288ca8557 0x1f4031865f1195)) (q (w 0x31cc18d87a30416 0x2dd422b84590c6a 0xaac47b8023096e 0x6b2155c0750626) (w 0xaac143816b0376 0x231c01184b700ea 0x120c0a141ad80ea 0x12dc1438b7508b2))) (q (q (w 0x17c02e41438046 0xa1c5ba86350286 0x6b401184b700ea 0x1d44768075118e) (w 0x72467288ec80bb 0x174202ec02300ba 0x1f406982c903aa 0xab43c5835d0cb2)) (q (w 0x1b6c65f85e305f2 0x13c19e88330f7a 0x18fc0ec82090606 0x50e08e831c80eb) (w 0x1ecc4d689cf00ea 0x1d602789490c7e 0x252403a8a751165 0x1d60278945009e))))))) (q (q (q (q (w 0x19640b380830f15 0x32fc15682c701a6 0xdda0d6c30303b2 0x6b4459829f0eea) (w 0x1ef436d875100ea 0x1ecc4d689cf0286 0x25244a288cf0c7e 0x23a4027802300ba)) (q (w 0x20ca03ac04f00ba 0x1d40dd8855111e 0x25244678023128a 0x1d6027805d1276) (w 0x24ec03a84bb1a19 0x176011804f00ba 0x36ea03ac02b03c5 0x1be437b8a3f135a))) (q (q (w 0x1cc4994143829a 0x115c31d41ad8fea 0xaae19e882a850f 0x641c6811708fd) (w 0x197c1f2801d0026 0x302c23c43138be6 0x50a18dc681195a 0x18ac576431d81c6)) (q (w 0xd5e1e58152869b 0xdc62ce88f508fd 0x45a1c1c1250285 0x12e432343cb817e) (w 0x102e1f2838c87db 0x22c221fc5d91ba5 0x1aaa243c43f1176 0x13e42b8437386e6)))) (q (q (w 0xa4c1be4507886e 0x30fc437429386ca 0x146e0368aca86cb 0x2082036c06d157d) (w 0x35c3684561820e 0x8c40a459d81ce 0x16e62ea89368b6f 0x11141fc83f50b2d)) (q (w 0x30606081168ba3 0x8c5158a55078d 0x1d9c02f8c1f002e 0x33fc2c584271962) (w 0x7cc0a788cb11fe 0x2f1c4830296 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,572010483016966175),(4,77380661308244735987212448),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,1139537711398584407),(24,515044718053547161499015979150),(28,1121523314164293729),(34,136903493353625),(38,10551960982613777399815),(39,16979255381),(44,13825794191),(46,9372085527155850346583),(49,69823804943402543954854023),(51,16644472884),(52,25388475337673277540712452),(54,1261037035473543173),(56,83572547723273),(58,10773348923201055662093),(63,62870046267194771252543621),(69,1148544913941913775),(72,37783433354932895502188564),(74,626466576767606675387157069981),(76,1139547610023649464),(77,139650795970704),(78,106394917998601263960039504),(81,7932928714643804070023),(82,15790975927630359339028),(93,12544200348019135275027),(94,124824616379946375282081811),(96,6641530513299661299844),(103,117661972979867),(106,436900845800882217),(110,1040455773099180195),(112,14942159953224739758086),(114,9150233644883486933054),(119,9150157083689821315101),(122,7748727289405614060789395989651518),(137,279256163923705876),(140,954848893111279751),(148,1148554809681158351),(150,77075810226505036154028182),(161,28412966764657727445843988),(163,224857241894961),(165,1376377),(167,1884281),(174,3579060210201847570461),(175,76471347307691621823561876),(177,1116994424561541240),(185,8120664112),(187,8781690611767021191318),(189,138546787393617),(197,38386973855492675073204244),(198,47193029724323313617874886896212115460),(201,102265387180181),(203,62870636581021727692275848),(208,562996686222671901),(214,1116971880478351369),(215,101715093651496),(216,548888),(217,11275468849),(225,10201538584),(226,15302312039),(227,9335178538108174434461),(228,139104932864213),(229,139099495915605),(236,1040432130579177619),(237,98964569841716),(239,1387164214124453908),(240,6247244631740855176926266120110086),(241,10773348923201055662084),(242,6936804533563708219540),(249,1491065),(251,810742502202318980),(252,74958086829585367415824404),(253,1026919682631049348),(254,140754200305879),(255,1324114368627269638),(264,819750800968704134),(265,131404995559591),(266,1035927981732978822),(268,1261054628464893974),(269,1000345016164209719624771862536),(271,53175367076028375771338219725349093382),(272,12215189577),(282,1819630179841818677),(283,6247229765882024544791083056513030),(284,140754199961769),(285,544968543817842724),(286,38085074311363110877102110),(289,15384967400829514850329),(292,436900847075950640),(293,77380587521266241387331744),(294,12080021545),(295,102266259734690),(300,8194856082979735404881305390972934),(311,8744747577974843482260),(312,9445746396616225054880),(315,10551960975468025602070),(316,1720444882952527919),(317,77075773283475643096572054),(318,123156577386569),(319,860289795288826018),(322,175930383761439),(323,1126024166355148978),(329,175930383654953),(330,175925014814737),(334,8523224525001905701000),(336,684626311486185496),(341,100066027610165),(351,837769598330101906),(353,3579082729298824781846),(359,98967321387060),(360,837771247731761301),(373,3579091736498281168918),(374,15973802147),(376,9445881522747927412910),(393,42041642864817066882996140408101372056),(395,38387859321727312323616788),(397,633901773896604304574244364498),(398,28412966764657727714304022),(400,1270082716897075218),(408,124258908332187),(409,619038331847659695132846284983),(412,208915598770235),(416,208915598884909),(419,1040457422299537541),(420,55617266207344130883035289),(422,12618144956902162350131),(423,8449437548707872874653),(424,9445872477612233072813),(427,2213847999418284015624),(428,1135011022027194523),(429,193520556744781),(432,1441321209106374676),(434,103366442377268),(436,1720444882952609823),(438,1121523314164293758),(440,39216871107069651019518920144064970920),(441,846828367532620926256339894294),(442,77077544224957611994587298),(448,80273342496835),(449,28412966764657727848521748),(450,262474421489161483201370275844),(451,32039670540121858879045636),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(460,75566055071188231870718099),(461,69822218352273219801628804),(462,11953940561512800755716),(467,4612235510914549719069),(468,116561924366468),(469,125358017388676),(470,1031423831812808851),(474,423386198627786759),(477,12080971828),(481,140754200207513),(482,126457663250566),(483,9371986446865275478185),(484,4685896366076104794132),(485,6641530511650326749316),(486,126454038339608),(488,187470893776944),(489,15053020595190753755202),(491,923326993851793540),(493,117661570228361),(494,932334193106534532),(496,270242367599181832),(497,986377388634980484),(498,119860593524899),(500,193520556818509),(502,1153058408100192409),(505,69822255308817810861392005),(507,9445872495206566863053),(517,65894242622850078675615876),(518,2251609936497483573855380341899308),(520,208915598762037),(521,176480810377236),(522,1139529467276009619),(525,6789217063577542893701),(527,4685896367176086364180),(535,194065480204308),(537,3209972179398599802899),(542,8744535906593736523912),(543,1884201),(550,1540281106178498585),(552,136901614182424),(559,9224371956933029240979),(560,981902380739747986),(562,66522131365896),(579,1884328),(588,136903493230745),(590,14966907031),(611,77075920906969478210011286),(612,1139534415213011092),(613,66522131382292),(614,14905541226990418763829),(615,3449173),(622,3394583752915957235732),(623,999917329071923353),(624,136903694655641),(642,2150173130585465956269840052797468),(643,1585320400316342301),(644,5111721883152247919017174500581509),(645,16913375373),(648,77379554476576516559077533),(653,123615875086324775648419849),(661,16643981353),(663,623989487689483388551901184148),(666,119688342092277903713206338),(674,8377207150223629689048501349703702),(688,959350843268907036),(692,29319919527918515348176916),(710,15436906723),(713,14094443002825301549118),(718,15089733919008555704326),(721,1261048029516038161),(722,619042261483807790925434208406),(723,562997787881807901),(724,65289927250955564112724121),(731,9334863232799689334808),(732,17046683769),(737,1121518367436087446),(743,186922681524277),(744,1031448574515880142),(753,16979533911),(754,38387896242240905932324934),(755,4686036001304657494064),(756,1144052860663316666),(765,130307430383788),(766,138554371571884),(777,131407076245678),(778,139654017433774),(779,3579060207449779937300),(780,16644374648),(781,8449626720235536687237),(782,2031784),(783,1117018059967111209),(790,1071983720276615343),(803,1153058408301519001),(805,824258248953725061),(810,1720444884026613847),(811,1819630178432172085),(815,1031444175731146949),(818,1017933926738911415),(819,98967322140813),(821,208915598762076),(826,136903694426164),(827,4612140935322240884789),(831,76473007717346079250292900),(838,1002816059322052932792892932100),(840,119688268305299409180672066),(843,42706621913894438075605797736637579396),(844,1126024165952250003),(851,9445881521098660233422),(854,1153061707239112815),(863,3449113),(864,2629913),(866,100061396803607),(867,125909249663140),(868,9335169515514951745656),(869,1751958533056086060),(870,1823994134176776196),(871,1711436586065690677),(872,1842008532686258180),(873,7748447747163028619411),(874,4686035992509906731039),(875,1035946675980648595),(876,2213848007114865426452),(877,3547445),(878,15033172009),(880,3318025),(881,3318029),(883,51177306242105847302383458256748167174),(885,1148557009912176828),(886,572010485298487313),(887,3252503),(888,56494056015493839417948360825565659140),(889,3318039),(890,8389361709),(893,69827109314647),(894,3514649),(895,3547417),(897,3318043),(898,3136225748696426758169),(899,2892061),(900,76170591335560848139821076),(901,3547421),(902,3383583),(904,4685909891720205819926),(906,3252517),(908,29319919473868719998050324),(909,3350823),(910,7969952807730374058131),(911,136903694672025),(913,3547433),(914,9335083949870810767524),(915,270242367599198228),(916,55009703884202126200061977),(917,8449563661043385147557),(919,1121523313090568342),(920,14942340130748496445506),(922,136903627563161),(925,127004800778280),(926,1148557009174143198),(929,1535760461839237140),(936,3547457),(937,2662693),(939,262473514794756239832910438404),(940,8523413693229625057431),(944,136903627808952),(945,1139536614974202029),(946,127008962281581),(947,117661570228358),(948,1031448573710205077),(949,80273342496875),(950,756685010740740136),(951,1026900988382969956),(952,80273342496840),(955,14610298737421724516418),(956,1008859098927800343),(960,9445872513899338244253),(961,3514711),(964,210015244607582),(965,954843394345042004),(966,1134987379439861884),(969,69823731201487537983512728),(972,1143994578694602878),(974,1153060606586691772),(975,963850593599782998),(976,3481969),(977,100065357119620),(979,3023169),(980,1153058408301519029),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(984,810728206269186100),(987,3449209),(988,100067639189659),(991,8523251547150365327510),(992,51177427936563469212387987540404125700),(993,1117012568181407864),(994,846777347407683732),(996,12544348967910376710164),(997,11843372695856515293204),(1001,12214853695),(1008,1148554809278390456),(1009,12544348967910376710169),(1022,4612068857384486019092),(1027,1026940575633997924),(1028,1040455772025577641),(1036,981897982155882520),(1041,1148557008368713906),(1058,12617996332616565071891),(1064,80273342496798),(1072,9298226478423836270728),(1076,824251651548455047),(1078,12618036865013211799574),(1080,68916889244808478203216004),(1083,999917878961823879),(1085,77075810226508334890238102),(1088,9482775003198496850098),(1090,1148557009912447198),(1091,69827109027871),(1092,1720444882952806479),(1094,1139534415213011140),(1096,4686022490508124471376),(1099,140204444491960),(1100,465523892125557326400555437718122614956036),(1101,1035926878865449012),(1104,11363577188362718978073),(1106,1013429776952729733),(1111,1261055726500126728),(1119,12544240880419607224340),(1125,1867897),(1151,1071983720276615337),(1153,270245118056202276),(1154,178283314408939000453610389508),(1157,102762421323924269040902169),(1158,981901280825409620),(1159,3579051200253008257049),(1161,563003284903239740),(1162,69823657410009289765077124),(1163,3394583752915957219336),(1165,1116972980930379896),(1167,3579051193653321211912),(1169,15384967400829514850324),(1185,139654017433777),(1193,981902380337037398),(1200,262470492037476332793191866414),(1206,17614096554156082120614521895129235460),(1211,126034243319974085320417305),(1216,1585320401457348681),(1218,12544348966810663755796),(1223,17047216301),(1225,12618036870511105556559),(1226,1751936540138848260),(1228,855785096552554646),(1229,1031448573777313925),(1230,1720444885033271358),(1234,127008962560166),(1235,12618009843414641926169),(1236,1787965337157812228),(1237,9408812373322977894598),(1238,3383639),(1239,3416445),(1240,4612100396326377136148),(1241,117657945956485),(1242,7564052382712138514580),(1243,1121499673590669445),(1244,130857387319462),(1245,1720444884832018494),(1246,1153061708313116883),(1247,66498963579883003948712076),(1248,1819512527466643500),(1253,14093884498193632993367),(1254,9150553435095270719608),(1255,3383679),(1256,3137917),(1257,4686035992510107738141),(1258,11363464594523139842073),(1259,1387154318519672857),(1260,1148557009912430812),(1261,71334740735372763992096820),(1262,977365239832674376),(1263,977347095474798616),(1264,1121515614495309896),(1265,977347096280104984),(1266,3137657),(1267,37783433282889047305846804),(1268,14228455508),(1269,1148557009912299708),(1271,4686022494356415168604),(1272,1783483730447679532),(1274,4686035991410394767380),(1275,1148554809278398648),(1276,140204713124056),(1277,3121461),(1278,3416405),(1280,3514721),(1281,123323420671528301392281666),(1283,1445688469291941924),(1284,1724931989905834064),(1285,131406002446470),(1288,38388006850642804537008153),(1289,1148557008301686972),(1290,103915929854108),(1291,1040455773099180166),(1292,77380439947315850935247001),(1293,12544222866021097775172),(1294,3514653),(1295,262470492037476332793191841836),(1297,846777897163399315),(1298,563017030878797865),(1300,17614238560735380151456110419145769004),(1302,37782510945685361694113852),(1303,855785096552300691),(1309,977398225181523992),(1310,105015844151461),(1311,3416373),(1312,101716168220792),(1313,1153058408234655928),(1314,3579091736498750930966),(1315,2793781),(1316,25692699239112873404039188),(1317,896317493198864519),(1318,139654017376430),(1319,1071983718196240553),(1321,7010591510958125162646),(1322,1148522920622260386),(1323,572017632124207135),(1324,3137857),(1325,572025877991653407),(1327,3579082728199984545812),(1328,3514709),(1329,140204713124024),(1330,140754199945385),(1334,1720444883154198590),(1335,950360688727212182),(1336,9335052421375286984858),(1337,756683907134595081),(1339,824255500174696583),(1340,8523224521153614774407),(1343,572025879065509936),(1344,136904298913976),(1345,47833587851287),(1346,1711436586065633340),(1348,1040445326731427912),(1350,7969822190145161576581),(1351,8449599696438547349637),(1352,37783433282875301464145940),(1353,1144052860529148088),(1354,21475328041),(1355,136901613223960),(1356,1157563659545469103),(1358,1013431976379195542),(1359,127008761233519),(1360,15436029993),(1361,1035945576267300947),(1362,1031448570488758405),(1363,3121473),(1364,828761849185280148),(1365,21475328017),(1366,810717758425391156),(1367,14362001449),(1369,1387154318989631508),(1372,3579082725447514095624),(1374,92369177878552),(1375,1261037034399662085),(1376,11275534360),(1377,972894631594852445),(1378,175930249445405),(1379,3449175),(1380,3137879),(1382,175930383663135),(1383,1153061709319880926),(1384,9150292209824074612856),(1385,15053020599039849799746),(1386,1135033015347019972),(1387,1130522268155822230),(1388,1139514621721690274),(1390,1585320401323122719),(1392,1589839396126556220),(1393,4612235510914415722556),(1394,9298190461723391656069),(1395,572010485097603134),(1396,828762948898160788),(1397,125354526711832),(1399,3579082728200118861892),(1400,1031427681043259561),(1401,1139536614974398628),(1402,11363577184513824161817),(1403,9664471121),(1404,1139514621251829917),(1405,136903694672041),(1406,4686022487209388245054),(1408,9371774752393350267028),(1409,15384967400829044949012),(1411,1126024165750956215),(1412,129757741858885),(1413,1711436586065502237),(1414,8449437547608159715461),(1416,572017632124321840),(1417,125358553333833),(1418,8523415615),(1419,981897982156111924),(1420,175934075297852),(1421,1008926177124515936),(1422,117661570228391),(1423,1139534965237235890),(1424,12544222866021097578525),(1425,1121500773102297238),(1426,14362673238),(1428,4612172460519632535612),(1429,4685936917165053018153),(1430,436900847075967036),(1431,1139511872942481555),(1433,117661570228375),(1434,999917878961954963),(1435,279256165802983444),(1436,193520556802121),(1437,4612235510914550038588),(1440,4686035992509906411542),(1441,140754200223957),(1442,21475344425),(1443,1148555905367113890),(1444,563017030878871612),(1445,563017030878797872),(1446,97318457376933),(1447,116559507521609),(1448,1490985),(1449,1491112),(1450,828759099802173573),(1452,138554371571901),(1453,1711436586065240109),(1454,7822122094977765023765),(1455,1040433780048076967),(1457,810733700538114069),(1459,1031424932129742981),(1460,1040455773166313607),(1461,114860497212360430753120276),(1462,11400650838089163833364),(1463,8818584112559025389730),(1464,279249566853939220),(1465,563000536660877337),(1466,9335065929974743187604),(1467,1867958),(1468,1261048030589820948),(1470,1711436584052219964),(1472,15385147558010427047996),(1473,1585320401255964703),(1474,100064081748063),(1475,1261054626988498963),(1477,4612122919273994035229),(1478,1139534415213011077),(1479,136354877866025),(1480,130857387729094),(1482,8449437547608159789189),(1483,1121496924677243028),(1485,1139536614974136484),(1486,563003285439946777),(1487,4686035992508430155807),(1488,1261048029516038149),(1489,1720444885033402430),(1490,77078245444448234050519202),(1491,1720444885033213983),(1492,4612172453919945277469),(1493,77380587539282836839481501),(1494,8120680496),(1495,1867944),(1497,15302295604),(1498,77077544414110445611589794),(1499,262470492295739760873408970758),(1500,12618144951404268347417),(1502,1261048031395127301),(1504,138548934672445),(1505,16912810108),(1506,1134975281656963095),(1507,77078171589914098054824056),(1508,124827789418116226006450201),(1509,136347965653055),(1510,1720444885033345118),(1512,1116962534630105183),(1513,15237447501881532792857),(1514,633902378470284644474674446456),(1515,176473294159880),(1516,2693494877130267500566),(1517,572010484359102495),(1519,7969822190145161552008),(1520,15385147558008749203476),(1521,13023964316573926596628),(1523,1720444885033345086),(1525,1585335794821406800),(1526,1711437685778587708),(1527,208915598639163),(1530,1711543788650594349),(1532,37782953658532082238308398),(1533,990910129817288852),(1534,175930384293947),(1535,108312969494662),(1536,175930249535519),(1537,65289853400915678338285701),(1539,8117535783463230546077),(1540,1139547607271456840),(1542,116561924366485),(1544,194065480204296),(1545,8707894651362471149736),(1546,1445725307562344510),(1547,136354743648297),(1548,614085362838499057492575682680),(1549,9187491977934352736390),(1550,572024229194088508),(1551,1040432131384615062),(1553,1589840494832894014),(1554,76473265944715673285705885),(1555,67103352950426848959185046),(1556,8412688192243149996164),(1557,855785096552554662),(1558,175926021685293),(1559,122408425186410819356295234),(1560,69825498701896),(1561,1121517267924459668),(1563,1148557009912430780),(1564,1896029188494884872),(1565,1585335794821480533),(1566,1585335794821480477),(1569,3579091732646768836616),(1570,1135007168165814357),(1572,626461136084909589234153734276),(1573,8523413684433464918150),(1575,131407076245695),(1576,1842030525804879918),(1577,1148554809681133743),(1578,1720444885033402462),(1579,572017632325533727),(1580,7895778481180013936688),(1581,139654017458350),(1584,1585320400517718047),(1585,1711498158918041660),(1586,1148538315999994054),(1588,1387207095547764772),(1589,2793593),(1590,9187550532427432124542),(1591,1148554810150936802),(1595,972895731106242695),(1596,1148557009912266936),(1597,1540298698834763798),(1600,69521204589670402033369222),(1601,126457663250599),(1602,1720444883556876319),(1603,65289927187891973176492167),(1604,37782510954696409709248534),(1605,68727597342768),(1607,1585320400853270605),(1609,1121527164602957921),(1611,129757876101284),(1613,129757876101316),(1614,972895731307823254),(1615,1040457421293019271),(1616,131407076384942),(1617,1121527164602982497),(1618,1819524075560099884),(1619,572025880273862718),(1620,1126026915805282482),(1621,29319587400947447055491097),(1622,990910679573217413),(1623,1153058408100200601),(1624,1139536614974136489),(1626,314468810091802611547632033836),(1627,15976758422209103831069),(1630,1148557008301703358),(1631,8523224525002509721750),(1632,8438495061204280295303905735229444),(1633,175930249560117),(1634,65289927187904617560219783),(1635,262470492369558262365773406226),(1636,1067452079008948356),(1638,262473513798478917671705632772),(1639,972895731106570390),(1640,77682892871240829436764310),(1641,1148557009912316094),(1642,972894631594926228),(1643,828755251175686193),(1644,9408879927867479834831),(1645,3579091728799551922196),(1646,843843),(1647,1884227),(1648,140204444491992),(1649,136904298659993),(1650,136903493345433),(1651,8302007727800557535380),(1652,999917878962176135),(1653,1121518367436087431),(1655,8449626715836684468356),(1657,71637304344289428509073540),(1658,1153058408301519017),(1661,1139528917520195737),(1662,1130525566757953671),(1663,1040457421293019305),(1664,1040455772025577607),(1665,1135008823070654488),(1666,127008962543780),(1667,1139534415481462938),(1669,999919528296767623),(1670,139104932864216),(1671,1711436585126035509),(1672,9335079443514820132892),(1673,1139532208202645532),(1674,193529012559952),(1675,636377653938286083874718392489),(1676,4685968444013859700798),(1677,11806744970122809753660),(1678,15385147560759206117436),(1680,69521425955105635693084806),(1681,999919528296767638),(1682,572010483822329909),(1683,8449559153044570308740),(1684,77380587633858430155210914),(1685,1783483730783207455),(1687,567607605098280528745254924711213544914950),(1688,175926021627933),(1689,104465954168995),(1690,9297848146915528573052),(1691,626466879220458553219195666564),(1692,2693494877130267500564),(1693,119860593524918),(1694,1035947774888738918),(1695,101167217795220),(1697,819754098429173781),(1699,1387176309222187044),(1700,1819512527668027438),(1701,8264952076524132671509),(1702,114859316620739711664037924),(1703,819724958552563760),(1704,810733705034899477),(1705,65288783422205408773832849),(1706,1040457421158785193),(1709,633902378470293655521213210786),(1710,1261055726500126740),(1711,2150158270771006118244577152696351),(1712,9372067512757542789270),(1714,981897982155915292),(1716,6678405983748827086872),(1719,9371648620262064889941),(1723,8701468188776658409987367395074069),(1724,59848580340443732211957862),(1725,8523251547150365376681),(1726,619027450555899340452879679642),(1727,15089819494548301324294),(1728,1720444884831682607),(1732,10773348932546904498180),(1733,762659319474213650280250245124),(1734,1144041314113142950),(1736,1116958684795887703),(1741,4686035992509906411545),(1743,9335174024058354057312),(1744,4685909891719736057878),(1745,9150598490336890331256),(1746,53332690001992),(1747,9297920205609078169724),(1749,8449626715836214706308),(1751,1720444885033271343),(1752,1824032070549258244),(1753,9298190461723324547204),(1754,1116958684124225559),(1755,127004733988935),(1756,9408915964910768808070),(1758,8523413693229625057414),(1759,8523427204028507168919),(1760,126033652911562739270451205),(1761,77682892790150197620842646),(1762,60150848751903525773131908),(1764,314470321581096005162735452204),(1765,193520556802065),(1766,262463237929012188374643032068),(1767,328795759824764945),(1772,21475328045),(1780,1035883995898568791),(1784,72241841135667322746634374),(1786,139646433288233),(1787,8818399452329718177942),(1788,1121523315975774305),(1789,1950091627557322772),(1790,851279296895164548),(1792,136354743648329),(1795,8707894651363545030829),(1797,1040457420286337199),(1798,76473782489603825087250604),(1802,860291444757594268),(1804,125351238369321),(1806,8707894651362471190696),(1809,38386863039906499495591956),(1813,126458870366249),(1816,633902378470208070085325897885),(1818,3579091739247999885332),(1819,12987624786576320159824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715733 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a1b8ce0706e1 0x21121dcc1270772 0xabc11b445388a6 0x16ac58e85ac846f) (w 0x3845d086cc8cb3 0x82417e8c2a81c3 0x1b961cf847e8d87 0x8a1bac30306e9)) (q (w 0xcf469243c38786 0x184e21386128dd3 0x1912387c5d5125d 0x1912390c30519a2) (w 0x1cb64dc82f90d3a 0x24ba39bc33f1691 0x23cc39088bd0bb2 0x12bc6704741930e))) (q (q (w 0x1d6e2ec88bc8e8b 0x2e744a0475d860a 0x1d7453187611306 0x205c3a2895f125e) (w 0x261c47987410272 0x22042488b228e83 0x19243228ca30d3a 0x24bc2e5896b0b16)) (q (w 0xacc18087e112be 0x2544479874111b2 0x1c3c4bf4741930e 0xbe2387c9750e82) (w 0x45458647419906 0x1ed44d786ce822b 0x1d7e2df892e8ebb 0xcfc46c470f8e1e)))) (q (q (q (w 0x1dd62a1885e8ee7 0x273c347836710bd 0x177c2f0863f0f66 0x1dfe2578d0c8efb) (w 0x177c42f8367194d 0xcd44db87728f0b 0x1dcc1b38b488ee7 0x217c4c185e10bba)) (q (w 0x1a3c4e886ce8f0f 0xc0417d88d906ba 0x21dc6748c270c72 0x17842ee876b027a) (w 0x12bc3c38b350bbe 0x1e144bf43019306 0x254438789830602 0x1df4387430191e6))) (q (q (w 0x1df43bf897e8efb 0x1e22180c9510602 0x34344bf478593ca 0xd9c39b47878f0a) (w 0x288c051876a8e6f 0x1dcc46c883d0566 0xa1436783350686 0x22f43a889af060a)) (q (w 0x1a4c14f87df0fae 0x17842ee83671622 0x28e3c389830bbe 0x28c4bf89e518a9) (w 0x28e2ef87871306 0x28c257878512fd 0x1c3c180853110be 0x315a051c8f312a2))))) (q (q (q (q (w 0xd9c3494301853e 0x1dce2e5896a8bbf 0x10ec448897519fe 0x1e163ad87750bc2) (w 0xbe23c3cab308d1 0x25d410483c7092e 0xc1457d843b1122 0x1dcc3ad868b0bc2)) (q (w 0x24bc3c2892f0eea 0x28c4af877d12fe 0x28e47989510e1e 0x1ddc34884ef00d1) (w 0x232034c1b11352 0x184108408d87e2 0x602108c5ad0b56 0x1a140638327032a))) (q (q (w 0xf641ef84468303 0xf1e3d38624832b 0x249a1f8c2e90b59 0x1c3e02786918baa) (w 0x341c0c0c1811a45 0x143c2c3865d0e1e 0x161c32e81808e1f 0x253a0c0cd070a1e)) (q (w 0x190c4aa475b8b7e 0x1c3e387804f0302 0xf641ef81bf088d 0x111e28785850b0e) (w 0x2344271834b0325 0x19742f1845716ea 0x175449247738a1e 0x197434287730eeb)))) (q (q (q (w 0x1c3c0c0850f0b0e 0x32b406084e28303 0xb043ba845716ea 0x111c0ca81bd0302) (w 0x143c2c385850cba 0xc9c0c940c18e1e 0x197422b8b7509c6 0x190c4a241818a1e)) (q (w 0x197406086850302 0x306387850f0b0e 0x34ba0c0c04902a5 0x18ea0c9c62b0562) (w 0xbea0cac1d103a6 0x13c468406180c2 0x45c5ba4327919e 0x111e22a84a9171a))) (q (q (w 0x1c3e5aa80870461 0x9a62cc82691825 0x1dce20e80190789 0x741f283891119) (w 0x110c452890d0032 0x3062a980c087cb 0x158a3bec0771821 0x136625284a309b2)) (q (w 0x3a40a9802908d9 0x1e444fe879b0dfe 0x82c21e85fc8f0b 0x10f63b383db0d92) (w 0xcbc5ea869b09c5 0x9942fe8bb5064a 0x227c2ca843d045a 0x18ec02b83c1073e)))))) (q (q (q (q (q (w 0x16b432f84570cc2 0x23da197c58b0416 0x16640f48bb50572 0x198431d889f065e) (w 0xcbe32f84570b16 0x157448a847309c5 0x246c3b380c9019a 0x115c330863b065e)) (q (w 0xd1c2c5889f0cbe 0x182c1de85aa819b 0x31546db8484865f 0x544012814c887b) (w 0x1e262ac8cbc8d93 0x1a24343865b0d75 0x1e9e31c8cd48f2f 0x11a40248029070d))) (q (q (w 0x1f1e0a6815308da 0x13ec3c58c07003d 0x23a200fc4e509e6 0x123eac8eb009e) (w 0xfcc3c547d7867a 0x7641ba813502b6 0x252418388830e5e 0x1c7c4ef8b4f0e3e)) (q (w 0x24921bac1450c7a 0x24e408e83751b42 0x5da1f9c8550272 0x8fc10687bf051a) (w 0x1f866fc8c548fb7 0xdd43458d6113d1 0x338c49d437587e6 0x121bac30706ea)))) (q (q (q (w 0x170445943f3867e 0x1f961ba893f15f6 0x24fa1bbc33f06ed 0x277c1ba87e78b7e) (w 0xdd63f281450c7a 0x179a175c3b305d5 0x12ec38f43b3853e 0x1fae05f81408fcb)) (q (w 0x21823f6c3050539 0x20c1cd47ef806e 0xc0c104822f10d2 0x275c43647f783b2) (w 0x1be437b8a3f135a 0x8ea3ffc0e3029a 0x74c2d7423b867e 0x157458b4825839e))) (q (q (w 0x17643b6482d8abe 0x20f635882f0905f 0x3760e981cf01b9 0x1dc2422cb450ed9) (w 0x156439e484f8baa 0x21861b3885090bf 0xd92227c44f08d1 0x1b1a1b2c335067e)) (q (w 0x3452363c1d3039a 0x175448d486b9402 0x5c00d801110db 0x211e29e884690eb) (w 0x6c43bc5bf0f55 0x65243cc0170022 0x65632d89f9091e 0x21e41768825149a))))) (q (q (q (q (w 0x4400d88470f3e 0x175444f8245002e 0x20940ca88a6891f 0xbb42ff869301ba) (w 0x15bc3c789cf10f2 0x175444f843b091e 0x6c1858844832b 0xde2247c0170022)) (q (w 0x330c437848f06ca 0x175444f879b0ea2 0x29321b2c1951146 0x20945a184551102) (w 0x16fc44982ed01ba 0xd9459c84f30f16 0x175444f81951146 0x5c00881d10036))) (q (q (w 0x20ba0cac24503a6 0x4400d8d33060a 0x65443a835d002e 0x5c008801b0f46) (w 0x156454e419590fe 0xbb66708a4c83a3 0x16ba1b2c9a50b5a 0x74c0e785ad05da)) (q (w 0x65444584af048a 0x1e740cc8588832b 0x21dc0ca80dc83a7 0x21fc00b80110036) (w 0x916427891a832b 0x5c00d8011032a 0x656257849e802f 0x912176c5b30f55)))) (q (q (q (w 0xe341c58559032a 0x33d409f448f802e 0x1ac45a1479d8946 0x1ac411c87a2908b) (w 0xa7c3b6884f0f86 0xf8c1eb83dd06fa 0x38c409f4847802e 0x1a146b284a70d4e)) (q (w 0x15bc27284f50a62 0x12cc3b8843b1672 0xf742478b1b0716 0xe3435883e307ae) (w 0x1d3c500865b002e 0x31e417287a290eb 0xe3c31d88750946 0x196c00b838d0716))) (q (q (w 0x18fc48d4875908e 0x211c3a587b710ea 0xb940aa813e8f6f 0x12ac52184a308fa) (w 0x18ec42787c30d62 0xf8c1c787b70f16 0xf5c1ee838b0712 0x55632d8017071a)) (q (w 0x1a5a3dbcad5100d 0x1eda34bc7a90566 0x1ea61c787710b96 0xe241f183d707ba) (w 0x1e2a0aac155002e 0x12cc25587ad173a 0x21d61598822908f 0x1bfc4e08b870d19))))))) (q (q (q (q (q (q (w 0x1e1437a835f06c6 0x1eb459c88510f36 0x12cc3b8878b023a 0x1dac12284ab1646) (w 0x7c0aa835d0702 0xe343d188750f1a 0x123c58d8389071e 0x5c1f183d707ba)) (q (w 0x246c2e487b6803f 0x1e8c43a801f0d2e 0xe341c58389071e 0x5c1f183d707ba) (w 0x343c2f681e2803f 0x1b6c4d786c9058a 0x1e4431487150dfe 0x2cec695829f0f36))) (q (q (w 0xcfc37a82490ad6 0xe341c4876b1586 0x1eb45ce878b002e 0x14c408e813910a2) (w 0xe341c5849f0946 0xf5c1ee848f1636 0x1ec40aa801707c6 0x211c1224249803e)) (q (w 0xf742478b1b0492 0x1ec400b83e307ae 0x912124c7a3003e 0xd74124878d19a6) (w 0x16bc3d5438182aa 0x5c1c5838f0b7a 0xbbc1728c791236 0xe0424a813f0c76)))) (q (q (q (w 0x196c00b838d071e 0xe060a282490f1a 0xc143908a531079 0x10ec07587190eda) (w 0x1f0c25587710f16 0x128c29887a3109e 0xe341c58381094e 0xf5c1ee848f1636)) (q (w 0x5541ae801707c6 0x9243c6801f0f62 0x12cc32387a2803f 0x9243c682450d62) (w 0x55400f87ac82ab 0x1a4c6fc87aa803f 0x15bc3c789cf190a 0xe3c2a187710876))) (q (q (w 0x7c3cc885106ce 0x17fc30082ec82ab 0xba43b6829f1622 0xe3c04c86b70f3a) (w 0x7c3cc885106ce 0x65429884af0946 0x92600b838b071a 0x29fc5888a9f0f55)) (q (w 0x5c1c5838f053e 0xbb457d876c85db 0x65429882490f1a 0xd9c0aa8b1b095e) (w 0xf741c583e310a2 0x1e6400b838d07ae 0x5563d18145003e 0xa7c3b685bd1af1))))) (q (q (q (q (w 0x218400b838b175a 0x55448d801f0f32 0x12cc122401f8f46 0xf741eb801f1032) (w 0x1e8a0aac01707c6 0xe341c584a30272 0xf741eb801f1032 0x7e0aa801707c6)) (q (w 0x36606c80e90d99 0x16bc2d582890c29 0x916255847c82ab 0x159a124c4a908f1) (w 0x35543b6428989e6 0x172c2ec87ab100e 0xf741c483e30b7e 0xbb63b8801707ae))) (q (q (w 0x1ea21c0c5cb0ee1 0x7c4a9804f0712 0x5c1f183d707ba 0x2b541c0876e871b) (w 0x5c1c483d70cd2 0x12640114381871e 0xbb41c6878b10ee 0xf5c1ee801f12a6)) (q (w 0x1e343b8801707c6 0x21b43b8882f0702 0x189c24442ed8ee2 0xa1e33082868703) (w 0x3ac4a280cd0b35 0xa4452d898d0e4e 0xcfc02b83bf045a 0xc544c58dbd0412)))) (q (q (q (w 0x5142c588dd0046 0x18640b18955024a 0x1f4041879e819b 0xc56075838282c7) (w 0x1b6c1c1c9af1a99 0x279a1c6c79b0f22 0x2db416586290c56 0xe0e51f8382871f)) (q (w 0x29e21ebc4b309c1 0x13dc2b843e380f6 0xd5e19f83568913 0x2ae05a84230155) (w 0xbaa1c6c38d1671 0x10c452242eb8a7a 0x16fc49b44238a72 0x91224cc97d091f))) (q (q (w 0x91622a8043007e 0x128c26884250cbd 0x127a212c455122a 0x1292268c5ab0856) (w 0x4a270c4270856 0x5ca30cc5250a2a 0x67212bc25d04ae 0x69a0cec0bf018e)) (q (w 0x348a0d3c19f06b2 0x41c421425d8aa6 0x1e6c65b879086b3 0x162c6368b908c8f) (w 0xfc061838a8d1b 0x1dae2e0897a8d2f 0x2c423b6caad1a31 0x15ba311cd190c46)))))) (q (q (q (q (q (w 0xe7c673476f8efa 0x55c20e84a48ee3 0x1df62ab82710b0a 0x19d23c2c5bf1199) (w 0xa3c05046758976 0x1e763c288d68f33 0xf0e46f86b10786 0x23423d4c84511bd)) (q (w 0x32aa1e1c7a90786 0x19142cf8a970722 0x8e445488cf119a 0xc423d4c6b1118e) (w 0xc4632186450966 0x1ea646f83c30f51 0x2c5c2af86111109 0x20a43c08af90a2e))) (q (q (w 0x18f44ed8c370f52 0x1ac432d868b10de 0x184646f83c3064e 0x2c5c09485bf11ad) (w 0x1ac44378bab0a2e 0x134c6548c4e8f53 0x1ea4694852d07be 0x2214146824f0656)) (q (w 0x17cc2fa882d19a6 0x2334358865b10de 0x237c1e183270aca 0xc8c146824e8657) (w 0xbc2269ccd3110a 0x326c29486b11c2a 0x99c269882d07fa 0xc9c4378c370c22)))) (q (q (q (w 0x18f44ed88df0786 0x14a450a832b0d16 0x184413384d3105a 0x18f419589db186e) (w 0xf0c193868b10de 0x1d14469432b91be 0x237c1e183270656 0x114011432b9766)) (q (w 0xc9c46685bf11ae 0x231a193c8df0906 0xc9e19383bb060a 0x10ec195876d11c1) (w 0xcac470889b119a 0xcac47081db0b42 0xf0e11c88c683b7 0x125c3ed8a4d02ed))) (q (q (w 0x18462a18d1889a7 0x17fc6bd835d0ed9 0x134c40485b10c6e 0x190446388e10412) (w 0x23440ed88d70656 0xf0c466843b064e 0xc9e57d88c683b7 0x45a0edc3bb03b6)) (q (w 0xf2c6144117801a 0x8c0fe88d08657 0x19d435b878511ae 0x76e46f81db11a6) (w 0x16642cd83ff0fdd 0x13cc71a41fd83de 0x159e57085668787 0x30c25084db0c75))))) (q (q (q (q (w 0x32431d44db817e 0x11ec23e84d5084a 0x3262c5845509b6 0x1342212c42f0ae1) (w 0x1ee4271442f877a 0x319468583c488fb 0x1356216879889a3 0x136e037806b1351)) (q (w 0x108420e89bd1355 0x12ac22a849e8b63 0x1db64c98a1e8ceb 0x129a2efc5430bbd) (w 0x286a177c63905de 0xf0425147858726 0xaec09d82f68947 0x14de29b8a1e8f33))) (q (q (w 0x33ac2e180bf0715 0x5408b45c38cea 0x19d633086a6822f 0x287a3d4c3a517f5) (w 0x1a7c17c440f881e 0x34a41468ace8f57 0x30ca3d6c65b0d56 0x11542558cad0b86)) (q (w 0x1ec62188c608b87 0x2c82145c28b0141 0x1e6c36d80f11566 0x11ea3dbc79113fa) (w 0xa3430a47db9476 0x201e2c58cb08fdf 0x20a601e84010751 0x20b6461830f1039)))) (q (q (q (w 0x152c65283ef0e61 0x3154347866d0cde 0x1b6c4e787d10caa 0x1e2a32ac64f0e66) (w 0xce05f803300a6 0x98e191826304fd 0x82417e841b172d 0xcc14e427f83d6)) (q (w 0x220c115826305be 0x307c10486c305fa 0xa7658989248067 0x20d2019c03303da) (w 0x106e468880f01c6 0x19b608f81231b99 0x1b0e08f81231351 0x1b2e1b1835f0d95))) (q (q (w 0xacc16c82e90da5 0x18b414682fa8da7 0x282c2d7482f841a 0x211e22e80150b16) (w 0xacc19182e705b1 0xb4c6d5859a909f 0x3c2c583331332 0x32c22e84590c62)) (q (w 0x213c42385ac8197 0x32e2c580c50196 0x109c169c13b0ecd 0x542d785ad05f6) (w 0xacc065863b065a 0xb543b443338b16 0x40405f8999108f 0xca419683330da6)))))))) (q (q (q (q (q (q (q (w 0x162c065863b0662 0x4043b440cb8566 0x7c42cc826d05ba 0xacc2c5820d049e) (w 0x1fba194c0cb0036 0x31417d863b0d46 0x16bc21382b3017e 0xcb62c583290b5a)) (q (w 0x7c42cc826d05b9 0x1b4e5d388588667 0xccc12782d3105d 0x16bc2d68427065a) (w 0x5400d80cb0652 0x2c3200dc2b30b16 0xf72065c1f50ed2 0x37142d78155041e))) (q (q (w 0x6c159858b0196 0x252c038891e8197 0x22d44078939106a 0xefc417861485a7) (w 0x83c2d785ad00be 0x1e7a194c58b0566 0x6c194878b0396 0x2b6416e41cb85fa)) (q (w 0x7d44d98769105e 0xbfc159858b0396 0x20c2065c0170196 0x72e49b885313a6) (w 0xb742fe834b049d 0x16643b483a30666 0x83c1c581f50b36 0x16b42d5862d039e)))) (q (q (q (w 0x73e00d82b30b16 0x29540678ad91af9 0x32c411865b0c1a 0x73c159858b0ec6) (w 0x2b5439585988197 0x18ec23083d90bfa 0x6c159858b168e 0x1da419942ff8196)) (q (w 0xca6159858b03e2 0x162c1078a4d0b5d 0xf740aa432d839e 0x6c2c5832d0716) (w 0x17f217fc32905fe 0x7d42cd85990746 0xca4065858b05fe 0x20bc59985ae8197))) (q (q (w 0x162c065820d0c1e 0x32e00b81cf0566 0x73e2cd899b0711 0x16ac107838b03ea) (w 0x37400d858b0b5a 0x7d417642ff8196 0x11c42cd41cf839e 0x295431d81f10666)) (q (w 0x20bc17d8a4d0d46 0x73c10785af00be 0x37400d82b30b16 0x73a065c2ff0196) (w 0x37600b858b0036 0x17f20e7c3c11a01 0xe8c16e85990696 0x162c1c4804117fe))))) (q (q (q (q (w 0x166c0fa801e83e3 0x834194824f03e2 0x6c15985af104a 0x162c06581cf01ba) (w 0x18ec33c85fc803f 0xe8c16e801308b6 0x7d42cd85990ed2 0x6c15983290716)) (q (w 0xef42c581cf01ba 0x33ba00dc0cb003e 0x6c00881cd0d8e 0x162c06581cf01ba) (w 0x6e22d8b1e8023 0x2a5200fc29f1a71 0x33443140cb97ae 0xf7c30a40cd9036))) (q (q (w 0x148c34340dd8bd2 0x182c143801883e3 0x2aa443d8b0083eb 0x43c17642878566) (w 0x2f5c566410f81fa 0x22cc02788b485bb 0x1a0c2be868685ff 0xff46fe867e8653)) (q (w 0x1a9434e87ad0d06 0x7c2196c5f30cb6 0xf0423087251bfa 0x2954403832d0b66) (w 0x442c5882305f6 0xcb62f9865b041e 0x7c619481f10979 0x7c2194c5f3192d)))) (q (q (q (w 0x2ed20f8c65b0dd6 0xca40f88dfd04ce 0x17cc008858b0782 0x162c19682b90b5e) (w 0x16ba0f8c019041e 0x83c2c581f100be 0x18ec35182fa83e3 0x68407887fc8653)) (q (w 0xcce64f82ec865b 0x93a1a5c65f0b2d 0x341404581e9098e 0x68c2c084068713) (w 0x17dc08b8371012e 0xae452a847f030a 0xc6452582f914de 0x130432f85190712))) (q (q (w 0xf0402f80110b16 0x20c204bc20f0032 0x68e49289350342 0x22cc46181a1104d) (w 0xeec0d181a18bb2 0x15dc2b98269137e 0xb8412786ab0bee 0xca415686330572)) (q (w 0x118408d86450116 0x12d435a823918de 0x83c008858b012e 0xf0400b81f10032) (w 0x25e176833300be 0x68e6828cc91935 0x130c25f872f0cbe 0x17c1e08011012e)))))) (q (q (q (q (q (w 0x292a04bc2ed0666 0x17c10783070e5a 0xccc04b861d03e3 0x7a4434426985da) (w 0x25c134827b84f6 0xbb400b833300be 0x5c13d861c84d3 0x9ee176805f03e2)) (q (w 0x68a170c6490c39 0x29241dd41a38022 0xb4c4f48d510896 0x2bc1c88185136a) (w 0x2c1c15681d51bfa 0x1a5444085991c3a 0xc643218c6f19c2 0x4408d84610b16))) (q (q (w 0xb8420083ff07ea 0xf0413480190346 0x9ec176805b00ae 0x11e42928116830b) (w 0x326a0d1c6390f4e 0x68c17d8a550bee 0x5c00881850cbe 0x17c1348019041e)) (q (w 0xe220c2c27b05da 0x7a45da41a38cbe 0xca41ff82b90b32 0x118447f858b0712) (w 0xf0402f81850346 0xbb400c820f002e 0xd2c6798d04830b 0x326a0d1c58b0cbe)))) (q (q (q (w 0x28f2134c4050802 0xfac50f427b8572 0xdfc1bc867104ea 0x2ed2169cbf517de) (w 0x28a2170c62f0cc6 0xfa42b5856f09d2 0xdc635987ac8667 0x1d0c23543898a42)) (q (w 0x23612f808c87bb 0x16c20e6c1cd0d2d 0x11041f2425f8abe 0xfae258877c87cb) (w 0xd92196c3450659 0xec421143658b16 0xa1e69f82868763 0xb4a1fac0d70865))) (q (q (w 0xa0405042d38cd6 0x230a140c0b5015a 0x9bc0d343fd8bae 0x2e043da426f8a16) (w 0x101600b8a548803 0x36f400a800d0309 0xf641ea858b19fe 0x108e2ea8934880f)) (q (w 0x232c0a7840703e5 0x10ce241863d0c3a 0x162c6de800d1b65 0x12f600982ec88e3) (w 0x53c219847103e5 0x118c241861d1196 0x7ca219c63d009e 0x162c30e84831b7a))))) (q (q (q (q (w 0x11c631e814f1196 0x162c6aa81ed1b55 0x82c37d843c8983 0x1ecc4d689cf08e2) (w 0x53c21185b90c7e 0x112c31e804f0c3a 0x296414244338866 0x10dc647443d974e)) (q (w 0x3c00a8088886f 0x11c61a289d48113 0x161a261c5b51255 0x33a2263c5590d66) (w 0x110c69e450b8ab2 0x162428883e48b03 0x25e21f2c1bd0a42 0x16ce35b85b1829e))) (q (q (w 0x6f4027894f0a22 0x160622085808a23 0x14442c085b30b11 0x16c2288c1bd0a42) (w 0x13c4a78511095e 0x12a42d983e48a23 0x25e21f2c511127e 0x253c2c0c5e30392)) (q (w 0xf96288893f07ca 0x253c0278581127d 0x34f41fb81d28a23 0x22342e18c330aae) (w 0x1adc06085211126 0x2b320e9c511095e 0x16141518531182a 0xfde1b386b707f2)))) (q (q (q (w 0x155c2c287730329 0x19344be83f71a7a 0x71c3448a130c62 0x14840cc81c790ba) (w 0x12bc06083e50fe6 0x388a0ccc6b70a22 0xd4c46b82a306ce 0x25f4125885d066a)) (q (w 0x161c2638d3d0a62 0x1484069819904e2 0x1adc06083e50fe6 0x1b5a0ccc511095e) (w 0x15e44df819f018e 0xf140ca40c7895e 0x1a0431880c719fa 0x30429083f907f6))) (q (q (w 0x31e1ea84af0d6e 0x3ac42e83c912f9 0x161440a85310ab2 0x1adc25785211432) (w 0xd4c46b83350a22 0xb720e9c1d3127e 0x217403982a3023a 0x25f440a892d094a)) (q (w 0x97c1f58557083a 0x14840e980c71a7a 0x1adc06083e50fe6 0x6642888099095e) (w 0x1adc25780c1038e 0x14441f287f30a42 0xf5467e8d208133 0x17544bc40c78c62))))))) (q (q (q (q (q (q (w 0x26649680990333 0x24d20e3c44b117d 0x92e4bd81d38b7e 0x9c646188f90e5e) (w 0x23e216ec72f11f1 0x172c4b8858b0eb2 0x9c446181d312f6 0x3ac45f41d3926a)) (q (w 0xd4e0df8d5284e3 0x23e20e9ca8103a5 0x176446181d3060a 0x1d9c0aa41d3926a) (w 0xf96219898a878b 0x98409643eb83a6 0x1e3469a886914ee 0x20b4322412d9146))) (q (q (w 0x7a40d343f7842e 0x9bc64d85991052 0x4b447c41a78b16 0x56416e412d81ee) (w 0x2bba137cbc307ca 0x118c09681a709ca 0x20b40fe881d0582 0x23e2096c58b042e)) (q (w 0x4b41c88ad5080e 0x25c42c5864904de 0x24d42df85cb12f6 0x85c416844b0906) (w 0x1ae44b2815d1082 0xf945e183f707d6 0xfac4b2817b103a 0x3ac1f58708825b)))) (q (q (q (w 0x7f4260412d825a 0x172c4bd89710b16 0xc2c23189350b7e 0xf945e1812d03b6) (w 0x192c0988d34825b 0x9be175886482f7 0xc240968045128d 0xbae211898a85bb)) (q (w 0xbaa0bdc17b11f1 0xff44c542dd85ba 0xbaa1f2c64905d7 0xb741fe430d861a) (w 0x5c438e8da685bb 0xf94184c10d0612 0xa1a184c309061a 0x4340a288f91a06))) (q (q (w 0x5ec02282ea850f 0xc241438157021a 0x262c16e895682af 0x55e0ab84b9095a) (w 0x255c21183d71315 0x55e0ab8947025a 0x54a0bdc2b305ed 0x1222143c14d0a36)) (q (w 0x14e429983d315a6 0x14ec6d742dd9406 0xc261518ac485d7 0x1202065c1250195) (w 0x36fc5d9430d8742 0x1e7424188c70e5e 0xc9c1dd43d78776 0xf5c46884af064f))))) (q (q (q (q (w 0xd9c2a18afc8777 0xf96327884b07af 0xa4e1498a5905d5 0x233c0ed84f307c9) (w 0xc9c25c83bb11a6 0x231c3ac872085d7 0x235c2c583e591c2 0x22a42e585bf11aa)) (q (w 0xc9c25982eb049a 0xf94167424d919a 0x86a175c8cd0d16 0xa4c5fe802d03fe) (w 0x6000871b050e 0x22a40ffc7590e5d 0x1ddc44c84db0002 0x15bc21883d30e62))) (q (q (w 0x1c8c5638a0108a6 0x13a427b87510dfe 0x27bc3ef87d90fba 0x231c64985ff1396) (w 0xbac470864f0a76 0x76c46488d911a2 0xeec4698803119a 0x273c3f040018b42)) (q (w 0xeec4698c3b0f1e 0x12ac55681db119e 0x23841dd88d3064e 0x125c67f41db8002) (w 0xb3c463821b8e42 0x40ed85cb11aa 0x2eca000c8cd064e 0x1e7412680010b16)))) (q (q (q (w 0x13ec2b8400180ce 0x93c5a38b0680cf 0x5440918d7e83b7 0xf4c3bb84db02a6) (w 0x2e0c21b87b1170e 0xd0c1698570849b 0x1b241c2428789f6 0x14f44d3812508a6)) (q (w 0xb3e1ef86748527 0xfa42b782550819 0x177c13c8a6d06d2 0x1d444e78a01050a) (w 0x2eb43de87b30f76 0x156c4a9425586ce 0x198435542798aaa 0x105c6c08a1e85a7))) (q (q (w 0x2175c99d0d1e 0x157c5e34327973a 0xe1625182ec86d3 0x2dd45c680fb05d9) (w 0x4dc25143bb88aa 0x255c096894687cb 0xfae279846887d3 0x3fe08880ff05d9)) (q (w 0x14bc1fbc55d1a45 0x4f409d82ec87f7 0x45b18b5c87fb 0x25642198948880f) (w 0x20d42198832881b 0x15402982f8882f 0x253c219893e80ab 0x55e0ab881c8847)))))) (q (q (q (q (q (w 0x10de27984fb1065 0x252a244c5e3129d 0x11dc3b444c78bc6 0x1446324858b1a0a) (w 0x11dc474844b07b9 0x146e19f80d30722 0x55408d80151835 0x13cc47688970976)) (q (w 0x162c06988e9071e 0x21321c7c0010c92 0x239c476843b0c2e 0xe3c25c84b5100a) (w 0xcfc28d8ad507aa 0x23ac2c580d311f2 0x401f81d50c92 0x8a1c7c51103da))) (q (q (w 0x7b41c787d50972 0xe3e47586490a22 0x136c13a873f06d5 0x54c661837f0672) (w 0x1d243e889a71396 0x1b6c4d689cf0dfa 0xb343998739147e 0x269419f83af07ea)) (q (w 0x17fc0fb8001043a 0x9ac0ea82d5007e 0x326c6828c930bd6 0x11dc47388eb11da) (w 0x162c0698b43096a 0x584402864111c6 0x46c00a8a168673 0x162c3b4803f043a)))) (q (q (q (w 0x8421b5c33902c2 0x46c11f80151be2 0x1da42c5803f03ee 0xce40b0858b06d6) (w 0xce42c58483108e 0x23b416a8326807f 0xfc47584af0ed2 0x584402833911d2)) (q (w 0x1cdc426403f8b16 0x16642f588fb0c9e 0x162c65888f903d2 0x586324830b0002) (w 0x10ec23d84e51651 0x115c65488e705a2 0x23b469d8b9d11d2 0x33840948c6f0d2a))) (q (q (w 0x17ac1ff833f02c2 0x32c4682859911f2 0x190c2c5824103d2 0x1924185800108a2) (w 0x16641cf85fc82c3 0x1fa2108c58b1a0a 0x373c08b805b032e 0x170c47380d30ece)) (q (w 0x17f41fc84030902 0x23a419f88730b2a 0x16e00088f9173a 0xcc41c684e509c5) (w 0x16c1a5845711ce 0x8741128223134a 0xcfc474821103aa 0x1a6c47688f9173a))))) (q (q (q (q (w 0x4a41708bb518de 0x21cc2c58ce113f2 0x4228830f0c86 0x16e0b086490616) (w 0x170c1a0865511d5 0x32a436d8a990fa2 0x11ec06982d1059a 0x21cc471850d08ae)) (q (w 0x91c2ff81d511e6 0x26942c585ad149a 0xcfc32186b9043a 0x193c324830b0002) (w 0x65e02d88fb11f2 0xb4636789fb0599 0xd2c3b885eb01a6 0xcfc32781971a76))) (q (q (w 0x432188f90d72 0x75402d88fb0616 0x8742d689a5084e 0xc4a0cbc58b0c92) (w 0x105469d834b0806 0x23ac5b482ed0192 0x16b421381970046 0x21cc2c5821d134a)) (q (w 0xd1c324830b061e 0xbb4061863a8193 0x23ac5b484551866 0x844339867b0046) (w 0x162c1a380c90b32 0x1924185830f0c86 0x4fc27040c382c2 0x6943dc801b1a76)))) (q (q (q (w 0x239c21d890f1056 0xea40078041007a 0x19ec4768b691926 0x17f435b87d50cfa) (w 0x34142cc839107fe 0x114418786430b16 0xc2c06188e902c2 0x21ac39c40418c92)) (q (w 0xab43dc82c914e2 0x19cc33d8d3b0c76 0x310a064c0010be6 0x373c0398d49185e) (w 0x20a41f380af0fd2 0x10ec06485970752 0xbb447385d108ba 0x1adc3ea88ed16d2))) (q (q (w 0x114432188f311c6 0x23a41878d4311f6 0x75418580010186 0x109c111822503de) (w 0x2694526828f04e6 0x10410e85ad00b6 0x2c62039c58b0c92 0xcfc1668a3f0e92)) (q (w 0x1040ea807311f2 0x23ec06188e91a86 0xc2c000830f00b6 0x7dc10840418c92) (w 0x1060208b5280b7 0x1b3a039c64f1449 0x882061c377154e 0x1f4c68c413f8616))))))))) (q (q (q (q (q (q (q (q (w 0x4fc53188fb0a76 0x8c21d8c930bfe 0x10425c84ab11d6 0xafc00d413f8b16) (w 0x1e4c5268d3b048e 0x34dc007800d1896 0x304a0b0c7d50b16 0xf542f98615047e)) (q (w 0x243a0b0c58b02c2 0x8744158d050722 0xef430785af1756 0x23a42c58c9310e6) (w 0x1043ea84b3100a 0x124c4d241978c8a 0xc943dc8b5f14e2 0x17cc69d801b08b6))) (q (q (w 0x1042c586850d02 0x373c3f441a5900e 0x89434480af066a 0xa3c1348af30be6) (w 0x197430a89431a76 0x65c2e881a50cb6 0x350c2c58c930aca 0x23a402084b3100a)) (q (w 0x1f54188843b0c8a 0x34ea0cbc8e7027e 0x1f1c28b85290812 0xe4c37f89fd1056) (w 0x297c3cd87910c8e 0x10ec0cb84e51672 0x12cc4028d4311e6 0x23a400080410faa)))) (q (q (q (w 0x297a0cbc8e7027e 0x696272867b1612 0x18ec06482bd16dd 0x7540f787a308ba) (w 0x21cc64d8d050ce6 0x201c21d88e91a86 0x65c358816116d2 0x1042b28c930966)) (q (w 0x239c09f87d50b16 0x8cc1488d4e8193 0x17cc2ca83a9006e 0x1945c28c428447) (w 0x309410282830462 0xe44487882b0446 0x10ec40381a50192 0x190435888fb02c2))) (q (q (w 0x15944398d43032e 0x23a42c58c930bfe 0x4fc3ea84b3100a 0x882064c04111ce) (w 0x4fc3ea858b1a2e 0x88209fc0c911ce 0x239c064813f14ca 0x12d425787d48193)) (q (w 0x32602080c911da 0x40d3832d1055 0x15f40fe838f0982 0x23e42c586410b06) (w 0x12d447484af0192 0x4fe5a9804111da 0x139441581bd034d 0x373c4d8832d0fd2))))) (q (q (q (q (w 0xfc0008d43067e 0x23e409f864514ca 0x12d447488e70192 0x10447684bb100a) (w 0xc9c228403f96a6 0x32447c864514ca 0xe44516413f807e 0x17ac594416189e6)) (q (w 0x419f81611936 0x13cc47384c10876 0x19040fe803f11f2 0x162c0648041027e) (w 0x32435c413f91d2 0xdfa0b0c03f0aca 0x1b941cc4197878e 0x1fa41f187a308b2))) (q (q (w 0x20ac0cb82910546 0xd1c59484e509f6 0x11bc23e8880834b 0x17ac2cb834b08e6) (w 0x23e4000833f034a 0x12ac1c785ff0192 0x324c34a869b0252 0x19040b0843b0b16)) (q (w 0x10409f88e7007e 0x16641368210834b 0x314c0d281ed03ca 0x162c320838f02c2) (w 0x10409f84ab0192 0xed4073896c82c3 0x1b1429e86170762 0x244c59484e9109a)))) (q (q (q (w 0xcfc47988e30876 0x6962f588f90002 0x1b6c563834d0589 0x69e4e587df0fb2) (w 0x10ec27185310e51 0x23ec5da82e10662 0xebc2138019034e 0x7a410e89a5142e)) (q (w 0x11cc1cf846f03aa 0xcfc0d285970b32 0x5843228a650002 0x12ac40288e711d6) (w 0x104439813f0972 0x324c2ff80c911f2 0xfe5a9858b007e 0xfa2020c3371141))) (q (q (w 0x32638f8ce50966 0x12e440f83f30ff5 0xdd4406413f8002 0x10ec14f819682c3) (w 0x6961d288b3124a 0x69e59a86991271 0x7f62c581cf1649 0x2b941d284031935)) (q (w 0x27a4108c58b0c36 0x69c0fe82ed043b 0x324c34a869b15f6 0x159432186b90b16) (w 0x69e0088001173a 0x45ce8afb0439 0x2e744f4421d8022 0x1d1a110c0110002)))))) (q (q (q (q (q (w 0xcfc54a85d917a6 0xb1c06b86e68447 0x8945e48732844b 0xcfc2c78223115a) (w 0xebc17d82ad0447 0x11c1078c9f00be 0x16c34c825105da 0x2bec0d3821d0442)) (q (w 0x1a5434e80110002 0x190c35c858b1926 0x84417641a78aca 0x2f0a10ec58b0d32) (w 0x1c7c5608afb034e 0x2af44ef41a795f6 0x69c31e84630972 0xc1c0f88a928443))) (q (q (w 0x159464f8221097e 0x1a7435c41f1834e 0xc1c098864505ea 0xaec2c58c930aca) (w 0x4a40d188188443 0x12fc34c813f0cc2 0x440f882ed0442 0x4fe0d3858b0aca)) (q (w 0x7fc09f80c91039 0x68c00e413f8b16 0x1a6406e86610252 0x16c120823f0b16) (w 0x88c5e141a38022 0x25c1ec81f5055a 0xefc0fe83af149a 0x68c1768047193e)))) (q (q (q (w 0x12fc02d823f04a2 0x40ff813f028a 0x162c64985650022 0x17f46094047834e) (w 0x1a8401c84a680b7 0x36cc1ea86150652 0xaec22e882f0c76 0x12ac0e783fd05da)) (q (w 0x69c2c58c93008e 0xbd432086aa8073 0x295431c8491091a 0x162c04581db168e) (w 0x2d2c3278948808f 0x2b040d98bc3173a 0x18544a1828f015e 0x324c25984ab008e))) (q (q (w 0x174413481a7002e 0x17ac2c5856507aa 0x7bc01a8c9b0bee 0x401c83a31a0a) (w 0x18a450340978022 0x2f0c19f8b4b06fe 0x7bc0ea85eb0366 0x326c00880011a0a)) (q (w 0x2ba09fc0390746 0x8345a6813f00b2 0xd404b87670b5e 0xe8c2e88d0503de) (w 0x15942c583d504d2 0x324a02cc039001a 0x25e006858b09aa 0x2ba09fc4210889))))) (q (q (q (q (w 0x162c649813f012e 0x2e740d240978aca 0x17fc5608bc3067e 0x1fb42cc85eb1926) (w 0x16456a8bff006e 0xe4006800f0b16 0x2c9209fc0110002 0x1f3426784670896)) (q (w 0x3241ba84f31a1e 0x1fb42f5813f0966 0xe445ff80370b32 0x402c8ad515ca) (w 0x3c0d3858b0022 0x76a01cc039001a 0xa7c62c40598116 0x86c26940c992b2))) (q (q (w 0x82457d8cff03fe 0x134a09fc58b060a 0x2bdc31241a38426 0xd741be874d0f42) (w 0x25c24881b30f7e 0x19cc15481a59952 0xf42cc8b9b0bd6 0x324c2ff8bff006e)) (q (w 0x192425f81cf0c8a 0x4469b800f0aca 0x69e2c58039027e 0x199c01a8b4d0349) (w 0x34142f585f50ce6 0x34dc17781a71936 0x55410683d50856 0x191425f81a30b5e)))) (q (q (q (w 0x324c2ff85650c92 0x4409f80390b16 0x65c19a809c8347 0x27631287a51402) (w 0x25e04b81b315ee 0x17ac3338035169a 0x324c2ff8c9b1a0a 0xe409f80111a6e)) (q (w 0xaa404b40358b16 0xf42cc8b9b0bd6 0x117401a8bff006e 0x129c69b86410c62) (w 0xba41ea84e10856 0x17fc2d78155041a 0x4409f80391926 0xd62c581cf0346))) (q (q (w 0x231442483670c21 0x214a01ec09d053e 0x25e45889370602 0x1974320803d0876) (w 0x23142ef8848807b 0x273c3d08625053e 0x10ec2b7878f0f2a 0xf46918531012e)) (q (w 0x34dc009801b05ca 0x8fc60985eb0be6 0x17fc01a83bd149a 0x4fc01c858b1926) (w 0xbfa01ac1a30022 0x99c61b403d955e 0x27e40238b9b0bea 0x162c09f803d006a))))))) (q (q (q (q (q (q (w 0x4401c8023002e 0xf617484e0806b 0x32201ac035007d 0x298c09f82ff009e) (w 0xc1c38f84b306ea 0x162c64985ff006a 0x2c9201ac03f0072 0x186c1764097827e)) (q (w 0x304c339867b0d32 0x11542178615047e 0x4fc2558b43039e 0x25a04ec58b0022) (w 0x25e00880390046 0x339404b88450139 0xe42c58c93006a 0x11746544035807e))) (q (q (w 0x162c0e78bff0576 0x29cc038873a8073 0xf5400683c480e3 0x341456a826b03ee) (w 0x22da04bc58b1936 0x326257809d8dba 0xcfc075864f05a1 0x176449289370347)) (q (w 0x207a0d2c00103a6 0x9140e981a500e6 0x34140ea826b03ee 0x1cd40008c9b0bd6) (w 0x68c46240738022 0x74c03988011166 0x1cd406486430d72 0x9140ea85eb0002)))) (q (q (q (w 0x4464d826b03ee 0x12bc06040739a0a 0x17cc009809d0d6e 0x4464d826b03ee) (w 0xbea060c3bd1a0a 0xdb40d1c6390936 0x1a2c04581db14aa 0x5c2c580c100e6)) (q (w 0x1ce64d8d0504d6 0x192434d82e90949 0x16ac2d780470c86 0xf432440478b16) (w 0x16ac02381550192 0x341413580730b5e 0xf600b858b1936 0x6c526823f00b5))) (q (q (w 0xef424d80131102 0x192417282e9134a 0xff4008858b0c86 0xe8c064864907e2) (w 0x11e01e858b07fa 0x1ce00d825d0d71 0x158a060c3a30025 0x304c12085e90d6e)) (q (w 0x245422e83ff0c76 0x197c06082ed0752 0x190c32482e300e6 0xf400881cf002e) (w 0xef463785ad008e 0x1ce064858b0b56 0x8fc56b86951499 0x162c2cc8c130072))))) (q (q (q (q (w 0x216201cc6430022 0x348c4b3853114ae 0x22dc14f8b1b07ee 0x55411f8a4c8183) (w 0x30435b8ce100b6 0x190c270803907fe 0x11c03985ff0192 0xd4008858b007a)) (q (w 0x3c6d94039807e 0xf610e863b08c2 0x37464f82e307be 0x90452683650c2a) (w 0x162c35b805b047e 0x11e32180110c92 0x1ce4a580230d71 0xd5a023c3ff008d))) (q (q (w 0x36ca060c001080e 0x37464f83d5043a 0x8fc1208a4d0c2a 0x11c2cc8c130086) (w 0x190c2c580730d6e 0x1b3a023c0110e3e 0xb1c2f580738c52 0x75436d87cf0b32)) (q (w 0x11ac1ee877b14c2 0x32619f80eb0896 0x190c02386b50139 0x118402c8096808f) (w 0x162c56a821107b2 0x9ac0fb800f002e 0x69668280111936 0x69e01186b71295)))) (q (q (q (w 0x20041508a5b0ff5 0x32421e88548367 0xf20d9c33f0366 0xf7c02d82410bd2) (w 0x83c171876707aa 0x11c2d685ab18de 0x190c32481a7034a 0xf6008858b0e3e)) (q (w 0x166413280af0365 0x20a402d8043006e 0x107421483910752 0x12d460d809707aa) (w 0x1a342d580110002 0xde2c585ad041e 0x22dc14f8a5b10b1 0xde346803d006e))) (q (q (w 0x306a021c1d312c9 0x6840e54047884e 0x160c2be89e9137e 0x32a415682e30c8a) (w 0x90400780dd08c2 0xf7c02d8db3181a 0x16bc0aa820d07aa 0x25c41480010b16)) (q (w 0x16a057c4b50022 0x293411f8c1307fe 0x442c58097015e 0x304c2f58b4a812f) (w 0x42c58a4d047e 0x259c32788b7053e 0x11bc31d40af8086 0x90406480dd1276)))))) (q (q (q (q (q (w 0xf5456a805b0722 0x16bc0aa820d05c6 0x204435c8645015e 0xf42c58037012e) (w 0xde00880010086 0x346d983d90309 0x31bc0948047002a 0xb4a023c4b50b16)) (q (w 0x4c6d9405b8aaa 0x17640648924812f 0x32445940af8002 0x278a057c001015e) (w 0x165c1c880af157a 0x18f43558b470bee 0x2be35a84b5002e 0x3260b085a70ff1))) (q (q (w 0x75406480710181 0x2b40cf83ff0b32 0x3c04480c51a4e 0x18ec05080cf08c2) (w 0x15d42b986a10aee 0x16c04b8269015e 0x16bc64f82e305ce 0x12d444b86b5008e)) (q (w 0x4a4637808b013a 0xe401e858b006e 0x4400080350086 0x3e01c8b25007e) (w 0x3c4f084bb04f9 0xfc01a8039007a 0xdd4027894a801f 0x2c9201bc4bb19ca)))) (q (q (q (w 0xf400780370046 0xfc01a80110072 0xd63278736801f 0x3a01bc9cf0da5) (w 0x7fa007c03f027e 0xe631b8809092e 0xc146e1869d05e6 0xf611c8afb0412)) (q (w 0xc14179803905f1 0x137201ccafb0412 0x24ec4948d4b072a 0xfe2728d111022) (w 0x11e08e80eb16e1 0x16e40985cb1015 0x11c4a48c5710a9 0x14b40c3803f00b6))) (q (q (w 0x263c35c85fb0d0e 0x2d54000829104c6 0x12ac0ca83fd04fe 0x2bec10480170e6a) (w 0xf542ff835d0472 0x18bc3f7842b07be 0x18dc65f811d0c6a 0xe41468a4d1012)) (q (w 0xfe182800f007a 0x8c4a685cb124d 0x98470640478d72 0x11c0af82d708ea) (w 0x11e00b84bf0d72 0x216c02dc44b1b35 0x24da038c94d12e6 0x172c493885300b6))))) (q (q (q (q (w 0x2bac4f1405b80e2 0x159431e803300b6 0x11c35b81d3096a 0x18dc01f801704c6) (w 0xf5452688090c5e 0xe401e828d0fde 0x3c11c830515f6 0x72c1e881c68067)) (q (w 0x29c1cd819d1aa2 0x263c0fd87ed00a6 0xa441ae89b30136 0x160c01c801704c6) (w 0x74c000833f15f6 0x18dc65f82390d6e 0x2bec25a829d060a 0x17b432780c280b7))) (q (q (w 0xe41ae805b12b2 0x8e435b81d30522 0x1c4409405b8002 0x12d402d893d00e3) (w 0x2bec11c86b703a6 0x98c023803300b7 0x2bec11c8305002e 0x18dc31787ef07aa)) (q (w 0xe41468a4d1012 0xce01f800f007a 0x93c0fd832303c9 0x14c1cd80bf131e) (w 0xcc5aa822b0462 0x18dc65f8209002e 0xe41468a4d1012 0xce182800f007a)))) (q (q (q (w 0xe6c04d803b00fd 0x5640ad81350462 0x32fc01987f703b2 0x316c21688090c6e) (w 0xf414687ef149a 0x2bec1048305002e 0x2b404d40338072 0x56c6e282310076)) (q (w 0x5c3fb81d902b2 0x106c5b8403b8412 0x16c35c8023101e 0x8e4148803906ba) (w 0x1fb405480a7033a 0x263c05f87c503f6 0x4744d981410136 0xec01c801704c6))) (q (q (w 0x125c3b3841d0852 0xc1457d803900be 0x216c2e58852807b 0x24dc2258b40807f) (w 0x2c4a023c925124e 0xfc02385cb00e2 0x66c35c81d310e2 0xc1401880b1165e)) (q (w 0x70459786b88063 0x7ec16c80310b06 0x1c3c1c580bf131e 0xec01e8b550456) (w 0x8e41048305002e 0xf5408e86350072 0x125c3b38429083a 0x21a018c05f15f6)))))))) (q (q (q (q (q (q (w 0xc143f6822b054e 0xe0c37c40398412 0x2044021833f02a2 0x249c16188528077) (w 0x2534161885a807b 0xea01ec03d0b96 0x8c4032803d03aa 0x11fc272803904c2)) (q (w 0xe2c1d581d9097e 0x2bec1048305002e 0xe63b383d5075e 0xee4d981e70fed) (w 0x2fc55480390001 0x298c44b803b0716 0x18d408e8031174a 0x127402f84970c5e))) (q (q (w 0x293c2d681771372 0xc141048afb0066 0x8d2018c017001e 0xc45bb4033985e) (w 0x189c0484031801e 0xb1a01cc33f0c56 0x3c5d7403b80e6 0xff41c2400f8062)) (q (w 0xf636882dc8063 0xfe49a8023124d 0x11e22a84ab08f1 0x14e00986190619) (w 0x159a02dc5ef1651 0x3722038c4e90ca2 0x14a44df40738676 0x21e35887ac80ff)))) (q (q (q (w 0x102a044c3431421 0x6425e40138026 0x180c68c401d803a 0x4a048c5350eee) (w 0xf3c23640138032 0x1e4437f89fd02a6 0x2fe200ccb390f36 0x12ac49340978c06)) (q (w 0x308c2b5409d924a 0x29e19b8b368143 0x2a628985230039 0x2b60a880d709b5) (w 0x2057c1c511e1 0x27445f640bf8616 0x29645f340c1979a 0x2134061c367050a))) (q (q (w 0x13c3e4812c818b 0x33e00784868193 0xb3a06ec65f08f1 0x952094c00f0aaa) (w 0x33c460413f8a86 0x50626d8abe819f 0x18ac15782750ed9 0xd842748cc306fe)) (q (w 0x2f844d6874f058e 0x1be437b86fd147e 0x4140004159867e 0x56e19f89b0820b) (w 0x1be40ac84f717c1 0x16e21c805a82b3 0x57e1ef855d09a1 0x2cea0bbc2b70001))))) (q (q (q (q (w 0x1e120cac65109d2 0x38c1b0419b93fa 0x1b3c1298d46833b 0x67e19d825706fe) (w 0x6863bd87d116d5 0xa5c18f81a90479 0x1bd45628379029a 0x1c2c0c786ff0ea2)) (q (w 0xb0415f41a58686 0x6ce16b8000834f 0x20e0c2db0001 0xb7c000410d821a) (w 0x46e160811a838b 0x207ec0fd0001 0x40400040f981f2 0x42608480008203))) (q (q (w 0x20e3c1eb0001 0xacc00041cb85fa 0x79615a800083b3 0xc620f3c1ed0001) (w 0xb043dc41eb8582 0x7c61a8800083db 0x20facad90001 0x2e5400041f7869e)) (q (w 0x7f6574800083f7 0x20ffc3ad0001 0xb0450a420d96ce 0x8461608d4a841f) (w 0x2109c2c11aa1 0x2bc4000421b9ad2 0x8861a48000843b 0x172111c2c11c29)))) (q (q (q (w 0xb042db405d8582 0x8e1608022844b 0x111a11cc2c10795 0xb0419542458582) (w 0x43e0878000848f 0x208bc2c1022d 0x440004115822a 0x5ee0bd80008023)) (q (w 0xfa000c1570001 0x18ac57a403f8582 0xa4013815788d6 0x2514007893e8053) (w 0x3cc6e082cc84a7 0x9563de86db0f6a 0x95e28a85250039 0x986129804f129d))) (q (q (w 0x60a132c7cb1529 0x115406e418389ae 0x2de449940dd8952 0x16e27b805a84cf) (w 0xea085c10b151d 0x136a01dca3f135e 0x4744998149017a 0x34ac6ae895503a2)) (q (w 0x2b1437c80390536 0x38c01d874906f2 0x263448c87330bc2 0x19c427d89630c9e) (w 0xcf423886db0fa2 0xe63148ba9128a 0x25e405ec5bf1265 0x18fc01c886284d3)))))) (q (q (q (q (w 0xcf4071803b0f6a 0x7e60fc898c8073 0x197a096c04f0259 0x12a44468ccf04ba) (w 0x105c41f425d88aa 0x28fc4fe878684d7 0x9f6007843e84db 0x253c13fc5bf124d)) (q (w 0xa364aa8283801e 0x23aa147c5db1169 0xcd4146828f043a 0x442e2894e851f) (w 0xa8609f863e853b 0xa32147c28f124d 0x79c66b828f02e6 0x23aa0b1c1ff02c6))) (q (q (w 0xa340b188b5053a 0x7fe1c3827082c7 0x9c61a284fb17c1 0x23aa0a4c1a90291) (w 0x115c00941a98d8a 0x17c030401388b2 0x26bc631859e80c3 0xa4e2268292851f)) (q (w 0x1bf450086c90079 0x63a01ec7830772 0x356a14ec56b0e0e 0x1412154c65b0d3e) (w 0x3212159c5490aa2 0x10ec68c42b59412 0x33e0a580ce856f 0x1b6c32a87d116b5)))) (q (q (q (w 0x15643d6414b8c9e 0x3ac2d142bd8d66 0xa2621d8288857f 0x5fe22d817f14e1) (w 0x16641c881d502ad 0x1dca0abc0eb0b2e 0x18c424f8585018e 0xb062d3812c818f)) (q (w 0xb0e22e813b094d 0xb3e49285c704a5 0x25e2168c5530f85 0x29041a942d58b7e) (w 0xa7c15180cf0fea 0xbc4107868485af 0x27445d3420f8cb6 0x87406742d997da))) (q (w 0xccc3d88536843b 0xb760e1881a85b7 0x16ba16fcc4511d1 0x23aa170c5ad1b72) (w 0x14b2171c8e90866 0x1b62172c3d507be 0x2e781d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138546787024920),(2,572010483016966175),(4,77380661308244735987212448),(5,1805979735667294212),(7,2040039),(8,127008962437172),(9,117112150016204),(11,163),(12,3579082728199514431508),(13,1139534965237276850),(14,14631420108),(15,328795760898547732),(17,1139537709519003701),(20,841892317138354110433968857093),(24,69823436044574058253271172),(25,792320012448562785433919438901),(26,572025879400980511),(27,15238019481027998384215),(28,74958013056127567571165209),(29,15385147566804842225684),(30,583945312973955005568754307003337012330514),(31,8523359615945275932725),(32,1387155418434150425),(33,138555176222816),(34,136903493353625),(35,1121517267924459716),(38,10551960982613777399815),(39,16979255381),(41,65894427121817113412665477),(42,855785096552194183),(44,631419243951253399769156255906),(45,68725986926652),(46,9372085527150213128245),(48,896320791733747847),(49,69823804943402543954854023),(51,1585335794821365789),(52,20771337599837721755763337266649415684),(54,1261037035473543173),(56,4612122919274396909628),(57,2576140874392338474293129025896501),(58,10773348923201055662093),(63,626463553899457148871869874316),(67,9408979025201693687970),(68,4686035992510107721753),(69,1148544913941913775),(70,1207024624592855044),(72,8032148671856153267978860698812478),(74,626466576767606675387157069981),(75,314474553006017673191443873838),(76,1139537164662710374),(77,139650795970704),(78,1121515609998917704),(80,4685968444013859799102),(81,876630),(82,15790975927630359339028),(83,279255616047169556),(84,139103053717710),(85,7637744768020833730696),(86,983009018693486863787871092757),(87,15436906678),(93,12544200348019135275027),(94,16643981415),(95,136901614182452),(96,4686036001307275018300),(97,572025879065493535),(98,819724959559245884),(99,5192918373956085552022920720220375),(100,1531271707766267924),(101,3210003707345173159944),(102,5030609579222663386545031333740664),(103,1376296),(106,436900845800882217),(108,14942245541958624911366),(110,69219305198682468769243342),(112,1002816059322052934992117514246),(114,9150233644883486933054),(119,9150157083689821315101),(122,7748727289405614060789395989651518),(124,84122639949876),(126,86321663205428),(127,117108525670534),(128,117107988783156),(130,86321931657268),(132,84122639835188),(133,8449599696438547390597),(134,117108257234996),(135,86321663098932),(137,279256163923705876),(138,8449568153646620778548),(139,702645114753835061),(140,954848893111279751),(141,7822104116319625445429),(148,1153061709051338971),(150,8322211925),(159,113945944516667357480370207),(160,983009018693486863787871059973),(161,28412966764657727445843988),(163,224857241894961),(164,84627131802403763166281736),(165,6267579042081335271672296522612789),(167,1884281),(170,1144041314113405126),(171,841892322710063564733951680537),(172,46691668915620048241965111133765804052),(173,563000536660877332),(174,3579060210201847570461),(175,1148544363515281623),(176,1121512867729408024),(177,8449572657244570042420),(185,8120664112),(187,12013690932),(189,828762947891413044),(191,76472749435906351315771549),(192,1261021641102753799),(193,121508518396059),(194,5172586446448372684998147017162884),(197,38386973855492675073204244),(198,47193029724323313617874886896212115460),(201,69288037731720674820661510648021286918),(202,563003286044237884),(203,495455338007855152),(204,136354877718601),(205,15385021453372368724041),(206,11807303344999421419545),(207,114859760166774358537576493),(208,15938549880221713530900),(209,7933050320630641516710),(210,1072094159796620629449015238676),(211,837769598262722613),(212,117659958190103),(214,1116971880478351369),(215,101715093651496),(216,548888),(217,846777896962129972),(224,828760198978109492),(225,10201538584),(226,846777896022474804),(227,92919806599220),(228,139104932864213),(229,101717107875892),(230,896314743211597958),(231,1040455773166428295),(232,1148541614467752086),(233,138555177050236),(236,12282388532),(237,77077359874610465344946338),(239,1387164214124453908),(240,6247244631740855176926266120110086),(241,10773348923201055662084),(242,12550823988),(243,125905424130100),(245,1116994423688986677),(246,100067571884085),(248,9445872477611964604468),(249,1491065),(250,1139514621251829812),(251,8449437548707335872564),(252,76775939671073148889374740),(253,8449437545957482864692),(254,828762947757178932),(255,462801633332154303797860385392543005720580),(262,1031424930250530868),(263,633902378470203583528598470709),(264,8264825944947502260245),(265,702645110458195989),(266,1035927981732978822),(268,1261054628464893974),(269,5608481308422950846488),(270,1031427681042202664),(271,53175367076028375771338219725349093382),(272,55617007907890002828402740),(273,860291444220592181),(274,9334737104521325355032),(282,1819630179841818677),(283,762601289780520574314646487046),(284,5756068781163868618805),(285,563016477431971876),(286,38085074311363110877102110),(289,15384967400829514850329),(290,626465669888815046177879900213),(291,4624924244112600370573806167687221),(292,8302025743299115630788),(293,16913318012),(294,7140101458947501073167453675315225),(295,102266259734690),(297,116556286443604),(298,1697903792789823493),(299,121510330744989),(300,8194856082979735404881305390972934),(302,9335083949321189236886),(303,9445881502405955821775),(304,9335088446873300566118),(305,105016045478050),(306,4612100382582011928596),(307,10331293639958386122772),(308,16644882552),(309,1117010369560412188),(310,15384998935372755279892),(311,76166901892176011747467286),(312,15385147560757058314260),(315,10551960975468025602070),(316,9408852910117939150934),(317,860288146155643045),(318,2039849),(319,14362140758),(320,62871743399174749788635270),(321,16711860310),(322,175930383761439),(323,7708187255893969360900892949757981),(324,12987070831177568526409),(325,113262516625542),(326,14362280022),(327,126038966186406545745215548),(329,6937277362911205783907758458003481),(330,175925014814737),(334,29319919527904767895617556),(336,4686017988557764313119),(340,77078356057357582922604706),(341,100066027610165),(345,21103644606216729521894477578664927260),(346,38387195238944507540668447),(347,4685968444013859643454),(350,9408979012007419895970),(351,10330559527381406785553),(352,47834460495901),(353,999917328065290387),(359,116556286296105),(360,74961702855361106359713912),(361,1153061707239350462),(362,136354877866057),(363,74961702823801820214657073),(364,4686036000206823587871),(365,479138343962291097193928092543165833510943),(366,16644243480),(367,1135023666544517213),(368,9408879933364970504326),(369,117661972742265),(370,1008927826794635420),(371,3136216737648679788566),(373,519972560685230347577418159904106148741164),(374,9798992004),(375,8191322751510859112615),(388,175930249289745),(394,28412966877251568299925529),(395,38387859321727312323616788),(397,633901773896604304574244364498),(398,28412966764657727714304022),(400,1270082716897075218),(407,1148544913740849359),(416,208915598884909),(421,8707894651365021622478),(428,9371905340287721914396),(429,193520556744781),(432,1441321209106374676),(436,9408956492909435781240),(440,9408979012007554154658),(441,846828367532620926256339894294),(442,1121512867729973332),(443,1441220604396478512),(448,1540298698364862486),(452,9408979012007553679517),(454,37782510945678763282047012),(462,11953940561512800755716),(467,4612235510914549719069),(472,436896997912944662),(473,4686036001304657494057),(474,423386198627786759),(476,12618036868861837647879),(477,76472860098354195905847430),(481,4612122919274128515092),(484,4685896366076104794132),(486,126454038339608),(489,15053020595190753755202),(491,572024229395660831),(493,117661570228361),(496,270242367599181832),(498,8523368657784918974599),(501,12544348973407935283220),(502,1153058408100192409),(505,572025878662783007),(507,1148538315999994006),(509,42374254087526741196924571758930083988),(510,118209782145156),(512,13909408032113662918716),(514,140200551833772),(518,1144031967324389497),(519,2150158271677700482952799449350159),(520,208915598762037),(521,176480810377236),(522,1139529467276009619),(527,4685896367176086364180),(529,1035945576267456614),(530,3579082725447514112020),(537,8120885333),(539,954848891298914397),(542,572025877991751711),(543,1884201),(550,1540281106178498585),(551,1531274456545263635),(553,1540282755445891091),(559,9224371956933029240979),(562,66522131365896),(580,1139537163924217958),(583,17046683751),(588,17047535742),(590,14966907031),(593,8523368657784918950023),(609,15301664840),(611,1139533865389334624),(612,1139534415213011092),(613,66522131382292),(614,14905541226990418763829),(620,76775054659769705311027350),(621,14647043593583743614985),(623,999917329071923353),(624,1076479072627450006),(643,1585320400316342301),(644,5111721883152247919017174500581509),(645,9408852906269715611783),(661,16643981353),(666,119688342092277903713206338),(674,8377207150223629689048501349703702),(688,959350843268907036),(692,29319919527918515348176916),(710,15436906723),(713,14094443002825301549118),(718,15089733919008555704326),(722,619042261483807790925434208406),(724,65289927250955564112724121),(737,9187478468785342161058),(743,186922681524277),(753,16979533911),(754,38387896242240905932324934),(755,4686036001304657494064),(777,131407076188334),(779,3579060207449779937300),(783,1117018059967111209),(785,572017632325910590),(811,1819630178432172085),(812,1071983720075542734),(815,1031444175731146949),(818,1017933926738911415),(822,262463237929012188375112933380),(827,4612140935322240884789),(840,14362288214),(851,9445881521098660233422),(854,1153061707239112815),(863,3449113),(864,2629913),(865,14647012049144898576388),(869,1751958533391613983),(870,1823994134176776196),(871,1711436586065690677),(874,4686035992509906731039),(875,1035946675980648595),(876,2213848007114865426452),(877,3547445),(878,15033172009),(880,3318025),(881,3318029),(884,572010483822272541),(886,572010485298487313),(887,3252503),(888,56494056015493839417948360825565659140),(889,3318039),(890,8389361709),(894,3514649),(895,3547417),(897,3318043),(898,3136225748696426758169),(901,3547421),(902,3383583),(904,4685909891720205819926),(906,3252517),(908,29319919473868719998050324),(911,136903694672025),(915,270242367599198228),(920,14942340130748496445506),(922,136903627563161),(925,127004800778280),(926,1148557009174143198),(928,69520835582720337681768598),(930,140204444491991),(936,3547457),(937,2662693),(939,262473514794756239832910438404),(941,126458199195721),(942,1697925787183579189),(943,876647),(944,136903627808952),(946,127008962281581),(947,117661570228358),(948,1031448573710205077),(949,138553901154345),(951,29319919473868719998050326),(952,8449622214436684669076),(954,14228070484),(955,14610298737421724516418),(956,1008859098927800343),(959,139104932864215),(960,9445872513899338244253),(964,1148557008301646014),(971,9335169523762027266236),(972,968375087236694163),(980,8449599695888791535749),(981,77682892754121400601854102),(982,9445881522747390787746),(983,1008886589873487968),(984,1585320400450560031),(987,13023838211936069525533),(992,51177427936563469212387987540404125700),(993,1117012568181407864),(995,6896712543703496560642099014475796),(1001,12214853695),(1002,139102583947446),(1003,572010482547023901),(1005,66498779337617298539855896),(1009,12544348967910376710169),(1010,136904298651801),(1011,126458064961609),(1013,963853893275656326),(1015,139654017433791),(1023,31133049917337438513209366),(1047,8523427186985741443222),(1054,9408979025202230313134),(1071,1148557009174143191),(1085,77075810226508334890238102),(1091,69827109027871),(1092,1720444882952806479),(1099,140204444491960),(1111,1261055726500126728),(1125,1867897),(1153,270245118056202276),(1154,178283314408939000453610389508),(1157,102762421323924269040902169),(1161,563003284903239740),(1162,69823657410009289765077124),(1163,3394583752915957219336),(1165,1116972980930379896),(1169,15384967400829514850324),(1200,262470492037476332793191866414),(1211,126034243319974085320417305),(1216,1585320401457348681),(1218,12544348966810663755796),(1226,1751936540138848260),(1229,1031448573777313925),(1234,127008962560166),(1236,1787965337157812228),(1238,3383639),(1239,3416445),(1245,1720444884832018494),(1248,1819512527466643500),(1254,9150553435095270719608),(1255,3383679),(1260,1148557009912430812),(1262,977365239832674376),(1263,977347095474798616),(1265,977347096280104984),(1269,1148557009912299708),(1272,1783483730447679532),(1274,4686035991410394767380),(1275,1148554809278398648),(1278,3416405),(1280,3514721),(1288,38388006850642804537008153),(1294,3514653),(1295,262470492037476332793191841836),(1303,855785096552300691),(1309,977398225181523992),(1311,3416373),(1313,1153058408234655928),(1315,2793781),(1322,1148522920622260386),(1327,3579082728199984545812),(1328,3514709),(1329,140204713124024),(1336,9335052421375286984858),(1345,47833587851287),(1346,1711436586065633340),(1348,1040445326731427912),(1350,7969822190145161576581),(1352,37783433282875301464145940),(1353,1144052860529148088),(1354,21475328041),(1360,15436029993),(1361,1035945576267300947),(1362,1031448570488758405),(1365,21475328017),(1372,3579082725447514095624),(1378,175930249445405),(1380,3137879),(1382,175930383663135),(1384,9150292209824074612856),(1385,15053020599039849799746),(1390,1585320401323122719),(1393,4612235510914415722556),(1395,572010485097603134),(1401,1139536614974398628),(1409,15384967400829044949012),(1413,1711436586065502237),(1416,572017632124321840),(1418,8523415615),(1428,4612172460519632535612),(1429,4685936917165053018153),(1430,436900847075967036),(1434,999917878961954963),(1435,279256165802983444),(1436,193520556802121),(1444,563017030878871612),(1445,563017030878797872),(1448,1490985),(1452,138554371571901),(1464,279249566853939220),(1465,563000536660877337),(1466,9335065929974743187604),(1470,1711436584052219964),(1472,15385147558010427047996),(1473,1585320401255964703),(1475,1261054626988498963),(1477,4612122919273994035229),(1478,1139534415213011077),(1479,136354877866025),(1487,4686035992508430155807),(1489,1720444885033402430),(1490,77078245444448234050519202),(1493,77380587539282836839481501),(1499,262470492295739760873408970758),(1500,12618144951404268347417),(1502,1261048031395127301),(1504,138548934672445),(1506,1134975281656963095),(1509,136347965653055),(1510,1720444885033345118),(1512,1116962534630105183),(1516,2693494877130267500566),(1517,572010484359102495),(1519,7969822190145161552008),(1520,15385147558008749203476),(1521,13023964316573926596628),(1525,1585335794821406800),(1532,37782953658532082238308398),(1533,990910129817288852),(1536,175930249535519),(1537,65289853400915678338285701),(1540,1139547607271456840),(1547,136354743648297),(1548,614085362838499057492575682680),(1550,572024229194088508),(1554,76473265944715673285705885),(1555,67103352950426848959185046),(1558,175926021685293),(1559,122408425186410819356295234),(1560,69825498701896),(1561,1121517267924459668),(1564,1896029188494884872),(1565,1585335794821480533),(1566,1585335794821480477),(1569,3579091732646768836616),(1572,626461136084909589234153734276),(1576,1842030525804879918),(1584,1585320400517718047),(1588,1387207095547764772),(1589,2793593),(1595,972895731106242695),(1596,1148557009912266936),(1597,1540298698834763798),(1600,69521204589670402033369222),(1603,65289927187891973176492167),(1604,37782510954696409709248534),(1605,68727597342768),(1611,129757876101284),(1614,972895731307823254),(1616,131407076384942),(1618,1819524075560099884),(1620,1126026915805282482),(1622,990910679573217413),(1623,1153058408100200601),(1626,314468810091802611547632033836),(1632,8438495061204280295303905735229444),(1633,175930249560117),(1634,65289927187904617560219783),(1635,262470492369558262365773406226),(1638,262473513798478917671705632772),(1639,972895731106570390),(1644,9408879927867479834831),(1645,3579091728799551922196),(1646,843843),(1647,1884227),(1650,136903493345433),(1652,999917878962176135),(1661,1139528917520195737),(1670,139104932864216),(1671,1711436585126035509),(1673,1139532208202645532),(1676,4685968444013859700798),(1677,11806744970122809753660),(1678,15385147560759206117436),(1685,1783483730783207455),(1688,175926021627933),(1692,2693494877130267500564),(1700,1819512527668027438),(1710,1261055726500126740),(1711,2150158270771006118244577152696351),(1719,9371648620262064889941),(1723,8701468188776658409987367395074069),(1728,1720444884831682607),(1732,10773348932546904498180),(1733,762659319474213650280250245124),(1734,1144041314113142950),(1736,1116958684795887703),(1743,9335174024058354057312),(1745,9150598490336890331256),(1746,53332690001992),(1752,1824032070549258244),(1754,1116958684124225559),(1765,193520556802065),(1767,328795759824764945),(1772,21475328045),(1780,1035883995898568791),(1786,139646433288233),(1787,8818399452329718177942),(1789,1950091627557322772),(1792,136354743648329),(1797,1040457420286337199),(1804,125351238369321),(1813,126458870366249),(1819,12987624786576320159824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715733 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a174c4010c7d 0x8cc06742f1867a 0x18e31a80628467 0x7020f3c1e7019d) (w 0x20c207cc0f902ee 0x246a17ec92509ea 0x94a17fc133026e 0x5844a243018b7e)) (q (w 0x1f603e80ce82c3 0x12cc00781330dad 0xc2e2df88f08267 0x2632117c22f019d) (w 0x9d43e042b7856e 0x1d4436d8379033a 0x132c0b987bd0092 0x38c19e863f08ca))) (q (q (w 0xc36007894e82e7 0x27d20ccc5bf0331 0x16fc42943118896 0x7218cc85d0627) (w 0x1fa191c55d0abe 0x156413c407f87b2 0x4a635a812884f3 0x982193c7e30259)) (q (w 0x3c6cf42618912 0xcae007883c8653 0x4b2029c11100a5 0x3c353432d9422) (w 0xcce1e1812c8663 0x4b219cc4b70775 0x181404b40898112 0xee19f803a812f)))) (q (q (q (w 0xa21a3c53b1aed 0x3c066402981d2 0x3a618780ce819b 0x33a153c2a7019d) (w 0x89c0674305860a 0xa9615280ce844f 0x33a042c085019d 0x20406740838106)) (q (w 0x1ee03d80ce8103 0x33a0e3c1c7019d 0x72c06743038606 0x80610080ce8397) (w 0x33a101c203019d 0x82c0674205840a 0x82610480ce8417 0x33a0f4c1e9019d))) (q (q (w 0x81c06741ef83de 0x2fe05f80ce840f 0x33a115c22b019d 0x8c406742298452) (w 0x33e11680ce8463 0x5620f5c21703d5 0x17741754159867e 0x8b62748adc842f)) (q (w 0x136a175c1e70b35 0x3a4324430f823e 0x16ba1a6c4b30693 0x18a43ae434f8412) (w 0x17ac11dc23b0c7e 0x1e64176435183aa 0x37ea1a9c3030106 0x5cc23287bd004e))))) (q (q (q (q (w 0x9e071833d0c7e 0x36606c844f0d99 0xe720b9c4f31a1d 0x7e21abc5ef0bda) (w 0xb421b2c98b067e 0x9dc20742d18aae 0x6dc5c18b710ade 0x6dc21a8d5e836f)) (q (w 0x2e0c37b870d0ade 0x6de0a686ff0f36 0x11541d0811108fd 0x92622a824884ef) (w 0x165c2cd835105d5 0x24d42eb814f0b16 0xe7c12489270bc6 0x182175c5d50a32))) (q (q (w 0x26343f7814b18d2 0x1d9c2ff8015030a 0xcfc47b834f0cb2 0x7540f781e71316) (w 0x165c2cd85d90be6 0x25fc1ec83d50b16 0x14641cf824912aa 0x12d417589331232)) (q (w 0x12d417589330332 0x61610382f280c3 0x14605a80510161 0x2f7c0b7813505d9) (w 0x926541880a816b 0xbdc1ae863701e9 0x8242a2811d05f2 0xbb207ac9cf135a)))) (q (q (q (w 0x4f417c42eb81ee 0x333c3a0434f840e 0x30b21a8c455193a 0x2140b7436b8676) (w 0x5ac66282ea86db 0x2a34175c13902de 0x2bcc0f48c248707 0xac416443858be6)) (q (w 0x16fc4ae42c981ae 0x3c1c5c929070f 0xd421ccc963071f 0x320464e43518272) (w 0x162c0f7899a8737 0xe8e65682388743 0x136205fc0bf0c91 0x18e1f283c100c6))) (q (q (w 0x71205acc030169 0x1922084c109038e 0x11541cd41c7860a 0xd4e10483528737) (w 0x8ba1d2c5bf1251 0x8c210ac233042a 0x9ee17c82f704f6 0xbe41d4c201049d)) (q (w 0xeae43d8a550572 0x1eca0a5c6010295 0x79c0fe4037806e 0x259401b863e875b) (w 0xe3c4b18483098e 0x20dc63580c8806f 0x34c08681051276 0x16b2064c38f12c6)))))) (q (q (q (q (q (w 0x8244d241058412 0x8ec3108c8a821b 0x258c24184c712ca 0xc0c119423b871e) (w 0x1fc4042829111da 0x1b7411d81d50546 0x189c08e8372810b 0x9441a083ab0c9a)) (q (w 0x21640108ccc8683 0x257c09a81310f5e 0x1aac65086a8826b 0xbe411f86330412) (w 0xd0409a83ab05ea 0xddc1ae88ed0606 0x26b436e823b010a 0x1ed43d98751135e))) (q (q (w 0x259c445863f0f7a 0x131c35e8965006e 0xde1c7848312c6 0x79c0d781fd11d9) (w 0x175c4ad80370192 0x258c2e4838f12c6 0x9ec1174037871e 0xbcc131822a810b)) (q (w 0x13f41b189608193 0x151c15781130e4e 0xb9c075815b0a9a 0x4d619f8125062a) (w 0x1eb428f850f0039 0x17d40f4859882b7 0x1f404182ec83fb 0x19b436686568477)))) (q (q (q (w 0x81c09e817a84f7 0xdc4a5413d8396 0x51e0a383d282f7 0x1acc1c4878104f1) (w 0x6bc0b142798cb6 0x24c04f801c82c7 0x72028c0510166 0x14602884430882)) (q (w 0x27e14d806f0cd9 0x27c2173c43518c1 0x48c3618905052a 0x1042e78029170e) (w 0x78a14ac0eb06c2 0x96c2c8839d0ea6 0x954166892309fa 0x1ed419f8b730076))) (q (q (w 0x18fc07587bd0db6 0x26bc5be83ea84ab 0xa3a12dc4f313fa 0x18fc17487b50722) (w 0x5ee0bd8810851f 0x4e418183530109 0xba62c581cf0412 0x68c0ed41c38386)) (q (w 0x22c2c581fd080a 0x24d20d1c209134a 0x68c0e185d504aa 0x68e0f9814f002e) (w 0x12c409c8303184d 0x1a440d188ca8387 0x19f40e241a38866 0xffc5ac81c484ab))))) (q (q (q (q (w 0x79c2cc859b0ed2 0x4446541c58b16 0x68e0d1814f03e6 0x56a0d9c1e50365) (w 0x1dd20adc5590d66 0x15640e141a38346 0x15c02f808483cb 0x8242c589a505c2)) (q (w 0xdbc6fb8ba480af 0x184c177405f847e 0x17c17c82f50d5e 0x68a042c63300bf) (w 0x13840ad41a38bae 0xd7c16d42e190be 0x1ec04082ec85b7 0xbbe600814680f7))) (q (q (w 0xbce256830306a1 0xbd213dc11f04f5 0x8da042c017010a 0x17cc1a54237950a) (w 0x32a40f68a71003a 0x7b62c5865b0152 0xbec1e082bb05d9 0xc5610483fd094e)) (q (w 0xbb435182bb0b49 0xff418a81cf0b5a 0x82446583a10b16 0x68c0a7845503e6) (w 0x44608887a88683 0xbe21a0c5d70681 0x197c5fd434b8412 0x166c0f481da86a3)))) (q (q (q (w 0x232c045858b0cbe 0xbb21b7c0170346 0x20da1b9c3fd145e 0xcfc19e896519f6) (w 0x53c1b788e686ef 0x68c2ae855f08aa 0xd062eb85d50682 0xb221b7cd6f1291)) (q (w 0x7fc38a84db1b12 0x1ac014853f0a6a 0xc0c09c816683ff 0xb2609f885282cf) (w 0xe2641987d710a9 0x1e5c02f85f906d1 0x196c17c82090656 0x17e00b83ab047e))) (q (q (w 0x8fe18283031035 0x6da053c2af014d 0x27c42a08c43061e 0x13c42738297028e) (w 0x280412641b78876 0x9363a5874f0d7e 0x9341be836b036d 0xeac1aa805e836f)) (q (w 0x17e1548495002e 0x6de07580a7036d 0xbe412882b90751 0x3c42e424d85ea) (w 0x21c02f8c788553 0x5c4998937060a 0x1afc014815280bf 0x1d2c3618a3f13fa))))))) (q (q (q (q (q (q (w 0x51c32b8b710e92 0x3ac05387310eee 0x64c0ee82ca8573 0x48c3618a3f04b2) (w 0x31441bf87270e92 0x1cc43bb8147143e 0x64e075843515a6 0x34645888435028d)) (q (w 0x1ce053841f00e6 0xd82017c02f0ead 0x346212cc7510db6 0xc3e29f84310c0e) (w 0xba195c6330d0d 0x28fc49182cd03be 0x4bc35f8180805f 0xde408982b10e96))) (q (q (w 0x199400e4181966e 0x7f40458385049e 0x23dc00b858b065e 0x66470084e5131a) (w 0x2f4415b43559266 0x16b42ff8bcb0d16 0x1a2c35d8bab040a 0x162c2b284e506aa)) (q (w 0x5c49981991c02 0xcbc0bf801c856f 0xe1412786bb06d2 0x5c2c581fd1756) (w 0xd562df897c82ff 0x3c1b0c30b11cd 0x17e1aa805e86d7 0x27f435f81ff02a5)))) (q (q (q (w 0x6043a4874b147e 0x6dc03986ef0066 0x28c27884e70122 0x2172048c0eb0876) (w 0x244440a809106ce 0x1ca048c4830b7e 0x23f427884e71862 0x24440580eb162a)) (q (w 0x1cd40518a6300be 0x1594241836b060a 0x17e27282b7001e 0xd440be849314e1) (w 0xf0407f82ed08f6 0x5fc10285af077a 0x38040cc83a10b16 0x13944a284551266))) (q (q (w 0x2492039c05f0aca 0x5f612980918b7e 0x5fe40a85bf1015 0x5f43b0830506c1) (w 0x17e02f8073001e 0x532039c0ef1319 0x1bfc12c8d310cda 0x218c3cd806f0ea2)) (q (w 0x25fc298856f1886 0xf820bec0e31232 0xac415784db028e 0xd7c0a341818eee) (w 0x69a0dbc1130e4e 0x1a7c31d832505e6 0xffc18d858d0f2e 0xbb43e1865f07ca))))) (q (q (q (q (w 0x3ec1fb84a1199e 0x11ec656865b05fe 0x6320d3c45508f2 0x53407086e30172) (w 0x1bfc3858259046a 0x1e6c035806f0ea2 0x38c6e7856f1886 0x7b205cc43b067a)) (q (w 0x11540be832f00b2 0x1cc00b858b0876 0x664700858b03fa 0x20fc2418a3b1266) (w 0x3ec1f282ec80b3 0x10ec0be407388aa 0x206c11c89151266 0x32b423d826900e6))) (q (q (w 0x13d44a2845500b2 0x5c02f84e5107e 0x83c2fc822280b3 0x21c4f586b10646) (w 0x5f600b800f13b2 0x13d441d85bf05f9 0xe241b7418d801e 0x1640c684e502fa)) (q (w 0x45c1cd418d80be 0x32b41a681178472 0x63422a84ab1866 0x139402f8059001e) (w 0x206c08387da80b3 0x1b620c6c48300bf 0x44a0f6cb370cda 0x50436140ad815a)))) (q (q (q (w 0x1ec43bb80ad023e 0x1d2c3a786bf1402 0x218a056c33f1986 0x11540c6411f87e6) (w 0x14c435681968283 0xb9c2b78bf9028e 0xb406b8db0831b 0xb14163827705da)) (q (w 0x14a016c2ad0576 0xb417d89cd092a 0xb648c83690aba 0xb4c18a82770f85) (w 0x10241348209005a 0xdfc14d81471382 0x6343cd87510db6 0xd741b1835f11ee))) (q (q (w 0x25fc00280ad131a 0x10ec22a833f1232 0x218c4a289330282 0x13dc274883f0d7a) (w 0x13944c584f309f6 0x290a016c0590aca 0x14e18283fd0f56 0x57c2af865f015e)) (q (w 0x3c24c84ab001e 0x170c2558455195a 0x3fc63b8017008e 0x2be22a84ab1866) (w 0x3c05783f30631 0x14c103839a815f 0x14421882b07fa 0x2bc255800f1042)))))) (q (q (q (q (q (w 0x170c2558455195a 0x139427d8017067e 0xc02029c00f0496 0x14c279892509e6) (w 0x3c1258059005a 0x3292016c059005a 0x14e00b835d049a 0x1bfc3b7806d0cd9)) (q (w 0x287c3cd84310a82 0x2b41af836305b6 0x474156887a80b3 0xa640eb8bd91206) (w 0xcfc47b805904a2 0x5140f5891912fe 0x263202cc863002e 0x17c4998059023e))) (q (q (w 0x251441f84550906 0x157c32f8e1880b3 0x336c496893702be 0x14c4255800f07e6) (w 0x17c66d885280bf 0x11c619853101a6 0x16416780170b86 0x13cc27d84f709d2)) (q (w 0x205202fc4e5005a 0x20e2036c83b020e 0x207a056c813020e 0x15843fd40af86b2) (w 0xe7c19180af07e6 0x30cc03685bb015a 0x5c00785c3008e 0x2b40b082de815b)))) (q (q (q (w 0x13dc274805900be 0x139433484f309f6 0x10ec5ed4059805a 0x1764016405f853e) (w 0x1f5c42e40ad9266 0x33ec0be897d015f 0x34c38c881500da 0x3c2e18c330a62)) (q (w 0xc8a083c0170876 0x196c04386b10f02 0xc1c1c1411f802e 0x17c42e41618966) (w 0x25a408f897d031b 0x94c27a883b0ba6 0xb4272892d020e 0x2b4007805912f6))) (q (q (w 0x1642e0802c80b3 0x16609c8160805b 0xae41b1835f0325 0x32b408b40ad886a) (w 0x3c22a84ab1866 0x26604c895c820f 0x23b208bc00f0b82 0x34343b0811f860a)) (q (w 0x1dfc49d41618956 0xb408b81610327 0xcfc1e4885a822f 0xf2442e41618a62) (w 0x14c419f81610182 0x154c2ac865f0932 0x30cc06983990aae 0x10c00785c3008e))))) (q (q (q (q (w 0x30c42a40c1802e 0xcc20cbc33f02c3 0x15642c2825f018e 0x2524063c6b50252) (w 0x94c49d84af032e 0x306021800f0182 0x302004c6b50011 0x30601684e5022e)) (q (w 0x26208bc6c11599 0x4a6016800f074a 0x4a200ec5f30039 0x3c71541298efe) (w 0xab401081ec832f 0xd3c17a837304a2 0x5c24a869f0756 0x8cc209837883d7))) (q (q (w 0x21415381e906ba 0x8ca042c0170756 0x1c9c04081ef0522 0x7ac042811d07fa) (w 0x19244948dcf0fe2 0x23b44ad83050c8a 0x216406185b512ce 0xcfc4088211032e)) (q (w 0x257c06081290086 0x3c016895d1212 0x20439a88ec8103 0x273c10b4081805a) (w 0x21605387470be2 0xa7c1b38acd006a 0x244440a885d01d6 0x7ae327800f0b82)))) (q (q (q (w 0x25f20f6c7451be9 0x3c0f581ed0e8a 0x4a402184fd09d6 0x7ae04080c1005a) (w 0x23c419f87d30765 0x7b60dd8059001e 0x7b447d84af0011 0x13940f581bb00b2)) (q (w 0x20401681290086 0x192418280c48013 0x2141424059867e 0x21740758367006a) (w 0x193c02c8911102a 0x166257833f001e 0x216257800f018d 0x16404281c711f5))) (q (q (w 0x40c1764059895e 0x8ec0b78171026e 0x1640dd80e90266 0x13f404084af0012) (w 0x304094804309d6 0x64a004c02d09ca 0x252202cc043020e 0x24ec19f808502c2)) (q (w 0x166083805904a6 0xf242a88181166d 0x24a442c808186ce 0xcf4021817d12ce) (w 0x204427684ff0a02 0x13944af8909106e 0x343402140c18426 0x2082062c0c1095e)))))))) (q (q (q (q (q (q (q (w 0x3c41d833f0186 0x31428088430a02 0x16427280c1010a 0x166004802d09ca) (w 0x21644b383671655 0x16ec4ad839f0646 0x14c41bb800f12ba 0x1160748044810b)) (q (w 0x24ec2e18047010a 0x197c4b44085802e 0x11c2e685570aa6 0x3c2e0893f0b86) (w 0x321a023c017010a 0x3ec176857b0476 0x170c6198cad195e 0x5c07484b308aa))) (q (q (w 0x3161ba88e88183 0x11e04280470182 0x20ec28083290085 0x11c1a6800f0b82) (w 0xb4272800900b2 0x30741f782b28013 0x25fc4318367006a 0x11e327833f1232)) (q (w 0x2e3420a803111ed 0x258c4a284a908aa 0x11ea02cc02d0012 0x2164c6850b01fe) (w 0x2449980590331 0xb40c3804680b3 0x21400480591316 0x13944a284550952)))) (q (q (q (w 0x11e004802d12c6 0x1663a586bf04cd 0x2160758863159a 0x24023829f1036) (w 0x55424e882e8183 0x17cc2c5832b1b1a 0x107c19a8e010412 0x1394298855705a2)) (q (w 0x1a2c075802d12c6 0x2447b893306ce 0x7bc55280ce818f 0x73c6c682ed1c16) (w 0x3804067c2090b16 0x4a631389ba820f 0x2ac028808f05d9 0x9a2028c07b037a))) (q (q (w 0xa9c04a408f8012 0xb0c02880cf054a 0x14600b87c3077a 0x1fc140800d0235) (w 0x3604983d500f6 0xbec113828b0161 0x4ec15d87990502 0xf54049800d002a)) (q (w 0x6f41048da300a2 0x197422f8106801b 0x23dc06389330d16 0x206c060808f10c6) (w 0x56004804709ca 0x1fd41518117057d 0x31c47b8015001a 0x304499808f10c6))))) (q (q (q (q (w 0x118c016896309ca 0x1a2c004881b008e 0x25c4e78ba2801b 0xd414280a70e8e) (w 0xcfc275886306ce 0x3ac48c800d1316 0x36004881b008e 0x5c2418279182d)) (q (w 0xcfc02c8a94802b 0x5607580151316 0x9e401ace011265 0x258c006898d0906) (w 0x14600b8009005a 0xdfc0a6809f02a5 0x1663a486f906f2 0x265436581230225))) (q (q (w 0xe5c15881e30e26 0x90c16382cd0be2 0x172c02c8a3f0076 0x3ac48c897f1266) (w 0x1444c5833f1036 0x344c68863002a 0xb44b1881b008e 0x24295400d8012)) (q (w 0x51411f82ea802b 0x51411f8139151a 0x12c40dd801511ee 0xb40048963001a) (w 0x14c42ac81f8801b 0x20fc40d80e3067a 0x1d2c08e8c38802b 0xcf443182850942)))) (q (q (q (w 0x258c00a881b01c6 0x14044a28455005a 0x11e004800d107e 0x38c19e8d391265) (w 0xa7c006883f1036 0x5c1b840518012 0x1fe1d1847a80f7 0x25e40ef80cf12dd)) (q (w 0x18a46c089bb143e 0x251427f87050082 0x273c51f8b35048a 0x1d2447b84c50aa2) (w 0xd9c14283c90e8e 0xcf448c897f10c6 0x5441f881b01c6 0x1440168963001a))) (q (q (w 0x136a028c0090d16 0x24cc3bb8b370562 0xd94431855106ce 0x262c2778503008e) (w 0xcf448c897f00a2 0x3441f881b01c6 0x218a023c0090d16 0x24cc27684ff0102)) (q (w 0x25fc02384a9128a 0x206c071833d1232 0xb44b1800d107e 0x1fc0e840478012) (w 0x14044a284550952 0x11c4c6807b1316 0xb44b184e5002a 0x11e004800d107e)))))) (q (q (q (q (q (w 0xbc2028c1bf06d9 0x1fe43183670a62 0x34c07884c91289 0xce41f282688103) (w 0x23e258894508aa 0x25e40eb82090385 0x36044dd82cd1382 0x15444e78a3f0e62)) (q (w 0x29c3a387490c52 0xd9c6988b37083e 0x23dc48c897f10c6 0x23c27684ff067a) (w 0x3441f808100fe 0xb40048963008e 0x1a4c20c806880ff 0x1c344e781b5009a))) (q (q (w 0x36c07681890e8e 0x218c1b3841f1a62 0x51419e897f0a62 0x1fc4c58503008e) (w 0x136004800d107e 0x134034c4df11ed 0x262c2808945008e 0x24006883f00fe)) (q (w 0x1fe00b82bc809b 0x24cc17f810b1c01 0x262c280894503a2 0x12c4026898d00fe) (w 0x258c006883f008e 0x26272802d0012 0x364bd84f3127d 0xb62a9855701b9)))) (q (q (q (w 0x115425481111831 0x1f41058062808f 0x1360818ad105fe 0x124037827b10c5) (w 0x1bfc212825902a6 0x10ec59c879b0ea2 0x25fc48c89631266 0x48c43140638012)) (q (w 0x376203fc06b02a2 0x218c1b18d2b1a92 0x1fc36689a90cae 0x1bfc03180e701ae) (w 0x24cc59c879b0ea2 0x244bf891912c6 0xd6c617856a80c7 0x1bfc3a7879b046a))) (q (q (w 0x1e446e5407f8dfa 0xc05d807913fa 0x12437086f3025e 0x27f401486f08103) (w 0x20411a8749147e 0x1fc0a982190092 0xd9c0c5402981d6 0xa607580290093)) (q (w 0xd6c2b88b830159 0x86414a815280ff 0x1d4437f86db13fa 0x1fe03f879b0f22) (w 0x32d2031c0631035 0x6741bc856b0a0e 0x1bfc51f874f0f36 0x20619e86f90dfa))))) (q (q (q (q (w 0x72024c04910c5 0x5c127401d877a 0x24e00b81f4811f 0x88204ac0171229) (w 0x5c1314097802e 0x29e00b81da813f 0x9e2043c017010d 0x5c06440ab802e)) (q (w 0x2c600b83aa815b 0xb8205dc01702b5 0x8e412e4017802e 0x362060c4c9171a) (w 0xa6c14b87c1148e 0x9b43a4823506fe 0x15fc15380b2818f 0x5c21684050842))) (q (q (w 0x1cf43c480bb00f6 0x31c0d6898d0ab2 0x474032806b00de 0x9b437c814d02a6) (w 0x2447b80c1128a 0x24cc031891912fe 0x20fc19e881b01c6 0x1bc0a48320802f)) (q (w 0x2a4401c808d0006 0x1b8c381871500ea 0xa5c18f89c113e2 0x6441848ac506f2) (w 0x1bf450e8749031e 0x262c0528be10dea 0x25fc004858f002e 0xcf440d80e31266)))) (q (q (q (w 0x542504003907e 0x11542548b8d048e 0x31a00bc063128a 0xe5448b806b00de) (w 0x24644bf8009002e 0xcf440d80e31266 0x87a032c96f107e 0x245c3a486db00d6)) (q (w 0x242c1ca89770ef6 0x26343c4801706ba 0x24644bf800900ca 0x206c071893300c6) (w 0x5e4b7883f067a 0x784431806b0291 0x1f4414b818f0db6 0x2d2c37e8a1d1692))) (q (q (w 0x17b405280391a1e 0xc4b780171316 0x2441f80e3067a 0x24cc40d891912fe) (w 0xb467480fe8007 0x251422a84a90992 0x218a00bc0630a42 0x25fc004826d00b2)) (q (w 0xe640d80eb1232 0x27f44e7812908d1 0x2c0a032c6f90dee 0x1d242a48551176e) (w 0x1c5c11a84cd03c6 0x2e1c035806f0d9a 0x1d619d80eb02a6 0x112415d85930c75))))))) (q (q (q (q (q (q (w 0x11a4067858b0412 0x1944fe89cf12f2 0xd9c03a86f90dee 0x1a2c47b803910c6) (w 0x163c48c897f0012 0xc00b881b01d6 0x120c05540399266 0x19401c898c80cb)) (q (w 0x24cc700800300c6 0x1d65b989448073 0x1474016804711ed 0x1d4700802d80c6) (w 0x2400180391316 0x1be2001c9331036 0xe64a2826704da 0x8e400a8095171d))) (q (q (w 0x18c25484c9171a 0x54132898a802b 0x20fc071833d0072 0x5640d80030012) (w 0x19400b80851319 0xa7c03180151036 0xc499861f0006 0x1d4016896e802f)) (q (w 0xc40d80090b9a 0xe00b898b002a 0xe6c0af850905fd 0x120c0a28a3b08aa) (w 0xbfc03983fa802b 0x28ec22a80150742 0x251200ac483028a 0x120c51d85710f6e)))) (q (q (q (w 0x5e00181450012 0x2a2016c7b70ae1 0x251422a81a719b2 0x5470040398006) (w 0x251401c845507ca 0x3bc4c68017005a 0x20fc19e80030012 0x9a44b189330876)) (q (w 0x15b42988068802b 0xb43a789451402 0x10ec00a829f06fe 0xcf400180091266) (w 0x8a200ac963107e 0x26c1e0816d039a 0xbe417b85a90476 0x82402881e50f32))) (q (q (w 0x9a447b81390606 0x5400bc0030962 0x150c15a40158a56 0x5ac07b823a805b) (w 0x66c50f403982de 0xc3c31387910c12 0x15ac050833b066e 0x141b383d715ce)) (q (w 0x26944b740058a86 0x1fd42a186ec808f 0x23da028c1b910c6 0xc031c07d06a6) (w 0x34c024406584d2 0x1262568945131a 0x124034c16711ed 0x24001801500a2))))) (q (q (q (q (w 0x1264b1898d00ca 0x144032804d02d1 0x54001898d0092 0x11a024c96304d2) (w 0xf041058a5f072a 0x258c21d80d315a2 0x392023c4ad128a 0x2400a80030372)) (q (w 0xd741a588f6809b 0x9a40018165009a 0x9a40238068809b 0x258c0268003002a) (w 0x9a403180091266 0x112425140478006 0x1360698ad108d2 0x5b2028c30311ed))) (q (q (w 0x27f4026805100c6 0xc00485710f22 0x502026c269002a 0x251422a8cd904ae) (w 0x9a400a8003028a 0x10ec0248047009a 0x23da00ac9631266 0x14ac00180150272)) (q (w 0x2222001c52b002e 0x5fc23487c70066 0x1bfc4fe89cf0146 0x1e6c3c8878f0ea2) (w 0x337c52f85710726 0xb442a40158876 0x2449f89250876 0x5e00184ab001e)))) (q (q (q (w 0x1fea00ac0eb0029 0x5440b8815000a 0x16007848319be 0x202c47e892f0051) (w 0x2400b8483000a 0x12bc007838b0006 0xc00784990006 0x565b98964800b)) (q (w 0x16001827d0009 0x1d4412c827b10a9 0x2ae43cd806b00de 0x25044808b39084a) (w 0x12ac00480190876 0x3c3f340178006 0xc255801701d6 0x6600783cc802f))) (q (q (w 0x214a00bc0170006 0x24bc47e800900fe 0xc255892501d6 0x191200bc0171016) (w 0x5425786b1023e 0x2400b88111276 0x1400184af0956 0x16001800f087e)) (q (w 0x3c32483050615 0x25a2004c003000a 0x2200ac5bf0b96 0x239a004c00304fa) (w 0x140018017838e 0xc1447340058012 0x3c21f80048013 0x2bc41d40058006)))))) (q (q (q (q (q (w 0x141a680028053 0xb6261892c800b 0xe001827d0009 0x161db854b0bc9) (w 0x153c5dc8ac91799 0x8c13440338896 0xc4aa898b008f 0xbc0ee8cc08093)) (q (w 0x51c15885e7194a 0x52c02082c7059a 0x1cc422580eb067e 0x10f4431402f87a6) (w 0xc4aa898d067e 0x1843b840498092 0xf4c2ce8142809b 0x36d4028c3b50762))) (q (q (w 0x25fc48c84e91b22 0xcfc489800312aa 0x25bc0ea876480c3 0x18433b838d1652) (w 0x262c19f89330876 0x206c00189550046 0x5640a6402392f2 0x18e19e831c80c3)) (q (w 0x2552011c0bd0045 0xea023c003008e 0xcfc02c81b70bde 0x1662c581048077) (w 0x29a032c0770195 0x182c066801303d2 0x15c02c89a50116 0x3804104858b009a)))) (q (q (q (w 0x153401d801381a6 0x8c4b180490a8e 0x19448c897f11ee 0x262c19f893310c6) (w 0xc4aa881b008e 0xec00981428077 0x1244aa886300ca 0x8c4b180031036)) (q (w 0x11c4c5833f11ee 0x25546da893312f2 0x4e05e80031036 0x2514096813510c5) (w 0x25544bf89190026 0x19ba009c81b0006 0x1e3c4d789ad18f6 0x3d2011c9810f22))) (q (q (w 0x1e3c71b403b8606 0x25e421d853b0076 0xee49989550b7e 0x24cc4c6805f10c5) (w 0x23dc4c680130076 0x15c700403b8006 0xc0c023c9330332 0xc01d801311ee)) (q (w 0x1d541ab403b8a56 0x26bc5c0899502e6 0x1e4406f80f30256 0x13cc61d83331912) (w 0xb52024c12d067e 0xc4aa803b00ba 0xc4998303008e 0x2632026c01311ee))))) (q (q (q (q (w 0x1344c58b9f008e 0x2d40df87f50546 0xc25b830312aa 0x2514431883f067a) (w 0xec4b188f70026 0x9040c1847a809b 0x262c5cf898d0162 0xaec16b8b7501a2)) (q (w 0x8ec07d84590262 0x255441f833d009a 0x218c25b83030006 0xec4b188f7128a) (w 0x4c411d404d8026 0x1340dd8039016a 0xec4b18945096e 0xe600988f70606))) (q (q (w 0xb544b783af0219 0x263443182d90daa 0x4b419f844b11ee 0xe4023800312aa) (w 0x23dc18180031266 0x4e49985d90026 0x20ec01cc5bf1061 0x2cb407080528077)) (q (w 0x2e418284f90102 0x3c488897501aa 0x48408e85bf067a 0xf3429d8063024e) (w 0x16fc0144047801e 0x11c4784029801e 0xc141800f0b7e 0x4c007803b0026)))) (q (q (q (w 0x4c007803b0dd2 0x11e009800f0932 0x11e023838f0025 0x3c1aa80290025) (w 0x1ba449b40298026 0x4c007803b0052 0xc023828d006e 0x38c30b885c8053)) (q (w 0xc141800f044a 0xde21d85bf0026 0x3c01dc5bf1075 0xde01b8013008f) (w 0x20c46d2824900c5 0xc14180371016 0x3a465740378026 0x21c19882e50bb2))) (q (q (w 0x352026c65b0d62 0x3a402680538a62 0x1ac43ea82ab195e 0xa401b80130006) (w 0x1761f68374809b 0x1ac40278037009a 0x4c00182830052 0x1ac401b805d11ce)) (q (w 0xc141804f0052 0xde009838f0026 0x19c1a284fb17c5 0xc146404d8876) (w 0x4c007830a809f 0x3c001875a80bb 0x38c026405f8026 0x16fc007881512f6))))))))) (q (q (q (q (q (q (q (w 0x312026c0370026 0x13421d815d19ca 0xec009805d00be 0xa1a01dc013001e) (w 0x6943a487910fa2 0x1a2c299853904e2 0x38c27d892f11fa 0x644015800a809b)) (q (w 0x1b6c38587010596 0x484093812502f2 0xa743cd86290ca6 0x30f40ca83a71912) (w 0x23f440580e3009a 0x13ec1a28003124e 0x27742e083488017 0x4c007892d1716))) (q (q (w 0x24d4418800b1b4a 0xa4001803b124e 0x1de43ff400b806e 0x252c41b800f12ba) (w 0x4c001817b1252 0xc475400b8016 0xc0d487fe8053 0x3c01488f111ce)) (q (w 0x12d40e340298026 0x16fc007893f0057 0x38c19e801f0582 0x249200fc04f0026) (w 0xae19e832d0056 0xc140158897126d 0x10fc009801f009e 0x2c0148013001e)))) (q (q (q (w 0xa602e88e6803f 0x4c00787e51029 0x278c38f402b8b7e 0x1594009802b1016) (w 0x25f421e885c8057 0xee13e8012806f 0x7c005802b0051 0x24fc044897c8017)) (q (w 0x4c0238830803f 0x2ef4366400b8016 0x1bfc4d6823508a6 0x15bc3cd878f0ea2) (w 0xa621d853b076a 0x25f4531830511e1 0x3c4ba89110052 0x2172015c00f125a))) (q (q (w 0x24b408e843b0e22 0x31e411d897d02da 0x1b407484b9082a 0x25744bd802b102a) (w 0x188a015c187001e 0x16fc29d8601162a 0xaa023c02b074a 0x2c00182830b7e)) (q (w 0x176473804d8026 0x174182804d1811 0x2c0018283008e 0x9bc01540478026) (w 0x24d400580030506 0x2f1400980470086 0x11c00980030506 0x4c022880a8087))))) (q (q (q (q (w 0xa0c01585bf0086 0xae00180130016 0x27ac043833500a5 0x25d4488802912fa) (w 0x149c007892d001e 0xc141800b0b82 0x1daa014c02b0026 0xac0148013001e)) (q (w 0xa40cb80128053 0x3c0c640298056 0x190c358897d125a 0x4c00788150972) (w 0xac2e0800302f6 0x3c015876b0052 0x16fc13040298026 0x4b44a38925001e))) (q (q (w 0xa400180130506 0xa40e481d28053 0x24404c402b8026 0x74c005800f0aca) (w 0xa0c096802b0052 0x4a005c0030026 0xa6027853d0552 0x13c014853d0625)) (q (w 0x144092885c8053 0x3c4888975125a 0x65402d804f0026 0xae005833f0052) (w 0x19a434580091525 0x8f432982368013 0xa4c22982750536 0x26b4661837f0772)))) (q (q (q (w 0x1d4437f86db135e 0x16c3cd87910f1e 0xbbc1bf4043867e 0x18406b803d0e9e) (w 0x15bc21a88530492 0x16fc49780090086 0xa40ca802b19ba 0x514009804f00b6)) (q (w 0xe1c004c00b067e 0x244948013001e 0xd2440540098076 0x118c00c89de8053) (w 0x6600480130972 0x16fc00783491029 0x6400480130052 0xae0078de88033))) (q (q (w 0x4c007843f0031 0xc0e388ea8033 0x27dc01b403d8026 0x12d400788f1060a) (w 0x12d401e85bf067e 0x5c009800b0032 0x5e0098019096a 0x5a00cc0c310ad)) (q (w 0x5e009800f087e 0x34744d68cc70909 0x15a43c8878f016e 0xac144802300e2) (w 0x24fc551892d0876 0x4c0078975001a 0x2c19f80170cd2 0xc004828d02f6)))))) (q (q (q (q (q (w 0x36940248852801b 0x6c400b85bf124a 0xc004828d02f6 0x24449f4003801a) (w 0x2600b8013001e 0x24444ba813510b9 0x4d4426400d801e 0xba00bc8e311e6)) (q (w 0x2dcc27584fd0b7e 0x1d7c225864f000a 0x4d4433400599ba 0x340028305112e) (w 0xae44b89208047 0x14015875f0045 0x240068017060a 0x13c00580030026))) (q (q (w 0x205425d8348800b 0xc00285bf001e 0x278c01440098026 0x159400980050012) (w 0x214a001c03b0006 0x17540014005850a 0x2e15087fa8013 0x55a006c48912f5)) (q (w 0x1b6c2c5810d003a 0x4e3da89fd0f7a 0xc200bc0270005 0x12a422a8b8d082a) (w 0x8e150884c803b 0x9e475834111f5 0xa64bd80991075 0x2494473801d1251)))) (q (q (q (w 0x4fc42e401d9062 0x2447e80170052 0xb22014c0030c7e 0xc31f800911fa) (w 0x31240108d8a8057 0x27c422f82ad0e2a 0x154c22d865d0036 0x4c544827307b2)) (q (w 0x73c6c680eb0082 0x239c39d801d021a 0xd042e488cb0b16 0x344c31f87bd0db6) (w 0xc49480171062 0xa4015893511fa 0xd0449b80a30012 0x2449380090006))) (q (q (w 0x120c01f800c8027 0x4e00180090026 0x1ef43a8833b0009 0xc1a089370c7e) (w 0xfa002c0090026 0xc002800d0012 0x362eb8002800b 0xd0449b4005800a)) (q (w 0x142de80028027 0x4e0098926800b 0xe042a68bf90d9d 0x1e4003804b0916) (w 0xde414b86cb0dbe 0x11340128c8b033e 0x22bc6008d5d024a 0x1ecc4d686db0dfe))))) (q (q (q (q (w 0x2aac3da89af0822 0xc31f87bd0ea2 0x240028853067e 0xcfc4438002800f) (w 0x4c002800910a6 0x340018009000e 0x14004880a800b 0x1e4658002800b)) (q (w 0x53c00282e9124d 0x2600185d5000e 0x24009c1f30005 0x5e18180568013) (w 0x109c1ed8e0b0461 0x82402c810d1b1a 0x4c00b858b0606 0x140048483000e))) (q (q (w 0xe0068003029e 0x58c4074005817e 0x4040e040078006 0x152004c00302ee) (w 0x72c115822f013e 0xbb4006c003040e 0x72c10e8009022a 0x4e00181d903ce)) (q (w 0xc0f980111542 0x454006891a802f 0x79c0e5821d0012 0xc00b88f703b2) (w 0x444bc89330b8e 0x26001801711ee 0x9f4009401786d6 0xa3a004c009002e)))) (q (q (q (w 0x2449289331782 0xbb404182148027 0x68c005881e802f 0x6bc005c81b102e) (w 0x6e00188e30012 0x80c04981b3011d 0x1f4119822f03e2 0x814049401d8006)) (q (w 0x5c0418109045e 0xc07c801d05da 0x6c0f38001003b 0x600185650d76) (w 0x193c21d834315c5 0x4c0a7898d107e 0x8bc1018097086e 0x79c07c801700fa))) (q (q (w 0xc0048669038a 0x662000c01b0002 0x240d18933038a 0x95400e40138006) (w 0x6642c58c970ed2 0x40d189330026 0xc00d81e70012 0x647180090016)) (q (w 0x2e4798023004d 0x429585d70001 0x18fc1a387ba8003 0x23a447988fb062e) (w 0x4471800b0346 0x61b588f70012 0x762005c0090121 0xc04940138006))))))) (q (q (q (q (q (w 0x6e00181f6802f 0x83200ec00303f5 0xc10d40218006 0x4600180108047) (w 0x43a012c00301f9 0xc0f340278006 0xae00181ca8053 0x872017c00301f1)) (q (w 0xc1d640318006 0xe001813c806f 0x1201dc4af0009 0x2552002c009097e) (w 0x68c206403d861a 0xec0f988f6807f 0x65a8800111da 0x4171836b11ed))) (q (q (w 0x1d4468d40018012 0x18fc26587bd023a 0x34c01883350026 0x106000802b006e) (w 0xa4010802f05d9 0xb74010c0010056 0xbb2017c0010006 0xdc009801d004a)) (q (w 0x24fa00ec0010056 0x2400080110b7a 0x71c2df809c804b 0x2449f8025128a) (w 0x9600084830022 0xbe017804104d1 0x80400b80110495 0x4c0158029015a)))) (q (q (q (w 0xdea00bc0010062 0x8b40ba81ab028e 0x23f44188853031e 0x2fac61d8b39086a) (w 0x6843a487910e16 0x106279825b00b6 0x26bc4c286271615 0x1041c5404393fa)) (q (w 0xcd40088025002e 0xac01b80d30062 0xc00e84830146 0xec01740038002) (w 0xe00080110006 0x44004800b127d 0x6401f400b8002 0x4400484330846))) (q (q (w 0xc0008031066a 0x8a200cc0170016 0x1f41038185013e 0xac01480130042) (w 0x218a012c0010062 0x25e400b800b0066 0xc4aa80010022 0xbe00c80251036)) (q (w 0x6c01384050309 0x401580370026 0x6e00c802f131a 0xbd41ae862106f5) (w 0x1d243e786710fd6 0xc9c280804314c2 0x206c00d826b0232 0x2400c8955004a))))) (q (q (q (w 0x34c01883350026 0xc000802b006e 0x12009c00b002e 0xa400680210006) (w 0x1600080130062 0x1c0118311103d 0x2c001803701a6 0xc40068021002e)) (q (w 0x4c00288970052 0xe2003c0010056 0x5e13f848f0112 0x5c01e801f1075) (w 0x740028897000e 0x2c009863d001a 0xa400880090006 0x10fc000802b0062))) (q (w 0x232c000c0010022 0xb2001c001006a 0x54001800f0002 0x8003001e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3922,(R u1 Z3 1),(R u1 Z3 1)⟩,Z967,(R u101 Z1938 101),(R u56 Z2811 56)⟩,⟨⟨Z179,Z3995,Z179,Z179⟩,(R u85 Z1158 85),(R Z2169 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,Z1424,Z2348,Z3446⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4157,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1659,Z2479,Z3719⟩⟩,⟨⟨⟨Z35,(R Z3940 u79 79),Z35,Z35⟩,Z1023,(R u101 Z1987 101),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4013,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1201 56),(R Z2219 u123 123),Z3251⟩,⟨⟨Z516,Z4101,Z516,Z516⟩,(R u21 Z1467 21),Z2371,Z3514⟩,⟨Z720,Z1756,Z2594,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z2046,Z3097⟩,⟨⟨(R u65 Z437 65),Z4031,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R Z2273 u100 100),Z3318⟩,⟨⟨(R Z560 u79 79),Z4118,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1515 32),Z2391,Z3610⟩,⟨(R (R Z826 u79 79) u96 96),Z1811,(R u56 (R u52 Z2654 52) 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z2112,(R u121 Z3143 121)⟩,⟨⟨Z470,Z4049,Z470,Z470⟩,Z1368,(R u101 Z2322 101),Z3357⟩,⟨⟨Z607,Z4136,Z607,Z607⟩,(R u32 Z1557 32),(R Z2430 u79 79),Z3654⟩,⟨Z903,(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3927,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,Z1958,Z2824⟩,⟨⟨(R Z191 u100 100),Z3999,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z499,Z4085,Z499,Z499⟩,Z1434,Z2353,Z3456⟩,⟨⟨Z678,Z4161,Z678,Z678⟩,(R u101 (R u65 Z1692 65) 101),Z2487,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z396,Z4017,Z396,Z396⟩,(R (R Z1230 u96 96) u120 120),Z2250,(R Z3259 u123 123)⟩,⟨⟨Z525,(R Z4105 u100 100),Z525,Z525⟩,(R u85 Z1482 85),Z2375,Z3521⟩,⟨Z736,(R Z1760 u100 100),Z2639,Z3833⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3963 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),Z2064,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3322⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4123,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1532,Z2398,Z3615⟩,⟨(R u21 (R u1 Z847 1) 21),(R u52 Z1821 52),(R u56 (R u52 Z2658 52) 56),Z3874⟩⟩,⟨⟨⟨Z149,Z3981,Z149,Z149⟩,(R u85 Z1108 85),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨Z474,(R Z4054 u27 27),Z474,Z474⟩,Z1375,Z2332,Z3412⟩,⟨⟨Z613,Z4141,Z613,Z613⟩,Z1569,(R (R Z2457 u16 16) u44 44),Z3666⟩,⟨Z922,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),(R Z3902 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u37 Z1969 37),Z2852⟩,⟨⟨Z287,Z4003,Z287,Z287⟩,Z1182,Z2200,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R Z1441 u96 96),Z2359,Z3467⟩,⟨(R Z697 u16 16),Z1712,Z2560,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3949 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u116 116),Z2016,(R u121 Z2940 121)⟩,⟨⟨Z403,(R Z4022 u100 100),Z403,Z403⟩,(R u57 Z1245 57),Z2256,Z3291⟩,⟨⟨Z541,(R Z4109 u100 100),Z541,Z541⟩,(R u85 Z1493 85),Z2382,Z3540⟩,⟨Z743,Z1770,(R (R Z2645 u116 116) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3968 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,Z1317,(R u101 Z2304 101),Z3327⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4127,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1544,Z2402,Z3619⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1840 u44 44),(R u52 Z2662 52),Z3879⟩⟩,⟨⟨⟨Z158,(R Z3985 u27 27),Z158,Z158⟩,Z1128,Z2152,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z478,(R Z4058 u27 27),Z478,Z478⟩,Z1384,Z2340,Z3427⟩,⟨⟨Z617,Z4146,Z617,Z617⟩,(R (R Z1600 u79 79) u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3680⟩,⟨Z927,(R u37 Z1915 37),(R u56 Z2768 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,(R u37 Z1974 37),(R u56 Z2863 56)⟩,⟨⟨(R Z298 u69 69),Z4007,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1193 32),Z2207,Z3241⟩,⟨⟨Z507,Z4097,Z507,Z507⟩,(R Z1446 u96 96),Z2366,Z3505⟩,⟨Z709,Z1729,(R (R Z2589 u116 116) u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3953,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1049 21),(R u56 Z2025 56),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z417 1),Z4026,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1274 121),Z2265,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,(R u32 Z1504 32),Z2387,Z3569⟩,⟨Z814,Z1785,(R u52 Z2650 52),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3972 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u121 Z2100 121),Z3129⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,(R Z1337 u122 122),(R u101 Z2313 101),Z3337⟩,⟨⟨Z598,Z4132,Z598,Z598⟩,(R Z1548 u96 96),Z2414,Z3639⟩,⟨Z897,(R u101 Z1891 101),(R u56 (R u52 Z2666 52) 56),Z3883⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,(R u21 Z1133 21),(R Z2164 u122 122),Z3193⟩,⟨⟨Z488,(R Z4063 u27 27),Z488,Z488⟩,(R Z1392 u123 123),Z2344,Z3433⟩,⟨⟨(R Z644 u5 5),Z4151,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2470,Z3713⟩,⟨Z932,(R u101 Z1934 101),Z2799,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3923,(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,(R u101 Z1939 101),(R u56 Z2814 56)⟩,⟨⟨Z181,Z3996,Z181,Z181⟩,(R u85 Z1159 85),Z2170,(R Z3206 u122 122)⟩,⟨⟨Z496,Z4082,Z496,Z496⟩,Z1428,Z2349,Z3447⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4158,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2480,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1026,(R u101 Z1988 101),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z363,Z4014,Z363,Z363⟩,(R u56 (R u32 Z1202 32) 56),(R Z2220 u123 123),Z3252⟩,⟨⟨Z517,Z4102,Z517,Z517⟩,(R u85 Z1475 85),Z2372,Z3515⟩,⟨Z721,Z1757,(R u52 Z2604 52),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),Z2052,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1294,(R Z2274 u100 100),Z3319⟩,⟨⟨(R Z564 u79 79),Z4119,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u32 Z1516 32),Z2392,Z3612⟩,⟨Z830,(R Z1813 u100 100),(R u52 Z2655 52),Z3868⟩⟩,⟨⟨⟨Z139,(R Z3978 u79 79),Z139,Z139⟩,(R u85 Z1104 85),Z2117,(R u121 Z3144 121)⟩,⟨⟨Z471,(R Z4051 u27 27),Z471,Z471⟩,Z1369,Z2325,Z3378⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,(R u32 Z1561 32),(R Z2432 u79 79),Z3661⟩,⟨Z906,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3928 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u37 Z1959 37),Z2849⟩,⟨⟨Z247,Z4000,Z247,Z247⟩,(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z500,Z4086,Z500,Z500⟩,Z1435,Z2354,Z3458⟩,⟨⟨Z681,Z4165,Z681,Z681⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3747⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3945 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u116 116),(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨Z400,(R Z4018 u27 27),Z400,Z400⟩,(R (R Z1232 u96 96) u120 120),Z2252,(R Z3260 u123 123)⟩,⟨⟨Z530,(R Z4106 u100 100),Z530,Z530⟩,(R u85 Z1484 85),Z2376,Z3522⟩,⟨Z740,(R Z1761 u100 100),(R (R Z2641 u116 116) u123 123),Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3964 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u57 Z2067 57),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u65 Z447 65),Z4037,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1313 u58 58),(R u37 Z2285 37),Z3323⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4124,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1533,Z2399,Z3616⟩,⟨(R u21 (R u1 Z849 1) 21),Z1822,(R u56 (R u52 Z2659 52) 56),Z3875⟩⟩,⟨⟨⟨Z150,Z3982,Z150,Z150⟩,(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z475,(R Z4055 u27 27),Z475,Z475⟩,Z1378,Z2335,Z3422⟩,⟨⟨Z614,Z4142,Z614,Z614⟩,(R Z1579 u27 27),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3668⟩,⟨Z923,(R u37 Z1908 37),Z2753,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u37 Z1970 37),(R Z2855 u120 120)⟩,⟨⟨Z288,Z4004,Z288,Z288⟩,(R u32 Z1187 32),Z2201,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,(R Z1442 u96 96),Z2361,Z3488⟩,⟨Z698,Z1723,(R Z2566 u58 58),Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u116 116),(R u56 Z2017 56),(R u121 Z2941 121)⟩,⟨⟨Z404,Z4023,Z404,Z404⟩,(R u121 Z1265 121),Z2259,Z3293⟩,⟨⟨Z542,(R Z4111 u100 100),Z542,Z542⟩,Z1496,Z2383,Z3563⟩,⟨(R Z747 u16 16),Z1773,(R Z2646 u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3969 u79 79) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,Z1325,(R u101 Z2307 101),Z3328⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4128,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1545,Z2409,Z3620⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u52 Z2663 52),Z3880⟩⟩,⟨⟨⟨Z159,(R Z3986 u27 27),Z159,Z159⟩,Z1129,Z2154,Z3186⟩,⟨⟨Z479,(R Z4059 u27 27),Z479,Z479⟩,(R Z1389 u123 123),Z2341,Z3428⟩,⟨⟨Z619,Z4147,Z619,Z619⟩,(R (R Z1603 u79 79) u96 96),Z2462,Z3707⟩,⟨Z928,Z1931,Z2796,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),Z1983,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z300,Z4008,Z300,Z300⟩,(R u56 (R u32 Z1197 32) 56),Z2211,Z3245⟩,⟨⟨Z509,Z4098,Z509,Z509⟩,Z1447,Z2367,Z3506⟩,⟨Z717,Z1732,(R (R Z2591 u116 116) u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1053 21),(R u56 Z2028 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z421 1),Z4027,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),Z2268,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z554,Z4115,Z554,Z554⟩,(R u32 Z1511 32),Z2388,Z3570⟩,⟨Z816,Z1788,(R u52 Z2651 52),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3973 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨Z465,Z4045,Z465,Z465⟩,(R Z1338 u122 122),(R u101 Z2316 101),Z3339⟩,⟨⟨Z600,Z4133,Z600,Z600⟩,(R Z1550 u96 96),Z2416,Z3644⟩,⟨Z898,(R u101 Z1892 101),(R u52 Z2667 52),Z3884⟩⟩,⟨⟨⟨Z173,Z3992,Z173,Z173⟩,Z1154,(R Z2166 u122 122),Z3198⟩,⟨⟨Z489,(R Z4064 u27 27),Z489,Z489⟩,(R Z1393 u123 123),Z2345,Z3434⟩,⟨⟨Z650,Z4152,Z650,Z650⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2471,Z3715⟩,⟨Z934,(R u101 Z1935 101),(R Z2802 u120 120),(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3924 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,(R u101 Z1941 101),(R u56 Z2815 56)⟩,⟨⟨Z184,Z3997,Z184,Z184⟩,(R u85 Z1166 85),(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,Z1429,Z2351,Z3449⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4159,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2482,Z3724⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1029,(R u101 Z1995 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z372,Z4015,Z372,Z372⟩,Z1214,(R Z2221 u123 123),Z3257⟩,⟨⟨Z519,(R Z4103 u100 100),Z519,Z519⟩,(R u85 Z1478 85),Z2373,Z3517⟩,⟨Z722,Z1758,Z2632,Z3831⟩⟩,⟨⟨⟨Z87,(R Z3961 u79 79),Z87,Z87⟩,(R u85 Z1065 85),(R (R Z2058 u100 100) u120 120),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4033,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3320⟩,⟨⟨Z565,Z4121,Z565,Z565⟩,Z1519,Z2394,Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u52 Z2656 52),Z3871⟩⟩,⟨⟨⟨Z141,(R Z3979 u79 79),Z141,Z141⟩,(R u85 Z1106 85),Z2135,(R u121 Z3150 121)⟩,⟨⟨Z472,(R Z4052 u27 27),Z472,Z472⟩,Z1370,Z2329,Z3390⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,(R u32 Z1562 32),Z2435,Z3663⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R u37 Z1961 37),Z2850⟩,⟨⟨(R Z270 u5 5),Z4001,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),Z2197,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z501,Z4087,Z501,Z501⟩,Z1436,Z2356,Z3460⟩,⟨⟨(R Z692 u16 16),Z4166,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u101 (R u65 Z1703 65) 101),Z2537,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1038 u116 116),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,Z1235,Z2253,(R Z3262 u123 123)⟩,⟨⟨(R Z533 u27 27),(R Z4107 u100 100),(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1488 85),Z2377,Z3524⟩,⟨Z741,(R Z1762 u100 100),(R (R Z2642 u116 116) u123 123),Z3837⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3965 u27 27) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1073 85),(R u57 Z2070 57),Z3105⟩,⟨⟨(R u65 Z449 65),(R Z4038 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3325⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4125,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1536,Z2400,Z3617⟩,⟨(R u85 (R u65 Z862 65) 85),Z1831,(R u56 (R u52 Z2660 52) 56),Z3876⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z476,(R Z4056 u27 27),Z476,Z476⟩,Z1379,Z2336,Z3424⟩,⟨⟨Z615,Z4143,Z615,Z615⟩,Z1592,(R (R Z2459 u16 16) u64 64),Z3670⟩,⟨Z924,(R u37 Z1910 37),(R u56 Z2764 56),(R Z3906 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u37 Z1971 37),(R Z2856 u120 120)⟩,⟨⟨Z290,Z4005,Z290,Z290⟩,(R u32 Z1190 32),Z2203,Z3239⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,(R Z1443 u96 96),Z2362,Z3491⟩,⟨Z700,Z1726,Z2586,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u56 Z2019 56),(R u121 Z2942 121)⟩,⟨⟨Z405,Z4024,Z405,Z405⟩,(R u121 Z1268 121),Z2261,Z3296⟩,⟨⟨Z546,(R Z4112 u100 100),Z546,Z546⟩,Z1500,Z2385,Z3564⟩,⟨(R Z748 u16 16),Z1774,(R u56 (R u52 Z2648 52) 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3970 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1328,(R u101 Z2310 101),Z3331⟩,⟨⟨Z594,Z4130,Z594,Z594⟩,Z1546,Z2411,Z3632⟩,⟨Z883,(R u101 Z1889 101),(R u56 (R u52 Z2664 52) 56),Z3881⟩⟩,⟨⟨⟨Z160,Z3989,Z160,Z160⟩,(R u21 Z1131 21),Z2156,Z3187⟩,⟨⟨Z481,(R Z4060 u27 27),Z481,Z481⟩,(R Z1390 u123 123),Z2342,Z3430⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2466,Z3708⟩,⟨Z929,(R u101 Z1932 101),Z2797,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,(R u101 Z1985 101),(R u56 Z2869 56)⟩,⟨⟨(R Z323 u5 5),Z4011,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1199 32),Z2214,Z3246⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u21 Z1449 21),Z2368,Z3509⟩,⟨Z718,Z1735,(R Z2592 u122 122),Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2029,Z3052⟩,⟨⟨Z429,Z4028,Z429,Z429⟩,(R u121 Z1280 121),(R Z2270 u100 100),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z558,Z4116,Z558,Z558⟩,(R u32 Z1512 32),Z2389,Z3602⟩,⟨Z818,Z1808,(R u56 (R u52 Z2652 52) 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3974 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z466,Z4047,Z466,Z466⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3341⟩,⟨⟨Z604,Z4134,Z604,Z604⟩,Z1553,Z2420,Z3649⟩,⟨Z900,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3885⟩⟩,⟨⟨⟨Z175,(R Z3993 u100 100),Z175,Z175⟩,(R u85 Z1156 85),(R Z2167 u122 122),Z3199⟩,⟨⟨Z491,(R Z4079 u100 100),Z491,Z491⟩,Z1422,Z2346,Z3437⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2473,Z3716⟩,⟨Z936,(R u101 Z1936 101),(R Z2803 u120 120),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3926,(R u1 Z11 1),(R u1 Z11 1)⟩,Z970,Z1957,Z2823⟩,⟨⟨(R Z189 u100 100),Z3998,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z498,Z4084,Z498,Z498⟩,Z1430,Z2352,Z3452⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,(R u37 (R u1 Z1677 1) 37),Z2484,Z3742⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨Z391,Z4016,Z391,Z391⟩,Z1220,(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨⟨Z521,(R Z4104 u100 100),Z521,Z521⟩,(R u85 Z1481 85),Z2374,Z3519⟩,⟨Z723,(R Z1759 u100 100),Z2636,Z3832⟩⟩,⟨⟨⟨Z88,(R Z3962 u79 79),Z88,Z88⟩,(R u85 Z1066 85),(R (R Z2060 u100 100) u120 120),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),(R Z4034 u27 27),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2281 37),Z3321⟩,⟨⟨Z567,Z4122,Z567,Z567⟩,Z1525,Z2395,Z3614⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u100 100),(R u52 Z2657 52),Z3873⟩⟩,⟨⟨⟨Z146,(R Z3980 u79 79),Z146,Z146⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),Z3155⟩,⟨⟨Z473,(R (R Z4053 u27 27) u100 100),Z473,Z473⟩,Z1372,Z2330,Z3401⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,(R u32 Z1563 32),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z921,Z1905,(R u101 (R u85 Z2745 85) 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u37 Z1962 37),Z2851⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,(R u85 Z1171 85),Z2198,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,Z1440,Z2358,Z3463⟩,⟨⟨(R Z694 u16 16),Z4167,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u101 (R u65 Z1704 65) 101),Z2541,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u116 116),Z2011,(R u121 Z2939 121)⟩,⟨⟨Z402,Z4021,Z402,Z402⟩,(R u57 Z1242 57),Z2255,(R Z3263 u123 123)⟩,⟨⟨(R Z538 u27 27),(R Z4108 u100 100),(R Z538 u27 27),(R Z538 u27 27)⟩,(R u85 Z1490 85),Z2379,Z3525⟩,⟨Z742,Z1765,(R (R Z2644 u116 116) u123 123),Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3967 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1316,(R u37 Z2296 37),Z3326⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4126,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1543,Z2401,Z3618⟩,⟨(R u85 (R u65 Z868 65) 85),(R u52 Z1834 52),(R u52 Z2661 52),Z3878⟩⟩,⟨⟨⟨Z156,Z3984,Z156,Z156⟩,(R u85 Z1112 85),Z2145,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z477,(R Z4057 u27 27),Z477,Z477⟩,Z1381,Z2339,Z3425⟩,⟨⟨Z616,Z4145,Z616,Z616⟩,Z1597,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3677⟩,⟨Z925,(R u37 Z1913 37),(R u56 Z2767 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u37 Z1972 37),(R u56 Z2862 56)⟩,⟨⟨Z293,Z4006,Z293,Z293⟩,(R u56 (R u32 Z1191 32) 56),Z2205,Z3240⟩,⟨⟨Z506,Z4093,Z506,Z506⟩,(R Z1445 u96 96),Z2365,Z3495⟩,⟨Z708,Z1727,(R (R Z2588 u116 116) u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),Z2022,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),Z2262,Z3302⟩,⟨⟨Z547,(R Z4113 u100 100),Z547,Z547⟩,(R u32 Z1501 32),Z2386,Z3566⟩,⟨(R Z749 u16 16),Z1782,(R u52 Z2649 52),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3971 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨Z462,Z4043,Z462,Z462⟩,(R Z1336 u122 122),(R u101 Z2311 101),Z3333⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,(R Z1547 u96 96),Z2413,Z3635⟩,⟨Z894,(R u101 Z1890 101),(R u56 (R u52 Z2665 52) 56),Z3882⟩⟩,⟨⟨⟨Z161,Z3990,Z161,Z161⟩,(R u21 Z1132 21),Z2158,Z3188⟩,⟨⟨Z486,(R Z4062 u27 27),Z486,Z486⟩,(R Z1391 u123 123),Z2343,Z3432⟩,⟨⟨(R Z643 u5 5),Z4149,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2468,Z3710⟩,⟨Z930,(R u101 Z1933 101),Z2798,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,(R u101 Z1986 101),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z333,Z4012,Z333,Z333⟩,(R u56 (R u32 Z1200 32) 56),(R Z2217 u123 123),Z3247⟩,⟨⟨Z513,Z4100,Z513,Z513⟩,(R u21 Z1461 21),Z2369,Z3510⟩,⟨Z719,Z1755,(R (R Z2593 u116 116) u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3958,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u56 Z2031 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4029,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1282,(R Z2271 u100 100),Z3317⟩,⟨⟨(R Z559 u79 79),Z4117,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u32 Z1513 32),Z2390,Z3609⟩,⟨Z821,Z1810,(R u56 (R u52 Z2653 52) 56),Z3865⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3975 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,(R Z1340 u122 122),(R u101 Z2320 101),Z3351⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,(R u32 Z1556 32),Z2425,Z3651⟩,⟨Z901,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3886⟩⟩,⟨⟨⟨Z178,(R Z3994 u100 100),Z178,Z178⟩,(R u85 Z1157 85),(R Z2168 u122 122),Z3204⟩,⟨⟨Z492,(R Z4080 u100 100),Z492,Z492⟩,Z1423,Z2347,Z3439⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2474,Z3718⟩,⟨(R Z962 u27 27),(R u101 Z1937 101),Z2806,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
