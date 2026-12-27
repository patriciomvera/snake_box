import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 516157) (lf 9445818464107210014896) (lf 125356540198966)) (node (lf 1812127763) (lf 15906611405) (lf 3482023) (lf 1812127763)) (node (lf 1351717) (lf 6376104027) (lf 3293515) (lf 1351717)) (node (lf 132503030849705) (lf 1603336999258325028) (lf 3408255) (lf 132503030849705))) (node (node (lf 11074084997) (lf 117111747322053) (lf 1892567) (lf 17047249022)) (node (lf 12147990677) (lf 14966972615) (lf 3326241) (lf 12147990677)) (node (lf 10846928735012479320070) (lf 123709890978005) (lf 3490139) (lf 10846928735012479320070)) (node (lf 101167217803412) (lf 136905372803301) (lf 13087506460) (lf 101167217803412))) (node (node (lf 1122313) (lf 1646665) (lf 140754468700348) (lf 139652339056726)) (node (lf 12282159251) (lf 123709085573265) (lf 3457327) (lf 12282159251)) (node (lf 8560118009301034107016) (lf 53332690034775) (lf 3506533) (lf 8560118009301034107016)) (node (lf 1116994424628740264) (lf 68727060930661) (lf 14362001438) (lf 1116994424628740264))) (node (node (lf 13490266249) (lf 1679555) (lf 141304224686305) (lf 16913318012)) (node (lf 2080612369) (lf 1531274456545771588) (lf 3408193) (lf 2080612369)) (node (lf 7449468967) (lf 1843297) (lf 3359091) (lf 7449468967)) (node (lf 139100906021021) (lf 9298226494919463764140) (lf 2031779) (lf 139100906021021)))) (node (node (node (lf 1597573) (lf 680003) (lf 1007699) (lf 16644489270)) (node (lf 46731190509573) (lf 5436465223) (lf 3178761) (lf 46731190509573)) (node (lf 55528894341157) (lf 1810525) (lf 3391829) (lf 55528894341157)) (node (lf 3557187603) (lf 128108474179749) (lf 3539327) (lf 3557187603))) (node (node (lf 13221798021) (lf 125907571875973) (lf 8389615707) (lf 15436677192)) (node (lf 14295670933) (lf 53331750412361) (lf 3211559) (lf 14295670933)) (node (lf 8486322024707295297670) (lf 121510733455517) (lf 3342687) (lf 8486322024707295297670)) (node (lf 1396149973036711974) (lf 128108474212521) (lf 123155772080156) (lf 1396149973036711974))) (node (node (lf 9740061023700435124228) (lf 1477220814650114056) (lf 69826438225983) (lf 131956428636256)) (node (lf 10067542152) (lf 123709085556881) (lf 3473717) (lf 10067542152)) (node (lf 1053944579064430754) (lf 69825498701855) (lf 3342701) (lf 1053944579064430754)) (node (lf 1548349) (lf 68727060930605) (lf 16107044894) (lf 1548349))) (node (node (lf 918828892453707908) (lf 1794243) (lf 1157564759124345056) (lf 16912449643)) (node (lf 6509813777) (lf 1531274456545656852) (lf 3211591) (lf 6509813777)) (node (lf 11879702671) (lf 123709958095056) (lf 3449251) (lf 11879702671)) (node (lf 139100905906333) (lf 13503521126143666798638) (lf 100066832859176) (lf 139100905906333)))) (node (node (node (lf 1335443) (lf 1613893) (lf 679987) (lf 15033983072)) (node (lf 10182981046450943836164) (lf 7449731143) (lf 3227925) (lf 10182981046450943836164)) (node (lf 125906229469349) (lf 68725718605853) (lf 3539285) (lf 125906229469349)) (node (lf 33538661834773) (lf 129757741613220) (lf 123154966773776) (lf 33538661834773))) (node (node (lf 4764803079) (lf 1630279) (lf 2072701) (lf 139651399532616)) (node (lf 7822230220957683957892) (lf 62127843418185) (lf 3408169) (lf 7822230220957683957892)) (node (lf 1333091880732508196) (lf 139103322218701) (lf 3514795) (lf 1333091880732508196)) (node (lf 11437260579116744491030) (lf 136904835670185) (lf 16644276252) (lf 11437260579116744491030))) (node (node (lf 13490004103) (lf 114912455598217) (lf 1720444884026638398) (lf 15436906596)) (node (lf 12349243528) (lf 132506252353681) (lf 3408183) (lf 12349243528)) (node (lf 7315365933) (lf 52232641437727) (lf 3342703) (lf 7315365933)) (node (lf 4094074909) (lf 110016824868412175078228012) (lf 12215148598) (lf 4094074909))) (node (node (lf 1140973577) (lf 6241755205) (lf 3195139) (lf 17047683198)) (node (lf 794653) (lf 120960574849172) (lf 3424585) (lf 794653)) (node (lf 7583703087) (lf 140752589652176) (lf 3391869) (lf 7583703087)) (node (lf 4228309023) (lf 1974385) (lf 16644374568) (lf 4228309023)))) (node (node (node (lf 2483101701) (lf 46734143692805) (lf 2040023) (lf 1884355)) (node (lf 99516339626131) (lf 100949364644900102929432590) (lf 3178785) (lf 99516339626131)) (node (lf 1368103) (lf 68725718556749) (lf 3473751) (lf 1368103)) (node (lf 1387137825643986964) (lf 128108608659625) (lf 10469228572) (lf 1387137825643986964))) (node (node (lf 9597689991) (lf 12027628456416746422278) (lf 14020088513050138345532) (lf 131955623329876)) (node (lf 47830836371463) (lf 62127843385361) (lf 3162411) (lf 47830836371463)) (node (lf 128104447385737) (lf 121510330736797) (lf 3375461) (lf 128104447385737)) (node (lf 12416622761) (lf 1007723) (lf 11274616862) (lf 12416622761))) (node (node (lf 11342520453) (lf 1044949476249747592) (lf 141304358969569) (lf 1884267)) (node (lf 33537051025429) (lf 6107619411) (lf 3522871) (lf 33537051025429)) (node (lf 15906218149) (lf 140202833862875) (lf 3457393) (lf 15906218149)) (node (lf 68723570810925) (lf 139104127590573) (lf 1884195) (lf 68723570810925))) (node (node (lf 936845489248256140) (lf 14832771277) (lf 3326211) (lf 936845489248256140)) (node (lf 319523) (lf 1540282755446358038) (lf 3162443) (lf 319523)) (node (lf 7583703081) (lf 55531981545509) (lf 3506557) (lf 7583703081)) (node (lf 69823216705591) (lf 1657386792661942320) (lf 16644472884) (lf 69823216705591))))) (node (node (node (node (lf 1106053) (lf 175926021685296) (lf 8892402629997261095088) (lf 15436529718)) (node (lf 1220629) (lf 14832738445) (lf 3514795) (lf 1220629)) (node (lf 29140078370853) (lf 8255152219) (lf 3342667) (lf 29140078370853)) (node (lf 1080961229026328744) (lf 1603340847750348836) (lf 3441023) (lf 1080961229026328744))) (node (node (lf 10000375941) (lf 125907840344261) (lf 1892535) (lf 116561655005256)) (node (lf 14295474325) (lf 16040714439) (lf 3178789) (lf 14295474325)) (node (lf 127005338443943) (lf 139103322218715) (lf 3277149) (lf 127005338443943)) (node (lf 846777897163456660) (lf 132506789388489) (lf 109961632350236) (lf 846777897163456660))) (node (node (lf 40134925950983) (lf 44535120453701) (lf 1153060608667254972) (lf 125359358771296)) (node (lf 12282159239) (lf 123709085556937) (lf 3375413) (lf 12282159239)) (node (lf 385069) (lf 53332690001999) (lf 3539301) (lf 385069)) (node (lf 4228358203) (lf 62129722662989) (lf 15033171998) (lf 4228358203))) (node (node (lf 86321394720901) (lf 1794253) (lf 141303956250849) (lf 17047535742)) (node (lf 253981) (lf 1531274456545771540) (lf 3522881) (lf 253981)) (node (lf 7449600047) (lf 6510338141) (lf 3391859) (lf 7449600047)) (node (lf 103915996946589) (lf 69826572574799) (lf 16912769148) (lf 103915996946589)))) (node (node (node (lf 1204359) (lf 811075) (lf 1007667) (lf 138550679928886)) (node (lf 46732801187861) (lf 6376005711) (lf 3211529) (lf 46732801187861)) (node (lf 55528894275589) (lf 53332555817045) (lf 3424597) (lf 55528894275589)) (node (lf 3959873587) (lf 129757943210180) (lf 85771570872336) (lf 3959873587))) (node (node (lf 1105927) (lf 7822338331541218279556) (lf 8389615675) (lf 131954818023496)) (node (lf 99516339626117) (lf 62127843434569) (lf 3309863) (lf 99516339626117)) (node (lf 1384489) (lf 123709890928845) (lf 3375457) (lf 1384489)) (node (lf 1396149973036711958) (lf 136905372803273) (lf 125354795368476) (lf 1396149973036711958))) (node (node (lf 9731907719) (lf 1477224663142154248) (lf 1720444884832075870) (lf 16644833376)) (node (lf 12349259924) (lf 132506252353737) (lf 3506485) (lf 12349259924)) (node (lf 3288703013) (lf 69825364451415) (lf 3211631) (lf 3288703013)) (node (lf 4094124085) (lf 68726792429645) (lf 2031646) (lf 4094124085))) (node (node (lf 9961593097067841052678) (lf 1053962173398220994) (lf 1157564758855909600) (lf 16644964464)) (node (lf 794655) (lf 14765695172) (lf 3342663) (lf 794655)) (node (lf 16040452263) (lf 140752589668572) (lf 3187075) (lf 16040452263)) (node (lf 4228341815) (lf 132507192058031) (lf 109962437656616) (lf 4228341815)))) (node (node (node (lf 1597587) (lf 46734412161093) (lf 1666398938913718322) (lf 15301640259)) (node (lf 10537312403) (lf 5302181903) (lf 3211543) (lf 10537312403)) (node (lf 125905424130181) (lf 53332555767885) (lf 3359063) (lf 125905424130181)) (node (lf 33538661720085) (lf 1071984270166769830) (lf 15436218384) (lf 33538661720085))) (node (node (lf 2617434119) (lf 47834058006599) (lf 1711436586065690716) (lf 123159530176596)) (node (lf 1237015) (lf 44535388905489) (lf 3457321) (lf 1237015)) (node (lf 1333088032240467976) (lf 123709890863261) (lf 3228003) (lf 1333088032240467976)) (node (lf 12416639157) (lf 893035) (lf 138548935098396) (lf 12416639157))) (node (node (lf 9731907717) (lf 1044949476249747652) (lf 141304359002353) (lf 16644866148)) (node (lf 10404224882845128286226) (lf 5839167571) (lf 3424567) (lf 10404224882845128286226)) (node (lf 11879686285) (lf 69825364418591) (lf 3375473) (lf 11879686285)) (node (lf 8389107765) (lf 139104396091621) (lf 1597603) (lf 8389107765))) (node (node (lf 3288473609) (lf 7315497029) (lf 3227907) (lf 139654889193596)) (node (lf 794641) (lf 1761367) (lf 3457353) (lf 794641)) (node (lf 3288703017) (lf 13060772240729089523746) (lf 3416479) (lf 3288703017)) (node (lf 8523341879) (lf 62129856946225) (lf 100067638165556) (lf 8523341879)))) (node (node (node (lf 2483200005) (lf 55531042086981) (lf 2039991) (lf 2031683)) (node (lf 117108525670547) (lf 14027448519) (lf 3211553) (lf 117108525670547)) (node (lf 30239724216359) (lf 51132995575837) (lf 3490135) (lf 30239724216359)) (node (lf 1387141674136010772) (lf 136905372803303) (lf 10940022812) (lf 1387141674136010772))) (node (node (lf 10134560903) (lf 113812943986823) (lf 1711436585126035516) (lf 16644735060)) (node (lf 47832447049751) (lf 123709085573321) (lf 3244331) (lf 47832447049751)) (node (lf 6789194545579406164104) (lf 139103053717661) (lf 3391845) (lf 6789194545579406164104)) (node (lf 136901614280873) (lf 1941739) (lf 12214255646) (lf 136901614280873))) (node (node (lf 13490004101) (lf 1044949476249731208) (lf 141304358904033) (lf 1925350)) (node (lf 4093878293) (lf 5839151123) (lf 3391803) (lf 4093878293)) (node (lf 15906349229) (lf 123710025162959) (lf 3482023) (lf 15906349229)) (node (lf 68723570810909) (lf 130307497500845) (lf 1884323) (lf 68723570810909))) (node (node (lf 936845489248256136) (lf 15906513101) (lf 3350935) (lf 936845489248256136)) (node (lf 811043) (lf 1540278906820018198) (lf 3195211) (lf 811043)) (node (lf 62125695639569) (lf 59930162274341) (lf 3539325) (lf 62125695639569)) (node (lf 69823216705567) (lf 1657386792527724592) (lf 13087719478) (lf 69823216705567))))) (node (node (node (node (lf 1204357) (lf 565315) (lf 9445818464106941382832) (lf 12214689846)) (node (lf 46731190509587) (lf 8707854109071898083468) (lf 3547567) (lf 46731190509587)) (node (lf 29139809902597) (lf 104576584825608357357961242) (lf 3359055) (lf 29139809902597)) (node (lf 3691421747) (lf 130307766132933) (lf 3473791) (lf 3691421747))) (node (node (lf 11074183301) (lf 125908377215173) (lf 140754200363192) (lf 123158724870216)) (node (lf 12147925125) (lf 13893165199) (lf 3227941) (lf 12147925125)) (node (lf 127005875314855) (lf 123709890977949) (lf 3211615) (lf 127005875314855)) (node (lf 34638307680279) (lf 136904835899593) (lf 116558702215196) (lf 34638307680279))) (node (node (lf 40134925950981) (lf 1477224663142154308) (lf 2089087) (lf 15436873824)) (node (lf 963870385950048390) (lf 132505178579145) (lf 3391797) (lf 963870385950048390)) (node (lf 483373) (lf 69825498701911) (lf 3178861) (lf 483373)) (node (lf 8254890043) (lf 62129722662957) (lf 15301640222) (lf 8254890043))) (node (node (lf 112710479126669) (lf 1695939) (lf 1157564759124410608) (lf 2031723)) (node (lf 6509813789) (lf 1531270608053633044) (lf 3547567) (lf 6509813789)) (node (lf 91277957943850287122137102) (lf 1585320401457348688) (lf 3506547) (lf 91277957943850287122137102)) (node (lf 139100905971885) (lf 69826572574767) (lf 17046986878) (lf 139100905971885)))) (node (node (node (lf 1335431) (lf 1614019) (lf 811091) (lf 139650191573046)) (node (lf 46732801122309) (lf 7449747535) (lf 3244303) (lf 46732801122309)) (node (lf 88255274378863047984037892) (lf 68725718605909) (lf 3473749) (lf 88255274378863047984037892)) (node (lf 3691405331) (lf 129757943210148) (lf 9663922192) (lf 3691405331))) (node (node (lf 1543577607) (lf 8412634141899923931268) (lf 8523833435) (lf 16644636744)) (node (lf 117110136348821) (lf 62128917192783) (lf 3326247) (lf 117110136348821)) (node (lf 26940786663461) (lf 139103322218709) (lf 3408225) (lf 26940786663461)) (node (lf 1396146124410372118) (lf 136905372803241) (lf 15436316700) (lf 1396146124410372118))) (node (node (lf 92918464454791) (lf 1477224663142137864) (lf 1720444884832075838) (lf 138553498501216)) (node (lf 101165137297544) (lf 123709085524113) (lf 3522869) (lf 101165137297544)) (node (lf 7315267629) (lf 52232909938719) (lf 3244399) (lf 7315267629)) (node (lf 8389107771) (lf 68726792429613) (lf 16912449566) (lf 8389107771))) (node (node (lf 113809185431687) (lf 6241787981) (lf 3162371) (lf 139654083887216)) (node (lf 237585) (lf 14765695124) (lf 3375433) (lf 237585)) (node (lf 1450033) (lf 1153045214564942032) (lf 3219847) (lf 1450033)) (node (lf 8523341883) (lf 140203907735727) (lf 123156577386536) (lf 8523341883)))) (node (node (node (lf 873787397950718084) (lf 42336097181701) (lf 2089209) (lf 15302418532)) (node (lf 12147925139) (lf 7449862223) (lf 3293467) (lf 12147925139)) (node (lf 6641602578041397330052) (lf 68725987057749) (lf 3408215) (lf 6641602578041397330052)) (node (lf 1387141674136125476) (lf 132506789404901) (lf 16644177936) (lf 1387141674136125476))) (node (node (lf 4764917767) (lf 47833655336967) (lf 1711436586065690684) (lf 125358553464916)) (node (lf 47830836371475) (lf 62128917192781) (lf 3506473) (lf 47830836371475)) (node (lf 1333091880732508168) (lf 139103322218653) (lf 3309923) (lf 1333091880732508168)) (node (lf 12416639145) (lf 909419) (lf 139648446742556) (lf 12416639145))) (node (node (lf 92918464454789) (lf 936859236700815496) (lf 141304359002337) (lf 138553766936676)) (node (lf 10404368998033204142098) (lf 6107603027) (lf 3473719) (lf 10404368998033204142098)) (node (lf 15906250925) (lf 105785658228184424664121374) (lf 3408241) (lf 15906250925)) (node (lf 8389107757) (lf 139104396091565) (lf 15033720928) (lf 8389107757))) (node (node (lf 792713258540826760) (lf 7315628109) (lf 3252619) (lf 792713258540826760)) (node (lf 1297089471254331408) (lf 52232641372183) (lf 3490121) (lf 1297089471254331408)) (node (lf 7583703085) (lf 1876069) (lf 3441021) (lf 7583703085)) (node (lf 8523341855) (lf 1657386792662171728) (lf 116560312827956) (lf 8523341855)))) (node (node (node (lf 4630683653) (lf 55531042021381) (lf 2089191) (lf 2031811)) (node (lf 117110136283283) (lf 14966989007) (lf 3244321) (lf 117110136283283)) (node (lf 30239321546759) (lf 68725718556701) (lf 3539287) (lf 30239321546759)) (node (lf 103366442524836) (lf 132506789404841) (lf 92369446043676) (lf 103366442524836))) (node (node (lf 13355901063) (lf 7896134315035445444742) (lf 140754468831452) (lf 15436791894)) (node (lf 47832446984199) (lf 132505178595529) (lf 3309867) (lf 47832446984199)) (node (lf 8560118005452542083208) (lf 9298154428528259072156) (lf 3424613) (lf 8560118005452542083208)) (node (lf 16711622837) (lf 1958123) (lf 1597470) (lf 16711622837))) (node (node (lf 11342585993) (lf 12175328519692063703106) (lf 141304224751857) (lf 16108011632)) (node (lf 6241361941) (lf 1744981) (lf 3350935) (lf 6241361941)) (node (lf 1433647) (lf 140202833862863) (lf 3506545) (lf 1433647)) (node (lf 103916399665309) (lf 8855504637150434525356) (lf 1925283) (lf 103916399665309))) (node (node (lf 936845489248239752) (lf 14832738501) (lf 3416479) (lf 936845489248239752)) (node (lf 1351843) (lf 1540282755446259734) (lf 3244363) (lf 1351843)) (node (lf 7583703057) (lf 1603340847750594628) (lf 3359103) (lf 7583703057)) (node (lf 69823216672815) (lf 141303419347121) (lf 109963377180726) (lf 69823216672815))))) (node (node (node (node (lf 1335429) (lf 581699) (lf 1007715) (lf 131953610063926)) (node (lf 46732801122323) (lf 1695823) (lf 3383707) (lf 46732801122323)) (node (lf 55528894308389) (lf 14967087323) (lf 3375445) (lf 55528894308389)) (node (lf 3959857203) (lf 130307766132901) (lf 3506559) (lf 3959857203))) (node (node (lf 13221666949) (lf 117111478853765) (lf 8523849851) (lf 125357748158536)) (node (lf 14295408773) (lf 1712209) (lf 3309861) (lf 14295408773)) (node (lf 127004935774343) (lf 139103053766869) (lf 3318163) (lf 127004935774343)) (node (lf 34638307581975) (lf 136904835899561) (lf 117658213859356) (lf 34638307581975))) (node (node (lf 40134926016521) (lf 12101424440460528091144) (lf 69827243663455) (lf 15033262176)) (node (lf 101165137297544) (lf 132506252353741) (lf 3424565) (lf 101165137297544)) (node (lf 10994736881380318609442) (lf 53332690001951) (lf 3309933) (lf 10994736881380318609442)) (node (lf 94905178124558541550665754) (lf 68727060930637) (lf 1884190) (lf 94905178124558541550665754))) (node (node (lf 112711552966797) (lf 1794255) (lf 1157564759124410592) (lf 2031851)) (node (lf 253969) (lf 12544200348022960848916) (lf 3178821) (lf 253969)) (node (lf 11879702695) (lf 1153045214564942032) (lf 3252619) (lf 11879702695)) (node (lf 139100905971869) (lf 69826438094895) (lf 98967321215016) (lf 139100905971869)))) (node (node (node (lf 1597575) (lf 1630403) (lf 811059) (lf 15033172035)) (node (lf 10182836931262867980292) (lf 6375989319) (lf 3178773) (lf 10182836931262867980292)) (node (lf 99517145063557) (lf 51133398294557) (lf 3490133) (lf 99517145063557)) (node (lf 1482805) (lf 127558718357668) (lf 100065222246416) (lf 1482805))) (node (node (lf 2617319431) (lf 8412670172895966150788) (lf 8523833403) (lf 138551887888456)) (node (lf 117110136283269) (lf 53331750395977) (lf 3375401) (lf 117110136283269)) (node (lf 10920688686960707141640) (lf 123709890928797) (lf 3490145) (lf 10920688686960707141640)) (node (lf 1396149973036613654) (lf 132506789159081) (lf 131951865233436) (lf 1396149973036613654))) (node (node (lf 11342520455) (lf 128107132035271) (lf 1720444884831944766) (lf 139653010145376)) (node (lf 12349259912) (lf 132505178546321) (lf 3359031) (lf 12349259912)) (node (lf 7315234853) (lf 69825364418639) (lf 3285391) (lf 7315234853)) (node (lf 4094074925) (lf 110016382146554406048989228) (lf 17046683678) (lf 4094074925))) (node (node (lf 113261375774854) (lf 7315529805) (lf 3187075) (lf 16913465468)) (node (lf 6509797393) (lf 14295793812) (lf 3408201) (lf 6509797393)) (node (lf 3288719401) (lf 140752589668560) (lf 3375485) (lf 3288719401)) (node (lf 4228309039) (lf 132507191861423) (lf 15436415016) (lf 4228309039)))) (node (node (node (lf 1089541) (lf 55531042054213) (lf 2040039) (lf 1884227)) (node (lf 14295408787) (lf 7449731087) (lf 3326235) (lf 14295408787)) (node (lf 8412490009117514285188) (lf 68725987057693) (lf 3424599) (lf 8412490009117514285188)) (node (lf 1387141674136125460) (lf 128108608659657) (lf 139647641436176) (lf 1387141674136125460))) (node (node (lf 4765048839) (lf 47834057990151) (lf 1711436586065559612) (lf 15436775508)) (node (lf 47832446984211) (lf 62128917192777) (lf 3522857) (lf 47832446984211)) (node (lf 1333091880732491784) (lf 139103053717709) (lf 3342691) (lf 1333091880732491784)) (node (lf 16711622839) (lf 876643) (lf 1335326) (lf 16711622839))) (node (node (lf 110510650499205) (lf 1044945627757707400) (lf 141304358969585) (lf 139653278580836)) (node (lf 1286173) (lf 5704933395) (lf 3506487) (lf 1286173)) (node (lf 12684992677) (lf 123710025195735) (lf 3441009) (lf 12684992677)) (node (lf 8389107741) (lf 139104127590605) (lf 15302156388) (lf 8389107741))) (node (node (lf 936828446616682632) (lf 14027432133) (lf 3293443) (lf 936828446616682632)) (node (lf 303139) (lf 1540282755446358086) (lf 3539273) (lf 303139)) (node (lf 3288670225) (lf 59930162520101) (lf 3473789) (lf 3288670225)) (node (lf 34638576148511) (lf 1657386792662171696) (lf 15436513332) (lf 34638576148511)))) (node (node (node (lf 4630814725) (lf 97926681079912863791333380) (lf 2089143) (lf 16913031292)) (node (lf 10537312389) (lf 14027448463) (lf 3293473) (lf 10537312389)) (node (lf 10846892702916925472774) (lf 105181121531399715726917660) (lf 3440987) (lf 10846892702916925472774)) (node (lf 103366442524820) (lf 136904835915945) (lf 100066027552796) (lf 103366442524820))) (node (node (lf 13356032135) (lf 8486466157489704943750) (lf 140754468831420) (lf 16644751446)) (node (lf 10256632915856606773254) (lf 114912858284177) (lf 3326251) (lf 10256632915856606773254)) (node (lf 8560118009301034123400) (lf 1826911) (lf 3457381) (lf 8560118009301034123400)) (node (lf 16711622825) (lf 1941613) (lf 13422362654) (lf 16711622825))) (node (node (lf 13490069641) (lf 1695949) (lf 141304224751841) (lf 2031846)) (node (lf 121506572181645) (lf 51132995510293) (lf 3375425) (lf 121506572181645)) (node (lf 3288719399) (lf 1144036915530088654) (lf 3539313) (lf 3288719399)) (node (lf 139100906021045) (lf 9298240007368015970476) (lf 2031651) (lf 139100906021045))) (node (node (lf 1543675923) (lf 15906480325) (lf 3449251) (lf 1543675923)) (node (lf 1368227) (lf 12617996332616565440534) (lf 3260747) (lf 1368227)) (node (lf 97318524493969) (lf 1603340847750594596) (lf 3383707) (lf 97318524493969)) (node (lf 69823216672799) (lf 9445818464107210014928) (lf 123157516910646) (lf 69823216672799))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc33ac427089d 0x19e616982f88cef 0x19ee219840905c1 0x11fc24085750a1a) (w 0x85c1c1853d0a7e 0x102422744818782 0x14ee2b9853a8cfb 0x13b433fc57f0a25)) (q (w 0x1a0e2bf84ce8d03 0x6a2342c5730ae1 0x4340a381fd0236 0x11bc23a84a30976) (w 0x128e000846d08e6 0xbb41e980270459 0x6aa343c43d05d6 0x160c26b844f0816))) (q (q (w 0x145c28d847f0906 0x16540bb85f08d13 0xbe20bbc04b009e 0x6140d5468b8822) (w 0xb4c171468d8176 0x1a462bf857c8d1f 0x10dc22786938ade 0xbea34ac42706a6)) (q (w 0xbe234bc2d30176 0xb4c05d83530d12 0x1a6e34285548d33 0x109234ec0a905d9) (w 0x141a34fc1bf0762 0x1382350c5130afe 0x15b427d46a38ae6 0x1a9e2bf852a8d4b)))) (q (q (q (w 0x158624385610825 0x1aa60dc81bd0be1 0x1aae32284170c95 0x1422356c6830985) (w 0x1ac629686af8ae6 0x14ba353c6a70a25 0x1a8c262452f8a62 0x1ad62b4850a8d67)) (q (w 0x1ade17b84090895 0x1aa42f381bf0bf1 0x1aa60f9844e8bcf 0x110235cc57f09bd) (w 0x124c05f46bb88aa 0xeae1d58424817f 0xdc2178c22105e1 0x15fc2a944938596))) (q (q (w 0x12f429385008d7b 0x1ada35fc14704ba 0x12fa149c293052e 0xe0214bc14708f6) (w 0x79c22044bf881e 0x1b0619d82ec8d6f 0x1b0e12b827704b1 0x52362c5730989)) (q (w 0x182230ec5e10c3a 0x132a363c1b5037e 0x664364c50f0a62 0x614366c2e50d97) (w 0x14fc2ad850c8d9f 0x1b4e1c082e50da3 0x15f236ac1e7033d 0x14c428746b98d72))))) (q (q (q (q (w 0x3f407f813c8daf 0x1b6e18484408db3 0x51a36ec41105c9 0xcd41b844bd897a) (w 0x1af635e857c8dbf 0xcd435b46e1889a 0xc1c13e826a8dc7 0xa861b783710542)) (q (w 0x52183c67d05f1 0x522dbc5b70b7a 0x188430680c30182 0x19f62b485748b7b) (w 0x1aa2178c33905e1 0x15ba372c4270d26 0x10dc0d486e78d06 0x17d2374c42703e6))) (q (q (w 0x6f42f945f5837a 0x7cc0d445f3836e 0x1a8e35185708dd7 0x4c426285730961) (w 0x13160838179032a 0xf7a376c09f01a1 0x1a942a546ef84fe 0x145a2a5c3e904ba)) (q (w 0x1bc62c186a58ad2 0x134a379c56909e1 0x6a4269c5830ad2 0x159c23946f5889e) (w 0x1be600084bb0def 0xe2c1c7815907bd 0x77c0f281488df7 0x437b84fc8dfb)))) (q (q (q (w 0x6140ca46f784ba 0x1c061a282f68dff 0x1c0e284857309dd 0x6a21ebc3d70719) (w 0x7a40a441a9830a 0x41c1c041e183c2 0x11e623d847883d3 0xe3c0aa83fd0ddd)) (q (w 0x6ec088838d0282 0xff633f856e8377 0x135c23dc5310a35 0x4c2377c2f70a37) (w 0x80433a4131820e 0x11fc2b78583086e 0xbdc2898517090e 0x121e18a842705a6))) (q (q (w 0x65a289c1f30351 0xf04303451783a6 0xb4c17b47058c02 0x10140aa83fe8e0f) (w 0x6b20aac3ff07c2 0xf2421a43ff8a36 0x13d629884f48e13 0xb82385c3f30869)) (q (w 0x1ad42ba470d842e 0x10dc20482e28e1f 0x11fc24185750a1e 0x2241c4c70996) (w 0xb8a239c47508e6 0x104423ac47f0a16 0x120c21b81970aea 0xb8c350870088ff)))))) (q (q (q (q (q (w 0x9ec1f044c785a6 0x121a200c401080a 0xa5c2a84487868a 0x180410b85fc8a17) (w 0x1c4e13984328e23 0x136225bc485096d 0x48c0a444d9890a 0x1c5e10b862a8e2b)) (q (w 0x133238cc2b70495 0x1be40a3471b890a 0x120e24181968df3 0x12ec0a3471d8816) (w 0x1c7e38782e28977 0x972390c40706f9 0x7740a444fd89fa 0x102421b414983c6))) (q (q (w 0x11f4284857105c2 0x15662ad855883bb 0x4c22b8c2170489 0x12142af472382f2) (w 0x67a242c4e307f6 0x156c279472582ae 0x1c9e38182e489e7 0x2394c40b089d)) (q (w 0xb8a236c46f08da 0x12ca237c47d0a12 0xffc17d447d8ab6 0xfa40f6850a8967) (w 0x1426225844f02c6 0x16ca285c1d30869 0x15041c1472b81e2 0x3ac2e6472d8a62)))) (q (q (q (w 0x1cc602980768e5f 0x1722399c0eb0b7d 0x15fc257473581d6 0x3ac2dd44cf899e) (w 0x1ce60ff86988e6f 0x120e0ed808b0905 0x10ca39dc1f5089d 0x18c398473d8782)) (q (w 0x1cfe03080d08e63 0x146c17d4741837e 0x1d162bc873c8e87 0xd143a3c4270d51) (w 0x1ab635681968e93 0x10ec3a5c70f05c1 0xc74241474d842e 0x16a407185c28907))) (q (q (w 0x1d462bf85388e9f 0xdfa39dc3530e75 0x14f40cc8753881e 0x15d42728569099a) (w 0x1c3c21b44cd8af6 0x76c045831d0d1e 0x1b8637083f683b7 0x15f23aac31d05c5)) (q (w 0x1af41fc457d8ea2 0x1c0e381824c8ea3 0x10d433ec67d0a79 0x1a8417147578706) (w 0x1c7c21b47598cf2 0x1a04124471f863a 0x1d762b485568eb7 0x6823afc55307f1))))) (q (q (q (q (w 0x1d8605280d10042 0xdc233bc3530ced 0x10e23b1c3310586 0x86c1e582e70e1e) (w 0x10e62b4853c85cf 0xdaa29ec6d106f9 0x10d21abc357064a 0xf043ab45698782)) (q (w 0x1cb428746d1842e 0x14fe2ad853e8a1f 0x13c2396c0a10345 0x1bc433c44f18eba) (w 0x1d761e9843e8eaf 0x2ec1a987570ced 0x11e623c80008eaf 0x1a523b2c0470499))) (q (q (w 0x1c940d0469583ea 0x1400180c48e4b 0x75c18e8694818b 0x138e27284e28ecf) (w 0xbe2272c2b907f5 0x109c1a9873b0de2 0x1dae21384368ed3 0x1d523b6c32d05d9)) (q (w 0xb4c3ac47558116 0x1dbe21386d08eb3 0x1132287c50f05c1 0x109c39d4771884e) (w 0x19840eb85ac8ee7 0x173405d860a8eeb 0x18bc10b86548eef 0x8fe107823e8c5f)))) (q (q (q (w 0x8ba11ec20f0479 0x834115422f841a 0x8b6106822c8457 0xf72094c0ff0251) (w 0xeec1ef43dd8776 0xeee1dd83e087bf 0x45208bc0fd022d 0xecc1e840fd81fa)) (q (w 0xf3e1d983ce822b 0x47a090c0f90241 0x81410f40f981f2 0x87e1038238823f) (w 0xdca11cc3b507d1 0x3dc0864373876e 0xf462f285bc821b 0xb9a150c20d0541))) (q (q (w 0x9a434342e78632 0xa4e1a7829287c3 0x207bc0f70945 0x11c400043e988ee) (w 0x51e25c81468003 0x71a0b2c4c102c9 0x13e412e41c789b6 0x11de27d825c88e3)) (q (w 0x972251c4ff04b9 0x140c12e44b98a02 0xa66282829884bb 0xc12260c5210609) (w 0x14cc1b943058a3e 0x13e629b837289b7 0x104a1b9c53506e5 0x159420944fb8ac6))))))) (q (q (q (q (q (q (w 0xa662bf82988827 0x13ea0e3c573038d 0x156c0b244fb8ae6 0x130629884c082cb) (w 0x11c20a3c56b028d 0x15b400044718ad6 0x11de2b684768003 0x1292248c5670921)) (q (w 0x159c26d44a58ace 0x128e2a784a289b7 0x127a24ac5270929 0x149c1f4449f8a4e) (w 0x12e629384b887d3 0x12b224bc4dd092d 0x137425044ad89ba 0x99613280148943))) (q (q (w 0x52106c20d0029 0x98400a420f841e 0x9a6134801484c3 0x5226ec6150029) (w 0x188400a44ff8c3e 0x140e2fd80148a03 0x52282c6190029 0x168400a451f8c22)) (q (w 0x4e009826a802b 0x9aa290c5d304d5 0x3c13540098012 0x9ae2ee8520801f) (w 0xdca27cc0fb09f1 0x3ec26d437381f6 0x136e2eb84dc81f7 0x140226ec5e309fd)))) (q (q (q (w 0x174428144ff8bca 0x140e2ed85048a03 0x52282c5d50a3d 0x98c1f040158b36) (w 0x6ee1d381ba87c3 0x65228fc1070705 0x1be225fc107097e 0x414290c189030e)) (q (w 0x45a293c19b032e 0x14c60d087250042 0x12fe362853b097d 0x2400780130c39) (w 0x30430e45338cce 0x1d4c0ca45358186 0x15ec2ba871b0872 0x14de08383c1086a))) (q (q (w 0x153e0f880bb0355 0x16242adc4d90355 0x6140ff86770ac7 0x56c22045658176) (w 0xf04272456787ba 0xebc12c44e582fa 0x8d4239456b8596 0xb6e17c82fd05b6)) (q (w 0xbf61a8834d0971 0x15b632b82170c61 0x15ce0fa81f10c19 0x10f22bfc1850a9d) (w 0x1ab434645678ace 0x19e22cdc1f1030a 0x14fc1bf45a18d12 0x14dc0ca84070992))))) (q (q (q (q (w 0x14dc20583c1020e 0xb5c16a86f68a6f 0x16f615b824c85af 0x10340d181010701) (w 0xba617482e10106 0xba20acc15907b9 0x562174c6af0a76 0x10fc220819d0502)) (q (w 0x1abc36e819682b3 0x1c7423f45d38d8a 0xab415a825c88ff 0x20604080d4855b) (w 0x3561d983b507ed 0x45215ac30b04b9 0x6aa2eac4b90a8e 0x7c42e545d7831a))) (q (q (w 0x178e0fa85ca8bbb 0x93211dc23b04a9 0x4740d645e589e2 0x18c02b807c8bf7) (w 0x7ee0fd844e80af 0xecc1dc84350cd1 0x185621385688c23 0x10da30cc3b90865)) (q (w 0xedc1bf461f8856 0xef40b586fc8c43 0xecc30c416b81fe 0x18660e6861e877b) (w 0xed61dc83b50895 0x10f230fc27506f9 0xecc3104669877e 0x19de217844c8c43)))) (q (q (q (w 0x5ce0b781730979 0x1a1e26f8691089d 0xdf216ac2d505c1 0x7f425e467d8cfa) (w 0xaf416285328d5b 0xbbc13e822c8dbb 0x1404e86f785da 0xba40e481dc800b)) (q (w 0x137c34181aa813b 0x1b0c117825685d3 0x2b40a4819e8d87 0x150436b82e08df3) (w 0x1d4e07185ca8e3b 0x1a23bcc2bb06dd 0x54c011828301be 0x1b82011c07700f6))) (q (q (w 0x10f2034c3c1084e 0x15641fc40df87a6 0xae42f284e482a7 0x8f614d823c8bcb) (w 0x10ea370c40905f1 0x19f60e983c10cfa 0x3423bdc05301a1 0x47a01dc0cb0076)) (q (w 0x143a08fc46d09ce 0xa4c14c44e7842e 0x1a4433f83e30466 0xa6611282ea8527) (w 0xdba287c53d05c9 0x6140cb477d8596 0x14de0e985368eff 0x1e06175802705d9)))))) (q (q (q (q (q (w 0x1bb23c1c6af05c1 0x7cc34446ed80b2 0x1c2c2264785868a 0x1b240cb470b8406) (w 0x1e2604581968f0f 0xbba3c5c0610199 0x156c28e478d844a 0x1e3e160836e8ab7)) (q (w 0x31a3c8c71b0a85 0x9f4177479380ba 0x105c30b479585da 0x1e6602780ce8f2f) (w 0xf5e1eb822b071d 0x6143cdc1f30355 0x1b0605186c08f3b 0x13ea3cfc33506d5))) (q (q (w 0x2cc06447a1830a 0x1e1e3c382e48f47 0x186a384c1d50e11 0xae41fc47978f2e) (w 0x56c1ef47a582fa 0x1e9e0bc83f887bf 0x15e43d4c1d30875 0x1eb605182ec8f57)) (q (w 0x96a3d7c0510191 0x49409e47b18596 0x25c3c641138226 0x1ece05980ca824b) (w 0x6823dac32d05d5 0x2540d047b78152 0x18406747b98222 0x1ba41b186f48f77)))) (q (q (q (w 0x6721b1c1f3084e 0x60409f46e98222 0x7f435f47bd8246 0xa407e47bf83f2) (w 0x1f061c6838b02ae 0x1f0e043808d08f1 0x3a0eec31503b9 0x65a3e2c2bb0586)) (q (w 0x17ec08645218a42 0x12ec1f484a5017a 0x53c21d44a5897a 0x1a1436281d9032a) (w 0x766144821e829f 0x19e22ecc4170bb1 0x2ec2fdc4d708f6 0xcb434e47c78d1a))) (q (q (w 0x17662ec85de8d3b 0x1aa22efc27f0455 0xc5434747c98b02 0x1f2e19a84408d1f) (w 0xdc23e6c0610191 0x10b427d429d853a 0x109c2bd84368f9f 0x1f4e11882568fa3)) (q (w 0xdba115c0290455 0xb1c1b842d185a2 0xdce10583728fab 0x13e207dc20b01f5) (w 0x117406f420b8416 0x1ef61ce87bc89f3 0x1eda0dcc1b90f71 0xc9c1f047b7837a))))) (q (q (q (q (w 0x17561d985d487c3 0xa4e155834f0525 0x1ee612b80270d85 0xb5c3e182b505c1) (w 0x92415782a90086 0xabe2ec808d048a 0xad6185831304b9 0x12ea16bc33b0d6d)) (q (w 0x5440b181c301f6 0xef421986750896 0x11ec34284fb0b0e 0x63405b86790a2a) (w 0x12ea19dc5d905a6 0x112c0a881630386 0x161c1de84330cea 0xbec28a847b0d0a))) (q (q (w 0x12442368235017a 0x58e2ec8797091e 0x19d40a881c30d59 0x1a142c383bd0866) (w 0x12462ec851508f6 0xed421981510975 0x13ec2b085810ade 0x17640d281c303fa)) (q (w 0x23c06c84c08d5b 0x13ec1de819104ba 0x113c2c085870d0a 0xbdc119820b0d5a) (w 0x11cc1f484790922 0x17640b18797017a 0xc1406c80d282c7 0x15141e783e30972)))) (q (q (q (w 0x5440e181fd028e 0xef421986750896 0x12443428587092a 0x19e428a847b0d4a) (w 0xb4c3cb833b02c6 0x84c10c82170eae 0x82c2b040d38bb2 0x8d405b81a508f2)) (q (w 0x1a4417b82f90cea 0x3662ec87970cfe 0x141c21b80d305c5 0x85c10c80d90ade) (w 0xf0411c40d385a6 0x104c14b85510416 0x6940e181fd02a2 0xed421984370466))) (q (q (w 0xbdc17c86750896 0x1b5c33f86910af2 0xb4c06982e10a0e 0x1c0c17040d38bb2) (w 0x47e2ec811e81b3 0x72417186c90335 0x51e21e843f0612 0xe2c1c6827d0455)) (q (w 0xad20a8c3d309f2 0x176438682e50f86 0x6643c8838082c7 0xa41c4822c834b) (w 0xf540f284428053 0x2c00180b08387 0x11dc29283548007 0xc6438982e08017)))))))) (q (q (q (q (q (q (q (w 0x23a058c6850d5e 0x23e2ec846d091e 0x8cc383828b0495 0x7f6052877a83cb) (w 0x8ae1a483470c81 0x8ac2e083450b9d 0xd4c0ff83068457 0x3bc2cc424b8176)) (q (w 0x3a42c540ef8b1a 0xd8a072c0ef01ca 0xdaa074c18503a6 0x2f404740ef853a) (w 0x5841fc408f816e 0xd741b6429d82be 0xba410142bb8576 0xc160f9818505d3))) (q (q (w 0x1afa19dc75108a1 0xe041bf8273078a 0x13ac10f43498bb2 0xd2c1a786be86c7) (w 0x138c101436d8bb2 0x1764284437f8af6 0xef62ec85268713 0x21e2c5d908d9)) (q (w 0x176423c40018bb2 0x104e2ec847287ab 0x12f21f4c5d907d1 0x176414b444f8bb2) (w 0x11b62ec84ba852f 0x1afa16dc5d905b5 0x17640b944738bb2 0x11de2ec87be82e7)))) (q (q (q (w 0x1f0a23cc5d90a41 0x176425244918bb2 0xe7c1d38650892b 0x12ee20b8602894b) (w 0x27c30e44bd8836 0x12ac07c44c18126 0x104c2a644ab87d2 0x1c0414882350472)) (q (w 0x13e605c82f88473 0x14261d6839f0cb9 0x14861d880610281 0x129a292c49104b9) (w 0x1832293c10d07d2 0x11422a6c41b082a 0xadc19d4551869e 0x170620b86628677))) (q (q (w 0xf5412e45d9882a 0xaa411982448c83 0x19d61e584728553 0x3fe1c980ff0e29) (w 0x6540cb801b0a4d 0x8d4248820a8037 0x2fe00080be8727 0x149e1a1834109f9)) (q (w 0x1902356c1d10f11 0xd1406946b78426 0xf2423940d3884e 0x1c0e1d284248d7f) (w 0x23a1b1c3d506c5 0x80a047c2e1003a 0x17c12c46b38d66 0x10a418684328e27))))) (q (q (q (q (w 0x1d4604180d08e2b 0xdf232dc4170cb5 0xd141b2477b8a7e 0x28c0654789856e) (w 0x158e34585628f23 0x1c32345c7470d12 0x41c0ca470f8e1e 0x1f0e1bf85688f7f)) (q (w 0xb523ebc21705c9 0xda216ac217061a 0x4742094369859a 0x5e41fd47d988da) (w 0x1f760bc82028fb7 0x5d60ea81750405 0x2c23efc26d07f5 0x40c1de47e185a6))) (q (q (w 0x196c33347e38336 0x199e05e84128cb7 0x4b6101812d0351 0xa2e14a828b07f1) (w 0xb8206dc0db0405 0xc7a1fcc21b0c3e 0x87a30fc4a30a46 0xb56275825d05aa)) (q (w 0x57c09047e587aa 0x4ca090c133026e 0x10ac21a415f806e 0x73c084819a8fcf) (w 0x1fae10087288fd3 0x113a18fc0e3063d 0x6cc36a47ed8316 0x8cc32047ef8142)))) (q (q (q (w 0x7142b047f18432 0xc3c18d8640838b 0xedc2b0430f8112 0x12a4090431b8772) (w 0xa2414883f48243 0xa46109825c8513 0xede08181cf0335 0x15820fdc42f03f5)) (q (w 0x84c3f88393085a 0xee604382d3042e 0x41c0c2810301ed 0xf543f2820a8fe7) (w 0x1fde25c83728feb 0x4521b9c3730ac1 0xc3427e411584ea 0xcd42d147f98632))) (q (q (w 0x9c408f45a38c4a 0xb8208fc2e305ca 0x69c10142918522 0x128c291831e834f) (w 0x84c11a87f0863f 0xbec05c84908947 0xb4c10984a304ba 0xcd42494523810e)) (q (w 0xc6018815e8ff7 0xbec019802d0265 0x9d43ef402d8062 0xc614583010c3e) (w 0x57e11a80430491 0xa2e227849f01e9 0xc3a1b9c44706e5 0x2dc2eb430f810a)))))) (q (q (q (q (q (w 0x7425183628baf 0x3f61ec80fc803b 0x6ea150c65b0541 0x196c20041bb8cb6) (w 0x78632d81e087b3 0x1bea0a4c65b0291 0x196c0aa44018cb6 0x1bee32d86fc82ab)) (q (w 0x3a004c65b0011 0x196c009400f8cb6 0x1be632d86f88027 0x3fa37ec65b0f89) (w 0x62c0e240ff8cb6 0x1e5c03f80be838b 0x196e147800a80ff 0x2a3e2c1ef089d))) (q (q (w 0x7de23b847303ee 0x24009800f0a05 0x1841d787b088ef 0x6c0a582028fbf) (w 0x73c227401b832a 0x1842b5414b8396 0x1ff611a82fa8ad7 0x16fa3ffc0f10b3d)) (q (w 0x1f4c17d48018e7e 0x1e7a401c0b30fa7 0x5f4024479f88aa 0x201e05e87fc900b) (w 0xb920f0c1e10881 0xd5413885290922 0x1ff21aac3010016 0x108c30645298172)))) (q (q (q (w 0x1841e880ce8ffb 0x1fa404c6310dda 0x1c342e2407f811a 0xebc202480b8b7e) (w 0x7c08f480d8596 0x73c0848194901f 0x1e963d280f48213 0xa42408c7bb0c61)) (q (w 0x224042830f07aa 0x2260b080f8810b 0x170a0b0c2190d6d 0xf94226429186a6) (w 0x1ade39f85fc861f 0x49e09383990279 0x20023e7c20b0f9d 0xf941fb4801836a))) (q (q (w 0x23420987f89027 0x205617282e1010e 0x65a40bc28906c5 0x1e6428048198402) (w 0x6a404484508f33 0x5841ea87ce8113 0x1cfa3e7c219042e 0x108c32f473f8142)) (q (w 0x195431783809037 0x16c4078864a903b 0x20861a985ca903f 0x1c7a138c2710c3d) (w 0x16c238fc42703ae 0xf8c1a448238ea6 0xd26203842d07ca 0x1f2a412c41b1035))))) (q (q (q (q (w 0x1a6c2b447cb88be 0x6042ca866b09ca 0x48c32f417f82fe 0x1a6e387876a8247) (w 0x172a413c1d7063a 0x20a641286090eae 0x20ae16082c90a65 0x6041ec839d0cbd)) (q (w 0xe761ba845b07da 0xf66272805d0b29 0x15dc08085590276 0x4ee2b4817f0da2) (w 0x3e414784ad05a9 0x6c417d8679100e 0x150426c867f0dae 0x101c1be85430a72))) (q (q (w 0x3e610b82d30816 0xc6407c81230275 0xe7433583c10e9a 0x7240a481e302ba) (w 0x10c42f0812b05a6 0x2ec05081f1033e 0xccc29940f98b96 0x18b2091c35d06b2)) (q (w 0x1e5c39f867101f2 0x3e641488250c12 0x192c09dc0eb0b95 0x3e641180f902ff) (w 0x197a0d8c0f10b61 0x8f420241e38f7a 0x4e432f83eb01fe 0x13c30e80950342)))) (q (q (q (w 0x77c0c081e300b2 0x3fe2f082f30df6 0x77e1a287850cf1 0xebc406816b027d) (w 0x1bec07f818100c2 0x70c22084610bc2 0x38c2d840ff88c2 0x3fe07f833502d7)) (q (w 0x70e2e581e702d5 0xc0c1f183f9063d 0x161c39d8451080e 0x145423d86af0a76) (w 0x1aec33883530cf2 0x192c33782d30612 0x1144080834883c7 0x161c0d1873b03f6))) (q (q (w 0x145423d80830a76 0x8f61a986790eb2 0x8f4338845502b1 0x19bc1ba879703c6) (w 0x18242e581f10176 0x3fc0e1866b0c96 0x3ac2e5866f0c96 0x3e641280f90b96)) (q (w 0x44407fc0a10341 0x2120e1c65302b3 0x70c41140858696 0x78e05d85ca8387) (w 0x1cb207cc0f90385 0x1bec37441c383ce 0x50609e814102ce 0x166211ec70f086d))))))) (q (q (q (q (q (q (w 0xb4c3ab82d5904e 0x8f40e4819c8607 0xd262318424863f 0x101c3bd439d875a) (w 0xf04386831f0a1a 0xc0c2da866d063a 0xe7420a82d3042e 0x18c43ab85be8607)) (q (w 0x1732181c4150606 0xc7e33f86910496 0xb4c04182e50a0e 0xfb61cf866087d7) (w 0x18bc33983eb0341 0x10541ba80ff0606 0x16fc3b7865c8607 0x17942cb43eb8eae))) (q (q (w 0xfac2b686310cda 0x724330841706ea 0x10402e8417033e 0xe7420a80a101a2) (w 0xb542df43eb8202 0x120216ac2d30eae 0x18c42da866d063a 0x173216ac39d05aa)) (q (w 0xfac16a85b301c6 0x105425e83030202 0xf3433a42d581f2 0x1d340ae84290856) (w 0x68c0e48149047a 0xb4c41341498142 0xfae390873c8607 0xfe61ba86070e0a)))) (q (q (q (w 0x10743fe83450711 0xe0c20383cd0c06 0x1e5c0a481010702 0x13bc15485810ba2) (w 0x15e41fc83f1013a 0x1c34286853f0dae 0x276412831505a6 0x2742cf83030a99)) (q (w 0x182c2fe87110bfe 0xb541ba80f9104a 0x34e18a80d2813b 0x1d5c2df87570b86) (w 0x193a0a4c09d05aa 0x5242ec4303882a 0x13c27f414981f2 0x16402784dc879b))) (q (q (w 0x1a943bb867887f3 0x10161a286a90b06 0x101c40e831f0a71 0x3fc0808375080a) (w 0x105433940ff8c9a 0x524326872b01fe 0x3e441282d5013a 0x3fe0ac8600813b)) (q (w 0x17140a4c1110341 0x13fa0acc0a10eae 0x1bb40ac86570372 0x56605084150076) (w 0x3fa16ac0eb0b89 0x27407c882502b2 0x13c093860281ff 0x6e40a480a50a02))))) (q (q (q (q (w 0x195a093c6010222 0x52616985ab0e3e 0xe9c1c785df0719 0x29416e84150292) (w 0x27407f81a10106 0x1d5c2e240ff81f2 0x44420a86570293 0x3e4412812701fe)) (q (w 0x6ec21240ff813a 0x19540dc83f9074e 0x27607c809d01fe 0x4a207fc22f04b5) (w 0x6840b387b9007e 0x1841d88521027a 0xa6c07f403f882e 0x33a07fc6c304be))) (q (q (w 0x1b0c07f823f007a 0x6ec01fc03f021e 0xec40308417084a 0x209417982dd013a) (w 0x3c42d6409d81f2 0xd9a093c64501ff 0x97c131827b06be 0x171a094c567087a)) (q (w 0x1a442ec86030496 0xc2417185070cfe 0x10541ce84170252 0x4f616982f308be) (w 0x70c093c417024d 0x5660d08083027a 0x16ba0b3c71d0701 0x1ac43c441b981e2)))) (q (q (q (w 0x3420e1c70d0377 0x4e622f84250272 0x16b409c80f10c89 0x67c0f380f9082e) (w 0x3e404e8159013a 0x4f40934139904a 0x27409c80830142 0x1c02093c82501f2)) (q (w 0x50209cc7890d4e 0xf5a09ec1110db2 0xe9c088813d00b2 0x27407c82dd024e) (w 0x105c09e803e824f 0x27409383b100c2 0x3e441282f305ba 0x27601b8362807f))) (q (q (w 0xe3c1c680270bbd 0x170a07cc1a1004f 0xf7a093c1f30d32 0x1afa09ec38d0446) (w 0xccc0094141878e 0x105c2fb4159864a 0xb8211fc5f9045f 0x101c3a2424b8a7a)) (q (w 0xf04170824b0dae 0xfe01f823e84c7 0x9ee14984ed0551 0xc7e0f986990b95) (w 0x4ac2f3435f8c12 0xa341fb403f807e 0x1a84403428d87f6 0x10ca1b1c2d30e1a)))))) (q (q (q (q (q (w 0x92c36b84070af2 0x92e1e5821b05c2 0xb4c1b3c7690b95 0x201c11a875a8797) (w 0xd641ae853287af 0x101605086d487f3 0x1abc23d88071029 0x168426884d7069e)) (q (w 0x10ce0c281f30356 0x120622d83cb0ce1 0x104c248810b0d9d 0xc3418c87f904ba) (w 0x1d1c3788706895b 0x12b426ec34f0466 0x182427fc0b7017a 0x8f432f84810846))) (q (q (w 0x186c169862d042e 0x74c22d8671084e 0x2cc3dd4501807e 0x194c28086710796) (w 0xb4c21943cb88b6 0x85c16984fe8867 0x8f424086c709ff 0x74c30d82d30c5a)) (q (w 0x120622d8671084e 0x7cc11887430355 0xb4c363856b030a 0x20c3c34501807e) (w 0x1f7c3e681850422 0x140405985218d8e 0x116c33881d305a6 0x194c1e5803f0902)))) (q (q (q (w 0x8d404387f48797 0xbec172837d0512 0x19fc35a84390ab2 0x42c2b785750aee) (w 0xc6410b86d10ad2 0x10e616983c10e9a 0xbec14482350fc9 0x14ec33f86d70aaa)) (q (w 0x21c04685390a82 0x10e4203850f06fa 0xb4c10b874d0632 0x166c30444398782) (w 0x34429a80830b96 0x18b403086ed019e 0xc7436b87aa8903 0x10e424045018eaa))) (q (q (w 0x14042d881d30c36 0x14f6169803f0782 0xb942ca80830f25 0xb4c240821709ca) (w 0x15642ba86b503a6 0x31a29fc0b30aee 0x14ec041855507b2 0x120410b837d0a1e)) (q (w 0x101c1e081d305a6 0x14f4059853f0a16 0xfc16985010b62 0x205a063c66b0782) (w 0xbec01b8087011a 0x19fc2ac81ad032e 0x15bc2bb84d90e36 0xf0416985690af6))))) (q (q (q (q (w 0xa240fb43d9830a 0x42417d867903de 0x19fc2aa853d8356 0x14e429d84d90e36) (w 0x19f41be83190a86 0x101c0c283c105a6 0x74c21c83d90852 0x19fc2ac853c8a73)) (q (w 0x15bc2bb84d90e36 0x14f60c282d30af6 0xbec33c82890015 0x130c264867f0ab2) (w 0x1ea416f859b032e 0x10a429c821b0a7a 0x74c169843907b2 0x122144c1850782))) (q (q (w 0x18b424581e509ca 0x1f340008263095a 0x654041808d06f2 0x15843798559032e) (w 0x15d42bb871b0cfe 0x4ac2b4857b0ade 0x61416981d30c36 0x13d42b841e5807e)) (q (w 0x12b42a082ab0466 0xb4c10b874d06fa 0xa221bcc3c103a6 0x186c1b086c703c6) (w 0x31c1bec03f088a 0x194c1e5866b08ca 0x2cc3b440c78cde 0xb4c04185c90196)))) (q (q (q (w 0x1eec38b82e48797 0x1da42c080b30d5e 0xb4c1e585c90e76 0x20242da43cb8cda) (w 0xf6440086b68917 0xfc06580b30872 0x10e431843d98f2e 0x1cec06587410166)) (q (w 0x15bc348879707b2 0xf6601f81d30ad2 0xbda272c1711025 0x11e41b68473046e) (w 0x122c0cb818709ca 0xc340c2810b042e 0x65c26682e50fd2 0xf64041847f05ce))) (q (q (w 0x1c6c33f86b50ab2 0x15ec2b785750aee 0xf2c1e085690a02 0x1e5c01f81d305a6) (w 0x32c041850e830f 0x1bb440483d1042e 0x2f41bc8810846f 0x8dc14480b3016e)) (q (w 0x19b41e085010b6a 0x1e5c0c38407084e 0x61e1b0803f05a6 0x8de0df846308b2) (w 0x1732173c4170cc1 0xf2e30581f30d32 0x8de063823705cd 0x32c01d80c109b5))))))))) (q (q (q (q (q (q (q (q (w 0x20c04585ab0dda 0xbdc3f8862687a3 0x1abc35287bb05ca 0x160c0598319061a) (w 0xd4c05a80b90b02 0x171439d87690d2a 0xf4416984270c26 0xfc0e984590cae)) (q (w 0xf661f9850a87a3 0x195c1e881490c01 0x8dc32a81bf08b2 0x39c2ca40c7818e) (w 0x8de1cc865e8293 0x14d432f80590225 0x1740a44113846e 0x31c08985cb019e))) (q (q (w 0x1fdc27d405d836a 0x1344109834f0696 0xb4c0d584330b42 0x44e0f98427030a) (w 0x11ec26f85290035 0x134426b86830d8a 0x166c2a781f1010e 0x125211bc18505a6)) (q (w 0x6ac0ca861903de 0x136438d8685029e 0x6140e9851d0a2a 0x138c38d801a829f) (w 0x1dac186816087a3 0xf44288857b102a 0x44c05e80b709ba 0x6140e982d303e6)))) (q (q (q (w 0x18b411b85ca8227 0x74c30d83750256 0x1fda11bc03f0c12 0xd3c1a584fb0fc2) (w 0x7cc0d585a109a2 0xfce0c282d3084e 0x5d417e84a70219 0x11ec26f81950cf2)) (q (w 0x134426b86830d8a 0x2342e5854f03e2 0x74c30d83750256 0x19ac05981850cde) (w 0xbec32d8678821b 0x166c0cb84c30cfe 0xb4c18c830d021a 0x61433781d30c36))) (q (q (w 0x8443a541758166 0x53c1e388030f52 0x21c046810d00c2 0x116c335817508fe) (w 0xb4c05983f30ce2 0x74c30d837506c2 0x8dc1d4803f0c12 0x53e063866f00ba)) (q (w 0x111423285210901 0x120c2d881d305a6 0x90401f8609030a 0x31c337805d046e) (w 0xa3c1aa42fd829e 0x19fc36b82fb0cf2 0x187426184cb0056 0x24c2cd847f032e))))) (q (q (q (q (w 0xb4c3e68083013e 0x16c40e9861b06c2 0xbf40f181850906 0x1743048237029e) (w 0x176063803f0cde 0x106c3cb83f30b75 0xdd401f82d30ed2 0x1e620a7c5c10166)) (q (w 0x167c0658093013e 0x1e5c095811303b6 0x18a211bc1bf084e 0x6fc20b82370f76) (w 0x1c2a11bc375007e 0x1b142bd858909c2 0x2f405b819707a2 0x109c0e9818503e6))) (q (q (w 0x24c1e680ce85fb 0x16d40df80cb013e 0x8dc30681850906 0x31c01f814f0836) (w 0xf2a063c05d08b2 0x116406386730836 0x20c3e6405d80ba 0x13bc154825c818f)) (q (w 0xd8c0ee84290922 0xc541258217047a 0xdec3d4414f85a6 0x1b1434281dd032a) (w 0x7760c2831503a6 0x19e40d6828f0139 0xd9204ec2d305f6 0x6b6293870703b2)))) (q (q (q (w 0x170a0ecc05d02fd 0x19e211bc64f0ed2 0x173c1aac76b07fa 0x8dc18a822b01d6) (w 0x1832115c2d305e6 0x195a11bc6010d36 0x8dc069847f029e 0x8de18a81d305a6)) (q (w 0xd5618a834506a9 0xfc0e984570455 0x1d04312422b8166 0xfc3cb81d30872) (w 0xf0428085a9013e 0xb4c32185050c92 0x19fc3e9409f807e 0x8442df856f0762))) (q (q (w 0x98c21c80590f52 0x17142e485b70782 0xfc0e982d301d6 0x30404f83150f2e) (w 0x27e11580b30186 0x17fc32182890c91 0x2760c2809c8513 0x1ad417180870b76)) (q (w 0x15bc2ba84d90cfe 0x98c3d4821d0af6 0x1e5c2e483c10872 0xfc0e9831501d6) (w 0x2cc07585c505a6 0x11a4222809f0512 0x76402e80b30456 0x191204fc797007e)))))) (q (q (q (q (q (w 0x1fc23a421d882e 0x3ac3b580350aea 0xc540e982d3090e 0x6541bb84348457) (w 0x98e362868509f6 0x189411ec4ff0479 0x5b408c813f00c2 0x134410186eb0356)) (q (w 0x109c0f9826309c2 0x17fc321864f030a 0x4663cb81d305a6 0x184066808308fd) (w 0x4fe0df81d30c62 0xd543b586e50455 0x74c11b813f068a 0x46418a8797007e))) (q (q (w 0xfc23483ad0836 0x27c0ec81bf00ba 0xd8e2118644827f 0x108c1bdc0eb0b8d) (w 0x13bc2b8436386c6 0x12b413182ab0466 0xde410b874d080e 0xf040c281d305a6)) (q (w 0xf2e3dd862486f3 0xa2405b80bd06f2 0xfc2ff86430c92 0x1e2c40542898f2e) (w 0x15d435a82e30106 0xb4c2e483c10f52 0x3ac18a81bf007e 0x115c1b1828905aa)))) (q (q (q (w 0x6fc04f813f088a 0xd5204fc1d900ba 0x193209fc1d30456 0xa2602e822b8e5e) (w 0xbc259409f813e 0x1ab2017c23507ae 0x106c0ec42d58d92 0x2cc1f9830286ab)) (q (w 0x27c0ec803f06ea 0xd5402e85ff0f2e 0x4ac08983ca86c7 0xfc1ba81bf0606) (w 0x76402e85ff06c6 0x1761aa8797013e 0x162209fc13f0c19 0x7cc3a4803307a2))) (q (q (w 0x21c0c280e903be 0x173c18a81d308fe 0x1e5c095813f01d6 0x17401f8375082a) (w 0xa2404f81d906aa 0x1760f887c68067 0xf8c239409f868e 0x4fe152825481d3)) (q (w 0x76618c830d08e5 0x2052144c0b306cd 0x1a9417b82330946 0x16042c1830d0d5e) (w 0xd4c34a80b50172 0x172c05ac7690ee6 0x6d414487bb0c5a 0x19bc0e9861b05a6))))) (q (q (q (q (w 0x98c26840b9807e 0x74c16983f30356 0x6d60f98185084e 0x74c169823d0225) (w 0x79417e423d884e 0x120406385210cd6 0x2dc05e823d0c5a 0x120c2d881b50166)) (q (w 0x109c05c8609030a 0x74c30d812b05a6 0x2e6325803f0cde 0x6d605c841f0ce1) (w 0x11ec29185291029 0x135c1a8834d0d5e 0x7c434687c709a2 0x172c0e982d30b36))) (q (q (w 0x19bc30d803f03cb 0xb543aa423d8c12 0xa843ef4263830a 0x1ea2144c2cb0ad6) (w 0xf1c0f8868d0dce 0x5d423f810d0b96 0xa24335837d0ca6 0xcc11e862d0902)) (q (w 0x16c405c867103a6 0x19bc0da860904c6 0x2e632582d3007e 0x1824086c61b03c9) (w 0x5d601f866f036a 0x18b4063859b0b95 0x6d430480b902ea 0x2e601f866f03a6)))) (q (q (q (w 0x31e3b586930e91 0x420984e90359 0x1454296809d017a 0xb4c0ee824b09a2) (w 0xc5423f808d010e 0x4ec05c409d83a6 0x5d61ac85328173 0x2e40d6c1bf0739)) (q (w 0x10940c384a4836b 0x61e05c8033037e 0x6d40c384150171 0x1a5c28d854e830f) (w 0x6fc1f68424836b 0x61e05c8033030e 0x19420eec41b0171 0x53c23f41e5882e))) (q (q (w 0x1e5c301831503a6 0x2742fe414f807e 0xfc322814f013b 0x2e4019869f0f2e) (w 0x6fc20e8118829f 0x4661cf8375007e 0xfc3cb841d046d 0xfc08c809d06ea)) (q (w 0xcc0a7869f0f2e 0x44c327409d8172 0x17fc34f8625082a 0x2741bd87970256) (w 0x105c01f80330172 0xce0ee81870172 0xce01981870455 0x109204ec69f0c4d))))))) (q (q (q (q (q (q (w 0x1e9204ec09d074e 0x12ac1e283e50932 0x156428985d7100e 0x14340e884d90cfe) (w 0x1e1c08585110a0e 0x85c16986cf05ca 0x2e639c81f3030a 0x16f2085c31f0ce1)) (q (w 0x6412441138e4e 0x72c26c84f301ee 0x1e1c288850d039e 0x3de0c286cf05ca) (w 0x66408f801f05c9 0x153a00fc6c50d5e 0x172a08cc3470bf6 0x61e268814f8a9e))) (q (q (w 0x80a08cc0bb0231 0xac412e41dd890a 0xf943d2422b8922 0x1bd42c284ab0ab2) (w 0x104c24e81f30d52 0x13442c08088846f 0x9b422383f4847b 0xb840e784fb022a)) (q (w 0x6c1c9854904ba 0x201c17d8491003a 0x1a0c2ac847b09be 0xb4c0d584d509ae) (w 0x61401984310256 0x1b141a5834f03e6 0x6e01f80870d5e 0x111c12284f107e9)))) (q (q (q (w 0xb8427d827504da 0x12440b0820b04ba 0xb4c00d80bd05ea 0x1abc1a5834f030a) (w 0x187a00dc03f010e 0x6c17282e30426 0xcc21882d30d5e 0x3da00dc34b069e)) (q (w 0xbd40b082450456 0x14540d585d7100e 0xd2c00d84d109de 0xfc0c282d3069e) (w 0x156414e401b83e6 0x144c04484ab0b0a 0x7600084a903e6 0x1564126880507f5))) (q (q (w 0x9b400e84d509e6 0x1f3c12e82e104ea 0x122424886af030a 0x72044c08d078a) (w 0x22415582330dde 0x2dc05e812b05a6 0xfc04681f30b42 0x8dc254842d047a)) (q (w 0x614095808d0002 0x2dc05e8739007e 0x6aa044c1f30b42 0x147426c871b1032) (w 0x19e207bc1850cf2 0x9c417141158ab6 0x1e7c2d8422b85ca 0x208433885cb01c6))))) (q (q (q (q (w 0x8ce325833f0066 0x8de19183310a65 0x8f632587630c59 0x92e0c285dd0229) (w 0x22601f808b0111 0xf8c2a884d30039 0x4ac18582b5055a 0x98e1ea81f3007e)) (q (w 0x18220f5c1eb0f89 0x78c12542719036 0x4ec01f823304e2 0x174c407819a83c7) (w 0x932119c6c50d5e 0xc4136817d0092 0x156412e84890e1a 0x12441e286af09e6))) (q (q (w 0x1e7401784d109aa 0xcc218812b05a6 0x21c0c2834b069e 0x22c00d8217011a) (w 0x117c10e402f807e 0x171a018c1e30066 0x92e0758049882e 0xc6018824d83c6)) (q (w 0x74131846f09a1 0xad41b2401d8432 0x13cc29683d50552 0x44c28686af0032) (w 0x2f416982e50d9e 0x6615b80f7016e 0x3de2ff81ad0c0d 0x1424089c1bf0849)))) (q (q (q (w 0x20c0df80ca835b 0xc40d642638166 0x106c30141ad83c6 0xb84158861e8513) (w 0xa7628384ed048a 0x1392152c4bd03c5 0x91425584f50aba 0x1a0c15883c30a26)) (q (w 0x85c248829d04ba 0xbc00d80bd05ea 0x10c409582d3054a 0x23404580870066) (w 0xd3c1a2803f0f2e 0xdaa00dc1ad0696 0x6c34f86250b46 0x78c019833f068a))) (q (q (w 0x6e01f808b0062 0x6140f982630229 0xfc0f1841b01ee 0x22425e402f8036) (w 0xbc00d879703c6 0x168c1ba81288037 0x6fc34f809d0c4a 0xbcc01783f10036)) (q (w 0x1114018803303c6 0x6e126803f0116 0x18a2017c3d50415 0x44a019c4170d3e) (w 0x78c09580b9094a 0xfc3cb801b0062 0x72044c2a5035a 0x77c00c80bd016e)))))) (q (q (q (q (q (w 0xb4c0448345056e 0xfc0d6801b0256 0x78a00cc2a50f2e 0x176400c80310066) (w 0x4143f9401983c6 0x761ff82f88037 0x1b32018c4170bdd 0x6a019c107042e)) (q (w 0x144428384d9038a 0x22636582e2807f 0x664082802f007d 0x614288871b032e) (w 0x110c1df851e805f 0x12ca01fc30905be 0xb8a04ec11d046a 0x194205cc2d30376))) (q (q (w 0x70a07bc39b0742 0x103c369411385a6 0x41c10b80330333 0x6b610281608067) (w 0x2ec1a981ff0229 0x2f408e801c822b 0x4560c28114803b 0xe3a08ec3e508e5)) (q (w 0x208a07ec38b01fa 0x105c09d864b0ff6 0x6ec20b862c8377 0x1174230817e8377) (w 0x105433141bb8376 0x19143e585ac8387 0x180c08a85c6838b 0x17dc0dd841b0386)))) (q (q (q (w 0x6ee0dd865f0376 0x11741e987c10eb9 0x4642dc42058742 0x139a105c5e9030a) (w 0x27c2e2424d820e 0xb4c01982638c02 0xefc36d824c853b 0xb4c131843f08ba)) (q (w 0x614302424d88ba 0xaa40af819502c6 0x1504277871b0dae 0x85c1c184bf0a86) (w 0xa963cb82d3020e 0x1c6c0b3840f0329 0x58c1ea8511056a 0xecc27782a902be))) (q (q (w 0x41c10b82a5097e 0x21c046879705a6 0x93414e81c904c6 0x59e0dd841b045e) (w 0x170a126c3350d75 0x712131c5ff022a 0xb4c019808b082e 0xa9619a85ac853b)) (q (w 0x1c6c0ca81850c05 0x10f41df851f0a86 0x22c0838417054a 0x8741698033042e) (w 0x106c22e829d0392 0x17120b3c1bb02ce 0x180420a8657022a 0x59e117841b02ce))))) (q (q (q (q (w 0x27e301809f0b8d 0x59e018820502cd 0x1b5c154815f02c5 0x58e10b82d309ea) (w 0x46c102c4230c11 0xfa423681730262 0x141c33f802d0826 0x21c046803f0e1a)) (q (w 0x197c25a82d30066 0x6540e581c90212 0x85c2a081e9081e 0x199430d81630996) (w 0x1a04154403f820e 0x112c1c483e70472 0xfc2298671068a 0x7a420784070212))) (q (q (w 0x58c2c384cb0a82 0x85c30d866507e2 0xb4c0198087011a 0x72425f8186807f) (w 0x53a084c185042e 0xefc28f854309b2 0x18240c281090886 0xcd423082170846)) (q (w 0x22c2d8803f0c96 0xfe32f82d30066 0x145435782af0ba5 0x5fa084c51909e6) (w 0xcd406f413182ce 0x4c4230803f0ca6 0x6ec0b385f90be2 0x197c1ca838c81bf)))) (q (q (q (w 0xf4c16981470202 0x22c230803f0ca6 0x4c406f85f90b62 0xfe0dd81670be2) (w 0x141c34883450fd5 0x22406fc2d305c6 0xb8c288871b0336 0x106c303408985a6)) (q (w 0x191420d809e8263 0x12dc33f802c813f 0x105c04f41478922 0x53e20b85ac813f) (w 0xcd42b387630c51 0x1d8c2b34163882e 0x27c01f816282cf 0x66c0e885ac82c7))) (q (q (w 0x41c17185110e36 0xdc4166859282e7 0xc242d6862901da 0x105c32882d302e6) (w 0x4a20b1c09f02c6 0xfc1798415066a 0x58c045814f013e 0x58e20d820a8253)) (q (w 0x17a20b3c33502cd 0x5ce2dc81150836 0x106c2f4859b0b71 0x17b40b3859d03a2) (w 0x17b20c3c5eb02c6 0x167420d820b02ce 0x4a42f581870116 0x15f43104129807e)))))))) (q (q (q (q (q (q (q (w 0x92c10e4167876a 0x4a6094818788be 0x46c39184cf0351 0x69c33c419b83de) (w 0x130c362867f09c2 0xfa40a58195098a 0x41c0bc82d3003a 0x19220cdc19b030a)) (q (w 0x54c28c41a78e6a 0xad415682f907c6 0x1e5c169849100fe 0xb20a9c30b068a) (w 0xb20d4c4b10a2a 0x16242c184b70d4a 0x112c1f280e8805b 0x73c0e58407005a))) (q (q (w 0x6a429d84bf0702 0xc4c18580eb02a6 0x66c0bc82d305be 0x1e5c1a2810702ce) (w 0x80a016c08d010e 0x105c32e40e989c2 0xc6c00d80be82a7 0x41401a80eb09b2)) (q (w 0x1d6406f85110a0e 0xc241718089098e 0xb4c0e481cb0882 0x3a201ac797068a) (w 0x6140f980bd003e 0x2263cb82d30c06 0xd404481df0975 0x2dc25d408982f2)))) (q (q (q (w 0x72422083090eb2 0x943d140bf868a 0x3f433c805b004b 0x130c108867f071e) (w 0x62405f81970f0e 0x54c20d84170112 0xe941a2837505a6 0xd410140898062)) (q (w 0x2f405b801f09c2 0xb4c0c281f303be 0x106c2fe40358f2e 0x17ac3158179006a) (w 0x71201ac3750112 0x16ea044c1c903a2 0x1384101857303e6 0x2fe22282d30466))) (q (q (w 0x37e14481850039 0x3f433c80210049 0x130c108867f071e 0x2fc0c481970f0e) (w 0xb4c32e817901be 0xe9420b80890836 0x861ba80350f2e 0x17fc1b782a70f4d)) (q (w 0x155410181f30892 0xcfc3cb823309c2 0xc1405e80b702f2 0xd4c2e481790b76) (w 0x105c20d80890042 0x8601a837505a6 0x106c2fe81150b7d 0xfc09485d90042))))) (q (q (q (q (w 0x1632010c5d902e6 0x3cc05980c900be 0x106c25d811903be 0x87a012c0830322) (w 0x1a44380845107c6 0x124426f84eb0cfe 0x6140f9801d0406 0x5e4012841b0976)) (q (w 0xd143cb82d30e6a 0x1722012c1630e66 0x16b201ac131022a 0x3f412886450dbe) (w 0x168405980c900b6 0x106c20b84bb03e6 0x7240e24089874a 0x19dc00d8194817f))) (q (q (w 0x1a4418d83730d8a 0x137c27083e90d06 0x2fc1828203017a 0xd4c2dd818503e6) (w 0x106c01a81790112 0x20c1ba82d3082e 0x1e5c043808d0116 0x105c3148173004a)) (q (w 0x1764094803f0042 0x8620d87368037 0xf8c14b82b505c5 0x73c0e5811b005e) (w 0x80c28983b508a2 0x7c27084d10b02 0x7cc0ef801d016e 0x54c0bc8021030a)))) (q (q (q (w 0x1e5c1a2837505a6 0x5c07e401f82c6 0xbc172811f0422 0x7cc2d0801d016e) (w 0xb4c20d85ff030a 0x191c30785ed06ea 0x175200bc625074a 0x863d383f704de)) (q (w 0x117c00f8291002d 0x7e20b8628802f 0x98a00bc025002d 0x1c403540258836) (w 0x135423e8165025e 0x12341f2811b0a26 0x5e41f484130296 0x5c012403583e6))) (q (q (w 0x4a42ec801b08be 0x8200bc22f007e 0x143438d8559076e 0xd2c11581790a22) (w 0x90c172401b869e 0x156436b82f70fb6 0x130c26484cb0cfe 0x10f40e483bf0fc6)) (q (w 0x196430b82d3038a 0x37c2ed81e102ba 0xcd41b5833f0cba 0x861b082d301ae) (w 0x16b414481850d59 0x7440f986b2804b 0x5e42d68289004a 0x27c20b80210cba)))))) (q (q (q (q (q (w 0xb408940218bb2 0xee40c2807e804b 0x19fc07582e10cf2 0x14b429582350d5e) (w 0x1e5c16987890272 0x424380402d868a 0x574248814b046a 0x78413d825d0972)) (q (w 0xc2416f83130616 0xb4c01685db0b5a 0x191432c87970116 0x842ec8417034e) (w 0x52c33481dc80d7 0xfa40f081f302ba 0xcfc06f85db0512 0xcd41b8836b054e))) (q (q (w 0x1e5c043808d05a6 0x19742d681790cb2 0x84045806b082e 0x1492010c0310bb2) (w 0xc4c185815f0552 0x10c38c406b85be 0xd0c1a081610946 0x14bc03582e106ca)) (q (w 0x155c2ae86af0de6 0x21c15b82d30aaa 0x13b4081814680e3 0xf8c2ea825d09ee) (w 0xfec189830b00d6 0xb4c038802d0f4e 0xadc3cb81790862 0x1af406a4025804a)))) (q (q (q (w 0x5e41a28025076a 0xa4c1f1875e804b 0x61c010402d8556 0x5e00b803f045e) (w 0xaec0ba40218276 0x18b419a836b047a 0x5ac338864b08aa 0x1ae00b80210b96)) (q (w 0x812038c17506d5 0x17e403585cb022a 0xb4c00d406b802e 0x1ac32f401b8862) (w 0x934325406b802e 0x7240e885b10042 0x8600b86710bf2 0x197c00b841d0ce1))) (q (q (w 0x47419d407f802e 0x2e410083130616 0x72c0e7802d068a 0xac43b280f48113) (w 0xdb4279849f0426 0x8ac1f2850d0296 0x10c41a9834b0036 0x72c0e781d1005a)) (q (w 0x5e416980330112 0x1f3c21687c88037 0x2dc01782e50456 0x6140f9801d0b42) (w 0xb421884230c12 0xb4c019808903a2 0x1ac03f801b02f2 0x17e42f8803f0cd6))))) (q (q (q (q (w 0x197c00b86650c36 0x1ca40cb401b802e 0x137c27086910d8a 0x19ac0bc85e30406) (w 0x17e42f8807f0036 0x1fc4108017007e 0x1acc0cb401b802e 0x27200ec18503e6)) (q (w 0x45401a802f817a 0x9c40bc802d05a6 0x19940c881930042 0x19ac2f8806b0c36) (w 0x6c043808d007e 0x113a010c0170bf2 0xfa41f281950206 0x13e40fd84510e52))) (q (q (w 0x138433f86910d8a 0xd4c0fa820309be 0x23404385cb02f2 0x199430d85f10cd6) (w 0x1fc01f802105a6 0x8600b85f90036 0x542016c3b30281 0x2b40cf40338742)) (q (w 0xeac1ee403583ce 0x1e04116844102b6 0xbac13f8425070a 0x1fe22f832d087a) (w 0x171a044c7390b89 0x12ec20b808b8e72 0x16e204ec5d90836 0x3ac2cc409f8e72)))) (q (q (q (w 0x1d3c3f780b981e2 0x6f420240bf8fde 0xac4022864081ab 0x19940f1801a81af) (w 0x1fbc0d8401b813a 0x18243f7882281bf 0x42a074c01b013a 0x362074c0e9013a)) (q (w 0x92206cc2b1008a 0x4ea06bc24501ae 0x1b8c41140fd813a 0x3a407e864b08aa) (w 0x1c200dc09d0036 0xd743bc407181de 0x8f40388237013b 0x1c632584550c5a))) (q (q (w 0x3a632781270bfd 0x3fa05fc0bf002d 0x2fc074841701aa 0x9433540bf802e) (w 0x6c2fc806b007e 0x37c1af40258be2 0x2fc3258671004a 0xfe09d8415004b)) (q (w 0x9401f84150c95 0x3340628116804b 0x106c29881a10e4a 0x6c04182f3037a) (w 0x2142d0403f802e 0x1abc403879705a6 0x36c26f84e10cfe 0x197423b8179050e))))))) (q (q (q (q (q (q (w 0xb4c3d986590b5a 0x18a404f81f30106 0xc8c19882890cc6 0x10140d08387087a) (w 0x10943818033082e 0x20c16e803f037a 0x5c012845f0036 0x1b8c0b54017882a)) (q (w 0x5c01085cb004a 0x19c43f7835e8037 0x5c012801b08aa 0x5e00b88230042) (w 0x5c20b86590031 0x6e20b86588033 0x6433281e3002d 0x1cec1a986e0802f))) (q (q (w 0x81c10482f68033 0x9600081208043 0x61408381030929 0xb6417c40338f2e) (w 0x123c048403f8696 0x208a035c797078a 0x38c2db40858146 0x2143b6864a8123)) (q (w 0x9ac10687b4810b 0xb1c00780090026 0x124c1b880ef07c2 0x21204fc461065a) (w 0xac1de4085882e 0x2fe25080f48057 0x21600b80850c75 0x212062c6b30f7d)))) (q (q (q (w 0xb5c0d84085882e 0x158c18340cd8bf2 0x3560ff80bb0d12 0xe4206dc05f04a9) (w 0x4dc10883bf0202 0x5ec023876507f6 0x37e05b8666808f 0x16b4074c0e30b8d)) (q (w 0x40622f865e81fb 0x1b4a06ac35301a9 0x41c10b81a50822 0x42608d87d88207) (w 0x13f43fc831100d5 0x1132035c7970826 0x1c6c348857b07b2 0x6140cb801d0986))) (q (q (w 0xcc0ca410b884e 0xce0c284d90e36 0x1b32089c273079d 0x1e3a082c1050432) (w 0x7341b6411586b6 0x7ac174411983aa 0x7cc21387c2823b 0x11e15c8046823f)) (q (w 0xb621584290059 0x18da090c1d30405 0x105c2814127882e 0x3400380110253) (w 0x8c438940078bc2 0x84c1e3867a801b 0x4be18684368023 0xbaa008c3190021))))) (q (q (q (q (w 0x4a42994137865e 0x1c130826504d2 0x24604880148253 0x4a209cc0a705dd) (w 0x1bf400980098012 0x3bc1b883590586 0xbba0a0c45906d6 0x19c2014c7950052)) (q (w 0xa7c03a41478b82 0x5e4090407580fa 0x54619587d48297 0x54e23183a10849) (w 0xbb209cc2270271 0xcbc3d6415b8652 0xafc09f873082bb 0x62c084405b80b6))) (q (q (w 0x4fe05180c88213 0x26604c80ab0251 0x3942c880e70b85 0x3960a485ca8157) (w 0x57e31d80170c7d 0x58611082c504b5 0x754101814d0869 0x80c351876a829b)) (q (w 0xb6a0b1c1f303ae 0x23408240218042 0x1dc0b4806e820b 0x39c2c9406f80fa) (w 0x26e04d82ec82cb 0xdc40b3c2c908ed 0x18da08ac357022a 0x45431e80170146)))) (q (q (q (w 0xd5a08ac33508be 0x5ce00b863d0202 0xdc20b3c2c102cd 0xcd40b981670202) (w 0x197c08a82ec8203 0x40619a81010c6e 0x4042c980e70b8d 0xd2c1a781ac8203)) (q (w 0x59e15087b0822b 0xa620b9c1990d99 0x138c09641758642 0xb9c337412d89b2) (w 0x61e20a846882f7 0x7340f6837f0fcd 0x55615181548313 0x71a0b1c31d02c5))) (q (q (w 0x646217818b03f2 0x4b638d812d0dfd 0xeea084c18d0211 0x1d8411f418d8502) (w 0x169400b85a68327 0x40c2068172832b 0x59e16581668207 0x40a0b9c0f30b1d)) (q (w 0x145a081c217020e 0x1a141f54199830a 0x8fa0cdc3c10a76 0x8d429241a5837a) (w 0x6d42cd834d06a2 0x1760c2879700ba 0x6520d3c1f30215 0x23c347419581e2)))))) (q (q (q (w 0x16040e986af03be 0xb4c3cb8749018e 0x4240d7408f862a 0x1e0a084c7970356) (w 0x17426883190426 0xf3a02ec2d30afe 0x151c0a1816f018a 0x9d414a84b90a96)) (q (w 0x10d43a3844d0602 0x15ec2c4876b0c22 0x6143cb8427025a 0x31621881f303a6) (w 0xc94004c00f0011 0x22007c33302b2 0x1d2c39e40098026 0x22009c3190436))) (q (q (w 0x69a0acc327066e 0x27400741a783a6 0x65a04ec4590282 0x75c0c2876b01ba) (w 0x26e197809a81bb 0x8fa0a0c0a305e1 0x28411f40ad815a 0x65e0e9847e8143)) (w 0x8fa05fc0bf04b9 0x68411f419d833a 0x67e0cf823e8343 0x54c0a9047d)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(1,954862087519248519),(2,1026937826452086931),(3,163),(4,14631420108),(5,2555846082366163931527589801771038),(6,1044949476249313351),(7,123709890871453),(8,114860497212371975625351241),(9,37783433377473435775156301),(10,702641815212294172),(11,16979255381),(12,14094852773211485233174),(13,2039915),(14,4685743240939995267092),(15,16711745608),(16,119998505593084561550655492),(17,8154397711225463095432),(18,6003756667088091475635693833732100),(19,8560320691077555454101),(20,1049455824588808340),(21,51178016225478991900676069276831260692),(22,37783470270965980770877486),(23,26297162171439285639913479),(24,16711483432),(25,589386673542727774707744133008072867201028),(26,1139527816062607517),(29,12349243527),(31,1540300897656692758),(35,911223011752752159996109987857),(36,2039838),(43,7674750854955835465861),(45,7637857377803532640389),(46,2535563670042060155518162037022751),(52,38388006967750141495722032),(53,2535563671855190644012429787316228),(55,7674773355910401163398),(56,1148557009844174920),(58,932341889620869256),(63,1139547610023633080),(64,10404368998033204142103),(66,139103723847767),(68,8412287309745652146231),(69,1035897739122745399),(71,38388006895679902000275484),(72,85771705958532),(76,99516339626118),(77,123709353599123),(78,1148554809278275741),(79,139104395993301),(80,10537312308),(84,14295408692),(85,15033663632),(86,117108525670452),(88,15385147574503101579341),(90,172884213733421723996520405304915253436447),(92,1278049),(95,2150173129678328833665701966479376),(98,4686036006251989999657),(99,38388006895682650913603639),(102,9445872512798751989812),(105,38388006895679902000422967),(106,69824827285535),(107,3657476037802967013552518815928230494878187526),(108,2292140091872566547532887208828933),(109,936859236700815505),(110,114859316629765052525092893),(111,14647106643980540108804),(114,2031760),(116,1884189),(119,140752589652175),(123,136905372803172),(124,70126147101307335622434980),(125,26643038307),(126,1884316),(127,15436316769),(128,139103657795741),(129,3726625148993387438100),(130,25692699261630871540932613),(132,767554863178799545422083964932),(133,314474553079592963810383011860),(134,614056042328513177039824937013),(137,13429734148748914237484),(138,2576128491667288976621953020477446),(139,1026915284316102788),(140,2576175536713622981926657091674158),(142,1000287590490664064107285938198),(143,38388006967745190941876272),(144,1441220604396478512),(145,9408956494009484419229),(146,125908377215123),(147,16711843924),(148,9798992004),(150,15975159623998408925225),(151,14020088513048997437500),(152,136905304703030),(155,123709353918621),(156,14295834757),(157,2031713),(158,623994323909329221329681359012),(159,117108525678728),(160,117111747322013),(163,2080894),(164,16644177951),(165,11806479219254102499369),(166,14020966716627682312237),(167,16711385116),(168,1153054010859233485),(169,1121528813736173752),(170,5192920853160968408155732638793927),(172,139103053717710),(173,120410818715796),(174,15101239453),(175,139104865665236),(176,8892375595753301155976),(177,4686035991408582983709),(178,15436218399),(179,77380144830938617283666056),(181,16644276255),(185,100065222598710),(186,1031448024424554697),(187,136348636864561),(189,2064508),(191,2031840),(195,1157563659411390688),(196,572025879401029680),(198,1135037413527888044),(200,15385156547615750807578),(201,12349120564),(202,1139528367697264737),(203,563000536660877332),(204,1387177408398270484),(205,15385147569556373078084),(206,103366442385460),(207,103366442254388),(208,101166076821556),(210,16711622708),(211,4686036006801745813524),(214,262470492295739760873408970758),(216,16644276321),(220,131951865233505),(225,16711991422),(236,2535563671855448907461402672087084),(237,4612235505416387600413),(242,16711975012),(251,144295676237479092629783422816950273032236),(254,101167217647749),(263,896305396087570564),(270,16711942240),(285,7674777890300112208007),(287,1474612),(293,2039905),(302,15053020595190753755202),(312,2031670),(324,16711991350),(325,262472304688200871703243620368),(326,1657386792527716400),(332,125908847075529),(360,1153054010859307153),(371,16913473660),(386,4685743240939995267094),(387,115465033918152339079282710),(391,14093884496544566591535),(420,1121528813937500344),(431,1116992771669549141),(436,1013431976714641553),(438,2576128491667288936085707345477676),(469,1153058409979388088),(495,1135039063399170237),(500,1823994134176776196),(508,1148554259522642124),(512,9298240004618901356740),(568,14352044320389790793794),(569,262470492037476332793191841836),(573,3514711),(585,1153054010859290825),(587,3350811),(604,14942340130748496445506),(605,16711598134),(607,15385039458423552778281),(608,136349979156614),(620,3547447),(622,38388006850642805812437047),(625,3547457),(633,3481929),(638,14610298737421724516418),(645,1711436586065690677),(666,136351724003460),(667,563012082606710825),(690,4686035992508094652447),(703,1396163716932083743),(717,3210003715043230998548),(731,80273342496798),(748,2039934),(755,12415565864),(761,136901613240372),(762,1121512867863625780),(778,14020097521898996146236),(831,3383639),(833,3383607),(834,3416445),(835,1445725307562344510),(836,12655038443398636167190),(837,38388006882169101574660118),(840,3383679),(841,3137917),(842,4686035995259021262879),(846,139103322153141),(852,1720444884831944759),(853,1835104),(860,3137857),(864,16980287645),(866,3416373),(875,3514709),(878,1117025213370474697),(885,1396185707164614694),(891,1026937826451816580),(892,7859141737249185743005),(894,1013429776953188487),(895,1387141674270367780),(900,1711436586065731629),(906,1711436585126027349),(909,3547445),(914,101167217877140),(924,572004987136565279),(931,1720444885033271351),(936,12349145109),(937,2031645),(947,4686035992510107738141),(948,4686035992509906411542),(950,139103322153108),(952,1720444885033402430),(953,1720444885033213983),(954,138553901416509),(958,1153054010859307209),(959,1387141674270367764),(966,125908377215124),(968,117110337675414),(971,67),(973,1396185707164614678),(974,1396185707164639254),(976,15385134050509878386741),(980,1711436585126035509),(982,14765695133),(983,110510986133639),(985,12349243415),(987,136903493329060),(1000,1945624866401779772),(1003,12544240880419607224340),(1005,1657386792527724585),(1006,1441214007326769193),(1008,15385147574503235821645),(1014,14905446623357811671084),(1015,139100503318685),(1020,119688268305299409180672066),(1023,100066027905078),(1027,12617964804669790674951),(1037,2031799),(1039,16644833436),(1041,2031772),(1042,183),(1045,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8fa0d1c1a3047d 0x29411f4095812a 0x2be057823e814b 0x8fa087c10f047d) (w 0x44411f41a98366 0x6ce0c781c08223 0x8fa0dac1e7047d 0x1411f41bb8e4a)) (q (w 0x6f637c823e800b 0x8fa0e0c69d047d 0x7f411f41c58f6e 0xe0c78002838f) (w 0x8fa0c7c7ef047d 0xd411f40f981f2 0x26604c823e806b 0x19c20e5c1270c75))) (q (q (w 0x5c31e41cf86be 0x86c0cd41dd8396 0x1a1438a81d908e6 0x108432f419b8782) (w 0x5c0bd41df8832 0x1ae1f1806a83c3 0x97c133833d01dd 0x78e0d281a081df)) (q (w 0x79e31f84170c79 0x67a014c02903c5 0x3420dac1b50142 0x28406541e98142) (w 0x7b6051878c83d7 0x207a0f7c6950b95 0x8ec00441f9874a 0x8940ba832b0dfa)))) (q (q (q (w 0x49409480510532 0x56420041758272 0x9e4112824f0536 0x7e412b41598532) (w 0x4a40ba805102b2 0x8940f68139024a 0x5640fc825a82b3 0x494094805102ea)) (q (w 0x56609c81ed044a 0x96c1298051041d 0xb2c0f680aa80a3 0x49409c8051059e) (w 0x8940ac83a3000e 0x2ae1f7840280a3 0x782018c0310be1 0x23c0f041258ece))) (q (q (w 0x56604f815e811f 0x1dca0bac0d50b95 0x4ba0f6c6150d26 0x74c05a412f8852) (w 0xddc07d40b585a6 0x1bfc285812f09fa 0x1b1434287e10f42 0x3ee16981d3084e)) (q (w 0x3d41598073048d 0xbd424e84fd035a 0x201c35480df0696 0x14542c082030f3a) (w 0x3ec27084d109de 0xb4c0e9808d010e 0x34c05a842703b6 0x534089407389ba))))) (q (q (q (q (w 0x15143eb82e50a16 0x11c436b84e10af6 0xc6426586c50e36 0x65c3bf810b061a) (w 0x74c21384dd00e6 0xdc124407385a6 0x34e0888030806f 0xc206fc095033d)) (q (w 0x38c2c6404f809e 0x6a40f540fb81da 0x29404a80908217 0x3b4029858c8123) (w 0x162a04ac5990b6e 0x38c073801500a6 0xec06880c1012a 0x3ec2d840158196))) (q (q (w 0x30c067804b0836 0x42c0d480150122 0x6a40c98128802b 0x5600a80c30182) (w 0xc2025c2cf01b5 0xcbc1b44053875e 0x25626e81e08123 0x47202ec05d03c1)) (q (w 0x6fc01840a5830a 0xc2061c4250183 0xe9c01840db875a 0x3b61d8803081c7) (w 0xc207dc3990061 0x604018410b8752 0x18603080308223 0xc202cc0590061)))) (q (q (q (w 0x134018405580aa 0xc60878030809b 0x60a087c12b022d 0x4ac0d941138256) (w 0x30406d8348822f 0x31e0eb80c6823b 0x4ca00dc01b0cc9 0x13bc2588043006e)) (q (w 0x1840298258806f 0x1f401c80788087 0x11602281348073 0x69405480290849) (w 0x117406d80c28053 0x7cc03981e080f3 0x4ae136800a80e7 0x4ce17d828f05f1))) (q (q (w 0x4d60eb81cd0515 0x13e02780590251 0x1ec032806d0011 0xb0400440398072) (w 0x7a201cc0390592 0x68a03dc0610bce 0xe3c013827f07be 0x9e07d80d3071a)) (q (w 0x1de03b81690225 0xbe204cc099033d 0x1f6c146843b0256 0x1c241e484090852) (w 0x5207dc17903aa 0x74c09641138296 0x13402a81288257 0x1560538128809b)))))) (q (q (q (q (q (w 0x29e029806102c1 0x12607580490b95 0x4a2080c1010c89 0x13403a803900c6) (w 0x1f403280088073 0xe6026882b0072 0x13619c83290011 0x172a003c0070379)) (q (w 0x24c027406381c2 0xb2027c0cf0196 0x4ac3e8402d850e 0x198203ac1f303a6) (w 0x3163018093818a 0x19e03383db0509 0x5b40be80390b29 0x5d431f40398cd6))) (q (q (w 0x4ae0ef80e18ce2 0x44e21386870225 0x182202ac09700a9 0xfe204bc1df01c2) (w 0x3861b5837104ee 0x48404d815b0071 0x137c07084550cde 0x172c2bf81f10d06)) (q (w 0xcbc09b80a3012e 0x208c0ef86090c7e 0x8201cc13b0c96 0xc343fc867f0016) (w 0x6640cb84c30632 0x2e0f081d300ba 0x2c261867f0265 0x2e0f082d30332)))) (q (q (q (w 0x8631d810d03c1 0x18fc332862d0072 0x52201cc1df0c12 0x192c0a083f90122) (w 0x6433840918276 0x136423d85890122 0x2cc2e5857f09ae 0x77c31f863b027e)) (q (w 0x1ea401684368033 0xfe41b48309001e 0x5c4338807d00ca 0x4843b982cd02da) (w 0x1a1426f85890b2a 0x134434184d901ce 0x74c2e5857f03e2 0xe4030801903c2))) (q (q (w 0x18fc30d866b1046 0x182409d864b03be 0x19c422d80e08033 0x15fc26c85890ee6) (w 0x4dc04f866f0b96 0x18fc3a985b1065e 0x182409d864b03be 0x18b4010802d8032)) (q (w 0x18240ef863f0cca 0x19c422d81668073 0xb431d81e10ee6 0x172c2bf84d90b12) (w 0xb2c03080530086 0x18fc30480190072 0x6609d864b03be 0xb6338841d0cbd))))) (q (q (q (q (w 0x4da00cc81b0031 0x6201cc32f01c2 0x1e442d84043822e 0x199401080430ea6) (w 0x182431681df0c7e 0x1cc0ae863a8087 0x199430d86711046 0x18b409d864b0c7e)) (q (w 0x16c2039c1df0c12 0x25e3a9809182ba 0x3ea04dc13b0c96 0xcc28e855f0af6) (w 0xfa405281450286 0xbc005805d010e 0xb4c0f0810503a6 0x1cc222809b0c76))) (q (q (w 0x19ac02180b302f2 0x6431f86650c36 0x6140ef862d0276 0x5dc00e400b8c12) (w 0x33c065808300aa 0x642d8811703a2 0x45c065401d8c12 0x7600c801d0146)) (q (w 0x19bc362868501b9 0x16c43cd809f09a2 0x5740c2813b0c96 0x2c304801d0166) (w 0x16c200ec13b0c96 0x19c422d87530072 0x2c09d864b003a 0x18fc33286090042)))) (q (q (q (w 0x19ba005c62d03be 0xd4c32f8113010a 0x2c09d801903ea 0x172c0ef863f0ce2) (w 0x186c05a401d8cd6 0x19c40f0862d0cca 0x862e581df0c7e 0x76005841f0039)) (q (w 0x116c0a883f905a1 0x86010863a805f 0x8601087ad1045 0x18fc010830903dd) (w 0x77c0ac866f03a6 0x19c409d864b003a 0x80c35c8770803b 0x2c20f801c8043))) (q (q (w 0x19bc0ae815e8017 0x7609d864b03be 0x44a019c0630b61 0xd4c2b2860903ea) (w 0x19ac411801d0b96 0x77c31f86710032 0x20c01584c08073 0x5bc02b85350192)) (q (w 0x1a14101814d02da 0x16242c084e30e36 0x18240e9877303ea 0x109c41185cb0256) (w 0x17c01c81590cde 0x186c33880e5059a 0x640ef863f0cca 0xae09d864b0016))))))) (q (q (q (q (q (q (w 0x182408b87510b35 0x74c00c81df0c7e 0x39402f8823003a 0x8a01cc5cb0016) (w 0x16a011c4c100da 0x8c06485350452 0x3e02f82cd001e 0x88c033807700f9)) (q (w 0x3c1b483f900ca 0x394166805f0072 0x208c00e85370ca6 0x192c00580190cd6) (w 0x1eba007c02b0276 0x1bc0258003007a 0x3bc1fc828304fa 0xbc24982d100e2))) (q (q (w 0x904019859500be 0x3c22d800b0596 0xe09d864b0056 0xc24981230ef9) (w 0x2c015800f08b6 0x30a001c13b0c96 0x105c074400b81da 0x77c0f3400f8006)) (q (w 0x3c0a780028033 0x761258002801f 0x40417340238d56 0xc20b802306c2) (w 0x61c005402b801e 0x8c0ae800e8017 0xbc0938002805f 0xb4c3b485c68067)))) (q (q (q (w 0x30402781c30166 0xac00c8033082e 0x171a01cc003001e 0x18a420d860300ba) (w 0xc20b86590c6e 0x79c01581d3005e 0x2f4035403d83be 0xc64043808d0042)) (q (w 0x1d40d381f3060a 0x105c32c841b0c06 0x10e093817903a6 0x79c021809d0cc5) (w 0x105c0ef8039007a 0xbc015800f0006 0xc20b865d0046 0x105c0498662801f))) (q (q (w 0x105400783f10006 0xe40f380170006 0x92015c1df0066 0xdc25880d10082) (w 0x20c043808d097e 0x3dc0818217020e 0x105c30181b7084a 0xe400784630f2e)) (q (w 0x79c01981e103a6 0x7435580030056 0x3c4047401d83be 0xeac0db80c4804b) (w 0xfc420b86290cc6 0x77c0f38033002e 0x8c08e8463003a 0xc20a800f0006))))) (q (q (q (q (w 0x192c36081b08007 0x5ec00184190382 0xc22e8028801f 0x18240c781b0803b) (w 0xc028801d02ea 0xd8423580cc8047 0x8e0018023088a 0xa24015c0d50b8d)) (q (w 0x4ea011c023082e 0x8e0f380230bb2 0x2a4011876d0d55 0x3e0bd800f0006) (w 0x6bc0d5811b0fd9 0x8543cb84b903ee 0x8e01f83070212 0xbe0f384190135))) (q (q (w 0x2b40d287b30d15 0x3fc001834503e6 0x57407e4033882e 0x105c0078033043a) (w 0x26a007c02f0136 0x105c301800f0bb2 0x3e00180150136 0x79a00ac0030bcd)) (q (w 0x3c0e5402f83c2 0xec0e38128806f 0x54a01cc0030142 0x18ec001800f0bea) (w 0x12400786390c66 0xfe00181a0807b 0x2ba020c0030159 0xc2f940438006)))) (q (q (q (w 0x13e00181ba8097 0x1a002c0030009 0xc0e240078006 0x156001819c80a3) (w 0x3e202bc003033d 0xc01a405b8006 0x17600181a4806b 0x2a2031c0030141)) (q (w 0xc0f140658006 0x1ae00181b480cf 0x37a036c00301a5 0xc018406f8006) (w 0xa600180288063 0x7a2038c00300f5 0xc01340738006 0xe0018098804f))) (q (q (w 0xe3a03ac05d02a5 0x1aaa03bc055027a 0x10740e7407b8092 0x77c0f380750cbe) (w 0x9a01ec07b007a 0x19aa013c00f002a 0xf601e865d082e 0x1e6a03ac0390b29)) (q (w 0x7340c884970102 0x1f6239825d0316 0x1baa00fc01f0c59 0x7cc08d830f0816) (w 0x4f2040c6910d06 0x10941c7805508be 0x188c31d810b0182 0x1da02ac06d001e)))))) (q (q (q (q (q (w 0x1de085806d0182 0x1dc2e5807102d5 0x77c0f3801f002e 0xf41f8807b00aa) (w 0xbfc166800c802f 0x39c1a985950d12 0xe5c2e581f30176 0xdc0f382d30cbe)) (q (w 0x592006c07b03be 0x17403985c700be 0x3420b85ad082e 0xdc017817902c6) (w 0x7c0ef803d002e 0x57c013865e801b 0x77c01e83f1001e 0x16a00bc00d0482))) (q (q (w 0x1b400b80e30182 0x5e0068241001e 0xb8200fc1df0c7d 0x20435481d9022a) (w 0x25421382d30d22 0x7540e680b7017a 0x46c0228000804f 0x11c07a81350936)) (q (w 0x1e5c25784ed0aa6 0x75401e81790092 0x45427980d68003 0x1aa4286834b05ea) (w 0x1e5c0008691004e 0x25421387390cca 0xf40bc8163001a 0x77c0af817b002e)))) (q (q (q (w 0x2dc05e800f0c76 0x4bc03e4001803e 0x1a0c34280b10e12 0x8426f84e107ca) (w 0x58c0f984270fba 0x11c05f402182f2 0x13b428385530022 0x1243cb856f095e)) (q (w 0x36408c4011807a 0x204084802303b2 0x44341867f0d22 0x754000868b0696) (w 0x2540b18021039a 0xb4c39c81f302f2 0x57c31d866502f6 0x1243cb800f003e))) (q (q (w 0x3401e801703be 0x105c0ee817a8003 0x4600781df0002 0x724031803b0005) (w 0x58c02e80210b5a 0x1e5c0bc80950cb2 0x79c39c82d3082e 0x40e581df001a)) (q (w 0x44007803d002e 0x198a001c02d0003 0x105400184170002 0x12ec30440018006) (w 0xfa000c8250002 0x5fa001c0430062 0x20942dd400d8832 0x340f3400f81d6))))) (q (q (q (q (w 0x5401a81b0801b 0x340bd81e10c76 0x9640aa80088023 0x14c03080a70dba) (w 0x3cc03a40098002 0x1940ad8009000a 0xc5c06340098002 0x3400a80090b62)) (q (w 0x119c012863b0862 0x3422280110862 0x209430340098cd6 0x26004800e8023) (w 0x5ec01a80790371 0x65200bc0090182 0x30400b817b00d6 0x5e00682f30012))) (q (q (w 0x1340c682bd0155 0x1eb402786f70222 0x40018041000e 0x36c06084310172) (w 0x2c23480288007 0x10c400484450006 0x940e54003802e 0xe0018007801a)) (q (w 0x3a004c8250c05 0x5d400640038006 0x1741d5400b84e2 0x1b0407885af08ba) (w 0x740158130802f 0x340bd8017082e 0x17402b40178016 0x55c09c810e803b)))) (q (q (q (w 0x194028801d003f 0x2c001801d8002 0x86019800c8007 0x20943ff803902e5) (w 0x840258001000a 0xe00b800b0006 0x3409380250011 0xe001800b082e)) (q (w 0x3fa002c00103c9 0x2c0bd86c1082e 0x109407680288013 0x7c02b400d8182) (w 0x174032802900ce 0x11a40058001001a 0xc1f880090862 0x1aac0078007088a))) (q (q (w 0x62003c0970007 0x35400c400982ea 0x2600486088017 0x474001400d904a) (w 0x74006400f801a 0x342318029001e 0x22c0e5400f8006 0x180c00684170032)) (q (w 0x3e0068417001e 0x36007841b0019 0x44006800b0b91 0x1dd408f400b801a) (w 0x7b2006c00b02f2 0x14329400f8392 0xd441140058002 0x46001801500fe)))))))) (q (q (q (q (w 0x5743ba81ed0b8d 0x5ec00c800b082e 0x4400280070006 0x460ae8002800f) (w 0x24200bc6c11045 0x5c0bd811f03ae 0x5e400180050c12 0x180a00bc00b000e)) (q (w 0x1fc0bd8011001a 0xc00b841700ba 0x72a001c005000e 0x18d2003c01903c2) (w 0x3600080190112 0x4a4037800f0b8d 0x18c039803b00b2 0x1c00a80190016))) (q (q (w 0x360068007882e 0xc00680070c01 0x171a000c0010012 0x6431b85ad024a) (w 0xc0048001082e 0x1d1c009836c8003 0xf941f1819b0b02 0x12ec004400783aa)) (q (w 0x1a400d80068013 0x62400481f3023e 0x78416984270782 0x40bc80050396) (w 0x1e5c00c800b0006 0xe0168001904a 0xc20a8001028d 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h51 h52 h58 h59 h64 h76 h79 h108 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 (R u16 Z1609 16) 32),Z2907,Z4057⟩,⟨(R u1 Z417 1),(R u101 Z1939 101),Z3335,(R u1 Z417 1)⟩,⟨Z883,(R u37 Z2278 37),Z3668,Z883⟩,⟨Z1215,(R (R Z2565 u52 52) u58 58),Z3882,Z1215⟩⟩,⟨⟨(R u65 Z64 65),Z1749,(R u123 (R u121 Z3039 121) 123),Z4102⟩,⟨(R u76 Z497 76),(R u101 Z1995 101),Z3475,(R u76 Z497 76)⟩,⟨(R Z962 u51 51),Z2356,Z3739,(R Z962 u51 51)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2684,Z3948,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z141,Z1818,(R (R Z3207 u122 122) u125 125),Z4132⟩,⟨(R u76 Z541 76),Z2046,Z3540,(R u76 Z541 76)⟩,⟨Z1041,Z2383,Z3782,Z1041⟩,⟨(R Z1442 u96 96),Z2764,(R Z3971 u79 79),(R Z1442 u96 96)⟩⟩,⟨⟨(R u76 Z187 76),(R u101 Z1890 101),Z3304,(R Z4152 u51 51)⟩,⟨(R u16 Z779 16),(R (R Z2138 u44 44) u58 58),Z3615,(R u16 Z779 16)⟩,⟨(R u21 Z1142 21),Z2435,Z3833,(R u21 Z1142 21)⟩,⟨Z1536,Z2804,(R Z4012 u60 60),Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),(R Z4062 u60 60)⟩,⟨Z477,(R u37 Z1959 37),Z3351,Z477⟩,⟨Z901,Z2329,Z3708,Z901⟩,⟨(R u57 Z1245 57),Z2583,Z3886,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z71 65),Z1754,(R u57 Z3111 57),(R Z4107 u51 51)⟩,⟨(R u76 Z501 76),Z2016,Z3500,(R u76 Z501 76)⟩,⟨Z988,Z2362,Z3757,Z988⟩,⟨(R (R Z1363 u28 28) u59 59),Z2689,Z3952,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1842 u44 44) u52 52),Z3231,Z4137⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z2052,Z3568,(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2392,Z3817,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1500,Z2768,(R Z3977 u79 79),Z1500⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1898 101),(R Z3314 u96 96),Z4158⟩,⟨(R u16 Z786 16),(R (R Z2143 u44 44) u58 58),Z3644,(R u16 Z786 16)⟩,⟨(R u85 Z1158 85),(R (R Z2483 u80 80) u108 108),Z3861,(R u85 Z1158 85)⟩,⟨Z1546,(R Z2829 u51 51),Z4018,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1712,(R u57 Z2928 57),Z4086⟩,⟨(R Z481 u12 12),(R u37 Z1970 37),Z3415,(R Z481 u12 12)⟩,⟨Z924,Z2339,Z3715,Z924⟩,⟨Z1294,(R (R Z2592 u113 113) u122 122),Z3909,Z1294⟩⟩,⟨⟨(R u1 Z92 1),Z1765,Z3158,Z4113⟩,⟨Z510,Z2023,Z3509,Z510⟩,⟨(R (R Z1011 u28 28) u52 52),Z2369,Z3763,(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1367 u59 59),Z2693,(R Z3958 u60 60),(R Z1367 u59 59)⟩⟩,⟨⟨(R u76 Z176 76),Z1857,(R (R Z3236 u59 59) u64 64),(R Z4141 u51 51)⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z2057,Z3574,(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u21 Z1085 21),Z2400,Z3825,(R u21 Z1085 21)⟩,⟨(R u32 Z1512 32),Z2778,Z3986,(R u32 Z1512 32)⟩⟩,⟨⟨(R u16 Z358 16),(R u37 Z1910 37),Z3319,(R Z4166 u60 60)⟩,⟨(R u32 (R u16 Z793 16) 32),(R (R Z2169 u108 108) u122 122),Z3654,(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 Z1191 32),(R (R Z2487 u80 80) u108 108),Z3874,(R u32 Z1191 32)⟩,⟨(R u32 Z1559 32),Z2859,(R Z4031 u60 60),(R u32 Z1559 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1727,(R u123 (R u121 Z3028 121) 123),(R Z4090 u51 51)⟩,⟨Z491,Z1983,Z3469,Z491⟩,⟨Z936,Z2346,Z3721,Z936⟩,⟨(R (R Z1312 u28 28) u58 58),Z2677,(R Z3940 u79 79),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1788 u51 51),(R Z3183 u58 58),Z4120⟩,⟨Z530,Z2030,Z3517,Z530⟩,⟨Z1031,Z2373,Z3775,Z1031⟩,⟨(R u76 Z1434 76),(R u37 (R u21 Z2720 21) 37),(R Z3963 u79 79),(R u76 Z1434 76)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1869 u108 108),Z3296,(R Z4148 u51 51)⟩,⟨Z677,(R u57 Z2076 57),Z3579,Z677⟩,⟨(R u85 Z1109 85),Z2411,Z3829,(R u85 Z1109 85)⟩,⟨Z1518,Z2797,(R Z4003 u51 51),Z1518⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1933 101),Z3327,(R Z403 u80 80)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2193 u44 44) u59 59),Z3661,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1200 32),Z2551,Z3878,(R u32 Z1200 32)⟩,⟨Z1566,(R (R Z2884 u52 52) u64 64),(R Z4047 u60 60),Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2908,(R Z4058 u51 51)⟩,⟨Z459,(R u101 Z1940 101),Z3337,Z459⟩,⟨Z894,(R u37 Z2284 37),Z3670,Z894⟩,⟨(R Z1230 u96 96),(R (R Z2567 u52 52) u58 58),Z3883,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z66 65),Z1750,(R u123 (R u121 Z3040 121) 123),Z4103⟩,⟨(R u76 Z498 76),(R u101 Z1996 101),Z3488,(R u76 Z498 76)⟩,⟨Z969,Z2358,Z3746,Z969⟩,⟨(R Z1340 u122 122),Z2685,Z3949,(R Z1340 u122 122)⟩⟩,⟨⟨Z151,Z1819,(R Z3210 u122 122),Z4133⟩,⟨(R u76 Z546 76),Z2048,Z3563,(R u76 Z546 76)⟩,⟨(R u21 Z1044 21),Z2387,Z3783,(R u21 Z1044 21)⟩,⟨(R u21 Z1449 21),Z2765,(R Z3972 u79 79),(R u21 Z1449 21)⟩⟩,⟨⟨Z284,(R u101 Z1891 101),Z3307,(R Z4153 u51 51)⟩,⟨(R u32 (R u16 Z780 16) 32),(R (R Z2140 u44 44) u58 58),Z3619,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u21 Z1144 21),(R u16 Z2439 16),Z3835,(R u21 Z1144 21)⟩,⟨Z1543,Z2814,Z4014,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),Z4063⟩,⟨Z478,(R u37 Z1960 37),Z3352,Z478⟩,⟨Z903,Z2330,Z3710,Z903⟩,⟨(R u57 Z1248 57),(R (R Z2588 u113 113) u122 122),Z3896,(R u57 Z1248 57)⟩⟩,⟨⟨Z88,Z1760,(R u57 Z3112 57),Z4110⟩,⟨Z502,Z2017,Z3505,Z502⟩,⟨Z989,Z2366,Z3758,Z989⟩,⟨(R (R Z1364 u28 28) u59 59),Z2690,Z3953,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1843 u44 44) u52 52),(R (R Z3232 u59 59) u64 64),(R Z4138 u60 60)⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z2054,Z3569,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u21 Z1077 21),Z2394,Z3820,(R u21 Z1077 21)⟩,⟨(R u32 Z1501 32),Z2770,(R (R Z3978 u60 60) u79 79),(R u32 Z1501 32)⟩⟩,⟨⟨(R Z322 u5 5),(R u101 (R Z1904 u69 69) 101),(R Z3315 u96 96),(R Z4162 u60 60)⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3651,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u85 Z1168 85),(R (R Z2484 u80 80) u108 108),Z3866,(R u85 Z1168 85)⟩,⟨(R u32 Z1554 32),Z2839,Z4022,(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1723,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4087⟩,⟨(R u76 Z486 76),(R u37 Z1971 37),Z3424,(R u76 Z486 76)⟩,⟨Z925,Z2340,Z3716,Z925⟩,⟨Z1305,(R Z2643 u113 113),(R Z3911 u51 51),Z1305⟩⟩,⟨⟨(R u1 Z102 1),Z1770,(R (R Z3179 u58 58) u64 64),Z4115⟩,⟨Z512,Z2024,Z3512,Z512⟩,⟨(R (R Z1013 u28 28) u52 52),Z2370,Z3769,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u76 Z1423 76),(R u37 (R u21 Z2710 21) 37),Z3959,(R u76 Z1423 76)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1865 u108 108),Z3292,(R Z4145 u60 60)⟩,⟨(R Z639 u5 5),(R u57 Z2067 57),Z3575,(R Z639 u5 5)⟩,⟨(R u85 Z1105 85),Z2401,Z3826,(R u85 Z1105 85)⟩,⟨(R u32 Z1513 32),Z2790,Z3992,(R u32 Z1513 32)⟩⟩,⟨⟨(R u16 Z370 16),(R u37 Z1911 37),Z3321,Z4167⟩,⟨(R u32 (R u16 Z797 16) 32),Z2170,Z3656,(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1193 32),(R Z2511 u51 51),Z3875,(R u32 Z1193 32)⟩,⟨(R u32 Z1560 32),Z2863,Z4034,(R u32 Z1560 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1729,(R u123 (R u121 Z3029 121) 123),(R Z4097 u60 60)⟩,⟨Z492,(R u101 Z1985 101),Z3470,Z492⟩,⟨Z941,Z2347,Z3722,Z941⟩,⟨(R (R Z1314 u28 28) u58 58),Z2678,Z3942,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z116 65),Z1798,(R (R Z3184 u58 58) u64 64),(R Z4121 u60 60)⟩,⟨Z531,Z2042,Z3521,Z531⟩,⟨Z1036,Z2374,Z3776,Z1036⟩,⟨Z1435,(R u101 (R u85 Z2736 85) 101),(R Z3965 u79 79),Z1435⟩⟩,⟨⟨(R u76 Z182 76),(R Z1870 u108 108),Z3298,(R Z4149 u51 51)⟩,⟨(R u16 Z683 16),(R u57 Z2080 57),Z3591,(R u16 Z683 16)⟩,⟨(R u85 Z1111 85),Z2413,Z3830,(R u85 Z1111 85)⟩,⟨Z1519,Z2798,(R Z4004 u51 51),Z1519⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1934 101),Z3328,(R Z404 u80 80)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2194 u44 44) u59 59),Z3663,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1201,Z2560,Z3879,Z1201⟩,⟨Z1569,(R (R Z2885 u52 52) u64 64),Z4052,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 (R u1 Z1666 1) 37),Z2910,Z4059⟩,⟨Z466,Z1957,Z3339,Z466⟩,⟨Z897,Z2299,Z3680,Z897⟩,⟨(R u57 Z1239 57),Z2579,Z3884,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z69 65),Z1752,(R (R Z3104 u108 108) u122 122),Z4105⟩,⟨(R u76 Z499 76),(R u101 Z1997 101),Z3491,(R u76 Z499 76)⟩,⟨Z971,Z2359,Z3752,Z971⟩,⟨Z1353,Z2687,Z3950,Z1353⟩⟩,⟨⟨Z157,(R (R Z1839 u44 44) u52 52),Z3211,(R Z4134 u51 51)⟩,⟨(R Z564 u79 79),Z2049,Z3564,(R Z564 u79 79)⟩,⟨(R u21 Z1046 21),Z2388,Z3810,(R u21 Z1046 21)⟩,⟨(R u21 Z1456 21),Z2766,(R Z3973 u79 79),(R u21 Z1456 21)⟩⟩,⟨⟨Z288,(R u101 Z1894 101),(R Z3312 u96 96),(R Z4156 u60 60)⟩,⟨(R u16 Z781 16),(R (R Z2141 u44 44) u58 58),Z3620,(R u16 Z781 16)⟩,⟨Z1154,(R (R Z2456 u44 44) u64 64),Z3840,Z1154⟩,⟨Z1544,Z2815,Z4016,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57),Z4064⟩,⟨Z479,(R u37 Z1961 37),Z3385,Z479⟩,⟨Z906,Z2335,Z3712,Z906⟩,⟨(R u57 Z1251 57),(R (R Z2589 u113 113) u122 122),(R Z3897 u79 79),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z90 1),Z1761,(R u57 Z3117 57),(R Z4111 u60 60)⟩,⟨Z504,Z2019,Z3506,Z504⟩,⟨Z990,Z2367,Z3759,Z990⟩,⟨(R (R Z1365 u28 28) u59 59),Z2691,(R Z3954 u51 51),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z173,(R (R Z1844 u44 44) u52 52),(R (R Z3233 u59 59) u64 64),Z4139⟩,⟨(R (R u76 Z615 76) u108 108),Z2055,Z3570,(R (R u76 Z615 76) u108 108)⟩,⟨(R u21 Z1080 21),Z2395,Z3821,(R u21 Z1080 21)⟩,⟨(R u32 Z1504 32),Z2771,(R Z3979 u79 79),(R u32 Z1504 32)⟩⟩,⟨⟨Z333,(R u37 Z1907 37),Z3317,Z4164⟩,⟨(R u32 (R u16 Z791 16) 32),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3652,(R u32 (R u16 Z791 16) 32)⟩,⟨Z1182,(R Z2485 u80 80),Z3868,Z1182⟩,⟨(R u32 Z1557 32),Z2841,Z4025,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1725,(R u123 (R u121 Z3026 121) 123),Z4088⟩,⟨(R u76 Z488 76),(R u37 Z1972 37),Z3447,(R u76 Z488 76)⟩,⟨Z930,Z2341,Z3718,Z930⟩,⟨(R (R Z1310 u28 28) u58 58),Z2674,(R Z3915 u60 60),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),Z1774,(R (R Z3180 u58 58) u64 64),Z4116⟩,⟨Z525,Z2025,Z3514,Z525⟩,⟨(R (R Z1014 u28 28) u52 52),Z2371,Z3773,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u76 Z1428 76),(R u37 (R u21 Z2716 21) 37),Z3960,(R u76 Z1428 76)⟩⟩,⟨⟨Z179,(R Z1866 u108 108),Z3293,Z4146⟩,⟨(R Z640 u5 5),(R u57 Z2070 57),Z3577,(R Z640 u5 5)⟩,⟨(R u85 Z1106 85),Z2406,Z3827,(R u85 Z1106 85)⟩,⟨(R u32 Z1515 32),Z2794,Z4000,(R u32 Z1515 32)⟩⟩,⟨⟨(R Z400 u80 80),(R u37 Z1913 37),Z3322,(R Z400 u80 80)⟩,⟨(R u16 (R Z799 u12 12) 16),Z2188,Z3658,(R u16 (R Z799 u12 12) 16)⟩,⟨(R u32 Z1197 32),Z2541,Z3876,(R u32 Z1197 32)⟩,⟨(R u32 Z1563 32),(R (R Z2880 u52 52) u64 64),Z4039,(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1732,(R u123 (R u121 Z3036 121) 123),(R Z4098 u60 60)⟩,⟨Z495,(R u101 Z1986 101),Z3471,Z495⟩,⟨Z944,Z2348,Z3724,Z944⟩,⟨(R (R Z1336 u89 89) u122 122),Z2680,Z3943,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),Z1813,(R (R Z3205 u122 122) u125 125),(R Z4126 u51 51)⟩,⟨Z532,Z2043,Z3524,Z532⟩,⟨Z1039,Z2380,Z3778,Z1039⟩,⟨(R u76 Z1436 76),(R u101 (R u85 Z2742 85) 101),(R Z3968 u79 79),(R u76 Z1436 76)⟩⟩,⟨⟨(R u76 Z184 76),(R u37 (R Z1888 u5 5) 37),Z3301,(R Z4150 u51 51)⟩,⟨(R u16 Z684 16),Z2117,Z3613,(R u16 Z684 16)⟩,⟨Z1129,Z2416,Z3831,Z1129⟩,⟨Z1532,Z2802,Z4008,Z1532⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1936 101),Z3331,(R Z405 u80 80)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2195 u44 44) u59 59),Z3665,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1202 32),(R (R Z2562 u52 52) u58 58),Z3880,(R u32 Z1202 32)⟩,⟨Z1571,Z2900,Z4053,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z4061⟩,⟨Z469,Z1958,Z3341,Z469⟩,⟨Z898,(R u101 Z2304 101),Z3707,Z898⟩,⟨(R u57 Z1242 57),Z2580,Z3885,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z70 65),Z1753,(R u57 Z3106 57),Z4106⟩,⟨(R u76 Z500 76),Z2011,Z3495,(R u76 Z500 76)⟩,⟨Z972,Z2361,Z3756,Z972⟩,⟨Z1358,Z2688,Z3951,Z1358⟩⟩,⟨⟨Z160,(R Z1840 u44 44),Z3225,Z4135⟩,⟨(R (R u76 Z612 76) u80 80),Z2051,Z3566,(R (R u76 Z612 76) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2389,Z3816,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1470,Z2767,(R (R Z3974 u51 51) u79 79),Z1470⟩⟩,⟨⟨Z293,(R u101 Z1895 101),(R Z3313 u96 96),(R Z4157 u60 60)⟩,⟨(R u32 (R u16 Z785 16) 32),(R Z2142 u58 58),Z3632,(R u32 (R u16 Z785 16) 32)⟩,⟨(R u85 Z1156 85),(R Z2482 u108 108),Z3854,(R u85 Z1156 85)⟩,⟨Z1545,Z2826,Z4017,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57),Z4085⟩,⟨(R Z480 u12 12),(R u37 Z1969 37),Z3412,(R Z480 u12 12)⟩,⟨Z923,Z2336,Z3713,Z923⟩,⟨Z1288,(R (R Z2591 u113 113) u122 122),Z3902,Z1288⟩⟩,⟨⟨(R u1 Z91 1),Z1763,(R u57 Z3118 57),Z4112⟩,⟨Z505,Z2022,Z3508,Z505⟩,⟨(R Z1010 u28 28),Z2368,Z3762,(R Z1010 u28 28)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2692,Z3957,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z175 76),Z1850,(R (R Z3234 u59 59) u64 64),Z4140⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z2056,Z3572,(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u21 Z1083 21),Z2399,Z3823,(R u21 Z1083 21)⟩,⟨(R u32 Z1511 32),Z2776,(R Z3980 u79 79),(R u32 Z1511 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 Z1908 37),Z3318,(R Z4165 u60 60)⟩,⟨(R u16 Z792 16),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3653,(R u16 Z792 16)⟩,⟨(R u32 Z1187 32),(R (R Z2486 u80 80) u108 108),Z3873,(R u32 Z1187 32)⟩,⟨(R u32 Z1558 32),Z2842,(R Z4027 u51 51),(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨Z35,Z1726,(R u123 (R u121 Z3027 121) 123),(R Z4089 u51 51)⟩,⟨(R u76 Z489 76),(R u37 Z1974 37),Z3449,(R u76 Z489 76)⟩,⟨Z932,Z2345,Z3719,Z932⟩,⟨(R (R Z1311 u28 28) u58 58),Z2676,Z3917,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z104 1),Z1783,(R (R Z3181 u58 58) u64 64),(R Z4117 u51 51)⟩,⟨Z528,Z2028,Z3515,Z528⟩,⟨(R (R Z1015 u28 28) u52 52),Z2372,Z3774,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u76 Z1430 76),(R u37 (R u21 Z2719 21) 37),(R Z3962 u79 79),(R u76 Z1430 76)⟩⟩,⟨⟨Z180,(R Z1868 u108 108),Z3295,Z4147⟩,⟨Z671,(R u57 Z2074 57),Z3578,Z671⟩,⟨(R u85 Z1107 85),Z2409,Z3828,(R u85 Z1107 85)⟩,⟨(R u32 Z1516 32),Z2796,Z4002,(R u32 Z1516 32)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1932 101),Z3325,(R Z401 u80 80)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2191 u44 44) u59 59),Z3660,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1199 32),Z2548,Z3877,(R u32 Z1199 32)⟩,⟨Z1565,(R (R Z2881 u52 52) u64 64),(R Z4043 u51 51),Z1565⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1735,(R u123 (R u121 Z3038 121) 123),Z4100⟩,⟨(R u76 Z496 76),(R u101 Z1988 101),Z3473,(R u76 Z496 76)⟩,⟨(R Z959 u51 51),Z2353,Z3737,(R Z959 u51 51)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2682,Z3945,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1817,(R (R Z3206 u122 122) u125 125),(R Z4130 u60 60)⟩,⟨(R Z533 u12 12),Z2044,Z3525,(R Z533 u12 12)⟩,⟨Z1040,Z2382,Z3780,Z1040⟩,⟨(R u76 Z1440 76),Z2753,(R Z3969 u79 79),(R u76 Z1440 76)⟩⟩,⟨⟨(R u76 Z185 76),(R u101 Z1889 101),Z3302,(R (R Z4151 u51 51) u60 60)⟩,⟨Z715,Z2135,Z3614,Z715⟩,⟨(R u21 Z1130 21),(R Z2434 u79 79),Z3832,(R u21 Z1130 21)⟩,⟨Z1533,Z2803,(R Z4011 u60 60),Z1533⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1937 101),Z3333,(R u1 Z408 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2196 u59 59),Z3666,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1214,(R (R Z2563 u52 52) u58 58),Z3881,Z1214⟩,⟨Z1572,Z2906,Z4056,Z1572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
