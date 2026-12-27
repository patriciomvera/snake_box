import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302418532) (lf 57349) (lf 57349)) (lf 1450033) (lf 132506252353741) (lf 17114800375)) (node (lf 26939175837705) (lf 105015642742935) (lf 14967070875) (lf 3187075)) (node (lf 2147647496) (lf 35738356260897) (lf 8302034753247350751392) (lf 3260747)) (node (lf 100617059377319) (lf 876621) (lf 69826572574823) (lf 16644333688))) (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 106114751766673) (lf 50583239802948) (lf 2056411)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 123709890928845) (lf 3293453)) (node (lf 12819112087) (lf 1153027620231053472) (lf 15906676901) (lf 3285391)) (node (lf 876603) (lf 1053962173398220994) (lf 140203773255855) (lf 16644374648))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 12282405043) (lf 47834326425623) (lf 69826438225983)) (node (lf 3556941829) (lf 12685058221) (lf 12913288357382577635406) (lf 3309863)) (node (lf 53330676293649) (lf 11953868503918561476612) (lf 1892521) (lf 123154966773776)) (node (lf 4094009381) (lf 8707854109071898083468) (lf 17248952497) (lf 105565330604086))) (node (node (node (lf 11342520455) (lf 16107044971) (lf 11342520455) (lf 11342520455)) (lf 103915996881045) (lf 136904298930391) (lf 17249067201)) (node (lf 47832446984211) (lf 106115691372719) (lf 17114587343) (lf 3277119)) (node (lf 55528894275589) (lf 14430101703) (lf 1925347) (lf 1335363)) (node (lf 7449485359) (lf 8781650092566125265038) (lf 2056419) (lf 117660629778496)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416605713) (lf 5839167571) (lf 17114783959)) (node (lf 44533509529617) (lf 1107986125593821334) (lf 1810525) (lf 3260675)) (node (lf 14698373275) (lf 35738289143840) (lf 9445746396616225063072) (lf 3211601)) (node (lf 127005875364007) (lf 745539) (lf 69826572574767) (lf 12215189558))) (node (node (node (lf 4630683653) (lf 136353669906516) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 121510330785941) (lf 17249034429)) (node (lf 12013723795) (lf 4094124085) (lf 1008927827197329612) (lf 3293463)) (node (lf 999903581619568782) (lf 581699) (lf 61029808136231) (lf 3277179)) (node (lf 1532077) (lf 7315529805) (lf 62129856946257) (lf 12080144436))) (node (node (node (lf 10134560903) (lf 139653010145376) (lf 10134560903) (lf 10134560903)) (lf 12282388627) (lf 47834259308566) (lf 69826371108926)) (node (lf 5704687637) (lf 69823350956091) (lf 123710025162959) (lf 3244331)) (node (lf 123708011454609) (lf 15369674949) (lf 1876137) (lf 136349106503696)) (node (lf 11879686309) (lf 7449747535) (lf 811091) (lf 117659958689846))) (node (node (node (lf 1155085) (lf 17046683755) (lf 1155085) (lf 1155085)) (lf 1098977826827436180) (lf 16711885013) (lf 141304358904001)) (node (lf 14429642899) (lf 140200686117039) (lf 53332689952801) (lf 3178821)) (node (lf 99517145063557) (lf 15503777927) (lf 62129722662957) (lf 14362632278)) (node (lf 4228243471) (lf 62127843434513) (lf 1859763) (lf 12885778496)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 5839151123) (lf 16577650871)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 53332555767885) (lf 3350935)) (node (lf 6241624097) (lf 106115691421873) (lf 59930162520101) (lf 3211615)) (node (lf 8486285992611741450374) (lf 1679555) (lf 140203907735783) (lf 14228455508))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 8855301943827497320592) (lf 9003002018649834406084) (lf 1153058959936815292)) (node (lf 172051) (lf 4094074925) (lf 53332690001999) (lf 3178789)) (node (lf 532513) (lf 1630403) (lf 60480052314150) (lf 11275468816)) (node (lf 1925295) (lf 7315628109) (lf 62129789829200) (lf 123157382692916))) (node (node (node (lf 13355901063) (lf 131956697071716) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 9076798002144061571222) (lf 9445881521099734106302)) (node (lf 98966046916740) (lf 69823216705591) (lf 15101321423) (lf 3178801)) (node (lf 417827) (lf 125907840311429) (lf 1117024664420122792) (lf 12080021539)) (node (lf 11611185293) (lf 4058707078566841466894) (lf 2023669) (lf 12214689846))) (node (node (node (lf 112161729912964) (lf 139654620758136) (lf 112161729912964) (lf 112161729912964)) (lf 34638307680295) (lf 6241869907) (lf 17248952545)) (node (lf 14429905047) (lf 17114325179) (lf 53332622934048) (lf 3162439)) (node (lf 6641602578041397330052) (lf 1712327) (lf 16175177957) (lf 15302156388)) (node (lf 12819243183) (lf 62128917192721) (lf 16712114389) (lf 139650862661696)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 106114751783057) (lf 14698602707) (lf 8523833435)) (node (lf 1812127763) (lf 12819341499) (lf 12839366271999406669900) (lf 3293449)) (node (lf 414364153214615564) (lf 869299194305052832) (lf 59380406698020) (lf 3342687)) (node (lf 792726454291169416) (lf 1794255) (lf 140203907735727) (lf 15436415078))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 9003002017000365523092) (lf 1153055660864929980)) (node (lf 46732801122323) (lf 12685107381) (lf 69825364418639) (lf 3326245)) (node (lf 6510092321) (lf 55531042086981) (lf 15504023721) (lf 9664225296)) (node (lf 1417261) (lf 14832738501) (lf 62129655382064) (lf 15772057652))) (node (node (node (lf 1140924421) (lf 15772467302) (lf 1140924421) (lf 1140924421)) (lf 32988906012692) (lf 123709622509781) (lf 9408965512754617893054)) (node (lf 5838659603) (lf 11732696719070832541742) (lf 17114587355) (lf 3277107)) (node (lf 1466531) (lf 56630687948871) (lf 876643) (lf 12885426211)) (node (lf 15906218125) (lf 14966972615) (lf 2007219) (lf 139650191573046))) (node (node (lf 13892722831) (lf 34088551858198) (lf 6376087579) (lf 141303956119745)) (node (lf 17593662603272) (lf 17114325167) (lf 123710025212065) (lf 3342663)) (node (lf 56628540203047) (lf 972891882010476680) (lf 15906676909) (lf 1335403)) (node (lf 16040452263) (lf 14027448465) (lf 2007221) (lf 14362894422))))) (node (node (node (node (node (lf 155653) (lf 15435874371) (lf 155653) (lf 155653)) (lf 35737416622097) (lf 16175079633) (lf 16712130775)) (node (lf 44531361882121) (lf 855784546461073558) (lf 14698569883) (lf 3195139)) (node (lf 1269787) (lf 35738356162593) (lf 9445746397716005191840) (lf 3293515)) (node (lf 100616656707719) (lf 647235) (lf 62129856897103) (lf 17046683683))) (node (node (node (lf 2483101701) (lf 14227955796) (lf 2483101701) (lf 2483101701)) (lf 132504104607917) (lf 50583239802900) (lf 2056379)) (node (lf 12013707411) (lf 1548349) (lf 15101305045) (lf 3326221)) (node (lf 14966595735) (lf 1153027620096835744) (lf 9003074083391570215076) (lf 3252619)) (node (lf 10994736881380318609442) (lf 1679437) (lf 9372026984762366017710) (lf 17047027838))) (node (node (node (lf 2617434119) (lf 15772418144) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 52232641372183) (lf 69827176546398)) (node (lf 5704425477) (lf 864795044787683500) (lf 123710025195735) (lf 3326247)) (node (lf 12953329809) (lf 11953940561512599404548) (lf 1974501) (lf 126453501706256)) (node (lf 3020201997) (lf 1695823) (lf 1007715) (lf 12214362166))) (node (node (node (lf 9731907717) (lf 16108052592) (lf 9731907717) (lf 9731907717)) (lf 846776247694688404) (lf 16711885015) (lf 141304358969569)) (node (lf 47832446984199) (lf 12953575607) (lf 1843297) (lf 3309887)) (node (lf 10773132750418740527108) (lf 13893165191) (lf 2056427) (lf 1597603)) (node (lf 4228243495) (lf 1712209) (lf 2056403) (lf 123158187999296)))) (node (node (node (node (lf 1106053) (lf 1597547) (lf 1106053) (lf 1106053)) (lf 62126769446957) (lf 6107603027) (lf 17114783927)) (node (lf 7674638247921714299016) (lf 1107989974220062870) (lf 53332555817045) (lf 3293443)) (node (lf 119859250946194) (lf 292768064666468384) (lf 6913040483) (lf 3342673)) (node (lf 127005338427527) (lf 876635) (lf 69826438291535) (lf 12886278208))) (node (node (node (lf 4630814725) (lf 139652204838996) (lf 4630814725) (lf 4630814725)) (lf 132504104607889) (lf 117112149942421) (lf 17248919741)) (node (lf 12013756563) (lf 35738221977645) (lf 1826911) (lf 3326231)) (node (lf 999903581619536014) (lf 680003) (lf 60480052543558) (lf 3342715)) (node (lf 1925293) (lf 6241755205) (lf 62129856946225) (lf 13087703092))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 12550824083) (lf 51682885550102) (lf 572024230268092478)) (node (lf 46732801122309) (lf 35738356211759) (lf 140202833862871) (lf 3260715)) (node (lf 1335331) (lf 14295801989) (lf 2040049) (lf 139647641436176)) (node (lf 12685025453) (lf 6375989319) (lf 811059) (lf 123157516910646))) (node (node (node (lf 1140957189) (lf 17047576702) (lf 1140957189) (lf 1140957189)) (lf 9002857884217955877012) (lf 16711950553) (lf 141304358772929)) (node (lf 118209782145171) (lf 17114341567) (lf 53332555735073) (lf 3227973)) (node (lf 125906229469349) (lf 127007486173319) (lf 62129722466349) (lf 15033172003)) (node (lf 7449600047) (lf 62128917192781) (lf 1728691) (lf 15772155968)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 106114751783081) (lf 14430150867) (lf 2039929)) (node (lf 1204243) (lf 4228341811) (lf 6510321749) (lf 3178761)) (node (lf 270233571573268492) (lf 106115691421857) (lf 55531981545509) (lf 3244383)) (node (lf 11342766245) (lf 1794253) (lf 132507192058063) (lf 14362673238))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 8117540287063797563540) (lf 1153058959936684220)) (node (lf 3556941843) (lf 11658630518499585720364) (lf 69825498701911) (lf 3227941)) (node (lf 794657) (lf 1728707) (lf 16040911047) (lf 98965710602256)) (node (lf 1532067) (lf 14027432133) (lf 62129789829168) (lf 125356405981236))) (node (node (node (lf 7305658333200028598407) (lf 136354743648356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 29140480991253) (lf 9076770979996205891734) (lf 9445881521099733975230)) (node (lf 116558232961156) (lf 69823216672815) (lf 17114603743) (lf 3211569)) (node (lf 811043) (lf 125908377182341) (lf 1925227) (lf 12080930868)) (node (lf 15906218149) (lf 14027448519) (lf 2056437) (lf 15772074038))) (node (node (lf 1215997189231337478) (lf 30239992635415) (lf 8255152219) (lf 17248952513)) (node (lf 118209782145159) (lf 12819292335) (lf 436900847076114464) (lf 3211591)) (node (lf 8412490009117514285188) (lf 1777863) (lf 16175177933) (lf 15435874339)) (node (lf 11879702671) (lf 12396644407632502292496) (lf 16712114357) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607919) (lf 14430134419) (lf 8523833403)) (node (lf 5570224147) (lf 12685107379) (lf 123709890978005) (lf 3326217)) (node (lf 414364152811913228) (lf 1153027620231151792) (lf 55531914428452) (lf 3178861)) (node (lf 385069) (lf 1925327) (lf 140203773452495) (lf 1376363))) (node (node (node (lf 1105927) (lf 139652339056726) (lf 1105927) (lf 1105927)) (lf 3959873587) (lf 9003002018649834291348) (lf 2089087)) (node (lf 172037) (lf 106115557138605) (lf 12913153249393756520526) (lf 3211559)) (node (lf 4362346513) (lf 46734412128261) (lf 1974503) (lf 13087408144)) (node (lf 3288703013) (lf 15906480325) (lf 16175194349) (lf 131953475846196))) (node (node (node (lf 1188959098322862084) (lf 131956831289446) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 29140413874196) (lf 14564384981) (lf 17249067257)) (node (lf 3691175943) (lf 106115691405495) (lf 140202699579599) (lf 3309875)) (node (lf 1859747) (lf 56630687883271) (lf 1007723) (lf 12886237248)) (node (lf 1433647) (lf 16040714439) (lf 2056439) (lf 12885450816))) (node (node (lf 113811198713999) (lf 30239925518358) (lf 14967087323) (lf 141303419248833)) (node (lf 2147663892) (lf 9371810785588751548590) (lf 123709890961569) (lf 3162443)) (node (lf 56628540137479) (lf 647245) (lf 15906480301) (lf 1925283)) (node (lf 12819226767) (lf 132506252353743) (lf 16443547861) (lf 15033172035))))) (node (node (node (node (node (lf 548869) (lf 15436636262) (lf 548869) (lf 548869)) (lf 62126769446959) (lf 15101206673) (lf 16712130743)) (node (lf 26940249612297) (lf 1107989974220161190) (lf 16846119067) (lf 3227907)) (node (lf 1270064576834265106) (lf 292768064666468384) (lf 9445746397716005126304) (lf 3342667)) (node (lf 127005875314855) (lf 745551) (lf 62129856897071) (lf 17046986878))) (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 106114751733905) (lf 46734747664404) (lf 17114816731)) (node (lf 14161191059) (lf 35738222026805) (lf 15101305037) (lf 3293455)) (node (lf 999887088542466190) (lf 1597507) (lf 1892455) (lf 3187075)) (node (lf 1433773) (lf 5436448837) (lf 8855513644349823500462) (lf 100067638165556))) (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 51682885648454) (lf 69827176546366)) (node (lf 5704687637) (lf 1564735) (lf 140202833862875) (lf 3162411)) (node (lf 15100813457) (lf 14295867589) (lf 16175112361) (lf 15771762704)) (node (lf 7315234853) (lf 5436465223) (lf 1007699) (lf 13087719478))) (node (node (node (lf 11342520453) (lf 16643981419) (lf 11342520453) (lf 11342520453)) (lf 1098981675319574692) (lf 15101272277) (lf 141304358969537)) (node (lf 10256777044238822162438) (lf 140200686117047) (lf 53332690051153) (lf 3326271)) (node (lf 10773348923200854310916) (lf 15503909063) (lf 1941613) (lf 14228414548)) (node (lf 3154436111) (lf 62128917192783) (lf 2056371) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 1925315) (lf 1335429) (lf 1335429)) (lf 62126769446929) (lf 5704933395) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 6510321755) (lf 3318163)) (node (lf 6241624091) (lf 35738289045536) (lf 8634112179769926238370) (lf 3342685)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 69826438291503) (lf 1376323))) (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 8855301943827497320616) (lf 121510599237781) (lf 17248788669)) (node (lf 14161240211) (lf 4362575925) (lf 53332690034775) (lf 3244315)) (node (lf 1318945) (lf 811075) (lf 60480052543526) (lf 9663963152)) (node (lf 1433763) (lf 7315497029) (lf 62129856716849) (lf 116560312827956))) (node (node (node (lf 13355786375) (lf 15301697636) (lf 13355786375) (lf 13355786375)) (lf 6863008549520194945170) (lf 9076798002144061571270) (lf 141304358887647)) (node (lf 117110136283283) (lf 69823350956087) (lf 15101321431) (lf 3309867)) (node (lf 303139) (lf 15369543813) (lf 1974441) (lf 1376291)) (node (lf 15906250925) (lf 7449731143) (lf 679987) (lf 125356540198966))) (node (node (node (lf 5167521805) (lf 136355548954736) (lf 5167521805) (lf 5167521805)) (lf 1098981675319459988) (lf 1117015867454570708) (lf 17249018081)) (node (lf 12282159239) (lf 12819325111) (lf 53332622934096) (lf 3293509)) (node (lf 125906229502117) (lf 127008023044231) (lf 13429734148749316948012) (lf 15033720928)) (node (lf 4058562945784431820814) (lf 53331750395921) (lf 9224480056518695862450) (lf 131954281152576)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 97318524493969) (lf 14698586323) (lf 1153058410315284696)) (node (lf 1543675923) (lf 4228341787) (lf 6510321741) (lf 3211529)) (node (lf 414348759649124364) (lf 141300197744817) (lf 59930162274341) (lf 3293535)) (node (lf 11879653543) (lf 1925325) (lf 132507192058031) (lf 15033761888))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 3691421747) (lf 9003002018649834406036) (lf 1153058959399813308)) (node (lf 5704425491) (lf 106115557187765) (lf 69825498701903) (lf 3260709)) (node (lf 4362346513) (lf 1859779) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 1925307) (lf 14832771277) (lf 508967238280806448) (lf 126455917625396))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 9076798002144061472918) (lf 9445881521099197104318)) (node (lf 1237015) (lf 11732417495893935570990) (lf 140202699612375) (lf 3244337)) (node (lf 1351843) (lf 8412670172895966150788) (lf 893035) (lf 12214255651)) (node (lf 12684992653) (lf 14966989007) (lf 2007267) (lf 131953610063926))) (node (node (lf 9731956871) (lf 34638307581975) (lf 6376087635) (lf 17248821441)) (node (lf 2214780949) (lf 140200551833775) (lf 53332622835744) (lf 3227975)) (node (lf 1368103) (lf 1613961) (lf 16175177901) (lf 15436374118)) (node (lf 16040468655) (lf 12396716465226540220432) (lf 2007269) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 106114751766697) (lf 1744981) (lf 13946306040904549089338)) (node (lf 3025491222364862709779) (lf 12685107355) (lf 15101305051) (lf 3178765)) (node (lf 414364153214566412) (lf 1153027620231151776) (lf 59380406452260) (lf 3309933)) (node (lf 876589) (lf 1794243) (lf 140203773452463) (lf 1925288))) (node (node (node (lf 1543577607) (lf 125359358771296) (lf 1543577607) (lf 1543577607)) (lf 3691405331) (lf 1761367) (lf 69827243663423)) (node (lf 434197) (lf 12953559221) (lf 12913288357932669026390) (lf 3227943)) (node (lf 6509830161) (lf 55530505150469) (lf 16175128745) (lf 116557896908816)) (node (lf 4094042157) (lf 15906611405) (lf 132507192107185) (lf 136351522422836))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 32988905898004) (lf 136903762043093) (lf 17249067249)) (node (lf 5838659591) (lf 12953575611) (lf 14967038159) (lf 3277117)) (node (lf 1351717) (lf 12027664488512300269574) (lf 1941739) (lf 548899)) (node (lf 3288719399) (lf 16040845519) (lf 2023635) (lf 13087801408))) (node (node (lf 927837190414786694) (lf 34088551759894) (lf 14832853147) (lf 9482770504547611443392)) (node (lf 1476558856) (lf 1581121) (lf 141302345474257) (lf 3195211)) (node (lf 10846928735012479320070) (lf 630851) (lf 8855504637150434525356) (lf 16107044899)) (node (lf 16040583343) (lf 15101206733) (lf 16443547829) (lf 15033983072))))) (node (node (node (node (node (lf 548871) (lf 876611) (lf 548871) (lf 548871)) (lf 62125695688721) (lf 1728595) (lf 17114783975)) (node (lf 44533509398537) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 3252619)) (node (lf 12550627475) (lf 35738289143856) (lf 9445746397715736690848) (lf 3178833)) (node (lf 127004935774343) (lf 876623) (lf 69826572574799) (lf 12080971828))) (node (node (node (lf 2483200005) (lf 131955623329876) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 50583239688212) (lf 17114816699)) (node (lf 10403111059) (lf 4362575931) (lf 14832804045) (lf 3277079)) (node (lf 999903581619568790) (lf 565315) (lf 56631493189671) (lf 3219847)) (node (lf 1417379) (lf 6241787981) (lf 1974385) (lf 105565196386356))) (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 12550856883) (lf 51682885648406) (lf 69827176415294)) (node (lf 3556941829) (lf 35738356244535) (lf 15101321435) (lf 3195179)) (node (lf 15101075617) (lf 13758931077) (lf 2040037) (lf 131951059927056)) (node (lf 7315365933) (lf 6376005711) (lf 1007667) (lf 116560447045686))) (node (node (node (lf 11342585993) (lf 16644923512) (lf 11342585993) (lf 11342585993)) (lf 1098981675319574676) (lf 136904298930389) (lf 141304358904033)) (node (lf 12282159251) (lf 12953575599) (lf 53332690051105) (lf 3350935)) (node (lf 99517413531813) (lf 14430036103) (lf 62129722662989) (lf 14362001443)) (node (lf 7449468967) (lf 53331750412305) (lf 1859795) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 16107044931) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 6107619411) (lf 16577781943)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 6241869909) (lf 3326211)) (node (lf 4093911061) (lf 35738154827808) (lf 1876069) (lf 3162463)) (node (lf 6715398561535624495238) (lf 1695949) (lf 69826438094895) (lf 1597608))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 8855234388183685070992) (lf 121510330671253) (lf 1153058959936815324)) (node (lf 1220629) (lf 4362575917) (lf 69825498701915) (lf 3293467)) (node (lf 270353) (lf 1614019) (lf 56631426072614) (lf 10939924496)) (node (lf 1532079) (lf 5167947789) (lf 62129722499121) (lf 117659824472116))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 8191327264458147414166) (lf 9445881521099734106334)) (node (lf 117110136283269) (lf 69823350956079) (lf 140202833862863) (lf 3326251)) (node (lf 319523) (lf 125908377247941) (lf 2039977) (lf 1376419)) (node (lf 12684992677) (lf 7449862223) (lf 67076786634802) (lf 126456051843126))) (node (node (node (lf 9887797121270329483268) (lf 139654083887216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 6376104027) (lf 17249018049)) (node (lf 14429642887) (lf 140200551866551) (lf 436900847076114464) (lf 3342661)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 13429720636300764741676) (lf 15301640227)) (node (lf 11879702695) (lf 62127843418129) (lf 2040053) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 14295916691) (lf 2056315)) (node (lf 3422724115) (lf 8254906427) (lf 6241820749) (lf 3227913)) (node (lf 414364153214615572) (lf 141300197728433) (lf 59380406698052) (lf 3318163)) (node (lf 11879653541) (lf 1695939) (lf 140203907735759) (lf 15302197348))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 9002984002601856041108) (lf 1126034063100707004)) (node (lf 3556941843) (lf 12953559227) (lf 69825364451415) (lf 3309861)) (node (lf 6509830161) (lf 1613893) (lf 1892581) (lf 105562780467216)) (node (lf 1053944579064430754) (lf 15906513101) (lf 62129789599792) (lf 12080472116))) (node (node (node (lf 1140924423) (lf 15435915366) (lf 1140924423) (lf 1140924423)) (lf 32988906012708) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (lf 3691175955) (lf 11732696719620923932718) (lf 14967070935) (lf 3326257)) (node (lf 1368227) (lf 1630279) (lf 909419) (lf 12215148598)) (node (lf 15906349229) (lf 16040730831) (lf 2007251) (lf 136351656640566))) (node (node (lf 11745239183) (lf 34088551858214) (lf 8255168603) (lf 141303956250849)) (node (lf 17593662603272) (lf 17114325175) (lf 53332488618016) (lf 3293511)) (node (lf 30239724199943) (lf 1777873) (lf 15906676941) (lf 1925155)) (node (lf 12819226791) (lf 15101206735) (lf 2007253) (lf 14362001475)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (lf 132503030833321) (lf 51132995510293) (lf 2089211)) (node (lf 10134659219) (lf 12550824091) (lf 14832853205) (lf 3244301)) (node (lf 10805797015) (lf 9445602264933595480224) (lf 15906676933) (lf 3342701)) (node (lf 876591) (lf 1925339) (lf 131407143362735) (lf 16107503728))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 92484965266054652776169490) (lf 52232641470535) (lf 69827243532351)) (node (lf 696341) (lf 12953559213) (lf 12913288357932669026382) (lf 3260711)) (node (lf 6510092321) (lf 55531042021381) (lf 2040039) (lf 117657408552976)) (node (lf 7315267629) (lf 15906480269) (lf 17248952557) (lf 139650057355316))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 99517816152213) (lf 15101272279) (lf 17249067233)) (node (lf 5838921751) (lf 140200686117051) (lf 17114587351) (lf 3211583)) (node (lf 55528894341157) (lf 12027736546106338197510) (lf 1958123) (lf 1597475)) (node (lf 4228259887) (lf 16040714383) (lf 2023603) (lf 116561118134336))) (node (node (lf 1187857) (lf 100617327796375) (lf 16846151899) (lf 3162371)) (node (lf 2147663880) (lf 35738356260913) (lf 9445746397716005191888) (lf 3244363)) (node (lf 10847144907794593103878) (lf 745549) (lf 1957999) (lf 16107462768)) (node (lf 16040452239) (lf 14027432081) (lf 16443416757) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111230ec55b0c39 0xa2a439c3590962 0x9b2141c2830bbe 0xa1a131c2630bb2) (w 0x1024223428b8482 0xb7c17481b690eb 0x21e62e2864690ef 0x18d631c85d30c69)) (q (w 0x8d431cc0c504b1 0x182426d844c90f7 0x21fe06280fa90fb 0x19fc34086b102c9) (w 0x37c07d48818012 0x22162c086449107 0x221e2ee85e30c9d 0x111a444c5c704f1))) (q (q (w 0x175c219488b8b9a 0x178c21a44338876 0x9e221dc5f70c5e 0x187c317488d846a) (w 0x1024211488f8bee 0x224e30484509123 0x113e22785dd08a9 0x10da22ac4c906c2)) (q (w 0x225e06788958696 0xab444cc0bd04b1 0x1afa44ec5cd1137 0x172429546bf8e42) (w 0x6da450c445113f 0x14aa451c2dd05ce 0x198431948a58a16 0x51c3f748a78c3e)))) (q (q (q (w 0x19bc3f848a9908e 0x1c9c37e48ab8cb6 0x22be30f8632915b 0x22c615e85f9114d) (w 0x20a2459c54f0f79 0x18ca45ac7910a9e 0x22de32f861f0582 0x111245cc2eb0ca5)) (q (w 0x19843f748bb8b92 0x1f62455c8ab10e2 0xa1a45ec2eb05c6 0x1f9245fc60b05ee) (w 0xa1a460c78b0a92 0x15043f348c38c22 0x22fc3e048c58f16 0xd9422948c78fe2))) (q (q (w 0x232e11a825a9193 0x1142466c5ef0c29 0x171432148cf899a 0x234e1a2843091a3) (w 0x18c246ac4090849 0x90445f48d78c3e 0x236e1b3844e91b3 0x211a46ec2cd0c8d)) (q (w 0x14a46fc7950a9e 0x197c4574187830e 0x238e31182a091c3 0x9da472c21d036d) (w 0x10ca0f2c1e903ca 0x89c19141e9868a 0x23a6162830c91cf 0x23ae24485650c6d))))) (q (q (q (q (w 0x171c11b864305b1 0x13ce25584f291db 0x1aa2477c5710c69 0x1794318468d8d1a) (w 0x17dc41446a98bb2 0x17dc3d648f18bde 0x1c5c38148f38bf2 0x23d60d1838d0d9a)) (q (w 0xafc2af8599036d 0x60c14448f7856e 0x334122826691f3 0x23f6113831a91f7) (w 0xa1a47fc3670035 0xaf43194901858a 0x18ca482c5f91207 0x45408984890546))) (q (q (w 0x68c34886ce920f 0x242630582868d9f 0x242e17181830505 0xc6a486c2eb0255) (w 0x243e15e816710ee 0x874488c623036d 0x160432449138426 0x245e1208266922b)) (q (w 0x1aaa48cc4ab09e9 0x7240db46ab8d22 0x1e0440a801a9237 0x247601188ca902b) (w 0xc3248fc36708a5 0x6041414921859a 0xbbe17781b69247 0x249613585eb0871)))) (q (q (q (w 0x23fa493c2e3050d 0x186432348ff8662 0x24ae31084869253 0xa22496c4a509fd) (w 0x1734212492f8c16 0x1b3636681a29263 0x2382499c6010c29 0x18ba49ac5f70946)) (q (w 0x160429549378bb2 0x243249dc50b1273 0xa22486c14709a6 0x5643ab893d8c22) (w 0xb3413b493f82ae 0x250e2e682589283 0x1a124a2c61f0c9d 0x2436489478e46))) (q (q (w 0xae416081b69293 0x244a386fe9297 0x8d412b4947871a 0x253e39186fe929b) (w 0x6da4a8c4b30889 0x172c13b49538486 0x255e11a827692ab 0x145a347c6910d1d)) (q (w 0x6da348c4210b92 0x18842f64959848e 0x2576064842292b7 0x4fc278495f8926) (w 0x189e31381b692c3 0x13d24b1c4690f21 0x1a14004496587e2 0x7bc18d46858d0e)))))) (q (q (q (q (q (w 0x173421141ef83ee 0x35407d468784b6 0x25a6100830c92cf 0x55c0c48959050d) (w 0x25b6120826492d7 0x68a4a4c9490345 0x170c28b46c98d92 0x1bfe37f838c92df)) (q (w 0x19624b8c2b5036d 0x124c21349738956 0x25de01a826692eb 0x96a0e7c1cf04cd) (w 0x171c46e4979818a 0x25f62e3864692f7 0x19fe340867f0011 0x13c24bfc4930845))) (q (q (w 0x4cc27849818926 0x261617286509307 0x189a4c3c0d50895 0x6143c546278ac6) (w 0x1a04349805a9313 0x262e05780fa8d03 0x1a061c686810df5 0x190a4c6c61f0ca1)) (q (w 0x8d413d498f8b8e 0x264e2d684f49323 0x265622485cd04f5 0x4024cbc2f70cb1) (w 0x12ac22849998182 0x267611982869337 0x1e8a4cfc0af0871 0x17b24d0c7930966)))) (q (q (q (w 0x1f024d1c4170492 0x124c44849899312 0x2bc21149a58192 0x26a62098450934f) (w 0x22b61c688ad0e21 0x25c24d5c20d0e69 0x11ac3ca49718576 0x26be2668500935b)) (q (w 0x16ca4d8c3370865 0x227c22449b38aca 0x18c42908264913f 0x17cc30a85db0bbe) (w 0x26d604f80d28a43 0x18c42f281c904c9 0x1dc04741c9839a 0x26e62c08642936f))) (q (q (w 0x26ee2f884670c29 0x25de120897712d9 0x26f620c84c30899 0x3ac4dfc41b08a5) (w 0x3ac40a49c18c22 0xb9426586529387 0x2bc13349c58c22 0x27262698652938f)) (q (w 0x231a4e5c50b0a59 0x5cc13248c781aa 0x23d20d4c1a90486 0x14ba4e6c58b0b1a) (w 0x16044e549cf8b92 0x274e2e1852a93a3 0x12944eac3fd0a11 0x2766130852293af))))) (q (q (q (q (w 0x14d24edc4cd0a0d 0x88445149dd86ae 0xa1a4efc31d0646 0x88c0db49e181aa) (w 0xc7419182db05c2 0x27960c4828493c7 0x34a4e7c9cf0891 0x4433a86330946)) (q (w 0xb6c0db49e78016 0x182c172828493d3 0x26a622c89a893d7 0x98a4f6c3370a35) (w 0x2712018c02f0062 0x13c0c749c58cd6 0x20820c7c1f70502 0x246a4f7c8270b02))) (q (q (w 0x99c136824303e2 0x183429a426d8646 0x27c61db85089237 0xbba347c68f0011) (w 0x5bc13442ef85ea 0x15fc32849f38bfa 0x19440fc828493eb 0xbd6305861f05ea)) (q (w 0x90414581f70511 0x176c31181b703ef 0x73e0e7826893ef 0xa0a4fcc4cb1125) (w 0x16ca4fdc175058a 0x15fc32c49fd8b02 0xa12500c2c513ff 0xbbc1454a03858a)))) (q (q (q (w 0x281e285852e940b 0xa2a502c60b1409 0xf82504c2e50c16 0xbd44a543e180f2) (w 0x2c0694a0b8482 0x13c1424a0d8022 0x28462518434941f 0x6da509c1f50c4d)) (q (w 0x263250ac2bf056e 0xa0a50bca1503ea 0x253c3754a1985c6 0x286e1a1894f871a) (w 0x287631785e10a45 0x189c0db82f10ca5 0x17942ae86308c4f 0xaf418e826704da))) (q (q (w 0x19542ed865684db 0x63e0ab818e8cab 0xdba126c1590499 0x157c2d2436f8662) (w 0x168e2af85a28b4b 0xd52286c3350a19 0x117c22a4355865e 0x6460ab819088ab)) (q (w 0x5ca2bec55d0af9 0x5540b8417382aa 0x195e302828a82e3 0x15b22b7c5550add) (w 0x53c0be456d8aaa 0x5fe0a7817e82fb 0xd0a11fc151047d 0xca41ae4343864e))))))) (q (q (q (q (q (q (w 0xd7e194835e86bb 0xd020b1c14d02c5 0x5340b24341864e 0x22de2fc88b682cb) (w 0x2872485c0ed1215 0xb040e44a1d8bea 0x25ae307896a8393 0x6a2463c0df118d)) (q (w 0x50c4ef41a98366 0x277e18b8a168367 0x243a4e6c5571399 0x8d4476490f82aa) (w 0x22060a6888091db 0x22345c68b0011 0x1a2400446838d06 0x1a2636281a28013))) (q (q (w 0x68a362c6c70345 0x1b6411f41a38d96 0x8fe36d823e8d8f 0xe32365c6fb0719) (w 0x1c041c646d98dfa 0x1bee381838c8db7 0x18721c6c7050719 0x1cac30e46fd8e52)) (q (w 0x1bc639286f08c3b 0x1a22380c7250e1d 0x1c9436546898e4a 0x1a0e39386828d97) (w 0x1b62362c7270d89 0x1c8c34b46d98e4e 0x1ace39186b28d2f 0x1baa35ec7230d79)))) (q (q (q (w 0x1c8c37a46eb8e46 0x1ad639086b48deb 0x68a004c7210011 0x1c8436d41a38e42) (w 0x1a6638b86988db7 0x1a92350c7170d41 0x1c5c35746a58e2e 0x1bb638b86ec8d5f)) (q (w 0x1c5237bc7170ded 0x1c5c34547038e2e 0x1bee38b86fa8d17 0x1ae2372c6e70dc9) (w 0x1b9c36146b98dce 0x1a6e373869a8d87 0x1b5a351c6e70d45 0x203400d46d78dce))) (q (q (w 0xe5e1cb801a8dcf 0x6a199c3330035 0x1d7c00d432f865e 0x1c3e405801a8e0b) (w 0x6a192c3250035 0xcd400d43318662 0xe461c8801a866b 0x6a1cec39d0035)) (q (w 0x200400d47158f1e 0x1c863fa801a8e2f 0x6a391c7dd0035 0x204400d47259032) (w 0x1ca63fc801a8e4f 0x6a395c7c50035 0x1ff400d475f900a 0x1eae3d5801a8f1f))))) (q (q (q (q (w 0xe8200dc73b0035 0x1d8c1d040198032 0x3e00783a08e77 0x1cea00ac0150741) (w 0x1dec37343a18ef6 0x14360ad850c8dcf 0x1c3a382c14b0e09 0x1d84192470f8ef2)) (q (w 0xcd60ad8334864b 0x1c5239dc5f312ed 0x1dc438b47158e9e 0x1c863b287208e2f) (w 0x1c92391c75b0e45 0x1dfc39347258f0a 0x1ca63b487288e4f 0x1d7a395c7570e55))) (q (q (w 0x1db43c7475f8eea 0x1e3e3a987aa8ec7 0x72200dc72f0035 0x25ac14141c98bf2) (w 0x1eae18889de8e5f 0xcca3e2c5cb04b5 0x10d421984170696 0x25223eec5f70946)) (q (w 0x20523fac239046e 0x219c00780150032 0x1ff6156830e8ff3 0x15f4400c1d70c65) (w 0x10cc1dd85e3100b 0x128c21d85f7086a 0x203611a82589017 0x1ed2408c2ef1211)))) (q (q (q (w 0xc3240cc7bb0b02 0x5a41344867841a 0x25de2fc824112d7 0x13fa402c8050c5d) (w 0xeec40249df87f6 0x17dc447861f0862 0x72c5094a178946 0xc8418e86530caa)) (q (w 0x284e30484df05d6 0x28543d582e90641 0x86411089e88f57 0xc8250fc323063a) (w 0x285410c8a2185c2 0xcdc21c4a1f943e 0x1eae3d5831c9447 0x90c512c03504c9))) (q (q (w 0x7c40db81a98352 0x9b4191831d0392 0x10342058946944f 0x28ae0e9857c9453) (w 0x18cc1328a2d877a 0x28be2ed85df0c62 0x2442518c93104b1 0x244631a8633039a)) (q (w 0x289a519c61f0ca5 0x5ca513c2bd0bf2 0x994133803503a6 0x28d631a86330bca) (w 0x6a612181a904cd 0x28de1108219036d 0x24a251cc0d70d09 0xfac1c64929895e)))))) (q (q (q (q (q (w 0x159c2d84a3b87ca 0x13dc47585b8947b 0x15542ab85b291d7 0x290605f8422947f) (w 0x243534a438926 0x1c742b746a781ca 0x8f413c471d8df6 0x3c44934a4581ae)) (q (w 0x259a493c6110482 0x12bc2784a47825a 0x28ca525c48b1493 0x28ca526c60909be) (w 0x159446b4a4f8c12 0x294e1de857c94a3 0x18ca52ac5cd04f1 0x1e40464a578c46))) (q (q (w 0x137c1758a4e80f3 0x12345244a598cc2 0x296e22d84349493 0xc9252ec4ab0c8d) (w 0xde252fc0cd019e 0xef4319436386c6 0x298e1b0887c94c3 0x18cc1de849f0ff1)) (q (w 0x234a532c61f11ae 0x33c47f4a67894e 0x121c21a844d0142 0x299c3fc849f09aa) (w 0x1e042fc845b14c6 0x29a6304861f0826 0x29ae26e84d70ff1 0x299c30880f108a2)))) (q (q (q (w 0x1a2a536c41308b6 0x643914a6f8162 0x9da538c00f002a 0x543924a738b8e) (w 0x28ca53ac86b001e 0x12242114a778cc2 0x29ee2b285b094f3 0xb5253ec2eb063d)) (q (w 0xc6253fc6e50c36 0xfac27b4a8185c6 0x15542ab85b09507 0x54c28c876e950b) (w 0x36c51c4a87829a 0x2a2607987249473 0x1b8246dc0ef11b5 0xb5e14782d70346))) (q (q (w 0x196248fc0ef123d 0x17fc44b4a8b8c12 0x3a40778814912f 0x270e07989c2951b) (w 0x2a3e0ef81e10c89 0x2a4619583270841 0x2a4e0ef81e10c91 0x2a3a54ac66111ad)) (q (w 0x29ce0ef81dd14e6 0x1b4254bc66914f9 0x1b2c3834a998d12 0x11321fac3f51537) (w 0x15b254ec60d06ca 0x1a3c3774a9f837e 0x2a8619380290682 0x2a8e209845b08a1))))) (q (q (q (q (w 0x28ca552c65d1289 0x156428c4aa785ee 0x157c0fc894a9553 0x77413e4aab82ae) (w 0x50c54b4aad83be 0x2abe022852e952f 0x2ac60f081dd1395 0x28a2559c50b0a31)) (q (w 0x2a4421184270672 0x2ade1e7852a956b 0xaf448b4ab98796 0x10c5574abb8bf2) (w 0x182426f8652955f 0x1b5255ec61f05ee 0xe941a046d58d0a 0x2b062858516957f))) (q (q (w 0x2b0e2fc82bd12d9 0x1a12562c2e50635 0x1912563c6ff0162 0x19cc3ed4ac985aa) (w 0x104c52d4acb901e 0x9ac2f2863294b7 0x2a7c367871e959b 0x155c3214a9f8aaa)) (q (w 0x186c3234acf8ab6 0x22c44344ad18592 0x19843f64ad38fd2 0x19cc4374ad58cba) (w 0x145a56bcad50fe2 0x17e45664ad98762 0x2b6e2858aae959b 0x190a56ec5650c5d)))) (q (q (q (w 0x2b7e25a84f50792 0x173a554c5551551 0xe419745118a22 0x2b8e066871695c3) (w 0x1c5a572c57502e5 0x2b9e0078019002a 0x2ba6209845b1191 0x2b82575c2c50c8d)) (q (w 0x3c41464ae182aa 0x2bbe255844e95db 0x1fac5384af181aa 0x2bce0ae851c94e3) (w 0x1a461d283a90d21 0x145a577c35715dd 0x191257ac5550ab2 0x15d446b4af78c36))) (q (q (w 0x22ba57cc5f90582 0x2bee2fc88af8cba 0x1bfa57ec0190661 0x197457c4aff8dea) (w 0x3c00a87289603 0xc6a581c8350032 0xb8c18d4b0585c2 0xd9c0798452960f)) (q (w 0xd141bc4b098c22 0x2c3656888f49617 0x2a365468a6b089d 0x19524bdc97b04f1) (w 0x50c18f4b0f85d6 0x104c54e4b118456 0x188c3184a9d88b6 0x2c561e384f09627)))))))) (q (q (q (q (q (q (q (w 0x293c4a281fd0c4d 0x1cec0b94b1795f2 0x18c258cc5f312da 0x2c6e0db894b0aea) (w 0x2c7625a84af0df5 0x2c7e25a84af0dfd 0x29d6435801914e9 0x22fa590c4df102d)) (q (w 0x196c46b4b2381e2 0x2c9e24484f0964b 0x88e111821b036d 0x2ca60ac815504c9) (w 0x115a57ccaf910ed 0xd9c57e4b2b86ae 0x543934afd86c2 0x145a596c8630032))) (q (q (w 0x104c44b4b2f874a 0xd8426e844c9663 0x5644ad83a09667 0x25ea59ac3350662) (w 0x1584286497b859a 0x289651282668a1b 0x251459bc1fd0b49 0x29845924b39949e)) (q (w 0x2cee024837894c3 0x18c1a383ff06f1 0xd9c079844e967b 0x2c8e1208b22967f) (w 0x2d062b984a7111d 0x27925a1c0770119 0x2b9413249e585e6 0x176c2ef8631144a)))) (q (q (q (w 0x2d16558830c95cb 0x1962548ca910fe5 0x2ae427a4b4789be 0x2d26023835c9573) (w 0x84258acb1509ed 0x5e413b4a999532 0x5ec13d4b4b8596 0x1b243458a39169b)) (q (w 0xf142954b4f8d9a 0x2ae655c83c98792 0x2325a8c2330b9d 0xc3a5a9c08f005a) (w 0x6041424b558412 0x2d662a6878a96af 0x2d6e19f80c3084d 0x234047802d00e1))) (q (q (w 0x2d7609c8980805b 0x2425afc0d50505 0xfdc2834b6180e2 0x1f25b2c4d116c7) (w 0x1f6093812503f6 0x24ca092c66d1199 0x17e413641fb8cc6 0x182c4c6426d8cea)) (q (w 0x2336338862e8cc7 0x18ba5b3c4a30865 0x182c3d54b698ae2 0x88c51047ab85ca) (w 0x278e4f182b7142a 0x24ca5b5c51f1009 0x16f454a46658cca 0x26342cc8a150636))))) (q (q (q (q (w 0x1eae33087aa8b7b 0x278a499c6611319 0x19bc30a49e38ce6 0xfc427b4b6d8bde) (w 0x2dc630087a296df 0xd0a572cae5145d 0x1c525b9c67f0dd2 0x1c525bac0e701da)) (q (w 0x18ca5bbc0cf019a 0x17cc30f865b1416 0x2dee027819096f3 0x190a5bec2010b65) (w 0xe3c2544b7f8b0e 0x2e0e20984309703 0xc625c2c6011465 0x10c25c3c143146e))) (q (q (w 0x18d25c4c4650692 0x52450f4b8b8946 0xfdc59d84548293 0x126c21784a1002a) (w 0x100c2834a1f86ce 0x11d42114b3b88be 0x54413b4b8d88de 0x37c2244b8f829e)) (q (w 0x2e4e19583291723 0xc9c19580c50849 0xc6c58289e8972b 0x2e5e05f842493d3) (w 0x140a5ccc3270656 0xb3440b4b9b8cea 0x2e7e09880fa973b 0x2e8621880370869)))) (q (q (q (w 0x13da5d1c13301f5 0x9145704ba58266 0x3ea570c26304ce 0x2ea60998ba7817a) (w 0x10e25d5c13f01f5 0x2fc4414ae195c2 0x25d605f8974975b 0x173a5d7cb930fed)) (q (w 0xcb41958bb1846a 0x2ed62598b5c9767 0x1ea25dbc5990ca9 0x17e45dcc7f3172a) (w 0x32446a4bbb8bee 0x2efe22c8bae977b 0x1fcc52f85ff086a 0x2f0623e84831732))) (q (q (w 0x10c4050803701a1 0x2f0e23e8483086a 0x1fcc5df81471735 0x12045e087a9172a) (w 0x2f0a5cdc7c308fa 0x1fcc3fb85f708b6 0x1f0c1278b951726 0x2b8652f8ae0977f)) (q (w 0x2b845e0c9750fe5 0x2efc3d482bd0bf2 0x1fec23e8483064e 0x257c3d44ae19736) (w 0xcac2fb85f90fe6 0x1fcc2498a909737 0x2f165c887f6977f 0x2f1e195832908b6)))))) (q (q (q (q (q (w 0x2f1c5e14bc9886a 0x120c5df8bc914be 0x962241cb9b08fa 0x2efe11a8b9b855a) (w 0x145a5cecb9d0611 0x1ffc5e1c32d064e 0x19c431785650ae2 0x2e725e5c47d090a)) (q (w 0x18dc31782a30cbe 0x1fdc25f8444973b 0x205c3678a4f0e32 0xb2c16682c70416) (w 0x18ac184830f058a 0xcac1c183290546 0xe0e1c488070eba 0x117c1c4c1450a01))) (q (q (w 0x1ce45c987f7080a 0x205c166830d041a 0x12145ce838311c2 0x2f2c407847d0902) (w 0x2eec09884830ff6 0xe0e57087db0f86 0x11f630385910c9d 0x120e195832912a1)) (q (w 0x62242c1390611 0x133c32a462b87f6 0x6400783248e73 0x2b860648b9a949f) (w 0x5a43c64b9d846a 0x2f361a484369797 0x98a464c60d1191 0x2f2c1924bcf857a)))) (q (q (q (w 0x2f2c05582669797 0x2f2e5e782bd0bf2 0x19525e7c54d0f19 0x10943f94bd189a6) (w 0xcac5e580af14be 0x138432a4bcb864e 0x2f0a5eac59717a7 0x2f5e3ff86310aca)) (q (w 0x24ec06a88c91005 0x205c0998bc701f6 0x19d43308acb0ff6 0x1ffc17e832917ae) (w 0x1fcc5c987f70826 0x203415185f7172a 0x185c5ca87f3017a 0xcb419582350b9e))) (q (q (w 0x2f5e5e587a90f86 0x17d430f82bf0c61 0x21dc5264bd98af2 0x20243b0866117b2) (w 0x42c0508bc897b7 0x104c2fd8633053a 0x2e4c3fb8b950fe6 0xcac30b85ce97bb)) (q (w 0x1acc0b24bdf865a 0x20c037869f17c3 0x96448384f70562 0x1fec09988cb0202) (w 0x145ee84890946 0x2f4287810306fa 0x2e543f985fb17be 0x24e4401437d846a))))) (q (q (q (q (w 0x3ec06a88c9120f 0x2b2c3fd8133178e 0xca405e837d0cea 0x205c20982fd065a) (w 0x1fdc5ca87f317b6 0x2f2c3d48bd71726 0x22621bec7c30706 0x117c3fb4acb846a)) (q (w 0x117c4fc4bcb9726 0x1fca4fccb930fee 0xc9c1958459172e 0x1144306890697af) (w 0x2e4c3fb84cd17ae 0x18aa483c32d0652 0x19c431784ff0ae6 0x12242518a908c57))) (q (q (w 0x2f5c22885db0c56 0x203c5d78809099a 0x2b44fc8817120e 0xe0c3e185f9014e) (w 0xc2415182668c57 0x2f1c44949078fb6 0x241c16688171642 0x2e4c3fb89750fe6)) (q (w 0x4c42fc87c3064e 0xdf431587fb0fb6 0x2ac05380ad0142 0x2ae11a889a814f) (w 0x1ea2056c5f71421 0x1f0c053862b8156 0x2e82053c37d0fb6 0x104c5d7490788ca)))) (q (q (q (w 0x17dc251890713f3 0x15cc3174b21864a 0x2e643f94baf8912 0x9e406a88ce9733) (w 0x1f0c5908b98919f 0xc9c4ba4b21814e 0x18ac52f826697af 0xe0c085829f053a)) (q (w 0x2f5c3f985f70fb6 0xdf40538b210ff6 0xf6422940a78f86 0x196c5c2410b88a2) (w 0xa7e0a28506853b 0x146226805108a1 0x13fa1bec3bb0af9 0x13fa1c1c3e30956))) (q (q (w 0x2cdc329462b89a2 0x2e163008b218c9e 0x1f0a2f9c5f304cd 0x17ec5e64bd79726) (w 0x299e2fb8a66979b 0x25925edc41308b6 0x2f6c00a4bdd827a 0x116c46d848109ba)) (q (w 0x1fdc0538b991012 0x137446d40a797ae 0x2f5e22d844e8903 0x18d25b4c5f516d1) (w 0x4c418449f193e2 0x133422f88da97c7 0x2f2e5e587c297cb 0x9a25f3c4d30a09))))))) (q (q (q (q (q (q (w 0xd242194be982d6 0x2fb654e880297d7 0x2c4a527c015149d 0x20245274b138ae2) (w 0x2fbe2a4878c949f 0x2f142098a1f0861 0xcac404832914be 0x2f162688500943f)) (q (w 0x27e62ff89f91421 0x200a495c4c31255 0x298c54e88171276 0x1fdc49580150992) (w 0xd14217842b1726 0x17fc4fc8a5f143e 0x1f0c05388090652 0x203c5f787ff1796))) (q (q (w 0x240a053cb99179e 0x4b44eb442b8cea 0x27e60538bb89207 0x1fca508c2cd060d) (w 0xa8c44c4a1f972a 0x8d42fb86331733 0x226c3ed4bb98c2e 0x2ece5dc8bb29137)) (q (w 0x8d45d986751135 0x1f0c05387a913f2 0x18da053c9f90946 0x8d440682a317be) (w 0x27e62f1862e9137 0x17dc1d983b70862 0x8d416682788767 0xa7e269829e9767)))) (q (q (q (w 0x2a625dcc0d504f1 0x2c5a3aec8070eba 0xfc448c4a998cba 0x1a6406a805b089e) (w 0x4cc35b80fb0202 0x2f1c52f816306ce 0x109444d87f30f52 0x1c002832b015e)) (q (w 0x1fdc5e185690aca 0x1fec28d8bbb1726 0xc9c19687c3014e 0x2fbc3ff8bcf101e) (w 0x1fdc2098bc8800b 0x143e18bbb1726 0xc9c05387fb1782 0x24ec2558bec800b))) (q (q (w 0x298c099881709e2 0x2f6c209849f149e 0x142448a91178e 0x2fbc3ff8b930fee) (w 0x1fec1948bcf101e 0x2e0a002c7c3014e 0x135c22840078692 0x106422840a78832)) (q (w 0x1f0e30f89c48d33 0x18ba44dc2ad0611 0x17d430f85710cba 0x271630589969233) (w 0xa1a527c2f70509 0x17dc2184a5f8bd6 0x197c4474a918946 0x6141444b178946))))) (q (q (q (q (w 0x2eee11982589707 0x24e25e0c4cb0c9d 0x5c249cc32d0652 0x41c15041d183a2) (w 0x2f1e0318378820f 0x9ea5e4c0c51105 0x643904bcb9116 0x2f3e4128015001e)) (q (w 0x61e1b68075030d 0x9ec16380951291 0x9921b6c2771696 0x23924a4c16b0486) (w 0x183c14248e58426 0x2fb6204844897bf 0xd5601b842f06a9 0x2fbe1d8846f0719))) (q (q (w 0x23d2574c60d15d1 0x5f25f8c2d105a6 0x2fce295852f03ce 0x284a1f0c3f907c1) (w 0x24aa509c66b028e 0x2722495c49d0832 0x2fd62f185dd0cbe 0x2fde1fb83fd0029)) (q (w 0x175c2f189d90c6d 0xbbc33149d98bce 0x37c44582788cc7 0x75c14c81b697f3) (w 0x2cb25fdc6330c5e 0x662596c863001e 0x9625fec035005e 0x17ec00347f58fea)))) (q (q (q (w 0x234e25088d2800f 0x7fe0ff83df0b49 0x38c13d80470891 0x2ffe1e2835e87bf) (w 0x2d5a0fdc46b03f5 0x16042964c0185c2 0x1df4602c7731807 0x53c3a685390a8a)) (q (w 0x33c4b54c0782a6 0x3cc47c496b8bfe 0x64c177828491f3 0x1ddc0a58269039e) (w 0x2cc2604c60b0482 0x15046024b3188b6 0x1e0c602c153029e 0x904561819313d6))) (q (q (w 0x1df433989e89817 0x2b0c0b381971816 0x27a63bb814b057a 0x1df2605c0f10511) (w 0x23a44844c05980a 0x3ec29680d50b56 0x30242a080af0ee6 0x15246028a870f06)) (q (w 0x9040a9814f027e 0x1df44f487590bf2 0x282a2d5c74d0a9a 0x301c13287830cbe) (w 0x9043bb814b02d6 0x27a62d5876b0bf2 0x52c32f8a0b11ad 0x16ac3b585f90eee)))))) (q (q (q (q (q (w 0x14b42c087828b57 0x15942a087730b56 0x1df44f4876f0a32 0x54c0a6814f0a9a) (w 0x183c4f245ab8e9a 0x604179828293cb 0x2a1e255844693d3 0x23442234c058cb2)) (q (w 0x18242658a3291a3 0x25045c78783058a 0x9ea603c151029e 0x18c2604c151029e) (w 0x1e0a606c4a50afa 0x19d432f87591282 0x16ac3aa8151029e 0x9ec06f8766981f))) (q (q (w 0x303c0a8814f180e 0xc72603c5ab0eaa 0x1d545c78147058a 0x1d6415e8c0f0b56) (w 0x116c5e64c07980e 0xb145264bcd8826 0x181c4c64a4d971e 0xb145c745918b22)) (q (w 0x5440a78940981f 0x2394607831a9823 0x17e43bb814b1292 0x303e15e85ab0eaa) (w 0x159418d89130c61 0x1dbc5c78519058a 0x5343bb814b181e 0x16ac3aa85f902a6)))) (q (q (q (w 0x1d9a3b7c74d057a 0x9ec3c180df149a 0x1d640a8814f1282 0x1dbe2d587550ede) (w 0x12242b282a30c6d 0x50427b85b9061e 0x254a489c20d07e2 0x52c131826702ce)) (q (w 0x28415049538eee 0x59c12f8705036e 0x97e3bb814b02d2 0x9942f5853308ad) (w 0x61a12fc95304be 0x252c12f405d80ba 0x14b43b9859d00ba 0x182426f86590afe))) (q (q (w 0x52c0a780df0ece 0x302406a81530eee 0x1cb45c7874d058a 0x1df42d587551226) (w 0x187c33087590cba 0x17e4603876b0ede 0x19cc601877c80bb 0x1d620a5c153029e)) (q (w 0x1d320a5c14b1822 0x1e0c0a587730a82 0x1dbc2d5875500ba 0x17f415a894880bb) (w 0x53e09781008297 0x54e1df81d90af9 0x96a0c3c4911505 0x1743a8814d02a2))))) (q (q (q (q (w 0x54605789b0829b 0x26da12fc5991429 0xf542844533842a 0x1c1625989608b57) (w 0x1cb620184650a11 0x2b7c1e285c512a1 0x12ac1f184f48e9b 0x182c17289328eab)) (q (w 0x1d9e25289f08eb3 0x1d423b5c6f10dd1 0x1760a6805d017a 0x2c920a6c3b906a9) (w 0x19845ec43558bde 0x164632e85908ea3 0x2a5a003c45b000d 0x17ec5c4422b8456))) (q (q (w 0xece1da83b28edf 0x10aa3b9c5f51625 0x184447c442b8bf2 0x1df62aa8bee8eef) (w 0x29823c1c4650fb9 0x198448747dd8c3e 0x243e2fb8a6c91f3 0x28ba4a4c65f142d)) (q (w 0x17dc53249538ba2 0x1c762aa871c9363 0x2b924dbc6091671 0x17e451a49f18ba2) (w 0x28be3348af8942f 0x2c6a0a4c6750291 0x19842de4a358bf2 0x1f7632d87dc8b7b)))) (q (q (q (w 0x2a62348c3a70d21 0x27c4df4a4d8c12 0x29860b38ac2937f 0x299624584910719) (w 0x29b602e80bb14dd 0x96a537c0f10f81 0x1745b94a8382c2 0x2a6632f8944952f)) (q (w 0x18d256fc50d0bd9 0x100c2824ae58776 0x2a9e3058aa695f3 0x171c3fa85890c85) (w 0x17412e825902be 0x1a2c2c486cc9627 0x171c11c82370c86 0x1742b4851504b6))) (q (q (w 0x8443ae86d49637 0x255429646d580ba 0x3f23aec1e103be 0x213c573495581be) (w 0x187c30585ec95cf 0x15d41608634964b 0x100c23284fe9673 0x2e2601f817c96e7)) (q (w 0x103c5c7c0d9088d 0x1ba4365867f095a 0x251a5ecc05d0682 0x21d422280d906b2) (w 0x1c4425f494780ba 0x159c28b4bef8db2 0x301e09b84f69807 0x15b2604c59d0cb1))))))))) (q (q (q (q (q (q (q (q (w 0x303e28d8517038a 0x5400780190035 0x16ac2814c118e8a 0x304e32d89448b57) (w 0x30560ee81e70b6d 0x2a425bfc5c516fd 0x133c2824c1788b2 0xbac4e44c1987ee)) (q (w 0x16dc0df871c9393 0x4ec5aa4c1b8b62 0x124026844e96ab 0xeb42b488f4809b) (w 0x307602e851b0a32 0x26f630683651379 0x190a5e3c34b178d 0x191260fc619096e))) (q (q (w 0x1be41af48899112 0xcee19d84249843 0x17425b84b911e9 0x309611b86389847) (w 0x13c2613c65f154d 0x2732614c4f5074e 0x17433f49cd80ba 0x2602e80088cff)) (q (w 0x28a2341c05d0d05 0x1743474a2980ba 0x1a1602e86848d1f 0x1b32345c05d0d15) (w 0x17436746cd80ba 0x1b2602e86c88d9f 0x1b12344c05d0d11 0x1740d146c580ba)))) (q (q (q (w 0x2ad602e8ab48347 0x2c32353c05d0d4d 0x17447a4b0d80ba 0x2b1e02e8ac691eb) (w 0x2a7a550c05d1541 0x17416b4a9f80ba 0x28e602e8a3885af 0xdb25a7c05d169d)) (q (w 0x1745f8436d80ba 0x17602e87f497e3 0x1fd634586c102fd 0x5f2615c68b0d99) (w 0x23d2616c68b0d82 0x6da104c3f50412 0x179431182890302 0x19fc3494c2f8bb6))) (q (q (w 0x30c6541869380b6 0x2202619c68b0d6d 0x3144bc8c310046 0x1b2435e817c9863) (w 0x304e3008c12986b 0x6400780150ec5 0x1a3c1c64c379086 0x9ec2e5852c9873)) (q (w 0x5e416989569877 0x18440758450987b 0xee45724c3f8836 0x97e12f89328773) (w 0x220249bc5e5126d 0x220612b8259004e 0x2b960d281af0585 0x37401181bb00b9))))) (q (q (q (q (w 0x310607d810104ba 0x310e25884ad0dfd 0xa0c408818112b1 0x2e0e3078b8292b3) (w 0xd2c219802f06f1 0x8d406f8278988b 0x31260c28534988f 0x1e72625c5410f39)) (q (w 0x17d43184c4d844a 0x18d2627c55d0ac6 0x18c2628c55d0912 0x314e2ae85630bee) (w 0xb143e98235119d 0x1e72467c5d70ba2 0x2943734195832a 0x158c51282670bda))) (q (q (w 0x1bd41af4c558ac2 0x177c5124c578dfe 0x17e43184c598ba2 0x27f262dc55d0ac6) (w 0x109c431886b0a2a 0x1a1c3ce822705d6 0x209457387b9018a 0x17dc6278c5b0912)) (q (w 0x158c10086350c62 0xe7c18883150aba 0x312c42c83950736 0xc5606280fc8623) (w 0xea454dca9b07e5 0x16dc60f84b30972 0x154c2c089fd11a2 0x157c5e84c4f9012)))) (q (q (q (w 0x317e251888e98bb 0xa1a550c0b31541 0x9f25bdc28516f6 0xa8c5654c618c82) (w 0x182c31887d318c7 0x157433089330ba2 0x319618885630abe 0x319e15e866118b5)) (q (w 0x962632cc650f72 0xaf43dc80bd131e 0x15742b186310546 0x15a41f488f498d3) (w 0x186c30c81e30ace 0x190c32489fd0b6e 0xe542fa8ae71396 0x20242a9839f0736))) (q (q (w 0xfc46034c6b8b02 0x18dc61b8489180f 0x31ac63483170cea 0x30442ae85630402) (w 0xe541cf839b044a 0x1e7411388630b02 0x16da18bcc6510d6 0x80433a8c3707e2)) (q (w 0xe7c1cd82251822 0x89c4318581072a 0x31a6632886b0f3a 0x14ac37f80470d09) (w 0x1ac23c83e90a5a 0x16dc2e5823900da 0x4bc12c811d022e 0xaf424487b9017a)))))) (q (q (q (q (q (w 0x158c318862f0546 0x1ae404855d0aa6 0x1bcc5f88c4706b9 0x15a414286d90fa6) (w 0xf2c0ba80470ace 0x2e3449d89cb13fa 0x1ee45738825018a 0x17642fc85f50bee)) (q (w 0xc5c634806b0ba2 0xc4440485530402 0xe7c1cd82251822 0x89c4318581072a) (w 0x1ae632886b0f3a 0x158c20986110bd9 0xc462ff82410ac2 0x112a18bc0df1795))) (q (q (w 0x14ec117439b81be 0x31340d881ab0a82 0x3082035c06b10b2 0xd5c4c345d98d1e) (w 0x261e3078535051a 0x111a610c2bd18b5 0x181c4994c4d81c2 0x31a624484f698cb)) (q (w 0x31ae2fc84a90c6d 0xe542b18c210cea 0x8b2636c55d073e 0x6c40d5853b0a82) (w 0x12ac4cb4c6f80d6 0xcc2638c55f0ac6 0x25ea01bc0370142 0x30e24bdc4b301be)))) (q (q (q (w 0x17dc3174c73878e 0x9da63ac55d0ac6 0x29545c84c7792fa 0xab43dc4a5581be) (w 0x305e2098c1698f3 0x128c2fb84131741 0x157c3078c4898f7 0x2d2c47a4c7d8ac2)) (q (w 0x18641d481c70792 0x16dc57b85c70b86 0x154c2c0888513fa 0x31bc42c82011012) (w 0x31fe03587eb059a 0x218c11481350e89 0xb34508830d18fe 0x31fe03587eb0402))) (q (q (w 0x170c2958443189d 0x218c2c088850c92 0x216410087450452 0x8046274c8198de) (w 0x10e2627cc6f10b2 0x11dc37e49ed93da 0x1a1420884470b9e 0x142c404827b02f6)) (q (w 0x1bf62a981a30d92 0x1bf4071827506d9 0x964163815f02c2 0x20242a9830704ae) (w 0x216411a8b4b0402 0xab403587eb18de 0x23d21b6c06b0fd6 0x2d1c43546fd8596))))) (q (q (q (q (w 0x132c32c4b47859a 0x30d2641c55f0ac6 0x27f406e89cb0ad2 0x8a44318c4f0b02) (w 0xab4187813b0e8a 0x154c16482cd059e 0x216403587eb0402 0x134c32c422998de)) (q (w 0xb14114886b18df 0xc1a114c55f0ac6 0x1fac1008229055a 0x3b4373422980d6) (w 0x158c1628b46990b 0x71c28c4b478abe 0x18244354c878382 0x2f025a3cb47059a))) (q (q (w 0x2f062af85630c12 0xa0a644c1eb11e9 0xaac3674c8b81e2 0x38c4e74c8d854a) (w 0x4fc18649cf86b6 0x1fac10082c5191f 0x4e41874c9180d6 0xdb43dc82650546)) (q (w 0x182430588350fa6 0x324432885d10bbe 0x157c2b18549109e 0x1e740cb863b0402) (w 0x1faa1b6c06b0fd6 0x1faa648c06b12d2 0x25cc2784c938272 0x18dc13284890bbe)))) (q (q (q (w 0x1ee418785f90546 0x324c64882c50ffa 0xdb42e0822d032e 0x6c42af85630356) (w 0x1ac3f582010aba 0xdb432f884286db 0x157c1628bd08b83 0x2f462a4879c92e7)) (q (w 0x316c2e882290f71 0x158c18382a30c62 0x1fac4b982010aba 0x2f0441a879d00d6) (w 0x213c1b688430b82 0x153c3ce422997a2 0xb3464587d286db 0x4c418645c1858a))) (q (q (w 0x8a463f886a97a3 0x17442ef826498ff 0x31fe63f879c9917 0x1ac3f5824118f1) (w 0x8042e083071816 0x8a4435806b0fd6 0x302e63f87d30c22 0x8b46058c811069)) (q (w 0x6ac0d8823100fe 0x8b6114886b00d6 0x1f4a63fc54d0f39 0xb141668c4f16be) (w 0x218c118822d00fe 0x1fac0d881ab18fe 0x20d4114886b00d6 0x182c327406b9816))))))) (q (q (q (q (q (q (w 0x1ae0ca806a8453 0x2f620cac58511e9 0xb34324422d8056 0x2f6634586c08463) (w 0x23d2605c15d04b9 0x108a627c5690ace 0x182c4c24c81880e 0x218a4c2c55f0ac6)) (q (w 0xb8c190486398fe 0x324651c86c898ff 0xe6a649c03502e1 0x3c4551439b8966) (w 0x162c3214c958c22 0x37c5f9458b896a 0x325e2858adb0886 0x296a64cc4b90719))) (q (q (w 0x3145184a5b8bee 0x32761648af69937 0x11124d7c45f135d 0x28ea64fc3c516fe) (w 0x37c43a4ca18d9e 0x182c41a87d31947 0xbdc6374ca58c12 0x158c43a80df0fa6)) (q (w 0x2242637cca50abe 0x1a3a652c87501ea 0x2162653c0d901ba 0x32ae2c08ca98a82) (w 0x32b63ce88630b6e 0x111442c835718f9 0x186420789b918fb 0x2a6a657c79d10c6)))) (q (q (q (w 0x32a254dc8090aa6 0x2a6c658c3a913fa 0x218c09d8cad193e 0xb343e98caf0f3a) (w 0x159c29c884e9537 0x16042c388f510b2 0x154c2dc85b7038e 0x32ce3ce88631012)) (q (w 0x327c1578cb111e9 0x32bc54d830f1966 0x1e7443188090aa6 0xb343e982c9059e) (w 0x25ce32f89729537 0x2a6e4218a9b10d6 0x21e43e9858118f9 0x1e744318bf90c92))) (q (q (w 0x317c6378824993f 0x2a6c64f886b0cbe 0x31d254dc8430aba 0x17441434c5f8946) (w 0x1f4c317893705c6 0x108c06a80df0912 0x209420480c510ea 0x19d461087b918be)) (q (w 0x158c54d8c758fd6 0x21aa54dc8430aba 0xb143088c830b82 0x15ba2e0cb470fa6) (w 0x16044fe89cb0752 0x17040ba818510b2 0xabc367871f195a 0x218c2a98131061e))))) (q (q (q (q (w 0x21ac16482cf0f3a 0x2d1c3e986111906 0x278407d45c1858a 0xc845cc812d0466) (w 0x278603586110636 0x21ec1518147063d 0x314641c9e10fa6 0x308462f87b9104a)) (q (w 0xb142e087eb0cea 0xa8c31a45c180d6 0x25f421182590912 0x1ee441280c510f2) (w 0x2f046108c5f10d6 0x17045e887eb0cea 0x210c2ae8a9b106a 0x268c642828a9537))) (q (q (w 0x14b25e8c5610ac6 0x23442e180dd186a 0x32a4642c5811372 0x1e7443185530592) (w 0x327e4b9886b059a 0x2b4443c8c8518f9 0x2fe43e988630aa6 0x317c4124c7d8f3a)) (q (w 0x31f4435865f18de 0x218c1058205193e 0x31be2ae856318ea 0x9401e8b1317c1) (w 0x326c07d810104ba 0x218c4048553018a 0xa2c3dc89a9104a 0xb2436480f1099a)))) (q (q (q (w 0x25cc3e9886b0c22 0xb1418182ff168e 0x218c102820b0aa6 0x1e74655864892e7) (w 0x197c5e04b1390c6 0x21ac4b98b129783 0xb1464149739782 0x317c41280c500d6)) (q (w 0x6f447a4be18cea 0x186c12c85870756 0x192421284230c32 0x2f8443c864712fa) (w 0x1ee441280c51526 0x1fac33a8c2118be 0x20d45e0886b12e6 0x20242a98a9b18de))) (q (q (w 0x16c24b9c84310c6 0x28ec2db8a9b837e 0x11c61a817d0d86 0x186c296852b03c6) (w 0x26e42c085c30c32 0x20242a98c4b10b2 0x2f86431897304de 0x30c1bc833711a9)) (q (w 0x36406e868506ae 0x21d423686ff088a 0x154c20e848b0812 0xdb44b984e31012) (w 0x11c1164c6f906a 0x142c4e585170a56 0x213c40485531566 0xc3c2d685af0a92)))))) (q (q (q (q (q (w 0x20942fb86370546 0x15742b1883518de 0xf8c27884891852 0xfc43a2806707ca) (w 0x218c09f84f50f3a 0x17e43dc422d92e6 0xa8c1558637109f 0x15742b1820b061e)) (q (w 0x216426f822c98df 0x196449987eb0a82 0x158c5f0886b0c16 0x24ce162879d0abe) (w 0x103c1f28021158d 0x13d461480fb01fe 0x4cc2258447008e 0x218c40485531796))) (q (q (w 0x2b1a5f0c0df12e6 0x30a407d8ab90186 0x23d263ac8090aa6 0x4cc63a4c7d8922) (w 0x14b42958275008e 0x16044dc85c30c32 0x25cc625885910c6 0x194263ac9330fa6)) (q (w 0x157c2b186090cc2 0x2445d080709907 0x1d14033814308b6 0x13d44b2848907c6) (w 0x17dc099841309e2 0x320c4358c75104a 0x2f8441a8b470fd6 0x6ac16289330fa6)))) (q (q (q (w 0x218c3ce806b072a 0x19844c2407192e6 0x1fac48a886b1267 0x1f4c6258859045a) (w 0x218c038883517c2 0x18dc152884e845b 0x122c1f282a311ea 0xc2410582050912)) (q (w 0x323c27884f51852 0x15742a98563027e 0x1c44b988631012 0xa8c2fb8636909f) (w 0x13c418488250912 0x15742b1813f109e 0x320a427c07112e6 0x2c4c4b9c86b05d6))) (q (q (w 0x1c4116884f0fd6 0x1fac33a832080e3 0x8b6035812d0262 0x36406e80250d1d) (w 0xe3411680fb0202 0x20242a984b9096e 0x8b61d5884300e2 0x8b4435865f18b9)) (q (w 0x308a116c843017e 0xc3415782a7040a 0xb8c3f581310612 0x1c443188090aa6) (w 0x197c114484f858a 0x8b2114c55f0ac6 0x235444883ab109e 0x210c114886b017e))))) (q (q (q (q (w 0x16c2116c0710956 0x82c61183a70762 0xb3c1648131061e 0x218c40485530c82) (w 0x8a44358be300e2 0x18dc15180710956 0x158c251855d0bee 0x209462f86750fd6)) (q (w 0x14021d3c843045a 0xc0c2db83e308ca 0x1c42558863025a 0x317c33a87eb0946) (w 0x1a1401d87828607 0x310405780c10166 0xa8c40485530ef6 0x128c2ae85f70c6e))) (q (q (w 0x1194056477b8ac6 0x3ec04c8104909f 0x177442780af022e 0x1ee4120896b17a2) (w 0x1b3436486af0ef6 0xb24181830f0416 0x154c1628641059e 0x21ac25b879d10c6)) (q (w 0xa8c03884ab0452 0x128c2ae85f70c6e 0x317c33a87eb0ac6 0xa8c3f583a717c6) (w 0x17dc62f86370cea 0x158c11688250946 0x16a08bc8430aba 0x1bfc34b8229825e)))) (q (q (q (w 0x9402083ab045b 0x255446a88910796 0x2fc5f68b8d1106 0x37c03888090aa6) (w 0x2f8a181c1170fa6 0xa8c43587eb059a 0x317c31b865f0cea 0xc0c41284a30bee)) (q (w 0x15742b181170fa6 0x19d463f41179086 0x1ac09681310fd6 0xac02e43039086) (w 0x82c3dc8a3104ba 0x1704167828b05fe 0x218c4048553058a 0x184405f8bc110d6))) (q (q (w 0x9043bb8c54874f 0xa8c63c86110bf2 0x3543ce83a70612 0x2fc07d8101007a) (w 0x1ee417189e0874f 0xe9c3f586751842 0x45c41a80bf0606 0x117c46743039086)) (q (w 0x8d45cc831f0c62 0x19d41d3cc210f72 0x158c09681310fd6 0x45c41a806b0aba) (w 0x170618187d31086 0x13f408a80690121 0x17e462d86370912 0x1a6035855d0ac6)))))))) (q (q (q (q (q (q (q (w 0x1a43dc82351861 0x1d140a281270206 0xc2443382a3055e 0x6c417e82cd05f6) (w 0x12ac4318809036a 0x36c06b80d500e2 0x2fc07d810100aa 0xe9a034c7d310d6)) (q (w 0x1a43f58675028e 0x158c18187d30b82 0x20d45e0806b0aba 0x1b9a034c843022e) (w 0x1463088c3f00a2 0x1f4c048c2cd0611 0xa8c3f5813100a2 0x104c31b867518f6))) (q (q (w 0x128c2fb8c5f08b2 0x2f044358069104a 0x15742b18117106a 0x14642180710956) (w 0x12cc435860b18e1 0x45e2038a4280d3 0x158c2fc82410bda 0x1a441a86110ac2)) (q (w 0x309436641b180e2 0x16dc58e82a3040a 0x13942488c5118de 0x1c440485530912) (w 0xdb431d867d027e 0x138c17e88630b4e 0xfac0158a28836b 0x13dc21184270d0e)))) (q (q (q (w 0x154c25a8581036a 0x1c462588591012 0x31407d8101007a 0x218c09f81b10f72) (w 0x21ac30889968363 0x158c03481b1106a 0x6c603884ab0abe 0x2d406180410d09)) (q (w 0x37c4418b9101fe 0x20242a984091886 0x158c63541b580e2 0x138c2ae839f072a) (w 0x1f4c5a383090546 0x10c61842fb827e 0x8d44ab887f0202 0xbec43387b9018a))) (q (q (w 0x2d1c1868a450416 0x6c43e981b5106a 0x218c404813f030e 0x2cac2984043883a) (w 0x160414381750bd6 0x216407882e31432 0x20d443586111896 0x1c425580691266)) (q (w 0x6c602187eb10c6 0x2c7c5f88a3904f1 0x1c425a88090aa6 0xc0e099805085f7) (w 0x25ca1cfc2bd18d9 0x4040e0802305f6 0x21ec4658235171a 0x20d41cf87b9018a))))) (q (q (q (q (w 0x1f4c1818187036a 0x107402187eb0362 0x10e431805100e2 0x37c020803f1329) (w 0x310c34b805a8363 0x8403888090aa6 0xc0e24a84f6836b 0x6c40da439f87d6)) (q (w 0x1fac07d80ff1226 0x21ac3e98c6701be 0x1c42b184b300d2 0x20942fb8133073e) (w 0x6d643180510086 0x17b41198bb91545 0xa8c629867d0c12 0x158c17e8b470612))) (q (q (w 0x1c425585a70ac2 0x4cc2fb886309c6 0x2d821b6c36d0826 0x116c03388970286) (w 0x13dc1f183f10e8a 0x1fac15e86370912 0x104c18887d306da 0x158c0d581b5106a)) (q (w 0x1e74035855d072a 0x209409985f710c6 0x2e9a035c0510086 0x1a43e981ab81be) (w 0x1ee40998071106a 0x1c42558c9480d3 0xac401182fa836b 0x203408088cb07d6)))) (q (q (q (w 0x122405e84af09ee 0x2e6454a863710d6 0x1f4c1b682350fd6 0x1ac3dc8069036a) (w 0x10c41285f70266 0x218c2ae856300a2 0x1014282404380e2 0x1a636286ba80a3)) (q (w 0x16a035c2c50611 0x3c44d4407196aa 0x1a6034817e836b 0x6d217dc2a31775) (w 0xb2436641b58c22 0x274c4424311859e 0xe561e6838c86db 0x14c21d3c6c302f9))) (q (q (w 0x170c29644fd82ea 0x15762c089b90aa7 0x14b22afc17b139d 0xde22b0c1e303d6) (w 0x17344af456387c6 0xf342db45c195c2 0x1a0c3798bff06be 0x21d422280d901ba)) (q (w 0xf1c2db435f8812 0x4ec4334697879e 0x1b9e15783108d5f 0x1024222832906bd) (w 0x1d162698c2686bf 0x16c106869706bd 0x1a3c341838d0d2a 0x374012848f092e)))))) (q (q (q (q (q (w 0x404211842501b2 0x1e6c09880bf01f6 0x28ca1afc4090f1a 0xd6c224477b8cbe) (w 0x10823cecca70d1e 0x173a3dcc33915b2 0x1b1e2ad81a10d8e 0x1f4e4a38359156d)) (q (w 0x1bfa3f5c13b00b5 0x2434286c70fa6 0x4c408047d38812 0x36406e87d29013) (w 0xc9c098848f01f6 0x102421184250756 0x14ec3cc47d38a16 0x109419f824f0fa6))) (q (q (w 0x14942a847d38812 0x1e7c1af850f0c26 0x1564363435f8fa6 0xd7e05f835e8d8f) (w 0xcfc09d81b10d01 0x220c4aa8b8d0756 0xf2c5c98423084a 0x37c43a84091722)) (q (w 0xd7e1af879b017e 0x1f8c3e087450fe1 0x1f4e171828a8d03 0x2aec561803501a5) (w 0x20d66538a64904b 0x108c27384b101f6 0x10ac3ca48438812 0xcfc6538a65109f)))) (q (q (q (w 0x102421184250912 0xa2c2ed879b0f1a 0x2fc3c480d505c6 0xa2c307879906b2) (w 0x21d422280d505c6 0x1e241af878b0812 0xaf433a8a1690b3 0xcfc421879510c7)) (q (w 0x102421184250912 0x1e2c3cd878d0a1e 0xd7e05f885906be 0xeac19f81b10459) (w 0x10944418955171a 0x10245c883cb0846 0x2fc116c0df10ea 0xd7e3c6879b06be))) (q (q (w 0x216631b86170c85 0x2182435c2bd1501 0xb3432248978b62 0x23561d58a96919f) (w 0x2024499c025152d 0xd7c43a80d901ba 0x108c21283ab0f1a 0x9450d49738812)) (q (w 0x261622480fd0796 0x139c4cac0250201 0x102421284231086 0x329c64c87a29087) (w 0x4c408080250e8a 0x37c3c488430f2a 0xd7c4b98b8d130a 0x10941d5879b0f1a))))) (q (q (q (q (w 0x26124b9c4090846 0x10941d58875171a 0x213a4c2c4090846 0xb8c14584930bb6) (w 0x261406a80df0f12 0x108c24489730f16 0xd7c3cd878d0812 0xd7e29b87988517)) (q (w 0x213e444852904f9 0xa2a4b9c3a509ed 0x182c42f428b817e 0x1efa4cbc2890c1e) (w 0x273e3d287b10e8a 0xb524f0c11104b9 0x1a2c11f4a1b83d6 0x37406c8a96847f))) (q (q (w 0x4fc27b4a318652 0xaac0af825c956f 0x1924239839495b3 0xe5634583110c8e) (w 0x31419f8ad9194e 0x2c4e06e80d90756 0x108a518c3ab1461 0x10243c380c5091e)) (q (w 0x2c6c2d84b2b8516 0x2ffc1e6853b0f3e 0x2cac4a3838d0f32 0x111421183ab0f36) (w 0xcfc65386f901ba 0x10243c380c5084a 0x2cae3c6828b10ea 0x2cac5a3c7450f45)))) (q (q (q (w 0x21d406f87890f2a 0x28c401589e09657 0x37459589330202 0x1e3443a844501b2) (w 0x31421184250756 0x28c614584090f0e 0x3f407d80410fd5 0x1fae34d8ca70892)) (q (w 0x1fac1c684b9168d 0x1e3419f822d0f12 0x108c21283ab0f36 0x28c45c687950812) (w 0xa2c3c380c50f16 0x9409889989657 0x1e8c25c838d194e 0x261406f87890e8a))) (q (q (w 0x1e6c3c6878b1656 0x102421184250756 0x3145188b8d0f2a 0x8a2595c28b0f0e) (w 0x112407e80fb0082 0x12e41c6869b194e 0xcfc5c684230756 0x8a620480c5084a)) (q (w 0x2d1e30582e514ed 0x8b43c482290f46 0x1e1c062879b0f1a 0x2cac51884ab0516) (w 0xac4f0899896c3 0x1e344f0cca7004a 0xddc2824b99818a 0x1e8c335850306ef))))))) (q (q (q (q (q (q (w 0x51c5cc838d0972 0x2e345958b61130a 0x1e343ca8a310956 0x10941d584890f36) (w 0x10243c380c50846 0xa2c3c389a50516 0x199e3338af88517 0x28c615e86750645)) (q (w 0x19f21cac68f0729 0x185c4dc45bf8b7e 0x15744fd891495f3 0x27de02189f693f7) (w 0x176c30b8aeb050d 0xb840ab81b695d7 0x10c143828905b6 0x2b342b28af29657))) (q (q (w 0x15642e74acd8c6a 0xf342d84af38ab6 0x1d40294b61878a 0x186c147864680a7) (w 0x20f43a288549733 0x182c1464bb98f9a 0x198c172875a9783 0x2f46021860b131a)) (q (w 0x10c172875b05dd 0x108c46a842497c3 0x11cc148861c91ab 0x11ce30389c88523) (w 0x11ca569cad30f6d 0x2aec3ec44738cd6 0x19744224bed8f7e 0x19745534c218cbe)))) (q (q (q (w 0xa8c6058a1c9847 0x302e1518c0a984f 0x309e2b88c2711dd 0x1f2a618c62114e9) (w 0x19cc3f14c4b954e 0x312c4244c518ce2 0x148c01981d09897 0x74633a88488067)) (q (w 0x314e0ac81570509 0x3156330865f0fc5 0x74662a81d10fe1 0x27262acaa70f81) (w 0xb94329409d81c2 0x2b0c3d84c5b8c16 0x312a62ec7cb0fc6 0x12ac25884b903a2))) (q (q (w 0xd0c37686b698bf 0x1e9c30f8c5a98cf 0x1e9c33087bf0f4a 0x18fc2e74c5b8f7e) (w 0x181c2ce8a9898d7 0x21de021887698db 0x228a0dbc043036d 0x10c47c48a38086)) (q (w 0x1cbe021872e91f3 0xbba4b8c04312e1 0x10c0d942ef8086 0x28560218a148367) (w 0x189a4a5c0431295 0x10c50546278086 0x28160218a049417 0x3a408c0431021))))) (q (q (q (q (w 0x10c513400f8086 0x24460218910944f 0x5251bc043146d 0x10c00c40158086) (w 0x29360218a4c8033 0x16f251ac0431469 0x10c11145bd8086 0x2de60218b788447)) (q (w 0x278a517c043145d 0x10c3d549e38086 0x2bf60218afc8f57 0x5225c3c043170d) (w 0x10c5fd41498086 0x198e021866297f7 0x2fda472c04311c9 0x10c12f4bf78086))) (q (q (w 0x2566021895884bf 0x173a021c043185d 0x3c3c7427184e2 0x31be0768282985f) (w 0x1b32638c3cb17dd 0x27ac3954c758596 0x100c1fe857c93d7 0x187c45b84ff0c5e)) (q (w 0x1caa45bc5f90cbe 0x1d7a63cc00f0032 0x31fe0078019002a 0xde2641c79d0719) (w 0x10245204c8580ce 0x326617b8bde992b 0xc8418e82b511c9 0x1efa15ac2eb0cd6)))) (q (q (q (w 0x8d41ef4c9f92ba 0x2d665ac87ec87bf 0xc8419182bb10ed 0x25c443b831c9953) (w 0x32a66548213043a 0x30be00c8015185d 0xc74191821d10ed 0xb9e17383209957)) (q (w 0x34009815713d5 0xc724f5c01702b2 0x2392656c8bd028e 0x98c13388f90486) (w 0x23e62fc82bd1652 0x1c52517ca2f11f9 0xc82657c00f0032 0xafc15b887711ca))) (q (q (w 0x28ba190c6611956 0x17e415e8b290cc2 0x32ae2a48854945f 0x24440a586231819) (w 0x239c10981c911ca 0x52e2fc82bd1462 0xc8c18e82db11c9 0x28544728a208647)) (q (w 0x30361918a21856e 0x252c5dbc2f9176d 0x32ce17c81b69963 0x6dc123811f0541) (w 0x2abc5f9495992b2 0x1a3c020844897e7 0x4fc05a8ca701fe 0x15343ea4cb58812)))))) (q (q (q (q (q (w 0xa9415586cc996f 0x32ee07387169973 0x252a65ec0c50f61 0x150442f4cbf83b6) (w 0x330e285851a9983 0x302630382f91811 0x1952662c5410f69 0x15243c34cc78afe)) (q (w 0x32d60618cb49993 0x32c632e8cb115f5 0x2e42665c4931929 0x15243e64ccd8812) (w 0x33461168984999f 0x29ea638cc711999 0x18bc3ea83c7079e 0x125c32f8cb117de))) (q (q (w 0x11bc25587cb0eae 0x12242fc861f000a 0x125c6384a7b992a 0x1464a846f14f6) (w 0x14c441f4a7b9996 0xf3c1428175030a 0x182c5f782f70796 0x325423784970ff6)) (q (w 0x332c3ca8a7b0482 0x33361778b5698e3 0x29ee53d874518e1 0x31c606f80bf19a1) (w 0x2fba668ca7b0f52 0x32d44214cd388de 0x334e6698c94996b 0x29ec6688ccb139d)))) (q (q (q (w 0x85c10f81b694f7 0x8b406f8984843f 0x1ff41028c40845b 0x317c6108131055a) (w 0x1fec2558bef1896 0x32f421283ab045a 0x11bc2048ccb0ff6 0x310653d824f192a)) (q (w 0x312e27181470d01 0x29dc32a860703fd 0x1f04175865f121a 0x24345a38680921b) (w 0x199e2718c4b0cce 0x1bc486c2030ff9 0x41408981c300ba 0xac342869f0d5a))) (q (q (w 0xab40988c2504ba 0x35406e80d90cce 0x10945f783cb0892 0x12242558409172a) (w 0x32462084e308de 0x310664a849714f6 0x1e2a625c7450f11 0x59262fc789168e)) (q (w 0x187435885cf0a26 0xac404e868f0cfe 0x109401582a9021a 0x1406488cb04b2) (w 0x310413783df046a 0x3254237840914f6 0x17f40b5896c813b 0xbcc17681b6821b))))) (q (q (q (q (w 0x187604f882485db 0x124c424842b0086 0x10743df8bed14c2 0x1f643f887850912) (w 0x32b40a38a2094f7 0x314421884903a2 0x1e8c64a87f114f6 0x2743ec8785102e)) (q (w 0x12c465a8a649087 0x5f465f810c9443 0x1aec64b853110aa 0x945c1868310be) (w 0xf3c06a80dd01b2 0x109407d81010796 0x125c05f813119a6 0x1e143d184090482))) (q (q (w 0x205c4218a210fb2 0x1ba53dcc95013a 0x44c18281c30102 0x1ab41468105058a) (w 0x1a1430781850d3e 0x974295802510be 0x8cc2e582370202 0x3645708131055a)) (q (w 0xf3c22480d501ba 0x10941d58cd30796 0x288453d87bf018a 0x325423784091086) (w 0x2743ec88170f46 0x27440b8c708387 0x2824463409d8386 0x124c65284f08387)))) (q (q (q (w 0x8744ac4305813a 0xf3e172831b0426 0x40427a80550ac5 0xcfc4a387e68ac7) (w 0x1a7e20488c10a82 0xdbc1ec83db0c9d 0x144c14885ce86df 0x138453843d98d1e)) (q (w 0x2a0c1ec451389b2 0xf66212825b04b2 0x70a421c54d0f75 0xad20e1c0d50482) (w 0x1d5c3e087a5028e 0x70c4e742b58f96 0xc1404e8875056a 0x57428c42b58516))) (q (q (w 0x27465182b4918f 0x35446c87ca856b 0x55c497875692b3 0x256443a4a0982b2) (w 0x31b44a387ce92b3 0x1094080894b004a 0x2fc098863309a6 0x17e432f8497091e)) (q (w 0x11419484890c3e 0x282446c8409088a 0x32544ac887501aa 0x273c15a8305013a) (w 0xad604e8ca3060a 0x96c1ec802b11a9 0x1fec45f823307b3 0x37406c8409084a)))))))))) (q (q (q (w 0x328c43a87cb01aa 0x2742048cbd12ba 0xc1618282b5049e 0xf6621283d90845) (w 0x2566155815f04ad 0x122406a84d30ccd 0x27443a84090846 0xc1615a83050192)) (q (w 0x21d407080bf07b1 0x9bc11a83df000a 0xad404e8409060a 0xc1606282b481c3) (w 0x1a54366890d00b5 0x24cc341868b15b2 0x8dc12e81010056 0x2e5457082ad0262))) (w 0x108c1d58445008a 0x21d406c8409084a 0x27415a80e1060a 0x1c3)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,125908847091925),(4,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(22,62871669684270893737582734),(24,103366240837765),(25,604186074244249544311061151885),(27,7342691439533838475398),(33,9261089778303346426006),(38,999917878961578119),(40,9445746397716004733073),(41,7305658333200229924999),(46,2150098844208105591415719610859524),(52,32040297616812779986280454),(53,105007723020320),(56,79791502441535825030201348),(60,7674777876553801015436),(62,67102983767830900373586054),(72,571992890830938144),(78,567511833541009493),(83,1108005919353659542),(85,4362526773),(86,1013428677710069908),(112,9408406997672487739477),(131,9224227824150620029075),(133,9076770979996205965462),(134,1031427681043259561),(139,14160765013),(146,136905708282072),(164,1013416031312691345),(165,77379554359463681706967200),(166,125359158239381),(167,1342316552),(168,990910679572062229),(169,131957302001805),(177,1315079681447600132),(178,1315106069726666756),(184,810742502202318980),(185,1026915284316102788),(190,1324087980348203014),(191,1324114368627269638),(195,508960089911697440),(199,105014636109975),(200,1035923583082487942),(202,18777597050402363529304283675741339692),(209,1806001728584532012),(212,9003038032051945513128),(213,47832447229984),(216,47832446869511),(217,1153027620096721041),(218,1013431976379195575),(219,102266259734690),(225,77075773323984395209015319),(228,140749636509869),(231,1098977826827509908),(232,141295700672576),(242,30239925592079),(244,990910679573176468),(247,1153027620096827559),(251,1107986125795221654),(253,140204444647649),(255,131957436235919),(260,152464114477142015958780054190553332850734),(271,1085469776657326242),(273,1085473625552068770),(276,314468810239376570185897492533),(277,1148550409084174481),(278,3911101603527679991828),(280,572017632124346423),(287,163425616602537183589726994436),(294,837769598330101906),(303,77078097883990500807516322),(305,103366241058964),(310,8301904127414055993492),(312,4501446951832817950759),(321,104465886920854),(325,92367097618517),(328,1837537925454864445),(334,140204444467390),(335,9445881507353825247377),(363,38085074315869460290191404),(371,1153027619291521184),(374,105015642783906),(375,1148522920622260386),(378,1153061704621768879),(381,103915861745684),(385,53331683287072),(392,14905541226988472623148),(394,46732801130504),(395,51682885427238),(400,1148524019194282144),(401,77378373745326065670439072),(402,80273342496835),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(413,382851053470777349),(416,1459212463857246212),(417,1459221259950268420),(426,140204444582076),(430,1468220762757849094),(431,15369306214),(433,7969930302377627287687),(438,4685981961960171290686),(439,633902378359595182179548192902),(443,9445746397716005200032),(446,1080994217999245484),(449,9445746396616224137297),(452,8302034753247350751377),(454,15053020595190753755202),(456,923326993851793540),(458,1416241615450584450150274533054819426436694020),(459,932334193106534532),(461,572010484829044791),(462,986377388634980484),(463,62128917159968),(464,119860593524899),(467,1842001937495810054),(473,1153040266158547149),(476,140751247286460),(484,56631426162767),(487,5192928283519848188374816790954145),(492,2555794084652203499099983639101446),(496,1071978770998018193),(506,277330608654923736974124138512),(533,1126023616666280117),(537,990910679573102740),(541,9445795936212126179476),(551,999917878962077846),(554,123709488226454),(569,1148555359436939457),(574,9445881521099398504670),(576,118761685901447),(577,69825498636355),(578,53330676531260),(633,1004356049392238624),(638,91816603738182),(646,15436906723),(648,4501496501875354517541),(649,1148540514217754688),(656,9445854487955084116149),(665,7674633757517434462344),(681,67627347927078),(686,572019281996005414),(687,56630687752199),(688,56631426015279),(689,65289300052602024003633172),(694,1639371844329504812),(695,1639370194458083372),(702,1080994217999302828),(709,572024229798355023),(712,140203907670206),(721,1144046262788341934),(722,1080995317645164718),(725,9445746396616225054880),(734,77078097897527688170029218),(735,9482770504547410116800),(736,53332018733109),(748,30830486412040401280090116),(761,1121499673456427156),(782,7822288782598394273941),(787,77380661402821424854696098),(789,9445746396616225063119),(794,140753327849660),(796,46733271146546),(810,1153061708313116862),(811,1121500773102297238),(817,9445881514498435940514),(818,1148554810553467073),(831,1751936540138848260),(832,864760404130660406),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,55531042119757),(841,2435051291319650533380),(843,62128782958640),(844,9076798003793396162710),(845,3350793),(847,2141101587553156089497113112638032876497534982),(848,3318029),(849,3350797),(850,3318031),(851,25994340335139282386731012),(852,140753327587507),(853,3350807),(855,62126769553425),(857,3252517),(858,3285285),(860,3350821),(862,3252519),(863,3285287),(865,3350823),(866,1769972931565568044),(867,14757877189211370979346),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(871,1842030525603495980),(874,2271773491464582780496249394085892),(875,3350833),(876,14499618272979467206722),(877,14794766178158820032578),(882,3350847),(883,14905541226988472623165),(885,3252549),(886,3318085),(888,3187015),(890,3252551),(891,3318087),(893,14942340130748496445506),(894,17614096554156082120668585983862038572),(895,14610298737421724516418),(896,3187039),(897,3318111),(898,572010485164728385),(903,80273342496875),(906,92368775725188),(907,1026900988382969956),(910,32946918338680239438708780),(912,954843394345042004),(913,864771401797632064),(914,1143994578694602878),(915,1080944183911415920),(916,963850593599782998),(917,819735405523927094),(918,9445818456959310536864),(919,1040435979809554582),(924,9445881514501254799550),(925,1121499673590669445),(930,17114603703),(934,4685909891720273322016),(936,140203102052525),(938,122609573044256),(940,140203706032311),(942,463901001477644326),(943,1035908187637710950),(945,1008886589873487968),(947,9445746394416463446176),(949,2679109),(951,1031448024491663570),(953,1153054011127464123),(955,968374537145360519),(957,1148553160011006142),(958,15053034108739421585474),(961,1013427025019568262),(967,810728206269186100),(974,123616465476733269268643844),(981,1148524020133806240),(988,454917444139106381),(993,1148541614467588279),(994,54429382639636),(1001,1107991623487627414),(1006,1148554810553376956),(1013,123615875158396116266024964),(1018,30830043577577798159613956),(1020,1117012568181407864),(1022,35737685065760),(1024,9445858999802458243245),(1026,77380476926383387733360844),(1028,4362240008),(1029,77380107919436072361828500),(1030,32989040254996),(1032,9408663734191759048854),(1034,1116972980930379896),(1036,8855473082259450224692),(1042,954869236157030546),(1050,2150175606465433851069546549665796),(1057,98967388815412),(1063,4685936904520669257750),(1068,73753182850590451203686494),(1073,8412728728486946447528),(1075,508942496181780497),(1077,869295345544593568),(1081,463924093772251215),(1082,51682885672982),(1083,1148524020670759074),(1084,69825297276990),(1085,46733271162933),(1086,9408812373322977894598),(1087,46732801212438),(1088,247607957346947703477347958790),(1089,47832447057940),(1090,572024230469492798),(1091,1153061708313116883),(1092,572017629976780822),(1093,51682885394454),(1094,34088551882774),(1095,1153061708178882773),(1096,50583374045204),(1097,9408839395470833500310),(1098,9002984002601855647877),(1099,1080924390957080656),(1100,4026966066),(1101,35738289086496),(1102,5570568245),(1103,495452589698629654),(1104,495452590168531014),(1105,106115691282594),(1106,60480052568134),(1107,1148552060163596476),(1108,1116981226327769152),(1109,141295700869184),(1110,12950091770787864870978),(1111,1148552061573103804),(1112,140202498072757),(1113,98967388880948),(1114,14228062292),(1115,77077433729162198157820085),(1116,9445881521099733975233),(1117,54432134520902),(1118,106115690905654),(1119,140200014921878),(1120,12885721152),(1121,968378385771675798),(1122,12885737536),(1123,90716957876322),(1124,1040450275608510614),(1125,30240126828564),(1126,9224471047670844891356),(1127,572024230267854903),(1128,572017632124526614),(1129,9003024536647971258573),(1130,247613700556306142509884555268),(1131,1153061708715884732),(1132,140200014946454),(1133,122060287959175),(1134,572024229194113079),(1135,15033368672),(1136,1148552060499361980),(1137,855787295844221082),(1138,869296994543542434),(1139,9445818439364976648352),(1140,105007722922016),(1141,619043771054171361633586511904),(1142,96113661366432238636785710),(1143,1153054011127726268),(1144,16442654804),(1145,16442359860),(1146,262470492037476332793191841836),(1147,9408924976506660692130),(1148,1148524019999645844),(1149,1098995419684708499),(1150,9445818439365111021737),(1151,968383332164452484),(1152,1107986125593690175),(1153,1153045214162165793),(1154,1153058958325850293),(1155,9003024538846994514053),(1156,1148522370866495638),(1157,106115154387079),(1159,1117010919383556216),(1160,77380255457339521436598434),(1161,9224470977292771270673),(1162,572019281996005438),(1163,1098981675453816980),(1164,140203907653852),(1165,8781690634858913120422),(1166,247727117905764357),(1167,1108004270019068039),(1168,571992890495336480),(1169,855784546259771542),(1170,604181237950540163048856125588),(1171,118210453495989),(1172,69825498669118),(1173,123709756727450),(1174,9445746397715736690893),(1175,1148518522240155798),(1176,46733808001044),(1177,30225949706249592599814150),(1178,140202833780924),(1179,140753327849651),(1180,69826572509251),(1181,572019281996062790),(1182,968374537145335958),(1183,118208439959606),(1184,571992890495352870),(1185,45633759518740),(1186,1153061708850118878),(1187,144296839291692997547935750815164783443972),(1188,77077876464532415068152018),(1189,103915996954786),(1190,32989040255012),(1191,11990861078954968186946),(1192,572010484829143110),(1193,9445845486803948634293),(1194,47832446959624),(1195,34088551882790),(1196,454899300049502253),(1197,9076897086833690296498),(1198,50583239802933),(1199,53332018872373),(1200,53332622934081),(1201,136903761657940),(1202,508960090515308561),(1203,10133700628),(1204,97311141642272),(1205,959366238378991749),(1206,1098981675453816996),(1207,67627213692996),(1208,869298644079460514),(1209,436899746557763616),(1210,6510256196),(1211,824258248953725061),(1212,46732801359908),(1213,572010484829003831),(1214,69825297104947),(1215,53332018872340),(1216,53332622876704),(1217,6510329948),(1218,32040223960462316294815764),(1219,4827785482278566801817606686490711),(1220,1040437078246555702),(1221,9999482902),(1222,1153061708850118846),(1223,69826371108915),(1224,30240126844950),(1225,4169464113549619372064),(1226,37935298805765),(1227,6752310062980900307046),(1228,29139205685253),(1229,9076770979996205498463),(1230,1107989974219931699),(1231,9003002017000365522965),(1232,1144031964371361887),(1233,75566940623001156706558099),(1234,53332153114677),(1235,81919790981202),(1236,9076811516241478590614),(1237,6715263423303387627569),(1238,136903761657952),(1239,1013430876867526816),(1240,77380661411823678454726776),(1241,130299712094256),(1242,116558367203460),(1243,77380661375804228358561998),(1244,572024230469492830),(1245,1153058410315129045),(1246,1040455223679320279),(1247,9076770979995400183955),(1248,972895730301067411),(1249,9150553435095270719608),(1250,1148555359906676919),(1251,1098981675319574549),(1252,9445881521099733999809),(1253,60480052568102),(1254,314470321470415540720478142508),(1255,810717208602132532),(1256,572019281996062758),(1257,67627347927110),(1258,9445746396616225038496),(1259,1153045214162165920),(1260,71335072956956809935364245),(1261,9445746394417134698656),(1262,9076870067985174544455),(1263,77380144799411771899838671),(1264,1012663062870791358482986754068),(1265,1085473625350619296),(1266,127005875388591),(1267,75566866750438325328453767),(1268,100617059377302),(1269,140200685887542),(1270,604181237950603191448037507108),(1271,8855473099851636269140),(1272,9445845480204194455720),(1273,1031423832416747653),(1274,9445881521099733713007),(1275,9261089783251350077590),(1276,1153055660864930003),(1277,6752183940748373975134),(1278,572019282331623472),(1279,9408965512753543889007),(1280,9408965512753543241791),(1281,1107986125593821247),(1282,9408663735841026490518),(1283,56631627399206),(1284,140198672515126),(1285,9445881487560401133730),(1286,14228299911),(1287,9076653868811560345735),(1288,571992890830938160),(1289,1148541614467588258),(1290,106115557081250),(1291,9445759907413227905192),(1292,106115154362518),(1293,11732629165626513375286),(1294,9445795941160196800676),(1295,14227628085),(1297,9003002017000365129797),(1298,1098981675319574661),(1299,77379665039928123897168032),(1300,262468981064678267941168398340),(1301,1080994217999302821),(1302,1080994217999442085),(1303,1148550409084117161),(1304,1013416031178588320),(1305,1153061708849987774),(1306,77380476912842898882805922),(1307,869296994543485073),(1308,1787965339640979460),(1309,123314603042287727034376258),(1310,508967237811044429),(1311,7584178224),(1312,6174711890),(1313,6510256210),(1314,4161200147),(1315,10805764116),(1316,69825498669088),(1317,572010485097603104),(1318,9408924967162288185506),(1319,1148553157192073382),(1320,1153061708715491437),(1321,1080994217999442092),(1322,47833453936695),(1323,1153055659790926011),(1324,17114521793),(1325,120960709206164),(1326,122604070322238),(1327,1108001519562055830),(1328,869295345544569001),(1329,1148536666665402575),(1330,123314344747336099095494722),(1331,118761551708365),(1332,9408956488511254863992),(1333,1117015317564457080),(1334,222655533981702),(1335,968379483134885942),(1336,981897982156210240),(1337,69822679752751),(1338,1144034165945630846),(1339,1148553159809441982),(1340,121501739794452),(1342,9445881489759759892640),(1343,123617351082568498106777646),(1344,869298094457880736),(1345,454892702778163205),(1346,7584178256),(1347,122601385639958),(1348,76774722469722402436710526),(1349,9408965508355497582782),(1350,74961370777932934717407352),(1351,69827176046639),(1352,1013428677710069956),(1353,69825296998447),(1354,1148552061237338300),(1355,30225949706249592599789572),(1356,1148553160883445982),(1357,508967236401504301),(1358,127008492937429),(1359,33853944681723146380099628),(1360,3099395315891592929286),(1361,1108007568553975958),(1362,1148553161084879070),(1363,140754602934455),(1364,7181475876),(1365,131404324577447),(1366,30239858483222),(1367,56631425687559),(1368,56631627227183),(1369,59380540940324),(1370,262473817100029646078455365636),(1371,53332488618049),(1372,463924644199129120),(1373,106115154485396),(1374,140754602877111),(1375,1459212464192790532),(1376,59380540940356),(1377,106115154485412),(1378,9445881489759759950000),(1379,262470492037476332790708486148),(1380,787368252881775604444546121774),(1381,4026982453),(1382,77379369869504945064812612),(1383,8523702366),(1384,69825297129531),(1385,990861194435231796),(1386,141304357847104),(1387,141295700803648),(1388,454899300049461268),(1389,56631627014151),(1390,1153058959936684141),(1391,75566940623003356736667826),(1392,46733606690866),(1393,68916630846242718391238756),(1394,105565801316527),(1395,1026940575633997924),(1396,127008023158934),(1397,9261089781600605954142),(1398,9076766462650871070886),(1399,972895727079120967),(1400,972895730300346391),(1401,7181320242),(1402,7181475908),(1403,69826370846779),(1404,1130473333042503774),(1405,1148550410896113845),(1406,8043748802220791185540),(1407,12064648055249806393410),(1408,140203907260589),(1409,981902380337037398),(1410,9445602263833748308143),(1411,1153027620096893104),(1412,972895731106373767),(1413,7969952820926124441736),(1414,21103644601263457654040081686669410348),(1415,1153061708313116865),(1416,9445818439365111021713),(1417,11601851323299260587757382152198328815997503840279),(1418,53332488609824),(1419,140203572076757),(1420,75264044833085625088704680),(1421,1416251145849424461752769639370747920770973700),(1422,122408425186410819356295234),(1423,119688342092277903713206338),(1424,633902378359595187678180262094),(1425,140202162446517),(1426,9408938480159858024626),(1427,121502545199136),(1428,134153036538019),(1429,9076667379610442629270),(1430,1080983771162443888),(1431,486444291670548557),(1432,118211795656837),(1433,1108004270019068111),(1434,4990076940713688697035309785858180),(1435,1080995317645164735),(1436,1153054010523426989),(1437,9445818456959444770976),(1438,972890232742617221),(1439,999917878961954951),(1440,1153061708514369741),(1441,7674638264415596716172),(1442,3800484178484821090336),(1443,140202632290487),(1444,1468220762757849127),(1445,463906499438460975),(1446,463901001544548359),(1447,17614360195764928077450771906454241284),(1448,98414478770258),(1449,7674638256168252850309),(1450,35738154803217),(1451,9076653868811560542377),(1452,12885819456),(1453,55531511914501),(1454,53332622876737),(1455,104465886920727),(1456,62129655373895),(1457,9445746397715736682656),(1458,1153045214162182304),(1459,1013428677709955220),(1460,1153058959735431388),(1461,633900866980932717259494359237),(1462,136905708208321),(1463,508960090381090833),(1464,136905774923902),(1465,9445818456959444811989),(1466,100616589467780),(1467,959366237707739270),(1468,9408960994857648038050),(1469,74357424264358147099312296),(1470,97314363261036),(1471,572019281391935567),(1472,1008927827197329615),(1473,1040432131183288470),(1474,633902378359608698477062373582),(1475,7121298999747663904913),(1476,1324087980348203017),(1477,1153051262080164028),(1478,52232909922324),(1479,51682885648403),(1480,47834259308599),(1481,5839020087),(1482,5704802357),(1483,5704925252),(1484,69825297096763),(1485,35737685082132),(1486,46733606707253),(1487,4362256404),(1488,9003002018649834406021),(1489,6509740052),(1490,6510313552),(1491,3557031958),(1492,6509994006),(1493,53330676203540),(1494,47834460512288),(1495,9445858999802726555741),(1496,549493036112338997),(1497,571992890495377430),(1498,572010484829167681),(1499,1153061708514443439),(1500,1026889990984695862),(1501,98410317651988),(1502,47834460618805),(1503,35737819324436),(1504,9408695262138332397718),(1505,7248584771),(1506,8302025743848535875744),(1507,7969952820925654245509),(1508,391859900516835360),(1509,423386197419933718),(1510,125908511531156),(1511,981901280825409620),(1512,9445881514498435940416),(1513,1153061708312993982),(1514,1153061708514320574),(1515,999917329072046230),(1516,1328598175166021636),(1517,14430150861),(1518,62128917299217),(1519,1040435979809603750),(1520,1148522920622260288),(1521,4362584124),(1522,15101255815),(1523,9445881507354093682848),(1524,9003042531802678108308),(1525,1031445275444158612),(1527,311992929976338370547801489474),(1528,2576128490155799620174094440783916),(1529,10847149439983603335191),(1530,140202833764542),(1531,123709689569415),(1532,51682885484599),(1533,77380476926372390133678242),(1534,792726454291046533),(1535,1468229559052197894),(1536,9076667379610442653865),(1537,508962289807368260),(1538,631424986976139899957829845014),(1539,62128917282833),(1540,1148555359436914863),(1541,103914922221588),(1542,9445602261084029599904),(1543,13429734144350733566020),(1544,981897982155816976),(1545,140204444598494),(1546,62127776063527),(1547,123709488275652),(1548,9445881507354093674656),(1549,279807698028289527123580387394),(1550,18777495625973433720823837405930176548),(1551,69826371084375),(1552,141304357847136),(1553,140203907596471),(1554,46733271195701),(1555,77380144817425069285744660),(1556,53332622811168),(1557,262463237744553761983627837444),(1558,19949268479188366558019588),(1559,981897982156111924),(1560,1144052307887489150),(1561,1319590975911280644),(1562,32038674285319895036256262),(1563,1008926177124515936),(1564,262470492037476332790507159556),(1565,495452587550883862),(1566,572013781216305199),(1567,999917878961954963),(1569,119687567288493311217205314),(1570,8117540287063663362181),(1571,47832917008437),(1572,74357719596934552016576681),(1573,140202833412150),(1574,423386199232012307),(1575,2292182188181463838263381710028846),(1576,141303418191936),(1577,135252682399907),(1578,9445881505702946013238),(1579,262474119257666047147430658054),(1580,135802303979653),(1581,8191165085933495566388),(1582,8264879988141621428276),(1583,1148539962044973110),(1584,4685972946511357853718),(1585,12684025909),(1586,1148548762366910654),(1587,1319609671501783044),(1588,121502545084448),(1589,4685914399718014181426),(1591,104465886920839),(1593,2150170653798360943369593620054020),(1594,122105418783589787358388268),(1595,572008833883758630),(1596,8043708269823003770934),(1597,1013428677844312197),(1598,17614238568165740802326436309092384812),(1599,1035947774888738918),(1600,116004651442196),(1601,17614360255194815671591528427161796612),(1602,7969930297429825233041),(1603,55531914371117),(1604,2251609936497372893390938420232236),(1605,135802303979684),(1606,15089914069593136472110),(1607,53330676531248),(1608,262463237744594295481530769412),(1609,810742502202318997),(1610,6174728277),(1612,1148544910854865062),(1613,46733808074805),(1614,69826370871355),(1615,9371756706652786171986),(1616,2292174757820739162940200808988716),(1617,51682885673015),(1619,1842020080779714564),(1620,77380661164108104280064160),(1621,139649319157860),(1622,9445746381770938368054),(1623,981897982156013702),(1624,9408924967162623729826),(1625,1148522920823586978),(1627,100066900443190),(1628,14905446628856040955950),(1629,8412539539365485903972),(1632,139649319157862),(1633,56631627382820),(1634,98967388733492),(1635,1153061707239112815),(1636,15369404468),(1637,6510272597),(1638,631423775725760307822977163426),(1639,100066900344886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e215ac015195d 0xb6c0db4305802a 0x28640c98ac285b7 0x328c3ec887501aa) (w 0x124c64f41938f46 0x27420488490326 0x2854656419381c2 0x35450c818103a2)) (q (w 0x1f640c984e310ea 0x1e143d1809d1946 0x30e20c9c0e10fe2 0x944a343df867e) (w 0xeac098848f0202 0x217c05f84250846 0x10243df82411706 0x328c3ec88170f46))) (q (q (w 0x21d406e80d501c2 0x158a333c193013a 0x1074424846d027e 0x11141ab8613087a) (w 0x10240628425066e 0x15b42c285b688db 0x4ec12883f31566 0x2ac42b0830d060e)) (q (w 0x1c2c38f8ad90d9a 0xeac65388d50d16 0x257423684e3084a 0x3141ec82370b96) (w 0x205c43a80dd01b2 0x38422283590cce 0x27604e84090326 0x109404e833f1955)))) (q (q (q (w 0x199c20480c50f46 0x3843d18cc101c2 0x3861208b82813b 0x64e16582050619) (w 0x30a465383c50719 0x3d406184f51496 0x12cc43a83290966 0xf66204809d12a2)) (q (w 0x25fa236c5650a31 0x1f2a1ecc40907b2 0x199e441856d828e 0x52a486c12d1576) (w 0x2aec3e5414b8cea 0x98c0aa826c9443 0x8b2136ca21057a 0x9b4510c26f000a))) (q (q (w 0x6040db426d921a 0x10c4518a190542 0x2094486c09f0142 0x2ca420e824114c2) (w 0x4b433382bd0bf2 0x239405088e28ccf 0x21ac15e81690ec6 0x317448582e30482)) (q (w 0x52a435c76d0f96 0x55456148e38eae 0x21ac471814b14f7 0xf6405f826d0cce) (w 0x9b605f8a210516 0xa0c07680e70e45 0x245c4a5818105e6 0x199e2fc875b12ee))))) (q (q (q (q (w 0x146c19c833f1905 0x27c07087e70a16 0x1f940ae80d30126 0x1074086896d144a) (w 0x27425c84b70812 0x1f6c11687c10482 0x1b045c489ca8127 0x125c37d80f91182)) (q (w 0x85c3f685811122 0x35404f80d317fa 0xbcc4f282830fce 0x24c4a581db0302) (w 0x12e425b841d025a 0x199c12085f90eb6 0x2743ed822d0f82 0x21ae0c18c6e8127))) (q (q (w 0x1c8c04f80a1024d 0x28940b382ed10d6 0x49e120875b12da 0x3e408980830b6d) (w 0x4a42c0812f0206 0x8540f987ed0e6e 0x34c5fe8201042e 0xa0c3f380d5013e)) (q (w 0x252c176818113ca 0x24c09382a30582 0x8b43e082410cce 0x9b43ed875b0bf2) (w 0x12ac145841d017e 0x30343d24093813a 0x19d40a380bf045a 0x1ea43a987b10f4e)))) (q (q (q (w 0x24e1ec828b0126 0x284081c2a1036d 0x21ac14187230302 0x28940b382ed0086) (w 0x17e4120875b12da 0xbb449140438cce 0x4a616081279296 0x1d6c43a80d50086)) (q (w 0xa2c1368ca30f82 0x51c60641f38126 0x328c3d282178cea 0x7cc3a987b10f4e) (w 0x24e14583d90126 0x52a0f9c2e105b5 0x1d8a116c5f91652 0x1a3a136c0e701da))) (q (q (w 0x265216dc0b50186 0xe343f583d98262 0x224421283270756 0x12dc0498409017e) (w 0x191239bc09d0972 0x59c17647eb8b12 0x7c40cc48c192da 0x252c46048e39296)) (q (w 0x26560be89ca9183 0x2022510c409172d 0xe5434a82af00e2 0x111402283290d06) (w 0x22441d583d90812 0x24c39b8875017e 0x21d406c8a21013a 0x55c50c40718e6e)))))) (q (q (q (q (q (w 0x2ef40384093842e 0xf660e28256872b 0x261239bc5890b65 0x107c038822913c2) (w 0x12e425b83ab071a 0x8a61ca8327013a 0x2e0c3ba4809992a 0xc0412e489182b2)) (q (w 0x24cc46a81010056 0xc9c2048b1301b2 0x25f402283ab083e 0x1c404e893395c2) (w 0x202443a8409088a 0x2c6c5b085d8930b 0x1f9c29c87e5067e 0xc9c038809d01b2))) (q (q (w 0x21d42048445008a 0x24c193869e93c3 0x1024222804501aa 0xe340f18a7e8127) (w 0x24541ac855d1372 0x107c193809d13c2 0x102422283950756 0x1b7c16a441f9012)) (q (w 0x123c049469f8d8a 0xeac4048875130a 0x13d441f4093872a 0x22444f1853d025a) (w 0x102449984448a7b 0x19cc18d493390ea 0x21144f0c227130b 0x20fc49189fb142a)))) (q (q (q (w 0x1db43f1854105c6 0xf1429e4a2181aa 0x14f662b87e710b6 0x8dc4be856105a9) (w 0x251c01589790b96 0x14f41ac8a650dca 0x11406a83270a82 0x10242228a210916)) (q (w 0x24c04e893310ea 0x1c440483950756 0x248c50a83188a7b 0x16dc09682c50402) (w 0xf141e684f50c92 0x107c4fd8c571122 0x24cc510848b0a7a 0x11406a83ab064e))) (q (q (w 0x1c443a8409088a 0x27440483950126 0x107e35e86fe8127 0x123c2b0848b82fa) (w 0xd6448a855d0a16 0x15042a487cf0f9a 0x1f5443a8445008a 0x202404e84090a9a)) (q (w 0x24c1ca83ab064e 0x24c204895c8127 0x328a049c28b00e2 0x10244ae80930452) (w 0x51c0a5407180e2 0x12cc16688410fd2 0x156c3bc86430c8a 0x24e038879b0aae))))) (q (q (q (q (w 0x14b407380e110ad 0x1afc00e817d0e1e 0x67c0d086c7047e 0x1e6c40385590aae) (w 0x2e7a04ec7d10f6e 0x215a0d0c0d9016a 0x2aa41ad884d0a72 0x406e81630892)) (q (w 0x674363809d0d6a 0x6843f4409d8f36 0x2104435809d042e 0x190c32284b3058a) (w 0x156c3bc84090b9e 0x1f443cd85590aae 0x24e03887b70126 0x5d40c2852d10ad))) (q (q (w 0x293c04ec5590aae 0x24c434860b0f36 0x1c43db87d10482 0x35404e82888343) (w 0x8a6038879b10ea 0x109442680af17d1 0x231c54b423f95ea 0xa2e057802904d2)) (q (w 0xfcc25f87010e0d 0x28fc2d8820d09ca 0x1de42aa8cb110c2 0x155c1c58381070e) (w 0xe5624484ab10d2 0x2bd411f85fd1099 0xe541458422847f 0x201c1c085550bf2)))) (q (q (q (w 0x8fc0d0823d0126 0x15642ad85cf0466 0x1c43db84090f36 0x108c4a589c6847f) (w 0x187c2fc83951812 0x38c224835b10ae 0x24c4348779047e 0x173c11984ab0342)) (q (w 0x1edc20485590ab6 0x269c47c40e380e2 0x38c3f48ad30912 0x21a43db879b0812) (w 0x215a049c0710126 0x173c139852d0a82 0x155c2ad840910ea 0x1e6c0d080930ab2))) (q (q (w 0x38e064809380e2 0x3f45c4802517b1 0x354295852d06b6 0xb145ef828310ae) (w 0x156c3a288690c8a 0x201c2ac8557033e 0x6863cd87d1013a 0x12cc434860b149d)) (q (w 0x8fc0d08840847f 0x27411c80e3084a 0x8cc11a87d10f36 0x24c2ac855b0b9e) (w 0x21a2071c0710812 0x38c32182290c16 0x8d43e882330aae 0x1564204855b0b9e))))))) (q (q (q (q (q (q (w 0x2052038c0710126 0x22ca049c0ed01ce 0x37434540e380e2 0x8a660089708343) (w 0x17e413381cf024d 0x25dc3c082410126 0x984471412780e2 0xc442b485b2839f)) (q (w 0x8fe37d85810616 0x1b624b806d0239 0x21d425b84b9047d 0x1d242a4885300da) (w 0x80410f821510da 0x6044f28bfd10ba 0x2894151894b0572 0x204c12080d50126))) (q (q (w 0x1c42fc81310f02 0x27dc4918102823b 0x34c0b380a105da 0x4740948a2512da) (w 0x17e43c08241083a 0x40e05f812700e2 0x22fc03889770125 0x1e044a5411d8482)) (q (w 0x17e4512412780e2 0xbdc1428181024e 0x90420e809f01a6 0x21c408e88bf0c16) (w 0x153c12080710206 0x4760b382ee8207 0x1fbc55d841d0c39 0x7cc491412780e2)))) (q (q (q (w 0x1f4a094c2bb12e2 0x28440a42158ba2 0xa0c0db81830542 0x2cac0f985db1246) (w 0x854512896d02ce 0x1fbc55d81270252 0x153c12080710f02 0x4a61208228824f)) (q (w 0x40e0718103024d 0x21d2093c54910a5 0x13443fc42158966 0x18bc1db8504843f) (w 0x187c32f84d3100a 0x1f5c0988bac8453 0x13643fc423f80e2 0x211c454814a84e7))) (q (q (w 0x21c2145c7ef0f02 0x22e210aca2f042a 0x21c4455861f12a6 0x85443a84ab0966) (w 0xa2c3f782bd0a1e 0x1c43eb823f01be 0x40e03881270206 0x40a10ac58113a5)) (q (w 0x6ec2d941038a9e 0x90c0b381b6847f 0x14b2145c26704c6 0xae62c282a182f2) (w 0x1fd2071c10301c5 0xe442be4103807e 0xc2e53d875a8577 0xe562cd86071531))))) (q (q (q (q (w 0x322a139c4e104e5 0x15d445144bf82d6 0x12742528c2e8a73 0xc742bc88a28a7b) (w 0x81439b461d8c62 0x1b1e653838c8d6b 0x4ae09581ff0cb1 0x1bf2380c14116dd)) (q (w 0xfc29746fd858e 0x1f4e01584248e0f 0xc3a404c2f30519 0x22a609d8891841a) (w 0x100428448b38e92 0x231e0af88f49173 0x238e1ad83591871 0x1f4e12d87d311a9))) (q (q (w 0x38a433c14110cd 0xce41ef48d5934a 0x19d4259884687bf 0x1092499c7ef1156) (w 0xf7e570823907be 0x251e07180c50812 0x204c4a380dd173d 0x12e40718933018a)) (q (w 0x211c32f8871096e 0x251e038812700e2 0x21fa4bbc68b0621 0xcfc41a49a7827e) (w 0x269c20484250846 0x12c407180c51026 0x20d603889471266 0x49a499c0dd01f5)))) (q (q (q (w 0x38a41ac071106a 0xf7c2c3898f15c2 0x37407180c50812 0xc4432343df90ea) (w 0x109419f868b15b2 0x37406c80c50812 0x38c43a83df0c32 0x1fbc436812707bf)) (q (w 0x197c33a867110e2 0x20d40388813108e 0x20d620480e312be 0x251e24e84a50ff1) (w 0x31d24c7c745108d 0xbe44c649a7858e 0x235a4e3c6070b3a 0xf7c43649d38af2))) (q (q (w 0x16465343df8a9a 0x1b41c680fb0202 0x12e409882ad018a 0x1224520406d896e) (w 0x1b43a4814500a2 0xf7c40984090956 0x20d4409874510e2 0x235403880e3108e)) (q (w 0x1c409380710fae 0xf7e011825c80db 0x1b60718b9d00d9 0x1b43f78781042d) (w 0x4bc5e444b780e2 0x51c25580510e92 0x3142048a79108e 0x12dc3eb80df10ea)))))) (q (q (q (q (q (w 0x1fbc0718835108e 0xc6a25bc07100da 0x20d6113857503e6 0x2356606861f079d) (w 0x1024062897f096d 0xd6c44f40e381c6 0x82c61a44b781ba 0x288615188e093cb)) (q (w 0x290626c84e10609 0x311a527c8a30639 0x21d42558653058a 0x27ea43ac61f0c02) (w 0x26e24fdc44701aa 0x1d4443b4a658b8e 0x193c2dd8b848ea3 0x229c254839908f6))) (q (q (w 0x187c2f788d70fba 0x19441ee8a3294ff 0x13ec50b4ad38c3e 0x228a570c2bd144e) (w 0xc76518831d0392 0x28c62598ca30f11 0x34c0c8809f0511 0x2c6439d8a0d034a)) (q (w 0x1e1c15e82411576 0x14fc4d28a310a8e 0xad20c8c54f083a 0x26b430a473b893a) (w 0x153c0c8866f0bde 0x3ec096861c8323 0x17cc06f89f1015e 0x1e1c3a78789057a)))) (q (q (q (w 0x19bc2a785ef134a 0x64430285df0bb6 0x2d9439d86328be7 0x21ec151846b13ae) (w 0x1e543c481470bde 0x18142ed866f0a9e 0x27c24d6c5f30322 0x18724f8c66f057a)) (q (w 0x24144f8852109f6 0x1e1c3a78795057a 0x6442ed85f3135a 0x646337854f0bde) (w 0x13ee14281ef16f5 0x3ea2f9c0df10e9 0x14fc2d281f916be 0x16f4096865115a6))) (q (q (w 0x17cc3c487ab05ca 0x3143d1874f0c3e 0x644337854f0bde 0xaf429f8a7e83f3) (w 0x10740fc87870f46 0x138c0c8866f0a9e 0x7e60c8854f16e2 0x1e5430f86011391)) (q (w 0x6440fc87a30cde 0x188453841918a9e 0x274c31341f9900a 0x16f651982f91296) (w 0x6462a781910f15 0xc6a2f9c147149d 0x1e8229cc6310a72 0x18760c8807101c6))))) (q (q (q (q (w 0x21922cec59d18c9 0x6460c8861d00e2 0x2f7a30ec1f50b49 0x9040c28a6103e6) (w 0xafc43b859c8c4f 0x29840f9459d942a 0x21d645e831a8f57 0x88a4d6c2e318a5)) (q (w 0xbc40db47738ee6 0x1cee4eb873a9393 0x32ca4e9c54b0f41 0x4b40354a3185e2) (w 0x29fe2d2898c949f 0x2a9a57ac40914f1 0x2e746254b138956 0x5d42964b198322))) (q (q (w 0x13fc091829b051a 0xedc4eb8bfb0586 0x18bc4028ae503ae 0x142c3a782fd0c66) (w 0xfdc3154b1b8f2e 0x13fc2558a6496bf 0x173c5af82b507fa 0x2bd458d86170c42)) (q (w 0x10245ce87890c0a 0x16040c8850b08d6 0x1e7c3cb8b190f46 0x17bc3ca853f0f32) (w 0xb3448a49a5934a 0x274c06489a494cb 0x1cbe176872e934b 0x196c3ca8bb50f45)))) (q (q (q (w 0x26960c889a50cda 0x26924e9c4d90569 0xf9438e49a58a8e 0x2c6609f888295eb) (w 0x1e1a58dc5650e6d 0x136463f49a5934a 0x2dc611b88f496df 0x29fa5c1c3b71009)) (q (w 0xa641614a7f95a6 0x2e0e5c1862e970b 0x32e2404c1891011 0x160c0ca4b89840a) (w 0x20263078808832b 0x26f23eec5ef0fb9 0x9044b549bd88be 0x2e5e22c8c7a92d7))) (q (q (w 0x2932514c32b1451 0x6fc54f4a4d89be 0xc9e1938a96953f 0xa2a2ecc3290bb1) (w 0x2aec333428b9652 0x70e31d81c28ccf 0x238a54bc555189d 0x19cc41a48e38652)) (q (w 0x6562ab8194906b 0x2baa3aec1790eb9 0x19d45704aeb8bca 0x2eb61688af695c3) (w 0xc8a46ac66111a9 0x2aa460e4323879e 0x75c2a5857c879f 0x10c41dd851f0c66)))))))) (q (q (q (q (q (q (q (w 0x128c31784670bba 0x19b42f789bb0bb6 0x8b615e822c8a3f 0x2dea4ddc46b0249) (w 0x181432d82f505ee 0x14fc4d287a30482 0x2c6658c8190934b 0x152c40289031105)) (q (w 0x196c30f85ef08d6 0x2c643ca854714f2 0x26943d184090f12 0x26961788a349207) (w 0x29e6263849d09fd 0x18144dd8bb50f29 0x2c6609888829377 0x240c0c889bb0f12))) (q (q (w 0x26ee0ab894a9207 0x58a5bdc111084d 0x153c4814bb59866 0x176c2f2828c9207) (w 0x87e263821e977b 0x644432806d0f41 0x71c2d9406d9206 0x49e09387a08323)) (q (w 0x1642481c5490f41 0x197430f89c7134a 0x252c0b3896c8b23 0x18042fc85bc938f) (w 0x2fc03645bd8cb6 0xa2e4a5828a80db 0x2f2624e84c70a05 0xc9a5e2c3f71789)))) (q (q (q (w 0xb343c44327874a 0x2fa6038806c97b3 0xa2a5f6c0ed0e49 0x295c0db428b8bf2) (w 0x18ca52bc5f91296 0x17622eac5e10baa 0x2fa43c844b98972 0x300606c80fa97fb)) (q (w 0x2b6412e816100b9 0x2ffc23884449813 0x111a5ffc6f70df6 0x1bec5ff847101ba) (w 0x1884402447187ca 0x127c25382b4983b 0x14e02f80529867 0x268261cc2e515a5))) (q (q (w 0x229a620c4ab168e 0x8644884c4f8b3a 0x2baa62bc2a3063e 0x2c4c3d14aeb8966) (w 0x223a62ec70509e2 0x20062fb861f1002 0x2bac31981d70c5d 0x317424488010f46)) (q (w 0x17dc07d80d50e5e 0x2fa43a787910f12 0x103c3478a3a98bb 0xf942ec89510656) (w 0x31962598acf09ea 0x8c0a18c5704b9 0x1e7c1f88c650e62 0x122462787a30a76))))) (q (q (q (q (w 0x3ec27884f5007a 0x31041718c010202 0x1e443c3878b0bee 0x14945f4843d0e9e) (w 0x315e099878918ba 0x31760ac81570511 0xc2412c82c51339 0x1e2c07d80d5055a)) (q (w 0x13d24cec60f0f0e 0x286c3214c6d8e9a 0x96c5cc85c712fa 0x2ffc01186e304ba) (w 0x13d401e83e518ca 0x40407d84f11852 0x31043cf87a31802 0x19843c6879b0f0e))) (q (q (w 0x10f44ce82fd0ce6 0x1b8e3c48c570a4a 0x14e0c6836900a5 0x1b8a1b4c2330519) (w 0xf3464446e38266 0x112c468840f10f2 0x12cc5688c29088e 0x7cc0c48368879b)) (q (w 0xa8c15f8a1504b2 0x16a442c43698c1e 0xab460448598aca 0x15e43cf87970d6a) (w 0x1e345c585650aea 0x26763a287a30f36 0x75c18489371201 0x1cbc251899d0546)))) (q (q (q (w 0x2fa43c8878b0f2a 0x183c06a8c5d01ba 0xc245c4830c9203 0x146c3cb49378622) (w 0x9401187c50a6e 0x1e8c3cf89370d16 0x1cbc62586710372 0x1e343cd878b0f2a)) (q (w 0x36437181011202 0x183c06a8c5d01ba 0x1cbe07d87890f0e 0x1e2a480c3cb0bb1) (w 0x2f3a397c72f0262 0x2ef24cec49d094a 0xc7c31989110312 0x1b8e37187949223))) (q (q (w 0x18cc48881571779 0x5640ab828c9223 0xda6307891106d2 0x241a488c0d505c6) (w 0x128c2fb86330bc6 0x1042ec49078cea 0x8e444584490796 0x241c15182590b9a)) (q (w 0xb8c1b48b75003a 0x128c33a89110a4a 0x1e1c48880fd0bee 0x51c33a84a30bee) (w 0x1e243978bfd0dc6 0x127c25387f886d3 0x7c60f881b68bb3 0x30221b4c54106d1)))))) (q (q (q (q (q (w 0x82c18846e3840a 0x241e65c8c088e5f 0xb3c488c3011811 0x3ec06c81a09437) (w 0x68612c8a830602 0x2e2615382af0d99 0x1cbe184872f061d 0x2e6615482b10d99)) (q (w 0x310612e815f00b9 0x233262bc0250a35 0x23362b98a670bc6 0x24dc397819b1971) (w 0x14d42f48bde926f 0x21e41ab857f058a 0x183c223844b11a2 0x15fc4ee844498bb))) (q (q (w 0x1b124eec64910f2 0x1fd435d841115e6 0x6c40e0828f02fe 0x255440681e30046) (w 0x8d44658c4704f6 0x5fe06f826f000a 0x1e1a4aac2eb15a5 0xda4292854102fe)) (q (w 0x9740dd830e86d3 0x11944054c658556 0x2fae2328bea9017 0xcba405c0af1015) (w 0xd3c1d080150032 0x11c449b434f86a6 0x12cc09f8c29159e 0x4fc259870509ea)))) (q (q (q (w 0xda605e836886a7 0xcae194832b0889 0xda4238c5410f0d 0x31c62a7878686d3) (w 0x26ca63ac7450f09 0x6c434949b383d6 0x1e4263cc0050f12 0x320e5f48c7b8a82)) (q (w 0x30ba644c57f1389 0x313264ac49f094e 0x14c3984c4d8822 0x8343984053841a) (w 0x30e63058c38992f 0x2012063c0c71505 0x10542184c9f893e 0xb5a651c5f7093e))) (q (q (w 0x48c49142d78562 0x182c6068b4714fe 0x1f543cf8ca585d6 0x1fb4099877f0356) (w 0x32b606f8ba89957 0x136445388f70ca9 0x2d042fb82b51866 0x195247bc2eb17aa)) (q (w 0x127c26c888f0b76 0x42416145bb8742 0x127c24388010c66 0x2f543298a710bba) (w 0x187c5a085130bee 0x2edc3058a408213 0x144e1758a1504be 0x6ac3ec89671245))))) (q (q (q (q (w 0x285445180bd0266 0x21d2520c785057e 0x89c52081330356 0x32be3a788f690eb) (w 0xc12289ccad0a25 0x229c191849f195a 0x2d0430f85f70a26 0x32bc2dd82eb17aa)) (q (w 0xc161758b4117aa 0xc8e20385c913d9 0x1794289c16704c9 0x89c47e85391146) (w 0x1dcc0b94539857a 0xbc45ea41c98392 0x2c1c51281c885e3 0xaf429c8ac30482))) (q (q (w 0xafc43b825e8393 0xe8420a85ec84bf 0x10e22ddc15902b6 0x3c00a833301a2) (w 0x15dc1a783a10032 0xbe45fd48778bee 0x4cc44142f98c3e 0x32be05e8baa93db)) (q (w 0x10ca659c6211659 0x17dc44788050776 0x14844f84cb58c3e 0x10c2290c2bd0c2a) (w 0x2bc61349f18bc6 0x10e2613c5f70872 0x5ca649c5231926 0xaf41208ac3144a)))) (q (q (q (w 0x32f62708bb682e7 0x2b3265fc12d1315 0x178c15e85f71446 0xbac5ea4905920a) (w 0x1ce617487389447 0x5540ac82bd04c9 0x3040d8868a959b 0x1fd413d4cc18166)) (q (w 0xcdc28b85cb0a16 0x2ec05881b10872 0x37c07d80ff015e 0x334e435872299a3) (w 0xb2c1638cc10d99 0x311c4ac80fb01fe 0x2d7a660c23501be 0x12fa66ac4a308ca))) (q (q (w 0x2b2c62544bf857a 0x128c2fb88e10546 0x312e25188b10f0e 0x2012659ccb31009) (w 0x168439c4c319862 0x62c1b585348e73 0x157c550418b8b3e 0x142c28b8be9101a)) (q (w 0x275c65f8cb486d7 0x128c40280df08ca 0xd022cfc5f70c3e 0x145c3ce8cb58dde) (w 0x173411c81611786 0x96412e8bb90b96 0x85c3e78be9017a 0x2c5c2b2863b189e))))))) (q (q (q (q (q (q (w 0x20141d188e10546 0x167c2fb861f0946 0x167c4f582170f4a 0x28ca3cec4a31162) (w 0x10e42ee8407150e 0x311c40682c5015e 0x3ea4f5c0df0bee 0x37c3f681311016)) (q (w 0x1a0631d86809017 0x1194543c3f709fd 0x2e142d2865499af 0x27c0684cd995ca) (w 0x144c2be8b8a99b7 0x128c40285e5057a 0xff427f4cdd8bee 0xfec3154cdf88ca))) (q (q (w 0x21dc4fc8a908c57 0xd3e25185f7069e 0x141a43bcae514fd 0xe521fdc3fb09a2) (w 0x97c5624395899e 0x295a12fc60b044e 0x16544ce89f99672 0x2f3a2c9c7650b26)) (q (w 0x32f44e445738ae6 0x1364573459597aa 0x2a4627089d29393 0x2d0430f879908fa) (w 0x2b162708b6e88fb 0x127c51a82f118fd 0x1ed45628cb1176e 0xbc65a0861f0eea)))) (q (q (q (w 0x30d251ac4d91961 0x2ce62e68ac592b2 0x1e1c3c481c90f15 0x1e8a0e4c5f70e9e) (w 0x23de3c5874f11ee 0xe341fa80590d1d 0x2f40808c011266 0x12cc27a8c291492)) (q (w 0x1e642858ab91267 0x1e6c3c685a706d2 0x278a5b7c8f70f0e 0x32b43c48b6f025a) (w 0x278e3c5874f0f0e 0xb4c05d85290fe9 0x3ec5e588d1008e 0x37c1cd813317f2))) (q (q (w 0x278c12781c9189a 0x1e5c3c688f70966 0xb1424241c98f2a 0xe6e6198bd5055a) (w 0xa8c28b833713d5 0xe6c44786330aca 0x1e8c30f847d0a16 0x2f544e9439b8bee)) (q (w 0x1e245a082f7154e 0xe6e0e4839b0f46 0x187c5ea8cbd1349 0xad46198a3488fb) (w 0x1e8c3c38b4108fa 0x231a1cdc39b0e9e 0x1e642858ab31572 0xc3c1678a9f0a76))))) (q (q (q (q (w 0x120c1568a490612 0x30a42d38ad1159e 0x94c55948c78966 0x94e1878c09153e) (w 0x2d52463c139118d 0xfd447a89a5855e 0x27e40ed89d38e9a 0x13d42788c290912)) (q (w 0x1d3c3c381391492 0x2b4456784830b4e 0x7241cd88c70966 0x11f44e48cb08393) (w 0x29244e9439b8ee2 0x12cc56884f51852 0x1e540e4879688fb 0xaf41a48c928393))) (q (q (w 0x23bc2f085e3057e 0x17862b885f716d2 0x12cc2f084891305 0x17860e4878b11ee) (w 0x75604681d50059 0x2da42f18349184d 0x28741308438918f 0x15c43c383490bee)) (q (w 0x231c4778b690bc6 0x4e40358bd484c3 0x98415187a31866 0x1ac46b87a280d7) (w 0x122438285710bee 0x1e540e485e104c2 0x2afc246894e80d7 0x317c25584f109ea)))) (q (q (q (w 0xdac55c851702c2 0x313c3cc850b1566 0x1e6c3c587a30f0e 0x2fa43c687970e9e) (w 0xe8c2b282a30bee 0x2d0a0e4c1d70afa 0x285409b8731146e 0x4b43a7878b056e)) (q (w 0xefc1db81c904c3 0x2320e4c1d70afa 0x28dc03b836b8286 0x259415b8a150e62) (w 0x12cc3a7879f0f16 0x75c2be83bf076e 0xedc1df82610392 0x1e620e4c1d70afa))) (q (q (w 0x12cc3cf89b906d2 0x223c31786170f46 0x1e2a0e4c5f70392 0x72603581c9057a) (w 0x98617485a117a5 0x1cc451b807b0059 0x13b4096813707c6 0x285413089a109e2)) (q (w 0x1e2c61982b7057e 0x129c244843d0e9e 0x29f203dc1c9005b 0x50c03c41c9825a) (w 0x13dc1f183f10e62 0x15f40e681d90392 0x229c1de84891866 0x1e63cf85f711ae)))))) (q (q (q (q (q (w 0x26e43cc8a1706d1 0x1e7c2fb86330c2e 0x10f403c89a10f46 0x4dc0d98730839b) (w 0x26840e6848909e2 0x10f43a7878b00f2 0x145a03cc06b00f6 0xd6c2858c091542)) (q (w 0x16b41b48799114a 0x1e6c3cf87870b5e 0x77c5f4878d0f2e 0x13d46148309061e) (w 0x1bec4d3878880f7 0x201432983a30c16 0x187c25584b1095a 0x1e7c3d1807b0416))) (q (q (w 0xc3c2fb878d0f36 0x24ba03dc309058a 0x1dc555808d0246 0x1e241208663154e) (w 0x201437d83bf134e 0xf9430f888f091a 0x1e8c4a5820b192e 0x1e343a7879b0f3e)) (q (w 0xf8c16082010bee 0xc2427884f51852 0x1e4151807b061e 0xe8c37e407b80d6) (w 0x187c55388050f12 0x1e6c3cf87a30416 0x12ac25884ad0f1a 0x17dc187830900f6)))) (q (q (q (w 0x4e4151806b00f2 0xb1c3c4407b80f2 0x82c1f58aa711ea 0x1e343cd879f0f46) (w 0x12c4256808d83be 0xc2427884f70956 0x122409c82a3061e 0x1ee035807900f6)) (q (w 0x1cbc2d68c1f0df5 0x1d343cf8123861e 0x2b3c24184f51852 0xa8c03d81390966) (w 0x2e2203dc06b00f2 0x269c1868309040a 0x12b41f587890df6 0x138427884f7154e))) (q (q (w 0x15f41e181b90272 0x18cc1de84891866 0x1e342fb861f11ae 0x25420e6c79f0f36) (w 0x23d45ff840f008a 0x6dc0dc83cd0622 0x1e643c489870312 0x26e446e82c50afe)) (q (w 0x185c31186470c86 0x18cc2ea86b50bca 0x30a424488590e9a 0x1d3c3c684f109ea) (w 0x4e40c4cad10f36 0x1e7c0e687a31342 0x16ca0e6c5f7087a 0x1ec0e641d983d6))))) (q (q (q (q (w 0x203203cc06b00f2 0x26343c485dd133e 0x97203dc5f717a2 0x10540dd8439015e) (w 0x16842d982b5041e 0xd2436b807b0afe 0x13d424683f11476 0x1e6c3c685f709e2)) (q (w 0x76c3c5874f0ea2 0x1ee44785770aca 0x95c05b823f1101 0x8d4406855f0afe) (w 0x1ec2558c5f0caa 0x1e64016888f0aca 0xaf43a8859d0f0e 0x1e2c3d18a15057e))) (q (q (w 0x143c3c6874f0f3e 0x4cc03c806b0546 0x15fc5be831e80f7 0x12ac39886550286) (w 0x2de27b84f107e2 0x8042d984e1198d 0x122461980b70392 0x1d4446b88a70aca)) (q (w 0x1d3c3cf878b0f46 0x1e4035807b0bee 0x15dc0b88a1c80f7 0x1dc0a181d516a6) (w 0xf8c39883490432 0x285425984f512ca 0xaf401682bf0e9e 0x864173402d8f16)))) (q (q (q (w 0xb409681370e62 0x1d3c3cf878b142a 0x26e414b82d4805b 0x185c56e4077922a) (w 0x26e42e289fa816f 0x1e4035802c826f 0x8463c402d80f6 0x3fc4f68c4d12ca)) (q (w 0x1e7c06f826f0966 0x6cc4b2873082e3 0x1ac259874f0f3e 0x18ca016c02d00f6) (w 0x5203dc5f713e2 0x4cc016418b8316 0x6ce5948752805b 0x1e7a016c02d0f15))) (q (q (w 0x182c43b41c980d6 0xb1424489eb0f12 0x1e1c1b4830909e2 0x7361a482a305fa) (w 0x27b4225804714d9 0xc2410589a71796 0x1e220eac0df061e 0xa8c0e681d51416)) (q (w 0x7363cd874f0f1a 0xb2c163820b169d 0x1e6418780c10166 0xda407d8235188e) (w 0x37c3cd878d0f0e 0xb1c18188f483ab 0xc3c184820b011a 0x1e240ea894b03b6))))))))) (q (q (q (q (q (q (q (q (w 0x12ac25884ad154e 0x1d3c3cd87a3039a 0xb403c806b0f1a 0x30d2035c1c90546) (w 0x814105855d0592 0xc3c2c08309096e 0x1e343c381d506a6 0x328203cc4b30f36)) (q (w 0x2b4427a8a490416 0x1e44a581db061e 0x1d3c3cd806b0966 0x724151802d0f1a) (w 0x31e2035c02d0272 0x27b407f80bb0162 0x1384553878901be 0x18cc4898c330272))) (q (q (w 0xb42fb87a30c3e 0x62203cc1c900d6 0x1e409c84b30bee 0xb6016806b0392) (w 0x1ae4dc80b713f9 0x2a0a016c02d0f29 0x26e401f86930b8e 0x40460085811396)) (q (w 0x4cc05e879912ca 0x93c3c3878d06d2 0x19844d087a30f2e 0x1e2c339879f087a) (w 0x2a0203cc4e3005a 0x1e240a181730442 0x4cc4b281710e62 0x1e43c382bd0f3e)))) (q (q (q (w 0x19844d087a30bee 0xb43c58673087a 0x1afc370407989c6 0x78c06f807702fa) (w 0x272c48a88d106b6 0x269a046c5811276 0x2de18783090416 0x4e418786e7191d)) (q (w 0xb3c5498c8e82e7 0x19743d189a108fa 0x1e6c3c6843d0b4e 0x26cc31b41898272) (w 0xc3c64782a31712 0x7c08941c98272 0x147200fc0bb0202 0x226400f8163157e))) (q (q (w 0x1b341848293052a 0x81410585af1712 0x1bfc35c86eb0392 0x12341f28a3b0df6) (w 0x2fa461484f109ea 0x1e7c09c879b0f1a 0x1bec1f588ea8177 0x4e418781c90546)) (q (w 0x8cc06a89088227 0x2f444c8789173e 0xb143cd878d1982 0x11220e6c1390612) (w 0x2bc56380410646 0x329c0b18b9f01fe 0x23d43598295003e 0x4e424a8c43071a))))) (q (q (q (q (w 0x1ba0eac4ad0962 0x46614a8119003e 0xfac51d88f50d46 0xc240e681d509ee) (w 0x1e7c09c879b0f1a 0x2ea0e6c4ad0962 0x2ee09c84f10912 0x8141058b890399)) (q (w 0x12c437d89130226 0x4e43cf839f0f1a 0x19f430f80bb095a 0xb40c4861305fa) (w 0x7363cd85f709c6 0x272c4e2859b0f31 0x269c0f581e30f12 0xc3c64782af1712))) (q (q (w 0xc2210cc1390f36 0x82c47a8b890232 0x12246198219040a 0x1bec1c686a3039a) (w 0x2ec25584b1095a 0x1e7c30f8913073e 0x17dc09c81890cfa 0x1e34271802d0c26)) (q (w 0x1e417e87970f36 0x160c1ac88a480f3 0x73656788688177 0x44a10cc4b318d9) (w 0x1da110c489091a 0x1de2ae891503c6 0x1b6c370817106be 0x1e3403c8c6d1492)))) (q (q (q (w 0x19844d087a30f36 0x1e2c339879f087a 0x268461484e3005a 0xb421e878b0cc2) (w 0xfe415a417189c6 0x4cc0b8423f87fe 0x12b424684f082e3 0x2e2438e81d884af)) (q (w 0x6243cf41d9855e 0x6260b884e3005a 0x3fc2258041158d 0xa5400f8ca7173e) (w 0x82c5c488f5090a 0x28ec37d81c9040a 0xcac1cf82570f36 0x13d41f284f10912))) (q (q (w 0x2e2405b8788803f 0x8842bf8205138a 0x1bec30f84f71836 0x7261cf878d0f36) (w 0x2e2447a81190909 0x1a7437d82050416 0x323a08cc39f0d96 0x139408c830f03b2)) (q (w 0x1e343cd86fb0392 0x12ac30f8913073e 0x19f430f801f0962 0x17dc12b81890b4e) (w 0x143c271802d0c26 0x7e0b882fd00f2 0x7a016c5430f3d 0xcca00fc1710272)))))) (q (q (q (q (q (w 0x283c4fb4079802a 0xc120b8c2410bb6 0x153400f41898ce6 0x13c42468a3a8393) (w 0x160460f41d989ea 0x2dc0c98b8884c3 0x422173c6fb052b 0x1d6c2fb865d05f2)) (q (w 0x15542ab88968213 0xc165c480b685d3 0x3152191c661161d 0xf36255865d0312) (w 0xb9a084c1890211 0x14cc50a4439873e 0x229c0a18067096f 0x1fa447c87b68a67))) (q (q (w 0xf142468ac68ae3 0x13d42788c290896 0x310c1f683028b3b 0x1a0c34a805b0b3a) (w 0xc0e01080b10d0a 0x3fc05781b10ae2 0x37c137800501f6 0xfb600f8cad0266)) (q (w 0xfb42b8c1390355 0xbc4559884c8b43 0x19742c8854502c6 0x6743db88610d6e) (w 0xc0c53685550ef2 0x1407f8021003e 0x37c5d580ff0362 0x58e1f6826f0b42)))) (q (q (q (w 0x244c01080b10d25 0x2eac07f81b102c6 0x187c00285f701be 0xfb409c826f07da) (w 0xbc6339853882c7 0xc0a1f6c1cd0b39 0x841f684b310d2 0x37c07d80ff0362)) (q (w 0x58e0b1826f000a 0x7c3f88ad710e9 0x58e099816287db 0x2f020c4c1891949) (w 0x16460ba852716a2 0x9041608ccd1295 0x10fc295459d8c16 0x42465545a18b92))) (q (q (w 0x1cd2084c36915aa 0x14ce3ab87c10a66 0x10442d7c0c10d25 0xcac22380fb01fe) (w 0x14b22eac44b06b6 0x8dc1588591032a 0x96c12e85c70b96 0x123408086930046)) (q (w 0x3542208195817a 0x164617b80d901ba 0x14ac5f98557083d 0x164422285c9081e) (w 0xf941f885330baa 0x30a41f184890212 0x17dc19584f509e2 0x3292084c163003e))))) (q (q (q (q (w 0x1e9c3a9866104be 0x58c00f81090f4a 0x304563410986d2 0xcac22380fb081e) (w 0x31b4499425f9852 0xcac0e683ed083f 0x107c43745338212 0xcac08481cd0a66)) (q (w 0x1b7c60f86d8883f 0xc62299c0770b02 0x1d2c11281431482 0xfc429987f1117a) (w 0x13d4614841f07ca 0x58c00f832b039a 0x4dc3dd441f8212 0x107c3d287bf0392))) (q (q (w 0x622084c1630212 0x58c3e7801f0cc2 0xc620c4c7750fce 0x19c1718143096e) (w 0x216c4b28743044a 0x1dd427a83e30392 0x7c08487cf0fce 0x7a084c36902c6)) (q (w 0x1e220fc163196e 0xa6c26c85ed001e 0x2b4c2cc85bb036e 0x268c1628a330ca2) (w 0x2004151850d090a 0x19745a088af1232 0x182c30f83690bee 0xf9c020825e80f3)))) (q (q (q (w 0x13d42ea80ff0896 0xfd402c88e284bf 0xd6405e82570202 0x111214dc0d910c2) (w 0x97c14d84b7913a 0xcac20f807910c2 0x13d427884891852 0x2f4371429b8212)) (q (w 0x3743e687fd055a 0x58c00f85490fa2 0xbdc0ca441f8656 0x17dc30f89130882) (w 0x12dc06c80dd01aa 0x175420f8c290656 0x187c27885f71226 0xc0a0cac1090536))) (q (q (w 0x3fc07d844b0082 0x1b0c4ca429b8656 0x8840ec85ad040a 0x88627a83e509e2) (w 0x1eec30f832b0f66 0x15243db829b01ba 0x17dc0ca87a500f2 0x13c42448163003e)) (q (w 0x58462b41958212 0x2afc607441f9332 0x107c34786ef0e3e 0x152442844b78a16) (w 0x37406c84b70392 0x30a400f81cd04be 0x97e5f4832b09ea 0x121412c86e511d9))))))) (q (q (q (q (q (q (w 0x2f40ec85ad040a 0x12de27a87fd055a 0x97e0e6832b04be 0x11f437d8a9302e5) (w 0x864614832b04ae 0x19f417f806a82e7 0x210c2d38123122a 0x73412f87bf0432)) (q (w 0x138c30985f7032a 0x13d419582fd003e 0x42427884891852 0x1e425b885a832b) (w 0x42427884890656 0x1ed442b81630f9e 0x24ca03cc369032a 0x1e442f821906a6))) (q (q (w 0xcac0ca88570f6a 0x1f5203cc3690212 0x2fca084cad51626 0x110c65380230f8a) (w 0x1af405e80fb0202 0x12b42588c43071a 0x271419187c0832b 0xe7c0ca425f8c3e)) (q (w 0x1fa45a387d08647 0xca4196852a86a7 0x97c2bf83530646 0x12ac0b183cd0212) (w 0x97e1f6886e8213 0x205c1a9c8690645 0x316c084825f0966 0x1e425984ab02c6)))) (q (q (q (w 0x58c24a81948213 0x8c36a419580f2 0xa4c11c80dd010e 0x3ec0808c6503be) (w 0x2f4242825d04b2 0x65427b87fd055a 0x308c43040878212 0x308c40741958fa2)) (q (w 0x58c0ca8087000a 0x21ba043c0790956 0x21c03c84b30392 0x58c03c8323010f) (w 0x3fc2d780fa832b 0x2bcc221835b0472 0x155c2ac85a10a56 0x17dc30f8913032a))) (q (q (w 0xd4c043810900f2 0x21c03c84b302c6 0x14ac30f89fe810f 0xcb440b860b05ee) (w 0x12120cac329000a 0x1bec60d8b8903aa 0x12241cf820b040a 0x12b425884f70b6e)) (q (w 0x15bc285856084bf 0xc3c2d98b89055e 0x1c6c37d8119191e 0x97c27283eb0d96) (w 0x19742bf87bb1226 0xbdc553861f0cb2 0x1e943df87b70c16 0x17dc0848195010e))))) (q (q (q (q (w 0x12c425984ab02c6 0x962043c079095a 0xe7c105820516e2 0x4262db82ad017a) (w 0x42427281190ff9 0x19742bf885b1226 0x2a9c30f81890cb2 0x200c42f860b05ee)) (q (w 0x21c3e788570f6a 0x12ac25984b1095a 0x58c2fb836900f2 0x1f0451787d480f3) (w 0x10a42868b24810f 0x1674133810d0c66 0x2b5404382410616 0x1b1a043c61f0bee))) (q (q (w 0x2acc28b8ab90056 0x197412b839b0a16 0x2d042a2888f0aca 0x42600f80790cba) (w 0x35408488d90fa9 0x13c42448c290536 0x2bea084c16300f2 0x1de43e888610b3a)) (q (w 0x7c27884890212 0x111a084c07902c6 0x4342868b25080e 0x1d6c120859d0386) (w 0x2c9c45841898f82 0x88466741c380f2 0x374084861f0bee 0x14940e181890536)))) (q (q (q (w 0x7c03c85f702c6 0x28244e38a048213 0x354084860b03ee 0x7c0b180790536) (w 0x4744b641098bee 0x16743058241050a 0x4243bc87d1013a 0x1e40b1801f0bee)) (q (w 0x1f0417887d48213 0x58c00f85f70eae 0x1eac4f0411d80f2 0x11b431b4189857a) (w 0x2144393850b02e2 0x2b0c08680cd02ba 0xaf455d8a610f56 0x13c424481c90fda))) (q (q (w 0xc2c00f896b0bee 0x1da08ec079023a 0x58c3ec81d90dca 0x1a4a03bc109023a) (w 0x112c42a804118ae 0x1724208813701f2 0xaea07cc3f1088e 0x27dc14186370306)) (q (w 0x3340ae80f901aa 0x1eac561810d015e 0x17dc15e8abb14c2 0x1e44b585a70212) (w 0x13c424484f5003e 0x3e409b87f081f3 0x1dc1858109023a 0x1de08481cd00f2)))))) (q (q (q (q (q (w 0x7340b181730fb1 0xa0a07cc10900ee 0x121416289231376 0x16fc31b411d8546) (w 0x2ca40b389f70c66 0x184c2fb811d12da 0x44a0b8c2fd09c6 0x245460f82ff0c2e)) (q (w 0x8642c081231372 0x3540b887d901f2 0x13c4614829b0912 0x42403b81cd09ea) (w 0x1e40b1801f0bee 0x28cc25f895280ef 0x3e633082bd117a 0x199c17b80cd19a5))) (q (q (w 0x169c07c87c112d6 0x3343924087810e 0x1fc44b586671216 0x21e25580870fb2) (w 0x464105848903a9 0x252c242830f03b6 0x1e412785f70546 0x1d5c3e884ad0962)) (q (w 0xcdc49240f982c6 0x1594559851702ba 0x42628585f70c6e 0x2c418188e30e0d) (w 0x42424484f707d6 0x3ec07f80af0042 0x3e428587d1095a 0x12cc04385f71226)))) (q (q (q (w 0x7c0b180790a4a 0x159c56040f980ee 0x1aec34186d9067a 0x110c06e80d917e6) (w 0x12b4258850b01f2 0x333c0b187d100ee 0x7c0b181c90faa 0xb1462940f98c3e)) (q (w 0x182c151859d090a 0x59c4b388108213 0x245c4b68b29015e 0x3e4089c2410212) (w 0x1dc25980870bee 0x7c0b180790a4a 0x4660738bec81f3 0xe5c091c2ed10d5))) (q (q (w 0x25b453a80cd02ce 0x47424f84a7122e 0x1f644b5811902e2 0x12cc04380f90f0a) (w 0x58c00f85f700ee 0x2b0a03bc52500f2 0x12ac0ca40f982d6 0x1de03b832b0906)) (q (w 0x5ae01180250a39 0x58c3e78541003d 0x31743f8417180ee 0x59c5f08bde832b) (w 0x23544b687e71312 0x70e18582410b3a 0x2aec066890b0ebd 0x1e403b896b0fce))))) (q (q (q (q (w 0x3540ca41c9803e 0x72407081850c4e 0x58c2fb830b0386 0x65603c801f00ee) (w 0x218407080d50535 0x42445741c990b6 0x3840b9885e8213 0x4240e6829b01aa)) (q (w 0x42627884890392 0x47442f8aeb0c65 0x73414d80d501c2 0x4242d381130cfa) (w 0x65417e84f10912 0x1dc27186130bee 0x42600f807902e2 0xc2c0e186270fe1))) (q (q (w 0x382043c5f7010e 0x21c089885f0232 0x5c44b581090966 0x1e40b1801f0bee) (w 0x32ea00fc13300ee 0x2b8c145407790d6 0x1e64b581810306 0x1ac433f88070d11)) (q (w 0x8dc11c80dd02ca 0x3ec632825d03be 0x2f4187830904b2 0xf7c0804087855a) (w 0xab405e808701c3 0x42600f8794810f 0x233208ec1470f15 0x58e23284a30bee)))) (q (q (q (w 0x19c43158a790569 0x128c232840302c6 0x29b45c441638212 0x12ac08e850282e3) (w 0x312c3cb87a3011a 0x1e2c33a84a30f3e 0xd3a0b9c01f0f2a 0x328c03d82bd16be)) (q (w 0x1e2c33a81730692 0x7c3ca84650946 0x1c2435783f282e7 0x159c37d86d90622) (w 0x6562d985b70ad2 0x70e0b186130aa1 0x72632f82f917e9 0x148c31b8c0b0f0d))) (q (q (w 0x2bc2f385e313b2 0x325c0a28bc4839b 0x15942bb89fd056a 0x328c0e487a3039a) (w 0x70c1a4876f17d6 0x1e7c251846502e6 0x7c2fb87950e9e 0xe0c2db417382c6)) (q (w 0x1e62035c58100d6 0xc4c5ab417382e6 0x70e2f585dd142a 0x1ea0e6c1470e59) (w 0x75666e82bd068a 0x2032110c54d02e5 0x210431d80bd05ae 0x31aa12fcc47003e)))))))) (q (q (q (q (q (q (w 0x2124046893b087e 0x7c11a8c4704be 0x32a212fc50b0572 0x9c214dc8f9197e) (w 0x272c21f82718c7e 0x1604046893b1112 0x97c3d8829b1092 0x142c00f876d01be)) (q (w 0xa6e0968ba684bf 0x9043d589530509 0x5d414d87b1057a 0x23449d89cb0886) (w 0x303465288490b02 0x1db40b9825f0f96 0x88400f883d108a 0x9c6138888884bf))) (q (q (w 0x173c35d82390d05 0xaee2b0863f02fa 0x18dc61a82011635 0x9641518c870632) (w 0x1f2c1718841017a 0xc0e097874085f3 0xc6405e822501f6 0x171c30b82f90c5a)) (q (w 0xa6c15d8af70c8a 0x9b400e896b0f62 0x9c43e582e31432 0x110c21f835b02ea) (w 0x1604046893b1396 0x2114285825f03a2 0x7c2fb87fb107a 0x30c2112c22102e6)))) (q (q (q (w 0x16ac65984ab011a 0x75212fc9d70a06 0x75623286750946 0x128c2fb814704bd) (w 0x19d4232801f0f3a 0x2f244eb8ae684bf 0x119412f814716be 0x5cc11284a30cea)) (q (w 0x27ac34042258442 0x128c2fb88e10546 0x1f0212fc01f0fc6 0x97c3d3859d0b3e) (w 0x2c5c47088050776 0x128c3ad85f70c3e 0x7e212fc01f0fc6 0x2342558cd719be))) (q (q (w 0x1fb42fb825f0fe2 0x1f9400f87e30946 0x30542b3848a83f3 0x73c021425f8b62) (w 0x1c8c030886b01da 0x2e9c3d38667019a 0xf8c2808c45025a 0x9c423287c104be)) (q (w 0x10fc1ab835b02ea 0x272c60f84ab0886 0x7442c0808d1276 0x128c28580bb03f2) (w 0x1f6c3f487ed0fca 0x88411287e30eb6 0x3362021c173003e 0x20042698805071e))))) (q (q (q (q (w 0x17dc30f865f11c2 0xac5da408d8946 0x2acc56083070376 0x2c5c47085650546) (w 0x27f20e7c4a30bee 0xf3c61a81d18376 0x272c60f835b152e 0x1f442c0893b0176)) (q (w 0x27f20fcc50b0faa 0x30d454b82258416 0x2ec4e58c1f06b6 0xb3c16485811276) (w 0xa6e4278a5484bf 0x2b1217cc0df059a 0x2294321835b0b8e 0xc1e16782c91396))) (q (q (w 0x112c2228adb1671 0x30456c430b8a52 0x16841ad82bb186a 0x142c32089cb114a) (w 0xa2a191c2cf0592 0x1d8c194c923019a 0x1db44b5886b04da 0xcae098889a84db)) (q (w 0x9b4179c2f31181 0x1d5a136c76d0bee 0x25644bb432d98ea 0xcf6223888b0822) (w 0x146c55983ad04a5 0x32e4483815f01ea 0x110434585cf0622 0x14bc1ad833d01b2)))) (q (q (q (w 0x2b3c183863d0616 0xb3c164850b05f2 0x107c0608a1a81eb 0x2cc060868a84a7) (w 0xc044ac8259134e 0xc062af8cc1046a 0x36620880d91809 0x272c452835b1859)) (q (w 0xa5c14985ce860f 0x1b8437f82d9081e 0x112a004c0090d0a 0x22149c0dd06b6) (w 0x136406c8c370746 0x21043fd864d09c2 0x21243e5860b058a 0xb662088b8e81b3))) (q (q (w 0x1fec06c8c89060d 0x1f2c28585611092 0x107c060891081b3 0xa4c16c80d90617) (w 0xc0428585610176 0x68206cc7fb1082 0xc1a0d0c2390166 0x5f436081a10616)) (q (w 0x15844e588a506b6 0x12ac06c417d8a16 0x5f42bf898d0cb2 0x1fec18087cb0c16) (w 0xb14424861f1082 0x2e7c536830481b3 0x37c2af82d98262 0xa140c187628603)))))) (q (q (q (w 0x182c120896b1346 0x3643d883010f96 0x142c2fb82c50ac2 0x212430f88410ff6) (w 0xae418040d9803e 0x7c42087fb0a16 0xcac13687b0860f 0x211406c83070f96)) (q (w 0x308440540d9803e 0x173a136c01f10de 0x8f45798bef08ee 0x1ba433f8411189a) (w 0x2b041d1802b0682 0x197c2b288051566 0x7c2fb8be9162e 0x157c5c984a30a16))) (w 0x3078176 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,125908847091925),(4,11510507466881527373558694008872081641992880177156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,117106109325399),(22,15369306224),(24,103366240837765),(25,604186074244249544311061151885),(27,7342691439533838475398),(33,69521647302472037097463872),(38,999917878961578119),(40,9445746397716004733073),(41,571983612704874679223271825457),(46,2150098844208105591415719610859524),(52,32040297616812779986280454),(53,5192901041284193787667316466311216),(54,8053776469),(56,8120885333),(59,68915782305033523263733860),(60,564565039966351459787744755812),(61,9445723876418863530172),(62,67102983767830900373586054),(67,450407795855368224),(70,631421964071250036279823827124),(72,571992890830938144),(73,1116993323036344440),(78,100616656707691),(83,1108005919353659542),(85,4362526773),(86,1013428677710069908),(91,122105677222655503660146720),(93,508963389520404559),(99,55528894382085),(108,326708627478769013554723905862085695430721),(112,270245116848013317),(113,1116985623434682453),(122,172882053677116009738639446042203512020996),(124,1031430429822329001),(129,30830043577577798159638532),(131,9224227824150620029075),(132,1008923425794629719),(133,9076770979996205965462),(134,1031427681043259561),(137,631423171262864008003703021600),(139,14160765013),(140,1144014920800567422),(142,123706333732928),(145,824253301151514759),(146,136905708282072),(147,16643981412),(148,74356059200793093166407842),(149,5172633493308612027649046307143830),(155,6752080350259691896919),(164,1013416031312691345),(165,8301904127414525771936),(166,125359158239381),(167,1342316552),(168,990910679572062229),(169,131957302001805),(177,1085484619459928151),(178,1315106069726666756),(181,59380405968901),(184,32038969482772916761436166),(185,1035945023558852695),(190,18279035132506757009256633642596614197),(191,459414994439020564),(195,508960089911697440),(196,8892199938873548415138),(197,74357461319995124302078087),(199,105014636109975),(200,508967235126427693),(201,508942495712141344),(202,172882219972604731595030439600931708870704),(208,1002761960408134034194176581651),(209,1806001728584532012),(212,9003038032051945513128),(213,47832447229984),(216,47832446869511),(217,134153036390452),(218,1013431976379195575),(219,102266259734690),(225,63777958279165087082365089),(228,9408938479610773528738),(230,9445818456959310536897),(231,347125403117146975245278316046548155383814),(232,4685981960860659458085),(234,72543961905602389138120873),(236,123314603042287727302688800),(242,30239925592079),(244,990910679573176468),(247,1153027620096827559),(248,860289795288826018),(249,869299743725289634),(251,1107986125795221654),(252,39880531586563244336107189078457761838),(253,140204444647649),(255,131957436235919),(260,152464114477142015958780054190553332850734),(266,572024780225306694),(267,1013416031312748706),(268,572010484829118496),(271,1117016417612955768),(272,1085493968328663127),(273,1085473625552068770),(274,4685981960860659621933),(276,77078024092529850144489632),(277,1148550409084174481),(278,1013416031178530976),(280,572017632124346423),(287,119860794556561),(294,837769598330101906),(297,21103644618597035612903235778603171845),(299,53332421566496),(303,21103786607845174016095690446365777974),(304,572019281995980887),(305,103366241058964),(310,39881464820074508830403718875349442615),(312,314470019054515717622022332438),(313,1148554259388268664),(321,104465886920854),(325,815247201408401556),(328,1837537925454864445),(329,56631157776391),(330,14905478176593689370656),(333,4685936913316762279958),(334,140204444467390),(335,9445881507353825247377),(336,495452590436704303),(346,119860593524904),(348,508963389318815791),(349,1416237532726835976454147415772327593235234820),(363,38085074315869460290248750),(364,279806487847978711745428635654),(365,1842018981268070406),(371,2292174755704676234238833056997408),(372,16107003984),(374,105015642783906),(375,1148522920622260386),(376,9003096581595477647522),(377,9002871396116550983842),(378,1153061704621768879),(380,572013783363887159),(381,103915861745684),(384,279806489213136858440326897710),(385,123154966773793),(386,122105677222655503324528672),(387,23295470264820041392814275377406579581954946687031),(389,17614319710176301509006922981616697349),(392,14905541226988472623148),(394,46732801130504),(395,51682885427238),(398,77379554359467530802970784),(400,1148524019194282144),(401,172881056756119171353966223090565595447349),(402,80273342496835),(403,3689713644246086500356),(404,527419887464327267422680826003),(405,4362584117),(406,123705997901878),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(413,382851053470777349),(416,1459212463857246212),(417,1459221259950268420),(423,633894519419304374918220202164),(426,140204444582076),(430,1468220762757849094),(431,15369306214),(433,7969930302377627287687),(436,15503622231),(437,7674714826158011170956),(438,4685981961960171290686),(439,633902378359595182179548192902),(443,9445746397716005200032),(446,1080994217999245484),(452,8302034753247350751377),(454,15053020595190753755202),(456,923326993851793540),(458,140203236532431),(459,932334193106534532),(462,986377388634980484),(463,62128917159968),(464,119860593524899),(467,1842001937495810054),(473,1153040266158547149),(476,140751247286460),(484,56631426162767),(492,490925348289396781),(496,1071978770998018193),(506,277330608654923736974124138512),(509,9445818456959042052256),(527,454917441991213061),(533,1126023616666280117),(537,990910679573102740),(540,2292174757820739149429402396712992),(541,9445795936212126179476),(551,999917878962077846),(554,123709488226454),(568,15503622196),(569,1148555359436939457),(576,118761685901447),(604,314467601092159989074599395332),(607,1112515014995386537),(633,1004356049392238624),(637,5192905994554511962466671706652840),(638,91816603738182),(646,15436906723),(648,4501496501875354517541),(649,9002857884217955950761),(655,16711950549),(656,77380440032882043825594536),(668,77380255551917862658842786),(670,1013431426019131444),(681,67627347927078),(686,572019281996005414),(687,56630687752199),(688,56631426015279),(689,65289300052602024003633172),(694,869294794445946934),(695,1639370194458083372),(696,436896996973273141),(697,8892398116500686880852),(702,1080994217999302828),(709,572024229798355023),(713,633898146713330604612502593620),(714,9445881516149313994914),(718,9408690758538906378402),(720,495452590235639891),(721,1144046262788341934),(722,1080995317645164718),(725,9445746396616225054880),(734,9408960999808067608738),(736,53332018733109),(748,1117014217918627960),(761,9445746381770938744994),(782,1080995317645164721),(794,140753327849660),(796,46733271146546),(810,1153061708313116862),(811,1121500773102297238),(818,1148554810553467073),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,55531042119757),(841,2435051291319650533380),(843,62128782958640),(844,9076798003793396162710),(845,3350793),(847,32038895686787773938122796),(848,3318029),(850,3318031),(851,25994340335139282386731012),(852,140753327587507),(853,3350807),(855,62126769553425),(858,572019282331312175),(866,1769972931565568044),(868,1783483730447679532),(870,1819512527466643500),(871,1842030525603495980),(875,3350833),(876,14499618272979467206722),(885,3252549),(886,3318085),(888,3187015),(890,3252551),(891,3318087),(893,14942340130748496445506),(895,14610298737421724516418),(896,508960090381361169),(897,3318111),(903,80273342496875),(906,92368775725188),(907,1026900988382969956),(910,32946918338680239438708780),(912,954843394345042004),(913,864771401797632064),(914,1143994578694602878),(915,1080944183911415920),(916,963850593599782998),(917,819735405523927094),(919,122106193763037305243140128),(923,572019282331172911),(924,9445881507353221144751),(925,77379554485583715209904288),(930,17114603703),(936,1148543812014432418),(938,122609573044256),(940,140203706032311),(942,56628540219439),(943,1035908187637710950),(947,9445746394416463446176),(949,2679109),(951,1031448024491663570),(953,77380144817410225342914722),(955,968374537145360519),(957,1148553160011006142),(958,15053034108739421585474),(961,1013427025019568262),(967,810728206269186100),(988,454917444139106381),(993,1148541614467588279),(1001,2028451434957260068077355105665030),(1006,140204444328124),(1013,572024230469156911),(1018,30830043577577798159613956),(1020,1117012568181407864),(1022,35737685065760),(1026,77380476926383387733360844),(1028,1040432131183337622),(1030,32989040254996),(1032,9408663734191759048854),(1034,1116972980930379896),(1036,8855473082259450224692),(1042,954869236157030546),(1050,72846525257770440561336482),(1073,8412728728486946447528),(1075,508960088569397265),(1077,104465886945415),(1081,463924093772251215),(1084,69825297276990),(1085,46733271162933),(1086,9408812373322977894598),(1087,46732801212438),(1089,47832447057940),(1090,572024230469492798),(1091,1153061708313116883),(1092,572017629976780822),(1094,34088551882774),(1095,1153061708178882773),(1096,508942496047562769),(1097,9408839395470833500310),(1098,9002984002601855647877),(1101,35738289086496),(1103,495452589698629654),(1104,495452590168531014),(1105,106115691282594),(1106,60480052568134),(1108,62126769537041),(1109,141295700869184),(1110,12950091770787864870978),(1112,140202498072757),(1113,9150233644884560453692),(1114,14228062292),(1115,77077433729162198157820085),(1116,77380144799410672119685280),(1117,54432134520902),(1119,140200014921878),(1121,968378385771675798),(1122,12885737536),(1124,1040450275608510614),(1125,30240126828564),(1127,572024230267854903),(1128,572017632124526614),(1129,9003024536647971258573),(1133,122060287959175),(1135,15033368672),(1136,1148552060499361980),(1138,869296994543542434),(1139,9445818439364976648352),(1140,105007722922016),(1144,16442654804),(1145,16442359860),(1146,262470492037476332793191841836),(1148,1148524019999645844),(1149,1098995419684708499),(1150,9445818439365111021737),(1151,968383332164452484),(1152,3763563672035219521540),(1153,16644874360),(1154,77379369982101535033819237),(1155,8194355953691415560143200380420102),(1157,106115154387079),(1158,3914970574274467757776762425221267),(1159,1117010919383556216),(1161,9224470977292771270673),(1162,572019281996005438),(1163,1098981675453816980),(1165,8781690634858913120422),(1166,247727117905764357),(1167,1108004270019068039),(1168,571992890495336480),(1169,855784546259771542),(1171,118210453495989),(1172,69825498669118),(1173,123709756727450),(1174,9445746397715736690893),(1175,1148518522240155798),(1176,46733808001044),(1178,140202833780924),(1179,122106193763037305243082784),(1180,69826572509251),(1181,572019281996062790),(1182,968374537145335958),(1183,118208439959606),(1184,571992890495352870),(1185,45633759518740),(1186,1153061708850118878),(1187,1117016417478754424),(1188,77077876464532415068152018),(1189,103915996954786),(1190,32989040255012),(1193,9445845486803948634293),(1194,1153061708849864897),(1195,34088551882790),(1197,9076897086833690296498),(1198,50583239802933),(1199,53332018872373),(1200,53332622934081),(1201,136903761657940),(1202,508960090515308561),(1203,10133700628),(1204,97311141642272),(1205,959367338091946117),(1206,1098981675453816996),(1207,67627213692996),(1208,869298644079460514),(1209,436899746557763616),(1210,6510256196),(1212,46732801359908),(1213,572010484829003831),(1214,69825297104947),(1215,53332018872340),(1216,53332622876704),(1217,6510329948),(1218,1085473625820594352),(1221,9999482902),(1223,1148554256703225952),(1224,30240126844950),(1225,4169464113549619372064),(1227,6752310062980900307046),(1228,29139205685253),(1229,9076770979996205498463),(1230,1013431426421997652),(1232,1144031964371361887),(1233,75566940623001156706558099),(1234,4362444817),(1236,9076811516241478590614),(1237,6715263423303387627569),(1238,135252883726499),(1239,1013430876867526816),(1240,77380661411823678454726776),(1242,116558367203460),(1243,77380661375804228358561998),(1244,572024230469492830),(1246,127008694296791),(1247,9076770979995400183955),(1248,972895730301067411),(1249,9150553435095270719608),(1253,60480052568102),(1254,314470321470415540720478142508),(1255,810717208602132532),(1256,572019281996062758),(1258,9445746396616225038496),(1259,1153045214162165920),(1261,9445746394417134698656),(1262,609136323133165828765366542398),(1263,77380144799411771899838671),(1266,2292174748148151892795913406832646),(1267,75566866750438325328453767),(1268,100617059377302),(1269,5192928274453642447004059507810357),(1270,53332152868884),(1271,8855473099851636269140),(1273,1031423832416747653),(1274,9445881521099733713007),(1275,9261089783251350077590),(1278,572019282331623472),(1280,9408965512753543241791),(1281,1107986125593821247),(1283,56631627399206),(1285,9445881487560401133730),(1286,14228299911),(1288,571992890830938160),(1289,1148541614467588258),(1290,106115557081250),(1292,106115154362518),(1295,14227628085),(1296,1148552060499361853),(1297,1153061708514320577),(1298,1098981675319574661),(1299,77379665039928123897168032),(1300,32039670540121858879045636),(1301,1080994217999302821),(1302,1080994217999442085),(1303,1148550409084117161),(1304,140200551743650),(1308,1787965339640979460),(1309,123314603042287727034376258),(1310,508967237811044429),(1311,7584178224),(1313,6510256210),(1314,4161200147),(1315,10805764116),(1316,69825498669088),(1317,572010485097603104),(1318,1148550410560512162),(1319,105014165512252),(1320,1153061708715491437),(1321,1080994217999442092),(1322,47833453936695),(1323,9445723857174792601762),(1324,17114521793),(1325,120960709206164),(1326,122604070322238),(1327,1108001519562055830),(1328,869295345544569001),(1329,1148536666665402575),(1330,4685981958111276572727),(1331,118761551708365),(1332,9408956488511254863992),(1333,1117015317564457080),(1334,222655533981702),(1335,968379483134885942),(1336,981897982156210240),(1337,69822679752751),(1338,1144034165945630846),(1339,1148553159809441982),(1341,106115154485411),(1343,77380661402831324217589934),(1345,454892702778163205),(1346,7584178256),(1347,9445746397716005191887),(1348,76774722469722402436710526),(1349,9408965508355497582782),(1350,74961370777932934717407352),(1351,69827176046639),(1352,140202699489448),(1354,1148552061237338300),(1355,279807395833728110513388732462),(1356,1148553160883445982),(1357,508967236401504301),(1358,127008492937429),(1361,1108007568553975958),(1362,1148553161084879070),(1364,7181475876),(1366,30239858483222),(1367,56631425687559),(1368,56631627227183),(1369,59380540940324),(1370,262473817100029646078455365636),(1371,53332488618049),(1372,463924644199129120),(1373,106115154485396),(1374,140754602877111),(1376,59380540940356),(1377,106115154485412),(1379,262470492037476332790708486148),(1380,787368252881775604444546121774),(1381,4026982453),(1382,134153372082339),(1383,8523702366),(1384,69825297129531),(1385,1153061708849864894),(1388,454899300049461268),(1389,56631627014151),(1391,75566940623003356736667826),(1392,68917073730254266416038050),(1394,105565801316527),(1395,1026940575633997924),(1396,127008023158934),(1398,9076766462650871070886),(1399,972895727079120967),(1400,972895730300346391),(1402,2292182186367927534890498210152492),(1403,69826370846779),(1404,1130473333042503774),(1406,8043748802220791185540),(1407,12064648055249806393410),(1408,140203907260589),(1409,981902380337037398),(1410,9445602263833748308143),(1411,1153027620096893104),(1412,972895731106373767),(1413,7969952820926124441736),(1414,21103644601263457654040081686669410348),(1416,9445818439365111021713),(1418,53332488609824),(1419,140203572076757),(1420,47833118334996),(1422,122408425186410819356295234),(1423,119688342092277903713206338),(1424,633902378359595187678180262094),(1425,140202162446517),(1426,9408938480159858024626),(1429,9076667379610442629270),(1430,1080983771162443888),(1431,486444291670548557),(1432,118211795656837),(1433,1108004270019068111),(1434,4990076940713688697035309785858180),(1435,1080995317645164735),(1437,9445818456959444770976),(1438,972890232742617221),(1439,999917878961954951),(1440,1153061708514369741),(1442,3800484178484821090336),(1444,1468220762757849127),(1445,463906499438460975),(1446,463901001544548359),(1447,17614360195764928077450771906454241284),(1452,12885819456),(1453,55531511914501),(1454,53332622876737),(1456,62129655373895),(1457,9445746397715736682656),(1458,1153045214162182304),(1459,1013428677709955220),(1461,633900866980932717259494359237),(1462,136905708208321),(1465,9445818456959444811989),(1466,100616589467780),(1467,959366237707739270),(1468,9408960994857648038050),(1469,382843355815747604),(1471,572019281391935567),(1472,1008927827197329615),(1473,77380476926383387733360849),(1474,864796144500637868),(1475,7121298999747663904913),(1476,1819512527936528430),(1477,1153051262080164028),(1478,52232909922324),(1480,47834259308599),(1481,5839020087),(1482,5704802357),(1483,123709488275589),(1484,1819512527668027438),(1485,35737685082132),(1486,46733606707253),(1487,4362256404),(1488,9003002018649834406021),(1489,6509740052),(1490,6510313552),(1491,3557031958),(1492,6509994006),(1493,53330676203540),(1494,69826370822199),(1495,9445858999802726555741),(1496,549493036112338997),(1497,571992890495377430),(1500,1026889990984695862),(1501,98410317651988),(1502,1130507972356915350),(1503,35737819324436),(1505,7248584771),(1507,7969952820925654245509),(1508,1153045214363582624),(1510,125908511531156),(1511,981901280825409620),(1515,999917329072046230),(1516,819747499681521727),(1517,14430150861),(1518,62128917299217),(1519,1040435979809603750),(1521,4362584124),(1522,15101255815),(1523,9445881507354093682848),(1524,712789),(1528,2576128490155799620174094440783916),(1531,123709689569415),(1533,77380476926372390133678242),(1534,14228455511),(1536,47830903455763),(1537,508962289807368260),(1539,62128917282833),(1540,2150185501824687082370019671310342),(1542,9445602261084029599904),(1544,981897982155816976),(1545,140204444598494),(1546,62127776063527),(1547,123709488275652),(1548,9445881507354093674656),(1550,77380255547433507102613708),(1551,69826371084375),(1552,141304357847136),(1554,46733271195701),(1556,53332622811168),(1557,262463237744553761983627837444),(1559,981897982156111924),(1561,121510330745000),(1562,32038674285319895036256262),(1563,1008926177124515936),(1564,1153061706232504503),(1565,495452587550883862),(1566,572013781216305199),(1567,999917878961954963),(1568,2150185501824502583400235148558340),(1569,119687567288493311217205314),(1570,8117540287063663362181),(1572,74357719596934552016576681),(1575,9408938482909308264610),(1576,141303418191936),(1580,135802303979653),(1582,69822218338743175975985174),(1584,4685972946511357853718),(1585,12684025909),(1586,292763115857379348),(1587,1319609671501783044),(1588,121502545084448),(1591,104465886920839),(1592,16711581748),(1593,2150170653798360943369593620054020),(1595,572008833883758630),(1597,15503884372),(1598,17614238568165740802326436309092384812),(1600,116004651442196),(1601,15503884375),(1602,7969930297429825233041),(1603,55531914371117),(1604,1148555358832615535),(1605,135802303979684),(1606,15089914069593136472110),(1608,262463237744594295481530769412),(1610,995412629463138356),(1611,756683909819277361),(1612,1148544910854865062),(1613,46733808074805),(1614,69826370871355),(1615,633900866980932712311624999116),(1617,120411020501188),(1619,1842020080779714564),(1622,53332152868917),(1623,53330676457494),(1624,9408924967162623729826),(1626,1837514832556367876),(1633,56631627382820),(1634,98967388733492),(1636,15369404468),(1637,6510272597),(1640,332152148205393238565787895311117842759712),(1642,140752589594831),(1645,98966181159044),(1646,5192891138670758323308363934769321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c19ec8690601 0x9b65c982fd04da 0x9b430f833d10dd 0x5cc28680d91726) (w 0x884021850b0ac2 0x182c61089f484db 0x21843ea886f02fa 0xbf4046417d858a)) (q (w 0x23612782210086 0x159c48381511581 0x2628580090d16 0x2405981a1120d) (w 0x2ec285856108ca 0x2bc3c1400990d2 0xd6c503803f01fa 0x220a8c03b01ba))) (q (q (w 0x23443481510616 0xcb428585610946 0x10c11080d904da 0x5f2004c1730a1a) (w 0x7c004886f0c3e 0x2613680430442 0x205c5e18565162d 0x1f542ce87ba811b)) (q (w 0xc3c0a289aa82a3 0x273c2ce81310452 0x17dc47081510546 0x546196801f0946) (w 0x21ac08c83290e49 0x5443ec87bf12d6 0xb14136832d0012 0x5cc28680d9011a)))) (q (q (q (w 0x10a004c0430442 0x73a08cc0090656 0x546522855f011a 0x544437886905b1) (w 0x37c2af827d02f2 0xa8c5f1408d811a 0x54625185f711c2 0x3340b381230e49)) (q (w 0xc24151891712da 0x1f643df896b0262 0x46404681510f0a 0x5cc2fb80d90012) (w 0x2611080430a1a 0xa8c32f89eb1771 0x128c2fb885511c2 0x1f32046c01f107a))) (q (q (w 0x295c50581db0602 0x15f41dd808d0f66 0x2c5c32f88e103ae 0x213442888550946) (w 0x2441e87ff0ee2 0x10c110801f0bee 0x3d414982528013 0x142c17c88610646)) (q (w 0x58421f82ba811b 0x272c5548acf06b6 0x2342c0825f1276 0x203a046c50b05f2) (w 0x23419540d99272 0x3343c1408d81b2 0x1eec4b5886b0e4e 0x1c3a07ac8450efe))))) (q (q (q (q (w 0x25ac141886b01ce 0x3d412f87b7013a 0xb1416482cf03f2 0x27606c82f9003e) (w 0x3340b381230e4d 0xc24151891712da 0x1f543dd896b0262 0x279207ac5f70efe)) (q (w 0xd6c2ad81951562 0x221460f89cb15ee 0x3d42c080bb1276 0xbe400f808d013a) (w 0x4c4043408d81b2 0x10c0048173011a 0x1dc14140878442 0x1ecc4b5807905e6))) (q (q (w 0x2343b887cd010e 0x10c110800905f2 0x5cc2a481730bee 0x227c320844a8013) (w 0x27f2021c0df14aa 0x1de10582ab07b2 0x1f3a03cc0bd02fd 0x21e3ba8079042e)) (q (w 0x6dc4418b050f9d 0x188c057851311ca 0x10ac482812d0bca 0x21c3da822d057a) (w 0x1dd40b985f70cea 0x212c00f883f0946 0x2403c40878012 0x1e43a287ce80f3)))) (q (q (q (w 0x7c004883f10be 0x76c0e48cd080f3 0x282c4a581310f9e 0x23842b280790f6a) (w 0x17dc42f8b170cbe 0x20fc25187751006 0x21c3f3884b003e 0x37460440798012)) (q (w 0x2f41568ba7059e 0x215c40181310656 0x21c3f380791096 0x48c3af408d8012) (w 0xa2c4b680cd02ce 0x1f3c4b589e91296 0x1dd42fb80d501be 0x112425c8446813b))) (q (q (w 0x1e0c056803b080e 0x3fc05780210162 0x2742328131173e 0x1f9c03c808d0f6a) (w 0x20fc3ba8173010e 0x5ca004c01f0012 0x422004c0090a92 0x2200fc0090a82)) (q (w 0xda400440798a82 0x18dc515826a810f 0x1e0c0c5894a811b 0x2ee431878a813b) (w 0x2ea046c09d0119 0x27600f80870946 0x179c20a83450119 0x2d9c2ee85e30bd6)))))) (q (q (q (q (q (w 0x119425185f7015a 0x14c474408d8e9e 0x183c1208b75051a 0x1e7c3c4818d0262) (w 0x2bc58c80cf16ee 0x21c0048163011a 0x1d6a00fc09d003e 0x1e400f4053959a)) (q (w 0x1b42004c0090a6e 0x1e8a00fc2110d12 0x117c226407997b2 0x15043cd40878996) (w 0xe9c37c408d90ae 0x14ac296804706ba 0x15642ab819f070e 0x1164226408d811a))) (q (q (w 0x297c228409d8826 0x366078844e8177 0x108a06ec5d70899 0xf1c45d40f59286) (w 0x197c4db41098792 0x100c3b78b828233 0x113a091c49d0c42 0x24ac08f815186e2)) (q (w 0x58e24e84ff0a06 0x20a447884150245 0x2fa40b188388247 0x48e24e84ff0246) (w 0x17bc20185471705 0x13fc0918621093a 0xa8c1874123893a 0x1ff447941638c66)))) (q (q (q (w 0x100c413820d02c6 0x2fa400487df0e7a 0x20da0b1c49d0c42 0x1f8439f81739122) (w 0x48c0b1840302a2 0xa8c27f8145025a 0x18cc2818147023e 0x5ca0a8c621093a)) (q (w 0x1f8439f81738806 0x18cc15181511256 0x51c09181630c42 0x13fc2818145025a) (w 0xab40b94151893a 0x11443f0873f0f5e 0x175c2fc8487023e 0x48c0b181510ba2))) (q (q (w 0x13fc3108147028a 0x48e24e8503025a 0x5463ef80090fc1 0x17b2028c14500a1) (w 0x18d20b1c15902b6 0x117c0914173857e 0x1eba0bec4c30cea 0x23c20bfc7ad17d2)) (q (w 0x1e42036c83900da 0x6365f4818b8012 0x6560048be90e41 0x1e4a0d0c18d0f25) (w 0x5f433a8769181a 0x30343d0417d828e 0x30343c841cf8f02 0x49423389ad03f3))))) (q (q (q (q (w 0x49633a81cf0c0a 0x73e0be8be9028e 0x243b28c0d0319 0x51c0be8be9039e) (w 0x3034513417d8cea 0x7e633a81f8839f 0x4960fc80090249 0x1d94004851f0f01)) (q (w 0x886472831a83f3 0x4960fc81470249 0x184404f89e70e51 0x7bc14282830bb6) (w 0x7cc18d8773045e 0x90415e867502da 0x52455d8ac3006a 0x30fc412414994f6))) (q (q (w 0x2b8425184f91036 0x29ec0a481cf10c6 0x52609286750bf2 0x2b20b6c3610899) (w 0x104c22c8b9701a2 0x5c3b48765015b 0x2bf44e0832e839f 0x305c5cb8bdb1612)) (q (w 0x1e4c0be841308b2 0x4940a481cf0f22 0x7be2648a868293 0x128c60681c30edd) (w 0x7cc11041c38cea 0x2e2c31985790c46 0x19d407c81cf0386 0x17dc2518149024a)))) (q (q (q (w 0x70e3b4821681f3 0x33720fcc1250292 0x29ec15e81890772 0xee400c42218cea) (w 0x30fc14384c90626 0x3034056824901d6 0x116460b8221039e 0x19d407c81f90c22)) (q (w 0x2b60a4812502fa 0x175c31885651581 0x150422688210bc6 0x2f3c264845f06c2) (w 0x5f433a83370772 0xe5a07cc81f0c22 0xd841bc8b3f00ca 0x73e2648c3f07ee))) (q (q (w 0x8042a089fd1041 0x15ec41381f30636 0x267431a8565106a 0x3e422f81cf179e) (w 0x20ac3b2867502fa 0x15dc31a40f98f86 0x1c820fccbcf133a 0x73c1a68b3f187e)) (q (w 0x3e40fc84c908be 0x3e633a876502fa 0x28540c08bbb0509 0x2f407c82a30626) (w 0x1d9460686110f5a 0x3ac59540f98cea 0x3e41208a61104a 0x524056881b0c22))))))) (q (q (q (q (q (q (w 0x3c449f40ad824a 0x2fa40e1826f042e 0x2fa43c940f9815a 0x2b607c80ad024b) (w 0x526264845f02d9 0x4720b6c0f108ad 0x2d8a0e1c0f905fa 0xad40e7c45f0992)) (q (w 0x5f433a81c313ae 0x2b6056845f01f2 0x2f3a07cc1250f21 0x14d2092cb0317d2) (w 0x5f6306844d0bce 0x48a0e1c6091531 0x174406e41f98986 0x21e304808681bb))) (q (q (w 0x354608812f174d 0x51c4ed844f080a 0x19d422f81f9099a 0x51c11682b4842f) (w 0x117c0fc82170f1e 0x2bf41cb82178cea 0x2f9433a845f03f2 0x8a60a381ce8443)) (q (w 0x117c0fc82210742 0x51c4eb42218cea 0x88622f86750442 0x1152117c019001e) (w 0x8ba129c1cf148e 0x8be22f867503f2 0x8a611786750451 0x8be25a85870c91)))) (q (q (q (w 0x26fc551847b15f9 0x3cc075832e84bf 0x3fc01080fa84db 0xa2e51f88608043) (w 0xa3630484cb0ef5 0x3ec080803d1569 0x187c33e429396b6 0x230a15dc6350c6e)) (q (w 0xadc08342f385c6 0x297422841078c46 0xade2ed85e30c2e 0x108c01e80251451) (w 0xbe607d8101084e 0x3fc01f80410a5d 0x8141fa404195b6 0x2ab418642038406))) (q (q (w 0x8ec01f8c2a8603 0x9e413e802101fe 0x113211dca450602 0x1c92183c3310666) (w 0xc2e16282cd051a 0xc4e3e48be90f8d 0x15ba191c0710fc1 0x28f2194c6cf0e3e)) (q (w 0x91c111432b87d6 0xcf609d80fe865b 0xd165f480091039 0xd4e26d84d5185d) (w 0x5fe3d7800902fd 0x6ec1ae86f50d91 0xd6e55989fd16c2 0xe0e0ad81571235))))) (q (q (q (q (w 0xe6e300865b14fd 0xe9e20985f702c5 0x22b425d43b98c3e 0x70e26581c2879b) (w 0x1c521e7c2cd1111 0x3400b83d98a82 0xfb63ba83df8026 0xe821c1c3650705)) (q (w 0x18241dc440f89ba 0x10462bb85228773 0x2e4214c40d0845 0x103e26b840e8173) (w 0x5c21fc54f0e29 0x2752220c013001a 0x17e40d944458942 0x1caa0d9c753057a))) (q (q (w 0x56400b82cd15da 0xb140ab8013001a 0x112e369820e8893 0xf7454e446d8d8a) (w 0x159c56343838706 0x13d42d88717095e 0x4f42a480fb0042 0x6c0bd874f07e2)) (q (w 0x35439583e11876 0x103c226844f0c22 0xe0c3af85a30b02 0x6b42d383c306c2) (w 0x116c5ed87790ec2 0x1ca41dc87850826 0x4c00b800d032a 0xaf4406878e8707)))) (q (q (q (w 0x184431b872b0546 0xe9c057857d0cfa 0x188452d8007100a 0xee41c183a1093e) (w 0x69c2d38bdb0bee 0x20540ca872909c6 0xe0e0098017001a 0x13dc1f0c3c705f1)) (q (w 0x2fc249839f1302 0xd72207c7790266 0x2d24295447d95fe 0x103c3b244838a5a) (w 0x5c38a854f0706 0x276a1c1c013001a 0x1ac3c2440f828e 0x34c22c84a30772))) (q (q (w 0x56418782a304d6 0x17e41c1876d02aa 0x205409881950e52 0x4c00b800d0882) (w 0x305c1ba819880d7 0x654394815702aa 0x4c00b800d102a 0x1216069826886eb)) (q (w 0x1ac100874f06ea 0xe0c3b6815502b2 0x3400b84410bf2 0xdd6185830880d7) (w 0x17e4029806b07d9 0x654003872880a7 0x5c0068441102a 0xe0c3b684a30026)))))) (q (q (q (q (q (w 0x176c22482b680d7 0x1ac1be863712ce 0x34c22c84a3182e 0x69c2d3826b015e) (w 0x1ca42fc815502b2 0x205432f8785032a 0x19d439181310882 0x4c1c1876d00a6)) (q (w 0x1caa035c00d002e 0x1ca41d3861106ea 0x4c00b800d032a 0x1ac31484850546) (w 0x14c33a87230262 0x1db40aa81590bf2 0x4c22088150706 0x140a029c00d002e))) (q (q (w 0x3c4497406b8936 0x20520aac15702b2 0x342208157832a 0x16920d3c013002e) (w 0x169c175865504a6 0x1db433584cb035a 0x340d387290706 0xf7c0628013002e)) (q (w 0x3400980530f1e 0x55439541ad802e 0x4c0068017101a 0x1c8c0628155855a) (w 0x14c3c78765035a 0x5c00681a70e52 0x69c39483b90026 0x6b600b800d0026)))) (q (q (q (w 0x1db215bc03f01f9 0x69c39483830442 0xdd60098017001a 0x14c3c7889b0e45) (w 0x4c00b800d06ea 0x1124308872a80a7 0x4c00680170616 0xc2c09880528617)) (q (w 0x6b43c283750e46 0xe0c3b681a70e52 0x14e00b800d0026 0x1d7a0d3c405135d) (w 0x15fc2c081750a6a 0x3c4395888904fa 0xcc419a845701aa 0x115a0d6c0530666))) (q (q (w 0xcc4043427d89be 0xde2043c0530666 0x44a185c44d0eaa 0x8ec3c7872b0bf2) (w 0x44e192870f10fe 0xcc408980d504f9 0x1c5410586090666 0x21c61b8131061a)) (q (w 0x14c1ce8391072e 0xcbc22d84308227 0x32121bac0530666 0x122427b83e308b6) (w 0x4c4198832f06ea 0xe441cb8087186e 0x1c842fb8053073a 0x1c54433801b0226))))) (q (q (q (q (w 0xe441cb8087186e 0x114a089c053073a 0x14c199833108b6 0x2dc105819086eb) (w 0xfc05a868b0d9a 0x9ec0108bab01fe 0x1c8201fc3250e1e 0x8cc2bf803f08b6)) (q (w 0x187c2fc85ed0cb2 0x137c22b830701aa 0xcc419a82cb058e 0x30dc30481310666) (w 0xe741c88397010e 0xfe08982c500a6 0x1cac12085f91649 0x14c19a8333007e))) (q (q (w 0x182422d8306807f 0x21fc390408780a6 0xfc3c78131010e 0xcc413e80d509be) (w 0xfe02986090666 0x160448a8af11111 0x19244c98c36810f 0xd7205bc4ab099a)) (q (w 0x1b3429586f70796 0x24544428af70b86 0x115c306875f0b02 0x8ec06a80db016e) (w 0xb34186820b040a 0xcc41ce83250e1e 0x14c1998391072e 0xfc3928131087a)))) (q (q (q (w 0x1d7c2bf8c48816f 0xcc419a89150c92 0x5b2089c71500a6 0x14c19983310956) (w 0x5b605b872b0c22 0x295c4fe88090ebd 0x1cbc3c781c70482 0x1bec0dc820b126e)) (q (w 0x292c1f2848911ea 0x1c840c384f509e2 0x133461b867d06ea 0xb3c16480f108ae) (w 0x1c3c2d3816d0226 0xe5c198839d064a 0xbf402983330722 0x10fc01f87250262))) (q (q (w 0xfe05b872b0c22 0xeb424185c90841 0x1b345f886f7016f 0xb442d885b7037e) (w 0xbe2089c58105a6 0x44c1f584e9017e 0x1d7c21e83250e1e 0x116c39084b5095e)) (q (w 0x5b630686110e56 0x16c42db81bf11e9 0x1c840b684e50922 0x1c3c25784b508b6) (w 0x160416982d1064a 0x18343af86110e56 0x2d4061868a82db 0x5b422f8c36816b)))))))) (q (q (q (q (q (q (q (w 0x14c1c8839d072e 0x24ec1e58a9682db 0x15241f187170b62 0xcc4197832506f2) (w 0x6a0dcc58100a6 0x15403380ff025e 0x113c06a87150372 0x6e625580530662)) (q (w 0x6e42578217186d 0xfc538833102da 0x14c1c8839d072e 0x184439582d305a2) (w 0x112a0b6c60d0ebe 0x2ae436285b7027a 0x1c5c54b856907ca 0x1c54192870f0a92))) (q (q (w 0x2d841f5847c8373 0x14ac61b81b90b62 0x5ec2e186190442 0xc94387855d1372) (w 0xb4401f8a71087a 0x1604308872b05a6 0xe740b6860d0ebe 0x5b60298391072e)) (q (w 0xfc5388331042d 0x14c1c8839d072e 0x12d40df8bf0842f 0x16c42db846f0762) (w 0x4f42c08c0712ca 0x249c538427d87e2 0xe741c88397007e 0x188c5c342c980a6)))) (q (q (q (w 0x1c3c13e801b057a 0xb1401f8a71064a 0x85c61b83d90ebe 0x14c1ce8391072e) (w 0xcd42f682c90e56 0xb46029816d0666 0x9f415e8b870035 0xb2439582d10486)) (q (w 0xfc53883250e1e 0x30dc1ec875f058a 0xe741c88397042e 0x120a00dc5f900a6) (w 0x9f637f82438dea 0x21fc27484e70225 0x3c4395845b0e42 0xc9438784af096a))) (q (q (w 0x1d7c00d878f087a 0xe5c10b8c3707b2 0x115c06a839d0722 0x5b418383330662) (w 0x13ac211411380a6 0x1c8405e85b110fe 0x160401f845b0372 0xe441cb8217186e)) (q (w 0xcc422b80d5073a 0x14c0b683070666 0x17142e1855d03c6 0x44c4dc8619052e) (w 0xf643af801b0f1e 0xd6c2a48ae68037 0x14ac02387150372 0x78c2e182970c32))))) (q (q (q (q (w 0x6c255855d1372 0xe743878217186e 0x10f40298391072e 0xf643af8581007e) (w 0xfc15e8a708037 0x14c1c8839d072e 0x1d7c30681ac8227 0x191c32284ab0b02)) (q (w 0x2a5c559416d8036 0x12fc645871702ba 0x9dc3af81790e2a 0x249c0d6872b0c1a) (w 0xfc53883250956 0x6c494822f0226 0x30dc0b6861b0b8e 0xe741cb8391042e))) (q (q (w 0x31dc395411380a6 0x14d42f681750482 0x19243af857f0c1a 0x5b430b8113122a) (w 0x6c1998331066a 0x2f5a089c0530bf2 0x171c13c816d81aa 0xcc4308872b0c8a)) (q (w 0x14c2c089150956 0x9de00d860d0ebe 0x3143e981b906b5 0x10f4192870f148a) (w 0x18642e28af7007e 0x5ec2e1852b0572 0x171c089878f12ae 0x1604308872b0c8a)))) (q (q (q (w 0x1c8400d860d0ebe 0x70463e41b984ee 0x6e41108c3684ef 0xe741cb803f14e2) (w 0x6b20dcc0530722 0x962110c1b90036 0x108c2c4897904ee 0x21e4324897d0c36)) (q (w 0x31411084ab0c8e 0x44c3c783250e1e 0x85c61b8929045e 0x14c1ce8391072e) (w 0x3c457442178036 0x14d40ba89570e56 0x19243c7875f0afe 0xcd42558113122a))) (q (q (w 0x6e410b87210662 0x6e40d680530036 0x154185401b8036 0x44e22980d501fe) (w 0xe5c01f8a5914e1 0x1c940298391073a 0x93c068401b8036 0x2c0c2a78156835b)) (q (w 0xe441cb839d0036 0x48a00dc71500a6 0x25413c41578cbe 0x143628683058e) (w 0x15845a2409584de 0x3c00d41b98a16 0x2fdc00c8217965a 0xeec5b5422187fa)))))) (q (q (q (q (q (w 0x10d4219843b0bc6 0x153c43842778bee 0xa5e03a808a84f3 0x1c9213cc2790f45) (w 0x6da164c0e901de 0x1152168cb2b048e 0x234c24d8a750592 0x3ea183c45b0826)) (q (w 0xc2e099856315e2 0x1c9404f84a704bd 0x232c3ec86111612 0x2bc22d84130f0a) (w 0x1c941b3830a84bf 0x212412f87bf019a 0x116c2fd815d060e 0xd405780070692))) (q (q (w 0x113a12fc82b179a 0x2a22183c3db07ba 0x330c42f432581d6 0x2154209815d1192) (w 0x116c01c82c9066e 0x10da01cc82b04be 0x104c01a815d8bee 0x212457e830a806b)) (q (w 0x2bc60b8ca314ce 0x104c3c2803502ba 0x22e201ac82b0072 0x116c01a40398942) (w 0x2441d40359056 0x9e4415803502bb 0x97e2618698806b 0x17fc20b80cd0869)))) (q (q (q (w 0x6f40dd825c84f3 0x2bf41b0800e8593 0xc1c09085068617 0x2c7c30c89b88243) (w 0xc1e37986f50db2 0x9f60c38ab904f9 0x114a121c2430d91 0x2f6c55184d70616)) (q (w 0x342198c0f10826 0x101c4cd400b8016 0x9c6293827081a3 0x15a44fe81bb1565) (w 0xd9449d87b4866b 0x187418d433786ae 0xcb418d435b8ca2 0xcb618384828637))) (q (q (w 0x1dca1bac13d0e65 0x17b210dc21b142a 0x27c051845108fe 0xdf61a988928147) (w 0x1ec4399813d18d1 0xe0e1f183f707f2 0xe0c29e8ba50f61 0x21f21c1c48907c6)) (q (w 0xe461eb83d3110e 0x1e1a1b6c58106d9 0x4c417c439d8a9a 0x2d321d3c7b7017e) (w 0x137461743b1955e 0x19cc10d43bb89ae 0x18243a88ad28437 0xf6652c87be87a7))))) (q (q (q (q (w 0xf4a1eec4ab01b1 0x9fc22b43d38cc2 0x124c1d3427f8bd6 0x1ef406c817e874f) (w 0xf3c3d243df98e2 0x5fc22780d507be 0xe9a1efcc710f7a 0x1eb425a813f030e)) (q (w 0xf7c22f845b0f62 0x12ac63887bd02fe 0x33243d9817f066e 0x5fa1efcc710f7a) (w 0xfb666487b3066e 0x114a219cc710f7a 0x3c4162861114be 0x5fc1ef84330c92))) (q (q (w 0x1cba219cc710f7a 0xf9436786fb190e 0x1ec409f84f51476 0x1eb43dc843308be) (w 0x1ecc3db87a915d2 0x17142e182cf15a2 0x192407886430c32 0x1ef40bf83df1992)) (q (w 0x11c61a443398e2 0x272c29583350877 0xb3c2e184330f6a 0x9bc324864315a2) (w 0xf7c66487b30f6e 0x10cc11887a48867 0x11c440c423187be 0xa7a118c5a70462)))) (q (q (q (w 0x1ec422f865f080a 0x1e921efc733053f 0x3c404b8695012a 0x84020869300b6) (w 0x1edc3d480fb01fe 0x1ecc28580d502fe 0x31c43de84710f6a 0x834102820b1992)) (q (w 0x25409f829e812b 0x1ef40bf820d0e66 0x25611887bf18e2 0x5fc09f813b07bd) (w 0x1b3204bcc710f7a 0x1041478c8714da 0xc3418781b901f6 0x1ed42858095012e))) (q (q (w 0x1edc3d480d508e2 0x8c43df8cc90f66 0x116c5ed837c812b 0x31c43de817f0826) (w 0xdf41b98456840b 0x8c43df860906a6 0x25463887bd02fe 0x142c55c83a6853f)) (q (w 0x25410287ad0f66 0xdf666482310f7e 0x1ec408cc4cb0231 0x15043da83a786fa) (w 0x5fc14f838f0746 0x1ef42d382310f7e 0xe9a14fc78718e2 0x31c43de817f0a4a))))))) (q (q (q (q (q (q (w 0xe3c11887bf0b4e 0xe9e3c38cc50746 0x1ec40c3837d1989 0x10641d38c2f08aa) (w 0x8143d6817f053e 0x1ef411887bf012a 0x2e0a04ac78718e2 0x25c04a42058706)) (q (w 0x1eb204ac2310f7e 0x1ef40bf8413022e 0x814207409798e2 0x25c3d8845f0cea) (w 0x33240bf85e30bae 0x1e9c2d38c710f7a 0xff42074097812a 0x1ef40bf845f0cea))) (q (q (w 0x1ef40bf822918e2 0x45e04a87a718e2 0x2fc2102ca4b04f9 0xcd4278832b095e) (w 0x1ed440c8489010e 0x3742ed860d100a 0x1edc3d483bb1666 0x1ec42d38cc90f66)) (q (w 0xf0c3a9830b022e 0x5fc6178a630f7e 0x21e63887bd012e 0x3114114c9810f59) (w 0x6c1ea84f10912 0x2c244e083dd089a 0x1ec404387a50c22 0x30bc3a9830b022e)))) (q (q (q (w 0x31c43de809702fe 0x45c09987b0810f 0x327a043c0870463 0x9f631087ad11e6) (w 0x1efc30483531641 0xa7e2d38365066e 0x113c05f80d51745 0x31c43de817f0776)) (q (w 0x21c13e81170f62 0x188414f8cc90b4e 0x1ef40bf80870732 0x21e66487b318e2) (w 0x33243d9833707b1 0x1ef40bf80950f4e 0x124c276427d98e2 0x206419683e5096a))) (q (q (w 0x1ed42858a590f7e 0x169c21e87b70f52 0x1ecc1d180950f4e 0x21c5ed87ad1992) (w 0x1ef408b87b102fe 0xdd4089429f98e2 0x6c089c347167a 0x21c13e891f01d2)) (q (w 0x232430681170f62 0x1ef40bf8097053e 0xd2c1bc408798e2 0x19841f687be84fb) (w 0x1ef404a87a7010e 0x1714521429f98e2 0x232425587b51372 0xa7c04b817f089e))))) (q (q (q (q (w 0x19843df81170f62 0x1ef404a87a7010e 0x4cc102433798e2 0x1ea43da88190a16) (w 0x1ec42d3843d0f6e 0x1efc66487b3022e 0x2543d380870cc2 0xd1e63887bd02fe)) (q (w 0x183422681130775 0x3bc074801b068e 0xa7c04b817f066e 0x31c43de81170f62) (w 0xf0c64a8ba081df 0x142c195832d0036 0x236c3da881901d2 0x2f6c1dd8a9d089e))) (q (q (w 0xa7c07787ad11e6 0x1ea404386610f7e 0x1ecc0bf843d0f6e 0x2543d385a71992) (w 0x1ef408b87b1012e 0x186c236408798e2 0x162c09e85b7182a 0xcac196820507ca)) (q (w 0x1efc40c83350a5a 0x10f43db87a914b2 0x1eb404a87a70b4e 0x1ed4285817f08b6) (w 0x33243d981170f62 0x2560438c710f7a 0x21c255845b0451 0x1ef40bf81170f62)))) (q (q (q (w 0x45c3d8813318e2 0x44e05f80fa81df 0x3bc22b80d50462 0x21c22d87ad012e) (w 0x1ef40bf80950c1a 0x5fc04a836518e2 0x2a92043cc710f7a 0xe743dd40958c12)) (q (w 0x25bc3234087810e 0x165c26d8094812f 0x3be09f8090812b 0x184412480eb0511) (w 0xe633d8038822f 0x121a005c0110015 0x121a01bc431006e 0x6f4186413d8ba6))) (q (q (w 0xb3411d80ef02ff 0x18945904229827e 0x92632e8b408463 0x194c5fd81fd1289) (w 0x9b457441fd8c3e 0xf14084426d8696 0xa640e581f08213 0x2664060891c8397)) (q (w 0xce01983c083e3 0x17ac1ab84fd15d9 0xa660788451089e 0x1fca14fc0250681) (w 0x6c39343378012 0xd4e029877e868f 0x10421bac41912b5 0x17f40b7800f06a2)))))) (q (q (q (q (q (w 0x1e4c038879082df 0x20a45f4883886a3 0x126c25082b486fb 0xc24157823a8707) (w 0x208c19b8131059a 0xe7606f8be90012 0x2fa43b2814b0f21 0x52e0a383690012)) (q (w 0x267426285730c5d 0x187c30383950c9e 0x52c3ef839d1056 0x2fa41b485930bf2) (w 0xc720a5c6710012 0xc760a382bd0cea 0x5ca1cec0bd029d 0x6543b441738af6))) (q (q (w 0x4c00680170772 0xe845d78422832b 0x5640b18375080e 0x1ca4029877f02b6) (w 0x5c006801317d2 0x17e40aa875282b3 0x1ca4304809502b2 0x2fa430f80bf0cba)) (q (w 0x3400b81950eca 0x1d6c029877f0026 0x1b62f7806c80a7 0x30e204ac5f91599) (w 0x19a451141558cc2 0x56e335873882b3 0x23ea0b1c60516d9 0x13340da41958bfe)))) (q (q (q (w 0x55e2628156836b 0x6221bac2e11245 0x11944694095812a 0x7be22f81ee8313) (w 0x41a179c0f105e5 0x5140d3410785ba 0xb7626d8390834f 0x14821c8c61115d9)) (q (w 0x175c0e443a18bde 0xca62aa83288393 0xb5a1d3c5f90a71 0xb2c18042d7855a) (w 0x8240cf82028603 0x82609c84388407 0x14e175805305dd 0x20bc1dccbe9103d))) (q (q (w 0x2484105823a8777 0x7cc142420b859a 0xc8e19187de8783 0xf665f480091041) (w 0x1aa1eecb8d0799 0xb74283406b898e 0x105424d876e87bf 0x12cc29488d087cb)) (q (w 0x7621f6c0df0086 0x1046342868f1886 0x24f220ac12d061d 0x8bc10444338482) (w 0x1b4408080590422 0x2e24344868b14da 0x35c490892914e6 0x8a415382af01b6))))) (q (q (q (q (w 0x14166813f01de 0x3274121420984de 0xabe20283888453 0x73221cc0b50d99) (w 0x2ef432c41cd8cf6 0x14ac297857f02ea 0x43c213443f8c16 0xd0e0148342821f)) (q (w 0x8c2087c3ad021d 0x2fc5cf42318732 0x16dc0df846c8733 0x318418b44418b62) (w 0x21407d444981be 0xdc4280408581fa 0x20b4249898286e3 0x86c0d482228897))) (q (q (w 0x6a611382bd0bf2 0x86e4eb8bc91605 0x16ac1db81571605 0x128c58b84650a12) (w 0x1bcc1d286d88447 0x15fc10084830b6a 0x1fdc4198655063e 0xedc2e88a50876f)) (q (w 0x172420582eb15a6 0x20c405f84270846 0x56c1ca8489142a 0x1da41e18c19099e) (w 0x2882175c2231036 0x149411882590ba2 0x20c21dbc49d098a 0x8d406283b708e6)))) (q (q (q (w 0x2c0c24e88b1010e 0x1f2430f883705d6 0x88e111881b015a 0x88c25283fd17cd) (w 0x25c40434223905a 0x2b463187c885d7 0x1e4a1dbc79311ce 0x2c0a116c087045a)) (q (w 0x21a1fec49d094a 0x133c5814453857a 0x35c5a74459898a 0x11c6338892c88db) (w 0x1e5a1dcc0090771 0x2fc2239c8530a9e 0x26e223ec87916fe 0x153c3cf4215842a))) (q (q (w 0x1354118447f8a96 0x12165f283468463 0xc5e25983ed062d 0x7b21f6c40d0b9d) (w 0x7942c681790eba 0x2f4465448b85a6 0x240718826895b 0x28e2071c86110da)) (q (w 0x4cc5d484b783e2 0x275c1298b2c8973 0x117c33a81f9028e 0xaa425c86c884a7) (w 0x38c41b8253108a 0x12b456581c104aa 0x8d440788610916 0x7b2071c79f10b6))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c59641ed94e6 0x94e22f81f9039e 0x9560048be9104d 0x38e23f80e310dd) (w 0x38c12a8a59106d 0x1e7a071c47f10da 0x7a2071c0e30a82 0x95443641e98942)) (q (w 0x115225fc47f095b 0x19d412944e181d2 0x21c25f8837057a 0x95441b425381c6) (w 0x94e0a38252897f 0x11fc273c4bf10d9 0x135c5ed8b2c89d7 0x2cc41a388db09ba))) (q (q (w 0xaf40ca44ed810e 0xc62276c08709da 0x98c0b388a3032e 0x13ba0cbc2bd06a6) (w 0x2ad41f3897f01a2 0x35406b80db0d26 0x7462c80fb0202 0x2bc099849301a6)) (q (w 0xf24279807c81a3 0x34414980a10786 0x1a4c428885b00fe 0x172401285491192) (w 0x25d406b80db080e 0x218407d810112fe 0x4cc50680af101e 0xaf43cf81970926)))) (q (q (q (w 0x13b44138845010e 0x354071825309d6 0x65c057813301f6 0x211407180870f3e) (w 0xe94639407d84a6 0x35c06d80590816 0x25fc4ba898109ee 0x124c05f80fb0202)) (q (w 0x50c3a384ed104e 0x203c430807d025a 0x94c42284eb01c6 0xe9406d8c7280fb) (w 0x404206840b004a 0x25d44c080fb09ee 0x4cc24980bf12fe 0x3461e384f680ff))) (q (q (w 0x209a071cb150525 0x211403e845b00fe 0x13ac430880f04a6 0x22c4516826280fb) (w 0x12fa0cbc2bd152a 0xcc2129c087124e 0x257c413829388b6 0x20dc35386110136)) (q (w 0x16402b80fb04aa 0x1f544078353073a 0x2f40a18747025a 0x50e3ea886d04a6) (w 0xb4410e82bf0631 0xd4c25688370c22 0x21143cf814306ea 0x139a0a1c7d505c6))))) (q (q (q (q (w 0x11fc3ea814301e2 0x3ac1a3414380fa 0x2b43ea40f381e6 0x13ea03ec07d0286) (w 0x19ec20741438636 0x21a129c45f0806 0x3143434255817a 0x20ec038882a857f)) (q (w 0x12c024828285a3 0xc662a6874e8097 0x20820f4c46503d1 0x21a18dc83100e2) (w 0x2540434331924e 0xaf40d48b06812b 0x1f404381b30ce6 0xbe01783968353))) (q (q (w 0x20b21bac3d91061 0x39407e43d9868a 0xa4e308829287cf 0x50a071c49301c5) (w 0x68433988fd0c22 0x1f4171867311fa 0x31020a1c07d0a76 0x4cc05e8041083e)) (q (w 0x1e6c3c687990a16 0x76c15187970f2a 0x20ba20fc53b142a 0x2b420f43b98772) (w 0x150c0d4807d0286 0xc6403e854d00fa 0xeb414f414380fa 0x30920d4cab31986)))) (q (q (q (w 0x11840fc429f854a 0x196c55e43ad8cda 0x11861718c6e883f 0x12fe12280cd04d5) (w 0x5400c803f0249 0xfe25284a3001e 0x85a273c65b03f9 0x1f8210bc019002a)) (q (w 0x1a12275c7df17d2 0x17344a044ed948a 0x13ce231879289df 0x85a071c13301c5) (w 0x30da27cc49f094e 0x28419744fb89ae 0x2862188ba1090e 0x482197c901088d))) (q (q (w 0x132c08c81c305ba 0x70e33681228243 0x57e2b4815f1565 0x127c2fb80370869) (w 0x293404342dd8c42 0x111e2d3847e886b 0x1ac01c83fb0569 0x140a01cc2fd023a)) (q (w 0x51c2358b650e76 0x133407c43fb8cf2 0x111415a43fb87f6 0x11ac5b283fb00d6) (w 0x31121fdc679028e 0xe4c60e436f86de 0x13cc5f489628727 0x113c1d1830a88d7)))))) (q (q (q (q (q (w 0x1a4c5ee84ab163e 0x36c06b80a71472 0x31443f810101aa 0x29643d18a830266) (w 0x1d3c3cd878d018a 0x8d41fd87950f3e 0xe8404381630f12 0x111c337846b0c06)) (q (w 0x127c1c940a78f2e 0x58c59982b482c7 0x29c3c8841317b6 0x17bc2358603088e) (w 0xe4a053c5470cde 0xe4e2f78ca30692 0xad453385dd0c29 0x17bc22384f90726))) (q (q (w 0x29c07c846b0cde 0x151c57c88048727 0x14fc3cc84b30bde 0x12cc4c143a18f3e) (w 0x1e5422383a10912 0x29c3c9866f07f6 0x1e8a053c393071e 0x11ac2f780a70cca)) (q (w 0xe3e05789ec814f 0xe4e3cd878d00fd 0x29c3d08a590341 0xfee51280868743) (w 0x10e21d0c3a10f45 0xe20bcc17902f6 0x1e4c038879108ca 0x94c05387a10cf6)))) (q (q (q (w 0x124c4b982f88073 0x5ee3cd80bf12ea 0x636053818d0f41 0x10e622780e90e29) (w 0x111e22d8b3111b6 0x1e34223807f0f21 0x1e4c26e83610f36 0x1e2401c8795031a)) (q (w 0x169c05387a10286 0x2ea40b68790888f 0x1e24223808700fe 0x1e843cd878d0286) (w 0x1e4c26e8361014e 0x169c01c8795031a 0xe41c9879482db 0xe40a187888073))) (q (q (w 0xe605387a10b4e 0x188426b88db0141 0x116c5ed8a5b056a 0x30cc2fb87930826) (w 0x2863c8874f0316 0x29c3d0816d0072 0x16841388c3a82db 0x37c2c089b90086)) (q (w 0x7bc0fc82b4831b 0x2f6c22d84a30cea 0x29c3d0818b0f26 0x107405041ef883a) (w 0x1202138c0a70f42 0x1e840c5879308b6 0x1bfa1c9c41d014e 0x1e241cf8a490972))))) (q (q (q (q (w 0x2ddc4e080870266 0xf0c1b083930e2a 0x1e345d08a5b04e2 0xe840b6879f0f36) (w 0x1e4c22d84130bee 0x107405387a10316 0x113a138c1ef0f2a 0x12ac21c444781d2)) (q (w 0xfc439884f1178e 0x1e7c09984f707c6 0x7bc3ca845b02da 0x1e4c61983610912) (w 0x107405387a10316 0x9c4619839304e2 0x9c606282f883df 0x1e245bb80ab010d))) (q (q (w 0x100423843939382 0x10e62a5879e8803 0xad2235c657010d 0x914043448789ba) (w 0x162454785b6848b 0x13ce00488228973 0xaf404382551019 0xb1414d42558546)) (q (w 0x1cf41158b111056 0x2fa433980df025e 0x8ac0a583748457 0x1e420a5c255087a) (w 0x52c0d58087074e 0xc5c1ec86750eca 0x6320a5cbe9087a 0x27bc44488d10c7e)))) (q (q (q (w 0x208406f814b104e 0x14a4224414b97d2 0x10c0a584eb079e 0x2fa441080df087a) (w 0x7144fe40439906 0x4c405e8c648297 0x59e0b38086831b 0x21a115c24f0499)) (q (w 0x9a4043424d84ca 0x996133808684ab 0x21a133c26b010d 0x334043426384c6) (w 0x33e0678086819b 0x21a134c5f9010d 0x5a4043426b8bfe 0x906120808682d3))) (q (q (w 0x21a14dc24f0585 0x25b404342bd8582 0xc601880868583 0x21a161c94b010d) (w 0x7dc04343179416 0xe9e4f9808683ef 0x21a224c953010d 0x2aec04344fd94d2)) (q (w 0x145e58080868a27 0x21a28ec8b1010d 0x2c8c043452196f2 0x10ae21580868a47) (w 0x21a294cb31010d 0x245c043452f94c2 0x14d61278ae48a67 0x21a29cc9f7010d))))))) (q (q (q (q (q (q (w 0x22dc043453b9962 0x4a609480868a7b 0x21a086c10d010d 0x28bc043454591f2) (w 0x158e2de80868ac3 0x21a2b4c24f1709 0x93c1a742f185e2 0x7560ea8086869f)) (q (w 0x336a1b4c24f06d1 0x9e4043456f849e 0x6560ca808684f3 0x21a18ec31d010d) (w 0x93c019416f82de 0x2e127800a8067 0x21a127c433010d 0x65c0434433897e))) (q (q (w 0xcfc4988a82810f 0x10942e68978832f 0x11f225fc0250046 0x14dc1dc8339079a) (w 0xe5416883b7106e 0x19d43fb883309c6 0x1a1c0e083fd0786 0x108c205842710f6)) (q (w 0x206c244822d0192 0x88a1cac0ad0626 0x2d3c61e82d102b2 0x20cc27183951062) (w 0x8d41fe86750fee 0x109c343802b0382 0x108c206887b0552 0xc4c244822d0192)))) (q (q (q (w 0x1412064c81b015a 0x17ca0acc3f709a2 0x5ce33a876902e6 0x5cc09284c706ed) (w 0x56443d82a30436 0x2b4189881b0192 0x3260a3822d0cea 0x49628585810905)) (q (w 0x3b607680e70e51 0xa3432f845f0241 0x5661fb82208243 0x15040be818f0cb1) (w 0x11342f1844f0b36 0x1fe20b9c3650c1a 0x298a0bec47b076a 0x2c320c7c41308b6))) (q (q (w 0x2c4600421b9852 0x2e8409e800e8443 0x5244d4856f023e 0x47e5ed841308be) (w 0x113c00b80370031 0x2e842b781ad08aa 0x104c22f85d10bb6 0x47c1b8403797b6)) (q (w 0xd1c3388b72823f 0x130c01b8698827b 0x9e404f84550032 0x465ed845f0022) (w 0x117c2e88ba10279 0x442668be50826 0x9ac2948b34806f 0x104c0a48be517b6))))) (q (q (q (q (w 0x27408f84cd013a 0x117c00884cd006e 0x138400c401194b6 0xde00884a10936) (w 0x10bc1bc804d005d 0x13603e87ec805f 0xbc21b834b0909 0x56418584c901ba)) (q (w 0x104c22f8353042e 0xdc00884a10936 0xbc44a8396813b 0xc641b080dd0826) (w 0xdc20184c917ca 0xbe04e845f0022 0x274017854d0705 0x129418540118022))) (q (q (w 0x31ec410402f893a 0x2761b98450806f 0xc84057812d1105 0x1d94021882b0a8a) (w 0xfec4868346813f 0x904299852f1216 0x1f1a06ec45304d2 0x153c41480dd013e)) (q (w 0x20a204fc81b0eca 0x11fc41587c70086 0x27c2d38561012a 0x1d9417840959036) (w 0x1e4204fc79104d2 0x2b40a84095812a 0x10f41a280090626 0x1f7c0da815081bb)))) (q (q (q (w 0x443e4411f815a 0x47e08f813d8f8e 0x20b440e82930f95 0x37606e811f0eda) (w 0x47e3ca80ad0f11 0x20fc2a489cb1079 0x1f2c0788a19030a 0x48c10b4223905a)) (q (w 0x48e22f81cf13ae 0x133450a831f044e 0x2b433a87570ada 0x107408f82230192) (w 0x2ea08fc0dd17d2 0x133430880f108be 0x47c3e084eb0fc6 0x78c0f580dd083a))) (q (q (w 0xb140ed82cf05a6 0x37626583de8177 0x47e3c9854d106d 0x76e0f381eb12ad) (w 0x32420f3c5490f25 0x1e820f5c2a90562 0xfe41b142238a8e 0x9e625183d8845b)) (q (w 0x8b214bc05f052d 0x2c4208405f80be 0x160c1ac88a0845b 0x160446842cf8962) (w 0x18c00d42d18966 0x74c14b808b0866 0x8041aa856302a6 0xf5c39882a3055a)))))) (q (q (q (q (q (w 0x28c44338309061a 0xa740ff82c5166e 0x14fc2fb874f1826 0x1e84053878b0272) (w 0x1e8a00dc5a70012 0x1e2c3c4801b12f6 0x6e00487a1014e 0x129c3ee829b0a41)) (q (w 0xe6c54881a5035e 0x3e40c587a1053a 0xe8417b874f17d2 0x2a42045c7930c76) (w 0x14fc14e808b0492 0x2fa407c818b0f42 0x682045c79305ee 0x135c24341538022))) (q (q (w 0xa4c10487888317 0x54c3ca874f0f36 0x63c3d181ef0f16 0x54e00487931866) (w 0x236c1b083930e29 0x296c5d0818b0142 0x116c533878b02a6 0x1e4c20985f703de)) (q (w 0x1132050c41d0012 0x247c0c5821705ba 0x1d3c2a58a671666 0x1e84301845d0826) (w 0x19dc5b941538142 0x13fa0c5c0a10f42 0x70c0c5818f82b2 0x1e84233866d0946)))) (q (q (q (w 0x22c00d418b8142 0x7f461985970f3e 0x17c432d874f0c02 0x1e4c05087a11826) (w 0x6e0c5879502a6 0x21cc23586fb126d 0x192406a85c5058a 0x125424688d11372)) (q (w 0x152c3cf858112c2 0x1e343cd897b0f12 0x54c3c9853f0f32 0x1e84053878b0272) (w 0x54c4d081a18142 0x6c3d1818b0f2a 0x62e30084e68037 0x6963d180791229))) (q (q (w 0x6be050851f0f41 0x1e2c29f8a650f31 0x1e8400d84ab014e 0x1c020e1c7890142) (w 0x8413b86930912 0x157c110838f01fe 0x1e2c3c6813901be 0x169c0a98793014e)) (q (w 0x1e2429f879908d2 0x1e8c32d81af0f2a 0x6be05087a10386 0x54c0d0808b0f45) (w 0x6e0d7801b0956 0x1e8400d851f0f29 0x2843d084390142 0x1e24151887a8037))))) (q (q (q (q (w 0x19d4056842b0c66 0xd72045c01b0f22 0x2d841f580a1860e 0x114a0a9c5810b62) (w 0x54c2b2863712be 0x1714023808b0f2a 0x15744dc82150c2e 0x6c3c8878d0f36)) (q (w 0x30d403b82408117 0x1e416680470722 0x5d40f185c7058a 0x2b444dc8649042a) (w 0x160431d879b0aba 0x22c3c58793008f 0x6c3c88be90bea 0xe43c54077805a))) (q (q (w 0x6c5ae87908117 0x54e03b83a10f16 0x197c30484cb03f9 0x6c3a780f90bea) (w 0x1e8c0a9879501f3 0x1c4111407780ee 0x686266879282a7 0xd7a0d7c1bb1299)) (q (w 0x2bc132407780ee 0xb1414c80788377 0x70e2c0863b06da 0x160425c8c150aa5) (w 0x5fe0bf830883a7 0x117c22683570385 0x18dc15d85db0bc6 0x154a0e1c2fd0f3e)))) (q (q (q (w 0x19141b686f31692 0x89417f83c70d8a 0x15944fe85b10d6a 0x12ac3cd8c9d0386) (w 0x16041518613087a 0x1bcc24141c38f3e 0x2bdc32286c50b86 0x149c022899083df)) (q (w 0xb54241835d0566 0x68c36f86f30dba 0x1160f7828f0d8a 0x68e54781dd0aa5) (w 0x224089c2750225 0x1b4c36f820f05aa 0x11414785310d8a 0x6f41e381a303de))) (q (q (w 0x10f43cd89fd0b62 0x1162c0801b0f22 0x1c740c38491021d 0x19d43ca84af096a) (w 0x1142b281c70c6a 0x150c3cf81c30f16 0x1dc287878d0546 0x14dc3cc801b0f22)) (q (w 0x1df405b40458bea 0x1b1436783290de6 0x1e2461283308113 0x2de00d8791175a) (w 0x1e54087c11d135d 0x16c410783e307e2 0x1b1404486d313fa 0x16043c6878b016e)))))))) (q (q (q (q (q (q (w 0x1e6c21e801b0f22 0x1e541f58b1c8387 0x184414c85b108be 0x327403c83110112) (w 0x1e6c0f782c50386 0x18ec21e84ab0f1a 0x1e62c0801b0f22 0xca464b80b70f15)) (q (w 0x1a5c3ca85b1034e 0x1e41bd84b5078e 0x2a6c34b40798b02 0xd0c2114089878e) (w 0xcb437585c90842 0x2de2c084e5163e 0x1e544d78415021d 0x6fc2db83e3016e))) (q (q (w 0x10f43c6879b0ad6 0x6c3c885810112 0x1e541f580b6837f 0x16c411283e3021e) (w 0x1e343cd8089037e 0x160400d8791087a 0x11dc05d86448113 0x27f41d4871d016e)) (q (w 0x1e40e981a3078e 0x1e343cd85810112 0xb400d8791087a 0x1e6403b850f008a) (w 0xc32016c2230a6e 0x1e540a085b71402 0x8fc0ac8731192e 0x5ba022c79f07c6)))) (q (q (q (w 0xd8418585770066 0x150c022834d0bce 0x178c20c85d70e9e 0x1e8c30483a10f16) (w 0xce03b84ab005a 0x154031833d0e61 0xcc227837901aa 0x12ac1a68543008a)) (q (w 0x1e2c3d1860900ee 0xb420c85e30742 0xcc46d83328067 0x1dc255874f0836) (w 0x1e5405f8baa8067 0x1e4406a878b01f2 0xcc1d088930036 0xb43d180770956))) (q (q (w 0x5ec24980d08067 0x4fc022c01b0f22 0x1e5401683a10f16 0xd4403b803308be) (w 0x255a016c2230036 0x2602019c2d302ee 0x1e44022c13f008a 0x61c17c40558036)) (q (w 0xf1c05f85430f3e 0x1e44244879b1302 0x13dc09c801b005a 0x18e01684890272) (w 0x1e6c198807f0f11 0x1e44031878b0f1a 0x1bc424140778036 0x1e6435885810b16))))) (q (q (q (q (w 0x17142e4853702ca 0x109c07a81c10056 0x1dc06282bf0846 0x1e7c01684890a1e) (w 0x6c3c883a10072 0x1c4031878b0f26 0x18c3c580a70f42 0x1e4201cc01b0f22)) (q (w 0x73a031c01b02a6 0x1e4c17e8675023a 0x129424e82b500c6 0x1de01680390f2a) (w 0x129424e84550569 0x1dc3c58b9f01aa 0x6c3c8802d017e 0xe43ca80630f26))) (q (q (w 0xb40b98550805b 0x18e2c082048073 0x2ff203bc0cb032d 0x2260d080798036) (w 0x22427f802f01b1 0x1d3c33683ad02b2 0xbe03c879308c6 0x49415c86f71711)) (q (w 0x13fc01f83c30122 0x56426681310a16 0x1e6c3d1866d075a 0x14fc3cc802d0f2e) (w 0x1e43c984630f3e 0xbc3c480a70f16 0x14fc03c87930242 0x26dc5c0818a805f)))) (q (q (q (w 0x14fc32d82310bde 0x1e4c3a784df0c06 0x1e2a044c01b00f2 0x14fc3cc80a7034a) (w 0x6c0bd8790816f 0x12d4053878b0272 0x1e8c3ca879f016e 0x1e8a044c02f0112)) (q (w 0x1e343cd841f00c6 0x1e6428580790f26 0x1e7c01687970a7e 0x1e5409c801b0f22) (w 0x224053878b005e 0x1334238402f8a96 0x35422a81f9056a 0x1e4405f813101f6))) (q (q (w 0x1e43c9845f0036 0x2260b6878b0806 0x22c04480550f29 0x1e42044c01b0f22) (w 0x222045c01b0116 0x1143ca40898ce2 0x22c00d87910112 0x16041e58228808b)) (q (w 0x11c19a81b91276 0xb43cb879b0a16 0x1143cf80790f26 0x101c4648798808f) (w 0x2e7c211804701aa 0x6c3c880bf0262 0x1e4c02a879508be 0xe43c9408980f2)))))) (q (q (q (q (w 0xbe022802f00f2 0xbc0ac803f09fd 0x1e8c265865f02ae 0x1e5422f879f0112) (w 0x11403c879300aa 0x197c0ab818e805f 0x1e6201cc45f0996 0x1cc44de8135008e)) (q (w 0xe43d1840502b2 0x1543ca802f0912 0xfe03c8793008a 0x22622780d50731) (w 0x4b4023879906ca 0xe43d1845f0a02 0xbc244801b0f22 0x1e4c02280550f2a))) (q (q (w 0x1e4c266803f00f2 0xbe02a879500f2 0x7e401fc159081d 0x38c3ca867508be) (w 0x114017878b017e 0xb43cb80790f26 0x6e3cd801b0f22 0x133433a82530245)) (q (w 0xbe2a780a6805b 0x94c01f404590e2 0xfe33a845f03f2 0x2fa441580090089) (w 0xcca022c03f1076 0x2c2ee841706de 0x1fe41d981e90312 0x313c50a815702b6)))) (q (q (w 0x128c49a84650a3a 0x187c33a837d0f02 0x2e03681fb00da 0x11e20e8be90191) (w 0x128c49a8c630a39 0x78c16b40558192 0x2f44468991101a 0x2406f84f3012a)) (w 0x1140058055008e 0xb807e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(3,125908847091925),(4,14295179351),(5,123708011167799),(7,119860593524869),(8,15101255893),(10,119860593524871),(12,119860593524883),(13,168),(15,33853833920188962826453008),(16,2147663877),(22,123709488111776),(23,2040001),(24,103363288014900),(25,571987392802971655),(26,139649050722388),(27,14227914836),(28,1148549861476106455),(31,15101255873),(32,463926293533294599),(33,954832948111794231),(34,139653077803134),(37,104465886683271),(38,16107044928),(40,1153045214564941969),(41,1148522920622260345),(46,2150098844208105591415719610859524),(47,972891332120027271),(49,21103786607845173905460272996840652832),(52,32040297616812779986280454),(53,9445746396066469290144),(56,8120885333),(59,55531041890309),(61,9445723876418863530172),(62,16107708528),(63,477434892520013879),(66,26939511439377),(67,77078024092529847996416052),(68,8191327264457341182017),(70,7181353014),(72,571992890830938144),(73,1116993323036344440),(75,4685959439013628117054),(78,9076798001593970122902),(79,1085484071381532724),(80,172882219891467664330893237083095238721542),(81,4990076945549871644891738849583251),(85,4362526773),(86,15101075639),(90,1824004582758588422),(92,50583239565331),(93,572023679572500527),(99,55528894382085),(100,8301998720050741059670),(102,117107988783156),(103,117107988668468),(110,77380661308242536896782496),(112,270245116848013317),(113,477437092348731412),(118,963870935705747542),(119,572010483352567863),(121,1080982120351064196),(122,414377898989232148),(129,30830043577577798159638532),(131,106115422896275),(132,56630687965263),(133,9076770979996205965462),(134,1031427681043161140),(137,382840606634074144),(139,118209782268051),(140,9408920467961378693326),(143,14362214486),(144,1148549861811691735),(147,16643981412),(148,74356059200793092361044020),(149,5172633493308612027649046307143830),(155,6752080350259691896919),(158,1013409977488539702),(161,106115153993840),(164,1108009217821393103),(165,4685981958108189401125),(166,125359158239381),(167,1342316552),(168,963875881494413376),(170,140201625657527),(171,140202833830104),(172,131956496613585),(174,1144031967391498361),(175,508963389520125997),(177,9445831976005066776789),(178,1315106069726666756),(179,95119098552372),(180,92919806599220),(181,59380405968901),(184,32038969482772916761436166),(188,2150190459327278751542655389589525),(190,9150589484786903531640),(191,35738289020960),(195,508960089911697440),(196,1099002018432434381),(198,4362510381),(200,508967235126427693),(201,508942495712141344),(202,117110606028852),(209,572017632728195119),(211,123709823836305),(212,11953954086056383250441),(213,47832447229984),(214,81923415244853),(215,270246217769164845),(216,47832446869511),(217,12953346100),(218,123709488275639),(219,102266259734690),(220,463926291318824992),(221,1098981675117215765),(228,1148541614803280034),(229,105016045478050),(230,1085491220020109505),(232,4685981960860659458085),(233,572019281995890735),(234,72543961905602389138022452),(236,123314603042287727302688800),(237,61026586763311),(242,30239925592079),(243,15369683030),(245,262463237855274763772212994052),(246,38387453335714109019439118),(248,30240126795781),(249,869299743725289634),(251,1107986125392363572),(252,1153045214363582679),(255,131957436235919),(257,18611342099260499994968268333807779889),(260,572015433302417463),(261,314470926043897720038213550102),(267,131956026753228),(268,572010484829118496),(269,172881056634407381060016889311419118747680),(271,1117016417612955768),(277,837769598262722613),(278,18777495616066588343973959022929821700),(279,572019281593229374),(280,77380661402831324217827543),(285,262463238002880242658658484246),(288,12282388532),(289,2231327530823468051520077376634924),(290,12013690932),(292,140203907522765),(294,1098981675118133300),(295,968374536339898420),(298,1098976176620339252),(299,53332421566496),(303,9076811514592278274198),(304,572019281995980887),(305,103365100077108),(306,1098981675118002228),(307,9002857882567748780084),(308,2007092),(309,16443416628),(310,8523364153084907806882),(312,32039928803546090067894304),(313,1148554259388268664),(316,995413179688231008),(318,7969952820925654171781),(319,74357129229051205103542439),(321,104465886920854),(325,16107003952),(326,140202833797310),(328,1837537925454864445),(329,118211795673250),(330,14905478176593689370656),(335,46733606740021),(336,495452590436704303),(343,1013431976714764433),(347,21441953300487),(348,508963389318815791),(350,12684992564),(352,1098981675453677620),(353,103915527094324),(356,29140346839060),(359,508963389251969103),(360,4685981958111478079510),(364,279806487847978711745428635654),(365,1842018981268070406),(366,549711574101285565027759440006),(371,2292174755704676234238833056997408),(372,16107003984),(373,869298643609600052),(374,105015642783906),(375,1148522920622260386),(377,118210453495986),(378,1153061704621768879),(381,103915861745684),(384,292764215503224854),(385,123154966773793),(386,122105677222655503324528672),(389,981902929958592674),(392,14905541226988472623148),(393,117661972742198),(394,46732801130504),(395,9445881487560400977972),(397,1035945576267456614),(398,123708011462708),(401,963886881375723584),(402,9371914363979785339006),(403,3689713644246086500356),(404,4021840609816753848364),(405,508967237811183693),(407,252566065176379990021716885508),(408,118210453495860),(410,572019281996062765),(411,66526292639811),(413,382851053470777349),(416,1459212463857246212),(418,123153423269975),(419,131951194325124),(423,633894519419304374918220202037),(425,1966243),(429,42540468498610616544949466179386720444),(436,15502860341),(437,7674714826158011170956),(438,572019281995808830),(442,126458199482470),(446,136353804877944),(452,8302034753247350751377),(454,15053020595190753755202),(462,3556909064),(463,62128917159968),(467,1031422181135917108),(472,463924641380319239),(476,125358687854692),(477,125358688600164),(480,74356059173768746019111074),(484,56631426162767),(486,262472306053458114634320543810),(487,572017630178107414),(489,9408870920117932269730),(492,123159664599136),(494,2150173131189781296628164591108116),(496,262472003711300225787719057428),(498,125909182669013),(499,84023517546402781887266822),(502,549493036313624595),(506,277330608654923736974124138512),(509,1098981675117879348),(512,1085491220154351821),(532,50583239294995),(538,1148550410560356404),(541,32039153918684608174850087),(543,631416522429119541329473060934),(544,279807698249605411214385856528),(546,9445746394417000456352),(547,999917878962077843),(548,9445845486803948634164),(549,1008923970584100949),(551,999917878962077846),(553,12953559092),(554,123709488226454),(556,9408852910117939150934),(560,106115154362503),(566,17614360195764928077450771906454282244),(569,15301804132),(576,118761685901447),(577,12027772588649064611918),(581,572013781216280623),(598,136355548889175),(603,14647012062340917231639),(607,382835106726879237),(630,14647012066189341933572),(631,572002786771132454),(633,66527634841684),(636,131956228137166),(637,8265145765950108827744),(638,9408956488511254364212),(646,15436906723),(648,4501496501875354517541),(649,106115154214964),(651,140203907194932),(654,140202498072628),(655,16711950549),(657,140202162446388),(660,118211795263540),(666,105565801275445),(668,9261089778302876565556),(669,9408924967162623574068),(670,77077433729162198157819956),(681,67627347927078),(687,56630687752199),(692,864796144500572213),(695,83023128199221),(696,436896996973273141),(714,9445881516149313994914),(736,53332018733109),(748,1117014217918627960),(796,46733271146546),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,55531042119757),(841,2435051291319650533380),(843,62128782958640),(845,3350793),(847,32038895686787773938122796),(848,3318029),(850,3318031),(851,25994340335139282386731012),(852,140753327587507),(853,3350807),(855,62126769553425),(866,1769972931565568044),(868,1783483730447679532),(870,1819512527466643500),(871,1842030525603495980),(875,3350833),(886,3318085),(890,3252551),(891,3318087),(893,14942340130748496445506),(895,14610298737421724516418),(897,3318111),(910,32946918338680239438708780),(923,572019282331172911),(930,17114603703),(940,140203706032311),(949,2679109),(955,968374537145360519),(961,1013427025019568262),(1013,572024230469156911),(1018,30830043577577798159613956),(1022,35737685065760),(1026,77380476926383387733360844),(1030,32989040254996),(1032,9408663734191759048854),(1085,46733271162933),(1087,46732801212438),(1090,572024230469492798),(1092,572017629976780822),(1095,1153061708178882773),(1105,106115691282594),(1106,60480052568134),(1108,62126769537041),(1109,141295700869184),(1113,9150233644884560453692),(1114,14228062292),(1119,140200014921878),(1122,12885737536),(1125,30240126828564),(1127,572024230267854903),(1133,122060287959175),(1135,15033368672),(1136,1148552060499361980),(1144,16442654804),(1146,262470492037476332793191841836),(1151,968383332164452484),(1153,16644874360),(1155,8194355953691415560143200380420102),(1159,1117010919383556216),(1161,9224470977292771270673),(1162,572019281996005438),(1168,571992890495336480),(1172,69825498669118),(1180,69826572509251),(1181,572019281996062790),(1186,1153061708850118878),(1187,1117016417478754424),(1188,77077876464532415068152018),(1190,32989040255012),(1194,1153061708849864897),(1198,50583239802933),(1199,53332018872373),(1204,97311141642272),(1210,6510256196),(1212,46732801359908),(1213,572010484829003831),(1215,53332018872340),(1218,1085473625820594352),(1221,9999482902),(1223,1148554256703225952),(1224,30240126844950),(1227,6752310062980900307046),(1233,75566940623001156706558099),(1234,4362444817),(1239,1013430876867526816),(1240,77380661411823678454726776),(1242,116558367203460),(1243,77380661375804228358561998),(1249,9150553435095270719608),(1253,60480052568102),(1254,314470321470415540720478142508),(1256,572019281996062758),(1262,609136323133165828765366542398),(1263,77380144799411771899838671),(1270,53332152868884),(1281,1107986125593821247),(1288,571992890830938160),(1289,1148541614467588258),(1295,14227628085),(1308,1787965339640979460),(1309,123314603042287727034376258),(1314,4161200147),(1316,69825498669088),(1319,105014165512252),(1321,1080994217999442092),(1324,17114521793),(1325,120960709206164),(1333,1117015317564457080),(1334,222655533981702),(1335,968379483134885942),(1337,69822679752751),(1339,1148553159809441982),(1343,77380661402831324217589934),(1345,454892702778163205),(1346,7584178256),(1349,9408965508355497582782),(1350,74961370777932934717407352),(1351,69827176046639),(1354,1148552061237338300),(1355,279807395833728110513388732462),(1358,127008492937429),(1367,56631425687559),(1369,59380540940324),(1371,53332488618049),(1372,463924644199129120),(1376,59380540940356),(1380,787368252881775604444546121774),(1383,8523702366),(1388,454899300049461268),(1391,75566940623003356736667826),(1399,972895727079120967),(1402,2292182186367927534890498210152492),(1413,7969952820926124441736),(1422,122408425186410819356295234),(1423,119688342092277903713206338),(1429,9076667379610442629270),(1431,486444291670548557),(1437,9445818456959444770976),(1445,463906499438460975),(1447,17614360195764928077450771906454241284),(1452,12885819456),(1453,55531511914501),(1454,53332622876737),(1469,382843355815747604),(1473,77380476926383387733360849),(1475,7121298999747663904913),(1478,52232909922324),(1480,47834259308599),(1482,5704802357),(1484,1819512527668027438),(1485,35737685082132),(1486,46733606707253),(1487,4362256404),(1488,9003002018649834406021),(1489,6509740052),(1491,3557031958),(1492,6509994006),(1493,53330676203540),(1494,69826370822199),(1496,549493036112338997),(1497,571992890495377430),(1503,35737819324436),(1517,14430150861),(1519,1040435979809603750),(1524,712789),(1537,508962289807368260),(1539,62128917282833),(1546,62127776063527),(1556,53332622811168),(1557,262463237744553761983627837444),(1562,32038674285319895036256262),(1576,141303418191936),(1582,69822218338743175975985174),(1587,1319609671501783044),(1600,116004651442196),(1603,55531914371117),(1604,1148555358832615535),(1606,15089914069593136472110),(1612,1148544910854865062),(1613,46733808074805),(1614,69826370871355),(1617,120411020501188),(1619,1842020080779714564),(1622,53332152868917),(1623,53330676457494),(1626,1837514832556367876),(1633,56631627382820),(1637,6510272597),(1642,140752589594831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc00580430191 0x2c017837c8017 0x15340ea400b807e 0x114c03d83490036) (w 0x2c23284a30cea 0x19d466a800a805f 0x11941f2834e807f 0x5640a38508808f)) (q (w 0x17dc251867502c6 0xfc02381cd08ca 0xbc00584a30cea 0xbe109801a8017) (w 0x187c53f85350c65 0x159c3478cb4807f 0x11e28d8519004a 0x1563188a530c65))) (q (q (w 0x1b62c085531109 0x6a03cc10d0035 0x124c3e3407b830a 0x20ac5f4883a8117) (w 0x1f1c03887c8812b 0x2de2a7801a814f 0x32e00580ad0f91 0x346072800300b5)) (q (w 0x36630f865f0c5d 0x6a07cc54d0035 0x59c00d410d82d2 0x14741de8a94821f) (w 0x6a08ec26908a6 0x152400d41238332 0x4a6094801a824b 0x6c17e854d0099)))) (q (q (q (w 0x5062a0801a826b 0x13ea0a9c54d068d 0xb74185415b89ba 0x58e1b3841317b6) (w 0x40406b80db0d25 0x2ec3f5416781f6 0x6340ef805c82d3 0x3ec187803d0612)) (q (w 0x17605e82ad0202 0x1cfc3a480710e79 0x9043bb801a82db 0x5ce0c1801a82df) (w 0xc4a0bbc10f0581 0x85a0bdc7c90012 0x6a0c1c4d509b6 0x2fa419b415382a6))) (q (q (w 0x62e5f484f2830b 0x54a0acc40302b1 0x92c0834017802e 0x63e2658458820f) (w 0x5f2076c0f101d9 0x13340ad417d87aa 0x65e2ef827e82b7 0x8c20ccc1b30639)) (q (w 0x119422241a18c12 0x6ce12083c0834b 0x28a021c0090085 0x9a404340a3814a) (w 0x2960f081a2810f 0x102061c0c3097d 0x87400d40418a16 0x6fe113801a8347))))) (q (q (q (q (w 0x6a033c0670035 0x60400d406180c2 0x6e032801a8303 0xa82032c0bf01c5) (w 0xa8c13240e383b6 0x7e547801e8387 0x30407e802304b5 0x3f605f814e8183)) (q (w 0x1720a7c26b04cd 0x17605e82ad01c2 0x4c45d340e18262 0x2d4214868a839b) (w 0x75606280f4839f 0x192a0f0c14110b9 0xebc1388b1f0b1e 0x2e64169868512ea))) (q (q (w 0xdfc13841e38d16 0x78c08a8105070a 0x41615486ad018a 0x31408285c50845) (w 0x41606b80db1472 0x7520f1c235018d 0x78c07d8133020a 0x2772082c133017e)) (q (w 0xa0c14482c50bd2 0x183c03d8c5d01aa 0x2cc11c825a83ab 0x7a607c884483c7) (w 0x7be48a8aef06d9 0xa601580291195 0x360068013002d 0x3c00a801902a5)))) (q (q (q (w 0x4e252849d001f 0x1f3a00ac4c913bd 0x2b43e34017815a 0x48a00cc7df0016) (w 0x1344007404b8096 0x126c0ac406b80d6 0x7ee23285070a06 0x7ec26784c5001d)) (q (w 0xbdc09541fd834a 0x5da095c60b09be 0x1520bbc269057a 0x9a418b817700f2) (w 0x1a1202ac3530c3e 0x148c3ea420181ae 0xa3452780dc840b 0x284a06ec65f0232))) (q (q (w 0x2e743f14213801a 0x1a9c206895e842b 0x21fc08080c3007a 0x187c095812d042f) (w 0x17043e080c501e2 0x17210ecb95087a 0x3c430f812b025a 0x23410e87e30f96)) (q (w 0x4ae07c8b95087a 0x145ce87e900fd 0x12dc07d421d84de 0x852110c26f000a) (w 0x212a095c12b043a 0x2fc6404215824a 0x46401c81490912 0x5644d740398c12)))))) (q (q (q (q (q (w 0x4ac07c80388233 0x208c09f805c8073 0xe440e87df0fe6 0x4ac22f80dc8257) (w 0x1f7c15680390fbe 0x20ba01cc0f90072 0x170441640dd824a 0x372095c03900e2)) (q (w 0x10345d840dd80e2 0x32345a781cf0522 0x21ec1d882b9120e 0x2b643a280a7046a) (w 0x1dc28580c5053e 0xc6c5ca863b01ba 0x3e403888371066 0xe419180390256))) (q (q (w 0x1fcc411805c8073 0xe601c87df0262 0xa141fd81810585 0x5dc408805301e6) (w 0x17613486090482 0x2fc5ae83e1156d 0x4fc038808d0116 0x1743e5813f030e)) (q (w 0x22e2d3800d0072 0x22c01c80f90409 0x22c29187c08117 0x8c0b3408b8072) (w 0x8e13780050202 0x376137800500fd 0x1bd438984c116b9 0xe2c2ab85590906)))) (q (q (q (w 0x18ec03f8071070e 0x4ae045826f000a 0x16cc1f781c70651 0xb1c545857f0b6e) (w 0x1abc1068193058a 0xf420a4c13b1152 0x12f41ab85830792 0x102c24b84570df6)) (q (w 0x109421384070b92 0x35406d802500e6 0x3ec0b386a50e06 0x2fc0c983050202) (w 0x1c431d81490262 0x187c13780050c12 0x802039c84109be 0x3f416c86c900b2))) (q (q (w 0x22a40208c87054e 0xae413780050276 0x9466140fd8a16 0x2fc08081670046) (w 0x3f4098826f000a 0x22c095884100e6 0x20fc42b807e80e7 0x22c137800500e6)) (q (w 0x10d4430807e80e7 0x7a4006826f000a 0x1ce045803900e6 0x1f8a07ec3391805) (w 0x1cc095c7e900fe 0x1ce045826f000a 0x60407d82c30375 0x14c408828501aa))))) (q (q (q (q (w 0x904305826902ee 0xc8c3b480390262 0xc3a045c07300e2 0x173c2d682330386) (w 0x2e3423b8483015e 0xb9c27b86f70816 0x2ae42258493060a 0x29c15c87f71066)) (q (w 0x79c417850b01fa 0x1c4416832304d2 0x1c4191882d0272 0x1c441880390116) (w 0x1c4039811f00e6 0xe421a812080e7 0x3f6039808b801a 0x5b4213848900a1))) (q (q (w 0x35c3458059004a 0x404269830501b6 0x4c405f8193173e 0x184c32f8055014e) (w 0x169c03887f71066 0x1cc07e8323023e 0x6a2012c03900e2 0x10453681010046)) (q (w 0x6e418286ed1226 0x1743e38125103e 0x1d9401c861f04d2 0x208441387f31046) (w 0x943ef881d0272 0x95a011c0f90116 0x197c02a40518272 0xa040e5812280ab)))) (q (q (q (w 0x1a14020881e80bb 0xd1c05780b1074e 0x13c0738ba30042 0xbdc45f828501aa) (w 0xb9c3e3860b0482 0xe7c16780510dfe 0x1f7c09887f31046 0xb2c11d404f904e)) (q (w 0x37c2af82d90336 0x1543e340738262 0x209c027881d00e6 0x1fcc41187df0072) (w 0x94011881b1042 0x9652c802381f2 0x1fa01cc0711059 0x29c01c80711066))) (q (q (w 0x322012c005004a 0x8c01280710242 0xd6c17d82f4804b 0x198430f815514fe) (w 0x2fc01cc2e50c16 0x12a2027c0250046 0x198408e851d0342 0x84c011804f00ab)) (q (w 0x4a403c408b8046 0x15fc3ac40798c16 0x90414281751396 0x94053c60b05ca) (w 0x4940388831105e 0x96011804f0116 0x207452c8cad1035 0xe2027c0250046))))))) (q (q (q (q (q (q (w 0x13c3e38039817a 0xbf400c80250046 0x154027c023004a 0x8411640558046) (w 0x157c09989ed073e 0x207402a881b01be 0x1f441087f31046 0x1f1c00c80250046)) (q (w 0x156012802305fa 0x207a045c133073d 0x13c02a8079014e 0x8c1a980251042) (w 0x3262011c14101f2 0x8f41f6402580f6 0x2d406b8baa809f 0x15613780050d16))) (q (q (w 0x2f6c0c181630899 0x116c1a984130c12 0x29e24f800e80f3 0x8aa05ac661136d) (w 0xf6c2f684570152 0x29dc4a2850d05be 0x187c1e985f70cc2 0x2a600684130c12)) (q (w 0x1e607c80790045 0x2d2064ca391321 0x233c04640a98152 0x192205ac55b0aae) (w 0x392073c2d303b6 0x58c54640e5955e 0x116c5ed8ba114d6 0x20a4478800d0826)))) (q (q (q (w 0x4ee244849301fb 0x14340514149816e 0x42c5ed8007001e 0x1e209856f035a) (w 0xbb40db8247050d 0x135c00740a3801a 0x7e400a800e82cf 0x211c26686710802)) (q (w 0x117c24480b70292 0x5605b8149108e 0x2f40da8bbf0fad 0x4640a288b282db) (w 0x1f5c30880f104be 0x46605e82ad101a 0x21b42448149108e 0x211c22f80b7002a))) (q (q (w 0x16da00ac0b70292 0x9b40034149840e 0x116c52d84311742 0x3430885f70826) (w 0x2dc09d8846800f 0x60e52c88708277 0x61e00580ad0fad 0x4ec00a819b8fde)) (q (w 0x30540f64015816e 0x49a09dc2d303ca 0x204c4328015020a 0x3f607e81058306) (w 0xa0c2f5809d032d 0x12ac07882e305e6 0x1844099801509e2 0x3f404ec7d7108e))))) (q (q (q (q (w 0x136c05440fd908e 0x49e15c82428153 0x2f412c82b10552 0x214c2858581046a) (w 0x9bc05488711206 0x21b442e8865087a 0x6c13e40a98786 0x42c22689c302fa)) (q (w 0x1f5c308845b0616 0x127c27c84a70152 0x272054c00d0826 0x211c0548829020a) (w 0x27607c814101fa 0x2a604e80ab0fdd 0x2f448780f51051 0x2a43eb8015055a))) (q (q (w 0x66c00ac09d0fde 0x2a600688a2813b 0xbba07ac00d05d5 0x3416140fd801a) (w 0x5f60068782820b 0xc2a0c1c00d0869 0x345c34197801a 0x6a600685388343)) (q (w 0x7ca0d6c00d0a75 0x3417641b7801a 0x70e00681c88377 0xa4a0d9c00d0365) (w 0x3447f41c7801a 0x72e00685948393 0x1720b1c00d02c5 0x34094405d801a)))) (q (q (q (w 0x18e40b68828801b 0x8d404e82ad002a 0x11544a341298fae 0x5422f811901e2) (w 0x3e4094886d013a 0x20fc0da87ce802b 0x5605b8014813b 0x4cc0d581370fad)) (q (w 0x211c00a88390966 0xd6449d4119830e 0x217408c88708253 0x1fbc00a883906d2) (w 0x37c168411990da 0x128c23282ae82db 0x245425584b3108e 0x1bec18888a90e92))) (q (q (w 0x214c0af88651026 0x20e4438837d1206 0x214c09482ad002a 0x5441c88711206) (w 0x101410f83888253 0x128c23288a90e92 0x214c1d1832b108e 0xdf409482ad1206)) (q (w 0xda442e88710b02 0x46443680151072 0x21b41b4885d04c2 0x46600a883910e2) (w 0x1fbc0c38cad108d 0x16a094c0151072 0xdac3a4405b9506 0x15941df85b107e2)))))) (q (q (q (q (q (w 0x211c2bf81ff03ea 0x223c48188051706 0x187c0c3875914fe 0x2fa4455837d11e2) (w 0xb9431d886d1072 0x12240afc60b0fde 0x1f5c00a81e10a4a 0x17620c3c1190252)) (q (w 0x5563f7815f02aa 0x142c06a8443087d 0x5543eb415f8956 0x4640f085250252) (w 0x51c0fe4129802a 0x61c4ae41558cd6 0x20e409488290812 0x37c0e68129802a))) (q (q (w 0x61e00a88390fae 0x20e409485710fad 0xbdc0af41ab802a 0x329c0b0825c82bf) (w 0x123405e838d055a 0x240c42988651026 0x5441c886d059e 0x16c20dac13f09e2)) (q (w 0x159c1f582731912 0x32bc0af81b50746 0x21b400a88390c3e 0x6ac0f0890310a6) (w 0x61c4c781290232 0x2fa441440158232 0x5607c80148233 0x1b24188858d0c91)))) (q (q (q (w 0x15c02c86850d16 0x5605b80148253 0x17e651805f001d 0x11820afc3f9001d) (w 0x1840a9418782e6 0x150c42a401b8036 0x1b2403480c880c3 0xf32064c26f000a)) (q (w 0x11dc34b87370ace 0x3240b480e714e6 0x5413780050552 0x76c09d40c98382) (w 0x7140e8413b846a 0x96401380b3169e 0x9bc0028235129a 0x2ce0de8190804f))) (q (q (w 0x64610786d70df1 0x6ae05e8b7b1935 0x21a4467800b0fd1 0x6d62ad8557011a) (w 0xf72065c0cb0fc1 0x52c12e41c58796 0x10ec296414b8592 0x2cc0a541cd8a56)) (q (w 0x5a40e6414b8b02 0x73e2c085c70b96 0x74642f80791061 0x76e3e480790fb1) (w 0x7963f880790fc1 0x79e41680791091 0x7b611a8b4b08d9 0x7ce419807910d1))))) (q (q (q (q (w 0x232a0fac6190975 0x28420fcc80d0382 0x29a0d7c2ab035e 0x2b441e40a7894e) (w 0x23d430c8ac883fb 0x16c42d9820f07d2 0x1b1436f86d30652 0x8060a0821483ff)) (q (w 0x16cc34b83a90799 0x4ee2c48a730276 0x2ea406381eb1019 0x9620f5c235017a) (w 0x762102c2370552 0x81436786cd163a 0x81e05e81330116 0x32406d82b71321))) (q (q (w 0x2f406388cb101a 0x11c1f340c9846a 0x2a0c0b080770b96 0x1a12000c0030002) (w 0x15c5d381150132 0x16e4107839d025e 0x2f41d583af074a 0x23d454b84bb012e)) (q (w 0x1b1436986cf0e32 0xe05e82050d92 0x2e9c023c03d0201 0x144412d4077817a) (w 0x172c128851a812f 0x1bc2dc811b012e 0x16e2037c3f3041e 0x2040418239012e)))) (q (q (q (w 0x4bc02b81150d0a 0x11e41a0806f073a 0x191c5c6847508de 0x4001837f0c32) (w 0x1b3c38586ef0d92 0x1b4c366868d0d42 0x1a7c05e82050d8a 0x3ea000c0bd040a)) (q (w 0x32c4164003808e 0x3242c38000808f 0x452037c2070402 0x109434284990132) (w 0x145402b8081174e 0x83c2d8839d025e 0x1a5c1e380c704b6 0x191432485c70b8a))) (q (q (w 0x1b4c34f838506f6 0x1b3c36286c90e1a 0x2072000c001040a 0x2f400040578032) (w 0x80410380c900de 0x2a0c2768b1e80df 0x8d407382d30066 0x2061f881488067)) (q (w 0xe342e3869b00b5 0x34202dc22f0fd6 0x16dc51d869b0d56 0x40403b805b03be) (w 0x2040998ba91492 0xce2c4832b0066 0x2a7404e405b817a 0x16c428a842500ae)))))))) (q (q (q (q (q (q (q (w 0x20e2558047078e 0x25e2b38b2f0b61 0x80412d80830799 0x192409d8097017a) (w 0x171c2e185c50c32 0x162402d81690176 0x16e00a820100de 0x54037c14103a1)) (q (w 0x11602288488107 0x1a4a04bc04700f2 0x20a04cc10103e2 0x1e4417405b80b6) (w 0x38402d408390aa 0x1f840a187c880b7 0x2e40158326813b 0x25d403b868709ee))) (q (q (w 0x31409980650926 0x31e07c804c8057 0x133459d405b80b6 0x16e070805a8193) (w 0x34641b807910dd 0x264418a80c10205 0x115c41180d5009e 0x101c32184ab153a)) (q (w 0x8d41b2860d0b9e 0x215c046883303e6 0x156c0cf85570ab2 0x200a02dc01500b6) (w 0x2c00b40c18282 0x1f7c0a187c6802f 0x2f4099821681cf 0x109424b8c668207)))) (q (q (q (w 0x78c04d80b902ca 0x40401e80c30d4e 0x16a01ec0c501f6 0x5041ba405b8182) (w 0x5402d843d0137 0x71c081882080b7 0x3043f38017107e 0x7e40c6843d0f9e)) (q (w 0x26c02d8141017a 0xffc0af4017802a 0x9c059820680b7 0x8d42458581175a) (w 0x1b242c28080804f 0x88406b81f10d26 0x1dc10281f90202 0x1405e8ba90266))) (q (q (w 0xfc40c8407784de 0x1564174828b0906 0xe1c0ce819f0aae 0x30aa040c5a700ee) (w 0x7e406d80d703e2 0x2f45d48133040a 0x8d4245826f000a 0x142c07181ea8137)) (q (w 0x9bc002809b00c2 0xd043b5848280c3 0x21345598ac102c2 0xe1c1c085570ab2) (w 0x1342a180610aaa 0x107400a80790102 0xcc57a873680c3 0x52c10381d3014a))))) (q (q (q (q (w 0x2f4099839f1492 0x184040c08d0067 0x50a04dc0c7002e 0x26c00287db1272) (w 0x29a04dc015002e 0x2ea400380d50216 0x1e308845b0826 0x5c030809b03b6)) (q (w 0x13a404c4061802a 0x13c1d880c507e2 0x1564567882305d2 0x287c2d380270ab6) (w 0x5c03080c7046a 0x7cc03f882a804f 0x18450f8079004e 0x287c0404027802a))) (q (q (w 0x9c03080c7002e 0x13c015882a809f 0x1e40308027011a 0x1dc08f4027802a) (w 0xcc04e402b9066 0xac41987f7002a 0xe2019c027002e 0xcc41d811f0b4e)) (q (w 0x5c292802b0f92 0x39a013c0270fc2 0x12cc021817b026e 0x2fa40048023012a) (w 0x5400b8027087a 0xae0c5808c804f 0x6bc18482a503d9 0x1405a82cd1766)))) (q (q (q (w 0x1c002403384de 0x9c055802b01c2 0x287c0704007802a 0x2ac01580070073) (w 0xca003c027002a 0xce09f897b03e2 0x5400487f701c1 0xac00380270072)) (q (w 0x9c00b80150066 0xe60c588328067 0x252027c01501c2 0x1fdc02740618046) (w 0x1c01980610012 0x2e9a003c027002a 0xde4651805b0606 0x3a400d81530696))) (q (q (w 0x58c46d844f01aa 0x445ed845b02b6 0xa405c8b4e804f 0x8d411081ab0222) (w 0x31410286c910f6 0x31411a81f90916 0x1922014c02700ae 0x229461a80bb038a)) (q (w 0x7044e6803d1396 0x2e412c848f092e 0x814353823903c6 0x4040618003174e) (w 0x1f2a019c015018a 0x1102016c7c1005a 0x16040a581ff074a 0x3243f1403d818a)))))) (q (q (q (q (q (w 0xb4026814318a2 0xf241d2871c805b 0x74c39b85c30c32 0x52c01e80a502d2) (w 0x1cda01ec015018a 0x272c000851503ba 0x52c0e78979007a 0x6ac097802d0b02)) (q (w 0xa421e8033025a 0x9c02b80c5040a 0x6d44204001802a 0x18ec21e80010053) (w 0x1c400480188003 0xb61ec80470033 0x9c0008b9500ad 0x792000c015005a))) (q (q (w 0x10f40008027812e 0x3da000c015005a 0x1a34320812901ca 0x294188801f039a) (w 0x171c2e58239039e 0x2e6c10287fd0612 0xab409880ab031a 0x10f400a80b5017a)) (q (w 0x7e00b80070002 0x5401c80e10001 0x7e00b8007003e 0x1fec3fb80110fe5) (w 0xb600a8185172a 0x20aa00fc007003e 0xce03c88490022 0x6242ee8569007d)))) (q (q (q (w 0x56427f818f0492 0x23840ab865f03ae 0x9e4232883b01b2 0x1841ec80090bee) (w 0x382019c0150066 0x545f481f3005a 0x149400082fd0066 0x600b8007003e)) (q (w 0x11940fd81a500d5 0x5626e8166800f 0x13d200bc0231055 0x1a00fc4b10212) (w 0x50441f4007828e 0x12042238152805b 0x29c1a5819709ba 0x116c52d8437093e))) (q (q (w 0x20c2019c5f70826 0x3e43ea40398282 0x2454221836c807b 0x11e00981a6807f) (w 0x7ba019cbdb0065 0x160416683cf01aa 0x9140668254809f 0x2d403f405b8002)) (q (w 0x1de000824c80d7 0x992040c00104a9 0x413140958002 0x26600080cc812f) (w 0x91204dc001019d 0x4134409d8002 0x2ae000826a814b 0x114a059c0010481))))) (q (q (q (q (w 0x416040b98002 0x2f600080f48177 0x412018c0010061 0x40fb40c18002) (w 0x31600084488187 0x144a064c00109f9 0x428b40cd8002 0x3660008182819f)) (q (w 0xfea070c0010a39 0x429140e38002 0x39e000852881cb 0x6b2074c0010351) (w 0x40ca40f58002 0x40e000819881ef 0x93a082c0010365 0x404341098002))) (q (q (w 0x42e000853c810f 0x27a088c0010661 0x408e409f8002 0x436000810c822b) (w 0x5da087c001021d 0x40a7411b8002 0x47e000816e823b 0x1092000c0010019)) (q (w 0x11c3a1400d89de 0xc3406a820d08aa 0x208405f813101f6 0x11e22f82cd009e) (w 0x1c6434182db0675 0xf2c1e684bb0e22 0x170c2e286190a56 0x1914522891501b6)))) (q (q (q (w 0xdf2027c5811112 0x5c4144129816e 0x4b60f38846802f 0x4c02c81a70e95) (w 0xa5408084550d16 0x4c406a80d701b6 0x7cc01380bf173e 0x20e4011883a8027)) (q (w 0x1860308128804f 0x12cc10c80510435 0x116c46d81528253 0x26400a813b81ce) (w 0x40200ac03317b6 0x1b440b8821100b2 0x1b2434480db1472 0x2d40de82a70476))) (q (q (w 0xb34490830914e6 0x1400a87c70067 0xcc3e44059827e 0x2d64002813f00b2) (w 0x50e00a881c80b3 0x16602c8147905a 0x2ac07b80e302a5 0x26404d81528293)) (q (w 0x30c08d80a28133 0x202051c61101e2 0x52e055809b021a 0x5220a7c0a300b1) (w 0xa0c0c081730182 0x526059811b0376 0x3b640d814b01da 0x16602c80b3029e))))))) (q (q (q (q (q (q (w 0x5441182090f8d 0x1f244198208829f 0x1f820a3c147029e 0x51e0a387df002a) (w 0x1b4410414f838e 0xa24162817500f6 0x18440a780f1050e 0x3b40a380b300b2)) (q (w 0x80a02cc1470166 0x13dc18684b50d22 0x4e407782a716ba 0x214416689290926) (w 0x16405a800501f2 0xf60f4803d024a 0x1403580650f99 0x32035c125016a))) (q (q (w 0xa9c3458069067e 0xc2441e80bf052a 0x5fc06d8125059a 0x4c416681930416) (w 0x1f2c1668a45000a 0x1ac3e582cd009e 0x1402c80b5007a 0x3409587c0801b)) (q (w 0x360518059000a 0x20bc41980651059 0x360928059001a 0xf60d1810f0245) (w 0x16605c81bf1309 0x2c2a032c10d012d 0x135c27a800f07c6 0x72409d84ab09ba)))) (q (q (q (w 0x6e22d80e70036 0x142c49d8ab90141 0x54c04d806480d3 0x38c4da8b2a80cb) (w 0x2cc30880cd0236 0x1a401b406b8172 0x208c40f803b006f 0x1b609288270fe6)) (q (w 0x28e43478b1f03b1 0x2bc00180fb01ae 0x4cc00e810d012e 0xc01b401d8116) (w 0x54c04e8095015e 0x209c045806d003a 0x1ac3e38133013e 0x207c41187f30172))) (q (q (w 0x49400680a5002a 0x7607b80648007 0x1fa001c0030285 0x4941378005109a) (w 0x19142748112806f 0x215c5678a851396 0xdc06e855b0aae 0x340a080f900fa)) (q (w 0x1aa403b40378006 0x164054810f0aea 0x19605c80a50ce6 0x18c035c1410f9d) (w 0x2fc4bf81330b92 0x44400280650faa 0x340018037011a 0x3ec0978440806f))))) (q (q (q (q (w 0x272c09382750792 0xcd402782b9175a 0xbf4016850b0b02 0x211442087fb107a) (w 0xc05f812500ca 0x1f2a001c00d006e 0x3401b80030222 0x22c03480388007)) (q (w 0x7441b803b0266 0x20cc3fb80b900ca 0x34001882f105a 0x1fc40d402d824a) (w 0x20b441987f7005a 0x61c00e402d8006 0x68439f40378172 0x34c2498107180e))) (q (q (w 0x38c0db8059106e 0x29405c80cd0236 0x1f2405980371036 0x34001882d005a) (w 0x10f44bd81508007 0x25ec3f7400d97d2 0xfd2006c003001a 0x13d40288129134a)) (q (w 0x4fc00f81b91852 0x10f400483bb0fbe 0x4940c28be90966 0xb60ea8374803f) (w 0x10f4015817b003e 0x30400e401f8966 0xdf2015c18102e6 0x24c001843d0292)))) (q (q (q (w 0x10f41be80b30296 0x2f7a01bc7d70006 0xda028c85d0376 0x2dc001800d003e) (w 0xde00487ee803f 0x7a02cc17b0fad 0xee4429401f826a 0x4dc0164063824a)) (q (w 0x1442598136805b 0x7c004802b0236 0x10f400680590166 0x10f401640518006) (w 0x1640288829005b 0x12cc21e8be9001a 0x3605b801f0006 0x146004816d03c1))) (q (q (w 0x14402c802b08c1 0xc21e80b9003a 0x3605b800d003e 0x12cc021802d02f5) (w 0xc5f488b5087a 0x237a006c00d003e 0xe0068003068a 0x2b7a006c1310065)) (q (w 0x3ac08b80e900f6 0x46c07181530836 0x2940598611023e 0x4402b401f824a) (w 0x29bc061402d89c6 0x1f04308801f0182 0x14604c817c8067 0x3e4026880f0019)))))) (q (q (q (q (q (w 0x3405187d4801b 0x522006c0f9106e 0x32026c14b0126 0x3605b80f9095a) (w 0x340088141008d 0x4943e680118006 0xd5c2668088808f 0x4f422f800d1276)) (q (w 0x11c008806b0006 0xcd464e81cc8023 0x342c0850b0372 0x460518010808f) (w 0x1d40988969011d 0x1660a2840500a2 0x16440d804f0071 0x138c357873f00ce))) (q (q (w 0x20cc3fb800d0006 0x49a01cc2cd0022 0xe43e4404f878a 0x262c04a40398022) (w 0xb1406a83090546 0x183c03d8bdf0512 0x20bc05280471062 0x2cc13780111066)) (q (w 0x4609280390262 0x1f940fe800b0f99 0x7d201cc12509c6 0x138c48a86450796) (w 0x16600685810006 0x83c01681790109 0x16da016c6c50da6 0x1604065802d009e)))) (q (q (q (w 0xcd428582b91276 0xc0088039001a 0x1b34381805904ea 0xcd428582b9175a) (w 0x24ec31d84e30052 0xc00880391396 0x1f02014c00d0b02 0x14014802d8206)) (q (w 0x2312014c0030022 0xc014800b0022 0x2e0018011005a 0x408280310079) (w 0x169c08480f30066 0x6308826f001a 0x2312014c9d10019 0x40ba8029015a))) (q (q (w 0xc06580390016 0xb3401f40018022 0x342c08001079e 0x2e00080030032) (w 0x18c0c58131008d 0x421e800b0c26 0x2e00080030032 0x6ea008c0430001)) (q (w 0xc241518077021e 0x645ef8131058a 0x2cc00180a500f6 0x2c1ba801102f6) (w 0x11cc005c001087a 0x5c407d4011824a 0x44002850b0572 0x3409880df10ca))))) (q (q (q (q (w 0x43eb80510076 0x217404880030016 0x147c3eb81310282 0x2006c00b0006) (w 0x2dc006800b0232 0x66c28f8056801b 0x400184e317d2 0x132001c00d0016)) (q (w 0x2fa441480030166 0x605b80010016 0x20c07c807310a1 0x1442688530f9a) (w 0x3d2001c001024a 0x72c053800f09b2 0x2e124865d019e 0x120c08085a902d5))) (q (q (w 0x1bdc536868b09ee 0xb9c14a80d7091a 0x6e40f982d9073e 0x142c09f8ab90082) (w 0xf6441d800b01a2 0x140ed8001002a 0x1194085400d8002 0x20ec00684d30946)) (q (w 0x240008125002a 0x1fc096400d8006 0x443487d9000a 0x3e4009886e801f) (w 0x184002800f09c6 0x8c3ec801717d2 0x20e2006c001001a 0x400688710192)))) (q (q (q (w 0x36c5ad8054801f 0x2fc2498295173e 0x4fc00b87d710ca 0x21b42928121025a) (w 0x21c4001800f01b2 0xe000800d1072 0x10f41be800b10e1 0x29b44f6400b8002)) (q (w 0x142af813f052a 0x1f5c00584ad10ca 0x2522007c003001a 0x211c25184650386) (w 0xdf4438800b001e 0x4940068003087a 0x2fa400b40038002 0x54c30f89a28017))) (q (q (w 0x182c07e8284801b 0x2cc41d811b0056 0xc0e380090002 0x182c055800c801f) (w 0xc240c08a02801b 0x2cc00f82a30182 0x1c441d86110262 0xc00780170046)) (q (w 0x17405d400f8002 0xa1402480fd021e 0x52c00681730512 0x3630580b30156) (w 0x21c400680e5004d 0x3c292850d0006 0x2a008c1250002 0xc0078871001a))))))))) (q (q (q (q (w 0x400885250a1a 0x40378003824a 0x17341978b908017 0x2c40d887f504f6) (w 0x2e7c07f83010042 0x1ac00280df0262 0x782002c00b0006 0x8a002c0050006)) (q (w 0x4286885f001a 0xa8c04b400b824a 0x3ec184810d015e 0x354098883b064a) (w 0xa8c08e400d8002 0xc2400b8035015e 0x4c4006807101f6 0x265c5ef82c501aa))) (q (q (w 0xc00580b300f6 0x262006c001000a 0x1dc040805d0092 0x8c02980ab021e) (w 0x1ec4cb8bdf001a 0x1405980030016 0x9442e400b8002 0x14059800b10e2)) (q (w 0xe05b80010006 0x2ac02d801b02b9 0x5c00080350266 0x1fa002c00110e2) (w 0x440b87d910d2 0xc3f88045000a 0xb8402540058002 0x54c05e8173005e)))) (q (q (q (w 0x2ac0a580bb00b6 0xc3f88017006a 0x2e00080050166 0x140388111004d) (w 0x1fc4438800b083a 0x31a002c0010006 0xdc3f0400b8006 0x1403c80170006)) (q (w 0x17c39f400d8002 0x1224216814d180e 0x21c08a80e1003a 0x1403c85a70172) (w 0x340058017024a 0x400b80090002 0x26c406289548013 0x1fbc00288ab0172))) (q (q (w 0x2400081250006 0x400b800b0b4e 0x241a281e68013 0x5c00681550002) (w 0x5a005c001000a 0x24423866b000e 0x2c00280030fde 0x29643f740018002)) (q (w 0xc000841d0046 0x332c41c4007800a 0x10740118847000e 0x8c0cd80050002) (w 0xc0028001083a 0x16e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h14 h20 h28 h44 h58 h59 h64 h76 h79 h92 h100 h116 h126 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1182,Z2051,(R u121 Z3026 121)⟩,⟨Z365,Z1384,(R u101 Z2317 101),Z3318⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1609,Z2483,Z3666⟩,⟨Z967,(R u37 Z1876 37),Z2811,Z4012⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u65 Z437 65),Z1496,Z2366,Z3378⟩,⟨(R u79 Z756 79),(R Z1657 u92 92),(R u116 Z2580 116),Z3823⟩,⟨(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),Z2852,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1265 121),Z2185,Z3231⟩,⟨(R u12 Z473 12),(R u126 Z1544 126),(R Z2408 u15 15),Z3505⟩,⟨Z797,(R Z1734 u36 36),(R u116 (R u100 Z2683 100) 116),Z3909⟩,⟨(R u21 Z1081 21),Z1957,(R u116 Z2903 116),Z4050⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4154,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1331,Z2255,(R u126 Z3294 126)⟩,⟨Z528,Z1584,(R u79 Z2428 79),Z3610⟩,⟨Z903,(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨(R u21 Z1133 21),Z2009,(R u121 Z2939 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1196,(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨Z373,(R Z1391 u92 92),Z2329,Z3323⟩,⟨(R u79 Z660 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487,Z3690⟩,⟨Z980,(R u37 Z1882 37),Z2815,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4121,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2150,(R u126 Z3188 126)⟩,⟨(R u65 Z446 65),(R u14 Z1506 14),(R Z2377 u78 78),Z3428⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1672 1) 37),Z2613,Z3870⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),Z2862,Z4036⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z478 14),Z1557,Z2413,Z3521⟩,⟨Z823,(R u100 Z1752 100),(R u116 (R u100 Z2689 100) 116),Z3915⟩,⟨(R u85 Z1103 85),(R u37 Z1961 37),(R u57 Z2926 57),Z4055⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,(R Z1338 u92 92),(R u100 Z2263 100),Z3299⟩,⟨(R u79 Z551 79),Z1588,Z2444,Z3632⟩,⟨Z923,(R u100 Z1801 100),Z2766,Z3998⟩,⟨(R u21 Z1143 21),Z2021,(R u121 Z2943 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1205 u20 20),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨Z405,(R u21 Z1456 21),Z2340,Z3328⟩,⟨(R u14 Z687 14),Z1634,Z2548,Z3752⟩,⟨Z985,(R u101 Z1890 101),Z2837,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1232,Z2164,(R u126 Z3206 126)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1517 14),Z2387,Z3488⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3900 u20 20)⟩,⟨(R u85 Z1068 85),(R u37 Z1913 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4041⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,Z2219,Z3259⟩,⟨(R (R Z506 u76 76) u78 78),Z1566,(R u79 Z2417 79),Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,(R u116 Z2695 116),Z3983⟩,⟨(R u85 Z1108 85),(R Z1983 u167 167),(R u121 Z2930 121),Z4059⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4166,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1352,(R u37 Z2281 37),(R u126 Z3304 126)⟩,⟨(R u79 Z557 79),(R u79 Z1595 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩,⟨Z930,(R u116 (R u100 Z1850 100) 116),(R u126 Z2790 126),Z4002⟩,⟨(R u85 Z1157 85),Z2031,(R u121 Z2975 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1216,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),(R Z2350 u62 62),Z3357⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1653 u92 92),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3757⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),Z2841,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),Z2168,(R u126 Z3210 126)⟩,⟨Z469,(R u126 Z1533 126),Z2399,Z3496⟩,⟨(R u14 Z793 14),Z1729,(R u116 Z2677 116),Z3904⟩,⟨Z1076,(R u101 Z1936 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4045⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4149,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2250,Z3263⟩,⟨(R u12 Z516 12),(R Z1579 u15 15),(R u79 Z2424 79),Z3559⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R u37 (R u21 Z2719 21) 37),Z3987⟩,⟨(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2934 121),Z4064⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3309⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u79 Z1599 79),Z2465,Z3651⟩,⟨Z954,(R u100 Z1866 100),(R u126 Z2797 126),Z4007⟩,⟨(R u85 Z1168 85),(R u100 Z2044 100),(R u126 (R u121 Z2979 121) 126),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4089,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1190,(R u100 Z2054 100),(R u121 Z3028 121)⟩,⟨Z366,(R Z1388 u92 92),(R u101 Z2320 101),Z3319⟩,⟨Z618,Z1614,Z2484,Z3668⟩,⟨Z970,(R u37 Z1878 37),Z2812,Z4015⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1223,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u65 Z440 65),Z1500,(R u126 Z2367 126),Z3380⟩,⟨(R u79 Z757 79),(R Z1658 u92 92),Z2592,Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,Z2854,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z474 12),(R Z1547 u78 78),Z2409,Z3506⟩,⟨(R u79 Z811 79),(R Z1735 u36 36),(R u116 (R u100 Z2685 100) 116),Z3911⟩,⟨(R u21 Z1082 21),Z1958,(R u57 Z2923 57),Z4051⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4155,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1335 u92 92),(R u100 Z2257 100),Z3296⟩,⟨Z532,(R u79 Z1585 79),Z2435,Z3611⟩,⟨(R Z904 u20 20),(R u100 Z1798 100),(R u101 (R u85 Z2746 85) 101),Z3992⟩,⟨(R u21 Z1140 21),Z2011,(R u121 Z2940 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1197,(R u57 Z2070 57),(R u121 Z3038 121)⟩,⟨Z402,(R Z1392 u92 92),Z2330,Z3325⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1630 u64 64) u160 160),(R u57 Z2490 57),Z3696⟩,⟨Z981,(R u37 Z1885 37),Z2823,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1228,Z2152,(R u126 Z3199 126)⟩,⟨(R u65 Z449 65),Z1511,Z2382,Z3430⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3872⟩,⟨(R u85 Z1064 85),(R u37 Z1910 37),Z2863,Z4037⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨Z479,Z1558,Z2414,Z3522⟩,⟨Z830,(R u100 Z1753 100),(R u116 (R u100 Z2690 100) 116),Z3917⟩,⟨(R u85 Z1104 85),(R u37 Z1969 37),(R u57 Z2927 57),Z4056⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4161,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1339,(R u100 Z2266 100),Z3300⟩,⟨Z554,(R u79 Z1589 79),Z2450,Z3635⟩,⟨Z924,Z1810,Z2769,Z3999⟩,⟨(R u21 Z1144 21),Z2025,(R u121 Z2944 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1213,(R u121 Z2093 121),Z3052⟩,⟨Z406,(R u21 Z1458 21),(R u14 Z2342 14),Z3351⟩,⟨(R (R u14 Z692 14) u142 142),Z1635,Z2551,Z3753⟩,⟨(R u116 Z1019 116),(R u101 Z1891 101),Z2838,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2165,(R u126 Z3207 126)⟩,⟨(R u12 Z462 12),(R Z1522 u62 62),Z2388,Z3491⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 (R u65 Z1703 65) 101),(R u116 Z2626 116),Z3901⟩,⟨(R u85 Z1069 85),(R u101 Z1932 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,Z1296,Z2220,Z3260⟩,⟨(R (R Z507 u76 76) u78 78),Z1571,(R u79 Z2418 79),Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2700,Z3984⟩,⟨(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2931 121),Z4060⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1355,(R u37 Z2284 37),(R u126 Z3305 126)⟩,⟨Z558,(R u79 Z1596 79),(R (R Z2459 u64 64) u176 176),Z3644⟩,⟨Z932,(R u116 (R u100 Z1852 100) 116),(R u126 Z2793 126),Z4003⟩,⟨(R u85 Z1158 85),(R Z2033 u36 36),(R u121 Z2976 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1217,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R u1 Z421 1),(R u85 Z1478 85),Z2356,Z3359⟩,⟨(R (R u14 Z696 14) u142 142),(R Z1654 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3810⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),Z2849,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R u57 Z1248 57),Z2169,Z3211⟩,⟨(R u14 (R u12 Z470 12) 14),Z1537,(R Z2404 u15 15),Z3500⟩,⟨(R u12 Z794 12),Z1730,(R u116 (R u100 Z2679 100) 116),Z3905⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),(R u116 Z2886 116),Z4046⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4150,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2251 100),(R u126 Z3291 126)⟩,⟨(R u12 Z520 12),Z1580,Z2425,Z3560⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,(R u37 (R u21 Z2720 21) 37),Z3988⟩,⟨Z1129,(R u101 Z1996 101),(R u121 Z2935 121),Z4065⟩⟩,⟨⟨Z336,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3310⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1601,Z2474,Z3661⟩,⟨Z956,(R u37 Z1873 37),(R u126 Z2799 126),Z4008⟩,⟨(R u85 Z1169 85),Z2045,(R u121 Z2980 121),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4090,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1191,(R u100 Z2055 100),(R u121 Z3029 121)⟩,⟨Z370,(R Z1389 u92 92),(R u101 Z2322 101),Z3321⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1627 u28 28) u160 160),Z2485,Z3670⟩,⟨Z971,(R u37 Z1879 37),Z2813,Z4016⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u65 Z441 65),Z1501,(R u126 Z2369 126),Z3388⟩,⟨(R u79 Z772 79),Z1659,Z2594,Z3866⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),Z2855,Z4034⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z475 12),Z1553,Z2411,Z3517⟩,⟨(R u79 Z812 79),(R u100 Z1749 100),(R u116 Z2686 116),Z3913⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),(R u57 Z2924 57),Z4052⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4156,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1336 u92 92),(R u100 Z2260 100),Z3297⟩,⟨(R Z538 u15 15),Z1586,Z2437,Z3612⟩,⟨(R Z906 u20 20),(R u100 Z1799 100),Z2753,Z3996⟩,⟨(R u21 Z1141 21),Z2019,(R u121 Z2941 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1202,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨Z403,Z1393,(R u14 Z2333 14),Z3326⟩,⟨(R u14 Z681 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2537,Z3749⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),Z2824,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1230,Z2156,(R u126 Z3200 126)⟩,⟨(R u65 Z450 65),(R u14 Z1512 14),Z2383,Z3445⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3898⟩,⟨(R u85 Z1065 85),(R u37 Z1911 37),Z2869,Z4039⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1282,Z2217,Z3245⟩,⟨Z495,Z1560,(R u79 Z2415 79),Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1754 100),(R u116 (R u100 Z2692 100) 116),(R Z3981 u20 20)⟩,⟨(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z2928 57),Z4057⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4162,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1340 u92 92),(R Z2272 u76 76),(R u126 Z3302 126)⟩,⟨(R u79 Z555 79),(R u79 Z1591 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z927,Z1811,(R Z2777 u62 62),Z4000⟩,⟨(R Z1154 u151 151),Z2026,(R u121 Z2945 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1214,(R u121 Z2096 121),(R Z3101 u92 92)⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),(R u14 Z2344 14),Z3352⟩,⟨(R (R u14 Z693 14) u142 142),Z1641,Z2560,Z3755⟩,⟨(R u116 Z1022 116),(R u101 Z1892 101),Z2839,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1239 57),Z2166,(R u126 Z3208 126)⟩,⟨(R u12 Z463 12),Z1527,Z2390,Z3493⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1704 65) 101),Z2646,Z3902⟩,⟨(R u85 Z1073 85),(R u101 Z1933 101),(R (R Z2882 u52 52) u184 184),Z4043⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,Z1305,Z2221,Z3261⟩,⟨Z512,(R Z1574 u15 15),Z2420,Z3547⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,(R u37 (R u21 Z2710 21) 37),Z3985⟩,⟨(R u85 Z1110 85),(R u101 Z1986 101),(R u121 Z2932 121),Z4061⟩⟩,⟨⟨(R u79 Z331 79),Z1358,(R u37 Z2287 37),(R u126 Z3306 126)⟩,⟨(R u12 Z566 12),Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z936,(R u116 (R u100 Z1860 100) 116),(R u126 Z2794 126),Z4004⟩,⟨(R u85 Z1159 85),(R Z2034 u36 36),(R u126 (R u121 Z2977 121) 126),Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,Z1219,Z2117,(R Z3129 u62 62)⟩,⟨(R Z429 u137 137),(R u85 Z1481 85),(R u126 Z2358 126),Z3372⟩,⟨(R (R u14 Z697 14) u142 142),(R Z1655 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨(R u21 Z1048 21),(R u101 Z1898 101),Z2850,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1251 57),Z2170,Z3226⟩,⟨(R u14 (R u12 Z471 12) 14),(R u126 Z1539 126),(R Z2405 u15 15),Z3501⟩,⟨(R u12 Z795 12),Z1731,(R u116 Z2680 116),Z3907⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),Z2889,Z4047⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2252,(R u126 Z3292 126)⟩,⟨(R u12 Z521 12),(R u79 Z1582 79),(R u79 Z2426 79),Z3602⟩,⟨Z883,(R Z1787 u36 36),(R u101 (R u85 Z2736 85) 101),Z3989⟩,⟨(R u21 Z1130 21),(R u101 Z1998 101),(R u121 Z2937 121),Z4066⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3315⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1606,Z2475,Z3663⟩,⟨(R Z957 u20 20),(R u37 Z1874 37),Z2802,Z4009⟩,⟨(R u85 Z1170 85),(R u100 Z2048 100),(R u121 Z2981 121),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1192,Z2064,(R u121 Z3036 121)⟩,⟨Z372,(R Z1390 u92 92),Z2325,Z3322⟩,⟨(R u79 Z656 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2486,Z3689⟩,⟨Z972,(R u37 Z1880 37),Z2814,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),(R u14 Z1503 14),(R u126 Z2372 126),Z3427⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1666 1) 37),Z2610,Z3868⟩,⟨(R u85 Z1061 85),(R u37 Z1907 37),Z2859,Z4035⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1274 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z476 14),Z1554,(R u79 Z2412 79),Z3519⟩,⟨(R u79 Z813 79),(R u100 Z1751 100),(R u116 (R u100 Z2687 100) 116),Z3914⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),(R u57 Z2925 57),Z4054⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4157,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1337 u92 92),Z2261,Z3298⟩,⟨(R u79 Z550 79),(R u79 Z1587 79),Z2439,Z3613⟩,⟨Z920,(R u100 Z1800 100),Z2765,Z3997⟩,⟨(R u21 Z1142 21),Z2020,(R u121 Z2942 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u20 20),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨Z404,(R u21 Z1449 21),(R u14 Z2336 14),Z3327⟩,⟨(R u14 Z683 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2541,Z3750⟩,⟨Z983,(R u101 Z1889 101),Z2826,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1231,Z2161,(R u126 Z3205 126)⟩,⟨Z459,(R u14 Z1514 14),Z2385,Z3447⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3899⟩,⟨(R u85 Z1066 85),(R u37 Z1912 37),Z2875,Z4040⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2218,Z3258⟩,⟨Z505,Z1562,Z2416,Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,(R u116 (R u100 Z2693 100) 116),(R Z3982 u20 20)⟩,⟨(R u85 Z1107 85),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4058⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4164,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,(R u37 Z2278 37),(R u126 Z3303 126)⟩,⟨(R u79 Z556 79),Z1592,(R (R Z2457 u44 44) u176 176),Z3641⟩,⟨Z929,Z1817,(R Z2778 u62 62),Z4001⟩,⟨(R u85 Z1156 85),Z2027,(R u126 (R u121 Z2973 121) 126),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1215,(R u121 Z2100 121),Z3105⟩,⟨(R u1 Z414 1),(R u21 Z1462 21),(R u14 Z2347 14),Z3353⟩,⟨(R (R u14 Z694 14) u142 142),Z1647,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩,⟨(R u116 Z1028 116),(R u101 Z1894 101),Z2840,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),Z2167,(R u126 Z3209 126)⟩,⟨(R u14 Z465 14),(R u126 Z1530 126),Z2394,Z3495⟩,⟨(R u14 Z792 14),Z1712,(R u116 (R u100 Z2676 100) 116),Z3903⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4044⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4148,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2222,Z3262⟩,⟨(R u12 Z515 12),(R Z1577 u15 15),(R u79 Z2421 79),Z3551⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2933 121),Z4062⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3307⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u79 Z1598 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨Z953,(R u116 (R u100 Z1861 100) 116),(R u126 Z2796 126),Z4006⟩,⟨(R u85 Z1166 85),(R u100 Z2042 100),(R u126 (R u121 Z2978 121) 126),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1221,Z2135,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),(R u126 Z2361 126),Z3375⟩,⟨(R u79 Z751 79),Z1656,(R u116 Z2579 116),Z3817⟩,⟨(R u21 Z1052 21),(R u101 Z1901 101),Z2851,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1256,Z2181,Z3227⟩,⟨(R u14 (R u12 Z472 12) 14),(R u126 Z1541 126),(R Z2406 u15 15),Z3503⟩,⟨(R u12 Z796 12),Z1732,(R u116 (R u100 Z2681 100) 116),Z3908⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),(R u116 Z2896 116),Z4049⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4153,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1322,(R u100 Z2254 100),(R u126 Z3293 126)⟩,⟨(R u12 Z522 12),Z1583,(R u79 Z2427 79),Z3608⟩,⟨Z901,(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2938 121),Z4068⟩⟩,⟨⟨Z353,Z1381,(R u101 Z2316 101),Z3317⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1608,Z2482,Z3665⟩,⟨(R Z959 u20 20),(R u37 Z1875 37),Z2806,Z4010⟩,⟨(R u85 Z1171 85),(R u100 Z2050 100),(R u121 Z2982 121),Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
