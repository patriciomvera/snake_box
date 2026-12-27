import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s2753601 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885426211) (lf 286725) (lf 286725)) (lf 101716705222823) (lf 118761216065672) (lf 1621353597059760168)) (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 15101206735) (lf 2007219)) (node (lf 116558232961156) (lf 8254890043) (lf 6376087579) (lf 17249067261)) (node (lf 811043) (lf 106115557171361) (lf 1843297) (lf 3260743))) (node (node (node (lf 872488965) (lf 876579) (lf 872488965) (lf 872488965)) (lf 483375) (lf 1695939) (lf 15906676941)) (node (node (lf 927837190414786694) (lf 125358553464916) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686313) (lf 6107619411) (lf 16443547829)) (node (lf 2214780937) (lf 35738221977645) (lf 53332555767885) (lf 3260675)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 9445746397716005191840) (lf 3162463))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 14832771277) (lf 16040911055)) (node (node (lf 3422724115) (lf 15772418144) (lf 3422724115) (lf 3422724115)) (lf 12148170899) (lf 121510599237781) (lf 17114816699)) (node (lf 4093812749) (lf 139100905971885) (lf 139103053717709) (lf 3178789)) (node (lf 56628003282983) (lf 125908377182341) (lf 486444291670442020) (lf 3162479))) (node (node (node (lf 11208351879) (lf 139650057355316) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 4058707078566841466894) (lf 140753462198448)) (node (node (lf 3556941843) (lf 139654889193596) (lf 3556941843) (lf 3556941843)) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 9335178535360133824700)) (node (lf 794657) (lf 17114325179) (lf 123710025195735) (lf 3309873)) (node (lf 22542605918217) (lf 127008023044231) (lf 4058752127208773959718) (lf 105562780467216)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222793) (lf 745549) (lf 876643)) (node (node (lf 5167521805) (lf 15435874371) (lf 5167521805) (lf 5167521805)) (lf 35737416605737) (lf 1712333) (lf 2023603)) (node (lf 188435) (lf 12685107355) (lf 16846135515) (lf 17249067201)) (node (lf 1859747) (lf 141300197630113) (lf 53332622934096) (lf 3195211))) (node (node (node (lf 1409392645) (lf 16912449571) (lf 1409392645) (lf 1409392645)) (lf 1433773) (lf 1925339) (lf 15906480301)) (node (node (lf 1771031555610981269512) (lf 138552693194836) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751733905) (lf 14698586323) (lf 16577781975)) (node (lf 2147647496) (lf 68723839311917) (lf 6510321741) (lf 3178761)) (node (lf 99517145063557) (lf 1613893) (lf 1859683) (lf 3293535))) (node (node (node (lf 1543577607) (lf 139649252048936) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 13758931085) (lf 16040714415)) (node (node (lf 3025491222364862709779) (lf 15301697636) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988906012708) (lf 9003002018649834406036) (lf 68727664902236)) (node (lf 414364153214615564) (lf 69823350956091) (lf 1135028616763703500) (lf 3211559)) (node (lf 3154436103) (lf 47834057990151) (lf 1062975421309026468) (lf 3309935))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 14966972615) (lf 140753327751344)) (node (lf 434197) (lf 4228177943) (lf 9076798002144061472918) (lf 69827243532351)) (node (lf 4362346513) (lf 35738356260897) (lf 140202833862871) (lf 3244351)) (node (lf 26940786647049) (lf 13356277897) (lf 135805726941383) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 828755251310133384) (lf 876623) (lf 1925347)) (node (node (lf 1216014781417381894) (lf 1597547) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 11215841098488869093392) (lf 1843409) (lf 1859795)) (node (lf 712727) (lf 9224227824150620029082) (lf 16846119067) (lf 141304224555201)) (node (lf 55528357437477) (lf 9445602264933595480224) (lf 53332488618016) (lf 3342667))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 14698569875) (lf 8389615675)) (node (lf 12550627475) (lf 8389107765) (lf 8389369941) (lf 3195149)) (node (lf 125906229502117) (lf 11953940561512599404548) (lf 8634112179769926238370) (lf 3211625))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 5436465223) (lf 17248936173)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 1761367) (lf 68726725247036)) (node (lf 12819112087) (lf 8523341883) (lf 53332690001999) (lf 3195179)) (node (lf 96218610196615) (lf 14430101703) (lf 1892455) (lf 3195259))) (node (node (node (lf 2751537159) (lf 12885778496) (lf 2751537159) (lf 2751537159)) (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 811091)) (node (lf 5704687637) (lf 4161060886) (lf 15101272279) (lf 69827176415294)) (node (lf 12953329809) (lf 292768064666468384) (lf 17114603743) (lf 3178821)) (node (lf 216195324652584968) (lf 14564335813) (lf 1071983720075411622) (lf 9664552976)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 368675) (lf 1695949) (lf 68726792429613)) (node (node (lf 13892722831) (lf 17046683715) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 1728595) (lf 16980549861)) (node (lf 14429642887) (lf 68723839311931) (lf 68725987057755) (lf 3187075)) (node (lf 55528894341157) (lf 565315) (lf 141302345474209) (lf 3260753))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 7315497029) (lf 13503584176538450182222)) (node (node (lf 7674638256168252850312) (lf 139652339056726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 50583239802900) (lf 17114833147)) (node (lf 4093911067) (lf 139100906021045) (lf 139103053766869) (lf 3211535)) (node (lf 8412526037914533249156) (lf 14295801989) (lf 59930162274341) (lf 3195245))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 7449731143) (lf 17248919761)) (node (node (lf 1220629) (lf 16912449643) (lf 1220629) (lf 1220629)) (lf 6936804533563976614036) (lf 51682885648406) (lf 9445872513900345131228)) (node (lf 999903581216882830) (lf 140200686117051) (lf 69825364418639) (lf 3326251)) (node (lf 783718705347707014) (lf 14430036103) (lf 56631493189671) (lf 9663963152))) (node (node (node (lf 9740061023700435124228) (lf 14227767363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 1513254010252525584) (lf 2023669)) (node (lf 46732801122309) (lf 12886417576) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 1335331) (lf 106115691389105) (lf 140202699579599) (lf 3342661)) (node (lf 468400752277356552) (lf 118761216065732) (lf 7047274597) (lf 11274616867))))) (node (node (node (node (node (lf 548869) (lf 12886237248) (lf 548869) (lf 548869)) (lf 101716168335497) (lf 118761216049288) (lf 1925227)) (node (node (lf 11342585993) (lf 15033983072) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 123709085573265) (lf 2056439)) (node (lf 116560313360530) (lf 4228341787) (lf 4501428942933745877018) (lf 141304359002337)) (node (lf 1351843) (lf 141300197728441) (lf 53332690051153) (lf 3293511))) (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 876591) (lf 1794255) (lf 15906676909)) (node (node (lf 44531361882121) (lf 126458065109076) (lf 44531361882121) (lf 44531361882121)) (lf 106114751766673) (lf 5839151123) (lf 16443416757)) (node (lf 2147663892) (lf 4362575925) (lf 68725987057749) (lf 3293443)) (node (lf 99517413531813) (lf 1630403) (lf 9445746397716005126304) (lf 3211615))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 15906513101) (lf 16040911023)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 121510330671253) (lf 16846119099)) (node (lf 6241296397) (lf 1135012671898730668) (lf 9298167940976811344076) (lf 3227941)) (node (lf 2751782919) (lf 8412670172895966150788) (lf 486445941139210276) (lf 3211631))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 14027448519) (lf 130857723101360)) (node (lf 5704425491) (lf 9002857885867424645268) (lf 8191327264458147414166) (lf 9445872510601273245884)) (node (lf 4362346513) (lf 17114325167) (lf 140202833862875) (lf 3326257)) (node (lf 57727112241189) (lf 8486466157489704943750) (lf 468430992672604198) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 876621) (lf 1007723)) (node (node (lf 9887797121270329483268) (lf 15436636262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 14027432081) (lf 2056419)) (node (lf 5838659603) (lf 12819325083) (lf 14832853147) (lf 141304358772929)) (node (lf 1351717) (lf 7121298999747529801888) (lf 53332622934048) (lf 3244363))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 2951623176328392572936) (lf 139652204838996) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12953460905) (lf 14295916691) (lf 2056315)) (node (lf 1269787) (lf 8389140541) (lf 8389402717) (lf 3211529)) (node (lf 125906229469349) (lf 55531042086981) (lf 6913040483) (lf 3318163))) (node (node (node (lf 2617319431) (lf 105565196386356) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 15906611405) (lf 140203773452495)) (node (node (lf 10134659219) (lf 15772450916) (lf 10134659219) (lf 10134659219)) (lf 32988906012692) (lf 9002984002601856041108) (lf 68727664902204)) (node (lf 414364153214566412) (lf 4362592303) (lf 1826911) (lf 3227943)) (node (lf 6912598055) (lf 56630687883271) (lf 1099004218327990436) (lf 3342703))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 16040714439) (lf 1007715)) (node (lf 696341) (lf 4161159206) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 6509830161) (lf 35738221944865) (lf 15101321431) (lf 3277119)) (node (lf 57727649128485) (lf 14564335815) (lf 135805189808295) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 828759099802173576) (lf 745539) (lf 2056427)) (node (node (lf 1216014783430647814) (lf 1925315) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11215908654132681342992) (lf 15101206673) (lf 1859763)) (node (lf 5838659603) (lf 1548349) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 29139809902597) (lf 9445602264933327044768) (lf 123710025212121) (lf 3178833))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 7315529805) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 1744981) (lf 8523833435)) (node (lf 14698111123) (lf 8389107757) (lf 8389369933) (lf 3244301)) (node (lf 125906229436549) (lf 14295867589) (lf 1876069) (lf 3228009))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 6376005711) (lf 16040960209)) (node (node (lf 12013756563) (lf 15772467302) (lf 12013756563) (lf 12013756563)) (lf 99517816152213) (lf 52232641470535) (lf 141304224653501)) (node (lf 999887088542466190) (lf 8523341871) (lf 69825498701911) (lf 3244331)) (node (lf 127005338443943) (lf 15503843527) (lf 61029942616135) (lf 3219847))) (node (node (node (lf 1140924421) (lf 15772155968) (lf 1140924421) (lf 1140924421)) (lf 11879702695) (lf 1712209) (lf 811059)) (node (lf 3556941829) (lf 106115288703145) (lf 15101272277) (lf 69826371108926)) (node (lf 15100813457) (lf 35738289045536) (lf 140202699612375) (lf 3195205)) (node (lf 468400752277372964) (lf 14027366537) (lf 1108012517094375590) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 483373) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 113811198713999) (lf 17047249022) (lf 113811198713999) (lf 113811198713999)) (lf 12953460911) (lf 5839167571) (lf 16980549845)) (node (lf 117657878806662) (lf 4094124085) (lf 6510321755) (lf 3195139)) (node (lf 55528894275589) (lf 581699) (lf 141302345441441) (lf 3293521))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 483379) (lf 46734747664404) (lf 16980599003)) (node (lf 4093911061) (lf 106115557138605) (lf 123709890928845) (lf 3244315)) (node (lf 8412526040113556504708) (lf 15369543813) (lf 486445941139456068) (lf 3244397))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 5302181903) (lf 17248919729)) (node (node (lf 172051) (lf 16913358972) (lf 172051) (lf 172051)) (lf 9002857885867424759972) (lf 47834259308566) (lf 9445872513900345131196)) (node (lf 1318945) (lf 12953575599) (lf 12913153249393756520526) (lf 3178801)) (node (lf 1035923583015338118) (lf 15503777927) (lf 61029808136231) (lf 10939924496))) (node (node (node (lf 9731907719) (lf 14228676692) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 15101206735) (lf 2056437)) (node (lf 117110136283283) (lf 1531963) (lf 8255152219) (lf 9445881521099197104318)) (node (lf 303139) (lf 141300197744825) (lf 14967038159) (lf 3162439)) (node (lf 97318121824421) (lf 972891882010476680) (lf 57731273498665) (lf 11275624488))))) (node (node (node (node (node (lf 155655) (lf 548899) (lf 155655) (lf 155655)) (lf 101716705222821) (lf 647245) (lf 893035)) (node (node (lf 756683911430455428) (lf 15301640259) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941189333009) (lf 14027448465) (lf 2023651)) (node (lf 116560313360516) (lf 8254906427) (lf 14967087323) (lf 141304359002305)) (node (lf 1368227) (lf 141300197728433) (lf 53332690051105) (lf 3342663))) (node (node (node (lf 2483101701) (lf 1335403) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 1925327) (lf 16980484301)) (node (node (lf 44533509398541) (lf 14227955796) (lf 44533509398541) (lf 44533509398541)) (lf 12953460909) (lf 102157552558725185994768402) (lf 17114783975)) (node (lf 1476558856) (lf 68723839311925) (lf 6510321749) (lf 3326211)) (node (lf 95119098552453) (lf 1728707) (lf 9445746397715736690848) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 14832738501) (lf 17114718415)) (node (node (lf 1812127763) (lf 139653010145376) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 9003002018649834406084) (lf 9372081034554964132026)) (node (lf 270233571573268492) (lf 1564735) (lf 1008927827197329612) (lf 3309861)) (node (lf 6912548903) (lf 1630279) (lf 1099008066820260036) (lf 3244399))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 14966989007) (lf 1153052362329948336)) (node (lf 46732801122323) (lf 4228276263) (lf 9076798002144061571222) (lf 2089087)) (node (lf 6509830161) (lf 1581121) (lf 15101321435) (lf 3162431)) (node (lf 26940786663433) (lf 14027382981) (lf 495453140528185382) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 828759099802173604) (lf 647235) (lf 1941739)) (node (node (lf 112709673787525) (lf 876611) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 15101206733) (lf 2056403)) (node (lf 188423) (lf 12550824091) (lf 14967070875) (lf 17249050849)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 436900847076114464) (lf 3260747))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1679437) (lf 139104127590573)) (node (node (lf 2951695242168969052168) (lf 123159664394326) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11879653521) (lf 14698602707) (lf 8523849851)) (node (lf 6107127827) (lf 4094074925) (lf 68725718556749) (lf 3227913)) (node (lf 125905424130181) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3342687))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 14832738445) (lf 140203773452463)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 29140413874196) (lf 9003002017000365523092) (lf 68727664771132)) (node (lf 10805797015) (lf 8523358271) (lf 53332690034775) (lf 3309863)) (node (lf 6912532487) (lf 12027664488512300269574) (lf 9003074083391570215076) (lf 3252619))) (node (node (node (lf 1140924423) (lf 125357211287616) (lf 1140924423) (lf 1140924423)) (lf 4228243471) (lf 13893165199) (lf 1007699)) (node (lf 3556941829) (lf 4161159190) (lf 123709622509781) (lf 69827176546398)) (node (lf 6510092321) (lf 35738289143856) (lf 140202833862863) (lf 3309887)) (node (lf 57727112224777) (lf 14027382921) (lf 1108016365720846534) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 828759099802157192) (lf 876635) (lf 1941613)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 106114751783081) (lf 1712273) (lf 1728691)) (node (lf 5838659591) (lf 35738222026805) (lf 1810525) (lf 1157564759124213952)) (node (lf 55528894308389) (lf 9445602263833815416992) (lf 141302345490653) (lf 3211601))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 5436448781) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 434227) (lf 51132995510293) (lf 8523833403)) (node (lf 14698373275) (lf 106115557187765) (lf 123709890978005) (lf 3326221)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 59930430971973) (lf 3342697))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 7449747535) (lf 16040960177)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 101716973625493) (lf 52232641372183) (lf 141304224522429)) (node (lf 999903581619568782) (lf 11732696719620923932718) (lf 69825498701903) (lf 3260715)) (node (lf 127004935774343) (lf 13893165191) (lf 57731273252903) (lf 3277179))) (node (node (node (lf 2751537157) (lf 138551351017536) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 53331750412305) (lf 679987)) (node (lf 5704425477) (lf 12886417588) (lf 123159866687700) (lf 9445881521099734106334)) (node (lf 15101075617) (lf 35738154827808) (lf 14967070935) (lf 3227973)) (node (lf 468396903785332744) (lf 14564237449) (lf 1108016365720617126) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 876589) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 13892706439) (lf 117661971955796) (lf 13892706439) (lf 13892706439)) (lf 11879702673) (lf 6107603027) (lf 16980549813)) (node (lf 2214780949) (lf 68723570860085) (lf 68725718605909) (lf 3227907)) (node (lf 88253503491431971867082756) (lf 680003) (lf 9445746397716005191888) (lf 3342673))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 6241755149) (lf 13503584176538449985582)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 417811) (lf 50583239688212) (lf 16980598971)) (node (lf 6241394709) (lf 139101174472885) (lf 139103322218709) (lf 3277083)) (node (lf 1368103) (lf 125908377247941) (lf 486445941139456036) (lf 3309933))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 7449862223) (lf 15906513073)) (node (node (lf 3556941843) (lf 17046683755) (lf 3556941843) (lf 3556941843)) (lf 9002857885867424759956) (lf 51682885550102) (lf 9445872513900345000124)) (node (lf 270353) (lf 140200686117039) (lf 12913288357932669026382) (lf 3211569)) (node (lf 1384489) (lf 127008023109831) (lf 495453140528414790) (lf 92368640737296))) (node (node (node (lf 11342520455) (lf 14362001475) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 1712335) (lf 2007267)) (node (lf 117110136283269) (lf 4228358203) (lf 6376087635) (lf 9445881518900173848766)) (node (lf 319523) (lf 141300197744817) (lf 17114587351) (lf 3211591)) (node (lf 101716168335525) (lf 114362498449544) (lf 7047274537) (lf 12080021539))))) (node (node (node (node (node (lf 286727) (lf 1597475) (lf 286727) (lf 286727)) (lf 97318121808009) (lf 630851) (lf 909419)) (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (lf 35737416622097) (lf 15101206733) (lf 2023635)) (node (lf 1237015) (lf 12819341499) (lf 14832853203) (lf 17249067233)) (node (lf 1466531) (lf 141300197695665) (lf 53332689952801) (lf 3162443))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 1794243) (lf 16980484269)) (node (node (lf 44533509398537) (lf 15772319828) (lf 44533509398537) (lf 44533509398537)) (lf 11879686289) (lf 14430150867) (lf 17114783959)) (node (lf 2147663880) (lf 4362575917) (lf 68725987057741) (lf 3350935)) (node (lf 125905692598437) (lf 1859779) (lf 9445746396616225063072) (lf 3277151))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 15906480325) (lf 17114718383)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 8117540287063797563540) (lf 2072701)) (node (lf 414348759649124364) (lf 4362592315) (lf 1135030266232520908) (lf 3326245)) (node (lf 56627600613383) (lf 56630687948871) (lf 1099008066820260004) (lf 3285391))) (node (node (node (lf 13355901063) (lf 116561118134336) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 16040730831) (lf 140753461969072)) (node (lf 172037) (lf 4228276247) (lf 9076770979996205891734) (lf 69827243663423)) (node (lf 6510092321) (lf 35738356260913) (lf 123710025162959) (lf 3211583)) (node (lf 57727649128487) (lf 14564253893) (lf 495452590436827174) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 745551) (lf 1958123)) (node (node (lf 112161729912964) (lf 1925187) (lf 112161729912964) (lf 112161729912964)) (lf 35737416572945) (lf 123709085556881) (lf 2056371)) (node (lf 5838659591) (lf 16845856923) (lf 14698569883) (lf 17249050817)) (node (lf 24741763391493) (lf 9445602264933595545760) (lf 53332622835744) (lf 3293515))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 5436448837) (lf 130307497500845)) (node (node (lf 2951695242168969035784) (lf 125358687682646) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953460881) (lf 14430134419) (lf 8389615707)) (node (lf 1270064576834265106) (lf 68723570810925) (lf 6241820749) (lf 3178765)) (node (lf 99517413499013) (lf 11953868503918561476612) (lf 15504023779) (lf 3342691))) (node (node (node (lf 2617368583) (lf 13087703092) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 139653278580836) (lf 14161191059) (lf 14161191059)) (lf 32988905898004) (lf 9003002018649834291348) (lf 563017030879117372)) (node (lf 10805764239) (lf 69823350956079) (lf 69825498701915) (lf 3162411)) (node (lf 88859811084653856798556166) (lf 12027736546106338197510) (lf 1099008066820014244) (lf 3187075))) (node (node (node (lf 22541129293831) (lf 126456722931776) (lf 22541129293831) (lf 22541129293831)) (lf 7449600047) (lf 16040845519) (lf 1007667)) (node (lf 5704425477) (lf 3355754518) (lf 14564384981) (lf 69827176546366)) (node (lf 53330676293649) (lf 35738289143840) (lf 15101321423) (lf 3350935)) (node (lf 57727649128457) (lf 14564253833) (lf 1108016365720846502) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 385069) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 11745239183) (lf 16913031292) (lf 11745239183) (lf 11745239183)) (lf 11879702697) (lf 15101206673) (lf 9224480056518695862450)) (node (lf 14429642899) (lf 4362575931) (lf 53332555817045) (lf 3162371)) (node (lf 55528088969221) (lf 1597507) (lf 123709890961617) (lf 3244369))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 6241755205) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 50583239802948) (lf 114248139091603012690067514)) (node (lf 119859250946194) (lf 139101174472891) (lf 139103322218715) (lf 3162383)) (node (lf 8412490009117514285188) (lf 15369674949) (lf 57731139018789) (lf 3178861))) (node (node (node (lf 9597689991) (lf 125356405981236) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 6375989319) (lf 17248936145)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 51682885648454) (lf 139104127525053)) (node (lf 999903581619536014) (lf 12953575611) (lf 69825364451415) (lf 3309867)) (node (lf 127005338427527) (lf 15503909063) (lf 61029808365639) (lf 3342715))) (node (node (node (lf 2751602697) (lf 139650862661696) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 53331750395921) (lf 67076786634802)) (node (lf 5704687637) (lf 12416614568) (lf 1794139) (lf 9445881521099734106302)) (node (lf 123708011454609) (lf 106115691421873) (lf 17114587355) (lf 3293509)) (node (lf 468400752277372936) (lf 14564335753) (lf 9076870067985174806694) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 385059) (lf 1925325) (lf 16980484325)) (node (node (lf 13892968591) (lf 123159530176596) (lf 13892968591) (lf 13892968591)) (lf 106114751766697) (lf 5704933395) (lf 16443547861)) (node (lf 1543675913) (lf 8389107771) (lf 8389369947) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 811075) (lf 8302034753247350751392) (lf 3277139))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 14027432133) (lf 17114718439)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 121510599237843) (lf 17114816731)) (node (lf 6241624097) (lf 139101174472877) (lf 139103322218701) (lf 3293467)) (node (lf 3154452519) (lf 117111747289221) (lf 468429893160960036) (lf 3342701))) (node (node (node (lf 10134610055) (lf 138550545711156) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 7449731087) (lf 140753462198480)) (node (node (lf 5704425491) (lf 17047576702) (lf 5704425491) (lf 5704425491)) (lf 9002839869819446395028) (lf 122610110881991) (lf 9445872513899808129212)) (node (lf 532513) (lf 17114341567) (lf 12913288357382577635406) (lf 3260721)) (node (lf 26940786663461) (lf 118211393151111) (lf 495453140528414758) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 14027448465) (lf 2007251)) (node (lf 98966046916740) (lf 4094124083) (lf 8255168603) (lf 9408965512754617893054)) (node (lf 417827) (lf 106115557171377) (lf 17114587343) (lf 3227975)) (node (lf 92919941079177) (lf 118760544960648) (lf 7047258153) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a35bc60b0d6d 0x48a471c3c70aa2 0x1a0417148e581e2 0x1ab437842d985b2) (w 0x239e24d84d885c7 0x23a6364866d096d 0xd661ac835d0475 0xf0a475c66d0de1)) (q (w 0x1b7a476c6a10d46 0xb2a36fc6e30cf6 0x23be15a86e381e2 0x23c6353857909c1) (w 0x23ce2f1867305dd 0x23d603880750011 0x17262e4867d0b9d 0x89c1a981bf05d5))) (q (q (w 0x1c7c3a08753033e 0x2438b871d0e32 0x1a2434985ee8b9f 0x23e6088812291ef) (w 0x23ee343868d0de9 0x1bc447ec66f05d9 0x15bc2b2842a91ff 0x240e33a84d89203)) (q (w 0x131e267867f098d 0x1a6c36c868d0991 0x241615a82ec899f 0x241e34d86b90db1) (w 0x1392484c49b0971 0x1ab4366490b8d4e 0x138c34384e8921b 0x13a62b383d109c7)))) (q (q (q (w 0x3f4487c3b90995 0x244e07482ca9223 0x9e40ed49158646 0x217c30f8856922f) (w 0x22a430f88a09233 0x230c0ba88749237 0xd5c1ad823a923b 0x24862d585dc923f)) (q (w 0x248e35c87050db9 0x241a492c49b09ad 0x2124423883f0c3e 0x1f4c3c449279072) (w 0x24ae35c86dc9253 0x24b619e869d1245 0x5d42b8870b0b41 0x24c61b1823a925f))) (q (q (w 0x562499c35f0df1 0x187c2e2493586be 0x24e61eb85f2926f 0x1bb249dc3d709cd) (w 0xad4166493d8d5a 0x25062b584e4927f 0x135c4a1c66d0dd9 0x251e2a9858e928b)) (q (w 0x13124a4c5250979 0x1ab4377494b8766 0x253e35c86da929b 0x68c0d588cb0475) (w 0xf6427149518306 0x25561a686f092a7 0x22ea4abc7031255 0xa7c11d49598bf2))))) (q (q (q (q (w 0x9b413482ea853f 0x256e1d984c684d3 0x16324aec2ab0729 0x187c36f458d8a96) (w 0x1a0434786da92bf 0x25860de82ea8d03 0x258e34e869b10a1 0x1e3a010c0210289)) (q (w 0x89c20b87570f56 0x259e323823a92cb 0x25a619b833f0c1e 0x25ae07d82c105b9) (w 0x116e22d845f1289 0x7222fc2ab0719 0x191c330494587b2 0x25be34d86dc92db))) (q (q (w 0x25c634e833d0db9 0x51428a83130db9 0x1c9c3ac4145828e 0x23ac26b4759844e) (w 0x25ce24d84ba91d7 0xcf40d183590719 0x25de33985be92eb 0x25e61ff843f0801)) (q (w 0x8ea4bdc54b0b1d 0x189436f497d849a 0x26061ec84e692ff 0x25124c1c34d06e5) (w 0x16ac2df49458746 0x60c0c28210930b 0x262630a86de930f 0x197a4c5c6b30de1)))) (q (q (q (w 0x1aec289498d8c3e 0x264629f859c931f 0x89a4c9c6750975 0x14f44ab47578eae) (w 0x15c42d249958d36 0x266628585a0932f 0x193a4cdc1d50425 0x1c4c333499d88d6)) (q (w 0x2686223865e933f 0x268e31382a10cd1 0x84a0a5c52b0295 0x142434b49a58556) (w 0x11cc0358402934f 0x26ae28a86cc9353 0x1d3a4d6c34d05d5 0xedc2e549af8f9e))) (q (q (w 0x89c4d7872e9363 0x1b0c34b472f8116 0x26ce33a82ca935f 0x26d620b89290f85) (w 0x1ae437a49b78c76 0x26ee3e6871c9373 0x8ea4dec0090ea6 0x1e2a4dfc3390682)) (q (w 0x26ee20b80091376 0x1e2a4e0c2b50591 0x19ac2de49c38f9a 0x271e2a984d6938b) (w 0x171a4e4c2b505d5 0x1c9c39249cb8356 0x12dc33885ba8e4b 0x46e068811a8e4f)))))) (q (q (q (q (q (w 0x27224e6c6ad0d91 0x19c425d49cf869a 0x274e35d869693a3 0x275629280f70971) (w 0x198423186290855 0xbc24ebc3a30cce 0x94c32f49d98222 0x197c31889db8cce)) (q (w 0x277e360823a93bb 0x16424f0c11109b9 0x185436449e388e6 0x1c7400449e58b8e) (w 0x19d425c49e78e3e 0x110c31849e9859a 0x49a4f5c6610cce 0x12b44d749ed80ee))) (q (q (w 0x27c619286cc93df 0x48a4f9c7590f95 0x10e436449f5820e 0x27e606c84bc93ef) (w 0x24fa4fdc1d30475 0x26f411349fd81e2 0xc9433782ca937b 0x89a4f8c0f113e2)) (q (w 0x19cc17547538ea6 0x28061a286fe93ff 0x280e25c866d0d91 0x4a2502c66b0b75) (w 0x1e2c20b4a0782b6 0x282619a823a8f17 0x12dc505c66d0d99 0x283e12a82dc941b)))) (q (q (q (w 0x23d2508c2b305c1 0x171a38ec71f0e3a 0x19bc378471f8c5a 0x22509c9ad11eb) (w 0x12e238bc7190e2e 0x14942c547198a4a 0x285e0b0858a942b 0x1bfa4efc61313bd)) (q (w 0x286e35f8a198aee 0x162a50ec4b10d2d 0x1dc3f44a1f8a96 0x288e08681269443) (w 0x48a512c1710715 0x28a60838a2781b2 0xbc2515c6b90ded 0xd244f94a2d868a))) (q (q (w 0x1bb4378826f0c76 0x28c615a82ee945f 0x28ce26d867505dd 0x4a251ac3c10b95) (w 0x19bc3664a3781da 0x48a51dc2cb1473 0x154c4244a3d81ba 0x46c0ab4a3f9076)) (q (w 0xd8437f4a4182aa 0x291615982de9487 0x1b8a523c5251211 0x3340a946e38662) (w 0x292e25384e49493 0x2936187830d0d2d 0x24a620b89290f45 0x1b045214a4f8abe))))) (q (q (q (q (w 0x294614783749487 0xd0a504c33b1411 0x1dc3f54a5384aa 0x14540ad85a294ab) (w 0x29662b5859e94af 0x132a52dc3a9098d 0x57c1ba4a5d894e 0x16f2530c32b14bf)) (q (w 0x29961668a638ce6 0x299e33384430cc1 0x29a626d86710bb9 0xe3c1ca82a306b1) (w 0x1a3c12682da94d7 0x2e2129c2530db6 0x14c425c4a6d812e 0x13c424883fa94df))) (q (q (w 0x29ce2b384e094e3 0x29d6256856109c1 0x29de19e88db1411 0x1be253cc0d905b9) (w 0x16ac2ef4a7b8ae2 0x1dce3e9877294fb 0x14c43664a7f8f2a 0xb6a541c6ad1503)) (q (w 0x8b611682bf036e 0x2a1631a863712c9 0xe4a543c6710bc5 0x121c2d34a898536) (w 0x2402546c53f1517 0x247a480c84f10ba 0x2a3e1c78395054a 0x1692548c56b0b49)))) (q (q (q (w 0x294a549c4810ace 0x294e16f82dd060e 0x136a54ac6330bb9 0xa8c05c4a87950e) (w 0x13b45254a9782ee 0xcc01a82d89497 0x2a6e31985ec9533 0x76254ec5311211)) (q (w 0x1b6a54fc27900ca 0x9d44be4aa18c3e 0x2a8e02e85f292fb 0x2a9633e869305b5) (w 0x2a9e33e869305bd 0x22554c4910ccd 0x1a942f747258e4a 0x2ab62b484e29557))) (q (q (w 0x2e2557c6a90be5 0x6cc16f4ab1812a 0xf1426b4ab38d42 0x283e50782de956b) (w 0x1bfa55bc5691215 0x243255cc3450c66 0x16ac2f14abb8656 0x2afe04c8470957b)) (q (w 0x6da560c9df0ded 0x2b0e16f84cb076e 0xe4a562c4910801 0x1322563c175123e) (w 0x9dc4ef4ac98a7a 0xcfc19b823a9597 0x2a6e1e28a9a959b 0x17b2567c0f714dd))))))) (q (q (q (q (q (q (w 0xf6c5624ad18b5e 0x1be432389de95a7 0xcac46a4ad58dfa 0xbb41a286f895af) (w 0x1dd256cc66f0d56 0x270e1d884171386 0x18fc521893115a9 0xa941ca49318d4a)) (q (w 0x1a2c2e64adb8676 0x1be256fc6d915bb 0x2b864ef823b06c2 0x1bee37d86830df9) (w 0xee01d8257036d 0xea37ec185153d 0x184c362403b8306 0x193e307864e8d8b))) (q (q (w 0x16c21f1c3a307c5 0xe841e145b1874e 0x23b61d088ec8787 0x762274c4f109d1) (w 0x6140ed41d9830a 0x18c6306863083b7 0x6d20dbc183036d 0x60c0dc41b58306)) (q (w 0x6ee0c181ba8373 0x267248bc185122d 0x60c4be499d8c1e 0x1876302861c92fb) (w 0x73a30dc6050c35 0xe7425241cf82fa 0xec61cc83b0894b 0xf3a1e6c39b0799)))) (q (q (q (w 0x5ec0ce43cf8736 0x18f6303863c833b 0x18e21d7c399075d 0x181c31d46398c0e) (w 0x16b630485ac8c77 0x6820cfc17b033d 0x1f44cd41a182f6 0x26c634f89b09337)) (q (w 0x28d238fc6990e3d 0x1a6456f4a358d3e 0x94e1a08252953f 0x8b24ebc22f13ad) (w 0x156422d422d846e 0x2a163038a8488b7 0x173a4bac18312e9 0x1c8c00445cf82f6))) (q (q (w 0x1c6e38d80088e47 0x89a004c7210011 0x1d4411347218e9e 0x89e3aa82268e9f) (w 0x105a3a8c787082d 0x1e3420b47558f12 0x1e263c784168f0f 0x129220bc791082d)) (q (w 0x1ebc2d644a58f3e 0x1e363ea86b68b5b 0x1ada3c7c7d70d6d 0x1f3c3b246b78fa2) (w 0x1cde3e787368ecb 0x1e823bdc7cf0ef5 0x1f3c3e047918f9e 0x1c863e787208f3f))))) (q (q (q (q (w 0x1cc23a8c7cf0ea1 0x1f4c3dc47318fa6 0x1c6e3e9871a8f43 0x1d523a7c7d30e9d) (w 0x1f4c35b47558fa6 0x1cb63e6872c8d6f 0x1d2a3a1c7cd0e85 0x1f343ba474b8f9a)) (q (w 0x1dfe3e6877e8eeb 0x1d7a3d7c7cd0f65 0x1f1c3c0475f8f8e 0x1e663e387988f03) (w 0x89a004c7c70011 0x1f1c3c342278f8e 0x1cfe3d5873e8f0f 0x1e0a3bbc7ab0eed))) (q (q (w 0x1eac3cd47838f56 0x1ea63d587a88f37 0x1e22391c7ab0e45 0x1dbc3a347898f56) (w 0x1cd63b787348e8f 0x723b1c76f0ec5 0x108400e476f9126 0xe961d2801c8843)) (q (w 0x721d0c3a10039 0x224400e47ab900e 0xe5e1cb801c8f67 0x721d1c3a30039) (w 0x106c00e43a7874e 0x109e213801c8837 0x723dcc8370039 0x21ec00e47c1910e)))) (q (q (q (w 0x1f36432801c8f8f 0x723e7c8970039 0x21fc00e47d19136 0x1f56445801c8fa7) (w 0x723ebc8830039 0x1f9400e4807909e 0x6e00d842a803b 0x10aa3f2c80b0855)) (q (w 0x5c21540118022 0x10ae41387e4802f 0x16c23b7c8270edd 0x5e43d545b18312) (w 0x1ece41287b28f57 0xe9a1cbc809072d 0x6042d643a78312 0x1ee63fd87b88b5b))) (q (q (w 0x1f1a3e0c81b0f81 0x200c3e647c7901e 0x1f3e41587ce8f9b 0x1f4a3e8c82f0fa1) (w 0x207c3ea47d39026 0x1f5e40b87d68fab 0x723f2c7ff100d 0x1a74129401d8fb6)) (q (w 0x1f6e179897484a7 0xe92403c19514c9 0x1914405c0170022 0x170a413c4ab11f6) (w 0x25dc1644837832a 0x15b4405484f832a 0x12a43068625104e 0x14f426484cf0956)))))) (q (q (q (q (q (w 0xadc4de44cf8d36 0xb2c0c9880b8572 0xedc2014827859e 0xd40db48658922) (w 0x100a43dc2df141e 0xdd243fc4910776 0x15b400b48838646 0x97436e48878ac6)) (q (w 0x283c1a182dc9117 0xb2a448c68f0d82 0xb0416f4893856a 0x6a416f48978356) (w 0x224633d88909137 0x15b44bac4810b39 0x1bec1278aca92ef 0xd7c1c9838f0df2))) (q (q (w 0xb22532c6a70afa 0xea42664acb832a 0x2b8e31986ee95bf 0x139a572c4ef0995) (w 0xfc16d4ae7820e 0x8b611682bf15d3 0x1b22575c771075d 0x26ea576c5bd0cd6)) (q (w 0x12f2577c49f093a 0x3ac0944af181d6 0x2bd60c585be95e7 0x13aa57bc07115dd) (w 0x264c1654af98a96 0x2bee35c86f89327 0x6da57ec1710fcd 0xb6c16e803f04b2)))) (q (q (q (w 0x2bfe36f86dd0d1e 0x8b615f822d05b9 0xa8e15182990475 0xec0fc806b0175) (w 0x279a580c1dd0316 0x7142ef4b038212 0x7cc0c88756960b 0x2c1e1a982e906a2)) (q (w 0x140a4c5c54f1315 0x39c0944b098d66 0x2c360e28a7c9617 0x2c3e09382e903ed) (w 0x7ca588c1091375 0x35a589c17d02f6 0x2c5e2578b15822e 0x149458cc0eb0971))) (q (q (w 0x2c7607584ba9637 0x2c1a58fc1710fd9 0x1d403881090e46 0x2bda583cb0f0246) (w 0x3ac09484b900ea 0x14942c84af78a4a 0x2c8e21c84bc9643 0x37c592c10d0e49)) (q (w 0x2c9e094812701de 0x2ca608480df0245 0x2c9c03a80710e49 0xaf41764b279652) (w 0x1d4a596c1091657 0x56c4fa4b2f837e 0x2cce28b84b69663 0x145c59ac54f0b15))))) (q (q (q (q (w 0x2ce62be8afa966f 0x1a9c57d4b3b8d4e 0x2cfe33a82ec967b 0x1b725a0c57d0dfd) (w 0xd7c59e4b438d7a 0x2d1e382857d168b 0xe8259ac51b1669 0x1a2416084e50232)) (q (w 0x2c0412681b69693 0x162c2a58b4905c2 0x132426585150772 0x2c0627784a703ba) (w 0xeba224c449011d 0x2d262dd85bd032e 0xdd25a5c0db028d 0x36c0914b4d864e))) (q (q (w 0x1c743a94b4f8212 0xdcc1a3834b161e 0x2d3c5898375064e 0x2d460e285e28e3b) (w 0x3f41cb4b538b56 0xd7c37d4b5581f6 0x2d66319854b16af 0x139c2a5810711fd)) (q (w 0x23fe35483d709c2 0x23c25adc44b0db9 0x15044a54b5d87a2 0x2d8607e84c896bf) (w 0x1f325b1c0db0e45 0x2d9600880170036 0x13925b3c66f05d5 0x70c1774b69820e)))) (q (q (q (w 0x4400b87d096d7 0x1c1457d4b6d91be 0x15f446b886f0d4e 0xf141eb8b5311ae) (w 0x2dc603d8ab096df 0xe425b9c5150971 0x16f44674b7586be 0x6042de881896ef)) (q (w 0x4345814b7982f6 0x129c27784e49607 0xbbc2778b6896f7 0x2da6253817d02fe) (w 0x235a573cae7024d 0x13845b783d706be 0x13925b7c4a709de 0x14542a584c91452))) (q (q (w 0x2df625385910b1e 0x2c924a9c11912a5 0x4a45a7812701ce 0x2dfe2918590964b) (w 0x181430586cb11b1 0xd54113876a9703 0xd141c84b8385fa 0x2e1e30586c8970b)) (q (w 0x293a5c4c4ef0991 0x2e2e48686cd0d5e 0x293c3ab82fd0ddd 0x4644c04b8d8f12) (w 0x170c03a83ae9303 0xaec33b4b8f83f2 0x2e4e35886cc9723 0x1a9c37f4b95863e)))))))) (q (q (q (q (q (q (q (w 0x2e6606c84ca972f 0x1bba488c6a31221 0x12da5cdc26304ca 0x1bca5cec39d0732) (w 0x253a5cfc26304ca 0x14438b4ba18e0a 0x16e409381f502fa 0x12dc03b80ef01be)) (q (w 0x1e6c24e84790972 0x18743db87bd0ea2 0x16442c5843308a6 0x9140b08605173a) (w 0x2e9631986649747 0x88c1494ba78dde 0x2c9c20b4ba9843a 0x189c1ac8b3c9757))) (q (q (w 0x3640944bad9742 0x2ec6593879c975f 0x11e414788711755 0xbe416c4bb39762) (w 0x49c02881f4976b 0x1dc5794bb780e2 0x2ec65d884791773 0x2e745d94bbb88a6)) (q (w 0x16445dd858a9767 0xeac5bc8b9d02c2 0x1d725d1cba30e4e 0x10cc149861d0f42) (w 0x1edc30e4bbb848a 0x9142198bbd8ea2 0x1d40fa4bbf8c0a 0x2ef63028bbc9783)))) (q (q (q (w 0x2ef25e1c91f0721 0x2d9c5cd4bc5848a 0x2dd25b3c26304c2 0x18ec3764b758e12) (w 0x1d6a5e3c66b0b56 0x2f2e1498bc98e42 0x1e4a5e6c02d0b85 0xbaa5e7c4790ea2)) (q (w 0x77c5e58bd186a2 0x16ec2e18673047e 0xe7c5a44bd3885e 0x11e43ca87730eaa) (w 0x19cc0ef82ea97ab 0x2ea25ebc5bb0b86 0x11e45ea879d0ec6 0xe441a28bd7085e))) (q (q (w 0xa045b38bbb0e1e 0xd445e54ba986ca 0x2f4e5e98bd497b3 0x2d9c3ec87f11776) (w 0xcf41b28ba902e2 0x1aa41eb84e09753 0x114c2a78ba897b7 0x2f76122861c9753)) (q (w 0x22ac46b86a916dd 0x2f745a485ab16ea 0x11e43ca87730f42 0x2dbe140833d06ca) (w 0x8fc131875f0525 0x157c2e18bd70f4e 0x2dbc204842f0866 0x1d7e1b284530a96))))) (q (q (q (q (w 0x5c43fb870f1689 0x1d7e5d4854b0ebe 0x1c840ef82bb17a1 0xe641cf87b70b7e) (w 0x18145de861d100a 0xebc39287788f4f 0x26ea5b7c399005a 0x170c304839f032e)) (q (w 0x1e9c5bc8b6f0b76 0x26ee2a780bf021a 0x1efc44c882d1649 0x1a7430a861d1742) (w 0x14040a44ba9867a 0x18241cf8b83149e 0x2de45b785bb17ae 0x2fc08689bb1752))) (q (q (w 0xa1423b8129024e 0x1d7c03b80a50516 0x16442c5845306ca 0x2f543048b488ebf) (w 0x1e543b987a117ba 0x2f645eb4ba988f2 0x8fc0ef8b9b135a 0x170c5bc86730cd6)) (q (w 0x102c21784330b76 0x26ec0934bd19752 0xa144ddc4770252 0x153c5e880770516) (w 0x1c044dc4bd188a6 0x49c0f282ee97b3 0x2f86016812897bf 0x1c6c0cb80750b86)))) (q (q (q (w 0x19cc5ef8109021a 0x1e845ee8b791692 0x2ea43ca84130ee6 0x1e8c2af4be388f2) (w 0x4240868be58e36 0x2de4339819717be 0x10bc21985bb0b86 0x114c5f184070812)) (q (w 0x41c3538b7a97cf 0xa3c093886710ee 0x1d7c5e88be700ee 0x162c2a585911746) (w 0x62c508475f82c2 0x2f4630485bc9423 0x26fa5f3c7011679 0x2fa60c2860f04fa))) (q (q (w 0x18cc31f8b0d10dd 0x21dc38086a71372 0x1c8c18b875697d7 0xa2c4dd4bed86de) (w 0x153c2298bd300ee 0x23641b2828b96ce 0x114c2a78bbf1052 0x18ec37749bb912a)) (q (w 0x2f8a5f7c6b517a7 0xa3c1a68bd7085e 0x153c5df89bb10ea 0x178a4ddc89508a6) (w 0x23540f28bd78ce6 0xf141eb812717be 0x13bc5bd84e1020e 0x26ec47086a7094e)))))) (q (q (q (q (q (w 0x162c2a5875f1152 0x1d7e5d181610b22 0x185c1498763082d 0x1b245cd82410c0a) (w 0x1ab4486854f0aaa 0x98c13082f09377 0x2f2c17f86769747 0xe74402888d073e)) (q (w 0x24344dd8b9b0482 0x98c17549bb8d5a 0x2e1e3028b8697c7 0x26b40fa80771375) (w 0x2c9c0be817f02f6 0x114c5c38b9d082e 0x1b2430b854f0b22 0x1c545d34bf18d5a))) (q (q (w 0x1b1c140836506ce 0x19da5f9c6ad0dca 0x2e3415d863b0b56 0x2e363c487c912ca) (w 0x2fd60be817b03e9 0x2e363c384a51719 0x16fc33b86a31421 0x2e341ce839f10f2)) (q (w 0x2fc0868bf516de 0x1dc094812701b2 0x185c5f88bf31376 0x2e6c18982410c2a) (w 0x1ab4486854f0d92 0x114c2398b870b02 0x90436849bb8b22 0x2bda5c6c6191423)))) (q (q (q (w 0x2e742c88453170e 0x185c1d5872697e3 0x11e25f8cbf117e7 0xa4c3b08bf78f36) (w 0x114c5c68bf1043e 0x1d5a5f8cbf30b22 0x2e2c18c8bf797ee 0x2fe65ce8453170e)) (q (w 0x16425c9c3191725 0x18fc3314bf997f2 0xf3431e85e1103a 0x11e43c9877b0f3e) (w 0x6044168b790c2a 0xa0c5fc817d000e 0x11cc5c6828117e2 0x2ee45f9859108a6))) (q (q (w 0x2e1c5ca8bca97e3 0x22c5a54bf9971a 0x11e43ca87310e36 0x11e2398c07500e2) (w 0x4345a5c9e70f2e 0x49c0fa8109032e 0x2e1c52785010e62 0x5c45ba4bfb88a6)) (q (w 0x1f8c44c8a0917fb 0x2fec404888f10c6 0x185431f866497f7 0x17842dd87091112) (w 0xe641cf88631132 0x2fec2c845e18736 0x10bc50286c897f7 0x9845fd4a058c2e))))) (q (q (q (q (w 0x2e341408bf904be 0x2fe60b08591140a 0xa4c1d787770ec1 0x5ec0c0821f0b7e) (w 0x28145c68bf90002 0x2fda3b0c1610b22 0x16445028453170e 0x29fc23c4bf79726)) (q (w 0x6042df83af14ff 0xa0c5fb800102f6 0x28142298b8d0ec2 0x2dea3b0c1610b22) (w 0x279a5fcc8d70d52 0x157c20980e7021a 0x2e543ab87530f52 0x49c5fa80bf170e))) (q (q (w 0x1d8403b82850252 0x164422989bb17e2 0x1d7e3af8b8d02c2 0x2ed23b0c57d10ed) (w 0x1d7c50b4bfb8316 0x2ffe02985e28ebf 0x3006132826114f9 0xaec38d810d17bd)) (q (w 0x300e1498bcb0eba 0x21d2602c63f11a9 0x3bc0944beb97d6 0x16ac2de4c0780ea) (w 0x12f41d58aee9813 0x2eb2605cb9d0972 0x17725d6c69d067a 0x2f82606c45708ba)))) (q (q (q (w 0x2fc3924be180ea 0x7a40cb8129024e 0x2fe65fc88aa981f 0x16f25ffc05117fd) (w 0x2e8c0f486731776 0xeba608c12717be 0x10cc5ee4c13885e 0x305e2be88e0982b)) (q (w 0x237c3fb81711785 0x2eec5bc4c19905e 0xd141754c1b843e 0x235c1eb8aae983b) (w 0x307e31f8666955f 0x2f32610c5ab0b75 0x303c5e04bcd832e 0x2f063db87bf0e2e))) (q (q (w 0x103e207840908f1 0x308e21b843b0b85 0x30963c580db13cd 0x309e44a870f10c5) (w 0x2e22055c1430155 0x42438d4143894e 0x49c3ae810d1853 0x8fc0f481970526)) (q (w 0x2c445ef4c2b82f6 0x170c339860917c2 0x308c5e28b790b7a 0x24c0554b11976e) (w 0x434084871b0e72 0x65c61581270252 0x1554588817b03d2 0x2ae2c2858309f2))))))) (q (q (q (q (q (q (w 0x1bb43e284550c75 0x4243358be113ce 0x30242de85c3176e 0x2eec60d8c2b1822) (w 0x12d42dd4bbb96ce 0x30545e38b499692 0x303c5e087790f96 0x262a5e3c43103be)) (q (w 0x2f1c0fa8b1105d2 0x4a45fa810d0212 0x2eec03b8475024e 0x2ac0b08b118b1e) (w 0x2eee3af8c2716ce 0x2aa5e3c627123d 0x1a3c36e40ab96ce 0x1a7419e8be185c2))) (q (q (w 0x2ac5cf8b10981f 0x2622055c1610ebe 0x218c588c5bb067a 0x2ac1cc839f112a) (w 0x2ae3af85151776 0x2f4a5ddc43b1789 0x25943aa83490f86 0x16f4604866b0c12)) (q (w 0xbe45224bd39846 0x77c09489ad01b2 0x2de45e9818b03d2 0x77427c85551776) (w 0xa0c0b683650ebe 0x291634e80ab0512 0x18145ee87590f7d 0x182c30386ec9823)))) (q (q (q (w 0x2d2433586ec982b 0x1de428d896508aa 0xdbc1a48c110eb2 0x4a406c8bb50626) (w 0x7740c5817b03d2 0x10c4144828306ca 0x306e60a816d0b1e 0x30445dd83491315)) (q (w 0x30243358a2e9857 0x28be60a8c2b0b7a 0xd243358c110b79 0x28bc22a86f30dda) (w 0x5fc4d64a2f8862 0x306c5178c2b82fa 0x5b43af8a450b1e 0x291605582890506))) (q (q (w 0x1bbc31d85ab1691 0x1f0c3ba83490d6a 0x1dd63aa878b12ca 0x148445486a30285) (w 0x7a409480d90eea 0x13e42aa8bbb17a6 0xa24141816d0a2a 0x1bc25a4c82911b2)) (q (w 0x30b61a48bbb8d6a 0x28be2c78c1b145d 0x1d7c52288291692 0x2ac144828302da) (w 0x104c3d385ba948b 0x10341cc839f080e 0x2ac1418289148a 0x21c449688dc8157))))) (q (q (q (q (w 0x1c3c43b47a791b2 0x12d45b74a458e02 0x21d438488e09693 0x14a420b4a45948a) (w 0x42408687250a36 0x1a745f04c1b824e 0x30be31f86fa97c3 0x30c647088d5182e)) (q (w 0x2c325f5c76117d5 0xd7c61886fb0c66 0x2fac60788e1182e 0x62c0f4812901b2) (w 0x22a25f5ca450a2a 0x36c5a44c338d46 0xaf45a485be986b 0x2edc5ef81230ce6))) (q (q (w 0x2d242e14c379846 0x2edc4f387bb17ba 0x4a461b81091846 0x300a3ddc12901ce) (w 0xbac13183550436 0x1dac5ee85bd0ce6 0x1dc0f280091782 0x30dc08487bb00ea)) (q (w 0x5845f58bb71846 0x1d7c05585150f4e 0x20b449688008f4f 0x24b444c47bb9052) (w 0x1eec3d3889510c6 0x1e9e055875f0a2a 0x18fc3ddc3d70bd9 0x30de2d58bfe97d7)))) (q (q (q (w 0x2f0261cc4a70999 0x30d42e18bdd01b6 0x2edc093812303ca 0x12541fe4bc19846) (w 0x30f6189836e9877 0x2ce635387011671 0xd1c3a988d911ba 0xb64189836f068a)) (q (w 0x42408680d913ce 0x7a40cb81270252 0x30fe14482830316 0x31061a3831706dd) (w 0x2f742de86090eae 0xa0c39287230f7e 0x2c2a5eecc230512 0x4245ee8b0b80ea))) (q (q (w 0xbe461f8bb71782 0xd94055875f03ba 0x1b623d3c7a702da 0x1a7438086b90c2a) (w 0x20a44168b791783 0x22645e085ba97bb 0x1e9c1cc839f112a 0x1d7c28a80ab17ba)) (q (w 0x163c22a86ec8157 0x18145e847a78aaa 0x186412086ca9783 0x2f761a4836e97a3) (w 0x30fe2af84790b1d 0x2f42621c0430741 0x2aa4e2c619138a 0x1f02055c75f0a56)))))) (q (q (q (q (q (w 0x244426483d901f6 0x1d7e25384ef09ce 0x3645c44bd1820e 0x6da622c4a70246) (w 0x1d45f64c478c4e 0x3644678129069a 0x13bc3af84c90d4e 0x129c44288191192)) (q (w 0x31140868109020e 0x1a7428a82830512 0x2fb603a8b248ebf 0x4343c5841713ce) (w 0x14a46228b4f0f4e 0x1b7446786ab0a36 0x21b419e870f1246 0x221440c88c90ebe))) (q (q (w 0xb823afc69d0a2a 0x1c45114c4981b2 0x312e35587a69447 0x23343af85251141) (w 0x1d7e055852b02c2 0x7d2626cb7b1141 0x4a40e28c4f8056 0x1c8c3548075118e)) (q (w 0x20640838109189a 0x1c8a628ca23110a 0x2f7c09382bd00ea 0x2064464875718a2) (w 0x5b46208a23110a 0x2eda620c2890506 0x1d4c39187430342 0x12742af4bb78eae)))) (q (q (q (w 0x16b431d86770dde 0xdbc1758301038a 0x1eb43e583470576 0x301c5948b27176e) (w 0x16442a584531882 0x5b414182890b16 0x221440c88c9058a 0x20645f687248b5b)) (q (w 0x2fb60848a23110a 0x179433986eb05d5 0x231c0e283cd0bc6 0x313435386a9119e) (w 0x288c0838bed0f0a 0x4ba5f6c4530a96 0x1cec3cb8149081e 0x2f2c4f382430482))) (q (q (w 0xaec15e807500ee 0x2fb45d18bdf024e 0x2324511858b0b22 0x90e2d688851032) (w 0x4400d80170f81 0x1d7c0b082429797 0x186c36442438156 0xa4c5db84770d62)) (q (w 0x28461228a10976f 0x282458f8b75119d 0xa0412f828516ce 0x2eda5efc8cb1036) (w 0x8f448f4bb79422 0x11dc58f8c030722 0x2d144678b37082e 0x2edc466833d0e1e))))) (q (q (q (q (w 0x232c40d82c517be 0x114c2a5886d1192 0x1d7459387bf0b22 0x20644428b290e36) (w 0x301c140858b1446 0x1d7c2d6824302c2 0x18fc37f40ab8156 0x65c03a81f88487)) (q (w 0x1d7e27784c48b5b 0x16ec34e84a70752 0x181430488d9114a 0x129c277893a9653) (w 0x2f7e0f082ee976f 0x308c1748c350245 0x64412581f30b86 0x30fa601ca231626))) (q (q (w 0x14a43c987ad081a 0x1c843ac851b0e3a 0x1dc2958b291806 0x1454587834b069a) (w 0xdd41b982fd1626 0x30ca3d6c0ab0a4a 0x3f43e74b298d3a 0x29da619c8a91807)) (q (w 0x17d253bc33d1056 0x138a61ac6a70c7e 0xf6400b81070aea 0x36407d83a10246) (w 0x24445af84c9098a 0x129c439880309de 0x219c4f3878b089e 0x288c43a886310e2)))) (q (q (q (w 0x2ca45c44c3f9652 0x5c45584c41894e 0x1fd46198495055e 0x11a43d38b6c9563) (w 0x2df42738b7b08f2 0x129c34186ab0d76 0x1c3c36e4b7d89de 0x13141d9879716fa)) (q (w 0x2ac449184a709de 0x48c08380fb1652 0x2ac25becc4101b2 0x310407d8b7d067a) (w 0x309c5884ab193ce 0x2c461cc839f112a 0x248c36e8c4b1155 0x22a43c5870f067a))) (q (q (w 0x2ac25becb29114a 0x279c5be806b00ee 0x2ac661f8b111446 0x2ac409480d91881) (w 0x30fc58889e716fa 0x14ac28d8529169e 0x2ac5118b130b5a 0x2fea3d6c7ad0a2a)) (q (w 0x2ac609481f901b2 0x1eb60b085250f59 0xb6c588c1831885 0x138c34483d905f2) (w 0x41c2778b7b098a 0x50c06c80fb0246 0x129c0ee858b0a96 0x30ce2a584e297f7))))))))) (q (q (q (q (q (q (q (q (w 0x48c2c58c3f820e 0x3ec3e683d91883 0x13bc48884c901b2 0x129c5fd831306ea) (w 0x229438e886697f7 0x2ac25fdcbfb10f2 0x21cc5b24ab183ba 0x1eb40558bfa96cb)) (q (w 0x310e195837497f7 0x2fec3518b2910ce 0x62c2e14bfb8156 0xf645a987d49897) (w 0x2dec62086a9078a 0x3ec091810709de 0x152c0a180d901fa 0xccc5974c4d8b16))) (q (q (w 0x11e403b8b8b03ee 0x288c5a789e70f2e 0x2e542c8858b08a6 0x21e44068a050f2f) (w 0x2cbe2c885ad114a 0x2df41c8847715f9 0x8ec4f3891f0536 0x1af43138a23169e)) (q (w 0x22ac36e86df0a9e 0x22a419e89230e1e 0x16b42c8858b165e 0x203c43c880d114e) (w 0x2fec3d680ab189a 0x2df638486f895fb 0x2bf43518b2f1651 0x2e2a57ec7ad0156)))) (q (q (q (w 0x2fee5588b2f8626 0x1c9e21784330e4d 0x127c03880771695 0x1c9c07584b90252) (w 0x2e742c8858b08a6 0x30ca5a5cb13180e 0x2d2a619c107078a 0x2bf4626c7ad0156)) (q (w 0x24e04980a895fb 0x31464708c171265 0x1fda57ec16115f9 0x14043984c53855e) (w 0x2e2c3aa83330e63 0x2ac5898c4310c6 0x1dc23c8795170e 0x16442c58453140a))) (q (q (w 0x2c3c1b94c558f5a 0x315c4318bfa98af 0x28142c58453170e 0x1eb40558c550b22) (w 0x304c2178a7e97f7 0x16fc1cf871c94ff 0x1cd43ce471d9782 0x10d621a808b08f2)) (q (w 0x1e64004840708f1 0x314280812f0e7a 0x3640918435028e 0xc9c38e818b176a) (w 0x2ac4038807714fe 0xdd41b9831305fa 0x114c2d68b1303ba 0x1082004c5910b16))))) (q (q (q (q (w 0xf4427181170232 0x14e42778b651222 0x200c43a84a70a82 0x162c2a5800910ce) (w 0x2fec3d68afd0156 0x1b34357855e818b 0x6fc0f94501921a 0xd4c209855e8e3b)) (q (w 0x162c2298b130f2e 0x2e543a78b870b22 0x14041998b871626 0x1cd62c5859108a6) (w 0x222425384ef11fd 0x18e459a875110f2 0x78455e873504e2 0x2e54199874f0e3a))) (q (q (w 0x1e7c04883cd0a02 0x1e4c39b877b0f22 0x1c403b84790f2a 0x162c22985ad1626) (w 0x2462c88a05170e 0x1aac353835f16f9 0x24343668b8b1132 0x1d3a280cb870a96)) (q (w 0x6fc0494639837e 0x18e439c879508f2 0x6445ca85010282 0x4a40fc81f700a2) (w 0x114c5898091024e 0x16445028b870b16 0x7845d285e08123 0x22642df82af0e12)))) (q (q (q (w 0x18543aa839f0fc6 0x29fc23c8bd50f2a 0x24e1b2847300ee 0x6f45578b3d1861) (w 0xbbc1a285a90b56 0x291406082ed0cee 0x153c27e84ff0246 0x152c38d87551852)) (q (w 0x30622984790f2a 0x47c0848b0717c9 0x19cc0f082ef05d6 0x102421985bb0b86) (w 0x29fc0388b130182 0x3062d6845300ee 0x140630286090b75 0x29fc28083650181))) (q (q (w 0x3062d6845300ee 0x6443ca87a10c39 0x101c2dd85bf08f2 0x1dc53f80c1073e) (w 0x1bba060c4530b5a 0x2d1462845e18d6a 0x18e61b28a4517f2 0x279c3e58bef0ea5)) (q (w 0x49c09480bf164a 0x1cd65bd88788e3b 0x1c743bc8c130a01 0x6fc31c8735164a) (w 0x1a243478b0f038a 0x16b45948b1305c2 0x7dc0938051020e 0x6440c5812901b2)))))) (q (q (q (q (q (w 0x1aa446a463983f2 0xcf44548b7b038a 0x49c0fb81070c72 0x244229854b0182) (w 0x2ac06285910b16 0x11142a340918f5a 0x19144dc40c18996 0xd04313894e818b)) (q (w 0x313404846398d3a 0x2f44622409182c2 0x5b4621471d8d46 0x1a74380892a8e6b) (w 0x1cdc39a88cc8e6f 0x1ce60b683750626 0x233239ec01b0745 0x162c2a5873517ce))) (q (q (w 0xdcc1a287390a2a 0x24443680ab02da 0x1ce41a688ce8e73 0x2ac436816d06e6) (w 0x10cc47447398122 0x114c57b8791885e 0x232429185910b16 0x22823c9c8851032)) (q (w 0x24b446687930e3a 0xabc33447998d4e 0x1dc36487ed0c2a 0x1c245f6812715b2) (w 0x162c2a5859108e6 0x23323c9c6a70f26 0x162c2a58793175a 0x206c38487990a2a)))) (q (q (q (w 0x2fb42c547939196 0x1a8c622852b0b22 0x1ef430d47998966 0x1e44125879f8f12) (w 0x148c2c8890d0d92 0x1e7a3d0c6ad166e 0x1b242a7824b0866 0x14542c8858b121a)) (q (w 0x1e9c3d088a10f32 0x233c44288c90d5a 0x1f2c31d47998f26 0x11dc58f8bc28f43) (w 0x2c9c20b85210b22 0xa6c38e88a1166e 0x1aac35e87a70476 0x1b7c36e86270d06))) (q (q (w 0x206446488cb1036 0x1a7419e870f110a 0x1fb458f8b008f5b 0x48c09380d900ee) (w 0x11cc40d84b317da 0x105c2178af091ff 0x23fc450892b964e 0x16442c584530a9e)) (q (w 0x1a7419e87ad0a2a 0x1e4c4678799119a 0x1e4e44288191192 0x1e4a3ccc77f0f15) (w 0x2ac048873902c2 0x1bfc37e84ea8123 0x1ce630a86688157 0x1c7445081ef15e5))))) (q (q (q (q (w 0x17fc2fe88c70d52 0x1eb6291858a8f27 0x1cdc5158279137d 0x152c3d688cd0e02) (w 0x17b434586910156 0x206c0ee8c350c7e 0x233a47fc6a91196 0x1e4c47f8a7f9306)) (q (w 0xf5c354871d1142 0x17fc43685fd118e 0x287c27047938122 0x228247fc4a709de) (w 0x1aa40f788ff15e6 0x17fc2fe88c707ae 0x1a4450f80aa955f 0x30d431f85ed0d16))) (q (q (w 0x2abc53f86a903ba 0xf5c43687930a2a 0x2442ff85fd118e 0x15cc00b81d88f27) (w 0x1a4423e82290156 0x199c53389eb0d16 0x30d431f892d0bda 0x2ae1eb86a90e12)) (q (w 0xa9434583590ded 0x1c2431f80ab0bda 0x24aa055c3d70d52 0x2cdc2c5859108a6) (w 0x228429280ab119e 0x232c40d81dd0e3a 0x1aa444288191192 0x18e453385428157)))) (q (q (q (w 0x1bd41ac8505054a 0x18fc2f6868b0dee 0x2f1c33445438e12 0x1c3c157871d8722) (w 0x23343f68b1f067a 0x2c9c20b879108ee 0x162c2c8845308e6 0x22842a188cf166e)) (q (w 0x1e4c055851511fe 0x2324465881b0b02 0xf5c35488851032 0x2442ff85fd118e) (w 0x1abc366409182c2 0xdbc1a28a2a8157 0x1c044df83130c8e 0x22d429588b70e6e))) (q (q (w 0xdca2a1c8691026 0x1f1431e828304de 0x2af422c83cd0efe 0x22c451181c5161a) (w 0x1e4e37285ff0d4a 0x1c044dc8647137d 0xa245fb47ed8e6e 0x17fc2c5828f0506)) (q (w 0x1fb445b88ff9886 0x1e4c2a1858b0a96 0x21a44088813116a 0x24ae18c8bdc8a87) (w 0x27ae14182890ead 0xdcc194834f12c9 0x24ac4f5837514ff 0x149c28c87a70f12))))))) (q (q (q (q (q (q (w 0x17fc5174aaf8d5a 0x4a2517c2890506 0x2f145e981e90eea 0x155414482830bfe) (w 0x260c5578a2f09f2 0x22cc43e88110a52 0xd3c1b9477590d2 0x28144dd8a7e945f)) (q (w 0x21f4408890d1726 0x153c2c884531166 0x24445785ff0b16 0x77c33989ac94ff) (w 0x2ea421785c30b76 0x29fc004828f177e 0x162c2c884530a9e 0x12cc2a188b90eea))) (q (q (w 0x22bc2ff886910fa 0x1fb445b45438122 0x2d2c2c5854b17e2 0x22d437287930a4a) (w 0x22bc2ff88691026 0x1dd60488543113a 0x1c9c1478453179d 0x14945a5858b0b22)) (q (w 0x22743ba88b9166e 0x21a4459887d0a86 0x150e04888af0bfe 0x1dd6434881111fd) (w 0x18fc3f6cb0d1161 0x1c042ff89b90c66 0x1dd445b879311ff 0x150c28a858b0a96)))) (q (q (q (w 0x1dd604888af10d2 0x19a23c9c7010c71 0x3645da86d70daa 0x170c0c581e90252) (w 0xa3c5df8ba9085e 0x114c43e81dd0502 0x162c2a7859108e6 0x12cc2ff88690a2a)) (q (w 0x14542598009116e 0x2eca004c5ff10d2 0x2444e8b4b0e4e 0x1dd445c8a7f0a9e) (w 0x14542c5859108a6 0x17fc40888690a86 0x22da004c091115e 0x7a628a892d0a56))) (q (q (w 0x1d403b87310125 0x24e2ff8a0508a6 0x1e743a98285081d 0x293c5118b2513ce) (w 0x49c09480bf01ce 0x21f44088b950126 0x162c22986e51166 0x7a45c68591140a)) (q (w 0x162c3728bf10bfe 0x24e45781e90bfe 0x22cc43e88110f2d 0x17fc2d68591140a) (w 0x24e457809303d2 0x1bec35286330fd9 0x1f4a0f4c5ff11fe 0x22d400d8011002e))))) (q (q (q (q (w 0x150e282857f050b 0x1c2431c835903d1 0x112c2a188b51026 0x1a7419e892d1742) (w 0x24e4578093116e 0x16b45118b4f13cd 0x153c4dd8a050f16 0x1e9c295858b0b22)) (q (w 0x22cc43e88110d5a 0x17fc00480931172 0x306a0f4c091115e 0x112e2ff8129179a) (w 0xec0478039181d 0x1fa423e809b016a 0xa6c225806b00ee 0x1aec142823b0f4e))) (q (q (w 0x189431386ab0d7a 0x145436f86dd0c2a 0x204440988b503ba 0x1a7445788b310fa) (w 0xa2a04dc70f067a 0x1c9c5d540b58bfe 0x21f44088bbf016a 0x164422983651166)) (q (w 0x22dc04d858b0a9e 0x24c45c88af0bfe 0x8ec3248666816b 0x189c35e86bb050a) (w 0x22d436f86dd0c4a 0x276a145c70f1026 0xe44458891f0c82 0x1fa42dd81710b56)))) (q (q (q (w 0x1e2c2198477085e 0x14e41428b4f13ce 0x204c45a828b0a82 0x1a74459887d1022) (w 0x162c229870f067a 0x288c2d6859108e6 0x2c9420b428b8bfe 0xabc3f4807708ee)) (q (w 0x22cc43e88110516 0xa2e2c8858b08a6 0xa2c44e87271761 0x1644229854f016a) (w 0x7a445b809b0b16 0x204400480931172 0x24445785ff10fa 0x1a442f6400982c2))) (q (q (w 0x2461eb863f09d6 0x1bf4049c68b0dfd 0x18fc61a80910bda 0x2b0a04dc3d70d52) (w 0x1a8c16080fb141e 0xecc1fd40b59222 0xa2e616896483d3 0x2552225c49d096d)) (q (w 0x2b522a1c2ed0cde 0x1b3a2d6c70906b2 0x8fc12085bd0cd6 0xd6456046cf848a) (w 0x1bf638482a50536 0xabc398c1710721 0x12540b8871c8eeb 0x178a38ec70f055e)))))) (q (q (q (q (q (w 0x16ac2fd8b0d08b2 0x18fc5334797838a 0x1e76384863f0dfa 0x1fb627784a717b5) (w 0x100247fc7850799 0x108c2a349bb87ae 0x2abe35e86da94ff 0x2b82558c4530b15)) (q (w 0x18e459e89b904fe 0x2b0e32185f49583 0x8ec4df86270db5 0x2bde00b8b1095b3) (w 0x17b257ec52b0b15 0x2c1e37a8b018d16 0x1e22587c36315a9 0x1e2a58fc5550a9e))) (q (q (w 0x17d2593c5550a9e 0x2cca5a2c64107a6 0x6c5b64b33893a 0x15f44554b4b91be) (w 0x2e3631986f296db 0x2d4a5d2c57d1131 0x14542c54b538bf6 0x2eae23b85909753)) (q (w 0x2eb6152829b0475 0x2ec60c3818305b5 0xe3231cc63906b1 0x193437d4bb3975a) (w 0x2f0e1e284ea977f 0x1a442f94bc5820e 0xf6439e4bc789d6 0x3ec1d1473d87a2)))) (q (q (q (w 0x2f462538910979b 0xdd25e9c6af0d91 0xf5c2714bd58652 0x274c2154bdb820e) (w 0x2f761d383a3030e 0x7622a1c34d0a85 0x2f962f985ed04fa 0xfe22d8c6110b61)) (q (w 0xfe25f6c401006e 0x3ec2654bef8786 0x2ba657482dc97e3 0x2fde0c581c503e5) (w 0x2fe6271810705e1 0x27725fdc4af0749 0x15044834c0f8c8a 0xd8c37b4c1b8c4a))) (q (q (w 0x130c1704c298c8e 0x8b61168bb29863 0x1b6c5748c4705b5 0x293a5d9c6830d12) (w 0x1b3c5ea4c4388a6 0x2f560758a6e8d9f 0x8043314c45893a 0x8061eb863f186a)) (q (w 0xf0c12e804105c1 0xff433184470c62 0x48c1898c48988f 0x1bfc083834506de) (w 0x312631f86a70122 0x2e2a626cba306e5 0xbba628c88915ae 0xdca62ac17d02fe))))) (q (q (q (q (w 0x21e262bc34b1802 0x1d0c0ce4c59973a 0xa5c11d4c5b8056 0x31763318a430542) (w 0x3172606cc0d0b1d 0x18f42ee4c5f8c7e 0x13843ac83c50f96 0x2da625384ef16d2)) (q (w 0x29f4630c0550799 0x1e143e5863d0bba 0x13f433b817f0eb2 0x2da462c8a4f0d5e) (w 0x2e4c5c385ab18ae 0x3142367c6cf0a96 0x1a4c6244b69970e 0x30d42f681fd0d16))) (q (q (w 0x312635383d70c7e 0x1ef2367ca050d9d 0x314630d83b10eee 0x28145b44c63805a) (w 0x10cc5c54b69918e 0x1b3c442832b0da2 0x2e1c35386e516d2 0x162c2a58c490b22)) (q (w 0x12e41258c6296d3 0x1abc30b8a4e98c7 0x222456b86cd0da2 0x293a632cb87118e) (w 0x1b3436886af0866 0x31942fc88850656 0x162c2a58c4916d2 0x2da63728b870b22)))) (q (q (q (w 0x312630b83ab11d1 0x319e036807313cd 0x7f41018693188d 0x80461a85ed0cb6) (w 0x1a9c1eb863f0fda 0x2f3c6338b2483fb 0x8065a784170f16 0x72c0e6875911fd)) (q (w 0x31743198a7d0bba 0x2e2c36483330c2a 0x28145ca82010d5e 0x7f443785f90b56) (w 0x16442c584730a96 0x218c438880310e6 0x1a9c5b4886d1002 0x7f617c85810e2a))) (q (q (w 0xa42100cab10b21 0x72c17542039792 0x734177465b8696 0x1d4c3918b0311ff) (w 0x8040fe4ab18eae 0x115422885dc83fb 0x7f25a7cc0d164b 0x310a0fec1610a56)) (q (w 0x1b442c886af0c2e 0xcac295858b0d9a 0x244218835107e 0x2da62c087150dca) (w 0x1b425c5c28d06e9 0x303662f8bc98c2a 0x3032448c8910d2d 0x1fb440788a70656)))))))) (q (q (q (q (q (q (q (w 0x17e43674c0d8d4e 0x152c60686cf98ca 0x1a9c37282010b16 0x1041fe4c0d88e6) (w 0x294c06581010102 0x1a4c34580910dfe 0x1a9c31f83d70bda 0x287e2598473143e)) (q (w 0x287c2c584530d9d 0x164435386e5181a 0xf6408b87c08d9f 0x13bc5e88b7b09c2) (w 0x162c2a586a7094e 0x29c21a4a1f8a56 0x4a40a580271422 0x162c2298a0d06ea))) (q (q (w 0x2284075852b0656 0x14ac3678591143e 0x160438a81fd16d2 0x52e124819c814f) (w 0x1f3406c82c11121 0x41c2d883d90246 0x152c5bd87ed09c2 0x129c2778bd10b16)) (q (w 0x9c57746cf8d4e 0x4a425e8a6f0092 0x3ac1008c490246 0x21c429586cf10ce) (w 0x29c436880110c6 0x5840fe85810e2a 0x7f63538bea814f 0x1b3e1d680ef0979)))) (q (q (q (w 0x19ac37f86330bbd 0x1b2a448c6cd0d56 0xedc0db4a1f864a 0x2e4018808e94a7) (w 0xd341b74031816e 0x15bc23d85a496d3 0xe4226808e97d7 0xe605980b904a2)) (q (w 0x1b62226c46907c5 0x187c36c4c0d8e1a 0x1a9431f86fc986b 0x311e18481369887) (w 0x2b8a4d5c3131355 0x18542e44ae38d5a 0x2a8e02d8aa298cb 0x16ea633c6210cd1))) (q (q (w 0x2e82634c5ab0c2a 0x191c566838d0caa 0x1c1451546559456 0x2b6c1ac838e98d7) (w 0x294e1dc8a5298db 0x31be38b87710761 0x31c616f8a0f036d 0x171a639c4a90999)) (q (w 0x171a63ac6230362 0x126426c4c778b5e 0x31ee52984c698f3 0x31f607e80fb0f71) (w 0x285232ac6390ca9 0x116c2304c7f82c2 0x118625384c488b7 0x32060b882a30715))))) (q (q (q (q (w 0x320e27983b70989 0x31ee16f84f318f5 0x19a2642c53d0dbd 0x15342c54c878922) (w 0x28441ba4c898a32 0x12442d24c8b8652 0x12e2647c4f1191b 0xbaa27ec4f909fa)) (q (w 0x136a648c17d02fe 0xe741cd8c938222 0x325e29884b6992b 0x12ea64cc399073a) (w 0xe641ce8c9b81e2 0x2576179895c993b 0xe541c7830b12f9 0xe641ce8b1c92fb))) (q (q (w 0x22643568894993f 0x1684650c70b0e22 0x32962d786969947 0x329e26280410991) (w 0x1642654c1610245 0x148c5ce4cab82c2 0x32b60748122973b 0x5b40914caf82c2)) (q (w 0x252607589489963 0xe74659c2b50ced 0x59c2c54cb5873e 0x32e632386fa996f) (w 0x32ee43c8c9d1099 0x226265ec69b0d3a 0xe7433b87090d5a 0x2e7443c4cbf873e)))) (q (q (q (w 0x22242fc85dc9983 0x226437a86330c7e 0xe741cd86770d5a 0x19da661c885073e) (w 0x328e1cf839d1946 0x21f2662cc9910f1 0x33262768cc7992a 0x21e45aa86a30992)) (q (w 0x332e285850f193e 0x333624884f10b39 0x1314066804101fd 0x333e285850f0992) (w 0x328a668cc9310f9 0x21e466482b502ea 0x1434665884d193a 0x32fc6614ca38a16))) (q (q (w 0x19e434d869f112a 0x334e35389329997 0x21f466584ef199d 0xad464e8c9510f2) (w 0x332e2868511058a 0x334e3568cd31131 0x21f45aa86a31711 0x143c5ce8c9510f2)) (q (w 0x13bc43e4b898a16 0xe6c5aa84c9138e 0x252443c4cd5873a 0x1a74496889919aa) (w 0x332c4268b89112a 0x2204285850f0732 0x27544264b899946 0xe7434d869d10f2)))))) (q (q (q (q (q (w 0x149462c4ca3912a 0x13bc6684ccb90f2 0x132466ac39d0736 0x336619182ca99af) (w 0x2d544268cdb856a 0x89c3c64cdd81b2 0xd2c1a68347047e 0x59c1b782c906ea)) (q (w 0x104c44688050646 0x337466b4413856a 0x142c2878ca31996 0x226449888889947) (w 0xdbc2dd834d0bf2 0xe7c1cc888f1012 0x97430a861f110a 0x1c3436e86d90626))) (q (q (w 0x332e285850d0a22 0x220266ec1ab05c1 0x328e44a8ca31996 0x332e38684970b45) (w 0x225465e815f1945 0x21e2651cb8910c6 0x1444661869f0dc6 0x1c1c15a86790a1a)) (q (w 0xad433b86ad1132 0x1446651839f073a 0x144442686a31989 0x2d8466745119946) (w 0x143c64c88791992 0xe5c2888ca30a16 0x29439745118266 0xdbc1ba834b014b)))) (q (q (q (w 0x16440a48b931916 0x22040b3852b0656 0x2e244318ca30a22 0x101c001888d100a) (w 0x2941ba45118256 0xcac2c881491916 0x2234402852b02ce 0x90a052c4070006)) (q (w 0x179c44482438d4a 0xe7c206839b0c7a 0x201414689f31132 0xf4c2f6472f911a) (w 0x2d86352864b13e7 0x4da5c4c5ff0b7d 0x1bd2651c2bf0582 0x271a65ec6a50c7e))) (q (q (w 0xdba661c39d0736 0xc045c84cc582ce 0x1eea180c39f073a 0x120400d4ccf8d52) (w 0x317e3528c5e99bf 0x3386322856d0df5 0x338e00d8011072d 0x3dc66c4ce58902)) (q (w 0x132a673c2b519b3 0x242c44c4ce9876e 0xe640ca8b8899d7 0x1a7c6744ced873e) (w 0xf5c2d78be499d3 0x22244428cef8d52 0x33c641a85fd0bfe 0x24ea679c2590369))))) (q (q (q (q (w 0xe6c5a8493b8d52 0x12346724cf5873e 0x25f64be82d899cb 0xcec5048295158d) (w 0x25f6447880912fa 0x33de0d582f305b1 0x1a742888ca305c1 0x2e2441a4ca3867a)) (q (w 0x33ee1cb81a919f3 0x33f60c5839f0732 0x34c16e82f319f1 0xe7c1cc888519fa) (w 0x33e60c5833d0d3a 0x33f635483d717c9 0x33c467a8cef1111 0x33dc41a8c9510fa))) (q (q (w 0x328e19e8ca319f2 0x21f42778a530995 0x33de5ce8c9510f2 0x1c2c1ac8569177d) (w 0x1a5c52686c50476 0x33d444485af0d52 0x1444447880919e2 0x220466386c5906a)) (q (w 0xe5c06a80d319ee 0x1a840d981b10356 0x25f2526cca3112a 0x2efe179897d82ea) (w 0x2e261cf83991711 0x334a5dfc713177d 0x1b3433786ab197e 0x32542c5887d0a96)))) (q (q (q (w 0x2efc440852b02c2 0x2efe17982dd0626 0x2e74440871312f9 0xbcc5df86a310f2) (w 0x22140698b89106a 0x62c526888519f6 0x328c44a839f0732 0xf5c2488bec92fb)) (q (w 0x24444888109e2 0x17fc6498cf510fa 0x311c16c82f3106a 0x22141ce839b072e) (w 0xaac179820c949b 0x2af441a81bd1713 0x22141cd85f919ea 0x13bc6608880977f))) (q (q (w 0x2efc444893b09e2 0x3540688cc7112a 0x311c1704a4d949a 0x4da5dfc695095e) (w 0x1a8462382e1057e 0x1444651897d149a 0x21e41db8ae4988f 0xcec3628881173a)) (q (w 0x34c16f82e105e6 0x1a8444a8bbf188e 0x1444651897d149a 0x25f62b886fa8d8b) (w 0x21e2362c6c5198d 0x1b1406c8b550976 0x1bea362c399073a 0x10d2526c6450afe))))))) (q (q (q (q (q (q (w 0x4a40a385910146 0x22040b0893f0332 0x103436e85150a7a 0x327443c88850006) (w 0x1a6c1b286c7184e 0x224c1898331112a 0x1aac64e887901d2 0xe7c1ce82b50cee)) (q (w 0x1036362884d0256 0x189421acbed17dd 0x2efe643849109e2 0x1a6435c833f0db5) (w 0xd6459d4bef8c5a 0x223c404870517de 0x4dc0668cd697df 0x129c34f86dd0612))) (q (q (w 0x325443e8c9d10f2 0xe743558676988f 0x1d0c0cf4ca3873e 0x22c4e4873303c2) (w 0x164419680a30dd2 0x4a416581450b16 0x22040b0893f0cee 0xe7462385150a7a)) (q (w 0x4ac203839f0006 0x21f45f788990b66 0x1a7c65180e9192a 0x309c15a8c9d10f2) (w 0xb2a045c6c706ca 0x2254051c0e90662 0xad4206808b028b 0x22e28886c5109a)))) (q (q (q (w 0x2204353870714f5 0xd2c1a680a51132 0xbec187830b06de 0x3409b815f0656) (w 0x144464a887d0256 0xc3e44a808b10c6 0x21e41a68cc919d5 0x57c1958c9906de)) (q (w 0x35464a887d0ad6 0xd2c052440d81a2 0xcac295836f1726 0xe5c206888102da) (w 0x22c431812b061e 0x90460840a5912a 0xdcc1b785c10602 0x101c1cf8399100a))) (q (q (w 0x6ac11d888504be 0x13b458e88788257 0x337a180c399073a 0x1c3436c859d0c4a) (w 0x145429e8c58861f 0xc042728683061e 0x354663888f0ad6 0x1444052869d01a2)) (q (w 0x62c0d1812a861f 0xc4c16e82e105f2 0x218c447880906de 0x2e9466a890a8257) (w 0x21e4095834d1132 0xe6464a887d1292 0x218c0af869d0d8e 0x22c18788810262))))) (q (q (q (q (w 0x34406a80cd014a 0xad448a40d381a6 0x4ae34d8ac881ab 0x34c098c0d51099) (w 0x3342069c08b10c6 0xe741cd8ca709da 0xc3c2538cd0861f 0xe741cd869b0a7a)) (q (w 0x6a417c430f872e 0x1b62203c2dd05c2 0x21e2206c5150c4a 0xc0443e46c5993e) (w 0xc3c3624301992a 0x2522187c0d3014a 0x2d5420346e98732 0x4dc18683090262))) (q (q (w 0x21e434d88630a22 0xe5c18788810dd2 0x22e052808b01a6 0x1692052c6b91851) (w 0x11a427340d38906 0x1114265413189ca 0x30426443098992 0xc3632186628183)) (q (w 0x3392187c28f06e5 0x1ab44aa4407911e 0x21f2374c8990a23 0x14ec263473387ae) (w 0x2fbe0b985a4963b 0x311e270806709c9 0x2e921efc3df09c5 0x171a5d2c54b0a22)))) (q (q (q (w 0xedc2e24ca38c3e 0x33061568666997f 0x2b92664c111024d 0x2e9444a4ae5894e) (w 0x2d7e34d8b5e99a3 0xfe266bc4a709de 0x15ec00b84890766 0x21e427789530a1a)) (q (w 0x337e44783d9193e 0x22a672c1bd05e1 0x22e64a887d19be 0x143e287850b0991) (w 0x1d7a66fcc950011 0x145464a887d094e 0x15ec4a9475f8b16 0x33c628a8a1699d7))) (q (q (w 0xdca67cc4ef09c5 0x1a6461a4cfb82c6 0x33fe64e8878986b 0x3406341868d188d) (w 0xcac681c15f06dd 0x254a683c34d1a0b 0x14344cc4d098ad6 0x266615586688a1b)) (q (w 0x25ca685c1ab05bd 0x1741d24d0d81b2 0x26c401a83f90956 0x124443283b71906) (w 0x1dc0944d0f9012 0x5cc5dc87e29a23 0x1f8e687887902b6 0x225464c89b110f1)))))) (q (q (q (w 0x20d40d585c70c3e 0x1f8e35083010fc6 0x1c1c43186e91129 0x169c2a587130e1a) (w 0x5c20346e98b3e 0x326624886e8880f 0x3262687c3b7098d 0x21e23f1c3010fc6)) (q (w 0x1f8c3488c9f1906 0x15a42ce47e38d42 0x1c8417d823a9933 0x198c3a082a1052e) (w 0x924319826b033a 0x16ec2ee85e30c2a 0x17e467a88350b7e 0x325443e89bb1112))) (q (q (w 0x201444788090736 0xe7c1cc8003111a 0x1322001c491058a 0x1b143518b550956) (w 0xdc03e86c5872e 0xc043f188850006 0x21f4253893a806f 0x49c6498879020e)) (q (w 0x17fc67a8889193e 0xc0358037106a 0x1f8c442839d0736 0xc0424886e902b6) (w 0x7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1013430875659345987),(4,1026920227353051177),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(16,2213753418328215461893),(24,62871669684270893737582734),(28,66800826099900788803485832),(29,125355601207437),(69,1269827),(72,9408947490108697403542),(73,9408947493957323702462),(77,1148544913472413864),(81,8389042226),(82,1153061709319946415),(83,42706561135994198513929986870315065430),(85,68725651497020),(90,534854480019640030566500548755),(96,623995532539951399431013286036),(98,9445881522749001416911),(105,77379554490087314904318097),(106,532533),(141,117658147283078),(149,9335065929974743187604),(152,9076770979996205965462),(161,1098999269787607188),(162,138542961827890),(165,10773389459995748507652),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(218,810742502202318980),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(231,10847144907794660253702),(236,95668787273862),(237,126455515504774),(244,7969952820926124441736),(254,140203236540631),(256,53332488609824),(257,262460819560873139399983120400),(275,14794766160564486242338),(278,348489689927560832770705582666244473290914),(289,1148555359436914878),(297,9445872477612233072813),(308,3355828239),(322,981902380337037398),(325,172881056573550245101896349177195809570850),(335,70729281728435107755532450),(337,8633945523490613641361),(364,846777897163456660),(369,69827377741886),(384,15101272131),(388,9002984002601856114836),(390,1062976519612530863),(391,292768063391268881),(428,9408893426020367302818),(459,80273342496835),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(471,1459212463857246212),(472,1459221259950268420),(481,1026937276964839556),(486,1468220762757849094),(487,1468229558850871302),(495,8191327264457945694343),(497,1035945575865442438),(515,70730462464188607576506435),(518,9445872513900344877149),(519,184724061036560),(521,4575346526364946145333),(523,15053020595190753755202),(525,923326993851793540),(528,932334193106534532),(531,986377388634980484),(533,119860593524899),(538,8412688191693260423366),(548,108313439215748),(549,50583642480708),(550,1035950524204638342),(557,38387453479846891496267846),(559,9445602264933595545769),(560,9003002018649968648388),(594,14757800630218742456338),(611,990910679573102740),(615,633902378470181063332981915796),(625,999917878962077846),(628,123709488226454),(638,52232909922324),(640,58830852235332),(646,9445746396066468855963),(647,9002997515050206584980),(648,69827377741889),(673,69825297129494),(710,1004356049392238624),(726,77078097852481246535712930),(728,15436906723),(740,129757741613220),(743,172881056695185275556332245608118544809988),(752,69826370846779),(781,1639370194458083372),(782,1639378441399271468),(792,1135037413527748780),(796,633902378470221583083768291490),(797,1648378493358686254),(798,1648386740299874350),(807,1144045712428351662),(810,42540468506038256928253707669537726626),(813,56629211316271),(832,1153060608666992819),(859,14499708363666732302394),(866,8117540269466510721091),(871,55531511914501),(879,1153060608667254972),(881,68725181423666),(893,1153061708313116862),(894,77078097870502242115002530),(907,14351864145614343290884),(908,53332018872340),(909,14499438098204019703812),(910,9335106449725327687825),(911,1139536614974136484),(912,14352044302795457003554),(913,14942159955973048942596),(914,15089733908562725355524),(915,3837377681477190950989),(918,3252489),(919,340319256851791300714470800967283742392337),(920,9445602264933595480209),(921,127006948376643),(922,68725986828336),(923,1148557007965880501),(924,140751448440941),(926,70730204196258027511496836),(927,3318043),(929,3252517),(931,3350821),(933,3252519),(935,14499618255385133416482),(936,14352044320389790793794),(937,14610298719827390726178),(938,14499618272979467206722),(939,14905446625006743552034),(940,15089914065743839068194),(943,73752334192226639513411616),(944,1004420927289540672),(945,3350833),(946,3187007),(951,129202415255684),(953,3219781),(954,1153027620231151761),(955,3318085),(957,3187015),(959,3252551),(960,3285319),(961,3318087),(963,14794766178158820032578),(964,14942340130748496445506),(965,14610298737421724516418),(966,14757962780698666025018),(967,15053110685878018850874),(968,563000536661106765),(969,140204712566957),(971,56631627472937),(972,12064648055249806393410),(973,3318097),(974,77078097852486195143516322),(975,269902968788186869195566759980),(976,1837529677708247086),(979,572024229395554336),(980,3318111),(981,80273342496803),(982,563003286044188704),(983,3252585),(985,80273342496875),(988,756685010740740136),(989,1108016365720846551),(992,1026900988382969956),(995,954843394345042004),(998,864771401797632064),(999,1134987379439861884),(1000,1143994578694602878),(1001,963850593599782998),(1002,1035908187637710950),(1003,1008886589873487968),(1005,5192928284428055208616731950260389),(1009,1031448024491401283),(1010,810728206269186100),(1014,127008492937429),(1027,3984965149811403989012),(1029,2150098842092411620113824656441348),(1043,17613609731752801004877586598912491526),(1051,3984965149812410720297),(1063,3837377668281373466665),(1074,1031448024223228040),(1085,604183654732200676539210301577),(1087,1031448024222597253),(1089,35737685065760),(1091,9408893443614701092999),(1093,77380587633871627382128813),(1096,42374132388109497791028127430919815206),(1097,4026966036),(1099,73752924434039987212812435),(1101,73751264213560905203613829),(1137,463924093772251215),(1138,46732801212438),(1139,51682885672982),(1140,563009333223923780),(1141,572008835561603134),(1142,1103494072113733764),(1143,5704745013),(1144,9408812373322977894598),(1145,468430990793293846),(1146,69825297104947),(1147,130857387319462),(1148,5838733332),(1149,1153061708313116883),(1150,8254898198),(1151,56628204453895),(1152,1013432525396541492),(1153,51682885394454),(1154,4161183766),(1155,9445881522748330311893),(1156,50583374045204),(1157,9408839395470833500310),(1158,69827377725500),(1159,9002984002601855647877),(1160,972894631594729605),(1161,4026966066),(1162,4362510386),(1163,126456656355462),(1164,1067452076055625780),(1165,1067469668241670228),(1166,1134995625105686592),(1167,1053948428495978658),(1168,495453140528439366),(1169,9408979022452780179644),(1170,51682885673030),(1171,633891797232867035848850964520),(1172,12950091770787864870978),(1173,572025876515348512),(1174,1148557007965921461),(1175,1148541614803321025),(1176,77380661348783180349800610),(1177,9445881521099733975233),(1178,9408839382822355648654),(1179,1139544861513105604),(1180,1108012517094514854),(1181,1040450275608510614),(1182,69827377872990),(1183,3557064724),(1184,9076811512942943682710),(1185,69826371108947),(1186,968383332164452484),(1187,572010484829126688),(1188,6510256196),(1189,9003002018649834406093),(1190,69827377872958),(1191,9445881522748867313852),(1192,6863004042621361627236),(1193,122060287959175),(1194,69827176415297),(1195,9408979022453115945148),(1196,1026943867390058592),(1197,990910679573176468),(1198,9445602263833614033056),(1199,1153060608197492924),(1200,11207688242),(1201,139104663273524),(1202,2150158270771006118241827568320546),(1203,9408915966558156980386),(1204,9408979019702189138082),(1205,9002970478057333629075),(1206,1153061708178522287),(1207,9445872513898734330044),(1208,9445872513898734166197),(1209,47834460618772),(1210,9445746397716005191887),(1211,9445881507354093748431),(1212,118761014739080),(1213,122602056712224),(1214,1153061708313141438),(1215,1153060607593390268),(1216,1108004270019068039),(1217,69823350833184),(1218,468430992873914404),(1219,101166412488840),(1220,1153060607593250925),(1221,69825498669118),(1222,1153060608801546448),(1223,9335052421375286984858),(1224,77380587521269540660576461),(1225,382843355748802580),(1226,1148557008301629628),(1227,9445881507353825247392),(1228,1153051260939149481),(1229,1040432680804884615),(1230,1144045712428294318),(1231,1071980420332527792),(1232,1153052360450875589),(1233,1153060606787821737),(1234,869295894495019144),(1235,74357940935342691024781490),(1236,118760409800713),(1237,121508719468666),(1238,69823350849574),(1239,74357940935341590908985522),(1240,125909249728676),(1241,45633759518740),(1242,13540387581146570522690),(1243,274854729019115366590001463342),(1244,9445881522749001547998),(1245,1040450275608494216),(1246,2150098843603384418178676142686212),(1247,9335106447525834768546),(1248,4026966052),(1249,262473514794756239832709087236),(1250,4612154448317260341284),(1251,572010484829143110),(1252,4161183782),(1253,9003074083391570092201),(1254,69827377856604),(1255,69823350874150),(1256,54431530385428),(1257,76473634987712128990462130),(1258,53332018872373),(1259,9445804942310728138925),(1260,5838979110),(1261,140753461969069),(1262,77380550686334786272362700),(1263,1148555905367113890),(1264,6308945990),(1265,114905475416096),(1266,73752924623181822760534108),(1267,14647012050793696116740),(1268,414377898519330836),(1269,122105418783587037975224354),(1270,22542136033297),(1271,74357940935341591244529842),(1272,563000536660975669),(1273,1108016365720846543),(1274,10133700628),(1275,563017029805252677),(1276,81919790981188),(1277,70730683680981960566825122),(1278,5704687652),(1279,6644285478),(1280,9408965512754617892927),(1281,563009333223923732),(1282,4612154448320146317389),(1283,10804690952),(1284,8633945525140149616802),(1285,68725651431484),(1286,563000536661000252),(1287,9002839869819446468756),(1288,68725651152941),(1289,572008834085142566),(1290,53332622876704),(1291,6510329948),(1292,9408965512754617868478),(1293,1148553160883396798),(1294,75566940623001157109170323),(1295,563017030878896181),(1296,963849490866184201),(1297,2751725575),(1298,7121298999747529801873),(1299,9999482902),(1300,10134659104),(1301,9445881522749001547966),(1302,12818104342),(1303,571992890025566240),(1304,3557081110),(1305,47833453740054),(1306,1031448573777313925),(1307,29139205685253),(1308,68725651243059),(1309,563000534983155732),(1310,29139205799955),(1311,9371909852130196578344),(1312,8191318243511641424006),(1313,1148553160883421371),(1314,141295700901952),(1315,53332153114644),(1316,8191075027140792705166),(1317,9076811516241478590614),(1318,140754602811582),(1319,311992929939422362203222278210),(1320,292766963879641105),(1321,959375034069352613),(1322,1008885487810977801),(1323,9445746397715198877729),(1324,8302025743849005645984),(1325,990910679572709445),(1326,9002984003701568995476),(1327,4362567728),(1328,8389140528),(1329,486445941139071012),(1330,77380661263193894158614688),(1331,140753461944496),(1332,4058752127208035762198),(1333,5192928278684144909916849378164881),(1334,7674638264415596716168),(1335,68725181661204),(1336,1013428126947508360),(1337,74357239914028594649227462),(1338,9076811514592278274246),(1339,869298644079460476),(1340,9002857885867424759829),(1341,9445881521099733999806),(1342,495453140528439334),(1343,1135030266232430796),(1344,68727664713788),(1345,69827377668156),(1346,2576140873485644109582156943425570),(1347,3837386685926659637270),(1348,9445602264933327036576),(1349,9445746396616225038496),(1350,9445872500154570481824),(1351,77379886400860857776226464),(1352,9445746394417134698656),(1353,9445746394417134690464),(1354,1076417492459208774),(1355,68009752068147399820951688),(1356,846777897163235461),(1357,1108012517093662791),(1358,68725315903508),(1359,77380587570812985120686244),(1360,9445872513900345073852),(1361,1108012517093875847),(1362,1022420481855627428),(1363,1022418282630906004),(1364,140753462108336),(1365,1148548762367180966),(1366,9408852906269715513494),(1367,9445872510601272983739),(1368,17614360195764927892965315670666526724),(1369,8449437547608159715461),(1370,109407715909714),(1371,9408852906269715611798),(1372,9408965512753543241791),(1373,69827377725505),(1374,468430992873930790),(1375,8781650092566125265041),(1376,5192928284428498115144628307402914),(1377,1108012515215138982),(1378,123709555261576),(1379,633896030576466285619334971554),(1380,76473561115161943271424148),(1381,454896551270432809),(1382,9335106449725394895010),(1383,68725181661237),(1384,1108016365720871110),(1385,1040455223477338247),(1386,77380661402821425928437922),(1387,1135033556780195901),(1388,5192923331761572821916468500611234),(1389,9445602261634590810272),(1390,9261364533069014925476),(1391,9003002017000365129797),(1392,633902378211967181993612247202),(1393,131400163369022),(1394,1098996520874180756),(1395,74356907868128918664118280),(1396,9002857885867424759941),(1397,1747442840008957956),(1398,4612172464368527310884),(1399,2150145892881844370974053398265860),(1400,6174711876),(1401,5704515592),(1402,743151119899574340),(1403,70730204155725630730969234),(1404,9076766473646993752159),(1405,9445881522749001416894),(1406,68725987065888),(1407,5192923329947593733634870962725032),(1408,1130538762374013126),(1409,1787965338231693316),(1410,495453140528414761),(1411,77380661402830224773333190),(1412,4685896383670841393178),(1413,2751725573),(1414,495453140528439337),(1415,77380661402821424921804962),(1416,108312969494662),(1417,57177826205731),(1418,7933045805483725848723),(1419,968371786755506323),(1420,6174711890),(1421,6510256210),(1422,8302007727800557535380),(1423,122408425186410819356295234),(1424,53332018855968),(1425,490942942623146004),(1426,468430992672694351),(1427,119688342092277903713206338),(1428,134702322122836),(1429,4160929811),(1430,507923),(1431,3833684932140026570734883171827778),(1432,10805764116),(1433,53332421550148),(1434,69825498669088),(1435,572010485097603104),(1436,140204712845502),(1437,1153061709319692478),(1438,9445881522747390746814),(1439,5570543638),(1440,9408965512754617835710),(1441,9445872510600199241915),(1442,135255434059942),(1443,140204712845505),(1444,28110329521906399559434246),(1445,1144034165945630846),(1446,35737349496864),(1447,3837386691975785865248),(1448,468430992672604201),(1449,56631627399209),(1450,959366236432547907),(1451,1153061708313116865),(1452,1153061705292308575),(1453,77380587633871627382005948),(1454,1148536666665402575),(1455,1139529467276443853),(1456,140203236540623),(1457,14942159955973250269188),(1458,981897982156210240),(1459,8523227183),(1460,69823350931488),(1461,27490542338055),(1462,1004420928631717972),(1463,25390246427773483916345350),(1464,936845490254913671),(1465,121501739794452),(1466,1148524020469465248),(1467,76775201828339497806086180),(1468,125351574175779),(1469,1108007568553975958),(1470,9408965512753543913662),(1471,563003285440167968),(1472,16912310332),(1473,311992928795602618697247981602),(1474,9445602263833278414911),(1475,8389484636),(1476,869294245227577508),(1477,292766964148076561),(1478,131400163115070),(1479,6571768138067424790125688861827108),(1480,67076786634811),(1481,68725651284027),(1482,8389361723),(1483,9408965508355497582782),(1484,9002984002601856040981),(1485,69827176046639),(1486,68725986992195),(1487,69825296998447),(1488,9408979022453853921468),(1489,3288719382),(1490,1004420922792763457),(1491,77379960255384546129690686),(1492,121502545199136),(1493,436899746557460497),(1494,1053948428160475298),(1495,9999482888),(1496,1098981675520925859),(1497,5192923330854878430184998568370344),(1498,7084396500551491420308),(1499,1108012516356300950),(1500,46731995906065),(1501,69825297104955),(1502,37480722203628425615786028),(1503,633901773084934051783094354096),(1504,58830852235300),(1505,9076798001593969721415),(1506,9076798001593969074199),(1507,74357461301979076122427542),(1508,130300517253180),(1509,8634103167071704154212),(1510,64382642513860942950875268),(1511,32039854998555396720312336),(1512,972895731307683973),(1513,68726725247067),(1514,8389304402),(1515,468430990793400358),(1516,1148557009711120606),(1517,1040453574210543639),(1518,42041825443638678169279933591151755396),(1519,225202523840102409),(1520,77380587498732848476881044),(1521,27491079413798),(1522,9076838540037124849798),(1523,1148557008100319422),(1524,1139542110049312935),(1525,1153045214162182304),(1526,118761216065669),(1527,9445746397715736690833),(1528,73752444949314404689027219),(1529,4612154448320146350157),(1530,57177356394504),(1531,743151120033382441),(1532,8191327264457340993574),(1533,968389929234120836),(1534,1148524020469465233),(1535,468430992672219143),(1536,468430992873758767),(1537,76170185763930494244798588),(1538,1148556459484610662),(1539,46731995906053),(1540,486445941273698340),(1541,2150185509683442860682403876225028),(1542,9335178535360133865692),(1543,633902378433328114178943738060),(1544,307042075775525141743355133986),(1545,1459212464192790532),(1546,8523702366),(1547,1135029716073300092),(1548,633902074024950215651345022992),(1549,1153061709319676109),(1550,12818202662),(1551,1153061707843240112),(1552,486445941273698372),(1553,468429892825489444),(1554,2150158270771006118228631750754308),(1555,141295566217280),(1556,1153061709118619823),(1557,8523358243),(1558,69825297129531),(1559,1153061707843354814),(1560,604181540181999570305777287332),(1561,972895723387936791),(1562,1153060609606852828),(1563,468430992873545735),(1564,9003002018100078477460),(1565,108864805675144),(1566,103908211408928),(1567,972895730300346391),(1568,65289927250907729248911380),(1569,9408893446911222489250),(1570,8389353557),(1571,9076798002144061571207),(1572,563005484933226573),(1573,743153319124181060),(1574,292768063793922070),(1575,3837107435808439205893),(1576,4021840609817492029444),(1577,1144020420103487504),(1578,286742),(1579,3837386693622905561120),(1580,14227832899),(1581,14646949005897947717653),(1582,5172623587370298549439398805840034),(1583,631420755293017883389604470946),(1584,1468220762757849127),(1585,269901155104287026273338302525),(1586,125907236061293),(1587,1153047412648550576),(1588,1067410293204492356),(1589,9408979023553499766974),(1590,5192928278684144909916850653249696),(1591,247610979993596671374374518788),(1592,604183654732200676539210301572),(1593,9003002020299101733012),(1594,1099004218327867565),(1595,1099008066954502308),(1596,116004785676310),(1597,40546017958358755124090371955005653140),(1598,7859128219301800099880),(1599,6510329941),(1600,579414276066963901516975718545),(1601,9003042555994752852178),(1602,9445872506202488479932),(1603,140753327890608),(1604,563003285842878496),(1605,563000535318634528),(1606,1153045214564909216),(1607,1153045214564901024),(1608,507939),(1609,5839142982),(1610,712771),(1611,68725181661252),(1612,77380661308244735987212496),(1613,46734747664437),(1614,5704802357),(1615,696387),(1616,1157548812245360707),(1617,1139544861513105572),(1618,75566940623003906559590578),(1619,9003002018649834406021),(1620,6509740052),(1621,6510313552),(1622,3557031958),(1623,6509994006),(1624,53330676203540),(1625,67076786634805),(1626,8187830325),(1627,53332622934081),(1628,1153061707239112879),(1629,14228553795),(1630,1153061709118496990),(1631,1099008066820260053),(1632,1153052360450580625),(1633,69825498636355),(1634,53330676531260),(1635,1753155),(1636,5838733320),(1637,9335065933273747423377),(1638,1153045214564942039),(1639,130857387704535),(1640,1135029716072816705),(1641,633900866169163363829958008899),(1642,14564368451),(1643,139102651064525),(1644,46733606690866),(1645,4362510356),(1646,73752924452054386326446228),(1647,1026920227352895529),(1648,1153061707440578750),(1649,8634058124478225891395),(1650,11207688214),(1651,5704785973),(1652,1031443076219551892),(1653,118761685901447),(1654,55529833930793),(1655,1040457422433747078),(1656,14831853662),(1657,1067452079008948356),(1658,57181517406249),(1659,4949427930097516535771718633660483),(1660,999917329072046230),(1661,35738289045521),(1662,1040455773166305414),(1663,14227628085),(1664,1130525566757953671),(1665,4362584124),(1666,8389140542),(1667,8523849793),(1668,123709555400839),(1669,73752924434039987816964244),(1670,81919455436868),(1671,1031445275444158612),(1672,22542136016913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753601,get4 s2753601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22241fc8c930e65 0xe6c41a85ff19ea 0x1b1201bc491073a 0xdc201807d0102) (w 0x221418084910006 0x1a9c53d40038fc6 0x1b341a288990d56 0x56c195836f121a)) (q (w 0x225464a887d0b32 0xc28a8c590a7a 0x1b1635e8bac806f 0xde01b817510c5) (w 0xdd2374c01719c5 0x187c557473382c6 0x120444784068fc7 0x145429a8c58880f))) (q (q (w 0x101e2208406955f 0x1c1c44a8abb1131 0x21f2671c5150e1a 0x316426b853d19a2) (w 0x152c28a839d0736 0x2abc2038ce30b4a 0x21f454986e8955f 0x101c2d2854b09ae)) (q (w 0x1c4c62c85350a76 0xe6c01b8aaf10c6 0x1454180839d111e 0x223c37440038006) (w 0x101e13a8664806f 0x172a374c4ab19d1 0x15bc2cf4aaf8b5e 0x2a8634c8aa098b3)))) (q (q (q (w 0xdb265dc0031975 0x15ac43e4cd1869a 0x119423386fa99c7 0xdc2548ac89a27) (w 0xd641658d1301b2 0x255c12e84430626 0x223c404869b120e 0x244a4abc2b5028a)) (q (w 0x345636e8ac98626 0x226435688950d36 0x255e35582b512ae 0x255c48ac91510c5) (w 0x338a4abccb5056a 0x255e4ab859d192a 0xc044ab8ca11229 0x213465a8cbb056a))) (q (q (w 0x14f40a243018006 0x213415a8cbb0602 0xf4c1fc40038006 0x1aa41eb85f4828b) (w 0xad41a682ec8603 0x255e2b88bee922b 0x19925f7c3250591 0x185441a86330556)) (q (w 0x17e42dd8cf50bba 0x32861cf83990736 0x187c3f18bad0cd1 0x1fb44448ca1110a) (w 0x16442c584730a96 0x223c404851502c2 0x21e464a887d0d36 0x32860018881193e))))) (q (q (q (q (w 0x192465dc47d0ccd 0xdc5d6823b19c7 0x1aec35e86270c4a 0x202465086dd0dbe) (w 0x327c43c869b111e 0x345e23386609943 0xad44894d198cd2 0xc4c19e884d1227)) (q (w 0x218c44a8c271942 0x1aac2a58cd29943 0x14ac0b086cd0b16 0xc4408c9510fa) (w 0x346e650886319a7 0x1be435f8cd50181 0x1a8c25386c706be 0x21e468d8331109a))) (q (q (w 0x14ac2c5854b193e 0x21f444c86a702c2 0x32840018881192a 0x18c49a4d1d90c6) (w 0x2d54091810709d6 0x21342a58d1d01b2 0x14ac19881610b16 0x129c431808b1a36)) (q (w 0x22643538c9f10f2 0xc4408c9510fa 0x2bf444049359942 0x22042a581610006) (w 0x5844404d1b8006 0x6c466f4d1d8006 0xb74179883519ee 0x218c669831305c2)))) (q (q (q (w 0xacc64a887d094e 0x1a8c1cf839d0cee 0x24d43568cb5109a 0x21e400188811942) (w 0x185432f4cd3993e 0x1644364863308e6 0x48c173852b129a 0x19dc68e8cd301b2)) (q (w 0xe7c1ce89350d5a 0xb9e65080031102 0x2f4249accd512a5 0x2c541cb8cd399aa) (w 0x2134159893516aa 0x1ab468d8cb50cee 0x129c17387091132 0x218c6508c9510fa))) (q (q (w 0x21e4045839f073a 0x1c0405242e7993e 0x22344028202814b 0x24d63808ac08407) (w 0x2b0664f8cd310f1 0x2b041cb82c11629 0x21e4253808b16aa 0x141400b4ac1993e)) (q (w 0x7542648309168a 0x222466a86a90fda 0x6ac44285bf0bf2 0x1a8c1cf8399111e) (w 0x33a258ac18b094e 0x2c5441a8cdf19aa 0x21e425380031102 0xffa58acac1193e)))))) (q (q (q (q (q (w 0x6c45298cd507b2 0x327c43c883519be 0x2d1656080031102 0x17e44448cd51275) (w 0x2d140d588850b7e 0x32c4094810700d6 0xe640c58b1501b2 0x2204173816d073e)) (q (w 0x327c43c84a70006 0x152c6808512873f 0x16442c780370a2a 0x25e4200847308fa) (w 0x22c66a83d900fa 0x21e425380031102 0x2204173816d193e 0x311a01bcac10006))) (q (q (w 0x26c43af86850a96 0x20d466f8cd5076e 0xb9c0b6839f006e 0x129c35180031102) (w 0x331c5608c9f10f2 0x22043638412806f 0x6f4397408b8006 0x62c11f820d0406)) (q (w 0xb241a2834b0502 0x1ac45d2836f06ea 0x22c44a83250d5a 0x1aac1b282f502da) (w 0x220464a887d196a 0x213415a82e70006 0x224a001c1dd006e 0x2254674832501b2)))) (q (q (q (w 0x33b4442808b09de 0x21f42538003106a 0xdc4268cb5192a 0xe64f887905ce) (w 0x58409489a90b21 0x11f41db83f8806f 0x1924330408b87a2 0xb9e0b389828407)) (q (w 0x12da1cfcd130cc9 0xedc23044138a46 0x1cbe25684e488c3 0x1d7e256857509c9) (w 0x17124bcc6910b89 0x19fc34885cb19e6 0x2b0624884029353 0xdb258ac3230da1))) (q (q (w 0x1c344af4b458646 0x187c38086d896ab 0x18f25d2c6990d72 0x1a6c2624c9f84d6) (w 0x14543704ca18a7a 0x3162b680c4996b 0x2636248870d1319 0x2ea663c0eb12e5)) (q (w 0xc941b74cd382e2 0x2fb422383c299ab 0x12046074cdf87f2 0xbba607c7070832) (w 0x6c3e34ced9206 0x33ce45380170022 0x138c27283e117f5 0x2fc4de4bfb8d52))))) (q (q (q (q (w 0xbac32d82ef068e 0x340615f82da99ef 0xa5414f4d1b8356 0x74c14b8212853f) (w 0x347e24d84da9a3b 0x100c235805d07c5 0x1a942f64d2187f2 0x10ec27c84169a47)) (q (w 0x2ede3548bb69a4b 0x349e31f86a50be9 0x34a61a8835312c9 0x2afa695c0430369) (w 0x5d45ba4abf88fe 0x1c2c0ba8a6496eb 0x39407c872494cb 0x34be2918a0c9a5b))) (q (q (w 0x4da524c0cb1491 0x121c00b41378616 0x240c176430b88f6 0x8ea699c1111a63) (w 0x1b7436c825d060e 0x202e40582ca84bb 0x1b32230c69f08c1 0x18bc2e64d35865e)) (q (w 0x252e29d894a8c5f 0xcbc16482490da1 0xbbc02a84da9a6f 0x11441e74d39822a) (w 0xb7406587aa9a77 0x1a8c07e889a9a7b 0x2f462778bd09137 0x2257ec16715f9)))) (q (q (q (w 0x2ba469e4d3f89a2 0x35060af81229a7b 0x2a726a1c16b0b1d 0x152c26c4d4581d6) (w 0x250e4a184d89a8f 0x1b2a6a4c5af03f9 0x13c42014d4b8656 0x207467788189a9b)) (q (w 0x20b2677c5fd0bfe 0x33bc3fc4d4f935a 0x1a9c2b48afa99df 0x26b4648882d068a) (w 0x2fd26a8c17f02fa 0x353c4004d5380d6 0x5f438887031a9f 0x4444084d5582fe))) (q (q (w 0x5f46a882ef1aaf 0x20726a8cd5502fe 0x138c1e283d70bc6 0x44440884f10ad6) (w 0x6040be8c55020e 0x356e08882ee9ab3 0x6c411d829b190d 0x1b6c34586bd0b8e)) (q (w 0x1a7441181790c3e 0x3544400833d1aaa 0x1fe40ba895c9abb 0x35646ae88190bfe) (w 0x35546a88801067a 0x35560d8871e9aa3 0x1f6262ac11118a9 0x2c4c03b82810e62))))))) (q (q (q (q (q (q (w 0x1cc60bd817d03ea 0x19a42e283f11301 0x1aa42d7868d175a 0x187c40e86db0fc6) (w 0x243988cef0bfa 0x200419e82f30ff2 0x208c0bc8345069a 0x354440a88110d3a)) (q (w 0x13bc67447319922 0xd1459d4981894e 0x2044398882d1922 0x1cc60bf817d1ab6) (w 0x33be31f86a51455 0xd144168b3b1aad 0x35460bf817d05de 0xe3455082ab0459))) (q (q (w 0x1a744118179067a 0x3544648422d8e62 0x355e1a28c909aa3 0x5e411686c50719) (w 0x355c19e87311046 0x8b46158800845b 0xc4c370422d9aa2 0x1cc62d787ba8d8b)) (q (w 0x5f438787011a9d 0x2522116c22d02fe 0x152c37d47bb8752 0x13aa6a8c6331a9f) (w 0x356637f8d578d1a 0x356e35685530dd9 0x1be26aec52b0b21 0x17f42ef4d5f8d4a)))) (q (q (q (w 0x1a345e185e69ac3 0x1bec53d8d638c66 0x15f4353818102fa 0x13c42714d658e0e) (w 0x20742be83d71acf 0x359662a88111aca 0x15f4048c6a70121 0xbbc0838c551022)) (q (w 0x30ac416817f02fa 0x1bec6b186f89ad3 0x358e353818102fa 0x206433f86911395) (w 0x17f42fc84eb0ff2 0x19442f385df078a 0x179e0c0817d0c66 0x1fe40d583e70b95))) (q (q (w 0x13ac1e285e30bfa 0x1a2c34680a709ca 0x358c2f386ff0cf6 0xd9411688290302) (w 0x3154408857d0d4e 0x32441a28d65102a 0x5fc0be82ef020e 0x2072053cc2b105a)) (q (w 0x7d2053c0a71ad2 0x74c56145e780d6 0x2b0e08384ea9397 0x152c33b82ef0932) (w 0x5d440a852b0b16 0x32441a2838b02b6 0x5f431f882d0d5a 0x8b4414818102fe))))) (q (q (q (q (w 0xf5c35480a71002 0x35960b087ac9857 0x13c4406854b102a 0x34f449d8bb709d6) (w 0x17b433e86930d22 0x266c4e58a091856 0x20a441181790556 0xbcc1eb86a9045a)) (q (w 0x1bb2406c0a71002 0x1ab433b849915f2 0x2f94319882d00ca 0x5fc2f985ed03fa) (w 0x1aa411688290302 0x2b1257cc80d07ae 0x17fc40a84f11aa6 0x2be42d788190012))) (q (q (w 0x13441eb880d0ff2 0x203462a8810901b 0x2d625580b4901b 0xbcc35083351a35) (w 0x2be60ae8128902b 0x1f643d5889701b2 0x1ac03e80830102 0x6ac17986a1042a)) (q (w 0x29c4008815053e 0xa4a0bcc82302f2 0x11641e687850ec6 0x2fd42ef85e300ee) (w 0x604003817d1626 0x29c62a821f0432 0x20740bc87f90bfa 0x12741d74179901a)))) (q (q (q (w 0xf343be87730eaa 0x177c2f1861708b2 0x1ab433b8b790b7e 0x1c000817f02fa) (w 0x2084402818102f6 0x17e462a822d1052 0x203440e81791032 0x41c2be8d628003)) (q (w 0x5f464882ef068a 0x207462a881102fe 0x44168709101a 0x2a22000c0a71002) (w 0x31b456d8a0906b2 0x1a7c1db84cc800f 0x5e63228cba814f 0x5f60ea83db0be5))) (q (q (w 0x26220c0c3230591 0x5fc16642198626 0x5ee00087fd02f6 0x2b320bfc0d914b5) (w 0x154c65b421f8c8e 0x1ff4074817a845b 0x13cc2d340018002 0x19b44e3417b8922)) (q (w 0x163a149c7a708a2 0x5b41ba476388e6 0x1f662fc8abc8f57 0x198433484670c9d) (w 0x189424686688ff3 0x200624b85a48ffb 0x34223bdc77b0ee1 0x1c04677480589e2)))))) (q (q (q (q (q (w 0x11862778460901b 0x25da408c4f310c9 0x17e453e48198e0e 0x20862fc8c36903b) (w 0x320a411c2af17f9 0x1a643f148298d3e 0x22e277808a8fc7 0x3022416c6051a49)) (q (w 0x6405a48658bf2 0x225e2968c48816b 0x1f6a4bbc425181d 0x1c1c26747db8e0a) (w 0x26261a68a12899f 0x2eca3cec6a50f39 0x1a7457f4a138cf2 0x1e384800694b7))) (q (q (w 0x2b6231cc7090c71 0x17ec4c24a898d3a 0x271611f89c495b3 0x195253fc41914fd) (w 0x283c63d46558e12 0x2c4e3868bbe95ff 0x36081800d0209 0x40e2f886850be9)) (q (w 0x1e72082c5fb1619 0x14b45f945f1883e 0x1c9e21887268beb 0x1e423cec4311409) (w 0x1a9c49a47918a5a 0x195634e8654926b 0x231a502c6a315fd 0x24fa57fc5fd0bfe)))) (q (q (q (w 0x148420b4b0d832a 0x6542df4b798a2e 0x39c5b14bb38b56 0x6c57b4b638002) (w 0x2efe2fc8bb295ef 0xbf405f8bff1379 0x7cc16682c904c6 0x71415a89c905de)) (q (w 0x90416449bd8002 0x71415a89bd03e6 0x26f401182cc937b 0x26f60fa8003056a) (w 0x6542d581c50bf6 0x2fd6082860717e7 0x7d25fec19b0599 0x31ba607c1c700e2))) (q (q (w 0x1c0c4dc4c2b8002 0x189c1538668986f 0x31560e282ee9893 0x1b7a636c79b0f79) (w 0x124c2d34c6f888e 0x128c08584da98f7 0x324624885a29907 0x98c4ffc9ff0bbd)) (q (w 0x4440924cbb84ca 0x1ae43828d5e99df 0x2f2e4658bca9a13 0xd0631383410dbd) (w 0x346e24884f30b39 0x4a409380bf16dd 0x42c26c4d258002 0x354e2ff88489a7b))))) (q (q (q (q (w 0x15726afc7131189 0x16426b1c7550f46 0x3f45e64d698a2a 0x13341f384c8979b) (w 0x147425b4d6b979a 0x43928c2b082e 0x44c15e82ee9adb 0x14b44fb84b69adf)) (q (w 0x35ce11f81a09ae3 0x33b26bac7410341 0x5942c84d778222 0x35ee29587f49af3) (w 0x18726bec64d0dfd 0x19c42df85bb0492 0x4400d801c9aff 0x13aa6c0c7f3002e))) (q (q (w 0x32826c1c6a70ad2 0xd7c53d4ca189da 0x361e19486cc9b0b 0x138a5c5c1691715) (w 0x29d26c4c05900ba 0x1bb253ac6a907ae 0x54a6c5c6b30aae 0x23f43774d8d82e6)) (q (w 0x36463c283ce9b1f 0x42ab855912c9 0x19f434884cc9b27 0x163c218858a9b2b) (w 0x2a160008a848863 0x1c5a413c001104d 0x438d47178002 0x2bbe0008aee8e37)))) (q (q (q (w 0x279a392c0010e49 0x439149e78002 0x1d5e00087568e47 0x1d4a3acc0010eb1) (w 0x439047538002 0x1d3e000874e8e43 0x302a113c001044d 0x41454c0b8002)) (q (w 0x259600089648517 0x2d224f5c00113d5 0x46124b498002 0x2dbe0008b6e984b) (w 0x2e0a608c0011821 0x45814b838002 0x2ac60008ab09607 0x34a267bc00119ed))) (q (q (w 0x44054d298002 0x60008d2c9017 0x1d36391874d039d 0x1f12696c7230ead) (w 0x10e430e4d9793ce 0x6542d58bb30b7a 0x96412686629767 0x1e438b87289b33)) (q (w 0x366e39187448e53 0x5c3eb4d9d833e 0x367e460801b0022 0x368631284890cbd) (w 0x27aa6d1c725082d 0x36961b78375068e 0x369e17786730bbd 0xd4c4e44da9838a)))))))) (q (q (q (q (q (q (q (w 0x11146374dab8396 0x1b7c35d854498df 0x6541664dad8db6 0x87e10f8c6a9b5f) (w 0x1ac4357861712c9 0x27ea6d8c6cd0da2 0xac6ce49fb830a 0x1e2a6cec2c90596)) (q (w 0x18ea6d9c5510a9a 0x3dc51d4db584ca 0xcc1fd4a3b8a62 0x13326dbc3b9098e) (w 0xbb26dcc6a301fa 0x36f615a8dbb8222 0x17fc6dfc2ab1089 0x183c248865e9b83))) (q (q (w 0x148c25c4dc38c1a 0x183434f8cbe9b8b 0xabc3f94cbf8c22 0x37266de88b49b8f) (w 0x17b26e5c3451b79 0xfc41f585c50cf2 0x183c6e088cb0cbe 0x37226e6c6110c1a)) (q (w 0xd14308860f199e 0x6f447b82da9b93 0x183c0fc81f70316 0xacc6dd4dcf8d46) (w 0x373a6e9c2db1ba3 0xaac6c0884500ee 0x109420f8281055e 0x372442e83790852)))) (q (q (q (w 0x37361be8dcd06ee 0x373e2f780690bd9 0x1a5416084cb1622 0x183c16c82dd0d12) (w 0x373a6eac6a30c22 0x25826e7c6110c1e 0x374c45a4961868a 0x25842fb43e187c2)) (q (w 0x1a2415982d307c2 0xf861a286110c1e 0x32fc3f982a9036d 0x22d4088812302ba) (w 0xf8416d8dcf0d52 0x1dbc06c86a3045e 0x37346ea80fb01fa 0x372442e837906ee))) (q (q (w 0x17de24d8c9287c3 0xb7434b80cf0edd 0x33e308861315d2 0x22d44b0c0d91539) (w 0x7640fd8ccf05b2 0x184411a860f0bde 0xf84453837706f2 0x372442e869d11b6)) (q (w 0xde41bb8dcf019e 0xf3a067cdc910ba 0x236a54ec78b0efe 0x1b6c16e88b512c2) (w 0x184c06786790d52 0xddc1be83790c1a 0xf844538dc910ba 0xbac0de85ee819f))))) (q (q (q (q (w 0x1a241a286110c1e 0xbaa067c0cf0566 0x7140fb4377838a 0xdde15a837686fb) (w 0x36fa1f0ca850ddd 0x1dc6e349618bfa 0xa040e281f71b7f 0xaac42280cf11a6)) (q (w 0x33e06788d312c2 0x18341408bf70b8d 0x2fde4b088450c22 0x35e26e3c0f10249) (w 0x370c2398d9f0a46 0x109420f860f0cbe 0x12f26e4c60d0852 0x62c16385c90752))) (q (q (w 0x148c48681c503e6 0x1c4c3848d9f11be 0x217445388db1b92 0x2fdc350869f0d32) (w 0xa041578d8112c2 0x18342148425083e 0x44447342c7908a 0x2fde27985a492c3)) (q (w 0x35da163c2c71195 0x37362a58dc9838a 0xdf26dfcdbf1089 0x21141408dbf0bf6) (w 0x1bac17842c7858e 0x372408881051b7f 0xc4c4894dd3838a 0xb1e15582c69bab)))) (q (q (q (w 0x1bda6ebc1770b4d 0x2845204dd98d4a 0x109411a81d90552 0xf140814ddb819e) (w 0x33b426e81bd1bbb 0x370c6cf85530222 0x10a43088ccf116a 0x376446f841f084a)) (q (w 0x183c06782c711a6 0x1c946c84dc38c26 0x377e0888a309b23 0x13742a987131181) (w 0x1a941e288df0222 0x22d46e185ef0206 0x234c3078611199e 0x65442e4de1858e))) (q (q (w 0x6dc6e082db03e6 0x10a411782811796 0xe1c1c2841f084a 0x1a2433c81bd1b86) (w 0x378411a81d90016 0x343416e441f908a 0x171445381b50752 0x2c20f8cbf0b8e)) (q (w 0x8bc33c868903b2 0xe1c1c2860d046a 0x184466788b51b86 0x378416388d30c1e) (w 0xe146e781d8870b 0xb1c46982351bc2 0x107e0888a32870b 0x17bc2f681bd078a)))))) (q (q (q (q (q (w 0x184466788b50853 0x152c6ed4d0d8c1e 0xe240de81d519da 0x22d46e183850222) (w 0x234c3078611199e 0x152c5204dc1858e 0xf141ed84dd0142 0xe2411a8dc10206)) (q (w 0x33c1c281110552 0x184466788b51b86 0x109416388d30c1e 0x171c69585c48143) (w 0xb1e3528c6a819f 0x10602080cd0745 0xe162a981110a85 0x368a1c4c32b11b5))) (q (q (w 0x25442e3442588a6 0x183411c82351196 0x59c1b942398c22 0x254647a82ea8a87) (w 0x444520cb3f1925 0x237c35286fe967f 0x183c3098345069a 0x37060af83729a57)) (q (w 0x2844398d2b0502 0x32862538ca09a57 0x14f434d84a7194d 0x237c1a688ea9b87) (w 0x262446f48eb8d4a 0x376e30781029b9f 0x376c0de8d231b9d 0x28443986110c1e)))) (q (q (q (w 0x34326e7cd2b0a96 0x17ba2f5cdcf0bd6 0xf5c45a85eb11d6 0x34ac2a58dcf078a) (w 0x28443986110c1e 0xab40b187f28bd7 0xd34686c37311d7 0x34ae05088730502)) (q (w 0x373e050815f10e5 0x36416e820505c1 0xc4c1b481110246 0x21ca6edc0a110e6) (w 0x23ae1ba80a111d6 0x22d434482811bb6 0x21cc69588df0d4e 0xa046e086790142))) (q (q (w 0x36c26f0c0a110e6 0x13fc3c6855d0b0a 0x136c26c8677078e 0xbbc0e689e70946) (w 0x89c3a985ab111e 0x13fe301874f0f46 0x13fc08a82e919ed 0xb2c1a381990336)) (q (w 0x180c1b683750592 0xad432d8281111e 0x28443985eb11a6 0x13fe05088730646) (w 0x232c2e3818b0301 0x378442e82b509fe 0x34ac46f86a7116a 0x21cc308860d0cf2))))) (q (q (q (q (w 0xc8c43941818142 0x2d0446f44ff8142 0xd34439478d869a 0x15c437f4b418142) (w 0x184c1a28b4111be 0x21cc1408b450c1e 0x13fc3d54b418142 0x21cc1408b411182)) (q (w 0x23aa27fc1810142 0x23ae05088730502 0x8e646586a10471 0x1f645a0c4d505e1) (w 0x21cc34e8388968b 0x34321c4c85d0142 0x28443982811bb6 0x34ae015819c9a1b))) (q (q (w 0xda43a98c5b0245 0x91c08882ed068e 0x230262dc1dd0c06 0x1bfc2a585710b1e) (w 0xd141a6836911be 0x34321b4c60f0c26 0x22d447583891ba2 0x135a6d8c4ff10ba)) (q (w 0x1e242a583c50942 0x11cc59286ff07fa 0xd341b4875711be 0x92c6d88345068e) (w 0x16fc2de83a90872 0x180c307861318b6 0xacc32d85ab111e 0x17e447583891a1a)))) (q (q (q (w 0x21742f588d30472 0x284439818109fe 0x1f43b74369916a 0xb041b482091532) (w 0x23ac1c483131a1a 0x82627f885d116a 0x183c30983450f19 0x91c12585bc86d3)) (q (w 0xda46e783728713 0x60405088730502 0x1a9c46f41818412 0x232a104c369069a) (w 0x26b21b4c5f9197e 0x1e1227fc1c517ae 0x196e1e686138e4a 0x9415e84d508b2))) (q (q (w 0x7cc17886ef0092 0x14441be89ad09fe 0x17f435681c5069a 0x125c32f870d11b6) (w 0x8bc307860d0562 0x60442288c1046a 0x28443985eb11a6 0x34123b7c88f0502)) (q (w 0xa041734785868a 0xb9e3b780a110e6 0x183c24b87070cbd 0x8242a1476f8c1a) (w 0x82605088730502 0x1e361e58115150d 0x23ae0b6824706e9 0xd2c3c689e70ea6))))))) (q (q (q (q (q (q (w 0x22d46b78543068e 0xa0444786030412 0x28443985eb11a6 0xa040f981f7004a) (w 0x17ac46988450bfa 0xb9c46f876f1182 0x8d411781810562 0x17ac46981c50142)) (q (w 0x1eaa050c181108a 0x1d0c3a941818626 0x1abc28e86c88413 0x8d61a2897c845f) (w 0xac60e28b451b91 0xbc2173c54b12a1 0x2d044a845eb838a 0x1d0e0e2834d09fe))) (q (q (w 0x1b2a3b7c7590f95 0x62c1674a878d5a 0x2c962a985889533 0x19825a0c1611ab9) (w 0x2f5e050860d0c1e 0x278262dcb030ea5 0x5ac6ae4d0d8aa6 0x198c23984950fe6)) (q (w 0x36c6306860f0142 0x23026e7c1090245 0x1c3c46d87131b62 0x52c2dd487390e6) (w 0xadc164414b8b7e 0x374615d82ea9b63 0x376e2aa86350dd9 0x167a439c87317ad)))) (q (q (q (w 0x112a6f0c56b09da 0x1c843db4de38a3a 0x23040b68d5c9bcb 0x183c33184730922) (w 0x16fa6aec0a10c1a 0x1f626f3c197075a 0x21ca0e3c1c70796 0x183c3314d5d9aba)) (q (w 0x30926f4c0a10c1a 0x4a40278029087a 0x1dc05680af03ee 0x1fcc27c8555051e) (w 0x11cc24a85910b1e 0x211444786031bd2 0x21cc0b6870111be 0x357446d870d1182))) (q (q (w 0x333c4a388b48053 0x17f433188d308e6 0x1844306860f0052 0x1c0446f88450142) (w 0x1c34460887302da 0xa65eb8d5d11b6 0x217461288210471 0x223c30180f101de)) (q (w 0x2b634d8142809f 0x2b44538521009d 0x236c093812901b2 0x184466788d30a2a) (w 0x373c4f3404f8c1e 0x223c3018b27184a 0x232a057c55509f2 0x10ec4538cbf1842))))) (q (q (q (q (w 0x1b40578521086e 0x333c469804f00e6 0x13e42aa8553116a 0x12542c8858f0fe6) (w 0x1834307866308e6 0x48a057c0a10c22 0x2bc46f41439606 0x1c34460816d0e02)) (q (w 0x270c25d40af91b6 0x14845bc8aef0002 0xda411c88a710ba 0x1cc03688d30bf2) (w 0x12540278ccf0fe6 0x198c44786110c06 0x22d4306860f0142 0x163c27c85550aa6))) (q (q (w 0x2bc33184730b22 0x1c3446f88c102da 0x284306860f0e02 0x3574014866111b6) (w 0x284306860f10e6 0xa613587588003 0x19da027c4f114b1 0x1aa439840a1857a)) (q (w 0x8e60e285e4815f 0xda63a981c313cd 0x178221ec43b0b21 0x128c4f345e186a2) (w 0x18361af838c8c07 0x183e085810f0e49 0x1b7a308c3450df5 0xea44b947318626)))) (q (q (q (w 0x21160778c248fe7 0x1e242ec52b142d 0x1cb63c5872d02ba 0x28ca439cb0305d9) (w 0x223e088804d0096 0x32b2453c5290b21 0x1d3c3a448b58222 0xd243ab48c1839e)) (q (w 0x126c6b848cb869e 0xb3c0c6882691a7 0x236e28a8908904f 0x10c246fc4970cc9) (w 0x19ac2ef494782ce 0x296609e88929467 0x2eaa5ebc1670b21 0xd146a74bab8a4e))) (q (q (w 0x353e08a89e6997f 0x35761b681df1391 0x177a3c6c1cd0f19 0xb226f4c26704de) (w 0xad41b689c903be 0x37b60b28a149bd7 0x26f26f7c47307f5 0xc3a4dec1950b56)) (q (w 0x18c0a9430f82de 0x37ce0dd820e9be3 0x37d61ba83271195 0x34ea6fbc02f03f1) (w 0x1c0c57d46138c26 0x1c941e584da9a77 0x116449e4df98c1e 0x37f62ac84d71bf7)))))) (q (q (q (q (q (w 0x2e4236809507c5 0x57c0944dff87fa 0x380e38388489c03 0x1b2a055c51d0155) (w 0x181c6d14e058c32 0x381e0e281051ade 0x1df40f08bc10ea9 0x381c6c883cf1ade)) (q (w 0x13f421b83ad111e 0x325425c84bb19de 0x239c24d8c9308ae 0x1c40924e078222) (w 0x382e02a81f49c13 0x381a706c76706a9 0x223c3964e0781d6 0x33bc27e8437075a))) (q (q (w 0x115c25c84bb11f2 0x444473849b1926 0x34261af8d088e5b 0x20d442180eb0e59) (w 0x1ac43654e079c0e 0x38461cc8c2a9c1f 0x22fc3f8849307f9 0x1d403b85851386)) (q (w 0x48c1e2845700d6 0x10dc08884db024a 0x12ec27e83a90732 0x2584703849b0972) (w 0x384e21785908fe3 0x19da5bccb79096e 0x35cc0fb4e158bb2 0x3ac3f84d7383ea)))) (q (q (q (w 0x385e0138c2a8fe3 0x49422b80271385 0x10dc47384fd09b6 0x386624d84b90976) (w 0x210c41a8e1b8222 0xbc23f8c7f11c0e 0x38766c78e078bb6 0x1e8c2ae8e1f869a)) (q (w 0x1e8e22b871b1b22 0x1fc25bccb79082d 0x37d41b947f181d6 0xc8c1674df593d6) (w 0x38161948e049c43 0x1a9432683631455 0x389624883f89c47 0x40a713c61f0cd1))) (q (q (w 0xc647074b8d971a 0x38a6387895e9c1f 0x38ae3a287770761 0x38b619e87110729) (w 0x312a6fbc0271bed 0x2f8636f8be10c2a 0x7e2625c023189d 0x19da0fcc0230056)) (q (w 0x2362627c60b0c12 0x32717c605139a 0xd445dd400d8966 0xad40c685ce9777) (w 0xbf43784e31832a 0x16bc69146b58d6a 0x14743c54e338c7e 0x187c2e44e358a5a))))) (q (q (q (q (w 0x36c618e8db09c6f 0x17325a6c2891699 0x24fa71cc6990dae 0x19da71dc0f90326) (w 0x38f61758305860a 0x2a7a71fc66f0d91 0x187c4af83131532 0x26e418389669533)) (q (w 0x60c12a868515aa 0x187c34c8e370b8a 0x259e00086b91542 0x7d2705c04d1c15) (w 0x382c26d80510092 0x1c34387886a9c17 0x32608980c89c83 0x17ba721c63f1bb1))) (q (q (w 0x391635285af0c7e 0x1712723c70d10a9 0x1a142e24e498d16 0x2cae0898b2a9c97) (w 0x1c94017802703e9 0x391442c4e4d9ade 0x2342727c85710c2 0x394646488dd1c8a)) (q (w 0x1712729c1c5079d 0x246434c8e558b5e 0xd6248cc85710b2 0x411d43598002) (w 0x247e000891e8477 0x28223edc0010fb5 0x44ee4a098002 0x2a3e0008a8e93bb)))) (q (q (q (w 0x2b1a498c0011261 0x45664ac78002 0x26fe00089be959b 0x42570c00115c1) (w 0x453540118002 0xa8e00082a294d7 0x6a00bc001002d 0x4443401b8002)) (q (w 0x1c76000871c910f 0x1bf249ac0011269 0x454446fd8002 0x16b600085ac9513) (w 0x317a32ac0010ca9 0x45d64c5f8002 0x1e0008006975b 0x18e262ec00118b9))) (q (q (w 0x462146398002 0x1cf6000873c9887 0x972640c0011901 0x414f425d8002) (w 0xc2e000830a853f 0x27ea57bc00115ed 0x410f49fb8002 0x87e15d8e3c8003)) (q (w 0x212c4308d0910b1 0x38f65c388d89a13 0x29da400c1751001 0xd7c37d838f0c9a) (w 0x1ac45c84e578e16 0x396600887e49723 0x1d5a72dc531170d 0x14c43684e5d8696))))))))) (q (q (q (q (q (q (q (q (w 0x1b1636283749cbf 0x1f3a730c4910b39 0xc2c0088e638036 0x1f52185c48708f6) (w 0x3996008801b002e 0x71431986111689 0x7743f84611820a 0x2d163238a088fe3)) (q (w 0x2b1a733c2b51a71 0x39a638982ab15b6 0x39625a2cb450719 0x1722735c01b002e) (w 0xa7a736c1a70c46 0xb6416e87db057e 0x1f6e34e833d1762 0x1ee222fc63908bd))) (q (q (w 0x117a737c0110036 0x1a7419e8bb10e0a 0x39c619e895c88bf 0x32e2739cc2915c1) (w 0x39de4df8e7586c6 0xb2273cc3630475 0x5c7314e7b8cde 0xc843ab4e638022)) (q (w 0x39ec3664315862a 0x38ae715819e9cf7 0x39f60c3818305bd 0x35f24b3c70112cd) (w 0x1bea6bec6a506c6 0x39dc39b4e7f8c66 0x1cb470c4e778e02 0x3a0618c836e9c33)))) (q (q (q (w 0x2abe35081ab155d 0x386608880eb1c31 0x49a058c0970161 0xa8411d406d80da) (w 0x3a161078e83852e 0x37ba396c72d1c35 0x37be094858f00d6 0x1b6c3348277137d)) (q (w 0x1a7431284891b42 0x15dc2bf8b649c37 0x3a260c585bc9d0f 0x140a1b8cc0106e1) (w 0x5c73745038d5e 0x3a2e13381ce9cdf 0x105a746cd6f1656 0x2cdc218860f08a2))) (q (q (w 0x154c08e80ef0b1e 0x18542de4e8f8736 0x1c447384e918316 0x3a4e001872c9ce3) (w 0x85274ac0eb0fe2 0x3a5e0d58815053e 0x3a6606f80ef0e49 0x168a74dc23f06e9)) (q (w 0x21d274ec70d0902 0x392274fc7130e1a 0x3a8661a861f0d32 0x39a617981751cd1) (w 0x154c1a688bf10e2 0x182c41286ed0dde 0x1fc474a88430c0e 0x3a52751ce9510b6))))) (q (q (q (q (w 0x3646854e5b9cb6 0x342e28084bb1192 0xb416f8e891855 0x209473b4c2b81b2) (w 0x3a2628a854b11ba 0x342c61589099212 0x181472d88d90d3a 0x1fc4421888d0816)) (q (w 0xaf41598ea310b6 0x3a54304860b0cee 0x1a844644c2b8936 0x33ba685c5011a16) (w 0x182c30286c9096a 0x26fc53c4e5b9d2a 0x1a747448d7d0972 0x234472d88d90d72))) (q (q (w 0x45426d83cb009a 0x3a8c46e88251856 0x19dc1598d0b0a96 0x1fc442186090c16) (w 0x29e674a885b0936 0x140446486a119b9 0x1e8a25ac0d9096a 0x12ec092888f004e)) (q (w 0x1b241898523096a 0x223420a86050d96 0x17dc08882f310e2 0xacc3f8884310b6) (w 0x182c53c8677057a 0x12d674a86090936 0x12d446c80eb1211 0x258474a885b1d46)))) (q (q (q (w 0x182c24d8cb2896b 0x12d625a8e950c12 0x126c4738e8f09ad 0x1c7e0d3871e8a03) (w 0x1fc613d827902a9 0x1572484c6430bdd 0x2d1437d455d88ae 0x3a7253cc7090556)) (q (w 0x19243324b458ade 0x30ae4df86d7052e 0x30d266ec5770df5 0x279c6d94d0b8e1a) (w 0xafc0d1823a9cb7 0xf82744c2dd05b2 0x72c2ef43e19a52 0x3a5630c8d929d1f))) (q (q (w 0x1d32033c0671be1 0x176c6c84df18096 0x3a7664986ef00aa 0x30aa587cb0f15c1) (w 0x1a9461b4ea38902 0xed42e44c378c96 0x14fc7354ea58c42 0x2ad41ff4ea78a6e)) (q (w 0x3aa63198102956b 0x3aae0d683bb0b91 0x172a756c02f1325 0x76a757c6790d0a) (w 0x14744b24eb184e6 0x99c5c14eb38a5a 0x186a75bc2ef1d6b 0xc4c4774de59bca)))))) (q (q (q (q (q (w 0x3aee24486689d73 0xff275eccdf190d 0x259275fc06b078a 0x1d2c6d941998332) (w 0x3b0e1978b829d83 0x368e1e583c71b45 0x2e2754c3c51d51 0x8240cf4ec58132)) (q (w 0xd1c1a58d2c8413 0x39761a38e5c9d8f 0x18ac1da8e490db1 0x94167462b8d32) (w 0x3b2634480d69c93 0x38c2765c1831945 0x6542de4e318326 0x11bc57d4ecd8b56))) (q (q (w 0x247a767c6b90dee 0x38b6716838f04a6 0x3442768c16b13d9 0xc4c1674ed382d6) (w 0xb3c10c88069dab 0x201e32081028433 0x3b5e02d83c307f9 0x27f276cc62706b1)) (q (w 0x247a6efcddf03c6 0x1b6c1c68edb8c4e 0x3b7e0ad88f89dbb 0x3b864068ed9129d) (w 0x40a771c6410ccd 0x3b643304ee584e6 0x3b66621863f101a 0x3b9e1dd81b30b95)))) (q (q (q (w 0x2bda774c0650be5 0x1aec5d683b51a32 0x22ea68cc5c70b8a 0x187c775c83d0bfe) (w 0x3bb633386610922 0x206c651c6991945 0x60c0c487fb0bfe 0x261c14f82129ddf)) (q (w 0x1f8c3458d18930f 0x346630f86991542 0x2eb464389d51179 0x2bfc30f8d19066e) (w 0x233a778c81f1082 0x346476c8d539aa6 0x233a77aceef1de7 0x190c2ff86610c3e))) (q (q (w 0x2eb476c8acd1092 0xb1a77bc3371dde 0x3bdc77a42c78c9a 0x193632685ee9deb) (w 0xcdc5668bad12d9 0x207c57f861f1542 0x17fc418496d8d72 0x25b44204ef790ae)) (q (w 0x14c309496d91ae 0x239c2c480bf01ea 0x154c24d84b9138e 0x190c55446138a4a) (w 0x20944ea88bf175a 0x1fec68c883e938f 0xcfc1ac82c693ab 0x1dc57c42c7959a))))) (q (q (q (q (w 0x389e2488e269df3 0x249277dcd191175 0x77477749258736 0x5d45b98c909ddf) (w 0x3ac2a5849b16e7 0x12d277ec5531df6 0x3bf44b04ddf9bbe 0x3bf625a85ff1dde)) (q (w 0x77477e8ef312d9 0x3bf625a8eef0bfa 0x3bb65d686431dd9 0x271c413c10f104d) (w 0x77424d88e71de2 0x12d42fe892504be 0x3bb67768858938f 0x17f40ee8613138e))) (q (q (w 0x249649284b51dde 0x3bb24e3cef512d9 0x271c49285531d72 0xcdc19e8acd01d6) (w 0x17f47778efd0626 0x247a492c4b503ba 0x271e1c884911346 0x25b275cc15b0245)) (q (w 0x1fec4ea8ef30bf2 0x3bb668c88ce92db 0x2a3a5c2c15b1709 0x3bbe17b883d02ea) (w 0x12d449f85b712e5 0x32443208ea68b6f 0x216442a81751552 0x249477782ab0b6e)))) (q (q (q (w 0x25842a5855301d6 0x271a777c4b50bf2 0x275477d82ab02ea 0x20f40758b72938f) (w 0x3ac76f895c96e7 0x154c2a5849b16e6 0x154c49289c71dde 0x32cc42d495d92c2)) (q (w 0x1cb44e3c60b0c12 0x3ac5b9c49b192a 0x172a76fc9251967 0x16dc40d86990fe6) (w 0x6240c187ff01d6 0x1fce1798bb08b6f 0x25743fd85b70d3a 0x3c45b945b7924a))) (q (q (w 0x2dce24d8b1a92bb 0x145411d86bd12e1 0x2aa425c89a30c86 0x2dcc46280eb0922) (w 0x126c155845f11ae 0x12d42fc896d05e6 0xbcc22f8eec92db 0x1fea4b6c96d13aa)) (q (w 0x3b7c34e896d0fe6 0x32ca2dbc9250b6e 0x16de2db8925067a 0x16da3f9c55312c1) (w 0x145454c45b78e1e 0x25b63f18bac924b 0x198435d864116c9 0x9541268c6f1542))))))) (q (q (q (q (q (q (w 0x16bc2e380cf0b8a 0x21b443786990c3e 0x268e0ee85ff0bfa 0x212a403c3d3100d) (w 0x16dc25a89a312ba 0x8ec4fd864c92bb 0x11f4771464d8d4a 0x122431286689347)) (q (w 0x1af474189a316ca 0x1b724eac8030d76 0x275434e80eb11b6 0x17fc41985f910de) (w 0x236e2db84b512ba 0xa5c554861310d5 0x218c46d89bf0c86 0x17fc419895d1006))) (q (q (w 0x16dc25a85f910de 0x21dc7438cbc8c27 0x21bc4ea8e1b0c26 0x200c2ff85f91066) (w 0x184e4ae85b7096a 0x2d94321847d0cbd 0x2a843f186bb0476 0x3b9246dc61f1006)) (q (w 0x190c32f866107ca 0x17141da88db137e 0x17f443785af1aaa 0x236e30f869d1006) (w 0x19a45f483f31d09 0x26fc19c82970cc2 0x38dc2e3868b1542 0x187c46d88330356)))) (q (q (q (w 0x12d4401861310da 0x16de4ae869d0b6e 0x16dc52287f31c81 0x19045a545b78d8e) (w 0x189c11d46138c7e 0x25761b0823a91b7 0x27ca4eac29d14d9 0x17ec60449f38c82)) (q (w 0x2dce324865e94db 0x2fa6067824d0b8d 0x2a12604c1bd1d51 0x32ce37886ed0692) (w 0x16726aac3611cf1 0xc5273cc47b0ade 0x15dc73743158e46 0x3b7e3c488ca9d53))) (q (q (w 0x3b8e36c868b019d 0x49a53dc34514f5 0x2a344804ee580e2 0x24065f58ea70b42) (w 0xb22777c5771cc9 0xf42244ef1831a 0x11262788a74807b 0x2d2253ac4ed1b85)) (q (w 0x1c0c0624b49886e 0x1c0e3858d84818b 0x1f6a3fec70d0ff9 0xbcc22f47db85e6) (w 0x36160c48eca88bf 0x389a6e1c6a11dcd 0xe745774e278e1a 0x24d62be893495df))))) (q (q (q (q (w 0xdf2608c2451821 0x1aa45e3437d8bfa 0x24663638918978f 0x385a6c8c39b1b21) (w 0xaf40644e178736 0x3a5e1798e968193 0x35aa744cbb11d11 0xe644e14d6b8d46)) (q (w 0x2a761cd8a9c9387 0x368a53cc2f314f1 0x389c5894da38736 0x32ee0e58cba9627) (w 0x395a5d9c5fb1765 0x147464e5782ea 0x3a362fd8ecc800b 0x35b2751c70d1d45))) (q (q (w 0xe6c3d14d6d95de 0x361634c8d848f47 0x32270bc04d1c2d 0xcc451d40c98946) (w 0x395e2b88e569477 0xd8c765c3611511 0x1672766c6b91036 0x236a773c5650a6e)) (q (w 0x236e36e86df0d7a 0x328a779c34d1b79 0xd141bb4ef58356 0x121c23d80109dfb) (w 0x3c062b88e769dff 0x1ae47118ecb1019 0x2d6c4a74e238e02 0x3c0e09a831096b7)))) (q (q (q (w 0x762782c1930599 0x3c1e40389a304e6 0xff2784c00b0022 0x162a785c12700d6) (w 0x1bea786c9e71b66 0x19842a282750a0a 0x191c61a861f1c36 0x1c0435c8aa1137e)) (q (w 0x221c00d8e589c37 0x26fc74448878ac6 0x20fc2fc88409cb3 0x17f445e4f0f95fe) (w 0x145458c4f11907a 0x21242fe88d69e27 0x26fc323865e9e2b 0x1c0470d8aa10922))) (q (q (w 0x316270dc61f0d72 0x10bc708447b88f6 0x31dc12a80ce98b3 0x275c32640cf8b5e) (w 0xf1468f42559d06 0x233c2fc88d68c9b 0x215c2fc88589e2f 0x25664ac88bc9e33)) (q (w 0xdd414089e30cd1 0x15444478d909e37 0x396634e8e589e3b 0x8ea663c3a9198d) (w 0x2d0e34e89bf1686 0x3c7e40d85f9103d 0x624417863f1555 0x57c47c4aab830a)))))) (q (q (q (q (q (w 0x16de07585b71e43 0x5c00d8011074d 0x1a2c33e86dc9e47 0x3c9e22c8a9c9e4b) (w 0x48a10cc1950431 0x1aec36c4f298216 0x3cb6241859e9e57 0x3cbe29c85411cdd)) (q (w 0x34262a585531a11 0x199a798c2c71245 0x1c741578acd0c86 0x3cce01f84c68e3b) (w 0x241a79ac3c1146a 0x222e34d86b91116 0x1fdc41784950e39 0x3cde14d83908e3b))) (q (q (w 0x231279cc283145d 0x31ea79dc70d0e02 0x115c6c84c7b89e6 0x3cfe0af88329e7b) (w 0x3d062b7809902ad 0x3d0e29b853f19e5 0x4a27a2c5af1361 0x29560ad817114aa)) (q (w 0x240638884f31201 0x1d5a7a3c6331285 0x2c227a4c317064e 0x1d5a584c5570942) (w 0x30327a5c31b065a 0x3d363128b5f0d1a 0x363c3198ddd167d 0x33960888ce50222)))) (q (q (q (w 0x8426eecf211095 0xbbc67781bd00d6 0x44415a893f0316 0x1d326eec2f51bba) (w 0x58442a4f4f8946 0x128c627874e9ea3 0xbf40e7874d0e92 0x99c012888f048e)) (q (w 0x36f41778cef1126 0x44400182b5127e 0x30266048942989f 0x34247a9cd0d19da) (w 0x48c0ad890110aa 0x21441b281110ba2 0x313c6ee8d098b6e 0x3b3a7aac5d103ba))) (q (q (w 0x14e42a08e6b06be 0x218438286a51e62 0x21443ff89631eaa 0x16dc0ee8ddd189e) (w 0x2f7c6274ddd8ba2 0x2f7e08882b5127e 0x33bc5ef8d091095 0xb1c5354d098ba2)) (q (w 0x212c68488610e0a 0x1ffc03b87df1e42 0x48c0ad8bdf1062 0x17446ee82f719de) (w 0xd4c7a74a6b8222 0xc6998ced09b2 0x3a6c1674bdf8222 0x4447a94d098642))))) (q (q (q (q (w 0x15426e4ddd8aa6 0x3b3e08a82ef1d37 0xe82687c4f31a1d 0xef421580170036) (w 0x3a45354f218782 0x3d3e0ad81269e63 0x2f3a772c10f1dc9 0x13644a184590942)) (q (w 0x3d4e2a984dd1da2 0x212c7aac34d19c9 0x3a72535ca6b01d2 0x34cc26982f10ab2) (w 0x3a760018111167e 0x4446768e9b17bd 0x21440ba890097bf 0x377442a49018b6e))) (q (q (w 0x24065358f311202 0x136a535c29d0ccd 0x49c74dc4d91e3a 0x3d5e2a08e6a9e3b) (w 0x30a412e85770afe 0x1ffc380880d197a 0x2144614c6a50d72 0x240443085b712c6)) (q (w 0x14e47ab49019e62 0x3d5e25084d89e63 0x128c69e4f598aae 0xd4c0df89c89a7b) (w 0xc8c1a28cc49eb7 0x3d7e04a80b29ebb 0x3d8621f8467002d 0x2b2a08ac11516d5)))) (q (q (q (w 0x22ec30a819514c6 0x2b7a531cc350db2 0x1a6c10c884f01b2 0x213c0bf82ce96d7) (w 0x1d643d0417f832a 0x3d8e34c8c768f43 0x33a27b2c3231595 0x1a6c30f83b712f2)) (q (w 0x2ff60798bfc92f3 0x3d9e16782b916dd 0x1a6c29c84a90989 0x3dae1968b829ed3) (w 0x3b827b6c1611169 0x361478f42c7858e 0x315615a8c549dc3 0x15dc49189690df5))) (q (q (w 0x306c34d8e6f1e5e 0x2f2a4b4c35f149a 0x1a6c4918aa10a72 0x33a7b7cc1b0d72) (w 0x3a441340cf8c3e 0x1fdc2428664904f 0x3a441381229ee3 0x3dce0b088f8904f)) (q (w 0x3dd63728aab058d 0x3dde31e8e4d0f95 0xe327bcc3f10ccd 0x34c27bdc2ab05e6) (w 0x15dc73a4f7d868a 0xcdc3ff8e6b0476 0xd7c526833d067e 0x1bec609858c9eff)))))))) (q (q (q (q (q (q (q (w 0x41472686330ef2 0x21940cb85bb0f1a 0x16ac2fc8003038a 0x10ac0b2845f12d2) (w 0x18546c08e651cd6 0x208c7b785150a72 0x29347bf89231742 0x1a6c2db8c1b1eea)) (q (w 0x444768419786be 0x1dd442487f708bf 0x1636430833d1ef6 0x248e17981a305b5) (w 0x1a3c49182b11091 0x247c1ab835b1512 0x20bc34d858d068a 0x1732158c861067a))) (q (q (w 0xac4776458d9862 0xac6430833d105e 0x3b7448f868f1245 0xcf415582f31ef6) (w 0x444768871c9863 0x30c415888d71092 0x1a6c0cb8861105e 0xd861b08a4c8563)) (q (w 0x132238eca8916ca 0x26c0c4cd1ef2 0x9721acc33f06b2 0x2a821b1c6b906c6) (w 0x1aec7904e4d8d16 0x30d2750cc351d42 0x3a3445e4edd8d76 0x3a3642a883d1176)))) (q (q (q (w 0x1a6c5b5868d14c5 0x13341d4883694c7 0x1b7436f868d0c2a 0x86406c8a630626) (w 0x9c69242198d36 0x2c2409687170272 0x71c21c8bbd0f6e 0x22f47468bbf1766)) (q (w 0x6544e0832d1102 0x4b642a883d1176 0x3b8a531c68d0989 0x2dae34d833f0c3e) (w 0x14e42a082031b3d 0x187c1bf8acd16d6 0x3bf445e4b6b902e 0x16cc5b58efa9767))) (q (q (w 0x56c4134b6b902e 0x22fc440891f0726 0xcfc1898855107a 0x2b3412f8337175a) (w 0x372c1c64337902e 0x205c5b5833712da 0x36454c433790aa 0x32f254cc69b099a)) (q (w 0x373437d4b6b8ac6 0x22f46cf86451b97 0x24b431c8f750a72 0x306c41e88170d36) (w 0x1dc53587ea9b9b 0x1324266812707e2 0x57c088812301b2 0x2921f8c6470d36))))) (q (q (q (q (w 0x205c4df83f10d0e 0x199413a8a4c814b 0x14e436b8d9f08fa 0x205c4df8647014a) (w 0x152c69940a59836 0x284c51589b9068a 0x14e46cf864505f2 0x373443580a50e6e)) (q (w 0x1dd2052c83d1836 0x205c0ae87eb123e 0x205c19e8efa87e3 0x15fc73a4a138b66) (w 0x199424287ea9457 0x289a535c281051e 0x5ec0958dcd82b6 0x2f82746c53d09e6))) (q (q (w 0x1a3419e869b15be 0x13cc267497192e2 0x3c02267c69b1cfa 0x35044014adf8a7a) (w 0xbe426780d915be 0x281434a8e8c899f 0x21dc0af812301b2 0x14f408882f9099e)) (q (w 0x236e56688da899f 0xfd413e83b91be5 0x8a426484cd1b02 0x1a346ea86dc87eb) (w 0x205c46d82ab07ea 0x48a1fac8550d36 0x444449831307e2 0x215440b88db0452)))) (q (q (q (w 0x30c434d83f501b2 0x29321fac8170d36 0x2e140914adf86be 0x34525c2c1111b7a) (w 0x215415a869b0d72 0x12646a388fa97c3 0x44409180d91b02 0x2d0c14b864702be)) (q (w 0x205c34d888b17c2 0x22d442a488b90d6 0x32f25f0c86b02be 0x219433388bd08ca) (w 0x1854170818b040a 0x3964544894f057e 0x48c06c8a2b137e 0x205c088815f0d72))) (q (q (w 0x15046cf42058c8a 0x36067508d158a72 0x1c7c74182030475 0x80e30f868b0d7a) (w 0x61c19e82f305b5 0x80c750471f8306 0x39f60e2841e9be7 0x2bea771c68d1051)) (q (w 0x133434384991a8e 0x36f4449834501b2 0x39fa57dc1110d36 0x44459f8a69068a) (w 0x3bb606580fe9a8f 0x3bee27984870b39 0x30da77ec42b0749 0xd045a14c378ada)))))) (q (q (q (q (q (w 0x19043218f430683 0x152c26e4b43901e 0x26f26a3c1111a8e 0x189467949bd838a) (w 0xf4c04e84709edf 0x3d9c565409d9e0e 0x18545d08f678626 0x71c5df85bd0872)) (q (w 0x2e862db85ab032a 0x2572052c0a510a9 0x35424aeca4d1456 0x3d9c4a74f75868a) (w 0x2efc43284390c2a 0x3d9e2db8195038e 0x3de62bf85771795 0x39ba7bfcf651081))) (q (q (w 0x32f42bf85771eca 0x3dfe60d86b91efe 0x3dfc4638f791979 0x3de660d86b9056a) (w 0xb44f58e0b0e45 0xb3c33a82b70572 0x6545e08acb109e 0x15fc7774f7f8bfe)) (q (w 0x2a241b08e649ddf 0x3bbc73b8e750a72 0x306c35c881f10b2 0x3bbe2bb8e7686c3) (w 0x3b345268bcb0a72 0x2f044de4bcb90ae 0x3d944244ecd832a 0x3dfc4414f65856a)))) (q (q (q (w 0x2592441c1670646 0xac443b4f7f84d6 0x3e0607381228563 0x5840934f8382c2) (w 0x3e1e14e80309f0b 0x3d246d24f898452 0xd2c14183729b4b 0x1e246fa4f8b9b4a)) (q (w 0x39c3074df5966a 0x1fec4b488489f1b 0x176c3a649699066 0x250c02a835301ce) (w 0x584699812319da 0x154c69e81111a1a 0x212a4b4c83512d2 0x3e3e7b682b1032e))) (q (q (w 0x24b44018e871ced 0x39d438e4f919836 0x1ae47c885391d0e 0xb140cb88031836) (w 0x65e7c782c50562 0x3d4a158c0990071 0x163c2a98c150222 0x5842a98cc30862)) (q (w 0x3e34769471d92d2 0x1c7638e819692d3 0x3b640528ba11179 0x22ec41e88170d36) (w 0x113c0964ba19dd6 0x86448085151a2a 0x20f42db86c7058a 0x2e8446288bb1dd6))))) (q (q (q (q (w 0x3b12096c71d10d6 0x3454157849502e2 0x1ac03b89710fd6 0x25c6091812701b2) (w 0x19941a286331b1d 0xa9431384950eea 0x25c40ae83f10fd6 0x4b442a833d0222)) (q (w 0x231445d8eeb107a 0x4b638e886b1742 0xfc67978f5d1499 0xc4c2dd83a915f5) (w 0xfc448386dd0c2a 0x3de42fc85ab1d9a 0x4b434d8f650d72 0x29345158eca87e3))) (q (q (w 0x3cbc777471d8d72 0x20c460d871d1cde 0x18f24b8c7fb1092 0x28ae3e181050f2e) (w 0x414735863319b9 0x30a41b18859149a 0x1a6c43087ff1836 0x1e5c7bb85ba86c7)) (q (w 0x16ac0e381c5020a 0xd141a5880d06c2 0xc4c66285ff192a 0xd8c48387370c2a) (w 0x288c5b18cb08e6f 0x59c12f8da50222 0x1cdc46e882f0682 0xd8e4b88c9506c6)))) (q (q (q (w 0x152c65e861106c1 0x184628a8cb70d72 0xd2c23b87891b49 0x135455f82f10fee) (w 0x4143ec8633078a 0x59c46e8c95038a 0x1cde2a6854b089e 0x1cdc46b86130139)) (q (w 0x11f42c585910a96 0x15043088b4b02ce 0x25c41b185150a72 0xd8e2d58b4e813b) (w 0x77e53681df1039 0xc3c1ba8de91e91 0x59c3c48bcf051e 0x10bc21985ba861f))) (q (q (w 0x18462ff85ab061e 0x27609683f10139 0x16ac4328b4f0331 0x30444808f0f1082) (w 0x2cd41b78375069e 0x305466186c70646 0x154c21882c5185a 0x666661888302ce)) (q (w 0x2f3c4b283271715 0xd0412f83f18526 0x163c2c584310a2a 0x1fec4188167166a) (w 0x154c6168c151986 0x10c41498df48e6f 0x30b460a8cc30b1e 0x59c0cc87370aa6))))))) (q (q (q (q (q (q (w 0x209a04ec12d013a 0x232419183750506 0x4b404e883f110a 0x59c40d8c1b1796) (w 0x2f3a0ccc12d013a 0xc8c59a8375051e 0x23242c784310526 0x154c0b3883f110a)) (q (w 0x10c459a83f08e6f 0xfc62a98c2d0b1e 0x206c464834104be 0x1cdc42b8167110a) (w 0x66446785531752 0x276096809d02ce 0x1a6c0528f671ef1 0x4b404e88bb107a))) (q (q (w 0x299c35d8d9e814b 0xa0432186dd1346 0xdbc1b988bd0626 0x21541a0834d0e86) (w 0x20f440b869b0432 0x231409688bb1dd6 0x268a0ccc09d014a 0x1d0c1b988bd0502)) (q (w 0x20f40cc8d15069a 0x294462812d1dd6 0x276096815f013a 0x30d434683b71531) (w 0x4b6239865e814b 0x1bb431981610b1e 0x154c30f8c350d56 0x96c0184199832e)))) (q (q (q (w 0x33c40cc4031816e 0x65e04e81970aa6 0xdd423982810cc9 0xb5c26641998b1e) (w 0x3dc210cc69b153e 0x19241ba8281051e 0xd040b382191e42 0x1b1c4938861105e)) (q (w 0x1a345d2861f0b66 0x257c1898c350d76 0x18cc0b3819884b7 0x30d4355861f0dda) (w 0x96c2a9895f0626 0x3c6a12dc5b7014a 0x145430f81670646 0xd141cf42d784b6))) (q (q (w 0x19141ba836f0502 0xc4c30f88611cd6 0xdbc65f8198873f 0x2d2c21589bf0c8e) (w 0x26fa0ccc3130c3e 0x1cde3248645105e 0xdd414089e30cc9 0x187c1cf81990e6e)) (q (w 0xc4c2a085390a2a 0x16420ccc25b05ae 0x6c411d8649025a 0x20bc5a588610b1a) (w 0x1f8c4a7868b0d1e 0x1a6c0b381991542 0x150429c85150c3e 0x145411682d704b6))))) (q (q (q (q (w 0x4b604e819704b6 0x4b404e8a13066d 0x66640b871c832f 0x21540678bb31499) (w 0x2e944a78d150332 0x20f404e861f0d36 0xa7411d40cf825a 0x296052809c8333)) (q (w 0x3c843248a6b14bd 0x29442a89bf0432 0x187c61a868d0d76 0x21ac41e8817013a) (w 0x296189812d032e 0x22fc4408f39104d 0x20f442a815f0626 0x12147c4421990d6))) (q (q (w 0xdd40ad81630fd6 0x26fc3248a6b013e 0x2942a08d150432 0x205c04e861f0626) (w 0x23140cb886b107a 0x19a2052c12d019e 0xdd41408a6b08ce 0x3e24624823a8433)) (q (w 0x58c3f584850132 0x187c191821902b6 0x12147c34219902e 0xdcc0ad81630fd6) (w 0x1924535809f069a 0x21542c681b10476 0x1a3c2a08d150432 0x2a843f1895f0d16)))) (q (q (q (w 0x21ac06788c5014a 0x4b440b883d032e 0x27634d809d0c3e 0x135a052c0d91ee5) (w 0x38e2067c39b073a 0x44790801b074e 0x4b62a08539002e 0x65e34d8a630db9)) (q (w 0x1e2210ccbb10ffd 0x163c2188b350526 0xdd41b782891196 0x36fc6bb422d8aa6) (w 0x274387883284b7 0x2e7c2a142d78b02 0x212451f83f1069e 0x210c41a84d10e02))) (q (q (w 0x84094433782ce 0xcdc04e402181ce 0x2f3a16bc2d70b02 0xa4c20b8f5312d2) (w 0x58459a84310b1e 0x309c52288710aa6 0x160404e86c70e1e 0x1d4307439b85ae)) (q (w 0x49c0388c24873f 0x163a1f8c60f0246 0x305446e42938526 0xfc61f88416890b) (w 0x1de43df8c131afd 0x114426b84dd0c1e 0x121428d8b0b07e2 0x33c218858b0b1e)))))) (q (q (q (w 0xc322c6c1670bfe 0x2ed436989bf053a 0x1fdc2e1818b014a 0x11dc219842f11ae) (w 0x14a42c8861108e6 0x2c2c441886107e2 0x153444c88dd105e 0x1c042c685530aa2)) (q (w 0x160404e85b70d8e 0x59c16b85ff06ca 0x2cd4145429d8736 0x8b414983271e72) (w 0xb5c116c1670aa6 0x233c44288c90736 0xa742c0809d0e02 0xa4e2a989468517))) (w 0x27438088cf0516 0xa2e14e839b0b02 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,77078356160925530878091426),(1,67),(2,1324114371378741267),(3,9408708773487171616928),(4,1026920227353051177),(6,12080816213),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,32987496529925),(20,15089936610131060293671),(24,62871669742819887916654734),(27,972885278161862676),(28,66800826099900788803485832),(29,125355601207437),(30,13221855373),(32,7342691439533838475398),(39,1013430876867526816),(51,999908529421893767),(54,17593662578695),(69,125908511531215),(72,1148544913472413846),(73,9408947493957323702462),(77,1148544913472413864),(78,9445872499604613038167),(80,67076786634771),(81,8389042226),(82,10000015447),(83,1031445275242807444),(85,68725584339004),(86,1139531666433941652),(87,130857387729111),(88,6494042131851214160008),(90,7969952807730374049939),(96,623995532539951399431013286036),(98,1148557009711014095),(100,47830500802579),(103,6308945987),(105,77379554490087314904318097),(106,532533),(129,130857387475110),(130,60480052568105),(138,47832111587335),(141,117658147283078),(149,9335065929974743187604),(150,76473007694823683738017956),(152,9076770979996205965462),(155,119859586490514),(161,1787965338097451012),(162,1040450275138724036),(165,722988418740655753939327975428),(188,140754602811568),(189,1153045214430666912),(190,1108012517094137991),(191,544758907138607916221928480809),(192,103910358917168),(203,77380587498748243787415740),(204,837766849014022289),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(218,810742502202318980),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(227,463926292795170823),(231,10847144907794660253702),(236,95668787273862),(237,126455515504774),(239,4058770141607484596265),(244,7969952820926124441736),(252,468400752277233669),(254,140203236540631),(256,53332488609824),(257,77380587638366978658607266),(258,2854842515467963948650266258662850853283225665),(260,262473513614020486333089488900),(268,1098981675520778292),(271,53881573171238),(275,1806001728584532012),(278,314468810091766582750613086249),(279,68726725238869),(282,1153061708313141311),(284,495453140528185385),(285,102266259734690),(289,1148555359436914878),(297,9445872477612233072813),(298,42540468468895521613713903614246068386),(301,572018181410177046),(302,633901773896676362166604251298),(308,3355828239),(322,981902380337037398),(325,9335079439121337032791),(329,572010484829102145),(335,869296994543542434),(337,869296994543485073),(344,66800826311576018872311944),(355,77380661434358720699572386),(363,9335011860383150039080),(364,846777897163456660),(369,69827377741886),(371,122604069830694),(384,130857387614374),(386,441397847687389234),(388,9002984002601856114836),(389,1135030815786934396),(391,1182081070102560498961715000654082491743215657),(394,2150098845719558045365482201071620),(411,77682818719399291059183656),(416,9445872497403442348194),(428,9408979023550479835298),(432,77380661434351022909472820),(433,3837386693625053306912),(436,2150098843603384418182525842767876),(440,257522661737749244834262409248),(443,56629010014249),(446,56628070391816),(450,69825498636353),(452,468429893160902701),(459,80273342496835),(461,9335011860383150039104),(463,15089828501748629823497),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(471,1459212463857246212),(472,1459221259950268420),(481,1026937276964839556),(486,1468220762757849094),(487,1468229558850871302),(495,8191327264457945694343),(496,21103969149531606475260609450996088876),(497,1035945575865442438),(506,42540427879315397683097674438377472087),(515,9445804952206936891567),(518,9445872513900344877149),(519,184724061036560),(521,563003285440184388),(523,15053020595190753755202),(525,923326993851793540),(527,5839044646),(528,932334193106534532),(530,2150170653798360943369593620054020),(531,986377388634980484),(532,1108016365720846423),(533,119860593524899),(536,53332622811168),(538,8412688191693260423366),(542,490945691066671136),(548,127008694296791),(549,50583642480708),(550,1035950524204638342),(557,38387453479846891496267846),(559,53332152754193),(560,125908847091925),(573,1013430876934627488),(578,17046528094),(594,14757800630218742456338),(602,6980034645),(611,990910679573102740),(615,5192923324204642562038532165058647),(625,999917878962077846),(628,123709488226454),(638,52232909922324),(639,4685941425713019625513),(640,38387305919408949462474773),(641,4612109407376003186714),(646,9445746396066468855963),(647,9002997515050206584980),(648,69827377741889),(673,53330676531248),(686,12913288357932669026375),(726,9408947485158948569250),(728,15436906723),(731,16979255381),(740,129757741613220),(743,172881056695185275556332245608118544809988),(752,8523726907),(755,617050326306177060),(757,56629009915926),(760,1148544912331382946),(762,563007134804648013),(763,5839167558),(769,14647106653327127003140),(774,9445881489759759958192),(775,1842020080779714564),(777,1076487319165960318),(781,1639370194458083372),(782,1639378441399271468),(789,1153060608197492941),(791,73752924623204367514050724),(792,1135037413527748780),(796,9408978994413287415970),(797,1648378493358686254),(798,1648386740299874350),(806,109407246131222),(807,1144045712428351662),(810,77078356160925530475372706),(813,25994783133581884581265412),(832,1153060608666992819),(858,69825297096763),(859,14499708363666732302394),(866,626473226745202411855338143776),(871,55531511914501),(879,1153060608667254972),(881,68725181423666),(884,1031443076219043987),(893,1153061708313116862),(894,9408947493955041632418),(897,1148555360443572417),(907,1751936540138848260),(908,53332018872340),(909,1769950938648330244),(911,9335151485721131688099),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,468429892288651341),(916,19948751844240868136501252),(918,3911101603527679868948),(919,9076798003793396162710),(920,1153060608667254845),(921,35738154827793),(922,68725986828336),(924,140751448440941),(926,8043748802220791185540),(927,3318043),(929,4685941425714160476201),(931,3350821),(933,3252519),(934,252559716987521837668862312452),(935,1769972931565568044),(936,14352044320389790793794),(937,1783483730447679532),(938,14499618272979467206722),(939,1819512527466643500),(940,1842030525603495980),(943,1108005919353659542),(944,1004420927289540672),(945,114905475432480),(946,3187007),(951,1652879341253935148),(953,3219781),(954,1153027620231151761),(955,3318085),(957,2679109),(959,3252551),(960,3285319),(961,3318087),(962,12818817089),(963,14794766178158820032578),(964,14942340130748496445506),(965,14610298737421724516418),(966,57181517570055),(967,15053110685878018850874),(968,68725181653069),(969,140204712566957),(971,56631627472937),(972,12064648055249806393410),(973,3318097),(974,563007134804615245),(975,269902968788186869195566759980),(976,33551602663459632861003820),(977,1947346557761475254684861759275012),(979,572024229395554336),(980,3318111),(981,53330676514864),(982,563003286044188704),(983,3252585),(985,80273342496875),(988,756685010740740136),(989,13221240917),(992,1026900988382969956),(995,954843394345042004),(998,864771401797632064),(999,1134987379439861884),(1000,1143994578694602878),(1001,963850593599782998),(1002,1035908187637710950),(1003,1008886589873487968),(1004,56631627399206),(1005,9408978994412616229012),(1009,1153060608197230779),(1010,810728206269186100),(1014,127008492937429),(1016,999895335752171674),(1017,69825498636373),(1020,9445877009802451091630),(1022,139103322087600),(1024,9445746397715736567953),(1026,15101255815),(1027,15503843494),(1029,2150098844208105591415719610859524),(1030,140204712976574),(1032,125909182619784),(1034,1031430430090764457),(1036,1148541614803321039),(1038,60480052568102),(1040,56631627014151),(1041,140200686092433),(1044,1031448024491663570),(1046,15053034108739421585474),(1051,3984965149812410720297),(1058,262470492295739762522475110406),(1063,3837377668281373466665),(1070,8389402718),(1074,59380540940324),(1081,1787965340110962692),(1085,604183654732200676539210301577),(1087,1031448024222597253),(1091,77077323039681759478710324),(1093,42540468506031606950707535528080441431),(1095,5838544903),(1096,42374132388109497791028127430919815206),(1097,4026966036),(1099,68726255427661),(1101,7859141737249454235781),(1107,53331683287072),(1114,5838905376),(1120,262474118076930293647676858374),(1125,14905541226988472623148),(1129,563017029469773901),(1133,77380587606836832525205666),(1135,9445804952208077619345),(1137,463924093772251215),(1138,46732801212438),(1139,51682885672982),(1140,563009333223923780),(1141,436884901204434981),(1142,1103494072113733764),(1143,5704745013),(1144,9408812373322977894598),(1145,468430990793293846),(1146,69825297104947),(1147,130857387319462),(1148,5838733332),(1149,1153061708313116883),(1150,8254898198),(1151,56628204453895),(1152,139103724535895),(1153,51682885394454),(1154,4161183766),(1156,1108012517094187174),(1157,9408839395470833500310),(1158,69827377725500),(1159,9002984002601855647877),(1160,972894631594729605),(1161,491573),(1162,69823350874134),(1163,126456656355462),(1164,9334935305786890158132),(1165,1067469668241670228),(1166,1134995625105686592),(1167,106115691282594),(1168,495453140528439366),(1169,73751596286481079238762665),(1170,77380587539269637263237140),(1172,12950091770787864870978),(1173,572025876515348512),(1174,1148557007965921461),(1175,1148541614803321025),(1176,9445881510652762488994),(1177,9445881521099733975233),(1178,1148557007630278818),(1179,1139544861513105604),(1180,1108012517094514854),(1181,1040450275608510614),(1182,69827377872990),(1183,3557064724),(1184,9076811512942943682710),(1185,572017632124526614),(1186,968383332164452484),(1188,6510256196),(1189,9003024536647971258573),(1190,69827377872958),(1192,69825297104934),(1193,122060287959175),(1194,69827176415297),(1195,9445881507353825247377),(1196,1035953273654026336),(1197,990910679573176468),(1198,1153061706232332450),(1199,1153060608197492924),(1200,6308946005),(1201,139104663273524),(1202,262470492037476332793191841836),(1203,1148557008570138820),(1205,9002970478057333629075),(1206,77380587539267994372153506),(1207,9445872513898734330044),(1209,47834460618772),(1210,9445746397716005191887),(1211,1148556458747240655),(1212,1139536614303375508),(1213,122602056712224),(1214,1153061708313141438),(1215,1153060607593390268),(1216,125908511531156),(1217,69823350833184),(1218,468430992873914404),(1219,7121280983148990349448),(1220,69825297129510),(1221,69825498669118),(1222,139104194699489),(1223,9335052421375286984858),(1224,77380587521269540660576461),(1225,382843355748802580),(1226,1148557008301629628),(1227,9445881507353825247392),(1228,1153051260939149481),(1229,1040432680804884615),(1230,1144045712428294318),(1231,1071980420332527792),(1232,1153052360450875589),(1233,140752992198832),(1234,869295894495019144),(1235,74357940935342691024781490),(1236,8449559153044570308740),(1237,121508719468666),(1238,69823350849574),(1239,74357940935341590908985522),(1240,125909249728676),(1241,45633759518740),(1242,13540387581146570522690),(1243,274854729019115366590001463342),(1244,9445881522749001547998),(1245,1040450275608494216),(1246,3911178174619298734121),(1247,1139514621721690274),(1248,4026966052),(1249,32040223973969267557703684),(1250,563007134804353069),(1251,12080472146),(1252,4161183782),(1253,1108012515215138985),(1254,69827377856604),(1255,69823350874150),(1256,54431530385428),(1257,76473634987712128990462130),(1258,936844940499099784),(1259,9445804942310728138925),(1260,5838979110),(1261,140753461969069),(1262,9445868003702574022860),(1263,1148555905367113890),(1264,6308945990),(1266,73752924623181822760534108),(1267,1787965337157812228),(1268,414377898519330836),(1269,14905446628855839596585),(1270,22542136033297),(1271,74357940935341591244529842),(1272,563000536660975669),(1273,135255434215631),(1274,10133700628),(1275,563017029805252677),(1276,81919790981188),(1277,1040433780048076967),(1278,5704687652),(1279,495453140528119846),(1280,9408965512754617892927),(1281,563009333223923732),(1282,557139516457641665558668968084),(1283,10804690952),(1284,869298644079460514),(1285,68725651431484),(1286,563000536661000252),(1287,9002839869819446468756),(1288,68725651152941),(1290,53332622876704),(1291,6510329948),(1292,9408965512754617868478),(1293,1148553160883396798),(1294,75566940623001157109170323),(1295,563017030878896181),(1296,963849490866184201),(1297,2751725575),(1298,7121298999747529801873),(1299,9999482902),(1300,10134659104),(1301,14462814863972964352041),(1302,12818104342),(1303,571992890025566240),(1304,3557081110),(1305,554003234286264358),(1306,1031448573777313925),(1307,29139205685253),(1308,68725651243059),(1309,8389304373),(1310,29139205799955),(1311,9371909852130196578344),(1312,47833453936662),(1313,1148553160883421371),(1314,141295700901952),(1315,53332153114644),(1316,999887088206897294),(1317,9076811516241478590614),(1319,311992929939422362203222278210),(1320,292766963879641105),(1321,959375034069352613),(1322,8265010628267090452500),(1323,9445746397715198877729),(1324,51131317657633),(1325,633901773084911518939671339176),(1326,9002984003701568995476),(1328,8389140528),(1330,9408852905718483189922),(1331,140753461944496),(1332,4058752127208035762198),(1334,486445391383175204),(1335,68725181661204),(1336,1013428126947508360),(1337,74357239914028594649227462),(1338,1139534415213011077),(1339,869298644079460476),(1340,77077212224100530763669666),(1341,9445881521099733999679),(1342,495453140528439334),(1343,138553499295951),(1344,68727664713788),(1345,69827377668156),(1346,314470321470415540720478142508),(1347,69827377856572),(1348,77380587633839737786450082),(1349,9445746396616225038496),(1350,9445872500154570481824),(1351,9445602263833815302304),(1352,9445746394417134698656),(1353,9445746394417134690464),(1354,1076417492459208774),(1355,68009752068147399820951688),(1357,1108012517093662791),(1358,32040297760945562395926534),(1360,1153060609606852796),(1361,1108012517093875847),(1362,1022420481855627428),(1363,1022418282630906004),(1364,140753462108336),(1365,15503483006),(1366,9408852906269715513494),(1367,1040457421158785193),(1368,2150190453584585924434242635448324),(1369,8449437547608159715461),(1370,7969876220142590550098),(1371,9408852906269715611798),(1372,9408965512753543241791),(1373,69827377725505),(1374,468430992873930790),(1375,1071978770998018193),(1376,123709555245192),(1377,9076798001593970114583),(1378,123709555261576),(1379,77379554359465331444252834),(1380,12684009522),(1381,454896551270432809),(1382,1139516821281816738),(1383,68725181661237),(1384,1108016365720871110),(1385,1040455223477338247),(1386,77380661402821425928437922),(1387,1135033556780195901),(1388,463926291520102436),(1389,9445602261634590810272),(1390,9261364533069014925476),(1391,140754602811585),(1392,77380661402821424854696098),(1393,131400163369022),(1394,1098996520874180756),(1395,74356907868128918664118280),(1396,9002857885867424759941),(1397,1747442840008957956),(1398,4612172464368527310884),(1399,32039670540121858879045636),(1400,6174711876),(1401,5704515592),(1402,743151119899574340),(1403,981897982156251301),(1404,1342316552),(1406,68725987065921),(1407,126459138875433),(1408,1130538762374013126),(1409,218257487486980),(1410,495453140528414761),(1411,77380661402830224773333190),(1412,572007736318550042),(1413,2751725573),(1414,55528894308372),(1415,9445881518899099697314),(1416,108312969494662),(1417,9335065929424920166576),(1418,563009333223759925),(1419,968371786755506323),(1420,6174711890),(1421,6510256210),(1422,8302007727800557535380),(1423,122408425186410819356295234),(1424,53332018855968),(1425,490942942623146004),(1426,572010485164728400),(1427,119688342092277903713206338),(1428,134702322122836),(1429,5838979091),(1430,507923),(1431,3833684932140026570734883171827778),(1432,10805764116),(1433,53332421550148),(1434,69825498669088),(1435,572010485097603104),(1436,140204712845502),(1437,1153061709319692478),(1438,9445881522747390746814),(1439,5839044670),(1440,8389402704),(1441,633901773490789448500026712148),(1442,1139534415548506272),(1443,140204712845505),(1444,418872699906048006),(1445,1144034165945630846),(1446,35737148137504),(1447,3837386691975785865248),(1448,468430992672604201),(1449,56631627399209),(1450,1139536614907412668),(1451,1153061708313116865),(1452,1153061705292308575),(1453,77380661434362020106969276),(1454,1148536666665402575),(1455,1139529467276443853),(1456,140203236540623),(1457,222655533981702),(1458,981897982156210240),(1459,8523227183),(1460,69823350931488),(1461,9445881521098727366875),(1462,1004420928631717972),(1463,3099395315889445421062),(1464,936845490254913671),(1465,1153051260939264175),(1466,1148541612991152304),(1467,76775201828339497806086180),(1468,8275485590897981956027835883208736),(1469,1108007568553975958),(1470,9408965512753543913662),(1471,563003285440167968),(1472,16912310332),(1473,38085074315869460290191404),(1474,77378373745322211875921940),(1475,8389484636),(1476,869294245227577508),(1477,35738154803217),(1478,8523287566048020906046),(1479,6571768138067424790125688861827108),(1480,68726054076475),(1481,68725651284027),(1482,8389361723),(1483,9408965508355497582782),(1484,9002984002601856040981),(1485,69827176046639),(1486,68725986992195),(1489,3288719382),(1490,140204712960220),(1491,77379960255384546129690686),(1493,563003284902903825),(1494,106115355779234),(1495,9999482888),(1497,8486511185232728072233),(1499,127008023158934),(1500,46731995906065),(1501,8523595835),(1502,37480722203628425615786028),(1503,463926291520200745),(1504,58830852235300),(1505,9076798001593969721415),(1506,9076798001593969074199),(1507,8523395679381877997718),(1508,130300517253180),(1510,7859209291242790887558),(1511,32039854998555396720312336),(1512,118211795656837),(1513,68726725247067),(1514,8389304402),(1515,53332488618049),(1516,1148557009711120606),(1517,1040453574210543639),(1518,42041825443638678169279933591151755396),(1519,4685932413567103205380),(1520,1008911881727639639),(1521,27491079413798),(1522,9076838540037124849798),(1523,1148557008100319422),(1524,73753182891143742128267432),(1525,1153045214162182304),(1526,118761216065669),(1527,562985691106394148),(1528,73752444949314404689027219),(1529,477438192128532521),(1530,56631627259945),(1531,9445746397715535364256),(1532,8191327264457340993574),(1533,69823657410009289765077124),(1534,55528894382085),(1535,468430992672219143),(1536,468430992873758767),(1537,76170185763930494244798588),(1538,1148556459484610662),(1539,46731995906053),(1540,69820151979125755559075862),(1541,262473817100029646078455365636),(1542,9335178535360133865692),(1543,468430988847120391),(1547,1135029716073300092),(1548,633902074024950215651345022992),(1549,1153061709319676109),(1550,12818202662),(1551,1153061707843240112),(1552,486445941273698372),(1553,468429892825489444),(1554,262470492037476332790708486148),(1557,5192923322995532342541559224672418),(1558,69825297129531),(1559,1153061707843354814),(1560,77380587606821988312883362),(1561,972895723387936791),(1562,1153060609606852828),(1563,1148557008704381135),(1564,9003002018100078477460),(1565,108864805675144),(1566,103908211408928),(1567,972895730300346391),(1568,65289927250907729248911380),(1569,1148544911525945506),(1570,8389353557),(1571,9076798002144061571207),(1573,468396903785209861),(1574,292768063793922070),(1575,459414994304696340),(1576,4021840609817492029444),(1577,1144020420103487504),(1578,56628405936150),(1579,3837386693622905561120),(1580,3689713644246086500356),(1581,32038969451239472898433028),(1582,631423777755163390550354501794),(1583,77077728904088974469177506),(1584,1468220762757849127),(1585,269901155104287026273338302525),(1586,125907236061293),(1587,1153047412648550576),(1588,1067410293204492356),(1589,9408979023553499766974),(1590,2990417),(1591,1153060606586691772),(1592,604183654732200676539210301572),(1593,9003002020299101733012),(1594,1099004218327867565),(1595,1099008066954502308),(1596,116004785676310),(1597,9445746396616023343249),(1598,7859128219301800099880),(1599,6510329941),(1600,58337681405932864185581713),(1601,5839044627),(1602,9445872506202488479932),(1603,140753327890608),(1604,563003285842878496),(1605,563000535318634528),(1606,1153045214564909216),(1607,1153045214564901024),(1608,1153045214564941984),(1609,5839142982),(1611,68725181661252),(1612,77380661308244735987212496),(1613,46734747664437),(1614,5704802357),(1615,1648386740299874343),(1616,1139534415213011140),(1617,139103590695076),(1618,75566940623003906559590578),(1619,9003002018649834406021),(1620,6509740052),(1621,6510313552),(1622,3557031958),(1623,6509994006),(1624,53330676203540),(1625,2576168108166656024956687278940204),(1626,9335178535360133562461),(1628,1153061707239112879),(1629,57181517258799),(1630,1153061709118496990),(1632,1153052360450580625),(1634,53330676531260),(1635,13221158997),(1636,5838733320),(1637,9335065933273747423377),(1638,1153045214564942039),(1639,130857387704535),(1640,69823350931504),(1641,7674714826158011154568),(1642,562985691710398496),(1643,139102651064525),(1644,46733606690866),(1645,4362510356),(1647,8744783630414852522182),(1648,1153061707440578750),(1649,140751381332143),(1650,127002116546622),(1651,5704785973),(1652,1031443076219551892),(1653,118761685901447),(1654,51682885287958),(1655,5838635016),(1656,14831853662),(1657,981901280825409620),(1658,57181517406249),(1659,17614360195767043513140630773060124676),(1660,999917329072046230),(1661,35738289045521),(1662,1040455773166305414),(1663,14227628085),(1664,9002857887516893552804),(1665,4362584124),(1666,8389140542),(1667,8523849793),(1668,292763115857379348),(1669,1139548160047980764),(1670,69825498636358),(1671,1031448024491663508),(1672,22542136016913),(1673,1153061706366836926),(1674,9335061429123894853728),(1675,1153051261006373040),(1676,9445872502352050094242),(1677,1153045214564942037),(1678,1040432680737775752),(1679,47834460635158),(1680,8818579613909079687364),(1681,1148548762367180998),(1682,3099395315890183536646),(1683,140203236311206),(1684,314468809833471633322033012780),(1685,10773132750418941878293),(1686,262463237744553761983627837444),(1687,563003285440069692),(1688,51682885484566),(1689,6308945982),(1690,563017029805056045),(1691,563000534513369133),(1692,47834259144711),(1693,9408979023552627589310),(1694,6308945939),(1695,1026938924687958057),(1696,4362256404),(1697,53332622835729),(1698,8389320789),(1699,9445881440825787473990),(1700,140203236565207),(1701,68727664902209),(1702,1013428127618597000),(1703,14647106643978392584196),(1704,1153061705090981983),(1705,1144039660952993897),(1706,140200551743650),(1707,9261373532570748764310),(1708,631423777755100336306609701014),(1709,572025879535558743),(1710,2398355985748044619813),(1711,1157564755163988064),(1712,495452590436589606),(1713,311992929976338370547801489474),(1714,68725987065941),(1715,1013431976379072662),(1716,121502545084448),(1717,66498779337645340180627590),(1718,20771337617170997999964174930765987844),(1719,5838782483),(1720,563017029335531597),(1721,722988418703555085364703068164),(1722,14315123789751604518916),(1723,6308945958),(1724,53332488618001),(1725,1134986277444886544),(1726,1148555359436914863),(1728,77380587539285038480343136),(1729,9408852905719624155286),(1730,16980418723),(1731,563017029805154349),(1732,999917878961578119),(1733,69826371084375),(1734,8302034716959037333646),(1735,69826370846742),(1736,3763487110841554223108),(1737,2576128491667288936085707345477676),(1738,1022438075987951764),(1739,1652857348336697348),(1740,130855843766437),(1741,1319590975911280644),(1742,2028404386586195586886435954900998),(1743,1008926177124515936),(1744,140754468847821),(1745,262474421489161483201370275844),(1747,495453140527923222),(1748,495453140527947798),(1749,69825901010991),(1750,633901773675279406685503455420),(1751,454892702778335252),(1752,68723436593188),(1753,119687567288493311217205314),(1754,1648378493358686257),(1755,8117540287063663362181),(1756,8117526774614708363397),(1757,5838979122),(1758,5838979125),(1760,4362584112),(1761,125909249466501),(1762,563003285440184340),(1763,46732801130504),(1764,56631157776425),(1765,77380661366775030884261929),(1766,10805747734),(1767,2147647507),(1768,4161232934),(1769,572013784303591465),(1770,1548341),(1771,77379554481080115716956305),(1772,9445881521099197178046),(1773,572024229798355023),(1774,127002116628567),(1775,47834460495913),(1776,8302025743299115614368),(1777,68725584339012),(1778,32947139744644019507281964),(1779,3837377684775725506565),(1780,468430992672546863),(1781,292768064666509353),(1782,53332622876689),(1783,65289300052602024003633172),(1784,252559716987521837668862337028),(1785,633901773933502296321089151138),(1787,468412297619251205),(1788,123616465476733269268643844),(1789,572025878461669447),(1790,572025877991931983),(1791,569517103277352646072343863432),(1792,4362240008),(1793,1157548810567663656),(1794,563017030409134125),(1795,499956188252192790),(1796,22541464928263),(1797,3837314625581896466439),(1798,14462814842529937571886),(1799,68726725025851),(1800,3689691126247949647876),(1801,436899746557763616),(1802,4501469469831491633191),(1803,3689691127350883926025),(1804,477429394961874984),(1805,9408979014205906002082),(1806,572013782290120726),(1807,572013782290145302),(1808,35737684967444),(1809,1148557008704020642),(1810,123709555261636),(1811,139103590686896),(1812,1139536614571647164),(1813,30225949706237499448532996),(1814,5192923324203904674262835413663904),(1815,138546988802140),(1816,2576128482901506729126833940480006),(1817,140203236565190),(1818,119688268305299409180672066),(1819,139103590449316),(1821,46732801286149),(1822,16912310364),(1823,68726725247027),(1824,141304223498304),(1825,1153061709118496958),(1826,140203236565158),(1827,1157564204535513140),(1828,270245116042616837),(1829,1112523264218669252),(1830,1153060608197550268),(1831,6641575533349660557364),(1832,747666814557536356),(1833,12027628455864977121286),(1834,1099008066954502340),(1835,77077544409610695080321148),(1836,76471347307691621823561876),(1837,2150175607069896720337864199553028),(1838,1819512527936544812),(1839,68726725189692),(1840,1153045214564942040),(1841,1135026966690889852),(1842,1035947774888738918),(1843,47834259169287),(1844,1013416031178530978),(1845,981897982156111924),(1846,125907236135081),(1847,981897982156013608),(1848,9335065917328211648672),(1849,77380661420849020724936866),(1850,140754602934447),(1851,9408979010358152175778),(1852,1153045214430691535),(1853,563000534983155748),(1854,56630687875113),(1855,1153061707239112815),(1856,562985691710447648),(1857,102266461036706),(1858,6862949995027451101320),(1860,73751411801025943365296276),(1861,10847144917140509089798),(1862,9445872500154369196054),(1863,495453140528414767),(1864,1067443828376248418),(1865,477429394961661972),(1866,172884213794315999365151217887529065201710),(1867,8449478080004202184840),(1868,1842018981268070406),(1869,252569087675446006927650267140),(1870,4686022481709682016260),(1871,141302344679488),(1872,9445872502353862238414),(1873,626465670110148971608518500514),(1874,15369609380),(1875,9335065932723052249140),(1876,9408843893572164190248),(1877,129757741392005),(1878,3136216737647807332357),(1879,135805055565988),(1880,126455716831366),(1881,2535563671855448907461402672087084),(1882,38085074315869460290175015),(1883,311992928795602618697516417046),(1884,10804707348),(1885,140753327726768),(1886,633894217187840461862312919216),(1887,114362363207689),(1888,89162190343223924555874370),(1889,311998672742776795077575876654),(1890,7674777876553801015432),(1891,262463238002884740209226858500),(1892,9113637413006729183379),(1895,51682885386247),(1896,53329065590801),(1897,53329065574417),(1898,103907405889556),(1899,564564738657337358550276563076),(1901,1139541010806202530),(1902,1153060608197492955),(1903,2576128490155799620174094575067180),(1904,139103657287785),(1905,1130529415652671701),(1906,47831507533831),(1907,9445872500154771898576),(1908,9076838540037124710535),(1910,98966181159044),(1912,270245118056177705),(1913,69824827367477),(1914,1139536614974202025),(1915,1026919682362122292),(1916,2751627281),(1917,9445746397716005167309),(1918,65894242622850078675615876),(1919,123709689569413),(1920,9408979012007419617442),(1921,9224358429639392583858),(1922,238718270792957957),(1923,1153048512092766342),(1924,9445773417113672024197),(1925,936857587297812502),(1926,17614238565688953697295509570730377220),(1927,126459139391593),(1928,1035951070872674400),(1929,14831755346),(1930,1144040760464621673),(1931,1144040764491153513),(1932,1035953270701236276),(1933,77379959755438803841941536),(1934,252569087675446012425476915204),(1935,126459139350633),(1936,1031444175731146949),(1937,124809201172684),(1938,1153060608063275196),(1939,33551602663466231138934790),(1940,47830903455763),(1941,9445872510601273245915),(1942,68010268698602297288294545),(1943,9335047913926496157736),(1944,9335047913926496256052),(1945,8117540287062857785477),(1946,8449626720235536687237),(1947,9445602264933595472032),(1948,571992889958408224),(1949,141304223744096),(1950,3763563672035219521540),(1951,105564390883361),(1952,8301967182756507205777),(1953,9335065932723455115348),(1954,127008962683044),(1955,1076430136238858262),(1956,1819512527936528430),(1957,1819512527668027438),(1958,76473561115164142496030925),(1959,10804707336),(1960,123157382332449),(1962,127002116546625),(1963,51683154124822),(1964,69825095983126),(1965,69822545518633),(1967,7674566190327542120583),(1968,1076480171736342663),(1969,1139540463600836772),(1972,1139531116745236676),(1973,38085074315869460290248750),(1974,6510272565),(1975,9335119974269716119636),(1977,6510272532),(1978,1153061699789250623),(1981,9445602264933595521193),(1982,105009669398550),(1983,2251609936497372893390938084573223),(1984,2147663877),(1985,6509740037),(1986,6509740040),(1989,1819512527936364576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea14ec6330cc5 0x2a72186c6ed04de 0xfc626b84d900a6 0x36c0388df91b21) (w 0x183c26d8123024e 0x184620b858d9616 0x162a0e0c1c10c79 0xc3a31dc54d0a36)) (q (w 0x16a42d788d7169e 0xcdc24285c5045a 0x33c1db87010c3e 0x27434d858f0862) (w 0xe6c31d828b0b02 0x18443018db2819f 0x702187cb0b0aa2 0x1c942ee85e30f96))) (q (q (w 0x3c2a301c4a309a6 0x178a26ac3c509aa 0x1f2c26a85dd0382 0x164423986030b1a) (w 0x235c607830f0a52 0x62c58585a90b5e 0xcdc44c88dd0b8a 0x18ec380861f1c6e)) (q (w 0x3e2a0e0c5510aa6 0xedc0e0430f96c6 0x160404e869b019e 0xe6c0b3839b0516) (w 0x2344149822c819f 0x17142d78f151112 0x1a6c16b85fd076e 0x27438080cf0736)))) (q (q (q (w 0x33e145861f0b02 0x70634b82d3014d 0x2662116c13f14b1 0x44c6a7428b8e1e) (w 0x14541898f1a8227 0x1ae45d287011542 0xb4e43082938c3e 0xb5e43887db10b5)) (q (w 0x1374228851b1849 0xcde2c7858b0862 0x36cc1cdc477114d 0x1c6c3958079066e) (w 0x1e601180db13ce 0x49c06c888f05ae 0x44400181dd0246 0xb5e0678f6d02c2))) (q (q (w 0x146e16b81671169 0x6741b088651191 0x1d143808e230526 0x1814412821d10b6) (w 0x33c0ee807916c6 0x223c00181270046 0x146c0888cb1024e 0x36c394419d85ae)) (q (w 0xb5c0b3819c843b 0xb5e3878c30833b 0x1e219bc485066d 0x8c19b855311ba) (w 0x4440918127111e 0x67400180cf03ba 0xedc1fe407982c2 0x6760748c4e819f))))) (q (q (q (q (w 0xcde221843f0b89 0x30ac32284651371 0x2e94550812d0d0a 0x1ae40d58ef51b0a) (w 0x175426e412d8e02 0x17e4436436199da 0x36476a443f90de 0x1a2c34d8d950dc2)) (q (w 0x12160838cae8887 0x1d0438b888d0e41 0xadc15c810f033e 0x48c68482cf04c6) (w 0x3a41ba836f0596 0x3924094419f8646 0xc8c074819f0573 0x110e0c58442833f))) (q (q (w 0x20f445d89bd10a9 0x3a3228dc8bf117a 0x14f468d854b18f2 0x390404e858d8222) (w 0x1c342c645d580f2 0x3c3c03c851b0b1b 0x180e3a18f3a8a37 0x1e445e809d107a)) (q (w 0x1e404e8e411e1e 0x1c345b484ce8c23 0xbe452d831306ca 0xd9429e817b02b6) (w 0x184438685d50a36 0x3c443018e40899f 0x1e445e809d107a 0x14f47718c0c8a37)))) (q (q (q (w 0x1a6c267861f0a36 0x2d8c7948722899f 0xdd41a489eb0a37 0x20ca1a4c15f06de) (w 0x1a6c7a645d582ea 0x8d2301c4f30a7a 0x2d8c7a446118c66 0x100c02e83f88c77)) (q (w 0x1c760ba817a8da7 0x2e12395c81705ad 0x3a423e86690dae 0xfd468a872b10aa) (w 0x133c34d886b0556 0x1c721fac0791c82 0xfd429e80791c82 0x3b9c73c8b648e57))) (q (q (w 0x14f4301849109e6 0xfd439580791c82 0x1cae0ae87ea87eb 0x222c68a820517c1) (w 0xd9434d8f3b118a 0x2cfa102c0791176 0x1cde088834d1c3a 0x1d0e23e84890021)) (q (w 0x133c2c687370409 0x57c0cf43f587ea 0x342a3edc1dd033f 0x206e6c2853d1be6) (w 0x209e53482e90bc9 0x360240dc70d1035 0x3904155828b1a2e 0x220e03c886b0c3e)))))) (q (q (q (q (q (w 0x1f6e44185b30fb5 0x1e43ed812d10a9 0x4b439b88c4825b 0x1372096c0791106) (w 0x44459f8a690dd6 0xfd440d812c8e6f 0xa04668412d899e 0x39e42b28e6487eb)) (q (w 0x1c342798d1b0c06 0x4b403c88bd0a7a 0x21ac387809c825b 0xacc491409d80f2) (w 0x133e1a2891f05da 0x261a154c2a91449 0x1ac72c823303a6 0x57447c812701b2))) (q (q (w 0x44426782a90fd6 0x274480833d05e6 0x205c096869b10d6 0x288c5b1409d80f2) (w 0x57c6a084cf9f16 0x2204441c1110fb7 0x27403c883d117e 0x1e4102809c80f3)) (q (w 0x23f40738e9c80f3 0x2cac0af811111f2 0x1e604e8079069a 0x276348868702f9) (w 0xf203cc58d00f1 0x8cc1a0403d84a2 0x1c7c401417d846e 0x16360af8126840b)))) (q (q (q (w 0x2a8c47b8277041d 0xafc1d089fb0476 0x24da38fc6890582 0x4b42d7869b076e) (w 0x13c4270407980f2 0xc4c5c0412d8ad2 0x23240ca8bc09117 0x229e07e8ab2911b)) (q (w 0x138247bc5230d99 0x294247ec4a709da 0x181c6b0490782de 0x190456849238c12) (w 0x251e33f84e0924f 0xda24a7c9b30971 0x14d42cf4369837e 0x15bc79649698aca))) (q (q (w 0x22a440888cc92e3 0x10e430d49999186 0x17b403481d89367 0xcd45d649bd8bde) (w 0x278e56d8a8f158e 0x13924fdc5371cc1 0x1e44344a138cf2 0x1a9c3814a2590ce)) (q (w 0x293602481288e07 0x29660c381890d2d 0xcfe313833f0dbd 0x296e42885b710a5) (w 0x297e03c85b70f8d 0x6400780151026 0x29ae1e884e094c7 0x25d2547c4f10b49))))) (q (q (q (q (w 0x13c453549758ace 0x13c45494a6b8ace 0xe8439e8e249527 0x13c400b801b0022) (w 0x20ec2ff88ae9533 0xa142db8cf2953f 0x2ace34884e09547 0x27ea069c56701a5)) (q (w 0x19e44a349fb8ac2 0x4b6353812c928f 0x2b1e5498b3109d1 0x192e32583dd1a45) (w 0x107a489c3311225 0x1d4a1e5c1cd0796 0x34ea20fcc8b1726 0x302a568c6a70ad2))) (q (q (w 0x1b3c09181290092 0x2bee0bb80b895b7 0x2cae71980691c89 0x249e35483d3124d) (w 0x4da5c2c32f1de1 0x2a9c51a450d8a1a 0x9c5774a358366 0x4a425e84b90092)) (q (w 0x1342f14aa78246 0x208641081270096 0x49c15d804b1a59 0x313417682f11f02) (w 0x1a542704b9f965a 0xe942704ba18d12 0x2b443e84ba98746 0x21a25d8c345069a)))) (q (q (q (w 0x5a45284bb5896a 0x16dc03c889e94a3 0xbcc5048e889783 0x6140c485f29797) (w 0x2f8640986a907ae 0x30362bc85731cd5 0x303e429807914b5 0x2bbc3be821f0e9d)) (q (w 0x9140f9421f879a 0x1d3a536c19114da 0x2ffc3e182ef0576 0x87e25a821f0c7a) (w 0xbac02680c70cb5 0x32ec6f4837d05e2 0x187c7b140c7838a 0x129c34d8a588cb7))) (q (q (w 0x24a42ad4c118d72 0x304e1a68d8e9253 0x1b4260ac43b1d29 0x1a9c6084c278a2a) (w 0x15cc2bc842a9823 0x1ae43808aa09853 0x1a6430f85cc9857 0x25922e6c1890306)) (q (w 0x127c25c4c4988ae 0x6240c189b0992b 0x2a2e29d8a8a996f 0x86265fca0b0971) (w 0x330e3ff833d0d3a 0xf32668c52b1399 0xf3641288090f32 0x17762ef8c610bb9))))))) (q (q (q (q (q (q (w 0x2f4a3ccc52b0da1 0x148c50148098a32 0x2f4e0ba8a90904b 0x8dc11583430431) (w 0x31860758cbe846f 0x168266ec5310626 0x18544e64d158a6a 0x14ec29a842a9a2f)) (q (w 0x13e249804e9a77 0x2a9a513ca27098d 0x3bc3914d4f81d6 0x1a7c2654d6181be) (w 0x1a8c2624d7f89da 0x13e429689289b03 0x33e60838cf89b4b 0x1f1a6dfc2c501fd))) (q (q (w 0xd7c1544df39476 0x38760ae88f89beb 0x311a71cc15f0f99 0x15846234e418ace) (w 0x1b0412a8d229c93 0x32f431f868b0d7e 0x19b426d42558e0e 0x31ce3518c728d83)) (q (w 0xc1c114835d0685 0xd0e24583fc860f 0xd7638984971bad 0xdc2691c0dd0e35) (w 0x3d7a1b8c5ab1bd2 0x28e45654dd780f6 0x147608d3c9597 0x184c23e8d98800b)))) (q (q (q (w 0x12543fb461395ee 0x2bde03580770806 0x3cca72cc17517d5 0xedc4d44e658086) (w 0x4643e84e7999d2 0xad45f74e87822e 0x3a36074893e97df 0x14d45a58e8709d1)) (q (w 0x3a5627784a71296 0x5846f78c3f0245 0x37be06c893e987f 0x3ec3e883d9187d) (w 0x3a544628def10c2 0xedc277869f0316 0x260401f80d908c2 0x11bc2714def9156))) (q (q (w 0x157c2c44e9588d6 0x3a767748be48abf 0x29ce35483dd14e5 0x399429d85350021) (w 0x132c33c8a6a9d83 0x3a1c021803f1d82 0x39ea765c4a709da 0x32bc4304ecd8662)) (q (w 0x34fc76588c5020e 0x3b2e76588c51092 0x212426880090371 0x3b344704ed59bde) (w 0x399426585150d36 0xfc02184a70316 0x3b5469f886109de 0x34fe4558def1092))))) (q (q (q (q (w 0x3b0426585671425 0x284e27684a7007e 0x2d2c3e8856707bd 0x132c29d853501f6) (w 0x284c0dc86a31b02 0x235a0dcc4ed094e 0x15ac4178bfb15b2 0x13b442488cf0316)) (q (w 0x23140dc80430752 0x22ac6f78ecb1a7e 0xf7e33c89408373 0xf6434480d70fa1) (w 0x141428584e309ca 0x235c78b898481af 0x129c0c5893b1283 0x10c74383a9119e))) (q (q (w 0x284e4558def09de 0x36524a0c941119d 0x1f4449c85050196 0xd402c81ff1696) (w 0xfe41ff847d0912 0x1aa45db83d70fda 0x131a0ffcf1709de 0x4a408380d901ae)) (q (w 0x2d2c462816b024e 0xfe423e84910912 0x26746cc40d7894e 0x1a8c5f84ad98452) (w 0xfb456c81bb17e3 0x1fdc3e880d707ae 0x1ac01a808300fa 0x2d242c840d7894e)))) (q (q (q (w 0x21840b5893f039a 0x62c3e880bd17e2 0x39ea0ddc8c511ae 0x218428a87771e96) (w 0x7c0d48e65075e 0x248421c826b0376 0x23842df85bd0bc6 0x1fdc5a585ab1ed2)) (q (w 0x11cc24a848911ae 0xf141e883d707b2 0x35c1ff84031582 0x233c253818b11ba) (w 0x37bc0dc8a1303fe 0xcc416740d79156 0x22ac27780d68373 0x92c122837481af))) (q (q (w 0x7fe1a289048377 0x62c0dcc0e90371 0xe2c6e68e8887db 0x7ee17981fb03a2) (w 0x48c0ae82a90fed 0x1ac4d2477785e6 0xa541c5815b024e 0x7ec3bb80d91d12)) (q (w 0x1f4406b88b90222 0x22ac17986a312d6 0x68c417891f0352 0x1dde417891e83f7) (w 0x2194509c43916dd 0x223c68e88d71282 0x48c09380db00d6 0x22e446781110316)))))) (q (q (q (q (q (w 0x357c1c94ad981ae 0xbcc56c815b02c2 0x20bc50482950eee 0x7ee0d581a303f6) (w 0x3b0a3bbc4ab17e1 0x36f417789c104ce 0x23740fd8861056a 0x22ac03c88e10316)) (q (w 0x35c45c811106ca 0x2b6618e836883f7 0x27045c280dd01da 0x2d2615a82ef127e) (w 0x62c44c88dd10c2 0x2124088807911c2 0x4ec09e86d09a7f 0x13cc57b812719de))) (q (q (w 0x2bde088807911c2 0x357e1ed807b07f9 0x6f46cac6510205 0xc4c1778391078a) (w 0x38fc0b8891f0d82 0x314c29586c90da2 0x2bdc4628ed10fee 0x16bc1db85c50c2a)) (q (w 0x20bc78a8d530362 0x2124088807911c2 0x30626cccd3f0d46 0xc4c1e281bd1b2a) (w 0x38fc36886c105de 0x314c72a86150d92 0x37fc0e285e69833 0x12540b88c1911ae)))) (q (q (q (w 0x231476887f718a6 0x29c5f8851509e6 0x1e447084ab01f6 0xedc35188b90222) (w 0x1d46cb863c8bcf 0x7cc0fa8da71746 0x39f40e283c71ade 0x12546af4ba38222)) (q (w 0x2bdc76888c49833 0x395430a8c190fee 0x1f440238ba311ae 0x6c40d983b70bce) (w 0x22e4088818b1132 0x13cc71245e78d46 0x1fdc76888c515ef 0x2a726afc3db1832))) (q (q (w 0x136426d8a9d88ae 0x19c430b84f71b2b 0xecc2df85c30c26 0x11c0db8d5f0752) (w 0x21240c588dd0016 0x36526cbc5d1119e 0x19c430b84f7022a 0x16fc2e186130ce6)) (q (w 0x62c1d48a530766 0x1ac7c245c38ba2 0x1fdc24a81710176 0x2fc427988c51da2) (w 0x9340d787d10956 0x314c24a8cd28177 0x13cc56041af8fee 0xd40d78ed1118a))))) (q (q (q (q (w 0x365c2e180bb036e 0x44403c88e111ba 0x36642f3803b119e 0x2ee42488b91a7e) (w 0x2ec46b81c71745 0x62c44c85e7119e 0x22e46cc8d3f1092 0xea42df88ce8177)) (q (w 0x126433884cb19d2 0x22ac0fd80ba835f 0x5b426740bb81ae 0x237444c80bb10ee) (w 0xedc2e188ce836f 0x23745d188d71c4a 0x1e4470818b1132 0xf1427981dd0222))) (q (q (w 0x13cc0d784db1c16 0x44406c81b7118a 0x77469f86a30316 0x350445580d71172) (w 0x22e408880bb10ee 0xc4c61341af81ae 0x12ac07d896b014e 0x39546af86150fa2)) (q (w 0x3c546a981b3076e 0x44403c88e1035e 0x34fc35180bb05f2 0x22ac06b88b903ba) (w 0x19ac0d58b76835f 0x62c4e086cb10c2 0x136469c8a9c836f 0x10dc33684fb0d82)))) (q (q (q (w 0x71e2da86d10d96 0x7ee365866b0b81 0x1d24745888f0b19 0xd2c1a382ef0e9e) (w 0x7ea267c11105da 0x133c1948619038e 0x31320e3c5f90222 0x19bc6a541fb82c2)) (q (w 0x22e4455807911c2 0x13ee05d887701ae 0x163643b832b11c1 0x1d646b1834b03f5) (w 0x1634366882d09f2 0x115c27d86190c2e 0x19d415d890309b6 0x226446e81c70cde))) (q (q (w 0x21840d588cf0222 0x238405d887717de 0x35c45c88ab00f2 0x71e0d788490316) (w 0x13ec2df861716dd 0x6ac4678673057a 0x49c4478cb110c2 0x2fbc0d7884902c2)) (q (w 0x23840e381110316 0x35c45c88ab00f2 0x1d320fdc0bb10ee 0x2bb44328c23000a) (w 0x133c1b18964800b 0xd2c00286190c2e 0x7ec17682ef068e 0x32240938f81111e)))))))) (q (q (q (q (q (q (q (w 0x44444c88dd02c2 0x2fbc43081ab119e 0x1e447080bb10ee 0x62c06b88b91156) (w 0x160e381af1092 0x2b0469082070cc5 0x12442e889410752 0x237430a8619099e)) (q (w 0x2fbc43081ab119e 0x1e447080bb10ee 0x21240c580d71172 0x1446284f3035e) (w 0xca426741fb9156 0x23740fd81b710ca 0x2fbc43081ab119e 0x1e447080bb10ee))) (q (q (w 0x62c06b88b91156 0x6de0e381af1092 0x136c1d483c51c49 0x6dc33986750b7e) (w 0x71c00288c509e6 0x2fbc43081ab119e 0x62c08881af1092 0x22e4455807911c2)) (q (w 0x1605d887701ae 0xa4205dc4ab0995 0x1c8c3ae810f00da 0xdbc13187570e9e) (w 0x114c23c406d86ea 0xbb206bc5910b16 0xcac39941af9d6e 0x12e41d48924836f)))) (q (q (q (w 0x158439741c78976 0xd8e1eb8e2483f7 0x1a8c25580fb0991 0x13ee1958b688977) (w 0x16422c6c707183d 0x3aea2e0c5230f22 0xf4400845c38c52 0x110473545e78e7a)) (q (w 0x2c72309c50508ca 0x14d47354733877a 0x123c2418e6a8e7b 0x1d2671f82ee891f) (w 0x2fec08c81171751 0x240e00580fe905b 0x2496240848d1cd5 0x250632f829b0c9d))) (q (q (w 0x56c0bb8bb90fbd 0x2bb615d8368953b 0x1f7a4a0c9410cd1 0x351442f4b1d82d6) (w 0x2a6c26b4b778b6e 0x31c10f4a9b927a 0x2ddc2be88529747 0x114c6a74ba990c2)) (q (w 0x152c4484bf196fe 0x217c42a85230f5a 0xc4c000815b153a 0x7141af838d0726) (w 0x218435387ff05ee 0x7742fe8b7710a6 0x2ea42d6400190b2 0x1a9c3ff8001054a))))) (q (q (q (q (w 0x65bb885310c2 0x2d5a448c57d10c1 0x2184000863f1752 0x2a762448c668003) (w 0x25b614d8acd12d9 0xd8c22483b31cd5 0x1cf25abc4a714e6 0x1a7c230808b1296)) (q (w 0x13b42538b571e32 0x2d5e3108e548e7b 0x1fb41eb861307f1 0x12546bc87de8c27) (w 0x118428a8b7788e6 0x2fee0b581289753 0x100c03580830fbe 0xedc4c080d91752))) (q (q (w 0x184c42c85fd1062 0x49a309c3b708c2 0x20c3ef8ba982d6 0x24ec08389bb00d6) (w 0x15d4735493b894e 0x1fb449d848908ca 0x11963098f191dee 0x1192309c61519a1)) (q (w 0x1cf442a446589de 0xfc266446588ca 0x188c4e681b50a2a 0x39542e5885f0c2a) (w 0x174434f85b31232 0xa04331473d8b5e 0x26ee0b3884a9277 0x151a0d6c1ad1361)))) (q (q (q (w 0xda41774c278882 0x212a629c675093e 0x1c2465e4bd797ae 0x1f7c6bc885498cf) (w 0x145423984950922 0x118c47d88f09a7f 0xd34377446388ce 0x352e3118e5488cf)) (q (w 0x31826a9c52b10a9 0x357e1958c618a62 0xea46a6c4911a99 0x3ac09484bd00d6) (w 0x23fa6b1c15f181e 0x5d464748ff97fe 0x15ac3868d631096 0x3a9c3154bff981e))) (q (q (w 0x27ec78c83d11cd6 0x13c4386836307f2 0x32f2315cc0f0922 0x2b3468c4c0d981a) (w 0x155456d4d638e1e 0x2c4c42a8525142a 0x215c42d83750502 0x119442880eb0626)) (q (w 0x303c78c83d702be 0x18fc6d08c0c9af3 0x303660786b90e02 0x3c646068d7910c1) (w 0x21442398b209af3 0x150a6cbcc0f08ca 0x41c609834d1b6a 0x1b726cccc0f09d6)))))) (q (q (q (q (q (w 0x1a346d0c6e10ca2 0x366433f8691199e 0x152c2aa8b1f0f92 0x16442c785150a42) (w 0x215c2fc885b109a 0x119442883d70d52 0x3034430816d181e 0x11141fe47c99e32)) (q (w 0x1f947358da10102 0x12b404e89f3199e 0x1a3433f8691095e 0x3c641eb86a91dee) (w 0x12c178409d981e 0x49c3e289e7069a 0x2b6c0838d9901be 0x1b3c2a5855509d6))) (q (q (w 0x303c42d884d0b16 0x6f44c4404b82da 0x40a3e2c5f30cff 0x19f433f868b1b42) (w 0x12c28a85830f8a 0x5b46cb87c9013a 0xf5c35488570bf2 0x303c23288511af2)) (q (w 0x12e78c8c0d10c2 0x13c43158c6f0869 0x12c42a8e470922 0x3c641eb84651af2) (w 0x5844fa404b981e 0x39ac2ba84eb01d6 0x2b34145809d0c4a 0x268c35489cb0ffe)))) (q (q (q (w 0x2c4c42a88510e1e 0x3bdc025884b0556 0x3c6460783d708ca 0x125458e8d96813b) (w 0xaac5898855013a 0x3bdc232804b1096 0x12e78c8c0f07ae 0x34fc04ecedd1cd5)) (q (w 0x358c54e866919c6 0x187c3ff870f12da 0x11f404e462b8096 0x187c54e86691a7e) (w 0x5bc590409d8096 0x212c23984950fbe 0x12c71388550c56 0x19fe607846510a2))) (q (q (w 0x1c643e2c66d08cd 0x2154232885101d6 0x2184315884b1c4e 0x198c319809d0e02) (w 0x303c025861f0cfe 0x15d42bd8e6a813b 0x20c42fe89188cff 0x187c2d98eab0776)) (q (w 0x16bc42c47c98096 0x24664188be90bfa 0x27ea4c4c16f06e5 0x303c42a8e4709e2) (w 0xb4e1a682d29397 0x1f92566c16f1312 0x13a46c48b1d822e 0x179c735840108de))))) (q (q (q (q (w 0x14fc27884910ffe 0x12446858c0d8cbe 0x1f2442a8e471396 0x187c48c8e830d7a) (w 0x303c3ff804b0d32 0xab43ef8acd013a 0x212c04e82811232 0x12c34c861f0c56)) (q (w 0x276387896c8097 0x303c230808b1e61 0x5b416985428c57 0x21545358ea685a7) (w 0x1a141408c0f05a6 0x187c34c8be90d22 0xb4e3ff809d1096 0x342c370818110a9))) (q (q (w 0x1a645f4868b05a6 0x27442582810c3e 0x1a6436241818ffe 0xa0456642d38c3e) (w 0x1f7c3ff809d1096 0x272c60646c5855a 0x34fc60788551c8e 0x1af40b482d30d8a)) (q (w 0x3aac1568e830fbe 0xa0404e884b0302 0x21520c0c61f0ffe 0xb4e0c08e2702ce) (w 0x6047138855142a 0x270a362c62b10a2 0x12e421786e1805a 0x198c31987c5096e)))) (q (q (q (w 0x155442d84730b06 0x21843628b371642 0x187c2d982d30526 0x21440c08e2710aa) (w 0x34fc79542938c56 0x2a743348ce31cd6 0xa4c425870f1ac6 0x1a643ff861f0302)) (q (w 0x5c404b80308303 0x2d1c43040318532 0xa4e5b18756812f 0x2f6214ccf31194d) (w 0x3a9c2ce42d38d4e 0x2154723849109e2 0x1044c74583981e 0x160c0b2839a8c57))) (q (q (w 0x179a1cdcc0f07a2 0x129c66b84c50c56 0xf643ff885112c6 0x36006862b981e) (w 0x1b1642885251a9d 0x160c42d800d015a 0x2142006cc0f07a2 0x216c28a8f311a9e)) (q (w 0x3427786c48f8b 0x59442d839b0f8a 0x18d41e8854b0b06 0x3660783d710b2) (w 0x18cc00682d310c1 0x12c490854b181e 0x21641e2818110ae 0x2b2006cc0f07ae))))))) (q (q (q (q (q (q (w 0x214428a84ef0c56 0x160c0b28a150b16 0x21421cdcc0f07a2 0x15ac66b88551bda) (w 0x303c006839b0cfe 0xabc333400d8fbe 0x18cc00684950e1e 0xf140c088571242)) (q (w 0x303c1eb88590096 0x18ae24a8cc08737 0xb4c43084ff1061 0x60442b89210c66) (w 0xf5c42c804b078a 0xe6e1cd884b181e 0x20c3318e91041d 0x18cc0de839b055a))) (q (q (w 0xf1402589210bc6 0x303c1eb88590b56 0x3424a818110ae 0xab457a820e8737) (w 0x6f455e46c58106 0x100c1d485ab0d8a 0x60442b804b0106 0x12541eb8859078a)) (q (w 0x303c1cd84df001a 0xf140258b50801b 0x303c1eb88590b56 0x34418818110ae) (w 0x10642b58582801b 0x2ffa1cdcc0f10aa 0x215429e88510a2a 0x272c1cd8e6b12ea)))) (q (q (q (w 0x303c42a84f11c8e 0x207402a8aee8737 0x2c6c3678b4f1242 0x3cc44288d690e4e) (w 0xe6c025885b0a2a 0x16ac60782d30c66 0x1c0435c8cbd10b2 0xdbc398818110ae)) (q (w 0x39cc425862702ce 0x1ffc5f38345168e 0x1ae460786a70736 0x21842be88610e02) (w 0x254c58e4055981e 0xd3461e44df89c6 0x1b162a584de8b07 0xe6a393c57509bd))) (q (q (w 0x129c14c473198fe 0x303c398885112c6 0x335c63f88508533 0x303c14c87271cd6) (w 0xe6a14cc39b001a 0x214450a872782c2 0xe6c607829909de 0x2b465380fe8533)) (q (w 0x21444b1813309de 0x152c28a8525131e 0xe6c14c8c0f095a 0x1b165f686c48e63) (w 0x13bc42880eb15b5 0x1cc42c884730d8a 0x15540c0885710b6 0xe6c02a82990e4e))))) (q (q (q (q (w 0x2b6a398cc0f001a 0x214407587c58a4a 0x1c9c3988e6b19ae 0x216c02a82990aaa) (w 0xe6c0c08857181e 0x3ac0b087c480ab 0x13bc428829990b6 0x3442b8c0f0d8a)) (q (w 0xe6c02a847d089e 0x191416946c58302 0x13bc6db84de8e4f 0x162c28a829910a2) (w 0x215c55f87df02d6 0x60423e844f001a 0x361cd8c0f00aa 0x1df43aa81610861))) (q (q (w 0x216433586b30bba 0x3431986410dda 0x12c268885b109a 0x1543938861089e) (w 0x15ec362839b181e 0xb4a006c055181e 0x1bc2025c6450af2 0x24942ce4055861a)) (q (w 0x19a4384864e8303 0x1a9c2d642998cc6 0xe6e0b68b68861b 0x1b1603e83d5019d) (w 0x1c9e157871311bd 0x19e433f80ff0611 0x2c00984e709c6 0x46425384ef07b2)))) (q (q (q (w 0x139e006885e81ff 0x39aa398c54b19e1 0x21542b387c58a76 0x2c72398c5050e62) (w 0x256c33f47c98232 0x142c76447318e62 0x137c3e485e709ca 0x1ffc07f83b90fca)) (q (w 0x1f2207fc731094e 0x132433c84e50772 0x3fe39884a701fe 0xbb417882bb1efd) (w 0x285c2a78d29129a 0x185c50b855509bf 0x24344e681070496 0x1454272885f10ae))) (q (q (w 0x131c33c869b0d3e 0x213442a80ff0996 0x3fe39884a710b6 0x1f960ba87131521) (w 0x217c486832b1096 0x145469f84a70256 0x34421340ff81fe 0x129c2f383b90a26)) (q (w 0x251c2728c470257 0x132426386790cf6 0x1cc425387ff01fe 0x131c1df87c881ff) (w 0xc24398867909ca 0x137a1dfc4a701fe 0x33c448685550666 0xefc28a853b10aa)))))) (q (q (q (q (q (w 0x1a6c272885f020e 0x3fc21683090cf2 0x129c42d884d0e62 0x213408384de81ff) (w 0xf8442c43bf90b6 0x152c1df84e50d52 0xccc2c587a7166a 0x1ab40b0890d063e)) (q (w 0x14ec2a0885510be 0x129c42d884d0a2a 0x16ac5c843bf885a 0x129442c8a850c36) (w 0x1ef408486a9129a 0x137c27287871a52 0x92c2a5854f163e 0x216c42689cd142e))) (q (q (w 0x243425384b309a2 0x152c42e43e18a56 0x215421683e0894b 0x1cc40b087a68e63) (w 0x1cc627388550d5a 0x129c39883df1295 0x1cc63898a8a87bf 0x3ae41df848d1bc1)) (q (w 0x3fc1ef810701b2 0xefc6548854877f 0x3fc06c83df020e 0xf7e0098902877f) (w 0xf823c3c7ff0bcd 0x217c2aa89cd0866 0x1454798858b1956 0x41c27187870846)))) (q (q (q (w 0x58407f80d90246 0x10428943e1877e 0x1e1c1f087bd898a 0x138c27286790d06) (w 0x41c1df84a70ffe 0xf7c06c81610246 0xf861df867f01fe 0x19fe2b085671cd5)) (q (w 0x123c04c80391bc1 0x56c0ae806b0fbe 0xe606c8123024a 0x39ac01c810709d1) (w 0xefc1f0885501fe 0x1c4c27d884a8073 0x19fc2cf859d02b6 0x215401c8535077e))) (q (q (w 0x1244006885f07c2 0x144a01cc3e110aa 0x9041b940ff8cf6 0xd345cf839b077f) (w 0x13bc01c43e182da 0x123e29584e68073 0x13b42b4870b1cc1 0x30ba33fc03910c2)) (q (w 0x123c42a47878e12 0x19fe28a867f091f 0x33142a18241173d 0x224601c88908f93) (w 0x26e246fc7011835 0x1ae437c825d04fe 0x13b4383818084bb 0x224428a803910c2))))) (q (q (q (q (w 0x606273841d1aa6 0x9fe34d870104b9 0x179c35f812b144d 0x57c0c087ff0a2a) (w 0x311c47e867f1096 0x2adc08388910d4e 0x13b4253803910c2 0x14d43e2412b891e)) (q (w 0x30044108d2c8303 0x3b4691441d8b56 0x3b4012893e891f 0xa8c57d47c5946e) (w 0x240e07488529123 0x15435a826f0edd 0x1ab42ab8d8b05c6 0x246601383ae80ab))) (q (q (w 0x258e23d85651cc5 0x25b644a807910f1 0x26ba4c7c4b1134d 0xcac43344b18962) (w 0x26be3508c74934f 0x18ba4e1c4ad13a5 0x21d2317c6a10362 0x3c842e249cb8662)) (q (w 0x214c37188b693a7 0x1a7c4e946e3913a 0x12a41ef84ca93a7 0x127428e8502944f) (w 0x14d429d8e6e8a07 0x1a7c1db8d4a946f 0xecc2448402956f 0x98c2198964957b)))) (q (q (q (w 0x2e4c1ba836f0da2 0x1c346484acd9916 0xdbc1938b9e95df 0x25b40af834d15eb) (w 0x16dc03c88a50d8e 0x3df41c84b1b8222 0xd04577829b0a96 0x203c19e81110e1a)) (q (w 0x3b5a14dc0790b6e 0x3464784880707a6 0x14dc2408aef9e0e 0x39c414d853f1e86) (w 0x2404386833d101e 0xa6e0ba80790b6e 0x3d0c2b18f6f0db1 0x1ae43528c370dea))) (q (q (w 0xa6c4338b1b1156 0x1b1c4808b431652 0xa6e38680790b6e 0x38b2069c17701a5) (w 0x2c6e0ba833d0e22 0x279a58ec0e915f1 0x26b258fcb0b1dca 0x34ec2ce4b218cde)) (q (w 0x2d742b484910e0e 0x33125a1c4ef094e 0x2d0c40b8b698656 0x265a5a1cc111056) (w 0x200c1a2836f02b6 0x1244279832b0e0e 0x297c4158b69102e 0x641a28b431026))))))))) (q (q (q (q (q (q (q (q (w 0x265e4018015001e 0x12e23c2c7851005 0x270c24c842b081a 0x1f4c0c4818714b2) (w 0x6400780150b6e 0x1a7466d87fe8313 0x1f4c353804b0312 0x16dc35c80eb0e02)) (q (w 0x265c40787851056 0x200c00a800f0032 0x1f6464f89208313 0x32f413a89de881b) (w 0x1a7c65242758b1a 0x19ac54a86fe8f0b 0x91436549978d56 0x24f24e1c32906da))) (q (q (w 0x76252cc2e304de 0x40c238806104f6 0x297e3848ade80c3 0x81254ac53d1e85) (w 0x1a8c4b542058d3a 0x2b7e0b98f4092d7 0x28d25a1c53b1df5 0x13cc4a54a3581fa)) (q (w 0x2da62568e489297 0xd8a027c173009d 0x129c6bf436389e2 0x118e2bc84629723) (w 0x3462163c705058d 0x36141014bd98e1e 0x236e38788da8407 0x1e82416c6a91059)))) (q (q (q (w 0x1a7461847a18c0e 0x2ffe1918f6a97d3 0x2a624f1c71313c5 0x17ec5364a998856) (w 0x29b61a58c4c8bf7 0x1c7a0e0c6a10381 0x2e1c20f471f830e 0x20862fc8820883f)) (q (w 0x2b321cec39d18a5 0x17e420e4acd970e 0x23542fc88cc883b 0x3036248858c9803) (w 0xbbc49f81e3189d 0x44425a80f1056a 0x36444582e09837 0x2382445c5b712e6))) (q (q (w 0x12dc71a88751eaa 0x347c1e283c91c66 0xbcc001849b0b6e 0x3bc74c82df0c1e) (w 0x18043d787b501b2 0xc2e885b303ba 0x370c4d7871f1116 0x2abc1d484b50b5e)) (q (w 0xea44b986a10356 0x15643aa43c9955e 0x1ebe60d88608e3f 0x258446985570e3d) (w 0x16dc42f885b0d5a 0x152c4f0471f8006 0x1ebc7198255078a 0x1ebe1e485d11556))))) (q (q (q (q (w 0x1ebc38f80f1189d 0x77430087b10792 0xf262e884b50b66 0x12dc25c8b870dc1) (w 0x126c64b46018a62 0x8bc30a8e548dc3 0x174454d83f10cf2 0x1c7e24d8dfd0b5e)) (q (w 0xea438f85570c01 0x1ab446985b30dc2 0x1b8624d8dfd138e 0x217a38fc9630b3d) (w 0x16dc37088471bbe 0xf4c03046e18792 0x1ebe24886410ade 0x1fc23d8c3b516ad))) (q (q (w 0x2140ec813302e6 0x40c1fe805b0f9e 0x444248864d0aca 0x1ebc35087b11cc6) (w 0xf2437085af1b86 0x17a450e464d8b6e 0x3c4a2f4c3db0746 0x3d3c2d147b58936)) (q (w 0x17a41fe806b0f6a 0x194411d82bf0d86 0x124472a864d0c86 0x398c2b281111056) (w 0x370c3d786a10f62 0xf2437085af135e 0x18022f4ccc70b6e 0x126c6fe86ad11a6)))) (q (q (q (w 0x8bc12580548c03 0x37f430084150156 0x17442d9849b0bd2 0x8bc631844a882b) (w 0x126c204851d0156 0x441d18e328157 0x1ebc5a5801b002e 0x17a620a8aab0792)) (q (w 0x198c2f782731379 0x238456788608c03 0x19e435086010c7e 0x16dc2f486210f62) (w 0xf242d784910936 0x1afc5b543c9882a 0x351447045e98e0e 0x10541e485e90b6e))) (q (q (w 0x23640758e928793 0x23542fe84158b6e 0x35142db84b50792 0x19361948b8a8793) (w 0x8bc05585b50895 0x952055c4b50a3a 0x17fc42342558ae2 0x26844ee444b919a)) (q (w 0x1636621858c8b6b 0x10560ee8d450829 0x12d420a8d450895 0x17ba1e4c3c90b6e) (w 0x1a9434589df04e6 0x1b862b88cbc882b 0x2a1a3d7c48108e1 0x63c0f982450482)))))) (q (q (q (q (q (w 0x2a1c12489c0831f 0xed454c47b5865e 0x1fc61b189270892 0x222e45185fd1071) (w 0x13e635784f90d99 0x22bc4b1c5b71141 0x8fe11f85bc9343 0x277643383c910d1)) (q (w 0x172a4f0cbe303e5 0xbf417643bb8776 0x16bc49c42ff85fe 0x1c3464249398d52) (w 0x6ac1f28600943b 0x31dc2d786a90bda 0x3652300c6a11caa 0x3bc0924aaf8222))) (q (q (w 0x1e44514acf80ea 0x13f44944b578b6e 0x2d5e5ab88b089fb 0x24325b5c4571bf5) (w 0x24f209ec13b027a 0xaa25f1c45508a6 0x1e441c42a985e6 0x9bc2f24c1b908e)) (q (w 0x159468a4c2f84ce 0x30de29d8e629863 0x30f61fc84450869 0x23ca1e0c3c11721) (w 0x2cb2479c5fd038a 0x1c5c15d80c3060a 0x9240a587410e42 0x16ac4c28c210056)))) (q (q (q (w 0x1f3c6e1885e860b 0x1a4473183d501d2 0x1ccc3748ce90a6a 0x22a427980d91a1e) (w 0x20a2399c8b70792 0x100a414c4a90a6a 0x20a418583b709e6 0x33ba626c3c91152)) (q (w 0x22dc3998c4d00d6 0x23843838d468e67 0x2cfc53484dd0dd6 0xf143998c01189b) (w 0x1cce45b81110ba2 0x174460081111899 0x49c0358400989b 0x14d42b2859f02b6))) (q (q (w 0xf2445484f30222 0x387c47045658922 0x2b12629c7071d3e 0x16940ad812700d6) (w 0x22a4279811118a6 0x318e2488c4d0792 0x398a637c15d0fe9 0xfe41d985b508de)) (q (w 0x12442b28c6318a6 0x22a42798111189a 0xc2c1fc45658792 0x1ccc2b283b71052) (w 0x22dc1e488a909e6 0x16d614f820c8acb 0x16d2399c6510dfd 0x16d617981ab102a))))) (q (q (q (q (w 0x49c626c16b0fe9 0x250a629c06b0106 0x1cdc2a98c638bb6 0x3e0c38d4c758222) (w 0xd941aa8767112a 0x136c35b8e14990b 0x32141aa84a30ece 0xd940e5811105ca)) (q (w 0x241453c885e85cb 0x4444158d310a96 0x34c42a988e106be 0x153417246b78222) (w 0xb9469e8c8485cb 0x31d40e583cb0222 0x16f4509898485cb 0x82c0d588cd0b56))) (q (q (w 0x3dcc06d812700d6 0x270442f82f302c2 0xb9417d82fd053e 0x44425a882b037a) (w 0x3212172c8470796 0xbbc6b785530576 0xb946d3826f1aee 0x211c35b83cb0222)) (q (w 0x1ade0b687c885cb 0x2364149832710e9 0x21d41a3834b112a 0x73c3c78e148f93) (w 0xaf426d81e50a9a 0x1d2c2518d6f1a7a 0x1d5c3a987590e46 0x1f241ba83470696)))) (q (q (q (w 0xf847c08127111e 0x225408886b70246 0x73e43a816d11b2 0x73c1448b8b0439) (w 0x3e0444787c906ea 0x5b435b8123024e 0x44444a88d910ea 0xb240c58e84839f)) (q (w 0xbec41582ef037a 0x79615d82ff18a6 0x79442f82f3130d 0x6f41a3887518a6) (w 0xaec17d82ef05da 0x395c47041e5908e 0xbb443a835105e6 0x230c2b288d5099e))) (q (q (w 0xaec112821b03ca 0x796268885f108e 0x14844f38db31569 0x42c087806b004e) (w 0xea409181290972 0x126c44a88d912e6 0x230c26884b309ea 0x145c612410f8792)) (q (w 0x239c2c5805308a2 0x236426b84310b1e 0xf24461849b112a 0x37e478e422581de) (w 0x15345bc849b0c1e 0x3bc06f82250aa2 0x126c44a88d9021e 0x230c0b083c91186))))))) (q (q (q (q (q (q (w 0x6f46b7410f8792 0xbee1da8342844b 0xd0e35f85770df1 0x307a058c2a30161) (w 0x377447044318e12 0xfbc45b88c31c66 0x3ec374898109e6 0x3d1403f87cf036a)) (q (w 0x112c1db8c19156e 0x114642385fd11aa 0x1e143528d0d11c1 0x31cc3e785090582) (w 0x16bc4158dc3179a 0x133e25483c5076e 0x398c2678f6d10bd 0xff427783d3116e))) (q (q (w 0x306422884031332 0x12cc34f83b70f62 0x17f446a85ff0896 0x13aa228c847092a) (w 0x12b435485751d3a 0xf5c17d8e63095b 0x2f9217dc5af124e 0xf5c35482fb00f6)) (q (w 0x1144454810f116e 0x211c2fe88d50b5e 0x117c46142fb8896 0x211c17d87f50922) (w 0xbec22f87f488a3 0x51473142fb908e 0xbec461882909e6 0x1a7c1db87b108a2)))) (q (q (q (w 0x2354225810f1152 0xff20a2c8470bfa 0x12b473183b50912 0xf5c17dcbe500b6) (w 0x16bc35489271272 0x23542258145116e 0xbea0a2c8470bfa 0x16bc49c89270d52)) (q (w 0x6f42a58cec85f7 0x201c23e864100c2 0x20a46ee88c280c3 0x1ec408880611cc6) (w 0x22dc08788a90d3e 0x18671988e105f6 0x230c2678caf10bd 0x1ec473181111052))) (q (q (w 0x22dc08788a90d3e 0x1841eb83d307b6 0x13fc1e28bf880c3 0x4ce09980c085f7) (w 0x2352225c5251151 0xef4317445196a6 0x71472288d4877b 0x2d8c6e744ad837a)) (q (w 0x57c5858f8b0e46 0x4a40398290899f 0x1c8c5b1875b09af 0x260c5b38f490e42) (w 0xc5c193810d0212 0x133c0b6839b07c2 0xe6e00183e1021a 0x30821f0c5270d91))))) (q (q (q (q (w 0x10bc5bf44f58bf2 0x43c24d816d096e 0x145e428885314b6 0x213442d8ee51e19) (w 0x3bc06f851702da 0x214c428849b0972 0x48c1cf81288a2f 0x103462b876e873f)) (q (w 0x48c06c898110ae 0x138442c8107078a 0x152c22987ed1216 0x2f5c6458b930b16) (w 0x13bc43086a708ca 0x216c09584a70072 0x1486428816d06ca 0x114c2a6832b1599))) (q (q (w 0x2134307c58b0b22 0x1486290885302da 0x1244317c4f117a5 0x2a1a3a5c7130d6f) (w 0x24323b7c6190712 0x1464584858b0272 0x154c52c47858aa6 0x2dec51489808f1f)) (q (w 0x1e1e1af87868f93 0x92c17f80290f95 0x1b2420689210fb2 0x1f244cb88570d9a) (w 0x41c33f885b06be 0x13bc27083c516f6 0xe443086a7094e 0x114c23287ed10b2)))) (q (q (q (w 0x19fc2be858b0b22 0x139c0b0803910c2 0x24944ed82748053 0x1ffc31f85e90df6) (w 0x1c1c68d42758e0e 0x1f263a88aea8cff 0x145a3e5c57d0de9 0x5b45bf45178a46)) (q (w 0xe7c3bc8918900f 0x239e7728b6f1a4a 0x49a492c11109b1 0xa9c0cc413d827a) (w 0xa9e33d86f48333 0x1a444d480351361 0x105c30d822e92e7 0x6ec54349998f7e))) (q (q (w 0x1c76389871c8377 0x2142509cd051095 0x35ca514c3c90e3a 0x1c240004a599b36) (w 0x145468b40018dca 0x217c1b28a1294b7 0x1642509c039181e 0x29e6295832b159a)) (q (w 0x9942f24ab58aa2 0x996617837304c2 0x1b22566cf811b45 0x2bae29385890866) (w 0x33e24a8083019d 0x2c26157849516e1 0x2cc25a9c7591331 0x4ec25e4b3181d6)))))) (q (q (q (q (q (w 0x1e2c58184de96df 0x216c50b854f109a 0x153c426879f0d9e 0x148c42d8a170aaa) (w 0x5842e044df90a2 0x1b34364824b09be 0x217c42885230d5a 0x21440008861001a)) (q (w 0x43a000c8551062 0x21444298c0f0a2e 0x352442c44df9062 0x145e41885fd1dee) (w 0x14c3b882650e41 0x17046458e110762 0x2e4c42d80bf1376 0x14e42588510a46))) (q (q (w 0x19bc6b88d87043d 0xbbc1a584590bae 0x14c6d382f111e6 0x216c25c84b71896) (w 0x71442885231096 0xbbc5e285e280a7 0x2fe33a84990ce2 0x1f642d585fb1745)) (q (w 0x312c1d581050f2e 0x2fc25c84b700a6 0x216c04d8859038a 0x1a9c29184d1109a) (w 0x145c42888310afa 0x14e42584df10c2 0x14a04dc34b0e41 0x212c42885231576)))) (q (q (q (w 0x642a800109ce 0x6d469f83eb1cc9 0x3d147198c430862 0x369a029c7ff156e) (w 0x4446bb835f1aa2 0x1c240298859038a 0xa442988571062 0xd0c735405390c2)) (q (w 0x1c243ff86a50be2 0x372a132c35f14be 0x99442c81050c66 0x1c24014885306be) (w 0x20c442a800100a6 0x288c267405390c2 0x14c425826582da 0x20c442a884d10b6))) (q (q (w 0x26dc0e285fa80a7 0x14ac59243eb9a52 0x213442d83eb08aa 0x2bac1718d5b0f1e) (w 0x1ab401c88530aa6 0x126439e885887d7 0x214c3568dfd1bb6 0x63c39244cf8072)) (q (w 0x26dc20b81c50f1a 0x1e3c42684cf1a52 0x2bac1718d3d1ab6 0x215c1db86ad0aa6) (w 0xe4429878507d6 0x2154029883110b6 0x15dc12140538002 0x76473582790d7e))))) (q (q (q (q (w 0x17fc4308e4f16c2 0x2c34f87b10b5e 0x216455b8f45036a 0x14c77b88310bfa) (w 0x63e000800d10be 0x154c34384991535 0x16bc429818f0e7a 0x3bdc2328859076e)) (q (w 0x3442f80530bfa 0x642a88310002 0x215401c8ddd10a5 0xd8463a8cec80a7) (w 0x154c02988590222 0x14e42a803910a6 0xd4c4b281390a05 0x24f4171858908aa))) (q (q (w 0x216c2c58aeb1776 0x148c4e6824b109a 0x2dba0c7c6ad11ee 0x216c69485c10872) (w 0x148c4e6824b109a 0x15542a786ad11ee 0x2ddc331418f831e 0x442a884b0556)) (q (w 0xa044c487de87d7 0xd9438a86610c56 0x18cc4e6861507d6 0x2144291818f129a) (w 0x4006885f00a6 0x198a029c8550dca 0x349c42c418f8c42 0x13740de83c5078e)))) (q (q (q (w 0x21842a881111aee 0x8721f5c85500a6 0x48c00081dd109a 0x444093888f1f02) (w 0x87423b8c24843b 0x49c0918f81111e 0xfac426885b1912 0x303c42f88550222)) (q (w 0x32ac42a816109a2 0x303c42f852b10aa 0x29e210ec85509a2 0x14c04b43eb82ce) (w 0x217a04bc21d10a6 0xa442880971aca 0x115610e885310aa 0x11960b687ad09cd))) (q (q (w 0x1194428812b0b15 0x215422a884b02da 0x217a22ac21d10a6 0x2144095800d0a42) (w 0x2154425821d10a6 0x266433988208257 0x107c3ac8ab113ce 0x37c0778c8b1726)) (q (w 0x20746b64465954e 0x213442d8c5d0c66 0x216410e88530d4e 0x218400087ff18be) (w 0x43422a854b00a6 0x216423281cb14da 0x37c117861518be 0x114c5538a4f01de)))))))) (q (q (q (q (q (q (w 0x148c2e0880708e6 0x4426885b0ffe 0x152c10e805310c2 0x212c095816d08aa) (w 0x24e2000c4e710aa 0x17045f84053837a 0x214442f85231ea2 0x216c0008029012e)) (q (w 0x115410e885310aa 0x16442298a788003 0x25e195802989f2 0x4ae425834d1425) (w 0xd340e285fd05f5 0xbee5598cce843b 0x87442c86a907ae 0x217c4a6856b0c66))) (q (q (w 0xf24429800d09e2 0x41a6812b10a2 0x214a095c8311096 0x42a585691a66) (w 0x4ac430800104ea 0x8d611a800084eb 0x2184383863f04ea 0x360a13ac0010256)) (q (w 0x4445a88853078a 0xbac1788673020e 0x15c42fe823511f6 0x29ea22ac001038a) (w 0xbac3538d830d1a 0x4441e2867310a6 0x369c2f285df020e 0x71400084550c66)))) (q (q (q (w 0x1c1c13a88590bfa 0x4418812b10c2 0x1c1c3ff8ae08257 0x9d635380010ad2) (w 0x85402dc05b03b5 0x69e15081a7041a 0x13c447e8c3d0b39 0x3c6449083c50922)) (q (w 0xbd413a81a710ae 0x191c31987070256 0x216435380010ad2 0x346c1d9888684eb) (w 0x60424884f31a42 0x9d442983c910a2 0x9d600087070c8a 0x18ac1408cfb0fbd))) (q (q (w 0x1c1c11a812b1552 0x8d642582750002 0x18d44e68e0f1d65 0x253430a89c30c6e) (w 0x5a43ef42758d5a 0x4ac14082ad1306 0x9d433144559096 0x1154006849110be)) (q (w 0x213442d803910a2 0x21841a688590002 0x2cfa13ac84b046a 0x44442f894d1c0e) (w 0x139a22ac853181e 0x115413a8633129a 0x216411a8861069a 0x14744db42359096))))) (q (q (q (q (w 0x9d61108b930a5a 0x9ac17884f117b5 0xb8c22e82750f42 0x21444a689c30ad6) (w 0x1ab467288530072 0x216c1a6800d10be 0x17444258001109a 0x954430400d846a)) (q (w 0x1ffc0958235001a 0x1afc381400d8002 0x3451480008073 0x4ac2b588528257) (w 0x3ac57c42358002 0x4ac666885284ab 0x40068713046a 0x13cc72c81808257))) (q (q (w 0x3438983c910a2 0x214a0c0c12b0002 0x3438981810c5e 0x60958d3f0002) (w 0x2bd2006c1750b49 0x44412d412b82be 0x8d663f88ac8303 0x389a12dc1bf13c1)) (q (w 0x16bc4de409d813a 0xdf213ac6a50c7e 0x115614082af1442 0x272232ca090001) (w 0x3a46d744cf9026 0xad441d84cf115e 0x204c76d86de899f 0x133c6ea82ab0722)))) (q (q (q (w 0x24140868c0a89bf 0x3c445989e90336 0x80c55044e7889e 0x14fc55184e7115e) (w 0x227426f85150a6e 0x37541558391068a 0xd6c46d44df899e 0xe4426f869b0a7a)) (q (w 0x204c6ea84cf0556 0x137e29e817a899f 0xd06409835b0681 0x12e42d5867511fd) (w 0x268c07588b11816 0x14fc3678aa3089e 0xe441a085150a6e 0xd0644e833d1166))) (q (q (w 0x14dc29f8aef1545 0x2eb422a817d1162 0x22bc54f84910682 0x39c441d833d1026) (w 0x2034458434189be 0x139e248858c89bf 0xa12281c8150001 0x228bc5370a7e)) (q (w 0x14866ea833d867a 0x224a21bc43713ed 0x204c50480011206 0x15b4142458d8626) (w 0x2c84377456d8ac6 0x16d22ebc34d038a 0x7443e745b59056 0xb7c44d8a7701f6)))))) (q (q (q (q (q (w 0x6f417782b305b6 0x1e408886a30b6a 0x300a0e8c1ab05e6 0x1a8c5048bcb12d6) (w 0x2ea2dac2f31056 0x1f3c5e683ef07d2 0x74c32180810206 0xaac4cd85b51a3a)) (q (w 0xbcc41586a31802 0x20c63781268177 0x34021f4c98700d6 0x82c14a829f1412) (w 0x230c1728c530316 0x4440e885650176 0x20ac35181dd09a2 0x1e446a82f300f2))) (q (q (w 0x154c73488c28417 0xa5603c882b11c2 0x37d406c8e1d0fe9 0xbcc3518a091796) (w 0x16d214fc0791056 0xa52172c1d503a6 0x3df21f7cd77053e 0x1fd414f82a9052a)) (q (w 0x2f2c06c812302ba 0x20ac35181111412 0xbcc1f4429580f2 0xb9414a82330222) (w 0x3214461423380f2 0x7941788d6f0aca 0x2ec1e58da70302 0x23540ee82c509a2)))) (q (q (q (w 0x97c03c8111037a 0xfbc0e882330416 0x2ee119820b037a 0x300a0e8c11f03e9) (w 0x13cc46141e581f6 0x36427788b71ee6 0x124c54b891e8417 0x57403587f5012a)) (q (w 0x3dcc46188f919de 0x201446142339056 0xa7e0918161052b 0xb6c0d880090529) (w 0x20ac1ad891f1412 0x3640f28233116e 0x283c48f42338d46 0x211c119882b0d46))) (q (q (w 0x5c1de80088467 0x247c2b5875f1186 0x311c14f81070262 0x134441580d90416) (w 0x230c2b58a4a8263 0xb640d8820b8012 0x20ac1ad891f1412 0x4c408c829589a2)) (q (w 0x4c46dd88b68263 0xa5445b4131868a 0xd1417681070222 0x1a4c34a813103ca) (w 0x211c11986890566 0x22dc51a820a8263 0x82e17681070222 0x334a119c4f31221))))) (q (q (w 0xa8c046807f0916 0x3202046c2bf1056 0xc0c09742959056 0x1fc02280870292) (w 0x279c39d83b902c2 0x3dcc2a380db09ee 0x145414a831305a2 0x82c00f82bf112a)) (w 0x3b443fa82b3022a 0x22dc08886891186 0x8b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,67),(2,139649050722388),(3,9408708773487171616928),(4,1026920227353051177),(6,9445746397715736690881),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,32987496529925),(20,309514329777766464941046857760),(24,7674764375102714142865),(27,972885278161862676),(28,1148541614736203969),(29,125355601207437),(30,13221896333),(32,7342691439533838475398),(34,1544923142081976011142911927445759858424758709947078770729),(37,140204712845519),(39,123709823836305),(41,127008962699303),(42,2576175536713881254364135654137900),(45,126455515504777),(48,1135034115059679356),(51,999908529421893767),(54,144294180267732053650733324581469654499332),(60,16980287575),(69,125908511531215),(70,623983744369345370694825844860),(72,1148544913472413846),(73,9408947493957323702462),(75,37782510959200007927373856),(77,14352044306644888666156),(78,1139536614907191458),(80,67076786634771),(81,8389042226),(82,10000015447),(83,1031445275242807444),(85,68725584355413),(86,1139531666433941652),(87,130857387729111),(88,477901076671858963276325027976),(90,7969952807730374049939),(93,7859182269645496221783),(95,74357129228999522687541286),(96,623995532539951399431013286036),(98,1148557009711014095),(99,17282053276055324952871274117282996228),(100,47830500802579),(103,1031441425945141393),(105,77379554463065167384551569),(106,532533),(107,12396648917279309037584),(127,9039904516195934159002),(129,130857387475110),(130,60480052568105),(135,138546787311701),(137,1787976885251268612),(138,47832111587335),(141,117658147283078),(149,477417848747573270),(150,1148541614467727558),(152,623986162221029638700644237436),(153,5111771402567208063650114160459923),(155,119859586490514),(158,572025873629356040),(161,1787965338097451012),(162,138549740404841),(165,722988418740655753939327975428),(188,140754602811568),(189,1153045214430666912),(190,1153060607593242805),(191,544758907138607916221928480809),(192,69826438160422),(196,140200619008163),(199,1071982619355881648),(203,77380587498748243787415740),(204,102266460979345),(206,56080931921960),(207,450407795855368232),(208,10773348927599370608644),(211,8486533699387809702057),(214,1031448573777354885),(215,38085074315868360040349718),(218,810742502202318980),(219,68723839205393),(220,8389042212),(221,4686035980413802225696),(224,5071211536631588105249930264092837),(227,77380587539208613629698068),(231,1135012667535925335),(232,3837107435809445961749),(236,95668787273862),(237,126455515504774),(239,4058770141607484596265),(242,9298118379386046562428),(244,7969952820926124441736),(252,468400752277233669),(253,9076811514592278274198),(254,140203236540631),(255,12818227222),(256,53332488609824),(257,9445872514449094074537),(258,1139510222869782592),(260,262473513614020486333089488900),(268,1098981675520778292),(270,67103352950395507508256809),(271,94294533977181262300711623239246915224621961246457860),(274,11207893011),(275,1806001728584532012),(278,6241558561),(279,68726725238869),(281,1013427028241064069),(282,1008923970584100949),(283,9298257997024158048308),(284,495453140528185385),(285,102266259734690),(287,3984965149814423953453),(289,1148555359436914878),(297,9445872477612233072813),(298,5704392712),(301,468401852191678500),(302,633902378470275654318923940002),(306,477434891244937257),(308,3355828239),(314,1148544913941840040),(319,77078356160941475810156706),(322,981902380337037398),(325,1139540462057037993),(329,32038969451239472898416646),(332,71335109796399012845584558),(333,139103724904535),(334,129756332163183),(339,9445881518900643741918),(344,66800826311576018872311944),(348,270245116848013317),(355,9408979022453518377122),(361,1148557009174118615),(363,9335151485721131688098),(364,846777897163456660),(369,69827377741886),(371,122604069830694),(381,74357719596932354201542854),(383,4094124054),(384,130857387614374),(386,144297005627761386033050421403847577739270),(387,1148556456263917743),(388,9002984002601856114836),(389,1135030815786934396),(390,9408839394919600980130),(391,32038969482761920705634310),(394,2150098845719558045365482201071620),(411,1099004218328096973),(414,139101174472756),(415,1153060607593291949),(416,5192923325111779747693062819938390),(417,1153061708849963198),(420,2576128489248662484062457617760260),(428,9408979023550479835298),(430,1013430876934512785),(432,472934592031678486),(433,127008694264004),(436,262463237744544753136515039236),(440,31435871794158843229233184),(443,56629010014249),(446,56628070391816),(450,69825498636353),(452,468429893160902701),(459,80273342496835),(461,69826102698049),(462,262468981064588178354757353476),(463,15089828501748629897236),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(471,1459212463857246212),(472,1459221259950268420),(477,1099004218327728261),(479,292768064733552672),(480,8449622213886928388229),(481,1026937276964839556),(484,15100207189),(485,6912925703),(486,49267047950581860596768774),(487,1468229558850871302),(495,12080816263),(496,563017030879158349),(497,1035945575865442438),(501,4612122917074501124161),(502,11073986613),(504,262474119405294048980687765580),(506,97315302416444),(515,9445804952206936891567),(518,110621361542676137166618694),(519,184724061036560),(521,563003285440184388),(522,77078282337941328869294242),(523,15053020595190753755202),(525,923326993851793540),(526,17614360282423148789742580150055354372),(527,14610384306913283522592),(528,932334193106534532),(530,2150170653798360943369593620054020),(531,986377388634980484),(532,1108016365720846423),(533,119860593524899),(536,1148544912532709552),(538,8412688191693260423366),(539,68727664648261),(542,490945691066671136),(543,1035953271506542656),(545,626468994877572400713565511733),(548,127008694296791),(549,1135023662652203101),(550,1035950524204638342),(552,9298194909240408719401),(554,7896075755589462573097),(557,38387453479846891496267846),(559,53332152754193),(560,125908847091925),(561,9445881502405955821775),(562,869298643609600052),(563,69827176546369),(573,1013430876934627488),(578,10134233141),(583,1769950940997263366),(594,14966300769),(598,9408974510600371904551),(600,74357940935341589365407891),(602,6980034645),(605,990910679572979859),(611,990910679573102740),(615,633901772974204035646817484853),(618,7674728292422779461664),(619,752682354924100121503320932357),(623,9408979005958091751510),(625,999917878962077846),(627,1148544913673560226),(628,123709488226454),(634,59380540940356),(636,68725852823612),(637,69827377504288),(638,2150173131189781296628164591108116),(639,4685941425713019625513),(640,38387305919408949462474773),(641,1031430430090666036),(646,77379554463051970090590354),(647,9002997515050206584980),(648,69827377741889),(651,9335065932723589333078),(653,14942254549158349291524),(656,16980123837),(673,53330676531248),(686,12913288357932669026375),(687,866596112242166784197556568142),(690,1135030815517802599),(694,9408852910117939150934),(705,103912372183072),(710,963876435814367318),(726,9408947485158948569250),(728,15436906723),(731,16979255381),(736,563003285440143392),(737,140751247114413),(740,129757741613220),(742,139103590449315),(743,172881056695185275556332245608118544809988),(746,1013402285940146216),(747,572017632728326185),(750,98531513050719486512644174),(752,8523726907),(755,981902929958592674),(756,140203236532443),(757,56629009915926),(760,1148544912331382946),(762,563007134804648013),(763,5839167558),(765,463926289976598566),(768,8781713155606768705717),(769,139103322153165),(774,9445881489759759958192),(775,37782510945686460266192928),(776,1153061707439792191),(777,130300651741281),(781,1639370194458083372),(782,1639378441399271468),(789,140753461649553),(792,1135037413527748780),(796,9408978994413287415970),(797,32038969482772916761436166),(798,1648386740299874350),(805,1148544913740849359),(806,68723839180817),(807,1144045712428351662),(810,77078356160925530475372706),(813,139103724937380),(831,1148541614937571541),(832,1153060608666992819),(858,69825297096763),(859,140752589611201),(864,67625804152854),(866,8449568166842706763911),(871,55531511914501),(873,118761216049287),(880,1153061709118496993),(881,9298122900030184144946),(884,1031443076219043987),(893,1153061708313116862),(894,9408947493955041632418),(907,1751936540138848260),(908,53332018872340),(909,1769950938648330244),(910,123709823819969),(911,623989789994725265754851377276),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,1071986468787331217),(916,19948751844240868136501252),(917,123154966773793),(918,3911101603527679868948),(919,9076798003793396162710),(920,8302007727800557510816),(921,77682892875752679025655998),(922,68725986828336),(923,572014334193623110),(924,140751448440941),(927,3318043),(929,14631444613),(931,3350821),(932,563009333223538710),(933,15101255873),(934,252559716987521837668862312452),(935,1769972931565568044),(936,14352044320389790793794),(937,1783483730447679532),(938,14499618272979467206722),(939,1819512527466643500),(940,1842030525603495980),(943,1108005919353659542),(944,1004420927289540672),(945,114905475432480),(946,3187007),(951,4686036001857030864941),(953,3219781),(954,1153027620231151761),(955,972894630655205523),(957,2679109),(959,3252551),(960,3285319),(961,3318087),(962,572025878663094359),(963,140203236507841),(964,14942340130748496445506),(965,14610298737421724516418),(966,57181517570055),(967,572025878663061551),(968,68725181653069),(969,140204712566957),(971,56631627472937),(972,68726725287996),(973,3318097),(974,563007134804615245),(975,269902968788186869195566759980),(976,4095636594410358423596),(977,1947346557761475254684861759275012),(979,572024229395554336),(980,3318111),(981,53330676514864),(982,563003286044188704),(983,8781663611061588770958),(984,134155922612429),(985,80273342496875),(986,69827377405997),(988,756685010740740136),(989,13221240917),(990,2787925302296982284059550938786404027631575174),(992,1026900988382969956),(994,3557031941),(995,954843394345042004),(996,262470492258846274375257702404),(997,9445881521099734106327),(998,864771401797632064),(999,1134987379439861884),(1000,1143994578694602878),(1001,963850593599782998),(1002,1035908187637710950),(1003,1008886589873487968),(1004,56631627399206),(1005,477417848747401238),(1009,1153060608197230779),(1010,1013428677844271297),(1014,127008492937429),(1016,127008962781399),(1017,69825498636373),(1020,9445877009802451091630),(1022,139103322087600),(1024,9445746397715736567953),(1026,15101255815),(1027,563003285440168001),(1028,68726725288027),(1029,2150098844208105591415719610859524),(1030,140204712976574),(1032,125909182619784),(1036,1148541614803321039),(1037,1139536614907355305),(1038,60480052568102),(1040,463926293533294599),(1041,140200686092433),(1042,563009333559468052),(1043,4058752127208035762239),(1044,125909182669013),(1046,8523395679932774629508),(1051,3984965149812410720297),(1058,262470492295739762522475110406),(1063,3837377668281373466665),(1070,8389402718),(1074,59380540940324),(1081,1787965340110962692),(1085,604183654732200676539210301577),(1087,1031448024222597253),(1089,477429393686798377),(1093,1035944473802907732),(1094,1026879545892315177),(1095,5838544903),(1096,557135888942322055474442256520),(1097,4026966036),(1099,68726255427661),(1107,8449568153646822473861),(1114,5838905376),(1120,262474118076930293647676858374),(1125,14905541226988472623148),(1129,563017029469773901),(1133,9335151500565344010402),(1135,140204712829133),(1137,463924093772251215),(1138,46732801212438),(1139,215426957082083958909892296722),(1140,563009333223923780),(1141,436884901204434981),(1142,1103494072113733764),(1143,5704745013),(1144,9408812373322977894598),(1145,56629546786838),(1146,69825297104947),(1147,563017030140862524),(1148,5838733332),(1149,1153061708313116883),(1150,9076811516241478590662),(1151,468430992672440327),(1152,139103724535895),(1154,4161183766),(1155,436884902009708561),(1156,1108012517094187174),(1157,9408839395470833500310),(1158,69827377725500),(1159,9002984002601855647877),(1160,972894631594729605),(1161,1024053),(1162,69823350874134),(1163,126456656355462),(1164,1459212463857246217),(1165,1067469668241670228),(1166,1134995625105686592),(1167,106115691282594),(1168,495453140528439366),(1169,58830784634918),(1170,6308946002),(1171,127008962699471),(1172,262472306053458114634320543810),(1173,572025876515348512),(1174,1148557007965921461),(1175,1148541614803321025),(1176,9445881510652762488994),(1177,9445881521099733975233),(1178,1148557007630278818),(1179,1139544861513105604),(1181,130857723101233),(1182,69827377872990),(1183,3557064724),(1184,77380624464301681490378945),(1185,572017632124526614),(1186,968383332164452484),(1187,1103503968993730758),(1188,6510256196),(1189,1099002018432434381),(1190,69827377872958),(1191,414377898989232148),(1192,69825297104934),(1193,122060287959175),(1194,69827176415297),(1195,9445881507353825247377),(1196,1035953273654026336),(1197,990910679573176468),(1198,1153061706232332450),(1199,1153060608197492924),(1200,6308946005),(1201,1139536064278200407),(1202,262470492037476332793191841836),(1203,1148557008570138820),(1204,8302021240249244057760),(1205,959370087072440467),(1206,68175560081475),(1207,9445872513898734330044),(1208,8302025743848468381841),(1209,69218862436280206116585609),(1210,9445746396616225120463),(1211,1148556458747240655),(1212,1139536614303375508),(1213,122602056712224),(1214,1153061708313141438),(1215,1153060607593390268),(1216,125908511531156),(1217,69823350833184),(1218,468430992873914404),(1221,69825498669118),(1222,139104194699489),(1223,74357940935342691024519315),(1224,77380587521269540660576461),(1225,382843355748802580),(1226,1148557008301629628),(1227,631423777164660360175984369734),(1228,8275532635339926829490472726577196),(1230,1144045712428294318),(1231,1071980420332527792),(1232,1139536064413335652),(1233,140752992198832),(1234,869295894495019144),(1235,954868682508107837),(1236,8449559153044570308740),(1237,121508719468666),(1238,69823350849574),(1239,125909249466541),(1240,125909249728676),(1241,1639370194458026028),(1242,13540387581146570522690),(1243,274854729019115366590001463342),(1244,9445881522749001547998),(1247,1139514621721690274),(1248,4026966052),(1249,563017027993190445),(1250,563007134804353069),(1251,12080472146),(1252,4161183782),(1253,1135012663509098549),(1254,69827377856604),(1255,69823350874150),(1256,54431530385428),(1257,8707894651365021622478),(1258,936844940499099784),(1259,9445804942310728138925),(1260,5838979110),(1261,140753461969069),(1262,1013427578131185728),(1263,1148555905367113890),(1265,8301904129064598519968),(1266,73752924623181822760534108),(1267,1787965337157812228),(1268,414377898519330836),(1269,14905446628855839596585),(1270,22542136033297),(1271,74357940935341591244529842),(1272,563000536660975669),(1273,135255434215631),(1274,10133700628),(1276,81919790981188),(1277,9445872500154771898583),(1278,5704687652),(1279,495453140528119846),(1280,9408965512754617892927),(1281,563009333223923732),(1282,557139516457641665558668968084),(1283,10804690952),(1284,869298644079460514),(1285,68725651431484),(1286,563000536661000252),(1287,9002839869819446468756),(1288,68725651152941),(1290,53332622876704),(1292,9408965512754617868478),(1293,1148553160883396798),(1294,1139540463198052540),(1295,563017030878896181),(1297,2751725575),(1298,1139528366354497600),(1299,73752555643291295095881863),(1301,14462814863972964352041),(1302,12818104342),(1303,571992890025566240),(1304,3557081110),(1305,554003234286264358),(1307,8302030245798761267240),(1308,68725651243059),(1309,8389304373),(1310,29139205799955),(1311,9371909852130196578344),(1312,47833453936662),(1313,1148553160883421371),(1314,141295700901952),(1315,53332153114644),(1316,999887088206897294),(1317,9076811516241478590614),(1318,17593729712135),(1319,311992929939422362203222278210),(1320,35738154770449),(1321,959375034069352613),(1322,8265010628267090452500),(1323,9445746397715198877729),(1324,17281992349588074248921233700893540356),(1325,130306959990909),(1326,9002984003701568995476),(1327,17114456257),(1328,8389140528),(1329,16980295843),(1330,9408852905718483189922),(1331,140753461944496),(1332,4058752127208035762198),(1333,1108009217821393103),(1334,35737282281494),(1335,68725181661204),(1336,1013428126947508360),(1337,8523409190731657134287),(1338,1139534415213011077),(1339,869298644079460476),(1340,37782510936674313209126944),(1342,495453140528439334),(1343,138553499295951),(1344,68727664713788),(1345,69827377668156),(1346,314470321470415540720478142508),(1347,69827377856572),(1348,77380587633839737786450082),(1349,9445746394417000456352),(1350,9445872500154570481824),(1351,9445746397715669581984),(1352,9445746394417134698656),(1353,1153045214095073440),(1354,1139534415615606868),(1356,1013429777355882700),(1358,140752857964720),(1359,1026938374059794518),(1360,1153060609606852796),(1361,9335034403677772824780),(1362,1022420481855627428),(1363,32039928803546090067722260),(1364,140753462108336),(1365,15503483006),(1366,9408852906269715513494),(1367,32040297760950510600945670),(1368,2150190453584585924434242635448324),(1370,309514329777757469286731358240),(1372,9408965512753543241791),(1374,118761551667336),(1375,1071978770998018193),(1376,123709555245192),(1377,9076798001593970114583),(1378,123709555261576),(1379,1153045214095073300),(1380,12684009522),(1381,4612140932571314167849),(1382,2150190460839210870385626239385618),(1383,46731995824133),(1384,1148557008301646014),(1385,1040455223477338247),(1386,77380661402821425928437922),(1387,1135033556780195901),(1388,20771337532983820851159295846537904132),(1389,32040260876468462656159764),(1390,9261364533069014925476),(1391,1013423728363749521),(1393,131400163369022),(1394,1098996520874180756),(1395,74356907868128918664118280),(1396,9002857885867424759941),(1397,563017030140936269),(1398,262463237486290336104581316612),(1400,6174711876),(1401,5704515592),(1402,3911007016940120309782),(1403,123709353935044),(1405,68009752068149049088393352),(1406,68725987065921),(1407,126459138875433),(1408,1130538762374013126),(1409,218257487486980),(1410,495453140528414761),(1411,77380661402830224773333190),(1412,106113610686599),(1413,2751725573),(1414,55528894308372),(1415,9445881518899099697314),(1416,108312969494662),(1417,9335065929424920166576),(1418,563009333223759925),(1419,968371786755506323),(1420,6174711890),(1421,9335065917328413073570),(1422,3556909064),(1423,14647106643979600658450),(1425,490942942623146004),(1427,119688342092277903713206338),(1428,134702322122836),(1429,140203236565127),(1430,507923),(1431,3833684932140026570734883171827778),(1432,10805764181),(1433,53332421550148),(1434,69825498669088),(1435,572010485097603104),(1436,140204712845502),(1437,1153061709319692478),(1438,9445881522747390746814),(1439,5839044670),(1440,8389402704),(1441,1153045214564884685),(1442,1139534415548506272),(1443,140204712845505),(1444,37782842869967503350857750),(1445,1144034165945630846),(1446,35737148137504),(1447,3837386691975785865248),(1448,468430992672604201),(1449,20771337617170997999964174933450670124),(1450,1139536614907412668),(1451,139103657705574),(1452,1153061705292308575),(1453,77380661434362020106969276),(1454,1148536666665402575),(1455,1139529467276443853),(1456,140203236540623),(1457,222655533981702),(1458,981897982156210240),(1459,8523227183),(1460,9076811514592278274183),(1461,69827377619015),(1462,1004420928631717972),(1465,1153051260939264175),(1466,1148541612991152304),(1469,1108007568553975958),(1470,9408965512753543913662),(1471,563003285440167968),(1472,16912310332),(1473,38085074315869460290191404),(1474,562979093835259945),(1475,8389484636),(1476,869294245227577508),(1477,35738154803217),(1478,8523287566048020906046),(1479,6571768138067424790125688861827108),(1480,8449622213886928781460),(1481,68725651284027),(1482,8389361723),(1483,9408965508355497582782),(1484,9002984002601856040981),(1485,69827176046639),(1486,68725986992195),(1487,32038969482773466383122454),(1488,999917878962077875),(1490,140204712960220),(1491,77379960255384546129690686),(1492,53327790481416),(1493,563003284902903825),(1494,106115355779234),(1495,9999482888),(1496,626465669888513292906875330623),(1497,8486511185232728072233),(1498,963875880353570880),(1499,127008023158934),(1500,46731995906065),(1501,8523595835),(1502,37480722203628425615786028),(1503,463926291520200745),(1504,139103254085719),(1505,9076798001593969721415),(1507,8523395679381877997718),(1508,130300517253180),(1510,7859209291242790887558),(1511,32039854998555396720312336),(1512,118211795656837),(1514,8389304402),(1516,1139536612759666850),(1518,42041825443638678169279933591151755396),(1519,4685932413567103205380),(1520,15503482966),(1521,69827377635407),(1523,1148557008100319422),(1524,9445872482560035332258),(1525,1153045214162182304),(1526,118761216065669),(1527,68723839246372),(1529,477438192128532521),(1530,56631627259945),(1531,9445746397715535364256),(1533,53327656263688),(1534,55528894382085),(1535,4649056922774018629678),(1536,1135033565236396137),(1538,1148556459484610662),(1539,46731995906053),(1540,69820151979125755559075862),(1541,262473817100029646078455365636),(1542,140203236532400),(1544,1148557007630540963),(1545,69826370871318),(1546,172884213794315999365151244915174143377454),(1547,1135029716073300092),(1549,756672912958324776),(1550,12818202662),(1552,486445941273698372),(1553,468429892825489444),(1555,1135030266232520913),(1556,1148540514956050595),(1557,140204712960188),(1558,69825297129531),(1560,9445746396066469290144),(1561,972895723387936791),(1562,1153060609606852828),(1563,76170628665970186016899196),(1564,9003002018100078477460),(1565,108864805675144),(1566,8412710711890688999622),(1567,7969961822627216236564),(1568,65289927250907729248911380),(1569,1148544911525945506),(1570,8389353557),(1571,9076798002144061571207),(1572,2150170653798176453410861072367660),(1573,468396903785209861),(1574,1134986279256858657),(1575,459414994304696340),(1576,4021840609817492029444),(1578,56628405936150),(1579,3837386693622905561120),(1580,3689713644246086500356),(1581,32038969451239472898433028),(1584,8389304380),(1585,38387195225429858958237718),(1586,125907236061293),(1587,1148555359436914881),(1588,1067410293204492356),(1589,9408979023553499766974),(1590,2990417),(1592,604183654732200676539210301572),(1593,8117553797861740028052),(1594,4685941425714831745063),(1595,1099008066954502308),(1596,116004785676310),(1597,9445746396616023343249),(1598,7859128219301800099880),(1601,5839044627),(1603,140753327890608),(1604,563003285842878496),(1605,563000535318634528),(1606,1153045214564909216),(1607,1153045214564901024),(1608,1153045214564941984),(1609,5839142982),(1610,50583239294995),(1612,77380661308244735987212496),(1613,46734747664437),(1614,5704802357),(1616,1139534415213011140),(1617,139103590695076),(1619,9003002018649834406021),(1620,6509740052),(1621,6510313552),(1622,3557031958),(1623,6509994006),(1624,53330676203540),(1625,2576168108166656024956687278940204),(1626,9335178535360133562461),(1627,15369674915),(1628,1153061707239112879),(1629,57181517258799),(1630,1153061709118496990),(1631,563000536660934676),(1633,1139516820946182196),(1634,53330676531260),(1636,5838733320),(1637,9335065933273747423377),(1638,1153045214564942039),(1640,69827377856609),(1642,562985691710398496),(1643,139102651064525),(1644,46733606690866),(1645,4362510356),(1646,12684599381),(1647,8744783630414852522182),(1648,1153061707440578750),(1650,127002116546622),(1651,5704785973),(1652,1031443076219551892),(1653,118761685901447),(1654,51682885287958),(1655,5838635016),(1657,981901280825409620),(1658,57181517406249),(1659,17614360195767043513140630773060124676),(1660,999917329072046103),(1662,1040455773166305414),(1663,14227628085),(1665,4362584124),(1667,8523849793),(1668,292763115857379348),(1670,69825498636358),(1672,22542136016913),(1673,1153061706366836926),(1677,1153045214564942037),(1683,140203236311206),(1684,314468809833471633322033012780),(1685,10773132750418941878293),(1686,262463237744553761983627837444),(1687,563003285440069692),(1690,563017029805056045),(1691,563000534513369133),(1692,47834259144711),(1693,1013431426489106595),(1694,6308945939),(1696,4362256404),(1697,53332622835729),(1698,8389320789),(1700,140203236565207),(1702,123709488136328),(1706,140200551743650),(1707,9261373532570748764310),(1708,631423777755100336306609701014),(1709,572025879535558743),(1710,2398355985748044619813),(1711,8389304385),(1712,1824004582758588422),(1715,1013431976379072662),(1717,66498779337645340180627590),(1719,5838782483),(1720,563017029335531597),(1721,722988418703555085364703068164),(1722,14315123789751604518916),(1723,6308945958),(1725,1134986277444886544),(1726,1148555359436914863),(1728,8117540287063797563573),(1729,9408852905719624155286),(1730,16980418723),(1732,999917878961578119),(1733,69826371084375),(1734,8302034716959037333646),(1735,69826370846742),(1736,3763487110841554223108),(1737,2576128491667288936085707345477676),(1742,2028404386586195586886435954900998),(1743,1008926177124515936),(1746,2535563672762512274618840083185730),(1747,495453140527923222),(1748,495453140527947798),(1749,69825901010991),(1750,633901773675279406685503455420),(1752,68723436593188),(1753,119687567288493311217205314),(1756,8117526774614708363397),(1758,5838979125),(1759,81923415244853),(1760,4362584112),(1761,125909249466501),(1762,563003285440184340),(1763,46732801130504),(1764,56631157776425),(1768,4161232934),(1769,572013784303591465),(1770,1548341),(1771,936836693155217543),(1772,9445881521099197178046),(1773,572024229798355023),(1774,127002116628567),(1777,68725584339012),(1778,32947139744644019507281964),(1779,3837377684775725506565),(1780,468430992672546863),(1781,292768064666509353),(1784,252559716987521837668862337028),(1785,7822077086474584432693),(1787,468412297619251205),(1790,572025877991931983),(1792,4362240008),(1793,1157548810567663656),(1794,563017030409134125),(1795,499956188252192790),(1796,22541464928263),(1798,14462814842529937571886),(1800,3689691126247949647876),(1801,436899746557763616),(1803,3689691127350883926025),(1804,477429394961874984),(1805,9408979014205906002082),(1808,35737684967444),(1809,1148557008704020642),(1810,123709555261636),(1811,139103590686896),(1812,1139536614571647164),(1813,30225949706237499448532996),(1815,138546988802140),(1816,2576128482901506729126833940480006),(1817,140203236565190),(1819,139103590449316),(1820,864771401797632033),(1821,46732801286149),(1822,16912310364),(1823,68726725247027),(1824,74357239914028594649227399),(1825,1153061709118496958),(1826,140203236565158),(1829,1112523264218669252),(1830,1153060608197550268),(1832,747666814557536356),(1833,12027628455864977121286),(1834,1099008066954502340),(1837,2150175607069896720337864199553028),(1838,1819512527936544812),(1839,68726725189692),(1841,1135026966690889852),(1843,47834259169287),(1844,1013416031178530978),(1846,125907236135081),(1847,981897982156013608),(1848,9335065917328211648672),(1849,77380661420849020724936866),(1850,140754602934447),(1851,9408979010358152175778),(1852,69218973125743050730143876),(1853,563000534983155748),(1854,56630687875113),(1855,1153061707239112815),(1856,562985691710447648),(1857,102266461036706),(1859,1144032512986611838),(1862,434212),(1863,495453140528414767),(1866,1076479072627450006),(1867,8449478080004202184840),(1869,252569087675446006927650267140),(1871,141302344679488),(1872,9445872502353862238414),(1873,626465670110148971608518500514),(1874,15369609380),(1876,9408843893572164190248),(1878,3136216737647807332357),(1879,135805055565988),(1880,126455716831366),(1881,2535563671855448907461402672087084),(1882,38085074315869460290175015),(1886,633894217187840461862312919216),(1887,114362363207689),(1890,7674777876553801015432),(1891,262463238002884740209226858500),(1895,51682885386247),(1896,53329065590801),(1897,53329065574417),(1903,2576128490155799620174094575067180),(1904,139103657287785),(1906,47831507533831),(1910,98966181159044),(1913,69824827367477),(1916,2751627281),(1918,65894242622850078675615876),(1919,123709689569413),(1920,9408979012007419617442),(1921,9224358429639392583858),(1922,238718270792957957),(1927,126459139391593),(1928,1035951070872674400),(1929,14831755346),(1930,1144040760464621673),(1931,1144040764491153513),(1935,126459139350633),(1937,124809201172684),(1938,1153060608063275196),(1939,33551602663466231138934790),(1940,47830903455763),(1943,9335047913926496157736),(1946,8449626720235536687237),(1947,9445602264933595472032),(1948,571992889958408224),(1950,3763563672035219521540),(1951,105564390883361),(1954,127008962683044),(1955,1076430136238858262),(1956,1819512527936528430),(1962,127002116546625),(1963,51683154124822),(1964,69825095983126),(1965,69822545518633),(1968,1076480171736342663),(1972,1139531116745236676),(1974,6510272565),(1977,6510272532),(1978,1153061699789250623),(1981,9445602264933595521193),(1984,2147663877),(1986,6509740040),(1989,1819512527936364576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23402283b90999 0x8cc4618ed10fea 0x1a8c5e888b70222 0x79434a82c10f9e) (w 0x1fe0848ab0808b 0xfec220830b0a8d 0x12fc45b8c93078a 0x21e24c84a70a0e)) (q (w 0x16fc2de843911cd 0x19c42d58e9a811b 0x58406d8127011a 0x22dc46181111ee6) (w 0x21c26584ef09e6 0x229c01a8043119a 0x62c44a84b3003e 0x1a8c0f2804505be))) (q (q (w 0xd5415d82ee803f 0x3a6c2a981c513b2 0x21e03a811109b2 0x2d8c6bb876d09a6) (w 0x39f409381230293 0x18446a81c50796 0x230c45b81610222 0x225405a84f31302)) (q (w 0x31c405ac0bd108e 0x97c1b2801f0f9e 0x4c402282dd14ee 0x1a8c0f28847028a) (w 0x57405887f4803f 0x1f3a058c82b02b6 0x97c1b288a7016a 0x4c402282dd14ee)))) (q (q (q (w 0x2d635181e5108e 0x30e40938111116d 0x31c401d80430162 0xcd416f80b510f6) (w 0x4c402282dd14ee 0x7c35181e5108e 0x2d8c3b680868077 0x22dc088812301b6)) (q (w 0x133461c81610932 0x1c45028a531186 0xb7c44a83650076 0xb7453b825f141e) (w 0x7944238131008a 0x5a00fc01f0d46 0x7a01dcb691c82 0xedc61f4043900a))) (q (q (w 0x2406c83d909de 0x2604022c4d11186 0x134402188c30012 0x522021c01f108e) (w 0x49c091826f01b6 0x71473e89d91b4e 0x230c0b08111112a 0xbbc0f0808c810f)) (q (w 0x3a6c159808d8ce2 0x1d406c80db18e2 0x18446681270246 0x230c0b0808711aa) (w 0x4440a28847112a 0x375c01e8afa8163 0x5dc24983fb012a 0xf603580770fea))))) (q (q (q (q (w 0x124c03d82bf1121 0x3643fa8c71012a 0xf40938cef02ba 0x159446a806107b6) (w 0x444423882b09e6 0x11c02188b70162 0xd94351801f0016 0xb43e4401f8966)) (q (w 0x1de420283ae807b 0x19c43928d910b7e 0x136469e84dd03c2 0x1c40888d771b92) (w 0x16bc4d7404380ea 0x13444c08008808f 0xf2c2b2808680f7 0x1140f24087916e))) (q (q (w 0x30c461b404580f6 0x1ee2798beb18f6 0x14ec1c38ec51cc5 0x152c2cf89690b4a) (w 0x1dc3fa80430926 0x184466812700d6 0x211c44a84b309e6 0x22dc00f8111028a)) (q (w 0x211c0a2808711aa 0x16408d404386ca 0x26456f80b902aa 0x25629d85951cc6) (w 0x1c7c2a58c791295 0xe1c1bd80950b3e 0x13cc249896900f6 0x1a8c021815d0fea)))) (q (q (q (w 0x10e45b8111003e 0x36c74d86750119 0x2334093812300ea 0x10c461816100c2) (w 0x22dc043811111aa 0x211c44a83650966 0x1144614043828a 0x18c0f28980808b)) (q (w 0x143407d86e880c7 0x18c0ab815306f6 0x18e2b584ed09c6 0x4643e781e50781) (w 0x1f3a031c063022e 0x1ee08b811917a2 0x138c35483c508a1 0x18c466807b1496))) (q (q (w 0x10c02284ed0ad6 0x2472021c01f108e 0x18e1b284d10012 0x49c03b81710fe9) (w 0x22da03dc15b0222 0x112031c07b00c6 0x116423804302ea 0x114043806111a9)) (q (w 0xd940a2804300c6 0x13c417d4043908e 0x2642022c6a907ae 0x1e44b140638e1a) (w 0x21e15e8aec80f7 0x1a8c25d8ca70f99 0x154c6fe83f0811b 0x22dc08788a8812b)))))) (q (q (q (q (q (w 0x148c3678c0a8163 0x2f64d984bc816b 0x43471881d1127d 0x272462a83510212) (w 0x31d46bb411b838a 0x32ec13841318aa6 0xd4c13486370396 0x5563e28b028293)) (q (w 0x18dc0e58b6704e1 0x2d220abc35304d2 0x2dac26e4177832a 0x82e28a8aca83a3) (w 0x3142119c43918a1 0x280c25e802f0b72 0x14ec4ad425f927e 0x9c608b84e884d3))) (q (q (w 0x109214ac3d507f1 0x1274013842f021a 0x48c2c88129093e 0x3ac38c8949142a) (w 0x164214fc1610a4a 0x80456d42a388a6 0xaa65d5878a8403 0xc42168c5c101ad)) (q (w 0xb9611d835f13be 0x28c198852b1471 0xc0e2a9885c85f7 0x3a92185c331150d) (w 0x2ee43f4433587da 0x22aa1bdc89d1076 0x204a1c3c8b90792 0x10aa1dec80f0792)))) (q (q (q (w 0x13cc13441fb83f6 0x22c41e488a284d3 0xf5630a830a8783 0x186a1f4ca890001) (w 0xfbe219847918da 0x22dc05880bb003d 0x2ee0198420803f 0x8021f8cbc11159)) (q (w 0x1d8c33244258a4a 0x11e603d88ae88a3 0x21944c284391231 0x12c6258801a8927) (w 0x22b225fc66f143d 0xca43ac44cd8b6e 0x12fe25f82ca89a7 0x20bfc20b02fd))) (q (q (w 0x13e453c40098012 0x141e2a68f568417 0x1002286c3471d01 0x15361ff81031ec2) (w 0x41c2b2c1bd178d 0x227a2cac915139e 0x21c17844cd899a 0x2b62043c00305da)) (q (w 0x39407c8003065e 0x37ac08a8ec6865f 0x2fb22dac2b50006 0x4477e45bd9dfe) (w 0x18be19588468bcb 0x19602c80650a99 0x21a22a6c62f1065 0x94404746618656))))) (q (q (q (q (w 0x21a2047c0b90166 0x49a059c8670b6e 0x301c69640b99586 0x24ac79c8b2d1446) (w 0x1792128c34d0006 0x58421245e5802e 0xb0e16184b0884b 0x329c28980cd0741)) (q (w 0x3cf426c44b1898a 0x1c0e19288928dbf 0x22ba38cc1bd1a4d 0x45c272471f8ad6) (w 0x4643e6473d895e 0x126c2094763822e 0x26e1a3809a8827 0x168424385611cdd))) (q (q (w 0x168654984f10b4e 0x14e434d87bd0991 0x3cbc4b745a78d76 0xc7e18f8a848ef3) (w 0x30c43988beb1cdd 0xf8a3efc3650baa 0x11ac4dc406780ce 0x1ffe353857911e2)) (q (w 0x129c3ff83590ef1 0x1ae403c883b0d4e 0x2122382c7fb0e0a 0x7fc00047798afa) (w 0x1ffe33d86a30df2 0x24ca40ac2fb108d 0x31f406084c90a12 0x16043ff88150002)))) (q (q (q (w 0x13940838c470e0a 0x1de438484a70d4e 0x185c3c545099092 0x3cc69c89e71b3a) (w 0x1b4433686af01c2 0xcc469b86cd1126 0x19b447140e1856a 0x14ac19880e10d9a)) (q (w 0x20fc787898481c3 0xb84172818b0362 0xea407080011412 0x1a2406084cb0a1e) (w 0x32e437c88410d0e 0x210c41a8709197a 0x1c1442385810ff6 0x1afc06040e181b2))) (q (q (w 0x160406c80e10d1a 0x3867b9870506be 0x38433c867b16f9 0x142441d84a506be) (w 0x3864248705108e 0x3ce4218835053d 0x38607082e59072 0x15444f382a90e51)) (q (w 0x32247c080db111e 0x5847b9812710ba 0x306c42188350222 0x20e4277883b01e6) (w 0x3ad2070c0e101e6 0x15fc75442a99a6e 0x143e57480008a13 0x20f43858569151d))))))) (q (q (q (q (q (q (w 0x2122344c84901c2 0x2fdc070883d0ae2 0xf2441c88490e16 0x38441e86891076) (w 0x118c01c8e6e8d13 0x1a2438585970882 0x38441e83c91076 0xf2441d85a11092)) (q (w 0x2124070883d0e16 0x384279883c8073 0x24ba231c0391072 0x1c2c1af8d13146e) (w 0x118c34480e1107a 0x175442480391072 0xe6070883d06ca 0x1f7a070c3c91071))) (q (q (w 0x20ec1e4883909e6 0x2a9a231c74b0e26 0x3ac4a485251c26 0x20e422785a19086) (w 0x20f22eac463107a 0x3c3a344c46302c2 0x1752382c08b0fda 0x291a2eac7050d12)) (q (w 0x217460d45018a02 0x20ec51f85018a02 0x20f437288430baa 0x15ec2eac03908c6) (w 0x152c42185008d13 0xe4344883b0baa 0x26da280c463107a 0x2bac42188350262)))) (q (q (q (w 0x1e3c6ad85530d5a 0x1e1401c84b51836 0x175601c84b51836 0x254c27181170f71) (w 0x20e2344c4ef17a2 0x210c41a8689053e 0x175441d857b07a2 0x118c41e844f0a02)) (q (w 0x32bc67c88388d13 0x20d43448001053e 0x20ec2bd83d11086 0x20f422785010baa) (w 0x3cc41e450188c6 0x16e425e40f388c6 0x2bac35a89648bab 0x20d441d8a3f0f1e))) (q (q (w 0x1b3412586e51086 0x1a2601c86ad0d92 0x1772382cd2905c5 0x210478785ab063e) (w 0x1df4382854b0fda 0x20d43cf87550b66 0x134412580391086 0x2dea18fc0f31072)) (q (w 0x31f4342803f1dda 0xedc4c085c50b92 0x152c41f89530d3e 0x13bc18f8aeb0c2e) (w 0x1b3407988390d12 0x118c41e86c90c2a 0x103a18fc0390d5a 0x9bc3a7879502ca))))) (q (q (q (q (w 0x24f42c585890d6a 0x92c421854f1316 0x118c41e86c90d9a 0x16220b2c0390d5a) (w 0x59418f8be30aaa 0x14ac01c8463107a 0x12c201cc463107a 0x39bc35d857512a6)) (q (w 0x129c2778cd7015a 0x306c797869b1076 0xe441c87fb108e 0x138a01cc50101e6) (w 0x6ec4654165822e 0xe40b688328377 0xf9414e8920863f 0x35400043e5878a))) (q (q (w 0x1234031440f98fa 0x191c20386f688c7 0x12c62be8b0e880f 0x2280c57b1cdd) (w 0x14642c542c18582 0x155633d8adc8a33 0x1a2646c80791149 0x1cda19fc70f067d)) (q (w 0x22ac1a28d8f1c0e 0x5743f388230eea 0x1ad62db870f0222 0x134435a829b16ad) (w 0x374c41c46b58a42 0x1ad445a800117d2 0x1c44407809d1142 0x16dc268813107e2)))) (q (q (q (w 0x602098c5b71146 0x4c40598c130bb6 0x228c08884d10e6e 0x18cc60941318b6e) (w 0xfc438684910cbe 0x1ad608884d1070a 0x274266855306c1 0x11e448d86b50166)) (q (w 0x1b1c45181310bf2 0x4442db880f09a2 0x377414d83f0813b 0x342204ec09d09a2) (w 0x2d92098c15f01d2 0x84a14dce630656 0x2109c20f05aa 0xb6c00041a38346))) (q (q (w 0xb6e16f800085ab 0x216ec2dd0001 0xb8400042df8676 0xb6616c800085c3) (w 0x219dc8ed0001 0x3f400040fb81f6 0x1a7634e800081fb 0x2351c6a30001)) (q (w 0xbcc00046a18d42 0x6a60d4800085e7 0x215fc2bf0001 0x6ac00043398672) (w 0x6c60d880008357 0xbda0d9c1b30001 0xb1417a42f7858a 0x6d616281b485eb)))))) (q (q (q (q (q (w 0x2129c2530001 0x2a9400046b5937e 0x1cde43d80008e0b 0x23bccb290001) (w 0x24d4000477d8f26 0x1e3e48880008f0b 0x23c9c92d0001 0x1c00046558caa)) (q (w 0x18e631c8000800f 0x23cac2c51351 0x35ac00047b997a2 0x20565e680008fff) (w 0x2418cdb90001 0x3a5c000483f9cee 0x213673880009097 0x2428ce690001))) (q (q (w 0x3c0400048539d46 0x215e711800090ab 0x242ccdc30001 0x3dec000485b9c36) (w 0x7060e0800090bf 0x216bc2d70001 0x5f40004205840a 0x21864f1800082fb)) (q (w 0x3bb243dc2c51201 0x12ec0004887858a 0x22466c080008977 0x244dcc710001) (w 0x1ddc00048a79712 0x22d64b580008eef 0x2471cc730001 0xb144e348e79636)))) (q (q (q (w 0x1b8e16286e291db 0xf7a478c2c5144d 0x180400043df858a 0x240616289728c03) (w 0x2046c08d0001 0x794000401f803e 0xb161628e7883cb 0x21a0c3410001)) (q (w 0x11c00040438086 0x61098000808f 0x2dd2109c1dd05ed 0xa94114821308ca) (w 0x15a4353880f0b5a 0x22c2109c1dd05f2 0x2fac28b422984ea 0x43470442758e22))) (q (q (w 0x1ac15887e89207 0x2446091812502ba 0x1ac09082b106f5 0x363452481368243) (w 0x5743f48adf0132 0x244408381210252 0xb82090c89d01d6 0x4dc05b82570582)) (q (w 0x2646c68379123e 0x5741bd40b795be 0x16bc1dd41378fd2 0x22c445781b304af) (w 0x1ac0e28c0b011e 0x41c09282ef159e 0x48409b8099016e 0x12e447386751206))))) (q (q (q (q (w 0x1a7419e883b01d6 0x227440988b3109a 0x113c29f85370a2a 0x9d42cb85930a2e) (w 0x26638884ce811f 0x2d541a0408f811e 0x23c04c833d0e22 0xad4371408f82ea)) (q (w 0x11744944099811e 0x2de35686ef05c6 0x204c04c82f310c1 0x14c4058409982ea) (w 0x21ca090c89d011e 0x12f433a87a501de 0x102421b8d710ab6 0x3bc62280b681df))) (q (q (w 0x48443e88b30b02 0x227437782e308ba 0x3be04780b10d5a 0xd141c882af026d) (w 0x2640ba871301de 0x1ab409086cd0626 0x139a077c08f0162 0x22c407783871026)) (q (w 0x48604c883b038a 0x48417586751631 0x23c0588531113a 0x11544584121913a) (w 0x204c1c881b39886 0x1c2c04c883b02ea 0x4841a280ef070e 0x227404780b119ba)))) (q (q (q (w 0x3e475682ce811f 0xe541ad858c8133 0xaac38981750726 0x3e605188b681df) (w 0xbcc15a8713099e 0x3be0ba883b01de 0xad41778f5b18b5 0x9d60768f048243)) (q (w 0x6344e483510241 0x42439141218326 0xd0618982e08563 0x11921bcc569191d) (w 0xc6426940318062 0x72c01282088727 0x82615a82ef059a 0x2d72069c71301a5))) (q (q (w 0x3ca21cac4a709de 0x15a433f43bb81b6 0x133e40287d488ab 0x292c44380330805) (w 0x252c33c88910ad6 0x13c424383b3094e 0x3fc008448784d2 0x292c443814d194e)) (q (w 0x121c25384f114d6 0x643de801a81ff 0x221c6df84e909c6 0x13c433c8683194e) (w 0x167a0a6c487094e 0x53407fc0ff0922 0x134e402854b09e2 0x1c3404684fb03c9)))))))) (q (q (q (q (q (q (q (w 0x115468d871d0fa2 0x1ee425d801d02ba 0x13c4402804f09a6 0x1cba269c54b094e) (w 0x13a400d8561029a 0x13c400984bb0196 0xb8c0f24013890e 0x346c046870d069a)) (q (w 0x53465387d10e3a 0x129c27886790d4e 0x4c2b5880509a6 0x3a1c27d808c829b) (w 0x79422a871d02ba 0x1a8c3dc8bdd003a 0x13c402848709e2 0x23f452584a714d6))) (q (q (w 0x15ac0a680ff0ad6 0x1f3a009c4f10026 0x131c1dc80ad1226 0x132433c803b0d46) (w 0x13c424384a70026 0x1cbc06885128077 0x29ac01d801b0ac2 0x4c26486790cf6)) (q (w 0x4e25384f1090e 0xee38982ab190d 0x1c4c2d283811136 0x14d4138801a809f) (w 0x2ea068c0130a76 0x2ee26183fb1b12 0x2ec26583b9099d 0x12440688013103e)))) (q (q (q (w 0xf442b3894714e6 0x200a07fc4a709e2 0x1fec04285d701a6 0x1082042c4f1001e) (w 0x251c25380bb121e 0xec40140bb87a2 0x2b144a68085069a 0x18c441580ff07a2)) (q (w 0x2ec29d853d0456 0x3442488567100a 0x20bc04584f10026 0x4c27888050176) (w 0x159c1ca849101a2 0x1c4c27d8762810b 0x20ac00e8beb02ba 0x2afc0a7800f105e))) (q (q (w 0x18cc3d7805f0176 0x344009853d010a 0x159c27483950922 0xa6a02fc3d109e2) (w 0x2d2c35686cd0fca 0x4473183a3025a 0x124402f80171a76 0x14f429a853b01a2)) (q (w 0x13c425380130a2a 0x14dc29f85e68027 0xd34428886680bf 0x269c6814085901e) (w 0x21604280bb86ca 0x2ea068c70712ad 0x2e2c72e40bb869a 0x320c1a587230c76))))) (q (q (q (q (w 0x176c45140d3967e 0x33b46ee84dd1286 0x3fe44e85530222 0x5366768c0909b9) (w 0x33cc36182bf1e05 0x19045d682f7085a 0x197c334838f1a52 0x1b3430a83130496)) (q (w 0x155c2d18515139a 0x5d40a6854b0ab2 0x3d541a288670e26 0x21e440788a519ca) (w 0x22a435684910222 0x6046d3414f813a 0x222c0f2c1c50303 0x53c0ee81111146))) (q (q (w 0x3fc44f889d03ba 0xec52d8c90829f 0x3bcc04242718e26 0x2aa42a58f46810b) (w 0x1c4c0ba82ab04e2 0x3fc44f808510ce 0x227404e88a90222 0x3fe29989cc810b)) (q (w 0x44467286eb0299 0x53c042883884e3 0xbac3398b50810b 0x8fe122823e8537) (w 0x91634e880f05ad 0x53c004874b113d 0xcf44078bd9013a 0x152c6bb889c829f)))) (q (q (q (w 0x18cc63586fb0d4e 0x203445181c5020a 0x1c3c0a788ab0c72 0xcf44078bd91142) (w 0xc320a7c2451072 0x916455880f16da 0x1a9c35f85730de9 0xe0619e8bd885ef)) (q (w 0x21d2087c5b7021d 0x200c416438f9226 0x29d41c7445589da 0x14d45b2438f88aa) (w 0xe3c04644558a76 0x29cc2b58c4708aa 0x23635484a709da 0x97e5018b2304bd))) (q (q (w 0x8e214dc1c50535 0xe3e14d83451cfe 0x1a346d38ab905e1 0x15a4556812d020e) (w 0x3a7a22ac4f10d4e 0x3c4c666448798c2 0x143c33a8313090e 0x251c083876305de)) (q (w 0x46c2b584e31742 0x21c4431845510ee 0x13c40ee82f9038a 0x11562fe801310ce) (w 0x15ac6668bd51d3d 0xf145a886711e26 0x17f4009886708aa 0xed431085c488ab)))))) (q (q (q (q (q (w 0x130e12c81b4890f 0x1b3450f843b0c35 0x24a4659443b864a 0x134e0d585c8899f) (w 0x10262048c51045d 0x2a7a159c2b305b5 0x8a641d85fd0452 0x139e135826f1391)) (q (w 0x89e113876b06a9 0xc4c3308c2b116d 0x143e18989c089f7 0xcb618d832d18b5) (w 0x56c15a82cb0246 0x22cc0ad87c501d2 0x2b241c8455b90fa 0x156e15a835f0ab6))) (q (q (w 0x156c17984650c19 0x72c15587091026 0x191c3198869103a 0x3e22adc63f1162) (w 0x3e615a8dd51856 0xbcc28181a70475 0x191c2ad88af01f2 0x69e43488130c7e)) (q (w 0x199c3f484731a85 0xd7c37d854b0c56 0xaac0d380ef115a 0x3be434870903ba) (w 0x1fa20d3c7090ccd 0x152c23984951a86 0x22b4246856c8a07 0x1c241af86fb0a06)))) (q (q (q (w 0x20ec40981b28a07 0x6cc28181a68367 0x2c2c03b8a58834f 0xe44411815b0fd2) (w 0x41445780f908ca 0x369c086810906be 0x191c4588229038a 0x6cc0d386330c7e)) (q (w 0x21f440980ef1076 0x2182077c8690e12 0xc8c43440f982ea 0x162c2a8820a834f) (w 0x6ce41d883d0a9a 0x19e2c8815b00cd 0x151c791861f13a5 0x8a658e87f48417))) (q (q (w 0x8a2281cb1d0fd5 0x14e4281806b05f6 0x124424a847d0416 0xffc1fc806b0882) (w 0x3da41054229876e 0x22e04583b719ae 0x14541db80e9006d 0x140e29e83f0806f)) (q (w 0x29fc1f183ed1e89 0xdc28182291186 0x140e2cc815287db 0x11a4236846b0cce) (w 0x6d4066801b040e 0xd412c8dbf110e 0x1a1c75785c519d2 0x12441db869f0d0a))))) (q (q (q (q (w 0x6d6408853b1052 0x27cc01a801b0745 0xd665b85af1e8a 0x12442818a070b49) (w 0x33406580d900d6 0x113465b83a30dd2 0x6d401a83e308da 0xfb440888290a76)) (q (w 0x240467440358452 0xce1db80810066 0xd61f68811006a 0x1a1446283d50b89) (w 0xedc34f8b7b1216 0x151a066c013094e 0x221c0668505066a 0x22c46189810066))) (q (q (w 0xce01b80350026 0x32e4c080cb0199 0x196417b830b1189 0xfc2e486150ca6) (w 0x309c28280cb084e 0x22c46180330806 0xdc01a89810026 0x151a019c3b7196e)) (q (w 0x1a4403e84871022 0x23c46748979058a 0x1a7c019800b07be 0x3cd46df400b876e) (w 0x131426386910956 0x2e1db869f0016 0x1e541d2847d0d89 0xedc65b84ab0bca)))) (q (q (q (w 0x5c23e82948067 0x2244248820a806b 0x106c21083a507f2 0x2c3bb8cb70746) (w 0x12243694037876e 0x1a443c74035806a 0xd401b403f90b2 0xd6005803f076e)) (q (w 0xde3f58ef91079 0x20a4211847300ce 0x142c28a8ce901b2 0x311c2d786d3092a) (w 0x32dc01f84270d0a 0x2c44885050eee 0x19e01a84a9076e 0x19c269865d0001))) (q (q (w 0x109c369805d00d2 0x33a43bb8cb7007e 0xedc00580350952 0x4a40ad815280bb) (w 0x2244282850b01b2 0x16403584a919d2 0x109c02e83ff00ae 0x1ddc65b803f006a)) (q (w 0xda02bc3b70016 0x15c4d881ab1956 0x14543698473092a 0x109c674889101b2) (w 0xfc01a88290952 0xedc65b800b0eee 0xd668888468017 0x29c06c82fb0fea))))))) (q (q (q (q (q (q (w 0x32ac0b085150952 0x171201bc473092a 0x1d0c79189b10986 0x12241db869f006e) (w 0x14ac731403788fa 0xd201fc47d0912 0x238c06c8d7b0a56 0x14540b08037007e)) (q (w 0x125423983b71956 0x5ac5d780a6806b 0x1fa434880770a72 0x1e42e2883b050a) (w 0xedc34f80350c3e 0x122424a800b09de 0x194c725403588fa 0xde38486fb0b5a))) (q (q (w 0x27342c8816b0fed 0x15e2398b40807f 0x1fa202cc5390415 0x176626807902d6) (w 0x38dc26984430b89 0x19e1db869f0c3e 0x67c65c865909a5 0xdc09a88750476)) (q (w 0x238435f8d550a26 0x19c45b8e630aa6 0x16442c785150a96 0x11cc34f8cb70b66) (w 0x39b40ee847d0912 0x15c02e83b7006a 0xd600584ef092a 0xde25584a90bc9)))) (q (q (q (w 0x33bc123831d0411 0x4446278893127e 0x77445f85b301d2 0xd445683f11186) (w 0x13bc244847d006e 0x34a02bc00b09e6 0x49c7c0888f0f46 0x35bc6bb811111f2)) (q (w 0x19740b4820f037a 0x6ac42584d310d6 0xfdc1db8cb700ae 0x12543f588bf1102) (w 0x13bc6cf84f7115a 0x122423e8037006a 0x332202bc00b09e6 0x1fac456807702ba))) (q (q (w 0xd441e84ef092a 0x13cc244847d006e 0x1b2a01ac0570016 0x6e4337818b18ca) (w 0x230c1db83310146 0x2c27984ef07e2 0x41408a6080af 0xff4425806910d6)) (q (w 0x20c407d87d700fa 0x13cc1db8cb7014e 0xd0436840018016 0x1a7c00085150982) (w 0x13bc1f888c3006a 0x134c30a800b09e6 0x6ac4d88693076e 0xcc0d5400180ae))))) (q (q (q (q (w 0x12a44d88487035a 0x634f80010d22 0x1761a186511431 0x11c4521809f0475) (w 0x367a033c6450afe 0x1a634586bf090e 0xf141e988f31179 0x20f401a8cb700ce)) (q (w 0x13bc45681110002 0xbc2033c00b09e6 0x35dc319854b1402 0x22f478881c51b4e) (w 0x1a5a045c111107a 0x216401b83a30582 0x16bc3d88b2b1c66 0x32dc03380690116))) (q (q (w 0x13cc27788ad0d3e 0x19e02b80010016 0x1a631181b10b91 0x7144798ebf03e9) (w 0x62c45e8f110222 0xd40338eaf0d4a 0x441e84ef115a 0x15c034800b09e6)) (q (w 0x4fc47c4067876e 0x1b2c28a80a701b2 0x1a1c2e28615139a 0x22b41db869f0d0a) (w 0x230c03388c50d5a 0x2c27984ef07e2 0x22f478881e48117 0x242204fc111107a)))) (q (q (q (w 0x3ec11d87d703ae 0x14540e080a70d86 0x18546cf8037139a 0x1ec472a89f310b2) (w 0x22c04f85af1e8a 0x15c0348067118a 0x22b41f888c30002 0x13bc1db869f196e)) (q (w 0x22da000c00b09e6 0x400584ef19a2 0x201bc61f0c2a 0x176c46a40578c26) (w 0x37746bb8d0d1286 0xdc2a980570222 0x2f7a01bc0010c3e 0x4446bb8d0d18c6))) (q (q (w 0xa2c0d340578aa6 0x3b402b4067916e 0x2ac2033c1dd00ce 0x3b402b88b11b56) (w 0x19dc06182b50006 0x1ab43da8db1170e 0x29c164851500ce 0x134c15a893f01b2)) (q (w 0xd400584ef03ba 0x16a43488e550002 0x17240c5869f0b8a 0x178a02bc3b7006e) (w 0x19e0e281f51d7e 0x22e41d88b10bfa 0x27e08885fd03c9 0x141c4a181c31e4d)))))) (q (q (q (q (q (w 0x1ab46768aeb1a1a 0x154c04f88d111aa 0xe1441940a38222 0x22c03c80a30072) (w 0x17242d4818b00ae 0x1a7c01b85c51caa 0xd400584ef076e 0x19d474d40378002)) (q (w 0x7d46b782ef00ea 0x92c1b440578222 0x149c36686c905fe 0x320c36089e71b66) (w 0x1d41fe83c509ba 0x70c088800300d6 0x235402b808b9f0a 0xd41db806711a2))) (q (q (w 0x15e08880790002 0x211c4198b4f14f1 0x15c01c831f1082 0x1e400180010a0e) (w 0x2ad41b040578222 0xe418f88411066 0x1e40a285070006 0x7bc53040678222)) (q (w 0x28e088816d024e 0x208c1578a9d0061 0x2d24051886f0e12 0x117c2fe88d10fde) (w 0x15c0a28f1500ce 0x401a8cb70222 0xc603c80370006 0x176455783e111a9)))) (q (q (q (w 0x44464982ef0a0e 0x1824338866b0ce6 0x16a469c85c50c2a 0x1a7c01886730ce2) (w 0xc603c8001076e 0x38fc649858509a9 0x4446bb82ef0cea 0x35543998e7280af)) (q (w 0x44404588490a12 0x210a033c61500ae 0x15c03388d1038a 0x315402140678c2a) (w 0x19c42381cf11aa 0x172434586230222 0x62c7578ea51362 0xd41db8cb70062))) (q (q (w 0xc603c80370002 0x185472281bd00ad 0x3d1472a8061000a 0xedc34f84b30062) (w 0x1e401b8001006a 0x197c23780588063 0x237c4b38701174a 0x2c27983b70c3e)) (q (w 0x15e34280928087 0x22cc41d82650001 0xc01b88b901de 0xc6018800b09de) (w 0x1660c58bef0355 0x186322857f00ad 0x1724345805d050a 0x1647578ea51362))))) (q (q (q (q (w 0x3bc02188b71aaa 0x2c2778cb71172 0xc47368037006a 0x32dc6aa400b876e) (w 0x1841db80311cda 0x10c02e8f228087 0x1a2c3428ea50b92 0xedc0188e6d1aaa)) (q (w 0x1641544043996e 0x6ac15a818b0592 0x6ac0c58e8c80b3 0xfa021c0310086) (w 0xf1426a8587019e 0x1b2433686c109b2 0x18540888001006a 0xedc25980050b92))) (q (q (w 0x2c03c803711c2 0x10c470852b0062 0x2c03c80370002 0xce2548032806b) (w 0x734190848f1c19 0x38f402c88d51562 0x6f472280a70a2a 0x28c4164826705fa)) (q (w 0x36406e80ed1b7a 0x62c03c8003127e 0xad42598037000a 0x6b44d881ab0066) (w 0x1a7c01a84870062 0x1722005c00b0222 0x18cc49d40319792 0xd65fd801c8067)))) (q (q (q (w 0xde36a8b730d69 0xfe58f80db073d 0x59c41a81b3108d 0x211c295883d1066) (w 0x43c60d40438b02 0x1760dd836e80b3 0x380a030c7130fbd 0x145401c854d121a)) (q (w 0x5cc2b789710b4a 0x20ec02c80790906 0x1c1c67040678026 0x14cc28f8ede8117) (w 0xd140458849121a 0x58c0db836f051a 0x20d442188330a9a 0x16403c8039089e))) (q (q (w 0x19c3ee80131076 0x1b4097802080cf 0xdd439f828d1256 0x5cc3ee83bb00ba) (w 0x20d442184f712d2 0x20ec03c854d00b2 0x8603088330026 0x19d424c82cb1121)) (q (w 0x17428f87891bfa 0xecc06c86ad0d9a 0x84737842d04d2 0x28dc02c88351086) (w 0x20ec03c854d00ce 0x124403088330026 0x840308f3e8043 0x21242b8867e8043))))))))) (q (q (q (q (q (q (q (q (w 0x13cc0338a370042 0x10e1b280428043 0x10c02cc0391065 0x8441e807909a2) (w 0x1862a785188087 0x1402033c4e70ddd 0x114c57e40938aea 0x1b34357859107d6)) (q (w 0x1534053c52b0147 0x20d401c883302da 0x30e3638021107a 0x8441e88430735) (w 0xe5442480391066 0x20ec06188471e5e 0x254c20740218086 0x20cc01080ad0126))) (q (q (w 0x211c01c84ef16be 0x10c41d84a70186 0x10e07988328043 0x8441c854d18c1) (w 0x841724093908e 0x28624f80a08187 0x253a065c3bf06dd 0x19d40e340cd81ee)) (q (w 0x1bba067c0f719b2 0x171a019c3730066 0x149415140d39622 0x3ce01088390b42) (w 0x2722070c02101c1 0x24120a2c3530392 0x2852028c9c900a2 0x20e4079c16d01e6)))) (q (q (q (w 0x10bc55341538042 0x27e41704163897a 0x30c070883c833f 0x34bc2dc8e7a8187) (w 0x3862918325162a 0x39bc0d3c56b00c5 0x41c274809313f6 0x20e4075815f0246)) (q (w 0x30c41d84f10042 0xe601c88330922 0x10c01c81531079 0x212201cc0211072) (w 0x1c1c423862f1506 0xe401088390e1a 0x3cc41e403980b2 0x16401088390072))) (q (q (w 0x6c42aa86da8043 0x173448f869d0c5a 0x14fc4bf4039867a 0x16dc03c88aa8087) (w 0x23a02cc74b1172 0x1e4a049c4b30b6e 0x23c29e89951baa 0x224c1338bfe8187)) (q (w 0x53c07489051462 0x1e408886c70d12 0x1d2c02c80c30126 0x24c04e808e8127) (w 0x14f438e40938e96 0xd4c03340938126 0x18d42ac845a80cf 0x43438b40c397c6))))) (q (q (q (q (w 0x14ac22540f38212 0x22ac2db88b882a7 0x6c617d88a8835b 0x26820d9c3d70259) (w 0x3c476941b58bfe 0x80c75041b78012 0x29443f441b9986a 0x14f44af831302e6)) (q (w 0x15b433f41bb8e1a 0x21a20e0c53d11be 0x2d5a0e3c0930b06 0xea414284f513e6) (w 0x65c30a86830d76 0x71c50e8f250dba 0x5ec279860302b6 0x1c3434d853d115e))) (q (q (w 0x332a0cbc1c11172 0x5a43f489550a96 0x1aac18981bb06de 0x6e461a895f0042) (w 0x70445c834d032e 0x24c434870d0a7a 0x24c0af886882d3 0x33c32486b4832f)) (q (w 0x12041ba82810cca 0x24c43488130a2e 0x6e6189870d0c3e 0x1aec5a284870509) (w 0x22740dc8c350d16 0x1604000870d0d32 0x253c4294001832e 0x204c0b980eb06f6)))) (q (q (q (w 0x145c28a815b0626 0x65e000853d113a 0x21a440d81bb0041 0x1ff414241b98126) (w 0x5cc1bd82031d06 0x30d435d86bd0372 0x204c000815b032e 0x66471340018e1a)) (q (w 0x80c3f18813026e 0x1c345508b550a2e 0x630f8001143a 0x1741c98b9b145d) (w 0x2eac0308789082e 0x8202ec6ad02de 0x35c45a94137842a 0x65e0d5802082df))) (q (q (w 0x43a0d5c02b03e1 0xcc43cc41b98826 0x70610880208377 0xffa0e3c9a50041) (w 0x319a0e4c3a10746 0x7362bc864b0d16 0x367a0e7c57d0f0d 0x310c53384311a26)) (q (w 0xd7c37b86bf102e 0x75e384863f0d4a 0xbc40f2c3c50e31 0x10a402b8345167e) (w 0x7be352863f0222 0x7d62bd85751b3d 0x80e35c86a70f95 0x129c66b85a70bcd)))))) (q (q (q (q (q (w 0x11743d0420787b2 0x19bc47a820988ce 0x19a414b864e8417 0x98c40542118cbe) (w 0xdd4024836f0262 0x3a419181290246 0x147429680b68093 0x1fa41e487e68263)) (q (w 0x185c21b84f4842b 0x10e38680428453 0x105a12cc6b916b5 0x10cc2a88db3007e) (w 0x1b3435786d10b16 0x14ac0b080210b22 0x99634c8936807f 0x1f5c134cbf30011))) (q (q (w 0x1f0426887b309e2 0x4a434d8b98850b 0x1dc0db816b0f8e 0x1254248801d0fae) (w 0xa2e5fa8008836f 0x11543e380eb1c01 0x1ac6cf80130126 0xa142f281b707f6)) (q (w 0x8426887c10516 0x3ac5038a8c836f 0xa363868cd70f8e 0x159c0808ba10e6d) (w 0x29c4035828d036e 0x1c344fd801305f2 0x2ec41bb869d050a 0xa2c3eb809308aa)))) (q (q (q (w 0x843e087d509a2 0x4041e2829a8203 0x1f5c04984551762 0x17fc26887d50516) (w 0xf0a080c0210f82 0x1f5c0098491034e 0x1f0408082850516 0x33f43ea84d10042)) (q (w 0x34c1324101874e 0xe9c08086990c3e 0x15842b3842a81a7 0x1f4410e88028203) (w 0x145466687070e26 0x1f1c278810115e2 0xed41d083a90016 0x1a8405f8c9a834f))) (q (q (w 0xed42e381010cf2 0xaec47f41b78752 0x105c06383cd0eb2 0x17ec3cb87d91bce) (w 0x6dc3e085f50b56 0xe9c3d985fd1bc6 0x71458883a9072e 0xe842688be10faa)) (q (w 0x31e01080130f8e 0x19940dbc46f1a75 0xe0c1bf804f02f6 0x36444d82e105f2) (w 0x61c0938cef02b6 0x13cc65b84910222 0x20040db835c809f 0x8da0bdc7130e4e))))) (q (q (q (q (w 0x1dc00e817b05f2 0x18c40bb833b009e 0x32dc1d984f30f82 0x841cb87b3077a) (w 0x1b1c1d0822b1622 0x18c2027c7d30222 0x1f3c0638447034e 0x2f843ea822b01a6)) (q (w 0x31e01083a109a2 0x5de27884e903f5 0x1c3403185690421 0x2dac49040638832) (w 0x1ab449584cf150a 0x167c383815b0fa2 0x1f3c6f1856b199a 0x26142dd824900c6))) (q (q (w 0xe5c3d9803b1006 0x124427885810752 0x111421687c10b56 0x1f1c3ea83c3088e) (w 0x13445f08f1f0026 0x5da031c0c70742 0x1a9c38383791662 0x197c4ce8946818f)) (q (w 0x14544e686150b8e 0xcec2e341778b3a 0x14c44e689f10c2a 0x1f440bb87131006) (w 0xed43e78101018e 0x12443e380631b0a 0xe9c5f0801309e2 0x13441d082311622)))) (q (q (q (w 0x31e0c4808a80c7 0xe82080c7071931 0xec0274177996e 0x24c3e781770c62) (w 0xecc03183a10456 0x25a423d842a8077 0xd34019404f89e6 0x243428a804f02b6)) (q (w 0x200c19584910d5a 0x8ac36386310076 0x34ea019c3b30742 0xee01d83a1018e) (w 0x19fc40c85630855 0x13cc1d983a10076 0xcc03c882a8077 0x18c3e9803b0fa2))) (q (q (w 0xce1d08cb70742 0x1f4c01983c90f8d 0x2efc004403380c6 0xcc3dd87d68077) (w 0x5b4024404f8f8e 0xe5c3d982ab1006 0x1fe41d080330fae 0x66c27a86150462)) (q (w 0xea41d087d5130a 0x30b439040638f82 0x18745de87b70a9e 0x31c219843c818f) (w 0x31e0b68c57169e 0x1ecc031870f1006 0x261412485ab072e 0x20ac1d487d509ea))))))) (q (q (q (q (q (q (w 0x1f5c3e887c10742 0x31c10240638066 0xec124802100c6 0x1f542d584f5130a) (w 0x1f041d483970f66 0x1f4c0278c110fa2 0xe8441580330fae 0x3b82031c3a117c2)) (q (w 0xe84415806317c2 0x31e5f08f1e80c7 0x14620bbcbe10741 0xa443ae875509f2) (w 0x5b462b832b06ea 0x424015872482f7 0x1840938129082e 0x5ac384844f0fa2))) (q (q (w 0x23fc00e86690532 0xad4035808307e6 0x1ecc45382ab041e 0x8c40c28b11072e) (w 0xe8401987d70faa 0x1a9c61484e080c3 0xa0402e83e5105e 0xcac5a7837502f6)) (q (w 0x13bc030880302da 0x8430a86170766 0x261401d8c210492 0x31c0bb87d50b56) (w 0xea41cb87b300c6 0x1f0401987d70742 0xee02787d3094e 0x2aac04a8dfd00a9)))) (q (q (q (w 0x207c12586170ce2 0x2efc42788370b7e 0xc4c01f4055832a 0x15419d80a505c2) (w 0xe5c3d980790f9e 0xe840c38b110752 0xec01987d70f82 0xfe02783b303ba)) (q (w 0x20c0888ba90039 0x2c44155820f00d6 0xfc01083a1030a 0x15601987d70076) (w 0x444093806b041d 0x5b419587ab0502 0x1e43e780551006 0x13c1d081851622))) (q (q (w 0x8401d80330fae 0x2aac78f403f807e 0x1546ee8f1e80ab 0x1f5c1d0803b007e) (w 0xc4c0cf40338066 0x34ba01fca0d0077 0x1f5a01dc5230076 0x32dc027405582c2)) (q (w 0x298a019c3a10066 0x316a027c7cf01a6 0x741c482fd00e6 0xa0415683750a86) (w 0x48c094806b041e 0x1760b683970f66 0x3ac407869b15c9 0x315c02e406181b2))))) (q (q (q (q (w 0x10aa02ec5ab02da 0xfe403583d1051a 0x13c42488ac113f6 0x18402e87d70e1a) (w 0x60c5f087d5018e 0xcc2e687c1030a 0x1f3c401804f09a2 0xd2027c7cf14c6)) (q (w 0x1ac030805d8106 0x6140c18033041e 0x24c3eb8a630556 0x2b92030c7cf009e) (w 0x298c00480639b7e 0x1f5c01985cd00f2 0x203c010869b0126 0x18602787cf00c2))) (q (q (w 0x2560758b0d0011 0xaac107806b00b9 0x43c07580950042 0x1f040c2818300c2) (w 0x24c3eb80330b9a 0x18a027c7cf009e 0x994004405d8066 0xcc1d3885f0042)) (q (w 0xcf404987d70e1e 0x2401040618f9e 0x18438782d70072 0x1a6c027803300ba) (w 0x1e43e980930fae 0x1e43e740398f9e 0x36428a8c4080bb 0x1a6c1d18a5d1122)))) (q (q (q (w 0x1f5c02783a502da 0xcc01c87cd1942 0x13bc02e87d30f9e 0x1f4c031805d0fa6) (w 0x1f3c019869b00ba 0x124401a87d68073 0x7241fc806b0106 0x1f1c07880330746)) (q (w 0x109c01c8aa301a6 0x1f3c02784210836 0x13c414f87d6806b 0x1f1c1cb87b3006a) (w 0x106c21380391546 0xd63e7804f0842 0x1f1c1cb87b3053d 0x43c4b6405d8072))) (q (q (w 0x18e087868880c3 0x43a027c019009d 0x15ac0fa40a59a8a 0x5de6c28bd881a7) (w 0x2a2a0bdc1711611 0x330c32a418589e6 0x6263d6810e830f 0x216a0d3c8d3021d)) (q (w 0x1e404e41b78016 0x7d635384b08393 0x2c4a0fdc6051bc9 0x2ac08742058026) (w 0x846302879e8157 0xf2115c3990f91 0xc9425f403d8732 0x8de2fc840c8463)))))) (q (q (q (q (q (w 0x30a01bc6d7006d 0x16ac41040c3878e 0xa16150802084cb 0x820d2c1a50041) (w 0xaac01041a38346 0xa3617980208517 0x8214ac2970041 0x1f401040838106)) (q (w 0x6a60d4802080fb 0x820e9c1d30041 0x20401041d583aa 0x83610680208103) (w 0x762010c20f0041 0x77417c41d983ba 0x83e075842483bb 0x359a14bc1091479))) (q (q (w 0x1f5c2b583a3020e 0x10842138aa300ba 0x1f3c027841b0072 0x1f343e8834d0256) (w 0x1743eb80930f0a 0x2a8c01a83970f66 0x13c20d8421084e 0x1f4201ac0390f9e)) (q (w 0x36fc5c84039939a 0x17b413e81d880bb 0xe9c095c6a90be6 0x92c0fd42998746) (w 0x23dc13782a18d92 0xb8c5758bbb0a46 0x1ab42a580d3127a 0x23dc57582a08547)))) (q (q (q (w 0x9bc3a58d9f0a46 0x24f41718bbb0f9a 0x1084213841b0a22 0x2fa150c0350d5a) (w 0x8442e28d710cf2 0x153c364824b0c2a 0x16cc29188f71bb6 0x13c471242a98d5a)) (q (w 0xa8c15482a08557 0xd41d38397038a 0x367c14c87d50b66 0x109c01983a30556) (w 0x2c3e3841b0842 0xa8e30a8e3e8543 0x71435082ef0b8a 0x15f4275810718aa))) (q (q (w 0x148c15087d10d4e 0x2c3e382ab1b3e 0xcc1d382990faa 0x109c20d83a50746) (w 0x172a14cc0350842 0x28ec150c6a1032e 0xaa601a83a70066 0x185401981bb0541)) (q (w 0xe9c15487c713a6 0x6ee01a84270842 0x6ec3eb805d1be5 0xcc1d382990542) (w 0x2c3e3405d806a 0x1f5214cc2a90377 0x17414c85fd0256 0x297202ec3a3074e))))) (q (q (q (q (w 0x19e4573412b975e 0xcc5bf87c70256 0x4ae01a83a50746 0x2e61d183a50171) (w 0x43459b88450169 0x2e435381270fa2 0x11d423b87ad0a96 0x20c277801d0f8e)) (q (w 0x11cc1fe83f900d6 0x1f041cb87b30b22 0xaac6cf803500ba 0xe8c20d8421084e) (w 0x20c61d405d8066 0x1ac239812a8107 0x1f1c27783ff07f2 0x740b5805d0a46))) (q (q (w 0xcc1558d9f0106 0x109c20d83a3006a 0x5b4307405d8842 0x1f5c01a852b072e) (w 0x2e62738e8e816b 0xe2095c27903b1 0x31c02e40399c66 0xe8c2f640c789a2)) (q (w 0x1f441d3863f1556 0xa66489803484f3 0x1f1a13cc6a504f1 0x3532154c01315e6) (w 0xaa6154806b0066 0xbc415d826b0415 0x1d2c71c420b85da 0x15602a826b8552)))) (q (q (q (w 0xa64146821900b9 0x31c3e0879d165e 0xcc3d983970542 0x1f5c29584d1074e) (w 0x114c14c803504d6 0x31c0058008818f 0x1a8c13587d709a2 0x1542c585910532)) (q (w 0x9ac3eb80350a56 0x25c2c540558f8e 0xd42958397012f 0x9ac3eb87cd02da) (w 0x2734527405580aa 0x279c20f40c79012 0x15210cc26518ae 0xe5c13587d7053e))) (q (q (w 0xe8c01c40558f66 0x17f40c186150faa 0x1a8415085cb0b8a 0x12d414c83a70066) (w 0x1f4c1e487d70a46 0x1f4201cc03500aa 0x1f543f9818384f2 0x1f5c01c87c10bf2)) (q (w 0x1543e984b50792 0x1244389800c8073 0x1f5c3e6854b09e6 0x4446ee8f55029a) (w 0x1543e980390f8e 0x17e43ea800d8306 0x52e115814a84f3 0xa64695802519dd)))))))) (q (q (q (q (q (q (w 0x33ba115c0550fa6 0x8ac4c28493007a 0x1d443a287710296 0xa643d983970f12) (w 0x8a42d5876f0072 0x343ea80c30d5a 0x1543e9803504f2 0x12842ab89248187)) (q (w 0x30e02a87d30186 0x141c1e28af70fad 0xcc25081111926 0xe43e380550fa6) (w 0x5ac1148acc8297 0x20c00e8af70fae 0x19d415e8c93078a 0x1f1c01987b30cde))) (q (q (w 0x343ea814b0072 0x1543e98111006a 0x2eac01e83048457 0x743eb816b11f2) (w 0xf141e3808315ee 0xa6401987b3072e 0x1e340a580390f8e 0x44411582ef0396)) (q (w 0xd413c800d0faa 0x8da00ec0550fa6 0x137422e8229136a 0x44400e8a690d82) (w 0x30c0a587b3072e 0xd413c800d0faa 0xbc2006c0550fa6 0x4146e4801d9eea)))) (q (q (q (w 0x10a2019c111038a 0xcc3ea863f0d4a 0x1543e9800d074e 0x1c2405a87cc8067) (w 0x1543e980330e0e 0x119c702820a8067 0x1f5201ec6ad069a 0xcc3e8809f19ca)) (q (w 0x2d600680550fa6 0x1f5402a82710fa5 0x3fe30b80fe8187 0x27140c88771171d) (w 0x3fc6c987510c32 0x30c6c5893d0ab2 0x27c05a835306a2 0x9e400680330fa2))) (q (q (w 0x1f4c01a87b3072e 0x363e0803900aa 0x3600680390375 0x4da019c28d003d) (w 0x1cc473140358516 0x124448e8beb12d2 0xd9426880b109e6 0x15645b88c30e26)) (q (w 0x3b409280250599 0xc8c15c8048816b 0x2364024c15f01d2 0x18fc58040c3912a) (w 0xf9c2724125997a 0xa341c6414b89d6 0xa1414a823a82d7 0x72e2918b148377))))) (q (q (q (q (w 0xe32105c56b1139 0x212114c38b0b36 0x234437422b8792 0x8de0eb886a811b) (w 0x5fe2ff832502fd 0x22ea13cc3450485 0x2e5a154c5ff1c66 0x2d443198673183a)) (q (w 0x40a11cc1c50472 0x221a081c3db03aa 0x26ac16e42ab994e 0x872156c6a30992) (w 0x230a10ec1c505ce 0x3ac40e042b99782 0x265c36641c1826e 0xbc016893e858b))) (q (q (w 0x136c22b84d88593 0x27ac72e8dd0859b 0x391445e42d78512 0x253216ec1bd038a) (w 0x3122171c34f0c6e 0x1bbc490893d1bd2 0xb9635685ab150a 0x231443581cf1179)) (q (w 0xb9e0058958839f 0xd6212ac07704a9 0xb7c0fa42ed8d4e 0xbce4618913102e) (w 0xbe6145835f02d5 0x56c7c08a230e35 0x1bf431e83910f86 0x116413782bd068a)))) (q (q (q (w 0x36a417782f10c66 0x2f0a137c1c511e6 0xd7c37c838f0d1a 0xbe413781070afa) (w 0x22f440b88811226 0x230c17986a703ae 0xfc440b8784857b 0x110420342f39186)) (q (w 0x189412c86d90d6a 0x2eca17fc69d0d72 0xfc42b98b3d197a 0x33c45d43058d72) (w 0x227c07b8e21032a 0x12c1828d9f11be 0x230c43582f307e2 0x3de06a886a819f))) (q (q (w 0x1ad45b2864705ed 0xbb402586a705fe 0x336066886685e7 0x2e9418985150a72) (w 0xc1661582f305da 0xc145b288df0199 0x12c5d283130a2a 0x33661582f305da)) (q (w 0x13e0078015009d 0x80a176cda91145 0x18fc08142038c7e 0xbce60b87868207) (w 0xbdc53381791cc5 0xc16058828b0c7e 0x2422185c00b1801 0x7144ff41d383a6)))))) (q (q (q (q (w 0x14fc29b8a98863f 0xcc604988668643 0xdc19ace4d1945 0xcee363804f032e) (w 0xd0631182850cd1 0xa9a1a7c1970b91 0x276c20a42a78cf2 0x41c47d8d8286bb)) (q (w 0xc7c17883c50c66 0xd862b481c5071e 0x6c00b80110019 0x10c453384810023) (w 0x5e31f85e90516 0x6e2b486a50249 0x4424686290cc9 0xa6200dc01b07ba))) (q (q (w 0x49600c800f002a 0xa66618856f0021 0x15c41bdc4f31919 0xe0e5da886686ff) (w 0x25a1c4cce710d5 0xbfc008409782ce 0x35543288b96871b 0xd3c034868b03ea)) (q (w 0x38fa034c57d0542 0xa1c13082eb07de 0x26643ac834b06e6 0x1704645859108a6) (w 0x2e1c5c98b9d0b16 0x269c05142618a46 0x28e0b388790a56 0x97612e80c50641)))) (q (q (q (w 0x22c143c3430021 0x54135434f8e0e 0x972135c019001e 0x97635385690e0e) (w 0x12f21c9cb471185 0x9ac532422d845a 0xe5e1898b74872b 0x13821ccc633172d)) (q (w 0x34dc12f439f8d1a 0x21c414f425f856a 0xe8e0018ce70743 0x55600181550245) (w 0x38aa1c4c3a30711 0x264c29682490b72 0x27c41188099059e 0x26606180f1064a))) (q (q (w 0x264061c04b0641 0xe242b48707199a 0x30c4e5894e8133 0x3c43838ccd0a2a) (w 0x2661c485690132 0x264118c0d510cd 0x62429180288133 0x28ec0584189821e)) (q (w 0x26604c8ce70166 0x1ca2059c0a310cd 0x26411842cf9716 0x33141a283428463) (w 0x3a9465186850a8a 0x2e9418989c10316 0xe2644f87011856 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139536614907363414),(1,67),(2,139649050722388),(3,9408708773485896532020),(4,1026874047126208553),(5,1876181),(6,9798992004),(8,14631420108),(9,15101255893),(11,9445881510652963987496),(13,5192928279894472848732961946075309),(14,9445881444673540898838),(15,9298122889585092427828),(16,792724804889280552),(20,309514329777766464941046857760),(24,8449491581454282096700),(25,9298122889581065306152),(26,869295894159228968),(27,76472712488368409553420340),(28,80273342496853),(29,604168542421333484611220045876),(30,4686036000757518966806),(31,604168542421333481862440976436),(32,7342691439533838475398),(33,139103322087612),(34,1071983720008499415),(35,127008962355252),(36,58278545989685),(37,140204712845519),(39,1335420),(40,4161183751),(41,127008962699303),(42,1135024766794563680),(43,1148548762098712766),(44,1144053408674095230),(45,126455515504777),(46,7932829615108083712040),(47,9335065932723656384674),(48,8322211907),(49,8322375767),(50,8523377665533124206727),(51,69827176079407),(52,77077470577600051758399528),(54,144294180267732053650733324581469654499332),(60,16980287575),(61,139103522553943),(62,9195020328),(63,2150190453584585924434242635489284),(64,9195003944),(65,108864805675048),(66,117661972291668),(67,3910988990995329368068),(69,140202833731774),(70,8302003224200056979520),(71,1013427578131193942),(72,1148544913472413846),(73,16980385985),(74,8412170214506005962793),(75,563003285909815361),(76,9408794346271694823464),(77,1751958533525987372),(78,139102449033303),(79,69825901289513),(80,67076786659347),(81,7822284247107292004417),(82,712789),(83,4612122903879489126432),(85,6107619413),(86,1139531666433941652),(87,130857387729111),(88,138552828133500),(89,954868682508214356),(90,29140413759493),(91,2576175536713659888931101622157374),(92,468430992672464943),(93,954832948380205121),(94,110016271425549869557055508),(95,74357129228999522687541286),(96,623995532539951399431013286036),(97,1148557008301695191),(98,1148557009711014095),(99,20771378196849113179449797110888235074),(100,47830500802579),(101,35738289020960),(102,77380661434350473288368192),(103,77380661303725737022062633),(104,1148541614534819985),(105,122609976574048),(106,532533),(107,12396648917279309037584),(112,4612140935321771057205),(119,140202094542912),(121,213859440975876),(123,123158187999285),(124,1013416031379800116),(125,117107988783156),(126,117107988668468),(127,69827377799245),(128,9408852908468806017232),(129,140203235794984),(130,60480052568105),(135,8322211925),(137,1787976885251268612),(138,47832111587335),(141,38387305950939093246844969),(144,38387305779774817938227237),(146,1335349),(149,105014568730665),(150,1148541614467727558),(152,2576175536713659902441901108248638),(153,5111771402567208063650114160459923),(155,828759099466383400),(158,572025873629356040),(161,1787965338097451012),(162,69822545518599),(164,572014334193319983),(165,9076798001593970106518),(166,1040401339219894294),(167,1139527266909978676),(169,138552692973661),(170,218256615145492),(171,69825900986415),(177,32039928803547739469381652),(178,999917878962077843),(180,1139534415145902166),(181,77378373754336014173110312),(183,170161456337587983386382511922958882422828),(187,139103590424764),(188,140754602811568),(189,12953198727),(190,1153060607593242676),(191,65289853135170858824146985),(192,4685941425714160254998),(193,1040411787265081470),(194,1153045213960839328),(195,9408979023550479794228),(196,29319661241965839521382432),(199,1071982619355881648),(203,125905154768936),(204,102266460979345),(206,56080931921960),(207,604171565252566992884712636468),(208,10773348927599370608644),(209,95118829191208),(210,95118829854760),(211,67076048461901),(212,90718635196456),(213,1771072099552969424901),(214,1144053407936053374),(215,38085074315868360040349718),(216,1135023660840157237),(217,1148544913673740498),(218,9335079439674045702185),(219,1148557008569647156),(220,53332153114692),(221,102266460979240),(224,8486331026406911295528),(227,869295894293446696),(228,16979583063),(229,4612172460519162650677),(230,1148544913002586305),(231,8265109688217842221120),(232,4686035996358533046294),(233,1108012517094187048),(234,127004801294376),(235,1148544913606451296),(236,95668719894569),(237,126455515504774),(238,12886417449),(239,4058770141607484596265),(242,140203235270695),(244,7969952820926124441736),(247,140203236507735),(250,1153061706769203362),(252,468400752277233669),(253,4021840609816753848364),(254,140203236540631),(255,12818227222),(256,32040260898990309553471508),(257,1153061709319823575),(258,1139534415212888240),(259,76472749417889753648914594),(260,314473645979548504753575411756),(261,1013432525932642388),(262,828759099600830504),(263,58280895062101),(264,32946918338680239438708780),(265,77077323003656259718774825),(266,1013427578130792464),(268,20771297059784267152077864721134534660),(270,65289926931155452428795945),(271,94294533977181262300711623239246915224621961246457860),(274,11207893011),(275,38085074315869460088864812),(276,68010084109550075327742128),(277,1013427578130653271),(278,382843355278876692),(279,68726725238869),(280,1148534466097356840),(281,490947339595644932),(282,1008923970584100949),(283,1148544913605656640),(284,631424986090592554350415495209),(285,102266259734690),(287,468429893160804397),(289,1148555359436914878),(290,7933054820930525577300),(296,314474552821442132317919584288),(297,9445872477611964604468),(298,5704589329),(299,1099005318040682629),(300,9445881522748867059900),(301,468401852191678500),(302,9408979022453115904162),(303,563000536660877332),(304,4612136431722143686688),(306,56631627087879),(308,68912682891703782849822761),(309,15101255843),(311,2854842514303854960303393361227773008438173718),(312,127002116743255),(314,29140413915141),(316,1148555359436914751),(319,77078356160941475810156706),(322,11879686184),(323,9445881518898026217662),(325,12953460776),(326,106115287646248),(329,32038969451239472898416646),(330,11879702568),(331,3557031955),(332,77379554494590914934702240),(333,468430990793490473),(334,129756332163183),(335,58280626528322),(336,1031448572635545640),(337,130300517253171),(339,1153061708783010014),(340,77077544405109838929723433),(341,604181238061297200777393250357),(342,4381527900320891116878976013778996),(344,1823994134512320516),(345,9002839860471583375411),(348,123153624596567),(350,5192928284125454917917385981493344),(351,12550823988),(352,12013690932),(353,74357940935334443680751763),(354,42374132388109497791028127430919897148),(355,9408979022453518377122),(356,4630945797),(358,47834259382294),(359,1338799984181665028756208254763012),(360,101554380970547025157554192),(361,1148557009174118615),(362,9002857885867223318580),(363,14905446628855235551270),(364,846777896022474804),(365,9002839868169239298100),(366,9408870925058284265511),(367,106115557072948),(368,9002857882567748780084),(369,572025879065534511),(370,172884213733463819398723349341585698930732),(371,1035951073892573280),(374,69521056542781569648369686),(377,77078319199895483877146748),(378,12886417461),(379,1153061708313092311),(380,9445881489759758876712),(381,8389402677),(383,77380661434359818466115636),(384,130857387614374),(385,69827377766487),(386,633902378433314594582961291304),(387,1148556456263917743),(388,9002984002601856114836),(389,1135033564229763177),(390,9408839394919600980130),(391,32038969482761920705634310),(394,2150098845719558045365482201071620),(399,495453140528119849),(400,1139534415615680718),(406,32038969464754120205459460),(407,309517049491786097645614063637),(408,1139534415010627648),(410,1153060608197230756),(411,1099004218328096973),(412,139100906020916),(413,633901773121809521683376537640),(414,139101174472756),(415,139102986444973),(416,1153047412648288296),(417,1153061708849963198),(420,2576128489248662484062457617760260),(423,1148553160010858686),(428,9408979023550479835298),(430,633902378396452642079301312674),(432,633902377437118297628939370537),(433,127008694264004),(436,262463237744544753136515039236),(440,31435871794158843229233184),(443,56629010014249),(444,1153061707440644256),(445,1153045214564884640),(446,56628070391816),(447,1153061707440627872),(448,1139536612759453748),(449,963886881375584320),(450,69825498636353),(451,1144038014773264510),(452,631425893043252274123229372469),(454,633902378470275640024198561844),(455,77380661294670157846200361),(457,9408848402118855327840),(458,1148541614467588280),(459,1148541612991053885),(460,9408965499558934593647),(461,69826102698049),(462,262468981064588178354757353476),(463,9261373532570816012486),(464,864744460473876544),(466,950348591616016516),(471,1459212463857246212),(472,1459221259950268420),(478,123709421158563),(480,1035951623716372582),(484,15100207189),(485,6912925703),(487,1468229558850871302),(500,77380587633839737316589620),(504,139103255052384),(506,97315302416444),(516,37782621621646203585658884),(526,17614360282423148789742580150055354372),(536,1148544912532709552),(538,8412688191693260423366),(541,110016861820443816769265708),(543,1035953271506542656),(548,127008694296791),(552,77380034168461628520775712),(559,53332152754193),(560,125908847091925),(561,1139534415682797773),(562,869298643609600052),(563,69827176546369),(572,139103523487844),(578,10134233141),(579,134155788370125),(594,14966300769),(598,9408974510600371904551),(602,6980034645),(605,990910679572701236),(614,1139533865390080096),(619,752682354924100121503320932357),(623,9408979005958091751510),(625,999917878962077846),(627,7449518127),(634,59380540940356),(637,9408870919567168946237),(638,2150173131189781296628164591108116),(639,4685941425713019625513),(643,53332421566486),(646,68723839295520),(647,12684009508),(648,69827377741889),(651,9335065932723589333078),(653,14942254549158349291524),(656,16980123837),(673,53330676531248),(686,12913288357932669026375),(687,866596112242166784197556568142),(690,8523395679381877866535),(714,69823657405496341939363893),(726,9408947485158948569250),(728,15436906723),(730,2150150839201171137847782577160196),(731,16979255381),(734,1013429777422925957),(736,563003285440143392),(737,140751247114413),(740,129757741613220),(743,172881056695185275556332245608118544809988),(746,4021845122214286106644),(750,98531513050719486512644174),(752,8523726907),(755,981902929958592674),(756,140203236532443),(757,56629009915926),(760,1148544912331382946),(762,563007134804648013),(763,5839167558),(765,463926289976598566),(768,8781713155606768705588),(776,1153061707439792191),(796,9408978994413287260212),(797,32038969482772916761436166),(806,68723839180817),(813,139103724937380),(816,963875881762865213),(831,1148541614937571541),(832,1153060608666992819),(846,16980549684),(848,16443547700),(849,16443416628),(858,1139514621251829812),(859,140752589611201),(871,55531511914501),(879,252566065176379990021716885508),(880,1153061709118496993),(893,1153061708313116862),(897,68723839246356),(898,1022420481855488052),(907,1751936540138848260),(909,1769950938648330244),(911,1026944425064693846),(912,1751958533056086060),(913,1823994134176776196),(916,19948751844240868136501252),(917,123154966773793),(918,3911101603527679868948),(922,68725986828336),(924,140751448440941),(926,1108007568621101203),(929,14631444613),(931,3350821),(932,563009333223538710),(933,15101255873),(934,252559716987521837668862312452),(935,1769972931565568044),(937,1783483730447679532),(939,1819512527466643500),(943,1108005919353659542),(944,1004420927289540672),(946,3187007),(951,4686036001857030864941),(953,3219781),(954,1153027620231151761),(956,134698496589876),(957,2679109),(958,140204712501300),(959,3252551),(960,3285319),(961,3318087),(962,1148557007630123060),(965,14610298737421724516418),(966,57181517570055),(968,68725181653069),(971,56631627472937),(973,3318097),(974,563007134804615245),(979,572024229395554336),(980,3318111),(982,563003286044188704),(984,134155922612429),(988,118211795263540),(994,3557031941),(1004,56631627399206),(1005,477417848747401238),(1009,1153060608197230779),(1014,127008492937429),(1016,127008962781399),(1022,139103322087600),(1023,66498779337645338905329716),(1026,15101255815),(1027,563003285440168001),(1030,140204712976574),(1034,7859209280796557885492),(1041,140200686092433),(1042,563009333559468052),(1043,4058752127208035762239),(1046,8523395679932774629508),(1055,9408979010358152020020),(1066,9408979012007419461684),(1067,1148557008703864884),(1068,125909249073204),(1070,8389402718),(1074,59380540940324),(1085,139103723774005),(1087,1031448024222597253),(1089,477429393686798377),(1094,1026879545892315177),(1095,5838544903),(1097,4026966036),(1099,68726255427661),(1114,959370087072161844),(1120,262474118076930293647676858374),(1125,14905541226988472623148),(1133,9335151500565344010402),(1135,140204712829133),(1138,46732801212438),(1140,563009333223923780),(1141,436884901204434981),(1142,7181320245),(1143,5704745013),(1145,56629546786838),(1147,563017030140862524),(1148,5838733332),(1153,2751627271),(1154,4161183766),(1155,436884902009708561),(1158,69827377725500),(1161,1024053),(1162,69823350874134),(1163,126456656355462),(1166,1134995625105686592),(1167,106115691282594),(1169,58830784634918),(1171,127008962699471),(1173,572025876515348512),(1176,9445881510652762488994),(1183,3557064724),(1184,77380624464301681490378945),(1186,968383332164452484),(1188,6510256196),(1190,69827377872958),(1192,69825297104934),(1193,122060287959175),(1196,1035953273654026336),(1198,1153061706232332450),(1200,6308946005),(1210,9445746396616225120463),(1211,1148556458747240655),(1213,122602056712224),(1214,1153061708313141438),(1216,125908511531156),(1217,69823350833184),(1218,468430992873914404),(1222,139104194699489),(1223,74357940935342691024519315),(1231,1071980420332527792),(1232,1139536064413335652),(1233,140752992198832),(1235,954868682508107837),(1238,69823350849574),(1241,1639370194458026028),(1244,9445881522749001547998),(1248,4026966052),(1249,563017027993190445),(1252,4161183782),(1254,69827377856604),(1255,69823350874150),(1256,54431530385428),(1258,936844940499099784),(1259,9445804942310728138925),(1262,1013427578131185728),(1263,1148555905367113890),(1266,73752924623181822760534108),(1267,1787965337157812228),(1268,414377898519330836),(1269,14905446628855839596585),(1270,22542136033297),(1271,74357940935341591244529842),(1274,10133700628),(1277,9445872500154771898583),(1278,5704687652),(1281,563009333223923732),(1285,68725651431484),(1286,563000536661000252),(1288,68725651152941),(1290,53332622876704),(1293,1148553160883396798),(1297,2751725575),(1298,1139528366354497600),(1301,14462814863972964352041),(1302,12818104342),(1304,3557081110),(1305,554003234286264358),(1309,8389304373),(1312,47833453936662),(1313,1148553160883421371),(1314,141295700901952),(1315,53332153114644),(1318,17593729712135),(1319,311992929939422362203222278210),(1322,8265010628267090452500),(1323,9445746397715198877729),(1327,17114456257),(1328,8389140528),(1331,140753461944496),(1334,35737282281494),(1335,68725181661204),(1342,495453140528439334),(1344,68727664713788),(1345,69827377668156),(1347,69827377856572),(1352,9445746394417134698656),(1354,1139534415615606868),(1366,9408852906269715513494),(1368,2150190453584585924434242635448324),(1374,118761551667336),(1375,1071978770998018193),(1376,123709555245192),(1379,1153045214095073300),(1384,1148557008301646014),(1385,1040455223477338247),(1386,77380661402821425928437922),(1387,1135033556780195901),(1393,131400163369022),(1402,3911007016940120309782),(1407,126459138875433),(1409,218257487486980),(1410,495453140528414761),(1411,77380661402830224773333190),(1413,2751725573),(1414,55528894308372),(1419,968371786755506323),(1423,14647106643979600658450),(1427,119688342092277903713206338),(1429,140203236565127),(1430,507923),(1433,53332421550148),(1434,69825498669088),(1436,140204712845502),(1437,1153061709319692478),(1439,5839044670),(1440,8389402704),(1441,1153045214564884685),(1443,140204712845505),(1446,35737148137504),(1451,139103657705574),(1452,1153061705292308575),(1456,140203236540623),(1457,222655533981702),(1459,8523227183),(1461,69827377619015),(1462,1004420928631717972),(1469,1108007568553975958),(1471,563003285440167968),(1472,16912310332),(1473,38085074315869460290191404),(1474,562979093835259945),(1475,8389484636),(1477,35738154803217),(1478,8523287566048020906046),(1481,68725651284027),(1482,8389361723),(1487,32038969482773466383122454),(1490,140204712960220),(1491,77379960255384546129690686),(1495,9999482888),(1499,127008023158934),(1511,32039854998555396720312336),(1514,8389304402),(1523,1148557008100319422),(1527,68723839246372),(1529,477438192128532521),(1530,56631627259945),(1534,55528894382085),(1536,1135033565236396137),(1538,1148556459484610662),(1539,46731995906053),(1542,140203236532400),(1545,69826370871318),(1546,172884213794315999365151244915174143377454),(1547,1135029716073300092),(1553,468429892825489444),(1557,140204712960188),(1561,972895723387936791),(1562,1153060609606852828),(1566,8412710711890688999622),(1571,9076798002144061571207),(1573,468396903785209861),(1575,459414994304696340),(1578,56628405936150),(1579,3837386693622905561120),(1580,3689713644246086500356),(1588,1067410293204492356),(1595,1099008066954502308),(1601,5839044627),(1603,140753327890608),(1605,563000535318634528),(1609,5839142982),(1610,50583239294995),(1614,5704802357),(1617,139103590695076),(1620,6509740052),(1622,3557031958),(1623,6509994006),(1624,53330676203540),(1626,9335178535360133562461),(1628,1153061707239112879),(1629,57181517258799),(1630,1153061709118496990),(1631,563000536660934676),(1634,53330676531260),(1638,1153045214564942039),(1642,562985691710398496),(1643,139102651064525),(1645,4362510356),(1647,8744783630414852522182),(1650,127002116546622),(1651,5704785973),(1653,118761685901447),(1655,5838635016),(1658,57181517406249),(1659,17614360195767043513140630773060124676),(1663,14227628085),(1665,4362584124),(1667,8523849793),(1683,140203236311206),(1684,314468809833471633322033012780),(1686,262463237744553761983627837444),(1687,563003285440069692),(1690,563017029805056045),(1696,4362256404),(1700,140203236565207),(1706,140200551743650),(1707,9261373532570748764310),(1708,631423777755100336306609701014),(1710,2398355985748044619813),(1711,8389304385),(1712,1824004582758588422),(1719,5838782483),(1720,563017029335531597),(1721,722988418703555085364703068164),(1722,14315123789751604518916),(1723,6308945958),(1726,1148555359436914863),(1746,2535563672762512274618840083185730),(1748,495453140527947798),(1750,633901773675279406685503455420),(1753,119687567288493311217205314),(1758,5838979125),(1760,4362584112),(1762,563003285440184340),(1763,46732801130504),(1772,9445881521099197178046),(1777,68725584339012),(1779,3837377684775725506565),(1781,292768064666509353),(1784,252559716987521837668862337028),(1787,468412297619251205),(1794,563017030409134125),(1795,499956188252192790),(1800,3689691126247949647876),(1803,3689691127350883926025),(1804,477429394961874984),(1811,139103590686896),(1812,1139536614571647164),(1815,138546988802140),(1817,140203236565190),(1821,46732801286149),(1822,16912310364),(1823,68726725247027),(1825,1153061709118496958),(1826,140203236565158),(1832,747666814557536356),(1833,12027628455864977121286),(1834,1099008066954502340),(1837,2150175607069896720337864199553028),(1838,1819512527936544812),(1839,68726725189692),(1841,1135026966690889852),(1843,47834259169287),(1850,140754602934447),(1859,1144032512986611838),(1866,1076479072627450006),(1871,141302344679488),(1881,2535563671855448907461402672087084),(1882,38085074315869460290175015),(1886,633894217187840461862312919216),(1895,51682885386247),(1897,53329065574417),(1906,47831507533831),(1929,14831755346),(1931,1144040764491153513),(1940,47830903455763),(1947,9445602264933595472032),(1948,571992889958408224),(1954,127008962683044),(1956,1819512527936528430),(1964,69825095983126),(1965,69822545518633),(1972,1139531116745236676),(1974,6510272565),(1978,1153061699789250623),(1984,2147663877),(1989,1819512527936364576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753601 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52a059c0b31151 0xa8442c80390232 0x46634986950582 0xa7a0a5c003053d) (w 0x13c3c242a191a2 0x13c46c814a809f 0x378c0168408809f 0x322c2298a4f02c6)) (q (w 0x52e40387ad0b82 0xc25a86e502da 0x58e36385231c7a 0xa406f821915ad) (w 0x5b43d686cf0402 0x1b1c2918e3d02c6 0xfa014c003009e 0x1a408c83a90a62))) (q (q (w 0x1a9c0cb86a10afa 0x1cc581403f902e 0x1d6c09481230522 0x1d5c3a987211ac2) (w 0xdbc1ba8347047e 0x944c2404f8006 0x4a40918b03004e 0xc643ab87531ac2)) (q (w 0x315c132804f0652 0x22ec0af85ab0006 0x22f43c288c3007e 0x8c401488bf102e) (w 0x4641d4803a8053 0x1a9c0cb86a100d2 0x21c414f886a8077 0xa60018029009f)))) (q (q (q (w 0x1a643e88b3053d 0xa425a88ad096a 0xea4349819e8053 0x1ce35085c90b8e) (w 0x8c43c240df8c2a 0x27d4272411984d6 0x56c789849901d6 0x13c43838ccd06f2)) (q (w 0x58e01486a70ad2 0x145a0cfc6611cbd 0x1df42b8883f12ba 0xe0c3838d5f0162) (w 0x12d40148163077a 0x222414f40298462 0xec01f416391a2 0x148c0a5403f8afa))) (q (q (w 0xfc4ac88c902da 0xe201fc4d10dca 0xe600c800f002a 0x230c0a5c8d9053d) (w 0xa844ac42018006 0x80401f85b30bf2 0xa43c280390006 0xea01fc2310072)) (q (w 0xee01c86e50ec2 0x8662918a0b1b89 0x21ac43a803b087d 0xa41188785007e) (w 0xd040fa403b8072 0x1d7a01fc7070922 0x170c2a4834f02a2 0x33341bc81f5050a))))) (q (q (q (q (w 0x15a435380390e0e 0xee01d811909e2 0xc650683a90061 0x22ba08cc5310656) (w 0x5b413041518bf2 0x2d5c0db815084c3 0x22b20a8c0390b6e 0x16cc13088bf1c32)) (q (w 0x25a0dbc0030162 0xc0db895902a6 0xa411881510162 0x218c14f40978076) (w 0x25c43581b790e2 0x13ec2988030812f 0x22bc0a881970162 0x25c1e483c10bf2))) (q (q (w 0xa611880290076 0x22a443380a3113d 0xa4118880f0f0a 0xdbc1a282c48077) (w 0x228461e85f9078a 0x269c28a815b007e 0x1244383810106f2 0x22a401d856909e2)) (q (w 0x203c11886a70f0a 0xee01488a310ce 0x1ca472e8f491715 0x2d8c536812715ea) (w 0x57c6a080db01ce 0x229443381110796 0x228c01d889d10f2 0x15cc00840298052)))) (q (q (q (w 0xfe51d83928077 0xa7a04bc3c9011d 0x37a051c003170e 0x3db444e40df8626) (w 0x40648988a881cf 0x170c00841518662 0x5e41af81f50686 0xa414586a70e12)) (q (w 0x23b43964125824a 0x3c409280ef0936 0x98601483650006 0x98444f812501cd) (w 0x984014836502a2 0x49638482f881cf 0x32e453385770021 0x5e423283070c8e))) (q (q (w 0x203a0a8c33d0e12 0x54409240398072 0xe401480e70516 0x12bc03283a48053) (w 0xf5c0d98aad0b7a 0x80a032c4f10892 0x39e3728875148a 0x2640018b470295)) (q (w 0xfe04c803f1476 0xfc08780691159 0x734008403f9476 0x1a631f870905ee) (w 0xfc04b803900c9 0x4201fc0290132 0x12c38082ff05ee 0xc71e829e8133)))))) (q (q (q (q (q (w 0x28e29180a2824b 0x35f20a5c6a5160d 0x5e635281d30d16 0xa542a189df04f1) (w 0x18543318281050a 0x152c2298a4f045e 0x201c2c585c108e6 0x18fc00186e502da)) (q (w 0x28b20d9c5231c7a 0x15f40488057020e 0x18fc18081fd037a 0xcac0c440578052) (w 0x215c058418982ce 0xa402b803f0072 0x8ec1618182839b 0x1ec412b81d316c2))) (q (q (w 0x16bc02381970d42 0x40e08186a50dca 0xe40d980030311 0x6dc0e686c70052) (w 0x25842a581ee8307 0xa402b8183115a 0x18fc53380688307 0x2dfa034c28b0e12)) (q (w 0x10c40ad830508e6 0x1c240eb8007030e 0xe40c1828d0516 0x60e01f80290d4a) (w 0x31638380c50719 0x67a081c0390205 0x123432f86150792 0x40c4bb80110e0e)))) (q (q (q (w 0x17a403280c50162 0xa435280390c7e 0x25a062c183007e 0x60c062828d072a) (w 0x2d1c118403f807e 0x31601f889f0362 0x16143668d351d69 0x399c76781270cda)) (q (w 0x28c4133874d111e 0x36f445480ed01ba 0x227443d8c4f0222 0x174437282b5018a) (w 0x227c43c88a50052 0x3161188365007e 0xfc06280d50661 0x275a062c03f0202))) (q (q (w 0x290c498814b0376 0x17a431f86a50ae2 0x31442b40dd8e0e 0xd9405980390052) (w 0x2ca076c03f113e 0x374076410190ae 0x7ba076c0390052 0x56c239889f12f6)) (q (w 0x1c240038431002e 0x3b4433828d0516 0xa40628057113a 0x1be2003c03f0072) (w 0xd1408383c51aae 0x1a9c1bb8c55071e 0xa65a3886e802f 0x138c34683c50471))))) (q (q (q (q (w 0x325201fc6a709ca 0x78449f405781ca 0xc7435888f6818b 0x36a41a2839881cb) (w 0x1bea076c1c505e2 0x1a340964103982e 0x15a447980ed078a 0xfe2b4803f020e)) (q (w 0xfa076c2bf13dd 0x35ca01fc5fd09e2 0x312c079811f0e82 0x230c40688bc81e7) (w 0x52e26f80b0825b 0x17fc57f880d1199 0x352445d4183800e 0x61e2fe85ff117a))) (q (q (w 0x420c4c337031d 0x2ce446c41b1890e 0x12c17f803a8367 0xee353870117ce) (w 0xc1a281b3053d 0x6de21c81fa8367 0x3840e58d2f170a 0x35d2070c325056a)) (q (w 0x26cc36841cb8136 0x87a0e6c5231a5e 0x16ac3ec85fb1bce 0x80e0e281050f2e) (w 0x1fa0d9c7350365 0xc15a8c55031a 0x7cc012834b068e 0x1fe1be85fd038a)))) (q (q (q (w 0xd1c3a78a2b0395 0x9403f88eb0696 0x17f41be81c503e6 0x1b94087814b1166) (w 0x1cd40d98007068a 0x291459d820080ff 0xd1408780ef0dca 0x97a0d9c07f031b)) (q (w 0x8ca100c52301e2 0x32fc69786d103f2 0x2f4412421f8a46 0x1bc06b40bd8a46) (w 0x38c09d87170b82 0x1d1c3cd87bf017a 0x7dc0d087410e8a 0x38f40018eb503e6))) (q (q (w 0x1be10f86c70a46 0x7de6fb81f90979 0x1ac42dc825b044d 0x1b3469786d10cde) (w 0x7e629186c71c7a 0x87e29185d51049 0x31c52785b91665 0x4ec50a859108a6)) (q (w 0x7e475a81f3043e 0x38f4001806f0bea 0x148c0fb82010d8e 0x1d9c071871a80df) (w 0x9240f981c306aa 0x7dc0018cbf0da2 0x31e10b821b0a46 0xec420287910abd))))))) (q (q (q (q (q (q (w 0x1bc19980c68387 0x1b44016823280df 0x31e29182191a5e 0x50409d80a905a1) (w 0x1d1c3cd87bf017a 0x148c0f681a10e8a 0x8cc25e40a98bfe 0x38fa0a0c523104a)) (q (w 0xe7417784b70466 0x2a40f88141023e 0x38f475a822704da 0xbf410086c70a46) (w 0x2a603785ff018e 0x1c843db80f50179 0xbc01381f0817b 0x12f401181aa804f))) (q (q (w 0x2a405e81bf004e 0x148c71e80c705fa 0x8e03785ff0d8e 0xec43b8876506a9) (w 0x1b9469786d10872 0x9e00385ff0a46 0x1db43b987a90385 0x8bc47483550ece)) (q (w 0x148c37280270496 0x86c00385ff09a2 0xb46974027842e 0xb447440a98432) (w 0x9c054824b104a 0x1b94268806f0046 0x6cc291807f000e 0x384409d85c08047)))) (q (q (q (w 0x8cc6b78e3f022a 0x38f437280c71d6a 0x12d42ff86c70a46 0x1c52381b9005a) (w 0xf3c3378114804f 0xec416684db034e 0x1da43b987810226 0x85c1aa87670ed6)) (q (w 0x17fc01680270436 0x126c52381b90bfa 0x6cc01180ef096a 0x1c00186e500fe) (w 0x22ec1ac8c2a8047 0xec5f986a701ee 0x43c461812d115a 0x1be45f80070072))) (q (q (w 0x90c3198b051179 0x1fe355866b0dfe 0x1b34365852d03f5 0x15f403f8a808153) (w 0xd14011806f0d4e 0x1bc456832b000e 0x22b40c383450046 0x157205ec023000e)) (q (w 0x2f44b085f70156 0x22fc3728e5d0f52 0xb740f940ab8046 0x381436588bb0492) (w 0x22b4353857d00fe 0x1bc1948007096a 0xf142fb88ac817b 0x22f445d82a91a92))))) (q (q (q (q (w 0x3d600385fd0bfe 0x3de37287090579 0x3dc43580bd0155 0x1b1c07a84b5115a) (w 0x8e1a2802300de 0x2ae1ba8a570d99 0x18fc721835d1819 0x235205ec4910e0e)) (q (w 0xcac0554113807e 0x1afc0088113091a 0x1bec37c863f0d56 0x1c1c3538ad10ad2) (w 0x2c2055c0070116 0x33dc00081cb0e06 0x13433988af004a 0xe3c2ef810503e6))) (q (q (w 0x18fc1e0837d038a 0x22cc2b8897d0c66 0xc38383450156 0x44c003404d800e) (w 0xfc24388c68157 0x18fc345867b000e 0x1be435f80110df6 0x3bc2b486a70116)) (q (w 0xe5a08ac7070792 0x14c443786cd054a 0xe456a8007020a 0x1bec31f86330d56) (w 0x3bc2b486a70df2 0x45608a87070792 0x15a437d863f0156 0xf2402680ef15a2)))) (q (q (q (w 0x1361a280230e0e 0x19ec34586bf0361 0x15a403286f915fe 0x1c1c00380390d4e) (w 0x2f41e040ab8116 0x1c01c85fd0156 0x1a9c2b48ad48157 0x67c05840bd8e0e)) (q (w 0x22bc0f980010492 0x18cc1e08105038a 0x25c2b8897d1262 0x2ac026823d017a) (w 0xd1401183c90e0e 0x3704011c0070072 0x8c2a1806e809b 0xf140838d58812f))) (q (q (w 0xc7c14d82f10c66 0x25a05ec6a7038a 0x25e011836d0656 0x2f9c05e8c050df5) (w 0x1b94522857d020b 0x15c1b4411f800e 0x38f400189c901ca 0x22096c6c70a46)) (q (w 0x19ec34586bf0362 0x1c2437d86f90c8a 0x4ee353800710de 0x21c083812d0122) (w 0x73c2918e3d03ee 0x1c25a86e5017a 0x8c04b811f0d8e 0x8c2a140978afa)))))) (q (q (q (q (q (w 0x3914595812a817b 0x33c38088c28257 0xdb41b2832b019f 0x2f605e8023000e) (w 0x1c1bb802911a9 0x26e417980e68053 0x291435380290c7e 0xd7c43a40298dca)) (q (w 0x1c01c8009019a 0x12d401486e5148a 0x16e470b40298afa 0x19bc71f8d71096e) (w 0x7cc05f8a6f01c6 0xdf40e2829b05d6 0xd7c43740bf8a46 0x1a9c05f8091019b))) (q (q (w 0x41c00380230052 0x2441af87608123 0x148c71e81f7010e 0x8c37280290d8e) (w 0x21e05e8007012e 0xaf4048c3770c71 0x21c43581cf0e12 0xe43728097017a)) (q (w 0x22b2043c023000e 0x8c04380ef0a86 0xc9c1b64087896a 0x47a04bc0870046) (w 0xa625a80ef0052 0x1b2205fc2b51709 0x4ea071c6cd0496 0x15f4073c0ef0486)))) (q (q (q (w 0xbac0e28d5501de 0x2fc071866f0d56 0x8c01c80290a46 0x12d404b8087047a) (w 0xddc01d4087800e 0x73c38482bd06be 0x25c077808710d6 0x8c00380390dca)) (q (w 0x30c666403b896a 0x412043c5690e0e 0x12d40778569022a 0x11204bc707000e) (w 0xd8404b80cd0c7e 0x3bc2b48023000e 0xec38384b5009a 0x1166a481828077))) (q (q (w 0x13671f8d7103f5 0xec07a85fd0541 0x2c204bc0070006 0xf5c33e832f058e) (w 0x17bc4e0893f10da 0x78c7228e511a4e 0xe437289c9037a 0xec2ff85fd0046)) (q (w 0x18fc35280bd000e 0x35240044105812e 0xbaa08fc00709a2 0x1a840de8e550546) (w 0x297c143413b9c8a 0x21b42f8870906be 0x6e429183a90276 0x41408f80ef021e))))) (q (q (q (q (w 0x3d405e80970d4a 0xec2ff80230072 0xdcc0664097800e 0x8c1e0837902b6) (w 0x2ac00387070bfa 0x22ba011c0970076 0x8c03280bd8256 0x17fc04b83c90156)) (q (w 0x8e00380390076 0x1edc0e6836b05a1 0x2e4c3ab87210f36 0x59c06b403b8a46) (w 0x2e4c44b89eb0f36 0x191c35a40978076 0x2ae3538c2b0132 0x1c8c6b081091961))) (q (q (w 0x236416b40d78006 0x288c60380d7095a 0xe467380ab02da 0x5a06bc0070046) (w 0x3c458641058afa 0x1c08288c70277 0x23240ef88d0820b 0x23320a0c6050c0e)) (q (w 0x41438088d517e6 0x41600380230282 0x12d400380d70012 0x152c1a28cb881af) (w 0x339c35a8235198a 0x12d401c8c2b0626 0x9a445741418e02 0x22c445980b10282)))) (q (q (q (w 0x1c1b280cf01ae 0x63401440d7896a 0xd1404840d781ae 0x22f4067806f1186) (w 0x1be003803901ae 0x4b413180e1044d 0x1b1c71e8e3b01ca 0x25a048c5231422)) (q (w 0x1b1c71e828f0506 0x13204bc5231422 0x13633786750576 0x1fa06bc8970405) (w 0xd1c1b380a90afa 0x21ac14486a7068a 0xaec759804c80ff 0xc7c14d82eb08b2))) (q (q (w 0x71445f800300fe 0x35c43582891976 0x22f445680f71976 0x1bc36380a3117e) (w 0x1c01186e5096a 0x30ac28780aa809b 0x1be08788d51162 0x284414782830075)) (q (w 0x17f40b1403b8a46 0x38fc175407f800e 0x6e4013802d0466 0x3d2013c0ef148e) (w 0x622016c04d00fe 0x286c12180110cf6 0x4ac493880d182e 0xa0400386e50b5e)))))))) (q (q (q (q (q (q (q (w 0xb431f86a50046 0x18941b58450809b 0xd142a580111bd6 0x203404c82d305ee) (w 0x1a9414087010096 0x254466407f8c7e 0x8c01c804d00fe 0x13600384b5005a)) (q (w 0x4ac4d0813b10ad 0xe4026814b0162 0x1c25a802d0ba2 0xd144068102809b) (w 0x134522802901de 0x12d4016863f0dca 0xa40eb80ce8053 0x63a014c02d000e))) (q (q (w 0x15cc2c4801108e6 0x28ec014404d8a96 0x39c35586c880ff 0x4ac300804d0c2a) (w 0x18fc2e88281124e 0x25c0778523005a 0x8c01486e50122 0x24400484b5000e)) (q (w 0x12d401180070dca 0x14c4014404d8052 0x1afc2b982428123 0x4ac30086210022) (w 0x1d2204ac63f124e 0x198c6f386151606 0x7f424a81bd0b52 0x2445c987530602)))) (q (q (q (w 0x1fac03f80951176 0x73c14782830512 0x13444088bf115a 0x1c37284b50052) (w 0x18fc2e880230502 0x2f40a54029805a 0x272408f404d8ba2 0x43c0268045068a)) (q (w 0xa40f385ff005a 0x2e0a022c0070046 0x9a026c9c904c6 0xec063804d023e) (w 0x1b1c2918e3d1422 0x17fc01686e5008a 0x1c011802903ce 0x1a72013c02901ea))) (q (q (w 0x30c12e8ba5020a 0x9c08980270072 0x8c1408c0d000e 0x1bc4634029804e) (w 0x17f42ff81eb00ca 0x1c01380390052 0xeac63440298046 0x30341e082030cd2)) (q (w 0x40da89a1092e 0xa445980b1042a 0xa04372828f0506 0x9c38383c90046) (w 0x24741c84029800e 0xd8400b834505be 0x1c1c2c080230502 0x15a40438875061a))))) (q (q (q (q (w 0xe41e4802901de 0x6a016c007004e 0x6e383863f0bd2 0x6c46a85fd0059) (w 0x15a40438875061a 0x1c01c802901de 0x9c1e480230502 0xb63118c868053)) (q (w 0x45201dcd5f0051 0xa43838361068a 0x9c1e4803b01de 0x33408a4045800e) (w 0x9c01d8029008a 0x8c1408c0c8053 0xb41864045804e 0xa42fe8aff10de))) (q (q (w 0xec0778569008a 0xa0401383c90e0e 0x8e00380390046 0x2282013c9070fcd) (w 0x22940038bf30712 0x4d400840298046 0x257415f831104b2 0x1a741f486b51aaa)) (q (w 0x1c0473a80290efa 0x8c45180390d72 0x8c44f83650166 0xce40cc8026805b) (w 0x1a7412c86690626 0xe438086250052 0x1224011889f000e 0x15dc2bf80110166)))) (q (q (q (w 0x227c1b288a3005a 0x2db44dc40278046 0x18fc35286e50e02 0x1edc355843a8053) (w 0x35741a2809b0486 0x2fbc19280bf032a 0x229401488a90afa 0xa600380270046)) (q (w 0x20341a283231bd5 0x16d41128e44805b 0x2fc0ca81931142 0xb44548bef064a) (w 0x8c4528029113a 0xe40808007004e 0x9c011889f06ca 0x22c54a8ba4804f))) (q (q (w 0xddc5f983451142 0xa601188a5000e 0x1df442a895d1529 0x22a438380390052) (w 0x1b8445140298046 0x8c45486b90052 0x9a014c0270e0e 0xbc2016c007007e)) (q (w 0x22740888da90c22 0x1c1c01181c5005a 0x37aa016c007004e 0x93416a403b864a) (w 0xa9c00d81dd049e 0x15c465e868f0c7e 0x7bc44e401b8e0e 0x24c41a2803b0036)))))) (q (q (q (q (q (w 0x228c31f857112fa 0x8c01c8029005a 0x9c383800706ca 0xf141cf86f88037) (w 0x15a41b0838f068a 0x9e38380070d4e 0x286c0088489031d 0x1a9409581d904e6)) (q (w 0xf4c5958e450c7e 0x228c2ff88a11c66 0x8c003801b0bfa 0x1b945b680168037) (w 0x3b4c41187e6802f 0xb7c2d9826f01e6 0x1a9c12280170012 0x21e401c86e509a2))) (q (q (w 0x6c43385fd0e12 0xa600381c50046 0x4446bb8b591b51 0x17f40e28029113a) (w 0x6c43387091146 0xa6011889f000e 0xe452f85f10021 0x1c241af8dd90d7e)) (q (w 0xa431f801b10ce 0xa9411440298046 0x91410982df068a 0x1b94013801706c2) (w 0x17f400d88670e12 0x5e00380231146 0x4446bb801d05d9 0x1c240e28017113a)))) (q (q (q (w 0x1c43388a30bfa 0x1e011801b0052 0x18fc384835f12f9 0x6c4338029000e) (w 0x14e400840078046 0x237c025827f002f 0xcac053401b8d4e 0x860cb8020803b)) (q (w 0x6400780150019 0x560b3801c801f 0x6666a811d1209 0x7d46aa86570dfd) (w 0x7043a181a50d7e 0x25141dc80810806 0x311c270811705ea 0x129c35384ef16f6))) (q (q (w 0x1be200ec00f000e 0x41c2f386bf03fe 0x13bc5bd85c309c2 0x7414587090b5a) (w 0x3c00384a70d4e 0x6c06a8874803b 0x1a417d800f000e 0x2c0c5184023803a)) (q (w 0xd2c1a381bd0ea6 0x62c0158019041a 0x73c1928bef1126 0x8f401188bf1186) (w 0x290c17a81bb0476 0x174431f806902f2 0x6c35386e5003a 0x660078003000e))))) (q (q (q (q (w 0x1ffc160898f0181 0x13842d88945102a 0x7600587b9188e 0x6c25386a709de) (w 0x64003800f0d46 0x230a00cc0070fda 0x4c00c4023995e 0xbec0114019800e)) (q (w 0x6c3538b7b020e 0x21aa013c00f000e 0xb9c45d80f702fe 0x230c27787ed0016) (w 0x64003801b004e 0x1fb400e4019801e 0x1a8c25386a709de 0x6c003401d801e))) (q (q (w 0x64003801d001e 0x662be80070026 0x6e305860708cd 0x761a984e70de5) (w 0xd346f580510629 0x15d400840279eb6 0x27ec4ba80108053 0x1322015c70d08c6)) (q (w 0x3c11d402d8556 0xee007891e8073 0xfa201fc00f08c9 0x3c2f34045801e) (w 0x10600780408097 0x236a026c00f107d 0x3c4164051801e 0x1a600780f880cb)))) (q (q (q (w 0x17a037c00f0701 0x3c01b405f801e 0x1fe0078944806f 0x81a043c00f12b9) (w 0x3c0a84091801e 0x25e00781ba812b 0x37202ec00f00b9 0x12c102400f801e)) (q (w 0x13c438689fb0ffa 0x17e02f8c3c8133 0x4da04dc53b0021 0x3cda02dc20d00b6) (w 0x14619f80510076 0x42051c27b02b1 0x1f400640a788fe 0x1a2c65140818102))) (q (q (w 0x2c46740a9986a 0x2ce14f889c8157 0x235205ec0e90459 0x1e407740bf96ae) (w 0x24c43840c18032 0x181c46e88d908ce 0x24c43440c38c16 0x24540848026818f)) (q (w 0x33619888a8804f 0x22c2063c0c7116d 0x22e2067c8d70032 0x6445b40d781de) (w 0x6443440dd91c2 0x6446240e190ee 0x14f401540e5915a 0x6446e402b89da))))))) (q (q (q (q (q (q (w 0x289443a40e79166 0x714491811a81df 0x224c123893e81eb 0x5e2a0801681ef) (w 0x32bc5fe832d1125 0xb2a07cc2b501d2 0x32b2080c2b70636 0x22b2081c0e9149a)) (q (w 0x33444f40c7818e 0x6402c88c4820b 0x1ca202cc0dd018e 0x202089c1290f8a) (w 0x15ac2708401095e 0xf5c35484f10922 0x233c00c88ae822b 0x2fc00988a28237))) (q (q (w 0x1f1414b85ce823b 0x58407c81010206 0x51a08fc93f056a 0x2c9c09785290112) (w 0x5840aa81130e76 0xd4c0a286b3165a 0x47c1108067003a 0x15944e4406781d2)) (q (w 0xbc62c40898a96 0x40c4f4859100ae 0x58410785251292 0x1d2c45e402f81e2) (w 0x335c069410390de 0x20c3f541138fda 0x57405e83a906c6 0x22400e408387ae)))) (q (q (q (w 0x48c3a9810706a6 0x44c082808302aa 0x40c1eb80e90202 0x21d474f86b6803b) (w 0x19c063801d1186 0x13bc00b802c803b 0xb634d84a7176e 0xb4017c02f1155)) (q (w 0x6414580591346 0x35c52280dd01c2 0x2b200ec01d019e 0x48c2c580d90a2a) (w 0x2edc3f681070a96 0x76024801c805b 0x28c46e380b51be1 0x13ac45281070142))) (q (q (w 0x1264376854b0fda 0xad41eb86a90cee 0x182446888b301ce 0x7430582230c0e) (w 0x152c5c6401d8006 0xd344e78595037a 0x20e14f88aa80cf 0x3da00ec19d0039)) (q (w 0x7600e808981d2 0x24c09481611179 0x9c090886f03c2 0x33c074893f0326) (w 0x28600184d111a2 0xc15a8275004d 0x2edc2428112804f 0x7b432d888c816b))))) (q (q (q (q (w 0x58408481290b9e 0x9d40018101195e 0x62c4818b0d056a 0x62c32d4113927e) (w 0x44e0748112823f 0x47c43680931175 0x41407889fd161a 0x7405080b50226)) (q (w 0x2d41eb8066816b 0xb2033c01d0142 0x21dc02c808302c2 0x134400c80e70006) (w 0x28403380e70092 0x22400184d1003a 0x19e24580a6805b 0x2edc00981070045))) (q (q (w 0x48402988cc8047 0x22a407889fd161a 0x37446c88950046 0xb400e88d509a2) (w 0x22bc0c58f448047 0xb60748b0d127e 0x9c06380b310f6 0x21ec459887d003a)) (q (w 0x1a013c023017e 0x9c43d88b9005a 0x9e01180bf003a 0x44451880c519dd) (w 0x8c01388b701d2 0x24741bf401d803a 0x1f1469640238e16 0x40407b810d0212)))) (q (q (q (w 0xc0748caf02c2 0x3e2013c2b502ae 0x3c5c05585ab0172 0xb600185d1004e) (w 0x66c1d7877b0bb9 0x232443284f50bf2 0x104420586070c12 0x64005802d0c0a)) (q (w 0x72016c01d0966 0xba453e4053804e 0x56c46488e50bf2 0xd14189839102ee) (w 0x1bbc477870f0516 0x182c30388a510e2 0x14e016801d00a6 0x6402980e70105))) (q (q (w 0x9a016c02d19fe 0xb400e80d71166 0x1c0e481ac805b 0xb601684d100f2) (w 0x15ec74a8abf0fed 0x14e400b8ed30096 0x335c4c0846101b2 0x3d445c811b09de)) (q (w 0x31545fa8cf5020e 0xb406080790bfa 0x248c0174053803a 0x1c2fe81c501ea) (w 0x74016805319fe 0x18c459402d81aa 0x14e00381ac805f 0x3da4033872b1959)))))) (q (q (q (q (q (w 0x20402e83b907f6 0x254c2718107022e 0x335c27780d30122 0x15c558405d8026) (w 0x55405e813f0592 0x4043a988ef056a 0xad407b815701e2 0x174082805781e2)) (q (w 0x19c06188be80cf 0x1e406640678dca 0x20e1f880c70792 0x1740338c9d0209) (w 0x17f407a405d8106 0x38202ec00300ba 0x20c268805d00b2 0x3a400e802d19b6))) (q (q (w 0x7446c8026805b 0x3243944027805a 0x1e3409c815d004a 0x24fc44988f919de) (w 0x4c45b889501d2 0x962e8830b1186 0x13cc1bd81850531 0x174418580f480b3)) (q (w 0x744548025112a 0x15a012c02d004e 0x7401288d9112a 0x3db406e401d805a) (w 0x21d2012c02d003a 0x12446180070046 0x238446c8895004a 0xa200ec02d003a)))) (q (q (q (w 0x1c45540238af6 0x76489801c804b 0x192013c17500b1 0x1d2c433402d8b7a) (w 0x13c4105802c8093 0x15e009844907ae 0x267a02cc0130091 0x454434405d8516)) (q (w 0xf5c75e406590de 0x4429a867e80cf 0x25dc29a809a8113 0x21a2048c00b0cfe) (w 0x29444f409b811e 0x22e406887e88143 0x29e248801309e6 0x15ec67581650019))) (q (q (w 0x14e400b83b90096 0x129c27780ad0996 0xf5c016404b8d36 0xee4006402d8892) (w 0x13cc0408ac115a6 0x12e66b804a8157 0x10c3fe831307e9 0x12e429784fc8087)) (q (w 0x2ce1a6821c815b 0xe405ac01d01d9 0x65c38680a88173 0xce43f140a9803a) (w 0x7403440bd803a 0x2fe001801480d3 0x30616080fb05b5 0x33bc17780d90565))))) (q (q (q (q (w 0x4dc106806b037a 0x4440cb86a10516 0x1ca2061c01d051a 0x223c39187570c9a) (w 0x3e042868a6d01b6 0x3160af8d41024e 0x302046c08d10d1 0x82428840c1803a)) (q (w 0x31e3568f391256 0x35bc64182cd1ca5 0xc3bf89e70946 0x10cc10840c98222) (w 0x44409e8cee81a3 0x36a47ba8d7681ab 0x1ca06cc1c50bd6 0x1ce00e86a1196a))) (q (q (w 0x7401880df1399 0x28cc37382ea8063 0x6c14f40df8cde 0x3a646e829e81cf) (w 0x1c45588a50735 0x2e400840ed8016 0x2be05787b10c86 0x3b400380e701d1)) (q (w 0x54a05cc0030016 0xcf471440e78016 0x2c433851501ce 0x153c06840e7803a) (w 0x5843d3858b0b22 0x1ab448689cd0496 0x2c00388ab0b66 0x74005814e81a3)))) (q (q (q (w 0x22a407380d081d3 0x346005886701d2 0x39e00180b90a4a 0x39c092806f0741) (w 0x7400180b901a2 0x1a8438289e48173 0x7403740d1803a 0x254c675802880df)) (q (w 0x1a842438859001a 0xc4c0684029803a 0x39e00e82d481a3 0xb62074c01d05c1) (w 0x7407d40ed803a 0x3d600e80fc81e3 0x1a7207bc01d0581 0x7435140f9803a))) (q (q (w 0x3f600e86a081f7 0x94a01fc01d007d 0x743bc4101803a 0x42600e877c820b) (w 0x22022c01d0089 0x743dc4009803a 0x13600e804c8227 0x12ea08bc01d02f9)) (q (w 0x7445a411f803a 0x7e00e801e8243 0x53a023c01d008d 0x7401b4125803a) (w 0x4ae00e8196806f 0x6a2096c01d0519 0x740d1412f803a 0xce00e8032826b))))))))) (q (q (q (q (q (q (q (w 0x25209bc01d02d5 0x741564095803a 0x4ee00e833a8273 0x82079c01d01e5) (w 0x13c4059401d803a 0x1a4c07b80288043 0xaec0b7402989e2 0xb8c5b589c30cea)) (q (w 0x71427f834d135a 0x1ca09ec5fd0d5a 0x328c3458d030626 0xd3430f889f0256) (w 0x1ce0058007118a 0x115c33a80f30159 0x13fc4d6895105e2 0xd3403981c50bfa))) (q (q (w 0x231445f80030b66 0x2c05c889f000e 0x1cc037886a80e7 0x3694018406f8172) (w 0x1444233812b08ba 0x22fc00185b3027a 0x1bc46186ad113e 0x2c00388c509a2)) (q (w 0x34436640738172 0x227c095812d0a62 0x5240fd40ad8016 0x2e5425e86750872) (w 0x14c45ea89cd01c6 0x2b42fe86ad01d6 0x230c356807310d6 0x23142d984d100de)))) (q (q (q (w 0x2c05c889f000e 0x174c233886a80df 0x12d42fb80c30d5a 0x133445680b1013e) (w 0x227c00388c500de 0x2ba037c00b0172 0x249c02385af01fa 0x2e403788bd0d52)) (q (w 0x1bc05288ac80df 0x1be05c800b113e 0x2a454a84810275 0x1ce00588a90e1a) (w 0x2014040887f0019 0x245c05181da814b 0x138c560801d0082 0x41c035828101d2))) (q (q (w 0x48c09483730626 0x2014075815f1a06 0x13c42e880fd0ad6 0xd34039812b0052) (w 0xc842408036803b 0x4ac38680a9066a 0x134400e80dc8053 0x398a00ec06f0052)) (q (w 0x31dc01c8621016a 0x11c49386a903a6 0x3f400e88d50b5e 0x7603780290256) (w 0x253430381310061 0x2e4001800b0176 0x4ac2688031869a 0x13c40524037803a))))) (q (q (q (q (w 0x2c08c80248083 0x7600e80370256 0x389c08082770071 0xde38680bd131a) (w 0x77401087f111aa 0xdc06e402186ca 0xd940ee84d10042 0x4f40af80c68043)) (q (w 0x2ec4a686071386 0xd34001800b0b66 0x1bc00e80210d5a 0x11e6af80248073) (w 0x1bc00e80210016 0x274000401d8072 0x60058007070e 0xc4095815f04a1))) (q (q (w 0x270c30380850792 0x4058894d0d5a 0x2c0038387069a 0x832000c01d00de) (w 0xa2c02e805b04fa 0x1a144f2401d825a 0x3f4020873d0a62 0x2c43384f10256)) (q (w 0x1ab42b5802910ea 0x124400e887501c2 0xa409584d10fe2 0x860968068803b) (w 0x181c05b402990ce 0x400e4031929a 0x30cc14d401d80de 0x71406f86f105e2)))) (q (q (q (w 0x21d40ee80368073 0x2b1c4a040378e96 0x14c44e680eb0c2a 0x6da020c4910e26) (w 0x14c450184bd01c6 0xd441a9804901d6 0x2c2d985fd0072 0x1fc408186ad09e2)) (q (w 0xe43a580e08073 0x403780b9006e 0x26a00ec01d09a2 0x2c00383870456) (w 0x60378001003a 0x22e2005c09d0161 0xf24462401d800e 0x14c0584037800e))) (q (q (w 0x13bc4a9800c8073 0x3c401180498226 0x135a011c04b19ae 0x434581875b0c76) (w 0xc5c5cf87530e42 0xdbc5b3801b0482 0xc025c34d1306 0x14e000816d0012)) (q (w 0x197a02dc02310cd 0x185c694894d0c66 0x38c4e684730c2a 0x1e9c2958b351682) (w 0x16c38a88750d5a 0x4372886d10e2 0xc029886902c2 0x227c01188c280a7)))))) (q (q (q (q (q (w 0x57c1a6836f0656 0x14e02988ad10d6 0xc025c15f0095 0x288c3918f8a80b7) (w 0x16c02ec15f180e 0xd34596800300df 0xc02780530036 0x4b40e3401b80a6)) (q (w 0xa2c3878136809f 0x4bc07640538a42 0x4423981e880e7 0x152c2bd85750b1e) (w 0x44c040807f0092 0x4cc58b404989de 0x12403fc0f701e2 0x129c277802302c2))) (q (q (w 0x3407a80728093 0x126082804880e7 0x6c02481251151 0x26e25289528093) (w 0x26c03fc07f0019 0x3ec363811309de 0xa74377409b894e 0x11cc21986151a52)) (q (w 0x273407187a7166a 0xa2c29581611682 0x1ab404d88a510f2 0x34a024c01b0092) (w 0x13bc03e8953157a 0x27607881388137 0x13bc04d800d01ee 0x1ca006c4a70226)))) (q (q (q (w 0x1ab400640738242 0x12444f80231186 0x24006c01b025a 0x2ebc18440498002) (w 0x1fac069807702ba 0x129c07d817b12a6 0x13bc011807f09de 0x227c25380fb0226)) (q (w 0x3600680490036 0x12603e81d5009d 0xc0a98e2f053d 0x170c6d640778966) (w 0x1c3c029803b0c4e 0x1dc29080f90516 0x1de00684b30036 0x4d4313868101cd))) (q (q (w 0x4b438780530076 0x50a029c52101f2 0xd4c1c5875302b6 0x12741458031068a) (w 0x2e5418983330d9e 0x3ac541853117aa 0x220445d88c3112e 0x340968077117e)) (q (w 0x6c02980010036 0x1de00080088063 0x1c8c2dc825b0ead 0xccc36786c90cea) (w 0x2e544818c95097a 0x3ac541853117aa 0x2204461807d8d5a 0x1dc45d85ff117e))))) (q (q (q (q (w 0x11045d3407f8002 0x11431386ab1b5a 0xd6c01d835700a2 0xabc3ba8a55068a) (w 0x148407c84b30e1e 0xee12a87eb01d6 0x1161d689d11bcd 0x6c03b803b00fd)) (q (w 0x2b8a006c00d0062 0x185430b86631a52 0x11cc36480e30516 0x2d0429587a7166a) (w 0x21f445b86ad02c2 0x22bc45680091166 0x14c000801b001a 0x6c00688ad0012))) (q (q (w 0xe14077400d8002 0x34181810f09a2 0xc603c88748037 0x3426880530065) (w 0x1e404f88d48067 0xcc2a98111029a 0x34181800d0036 0x34268800a8037)) (q (w 0x2e00683030036 0x6e00084791199 0xce00582b90019 0x304c5208e070079) (w 0x21ac45d8111069a 0xee000800d0016 0x128c64182cd079d 0xca01ecee50216)))) (q (q (q (w 0x6f40c0403b8076 0x17e406a806b009e 0x3400581111176 0x3054543404f8002) (w 0x22fc44088bb121a 0x146000800d0016 0x144189804900e5 0x33940a685e106a6)) (q (w 0x4b402788bd04e2 0x3401981110076 0x308c071403b8016 0x17fc3a9878b0322) (w 0x288c7c080c88093 0x1d4064404f8222 0x156402480d500e2 0x33940a685e106a6))) (q (q (w 0x1ab445f888104e2 0x22ec08880331eb2 0x2c006809f117a 0x34050803b0002) (w 0x17c666400b8016 0xac38684f10922 0x1bc450400d8002 0x2214596871f0056)) (q (w 0x24c436834d1192 0xae00088af0016 0x25c2b38321022d 0x2332019c099001a) (w 0x6a015c0010056 0x21b2015c02b09a2 0x341c015403b8e96 0x22bc005803b0057))))))) (q (q (q (q (q (q (w 0x9c450403b8002 0x21b4389803b0792 0xae000800b0056 0x47201dc56b0019) (w 0x15ac016404980ae 0x10d2016c4f111aa 0x13c400983d70086 0x10e000800b0922)) (q (w 0x2a4412a81730fdd 0x124016870d0086 0x16c27884910166 0xca016cd070016) (w 0x3443a40338e1a 0x2c016856b0e96 0x10e02c800a801b 0x14c414587391399))) (q (q (w 0xb92024c00b0e26 0x2f545ca849d10e2 0x1942d5876f0a62 0x17d400584910092) (w 0x10e001804300fa 0x34021874b10e1 0x36015802d0016 0x2c010808d10cd)) (q (w 0x300414580668087 0x13c4248803300ca 0x102019c0011d3e 0xa2c6438cdf07ae) (w 0x13c424880650e26 0x4259800b0dca 0x17fc02184b30066 0xac005800d0bf2)))) (q (q (q (w 0x21f4025400d805a 0x2274596805d001a 0x21f400588b702d2 0xb61a6800d1166) (w 0x21a41a686611a05 0xb60068869005a 0x23c019c713004d 0x36006800b005a)) (q (w 0xbbc3b788271181 0xd4433a86710dd6 0x2cfc64984dd06a6 0xb600681110056) (w 0xf1424884f30801 0x354035888f005a 0x27744388031005b 0x34268800b00b6))) (q (q (w 0x185c6944041825a 0x156428a89cd01c6 0x1ab47ac814d023e 0x44427980ab19ca) (w 0x277421f88710062 0x4b4001804100b6 0xac00684d10016 0x7c01840418002)) (q (w 0x13442c080cd0106 0xb4005401f8792 0x1a402d8871001a 0x12ac04e402d8016) (w 0x10fc27980ab01ee 0x16c0058069005a 0x7c01480010d5a 0x2c1e4804100b6))))) (q (q (q (q (w 0x3ca420e401f801a 0xdcc58583170c76 0x184031836f0196 0x232a014c15f1dca) (w 0xa45a68b0b0a36 0x3ce4772806100c6 0xa6006802b02be 0x3d243c1803d0e45)) (q (w 0x18c0148b0b0692 0x57c79c8ee500c2 0xa600f8d07001a 0x33404180550061) (w 0x2c1e484d10b02 0x21c2016c029001a 0x15640e8403d8066 0x1d4064803d0f16))) (q (q (w 0x3d6406a80ff00e2 0x34015800b0222 0xa401680850006 0x34268800b0792) (w 0x15c4048400b803e 0x1c00a88bb001b 0x408d807b119e 0x233c00c801b0016)) (q (w 0x6e00580010006 0x5c00885770099 0x237c3808109010e 0x2c01188b90023) (w 0x1b200bc00b01ba 0x32c406d863b059e 0xd1c088816d1f02 0x5b462b8af5024e)))) (q (q (q (w 0x4442fc83cb00c6 0x7c00682b8803f 0x5c005807911c2 0x39200bc01b0006) (w 0x2374001801f853e 0x43c01c803b0016 0x5c00388e1004a 0x8e05f80178016)) (q (w 0x1b1c009800d1171 0x39400b80470016 0xa4a011c00b0046 0x2e041b8850d047e) (w 0xcac0af8a611a82 0xf2c2fc86c70b56 0x6c00b80030222 0x45400f40178046))) (q (q (w 0x235c00588b911ba 0x3a1c5db401b802e 0x22e400b88d70226 0x6c012401f8016) (w 0x6e001800b003e 0x12cc0878015006d 0x2374062401f8016 0x2c03c88e10222)) (q (w 0xc00d801f004a 0x4406e401b8016 0x460058007002a 0xc008800f01c9) (w 0x2c00b80cf0036 0x19d436f8c92801f 0x36c447874d05de 0x35040938a6d1f02)))))) (q (q (q (q (q (w 0x5c001811102be 0x79426e400f801e 0x4440f7854b1aee 0x20409680348023) (w 0x1407d812d0182 0x94005800f10ee 0x226446e829f0016 0x8443b40058016)) (q (w 0x2c462800b001e 0x1e7472d4005800a 0x2d0442e8f8101b6 0x10fc3c681611952) (w 0x21b4088801110de 0xc4000800f10e2 0x940028003001e 0xd7c09b40118016))) (q (q (w 0x5e1458709012a 0x1400c80d70022 0x21aa008c00b001e 0x4400b800f001a) (w 0x1400c80d700f2 0x360058025001e 0x1400684b3000d 0x2d043ce8db2800b)) (q (w 0x36c58f885d001b 0x17fc03c812311c2 0x444467889911ba 0x2c00281610012) (w 0x23743ed400f8002 0x4600580051132 0x444008803310ed 0x231400580131172)))) (q (q (q (w 0x3e2a007c00b001e 0x3b945b1801511b2 0x24088816d1962 0x32008c001000a) (w 0x21c4027885d0bfe 0x240b0803110da 0xfa006c001000a 0x1ac411817113aa)) (q (w 0x1fd40b08495024e 0x14004845f0222 0xccc0d740158002 0x2f3c21986d11c7e) (w 0x2d0442e8e3d08a6 0x4400680150a56 0xc088845f0a0e 0x2c007800900f2))) (q (q (w 0x12006c001000a 0x1c2406c40119106 0x4411b886b117a 0x22fc45681110bfe) (w 0x64001800d1176 0x360008005001e 0xcac1ba828f014d 0x2c009816901ba)) (q (w 0xc3c47c4011800a 0xe0028003005e 0x22c2b88b430111 0xc195836f068a) (w 0x56c00880131dca 0x3c002870706fe 0x4444f64003801a 0x56c01381730fc2))))) (q (q (q (w 0x35c002870706fe 0x34009800f0006 0x2c01280038016 0x400480e4801b) (w 0x3e2a004c00b000a 0x3504481815f0562 0x226446e80eb008a 0x3400288cf0bfe)) (q (w 0x2c43b80010016 0x233a007c003000e 0x2c0008003000e 0x743a580088003) (w 0x2c00085ff096a 0x140068003001e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h58 h60 h64 h76 h79 h91 h100 h116 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753601 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1020,(R (R u100 Z1869 100) u116 116),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u100 Z183 100),Z4085,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1182,(R u120 Z2045 120),(R u121 Z2934 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R u21 Z1456 21),(R u37 Z2291 37),(R u120 Z3292 120)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1644,Z2435,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4005,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1050 21),(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨(R Z349 u69 69),Z4116,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1221 120),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨(R u12 Z570 12),Z1511,Z2340,Z3323⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),Z2484,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1271 121),Z2156,(R u121 Z3144 121)⟩,⟨(R u14 Z688 14),Z1544,Z2372,Z3488⟩,⟨Z943,Z1758,(R (R Z2566 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R Z1983 u167 167),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u14 Z465 14),Z4167,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1339,Z2217,Z3209⟩,⟨(R u14 (R u12 Z790 12) 14),(R u79 Z1595 79),Z2409,Z3550⟩,⟨Z992,Z1811,(R Z2617 u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u14 Z262 14),Z4089,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1193,(R u120 (R u100 Z2049 100) 120),(R u121 Z2938 121)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u85 Z1481 85),(R u101 Z2310 101),(R u120 Z3299 120)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1652,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u120 Z2795 120)⟩,⟨⟨(R Z374 u136 136),Z4122,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1225,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1515,(R u14 Z2344 14),Z3351⟩,⟨Z923,Z1712,Z2488,Z3755⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4033,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R u120 Z2842 120)⟩,⟨⟨(R Z429 u137 137),Z4142,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2166,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z695 14) u142 142),Z1557,(R Z2380 u78 78),Z3500⟩,⟨(R u27 Z953 27),Z1783,(R Z2590 u116 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u27 Z1358 27),Z2221,Z3227⟩,⟨(R u12 Z794 12),Z1609,Z2414,Z3609⟩,⟨Z1001,(R u100 Z1848 100),Z2637,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1039 u116 116),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4093,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R Z1205 u56 56),(R u120 (R u100 Z2054 100) 120),(R u121 Z2942 121)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1496,(R u101 Z2322 101),Z3306⟩,⟨Z896,Z1656,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R u37 Z1907 37),Z2804⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,Z1229,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨(R u79 Z656 79),(R u14 Z1519 14),(R u14 Z2348 14),Z3373⟩,⟨Z927,(R Z1735 u36 36),Z2537,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1319,Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z756 79),(R u27 Z1566 27),Z2387,Z3519⟩,⟨Z968,(R u100 Z1796 100),Z2594,Z3867⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4073,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1154 u151 151),Z2009,(R u57 Z2926 57)⟩,⟨(R u12 Z475 12),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u100 Z2254 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z811 79),(R (R Z1630 u64 64) u160 160),(R u79 Z2418 79),Z3632⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1855 100),(R Z2643 u116 116),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1045 21),(R u101 Z1889 101),Z2771⟩,⟨⟨(R u79 Z335 79),Z4101,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1216,Z2064,(R u121 Z2977 121)⟩,⟨(R u79 Z556 79),Z1504,Z2332,Z3318⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),Z2477,Z3692⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R Z2827 u56 56)⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,(R u57 Z1245 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u14 Z674 14),Z1533,Z2361,Z3384⟩,⟨Z933,(R u100 Z1753 100),Z2560,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u120 Z2899 120)⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,Z1335,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3205⟩,⟨(R u79 Z776 79),Z1583,Z2399,Z3525⟩,⟨(R Z983 u91 91),(R u100 Z1800 100),Z2610,Z3898⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4081,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1166 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2930 121)⟩,⟨Z479,(R (R (R Z1445 u76 76) u91 91) u124 124),(R u37 Z2278 37),Z3260⟩,⟨Z830,Z1637,Z2425,Z3641⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u100 Z1865 100) u116 116),(R u60 Z2649 60),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3988,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1023,(R (R u100 Z1870 100) u116 116),Z2700⟩,⟨⟨(R u100 Z186 100),Z4086,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1187,Z2046,(R u121 Z2935 121)⟩,⟨(R (R Z508 u76 76) u78 78),(R u21 Z1461 21),(R Z2299 u173 173),Z3293⟩,⟨(R u85 (R u65 Z862 65) 85),Z1645,Z2437,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1052 21),(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z366,Z4117,Z366,Z366⟩,Z1222,(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u14 Z1512 14),Z2341,Z3325⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),Z2485,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z415 1),Z4139,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1280 121),Z2161,(R u121 Z3150 121)⟩,⟨(R u14 Z689 14),(R Z1550 u78 78),Z2376,Z3491⟩,⟨(R u27 Z944 27),Z1763,(R (R Z2567 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u14 Z466 14),Z1340,Z2218,Z3210⟩,⟨(R u14 Z791 14),(R u79 Z1599 79),Z2411,Z3551⟩,⟨Z993,Z1817,(R (R Z2618 u59 59) u179 179),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u37 Z1876 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4090,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,(R u100 Z2050 100),(R u121 Z2939 121)⟩,⟨(R u12 Z516 12),(R u85 Z1487 85),(R u101 Z2311 101),Z3300⟩,⟨Z883,Z1653,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R Z375 u136 136),Z4123,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1226 120),(R u121 Z2100 121),Z3105⟩,⟨Z618,(R u14 Z1516 14),(R u14 Z2345 14),Z3352⟩,⟨Z924,Z1729,(R u57 Z2490 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2849⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2167,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z697 14) u142 142),(R u27 Z1558 27),Z2382,Z3501⟩,⟨(R u27 Z954 27),Z1785,(R Z2591 u116 116),Z3825⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2222,Z3231⟩,⟨(R u12 Z795 12),Z1620,(R u79 Z2415 79),Z3610⟩,⟨Z1002,(R u100 Z1849 100),Z2640,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u116 116),(R u37 Z1882 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4094,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1206 u56 56),(R u100 Z2055 100),(R u121 Z2943 121)⟩,⟨(R u27 Z528 27),Z1500,Z2325,(R u120 Z3310 120)⟩,⟨Z897,Z1657,Z2462,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4019,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u37 Z1908 37),Z2806⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,Z1235,Z2117,(R u57 Z3117 57)⟩,⟨(R u79 Z657 79),(R u14 Z1520 14),(R u14 Z2349 14),Z3375⟩,⟨Z929,(R u100 Z1749 100),Z2541,Z3795⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1322,Z2181,Z3199⟩,⟨(R u79 Z772 79),(R u27 Z1571 27),Z2388,Z3521⟩,⟨Z969,(R u100 Z1797 100),Z2600,Z3868⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4074,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1156 85),Z2011,(R u57 Z2927 57)⟩,⟨(R u14 Z476 14),Z1431,(R u100 Z2260 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z812 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,Z3633⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1857 100),(R Z2644 u116 116),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨Z336,Z4102,Z336,Z336⟩,(R u120 Z1217 120),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨(R (R Z562 u76 76) u91 91),(R u14 Z1506 14),(R u14 Z2333 14),Z3319⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2480,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R Z2829 u56 56)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u14 Z683 14),Z1537,Z2366,Z3445⟩,⟨Z934,(R u100 Z1754 100),(R (R Z2562 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u37 Z1971 37),(R u120 Z2900 120)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4159,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1336,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3206⟩,⟨Z777,(R u79 Z1587 79),(R Z2404 u15 15),Z3545⟩,⟨(R Z988 u91 91),(R u100 Z1801 100),Z2613,Z3899⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4082,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R u121 Z2931 121)⟩,⟨Z495,Z1447,(R u37 Z2284 37),Z3261⟩,⟨(R u21 (R u1 Z836 1) 21),Z1639,(R u79 Z2426 79),Z3642⟩,⟨Z1016,(R u100 Z1866 100),Z2651,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3989,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1026,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z188 u76 76),Z4087,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1188,(R u120 Z2047 120),(R u121 Z2936 121)⟩,⟨(R (R Z511 u76 76) u78 78),(R u21 Z1462 21),(R u101 Z2304 101),Z3294⟩,⟨(R u85 (R u65 Z868 65) 85),Z1647,Z2439,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R u120 Z2793 120)⟩,⟨⟨Z369,Z4118,Z369,Z369⟩,(R u120 Z1223 120),Z2086,(R u121 Z3036 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1513,(R u14 Z2342 14),Z3327⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),Z2486,Z3753⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z417 1),Z4140,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2164,Z3155⟩,⟨(R (R u14 Z692 14) u142 142),Z1553,(R Z2377 u78 78),Z3495⟩,⟨(R u27 Z945 27),Z1765,(R Z2588 u116 116),Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u120 Z2909 120)⟩,⟨Z469,(R u27 Z1352 27),Z2219,Z3211⟩,⟨(R u14 Z792 14),Z1606,(R u79 Z2412 79),Z3606⟩,⟨Z995,(R u100 Z1845 100),(R (R Z2619 u59 59) u179 179),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u116 116),(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z286,Z4091,Z286,Z286⟩,Z1196,(R u120 Z2051 120),(R u121 Z2940 121)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u85 Z1490 85),(R u101 Z2317 101),(R u120 Z3304 120)⟩,⟨Z894,Z1654,(R (R Z2459 u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),Z1905,Z2797⟩,⟨⟨(R Z378 u136 136),Z4124,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R u14 Z625 14),(R u14 Z1517 14),Z2346,Z3353⟩,⟨Z925,Z1732,Z2511,Z3757⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u101 Z1940 101),Z2850⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2168,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z751 79),(R u27 Z1560 27),Z2383,Z3505⟩,⟨(R u27 Z956 27),(R Z1787 u36 36),Z2592,Z3854⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4071,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨(R u12 Z473 12),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z796 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2416,Z3611⟩,⟨Z1005,(R u100 Z1851 100),(R Z2641 u116 116),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1041 u116 116),(R u37 Z1885 37),Z2753⟩,⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1213,(R u120 (R u100 Z2056 100) 120),(R u121 Z2944 121)⟩,⟨(R u27 Z532 27),Z1501,Z2329,(R Z3313 u124 124)⟩,⟨Z898,Z1658,Z2464,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u37 Z1909 37),Z2823⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R u57 (R u27 Z1239 27) 57),Z2135,(R u57 Z3118 57)⟩,⟨(R u79 Z660 79),Z1527,Z2356,Z3380⟩,⟨Z930,(R u100 Z1750 100),Z2553,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1328,Z2188,Z3200⟩,⟨(R u79 Z774 79),(R Z1577 u15 15),Z2390,Z3522⟩,⟨Z972,(R u100 Z1798 100),Z2604,Z3870⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4077,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1157 85),Z2020,(R u57 Z2928 57)⟩,⟨(R u14 Z477 14),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R Z2272 u76 76) u124 124),Z3258⟩,⟨(R u79 Z813 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3635⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1859 100),(R Z2645 u116 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1048 21),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1218 120),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨(R u12 Z566 12),Z1507,Z2335,Z3321⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),Z2482,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u37 Z1914 37),(R Z2830 u56 56)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u14 Z684 14),Z1539,Z2367,Z3446⟩,⟨Z936,Z1755,(R (R Z2563 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u120 Z2901 120)⟩,⟨⟨(R u12 Z462 12),Z4160,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1337,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3207⟩,⟨(R u14 (R u12 Z788 12) 14),Z1588,(R Z2406 u15 15),Z3546⟩,⟨Z989,Z1808,(R (R Z2615 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4083,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1168 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2932 121)⟩,⟨Z505,(R u21 Z1449 21),(R u37 Z2287 37),Z3262⟩,⟨(R u21 (R u1 Z842 1) 21),Z1641,(R u79 Z2427 79),Z3644⟩,⟨Z1017,(R (R u100 Z1867 100) u116 116),(R u60 Z2656 60),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3990,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1027,(R u37 Z1874 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z247,Z4088,Z247,Z247⟩,Z1190,(R u100 Z2048 100),(R u121 Z2937 121)⟩,⟨Z512,(R u85 Z1475 85),(R u101 Z2307 101),(R u120 Z3298 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1650,Z2444,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u120 Z2794 120)⟩,⟨⟨Z372,Z4119,Z372,Z372⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u14 Z1514 14),Z2343,Z3328⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2487,Z3754⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1305,Z2165,Z3158⟩,⟨(R (R u14 Z693 14) u142 142),(R u27 Z1554 27),(R Z2379 u78 78),Z3496⟩,⟨Z946,Z1782,(R Z2589 u116 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u27 Z1353 27),Z2220,Z3226⟩,⟨(R u14 Z793 14),Z1608,Z2413,Z3608⟩,⟨Z996,(R u100 Z1846 100),(R (R Z2620 u59 59) u179 179),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1038 u116 116),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4092,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1199,Z2052,(R u121 Z2941 121)⟩,⟨(R u12 Z521 12),(R u85 Z1493 85),(R u101 Z2320 101),(R u120 Z3305 120)⟩,⟨Z895,Z1655,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u37 Z1906 37),Z2798⟩,⟨⟨(R Z379 u136 136),Z4125,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u120 Z1228 120),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨(R (R Z644 u5 5) u15 15),Z1518,(R u14 Z2347 14),Z3372⟩,⟨Z926,(R Z1734 u36 36),(R u121 Z2516 121),Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4037,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1104 85),Z1958,Z2858⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2169,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z755 79),Z1562,Z2385,Z3517⟩,⟨Z959,(R Z1788 u36 36),(R Z2593 u116 116),Z3866⟩⟩,⟨⟨⟨Z147,Z4072,Z147,Z147⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨(R u12 Z474 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u100 Z2251 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3613⟩,⟨Z1008,(R u100 Z1853 100),(R Z2642 u116 116),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1215 120),(R u120 Z2057 120),(R u121 Z2945 121)⟩,⟨(R u79 Z551 79),(R u14 Z1503 14),Z2330,Z3317⟩,⟨Z899,Z1659,Z2472,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u37 Z1910 37),Z2824⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R u57 Z1242 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3129⟩,⟨(R (R Z669 u69 69) u78 78),Z1530,Z2358,Z3382⟩,⟨Z932,(R u100 Z1752 100),Z2557,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u120 Z2893 120)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u79 Z775 79),(R u79 Z1582 79),Z2394,Z3524⟩,⟨Z981,(R u100 Z1799 100),Z2606,Z3872⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4078,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1159 85),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z478 14),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2276,Z3259⟩,⟨Z823,Z1634,(R u79 Z2424 79),Z3639⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1862 100),Z2646,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R u21 Z1049 21),(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨(R u79 Z346 79),Z4115,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1219,(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨(R u12 Z567 12),(R u14 Z1510 14),(R u14 Z2339 14),Z3322⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),Z2483,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),Z2144,(R u121 Z3143 121)⟩,⟨(R u14 Z687 14),Z1541,Z2369,Z3447⟩,⟨(R u27 Z941 27),Z1756,(R (R Z2565 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u37 Z1974 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u12 Z463 12),Z4161,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1338,Z2201,Z3208⟩,⟨(R u14 (R u12 Z789 12) 14),(R u79 Z1589 79),(R Z2408 u15 15),Z3548⟩,⟨Z990,Z1809,(R (R Z2616 u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4084,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1170 85),(R u100 Z2044 100),(R u121 Z2933 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u21 Z1452 21),(R u37 Z2290 37),Z3263⟩,⟨(R u21 (R u1 Z847 1) 21),Z1643,(R u79 Z2428 79),Z3645⟩,⟨Z1018,(R (R u100 Z1868 100) u116 116),(R u60 Z2662 60),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
