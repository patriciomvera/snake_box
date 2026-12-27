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
private def s2696382 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6241787981) (lf 17046986878) (lf 9518817198302440767492)) (node (lf 14429642899) (lf 139103322218715) (lf 15772418144) (lf 14429642899)) (node (lf 3288703013) (lf 909419) (lf 3288703013) (lf 3288703013)) (node (lf 139101174472885) (lf 141304359002337) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13221666949) (lf 15101206735) (lf 15033860192) (lf 13221666949)) (node (lf 794657) (lf 15101321435) (lf 794657) (lf 794657)) (node (lf 16040452263) (lf 17114718415) (lf 16040452263) (lf 16040452263)) (node (lf 1581121) (lf 3178761) (lf 1581121) (lf 1581121))) (node (node (lf 2751602697) (lf 990910679573217476) (lf 1736771) (lf 2751602697)) (node (lf 1859747) (lf 53332488618016) (lf 1859747) (lf 1859747)) (node (lf 12953460909) (lf 2056419) (lf 12953460909) (lf 12953460909)) (node (lf 15369609413) (lf 3342703) (lf 15369609413) (lf 15369609413))) (node (node (lf 12013756563) (lf 9076798001593970114710) (lf 15034122336) (lf 12013756563)) (node (lf 1035923583015338118) (lf 57181517430822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 311318) (lf 139104127525053) (lf 311318) (lf 311318)) (node (lf 15503777927) (lf 1335363) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 1335431) (lf 7449747535) (lf 14228455464) (lf 1335431)) (node (lf 2147663880) (lf 139103322218701) (lf 1867883) (lf 2147663880)) (node (lf 12684992677) (lf 16980484325) (lf 12684992677) (lf 12684992677)) (node (lf 4362592315) (lf 17249050849) (lf 4362592315) (lf 4362592315))) (node (node (lf 9597689991) (lf 14027432081) (lf 2064564) (lf 9597689991)) (node (lf 6509830161) (lf 140202833862863) (lf 6509830161) (lf 6509830161)) (node (lf 35737416605737) (lf 17248936173) (lf 35737416605737) (lf 35737416605737)) (node (lf 141300197744825) (lf 3227943) (lf 141300197744825) (lf 141300197744825))) (node (node (lf 9731907717) (lf 990910679573102740) (lf 15033172035) (lf 9731907717)) (node (lf 125905692598437) (lf 9445746396616225063072) (lf 125905692598437) (lf 125905692598437)) (node (lf 12550840499) (lf 1859763) (lf 12550840499) (lf 12550840499)) (node (lf 125908377247941) (lf 9663963152) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 172051) (lf 15101272277) (lf 1925332) (lf 172051)) (node (lf 468396903785332744) (lf 8781695141208057757862) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4228341787) (lf 1153060608667254972) (lf 4228341787) (lf 4228341787)) (node (lf 14564335753) (lf 14362632278) (lf 14564335753) (lf 14564335753)))) (node (node (node (lf 873787397950718084) (lf 16040730831) (lf 11275165736) (lf 873787397950718084)) (node (lf 14698373275) (lf 1826911) (lf 15435915366) (lf 14698373275)) (node (lf 1433647) (lf 16980484269) (lf 1433647) (lf 1433647)) (node (lf 69823350956079) (lf 3162371) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 13355835527) (lf 1712273) (lf 14228652096) (lf 13355835527)) (node (lf 15101075617) (lf 17114587355) (lf 15101075617) (lf 15101075617)) (node (lf 106114751783081) (lf 1153052362330144944) (lf 106114751783081) (lf 106114751783081)) (node (lf 9445602263833815416992) (lf 3178801) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 112161729912964) (lf 6308945942) (lf 15435874371) (lf 112161729912964)) (node (lf 125906229436549) (lf 1062977070778040484) (lf 125906229436549) (lf 125906229436549)) (node (lf 103915996881045) (lf 17114783959) (lf 103915996881045) (lf 103915996881045)) (node (lf 56630687883271) (lf 16912613392) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1237015) (lf 14832853147) (lf 15302574166) (lf 1237015)) (node (lf 8560081976655523119240) (lf 7047274537) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12550824091) (lf 69826371108926) (lf 12550824091) (lf 12550824091)) (node (lf 1044953874094915720) (lf 1867939) (lf 1044953874094915720) (lf 1044953874094915720)))) (node (node (node (lf 10000343173) (lf 53331750395921) (lf 1474627) (lf 10000343173)) (node (lf 999903581619536014) (lf 69825498701911) (lf 2064619) (lf 999903581619536014)) (node (lf 7449600047) (lf 13503584176538449985582) (lf 7449600047) (lf 7449600047)) (node (lf 140200686117039) (lf 3252619) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1122313) (lf 14698602707) (lf 12885778496) (lf 1122313)) (node (lf 319523) (lf 17114587343) (lf 319523) (lf 319523)) (node (lf 11879702673) (lf 2056439) (lf 11879702673) (lf 11879702673)) (node (lf 1630403) (lf 3293515) (lf 1630403) (lf 1630403))) (node (node (lf 7674638256168252850312) (lf 8191327264458147414166) (lf 2064579) (lf 7674638256168252850312)) (node (lf 2751782919) (lf 1892455) (lf 2751782919) (lf 2751782919)) (node (lf 846776247694688404) (lf 16980598971) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15503843527) (lf 1474595) (lf 15503843527) (lf 15503843527))) (node (node (lf 5838659591) (lf 1810525) (lf 16913186902) (lf 5838659591)) (node (lf 1433773) (lf 1908965) (lf 1433773) (lf 1433773)) (node (lf 106115557187765) (lf 9445881521099197104318) (lf 106115557187765) (lf 106115557187765)) (node (lf 1695939) (lf 1925283) (lf 1695939) (lf 1695939))))) (node (node (node (node (lf 1106053) (lf 14832738501) (lf 105564391079976) (lf 1106053)) (node (lf 14429642887) (lf 139103053766869) (lf 16913268832) (lf 14429642887)) (node (lf 4094042157) (lf 1941739) (lf 4094042157) (lf 4094042157)) (node (lf 139101174472877) (lf 141304359002305) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 13221798021) (lf 14027448465) (lf 1867956) (lf 13221798021)) (node (lf 4362346513) (lf 123710025162959) (lf 4362346513) (lf 4362346513)) (node (lf 16040583343) (lf 17114718383) (lf 16040583343) (lf 16040583343)) (node (lf 35738289143840) (lf 3211529) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 9740061023700435124228) (lf 990910679573217428) (lf 1736899) (lf 9740061023700435124228)) (node (lf 1351717) (lf 9445746397716005191888) (lf 1351717) (lf 1351717)) (node (lf 12953460905) (lf 2056403) (lf 12953460905) (lf 12953460905)) (node (lf 15369674949) (lf 3252619) (lf 15369674949) (lf 15369674949))) (node (node (lf 14161240211) (lf 123709622509781) (lf 1867988) (lf 14161240211)) (node (lf 1384489) (lf 131407277777063) (lf 1384489) (lf 1384489)) (node (lf 4161060886) (lf 1153060609606910172) (lf 4161060886) (lf 4161060886)) (node (lf 8486466157489704943750) (lf 1597603) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 1597575) (lf 6375989319) (lf 117659019165736) (lf 1597575)) (node (lf 2147647496) (lf 139103053717709) (lf 1925348) (lf 2147647496)) (node (lf 11611185293) (lf 15906676941) (lf 11611185293) (lf 11611185293)) (node (lf 69823350956091) (lf 17249050817) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 10134560903) (lf 15101206733) (lf 17047126142) (lf 10134560903)) (node (lf 6510092321) (lf 15101321423) (lf 6510092321) (lf 6510092321)) (node (lf 35737416605713) (lf 17248919761) (lf 35737416605713) (lf 35737416605713)) (node (lf 7121298999747529801888) (lf 3162411) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 11342520453) (lf 1761367) (lf 15033983072) (lf 11342520453)) (node (lf 99517145063557) (lf 15504023779) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148170899) (lf 1728691) (lf 12148170899) (lf 12148170899)) (node (lf 125908377182341) (lf 117657408552976) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 172037) (lf 1794139) (lf 2064596) (lf 172037)) (node (lf 468400752277372936) (lf 9076843046387410583718) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12819341499) (lf 8523726942) (lf 12819341499) (lf 12819341499)) (node (lf 1044953874766020804) (lf 15033172003) (lf 1044953874766020804) (lf 1044953874766020804)))) (node (node (node (lf 1089541) (lf 14966972615) (lf 16912810024) (lf 1089541)) (node (lf 119859250946194) (lf 53332690034775) (lf 16913317990) (lf 119859250946194)) (node (lf 4228259887) (lf 139104127590573) (lf 4228259887) (lf 4228259887)) (node (lf 12953575611) (lf 3187075) (lf 12953575611) (lf 12953575611))) (node (node (lf 11208417415) (lf 14430150867) (lf 117660629778496) (lf 11208417415)) (node (lf 123708011454609) (lf 140202699579599) (lf 123708011454609) (lf 123708011454609)) (node (lf 11879702697) (lf 1153052362329948336) (lf 11879702697) (lf 11879702697)) (node (lf 1597507) (lf 3342663) (lf 1597507) (lf 1597507))) (node (node (lf 9731956871) (lf 5839044630) (lf 15436636262) (lf 9731956871)) (node (lf 8412490009117514285188) (lf 1044961022799544484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 846777897163571364) (lf 16577781975) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12027664488512300269574) (lf 139647641436176) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 188435) (lf 14967070875) (lf 126458199326806) (lf 188435)) (node (lf 8560118009301034123400) (lf 15638257893) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1548349) (lf 9445881521099734106334) (lf 1548349) (lf 1548349)) (node (lf 1044953874766004360) (lf 15435874339) (lf 1044953874766004360) (lf 1044953874766004360)))) (node (node (node (lf 11074084997) (lf 1513254010252525584) (lf 1597620) (lf 11074084997)) (node (lf 1318945) (lf 69825498701903) (lf 17046683755) (lf 1318945)) (node (lf 11879702695) (lf 17114718439) (lf 11879702695) (lf 11879702695)) (node (lf 17114341567) (lf 3293443) (lf 17114341567) (lf 17114341567))) (node (node (lf 2751537159) (lf 14430134419) (lf 15772155968) (lf 2751537159)) (node (lf 1351843) (lf 1843297) (lf 1351843) (lf 1351843)) (node (lf 106114751766697) (lf 2023651) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 3342667) (lf 1728707) (lf 1728707))) (node (node (lf 7674638256168252833928) (lf 9076798002144061571222) (lf 17046683715) (lf 7674638256168252833928)) (node (lf 6912548903) (lf 61029808136231) (lf 6912548903) (lf 6912548903)) (node (lf 846777897163456660) (lf 17114816731) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 13893165191) (lf 1474723) (lf 13893165191) (lf 13893165191))) (node (node (lf 712727) (lf 6510321755) (lf 139652339056726) (lf 712727)) (node (lf 1532077) (lf 15638241449) (lf 1532077) (lf 1532077)) (node (lf 139101174472891) (lf 9445881518900173848766) (lf 139101174472891) (lf 139101174472891)) (node (lf 1794255) (lf 2064419) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 1335429) (lf 5436465223) (lf 11274838056) (lf 1335429)) (node (lf 2147663892) (lf 123709890928845) (lf 139653010145376) (lf 2147663892)) (node (lf 11879686309) (lf 1925347) (lf 11879686309) (lf 11879686309)) (node (lf 139100905971885) (lf 17249067233) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7231862348606289805445) (lf 15101206733) (lf 1474667) (lf 7231862348606289805445)) (node (lf 6510092321) (lf 140202833862871) (lf 6510092321) (lf 6510092321)) (node (lf 1450033) (lf 16040714415) (lf 1450033) (lf 1450033)) (node (lf 35738289045536) (lf 3244315) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 9731907719) (lf 972894631594852500) (lf 14362001475) (lf 9731907719)) (node (lf 1315075282931302404) (lf 9445746397716005191840) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 11879653521) (lf 2056371) (lf 11879653521) (lf 11879653521)) (node (lf 14295801989) (lf 3187075) (lf 14295801989) (lf 14295801989))) (node (node (lf 7748434236364146507923) (lf 14564384981) (lf 15436775526) (lf 7748434236364146507923)) (node (lf 26940786663433) (lf 9076870068535266394310) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288703145) (lf 1153060609606910140) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564253893) (lf 1736867) (lf 14564253893) (lf 14564253893)))) (node (node (node (lf 1335443) (lf 7449862223) (lf 123156577386536) (lf 1335443)) (node (lf 1270064576834265106) (lf 1008927827197329612) (lf 2064612) (lf 1270064576834265106)) (node (lf 15906218149) (lf 15906676909) (lf 15906218149) (lf 15906218149)) (node (lf 4362592303) (lf 141304224555201) (lf 4362592303) (lf 4362592303))) (node (node (lf 11208302727) (lf 1843409) (lf 12885450816) (lf 11208302727)) (node (lf 53330676293649) (lf 17114603743) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737416572945) (lf 15906513073) (lf 35737416572945) (lf 35737416572945)) (node (lf 9445602264933595545776) (lf 3244331) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 1155085) (lf 52232641372183) (lf 1867843) (lf 1155085)) (node (lf 125906229469349) (lf 8634112179769926238370) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996995749) (lf 1126035161941164210) (lf 103915996995749) (lf 103915996995749)) (node (lf 8412670172895966150788) (lf 123154966773776) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 117110136283283) (lf 14967087323) (lf 17047388286) (lf 117110136283283)) (node (lf 468400752277356552) (lf 9076870068535266164902) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 12685107355) (lf 8523726910) (lf 12685107355) (lf 12685107355)) (node (lf 972891882010476680) (lf 15033720928) (lf 972891882010476680) (lf 972891882010476680)))) (node (node (node (lf 1409359877) (lf 16040845519) (lf 139649252048936) (lf 1409359877)) (node (lf 414364153214615564) (lf 69825498701915) (lf 139653412798566) (lf 414364153214615564)) (node (lf 7449485359) (lf 130307497500845) (lf 7449485359) (lf 7449485359)) (node (lf 140200686117051) (lf 3195139) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 13355901063) (lf 14698586323) (lf 123158187999296) (lf 13355901063)) (node (lf 1335331) (lf 14967038159) (lf 1335331) (lf 1335331)) (node (lf 106114751783057) (lf 1153052362061512880) (lf 106114751783057) (lf 106114751783057)) (node (lf 581699) (lf 3162443) (lf 581699) (lf 581699))) (node (node (lf 13892968591) (lf 51682885550102) (lf 1925187) (lf 13892968591)) (node (lf 1368103) (lf 1062975421309026468) (lf 1368103) (lf 1368103)) (node (lf 846777897163571348) (lf 17114833147) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12027736546106338197510) (lf 11274616867) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 5838659603) (lf 14698569883) (lf 14362173526) (lf 5838659603)) (node (lf 8560118009301034107016) (lf 15638257893) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362575931) (lf 9445881521099734106302) (lf 4362575931) (lf 4362575931)) (node (lf 12175328519692063703106) (lf 15436374118) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 11074117765) (lf 15101206735) (lf 1736884) (lf 11074117765)) (node (lf 270353) (lf 123710025195735) (lf 17047576702) (lf 270353)) (node (lf 12819243183) (lf 16040911055) (lf 12819243183) (lf 12819243183)) (node (lf 17114325179) (lf 3326211) (lf 17114325179) (lf 17114325179))) (node (node (lf 1140924421) (lf 14698569875) (lf 16913006656) (lf 1140924421)) (node (lf 1368227) (lf 53332622934048) (lf 1368227) (lf 1368227)) (node (lf 11879686313) (lf 2023635) (lf 11879686313) (lf 11879686313)) (node (lf 1859779) (lf 3178833) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 9076770979996205891734) (lf 17047249022) (lf 10403094675)) (node (lf 88859811084653856798556166) (lf 60480119693382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 507942) (lf 17114816699) (lf 507942) (lf 507942)) (node (lf 15503909063) (lf 12885426211) (lf 15503909063) (lf 15503909063))) (node (node (lf 5838659603) (lf 6510321741) (lf 15302656096) (lf 5838659603)) (node (lf 1532067) (lf 15638241449) (lf 1532067) (lf 1532067)) (node (lf 139100906021045) (lf 9408965512754617893054) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794243) (lf 2064547) (lf 1794243) (lf 1794243))))) (node (node (node (node (lf 1597573) (lf 6376005711) (lf 13087604776) (lf 1597573)) (node (lf 1476558856) (lf 139103322218709) (lf 15436906598) (lf 1476558856)) (node (lf 15906250925) (lf 2056427) (lf 15906250925) (lf 15906250925)) (node (lf 1564735) (lf 17249067201) (lf 1564735) (lf 1564735))) (node (node (lf 4764803079) (lf 1712333) (lf 1925300) (lf 4764803079)) (node (lf 4362346513) (lf 15101321431) (lf 4362346513) (lf 4362346513)) (node (lf 35737416622121) (lf 140203773452495) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738154827808) (lf 3309861) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 11342520455) (lf 990909030104334484) (lf 14362894422) (lf 11342520455)) (node (lf 99517413531813) (lf 9445746397715736690848) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953460881) (lf 1859795) (lf 12953460881) (lf 12953460881)) (node (lf 15369543813) (lf 3219847) (lf 15369543813) (lf 15369543813))) (node (node (lf 1220629) (lf 15101272279) (lf 1736811) (lf 1220629)) (node (lf 468400752277372964) (lf 9076870068535266394278) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12886417576) (lf 1153060609606779068) (lf 12886417576) (lf 12886417576)) (node (lf 14564335813) (lf 14362001443) (lf 14564335813) (lf 14564335813)))) (node (node (node (lf 1597587) (lf 14966989007) (lf 15302197288) (lf 1597587)) (node (lf 14698111123) (lf 1135030266232520908) (lf 17047519358) (lf 14698111123)) (node (lf 15906349229) (lf 16980484301) (lf 15906349229) (lf 15906349229)) (node (lf 8523358271) (lf 17248821441) (lf 8523358271) (lf 8523358271))) (node (node (lf 13355786375) (lf 15101206673) (lf 13087801408) (lf 13355786375)) (node (lf 12953329809) (lf 14967070935) (lf 12953329809) (lf 12953329809)) (node (lf 11215841098488869093392) (lf 1153052362330144976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9445602264933595480224) (lf 3309867) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 112709673787525) (lf 6308945990) (lf 1867971) (lf 112709673787525)) (node (lf 125906229502117) (lf 1062977070778040516) (lf 125906229502117) (lf 125906229502117)) (node (lf 101716973625493) (lf 17114783975) (lf 101716973625493) (lf 101716973625493)) (node (lf 1630279) (lf 15302000656) (lf 1630279) (lf 1630279))) (node (node (lf 117110136283269) (lf 16846135515) (lf 123159664394326) (lf 117110136283269)) (node (lf 8560118009301034123428) (lf 1908841) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819325083) (lf 8523595838) (lf 12819325083) (lf 12819325083)) (node (lf 1044949476048404616) (lf 1867811) (lf 1044949476048404616) (lf 1044949476048404616)))) (node (node (node (lf 9463472261) (lf 1712209) (lf 12886376512) (lf 9463472261)) (node (lf 999887088542466190) (lf 53332690001999) (lf 2064491) (lf 999887088542466190)) (node (lf 4228243495) (lf 1957999) (lf 4228243495) (lf 4228243495)) (node (lf 12953575599) (lf 3227907) (lf 12953575599) (lf 12953575599))) (node (node (lf 13356032135) (lf 14295916691) (lf 15302393920) (lf 13356032135)) (node (lf 303139) (lf 17114587351) (lf 303139) (lf 303139)) (node (lf 12953460911) (lf 1153051262549885104) (lf 12953460911) (lf 12953460911)) (node (lf 1614019) (lf 3244363) (lf 1614019) (lf 1614019))) (node (node (lf 7674638256168252850316) (lf 9076798002144061571270) (lf 2064451) (lf 7674638256168252850316)) (node (lf 56628003282983) (lf 1062977070777794724) (lf 56628003282983) (lf 56628003282983)) (node (lf 828761849185206420) (lf 16980599003) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430101703) (lf 11275624488) (lf 14430101703) (lf 14430101703))) (node (node (lf 188423) (lf 9224371956933029675162) (lf 15772336214) (lf 188423)) (node (lf 10994736881380318609442) (lf 1908967) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 4362575917) (lf 9445881521099733975230) (lf 4362575917) (lf 4362575917)) (node (lf 1679555) (lf 1925155) (lf 1679555) (lf 1679555)))) (node (node (node (lf 11074183301) (lf 1712335) (lf 14362771542) (lf 11074183301)) (node (lf 532513) (lf 140202833862875) (lf 17047715966) (lf 532513)) (node (lf 16040468655) (lf 16040911023) (lf 16040468655) (lf 16040468655)) (node (lf 17114325167) (lf 3350935) (lf 17114325167) (lf 17114325167))) (node (node (lf 2751537157) (lf 121510330671253) (lf 139650862661696) (lf 2751537157)) (node (lf 1466531) (lf 53332622835744) (lf 1466531) (lf 1466531)) (node (lf 106114751766673) (lf 2023603) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295867589) (lf 3318163) (lf 14295867589) (lf 14295867589))) (node (node (lf 10403111059) (lf 9076798002144061472918) (lf 14363033686) (lf 10403111059)) (node (lf 783718705347707014) (lf 60480119693350) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 507926) (lf 141304224522429) (lf 507926) (lf 507926)) (node (lf 14430036103) (lf 12886237248) (lf 14430036103) (lf 14430036103))) (node (node (lf 5838659591) (lf 123709890978005) (lf 126458870415456) (lf 5838659591)) (node (lf 1053944579064430754) (lf 1908905) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 106115557138605) (lf 17249067261) (lf 106115557138605) (lf 106115557138605)) (node (lf 1053962173398220994) (lf 17046683683) (lf 1053962173398220994) (lf 1053962173398220994))))))
set_option maxRecDepth 65536 in
private def p2696382 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6560ca819901fd 0xdca0ccc07b0109 0x7fa250c33d0686 0x90a251c2ab0542) (w 0xd8a252c3630686 0xd4412d44a786aa 0x96419e825e8953 0x97e15181d704b3)) (q (w 0x1bc19ec1c50489 0x120c058843c8957 0x64c0cb80fe895b 0xd541c183668327) (w 0x103c18484a6895f 0xd9a207c4150826 0x60425744b186aa 0x12d618482ce8967))) (q (q (w 0x90225bc1dd05d5 0xd541b244b9837e 0x12f60ef82588977 0x6c209dc13b01fd) (w 0xc241b444bf8286 0xebc1df83b88983 0x3fa261c0f703ea 0x77c00844c58646)) (q (w 0x31c0ca81ac898f 0x77c12e40c78302 0x132e0c781a48993 0xcba263c1b9098d) (w 0xa2416144cd8612 0xebe1d780f6899f 0xcd2268c2710589 0x9bc1a644d3871e)))) (q (q (q (w 0x135e0c7815c89ab 0xdca26cc1c305a5 0x61407f44db86aa 0xa6412744dd82fa) (w 0xe761cf839c89bf 0xb021aec35d01fd 0xe5c000439f842e 0x10404443978732)) (q (w 0xeb61d680f68733 0x3fa1dbc3b703e9 0x4240aa44e182f2 0xc4e18982d089c7) (w 0xe461c983910001 0xdf2183c30706b9 0xa4415e435d8562 0x139602083ca8727))) (q (q (w 0x212273c0770111 0xd541ba44e980ce 0x13b60e582d289d7 0x13be20582990829) (w 0x1382278c23304b5 0x27c0d3417f82fe 0xd14082815289c3 0x95a083c10706ca)) (q (w 0xcda279c239053a 0x5fa171c33305c6 0x54a0bfc1810932 0x3ee07d814901a6) (w 0x89614482250591 0x109e20d84270945 0x16224cc2a7058d 0x13c2059c0b3027e))))) (q (q (q (q (w 0xc241b244a384c6 0x13d61a4815689e3 0xbaa1cec39d0001 0x13de16582f306a6) (w 0x55a27cc05300b1 0x138c0ab44fb81a2 0x13f6183837489c7 0x3fa27fc2870485)) (q (w 0xb92280c18302f6 0xc8c18345038596 0xb52183c37b06ee 0xdea282c3630682) (w 0x34a1bcc3790672 0x7605d801d0216 0xb32085c1b903c5 0x6dc0e641e3837a))) (q (q (w 0x97e133825e839b 0x38206fc0bd01bd 0x2ec06940bd817a 0x37605c80dc81a7) (w 0x752070c1b503a5 0xc0418c41d3836a 0x31605b80c483ab 0x3ea083c185020d)) (q (w 0x2ec06340fb81fa 0x3f61cd8000818f 0x3da000c3950001 0xed40fa40f78756) (w 0xc661dc81f4859b 0x3da0fac3bb03e9 0xf1416640f7878a 0x61e38000859b)))) (q (q (q (w 0x3f21bdc3c30751 0xefc18c40fd877e 0x7e60fc80108633 0x420ddc1bb0021) (w 0x6cc00841b7836e 0x6e60dc80108367 0x420dec1bd0021 0x7f400841f783ee)) (q (w 0xe56203801083fb 0x421cdc44f0021 0x10bc00843a98886 0xed622c80108757) (w 0x421dcc45d0021 0x114c00843bb888e 0xf0e2258010877f 0x7fa008c41b0021))) (q (q (w 0xf8c0ff400f801e 0x1e00381fe878b 0xf12005c00b03fd 0x3040f141ff87f2) (w 0x6ce1f081b283c7 0xe520dec0c10379 0xfc41cd439587ae 0xea61f283a88737)) (q (w 0xed21d5c3df0755 0x10041dc43b587fa 0xeee1f483ba8773 0xf0a1dfc3f5077d) (w 0xf6c00843c387da 0x31e0b280c68023 0xf1600580070375 0xf1e11b84a10642)))))) (q (q (q (q (q (w 0xc3c1e382a90789 0x129411b82350606 0x7ca1e2c2870486 0xf1e11682f90386) (w 0x54a1f1c2210585 0x3ee07d8149003e 0x34a1fac35506ed 0x54c0aa801f021a)) (q (w 0x7e1b48367068a 0x3ee0a480fb02a9 0x43609f813501fd 0x74076803900b5) (w 0xe5a00ec0e30186 0x1ac04540ed80e6 0x2e405b80e6826b 0x196040806481cf))) (q (q (w 0x2bc1e7413f8476 0xfe603b839c8477 0xfd214ac2950579 0xfd2203c351056e) (w 0xd641b3441b86a2 0xa5613d8294885f 0x52c12d8083036d 0x4140694443867e)) (q (w 0xa442218159003a 0x91413c81c5057a 0x99411980e30486 0x1cc0348084803b) (w 0x1b403781b2820b 0x111e14584b88887 0xeaa225c06901f9 0xeae003800b001e)))) (q (q (q (w 0xee206cc0d902c1 0xee624e80070016 0x6ba022c04509f1 0x1dc076444f8336) (w 0x8cc132825a81db 0x116604184bc88a7 0x414044806b07f1 0x99412143f98116)) (q (w 0x128604184c888bb 0x1296089811506d9 0x44e089811506e1 0x113a08ac0670115) (w 0xb341de4371870e 0x77412b421b8436 0xdfc26d42cd86a6 0x2240728160877b))) (q (q (w 0x106e1bf841a889f 0x68c07e8175075d 0xdc605783708973 0x82e105820d05b9) (w 0x8361db8069072d 0x12f622b838b0859 0xdaa264c23308b9 0x2e426b44f98602)) (q (w 0xdbe0c5836e8a0f 0x14261bf838b087d 0x142421e8387093d 0x4d601f81348a13) (w 0xa6c15f820906d5 0x8e01181b68537 0x90c0ef806d0735 0x8cc132825d0956))))) (q (q (q (q (w 0x1172286c0710a17 0x1176119808500ce 0x22c0c7803f0971 0x90c1a88067091e) (w 0xfbc24482650a16 0x1cc0388233089a 0x49c094845d00ee 0xfc1fc44b984f2)) (q (w 0xedc0fa8397007f 0x1174082829b00ee 0x12bc247827b04fa 0x122425c84370302) (w 0x41613c844d07de 0x118a1fcc03b09cd 0x416050848d020a 0xe72229c45308c5))) (q (q (w 0xfe422683ef007e 0x384170403f80e6 0x114c1a9848701b6 0xfe4038803f0766) (w 0x113c01fc2070522 0xe6a070c2bd0582 0x81e003800f0016 0x38608280a101c1)) (q (w 0xed2082c2650481 0x2ec011444f80de 0x1c414882588047 0xeae21d83aa88a7) (w 0x10ee1228203051d 0x12c222ec50d08b9 0x5cc24684b186fe 0x6e225cc0ab034e)))) (q (q (q (w 0x106c24644e7801e 0x12e413c82bd0522 0x38405581a5030e 0x63c247441b886e) (w 0x10dc05581a50836 0x1174231441b81c2 0xe2c1b3833908bb 0x8ec00e43398302)) (q (w 0x2240338041079e 0x85c1f8803f010a 0x9e416082bd08c6 0x28424681810672) (w 0x117200ec0e10836 0x74178848706a6 0x9941c98256807f 0x7741a984630466))) (q (q (w 0xfc13c82f1090e 0xeba00ec0a1003a 0x69201fc1270252 0x2c1dd40e18322) (w 0x8ee23b800f000e 0xdf200ec01d08e1 0x6fc0f643398682 0xe4e1b784c2837f)) (q (w 0x50409b819509f9 0x2bc0d74195870e 0x99411982cc8777 0xf3e1ac8364859b) (w 0x3fc26e831106c9 0x117600580228837 0xee624e800f0771 0xaf223bc2b708b5))))))) (q (q (q (q (q (q (w 0x4dc07f448784f2 0x2ec0a941418282 0x5040d6449d817e 0x75c0ef84e68973) (w 0x13f603681b889cf 0x57a285c2330955 0x48406f450d831e 0x78a287c2eb05ca)) (q (w 0x1b412241e3860a 0xc3c14584a68a23 0xc8c0cf8374894f 0x144e11f815886eb) (w 0x58207dc0fb0971 0x82c15f44b98172 0x82410282dc8417 0x4ac0d342098416))) (q (q (w 0x82e0e180d28257 0x15c02c801700a1 0x1460c781a2802f 0x15e155821d058d) (w 0xd8a02cc38906c5 0xc6c0ca42c78612 0x7141054195869e 0x55c27180d28417)) (q (w 0x145611a824681a7 0x902105c20b0491 0x4340d542498466 0x70c12041ab815e) (w 0x9a4105451784d2 0x8b419b420b82ae 0x146e05c815c8a33 0x6d428ec07b04a5)))) (q (q (q (w 0x12fe0b284be8a3f 0x90a1a6c2cb0699 0xb02010c2410042 0x2ac04245218142) (w 0x149605282bc8a47 0x1112293c32306f1 0x147422245298a3e 0x90c295c1b504ca)) (q (w 0x14b422184188a5b 0x9d613882750882 0x14b60a4814b0125 0x14be1a7831b06e5) (w 0x14c600780070365 0x1102299c1c30489 0x143a29ac457050e 0x14de1a981dd0596))) (q (q (w 0x11340e1852b0489 0x3440d980630882 0x14e622684410886 0x110c29c852d02b1) (w 0x14b622b84410302 0x14b229cc2ad06f1 0xae41bc452d84ea 0x14b420c453b8642)) (q (w 0x14f6066844c8a5b 0x59a29fc2630881 0x5cc0aa81590a7a 0x12a229ec42d0346) (w 0x63c22d84770a56 0x147c22284410a7a 0x174296842d013e 0x1064030805f00c6))))) (q (q (q (q (w 0x564065816680bf 0x14fc222406182aa 0x110c03040638a3e 0x24c0b8816d0832) (w 0x17c0d9844104ea 0x84c12e405f8a5a 0x80c122406184b6 0x10ec12140cb8486)) (q (w 0x5b609681a482b3 0x5c612b803504b5 0xb3a101c30905a1 0x51419a42138386) (w 0x97603d8088828b 0x111c13882b50015 0x70c132824104b2 0x1104119808303be))) (q (q (w 0x9d622a8457089a 0x10ee1198265088d 0x111223bc0d502c5 0x17e02f851f04ea) (w 0x147c22282330209 0x1162082c2bd04f2 0xa9c22c4275856a 0x9ce13984d08953)) (q (w 0x6ea268c143066d 0x6c0f58237005e 0xf1c0e1851709b2 0x22a00dc3e1045a) (w 0x6c22043c78082 0x145c220401b80c6 0x113417c801b068e 0x18e1ac81408037)))) (q (q (q (w 0xf3a28fc00b0a61 0x14d400d43cf8612 0x147e22a851e8037 0xde2296c2370a65) (w 0xcc2298c20f0422 0x14d619b82118422 0xa2c0a0851f05f2 0x13c426083cf06ae)) (q (w 0x11541f0844d0612 0x60420c43e18882 0x10b422b84bd07c2 0x1104295850a87c3) (w 0x6cc0a58064885b 0x8cc02f8443085a 0xa44082405f8882 0x110429581c308b2))) (q (q (w 0x6c22483e10156 0x1064294805f089a 0xbe40e181ea8037 0xcc202fc1d7043e) (w 0x14c41994065864a 0x6ce0e18248820b 0x92611c82af04b5 0xd54184837f06c5)) (q (w 0xe2417c84cc84b7 0x2bc02d43e1845a 0x1c00783a880b7 0x54a20cc4690016) (w 0x4ea216c0cd0292 0xd3c17241318262 0x24e0b780928277 0x3fa0b7c07b02bd)))))) (q (q (q (q (q (w 0xd9c1b1810f02d6 0xc5618a82d4821f 0x2121b3c2650a15 0x2a415f4441813e) (w 0xfcc29b83ee8887 0x135c1ff444985e2 0xbbc22483d488ab 0xd4415283f48893)) (q (w 0x135c28d83ff030e 0x11541ee42a58172 0x2e41c6838107eb 0x133603d83e688ab) (w 0x115405c82a502c2 0x77417083f2854b 0x99c1538259039e 0x12e4038807b07ce))) (q (q (w 0x1ec0b0450b8172 0x3fc09b85188a3f 0xd041ac82d1019e 0xfdc05a830906ca) (w 0xa941ee818108aa 0xa961f7850b05de 0x741ee816507a9 0x101c1ff82f909ae)) (q (w 0x1ec1f3851b030e 0xa941f580b90972 0x4941dd83c887df 0x2e407480e70082) (w 0x79c25040b7816e 0xd0c0a082e3059e 0xf3c27b83530596 0xc240ef83f306ca)))) (q (q (q (w 0x7405b844905e2 0xf740c0816507aa 0xfdc05a8187031e 0xa941f583e707de) (w 0x99429940b78a36 0x61c20340e78466 0xf9c05b83ff0a36 0x13aa05bc0b90a3e)) (q (w 0x13320f3c31b069e 0x5840c383ff080e 0x50c07d42a58172 0x2d40c081ad09e2) (w 0x146a07dc0b707ee 0x61c28d42a5854a 0x3ec03181ac85c7 0x60405b83f7016a))) (q (q (w 0x141c1ee406385c6 0xfd2031c2a500c6 0x18c05c838b06fe 0x2d6148837880c7) (w 0x10b2031c06307f5 0x22a05bc16502f2 0x70c12340b9813a 0x5e614c852481f7)) (q (w 0xb22031c06307b1 0x12a20d6c22d04d2 0xdfc0f342a584ce 0x6ce13281b283cf) (w 0x17a164c14706e1 0xe0c063405f84ca 0xb8e1c283c4818f 0xbb2105c4e30415))))) (q (q (q (q (w 0x112a174c2e90676 0x1172176c06300d6 0xe0426d4371801e 0x21e03d80868703) (w 0xda2103c48b040d 0xb0a0c2c311030a 0x13f2188c22d04d2 0x794121436980de)) (q (w 0x5820f2c369048e 0x404062407d80fa 0x29e053812a818b 0x406015802f04b1) (w 0x4ae1a981dd09e5 0xaf20e9c3b303a5 0xe42100c2bf0402 0x18c000438380c6))) (q (q (w 0xe16031839c8003 0x3f21c8c063072d 0x18c1d740fd80c6 0xe7603183ac872f) (w 0xe4a07bc06301ed 0x18c261439380c6 0xfe031803e875b 0x3b2106c0630419)) (q (w 0xe0c1d0406380c6 0x3f41d340ed8086 0x1c00583c28707 0xcba1d0c481001e) (w 0xfa1d3c30f044e 0xfe0d181a70312 0xebe14b8293076d 0x84a1d9c0db01d5)))) (q (q (q (w 0xbe423483050606 0x36c28f42138916 0xc160e782e88607 0x5820e9c38503a5) (w 0xede03d80d581aa 0x6921ddc07b0a19 0x36c26b43c3814a 0xf260398084878b)) (q (w 0x1d603a80790709 0x9e03d802704a5 0xe5a03cc27d0581 0x8020c5c1910316) (w 0x61c05a43d5814a 0x45c08c82de816b 0x46610b81ec822f 0x25a056c0ad02d9))) (q (q (w 0x744129416d8062 0x3aa0e8c075070a 0x58a062c0e9018a 0x7aa075c36d05b6) (w 0xcda0b1c2f7045a 0x4ea16fc30905f2 0x4ee179831b0596 0xe1618482f905ad)) (q (w 0x13121ecc36105a9 0xcec18384db02d6 0xe1416780bb0212 0xd54278830905f2) (w 0xe2c21a41098426 0xd04167416b8712 0xb2c17982ce860f 0x3fe10980fe870b)))))))) (q (q (q (q (q (q (q (w 0x31a0c9c2130325 0x84c28040c78426 0xf9e10984dc87bb 0x432003c213000d) (w 0x84c005410d8426 0x3e109800e8017 0x5021f5c2130835 0x84c0ca41418426)) (q (w 0xfbe10984e6832b 0x43a0d5c2130355 0x84c098410f8426 0x84e10983708263) (w 0xb0a008c0070021 0x3c1da4371845a 0x3c00583be87e7 0x2c00843bf800e))) (q (q (w 0xc3416b4011801e 0x4c2186c2fb0192 0x56c0aa80c70292 0xe52063c181093a) (w 0x12fa098c007001e 0x67c29341558302 0x3fa1fbc3e707eb 0x2c1f943fb833e)) (q (w 0x2ec0ab43f3800e 0xdfc08440bf817e 0xdfc1fb84b08213 0x4cc09e80fe82af) (w 0xafc01c811887ef 0x47c1f341198116 0x89c1d38365066e 0xae41d54365861e)))) (q (q (q (w 0x2c09843a78562 0x5561c681548263 0xb1c17d8309060d 0xc4e0648312860f) (w 0xd8409983250665 0xe24163413387ce 0xc2417d82d087ff 0xd601a816c880f)) (q (w 0x5b6193834f0701 0xc9e18581c105ad 0xe0614082890021 0x7ba20dc33b05a5) (w 0x101a216c039039e 0x2a41cc44498176 0x112e05483c68733 0x7ba174c31d05d1))) (q (q (w 0xcd20e6c02d039a 0x3441694455863a 0xcc17541c7838e 0x70429a82128067) (w 0xb4416783570282 0xc2427883cf0682 0x2e602080b88427 0xb7a109c2f90425)) (q (w 0x84c23e42d3845a 0xbae109848e85bf 0xba20a0c3cf0281 0x87c22a42e983b2) (w 0x1176192832e88ab 0xb0a1fdc19d07f5 0x109a10ec21d0556 0x15c1c082c5044a))))) (q (q (q (q (w 0x4ae133812a80af 0xba2112c2f9064d 0x59406342ab85ee 0xb0e0608448818f) (w 0xeca162c38905a5 0x6d40e942d385e2 0xba60ce83ea83a7 0x67e1aa83f1033e)) (q (w 0x12d2193c0cd080d 0xab40ab438185f2 0x115408d80de855b 0x1c08dc2f70556) (w 0xe40f740038006 0x9b41bc43b38112 0xd94198828d023a 0xc8c163830905f2))) (q (q (w 0xdfc1aa84f107ce 0x10541788494823b 0xf9c191832e851b 0xdfc08e84f1045a) (w 0xcda08ec30906aa 0xcc60d38125073e 0xcde1f3842f01fd 0x2c00780070379)) (q (w 0xa0c145813086cb 0x38609380e0880f 0x109e1c4837f0909 0x10be14082890831) (w 0x15e1c6826900ad 0xe360ba8177072d 0xc3c223834300b1 0xc5c182851c888f)))) (q (q (q (w 0xc1603d847706da 0x112614c807b04a1 0x7fc005800f036d 0x94222ac1cb0392) (w 0xbdc18244698532 0x15a182c417031e 0x108202bc41d0162 0x15e18280570892)) (q (w 0xae4182c28b0021 0x14bc1ba810f0562 0xd541ed837f03ce 0x15c215841d069e) (w 0x79e141830480af 0x81a03fc07f01b1 0xd5425784f10506 0x88c19940d9894e))) (q (q (w 0x2840cc430587a6 0xf4e0c3815e86eb 0x4407f82b107e9 0x6040c1817b07b6) (w 0x14ec06c819b0a76 0xb5206cc19b094e 0x1004175417b8a26 0x60e06c842b0302)) (q (w 0xfac1d5819d0a75 0xb561a084f0833b 0xb1c183835708a9 0xfb40c082de85d7) (w 0xc1e15c83f485bf 0x4b419982230799 0x26c27443ab824a 0xa1c13481ad09fe)))))) (q (q (q (q (q (w 0x2fc13482e287b7 0xab614382ac817f 0x19c156844107bd 0xf6a05fc167017e) (w 0x214033820b0696 0x59c05f843f013e 0xe8205fc28700f6 0xbac105c2830516)) (q (w 0xfdc03280fe855b 0xc241a083590626 0x145a032c2eb05f6 0x7fc0dd42e38686) (w 0x5b6154816c85d7 0x10bc0c2c185066d 0xc4e1f2831d063e 0x55a187c30f0831))) (q (q (w 0x14ec10382830562 0x10fa0cfc423033e 0x1ac04241838306 0x5e09c8016840f) (w 0xe3401f40f981f2 0x63409381a4807f 0x1ac03a403f807e 0x60c06c841680d7)) (q (w 0xf7c1d38156824f 0x67209cc4a70966 0x4e414183a707ea 0x3641ef84a706aa) (w 0x112a06cc1270306 0x112406c406b80d6 0xc1c174412788fa 0xe3209cc3550a76)))) (q (q (q (w 0x4b405681a7022e 0x2b605283190436 0x86c1d68177014d 0x129c0cf41178536) (w 0xa5408b415787e2 0xa641b782bf0402 0x12240c28111022f 0x108c052844d07e2)) (q (w 0x55c2478299090e 0x44623e8127014a 0x49e10b82f9065d 0xdac18b80a1057e) (w 0x44406c82990612 0x85c092833281b3 0x91a0abc2bf034e 0xc120a8c50502a2))) (q (q (w 0xc940d38125025a 0x614052815108aa 0xc24207842b0802 0xb1c1ab834304b6) (w 0x55a096c4c102e6 0xc241b58317014a 0x4b414c84c102e6 0x4940c38104825b)) (q (w 0x4419081a70346 0x460b983090856 0xc8c0d180b502ad 0xc241dc81ff07ce) (w 0x10041f340b582e6 0xcca082c3250642 0x4140d38125073e 0x9e41848011016a))))) (q (q (q (q (w 0x4b40b9828b0506 0xc9409382c08023 0x10ac0bd80cf01fe 0xd041a284010772) (w 0x4427883cf0976 0xa0c13c8309014a 0x9e40bc812d0516 0x4608880d9025a)) (q (w 0x2d600882df0841 0x82c21083ed0271 0x366008811104b6 0x115419283ab09c1) (w 0xd5c21083e702a2 0x44418482c70686 0x2d421a840d07da 0x3e2082c1730022))) (q (q (w 0x26c05183cd0446 0xc941d58055034e 0xa2c105842107ce 0x4441848173020a) (w 0x2d421a840d07da 0x88c00b40f98022 0x69404d80a3079a 0xc941d58055031e)) (q (w 0x10840bd80cf01fe 0xd041a2828b0416 0x3e427883cf0982 0x2d421a80d9090a) (w 0xc2400883ed081a 0x6d412740118222 0x3c0de83d8802f 0xa0c005800708aa)))) (q (q (q (w 0xa6c18c40558516 0x4a40c58201052a 0x28e14c81a70346 0xaec008838b0805) (w 0x64408983c2816b 0xdfc20a84ef022e 0x29420884050496 0x2d415d801101b3)) (q (w 0x11a4035821a816b 0x80415f829b03ea 0x10e414c80a1052a 0x441c584bd0a12) (w 0x126a035c0b50576 0xa541c940f989f2 0x28c14d817701c2 0x2d4051c0a50532))) (q (q (w 0x123c226848900d6 0x38615d801106fe 0x384082c29907a9 0xaec008837f091e) (w 0x7440e940e180d6 0x21404480690076 0xee09a807504a6 0x35c0ea407583ea)) (q (w 0xa4c13d82bc81af 0x125410480ac8223 0x3e416780a30596 0xdfc18482f901b2) (w 0xafc10080170386 0x44407082bb0022 0xa5c03a401780d6 0x73c12683b280eb))))))) (q (q (q (q (q (q (w 0xb7406b82e0815b 0x85c01d83c1015a 0x125403a827d0582 0x116c24d82cf0596) (w 0xdfc18482f901b2 0x70c14b82990222 0x38415d8011002e 0x5e03580a500d6)) (q (w 0x114424881050145 0x70c16782cb051a 0x1ac05a82f105de 0xaec008837f002e) (w 0x134200bc0e10612 0x5cc198403b8716 0x96c1bf84f104f2 0x1ae17d830906aa))) (q (q (w 0x1d621c80c70849 0x954102827b0419 0x28e15f82bd0402 0x28c1d7821900f1) (w 0xe4400083a30086 0x1d4000c01500d2 0x2140448067004e 0x28403d801b01c6)) (q (w 0x1ac2444043802e 0x22400b80e30002 0x148c04480270036 0x3b2035c04300f6) (w 0x294035407580d2 0x3e405140438086 0xa6424d800080d7 0x224013801500d6)))) (q (q (q (w 0x5c071807b010a 0x605080430036 0x136a00ac2fd09b1 0xcec0998321041e) (w 0xb0c12d84f100aa 0xdfc1aa80cd064e 0xc441488250802f 0x44021c07b050e)) (q (w 0x10a02ac00102d6 0xf1421340438712 0x423f8011081a 0x46000801102d6) (w 0x6841c48051017d 0x26c0b3801f02e6 0x108c0d08287035a 0x7e008838900aa))) (q (q (w 0x4414382e300b1 0x111a008c01f0612 0xe3200fc269050e 0xbc0f5405585da) (w 0x423e405983e6 0x63c075851c80d7 0x10c035407980f6 0xa1c03283fe8087)) (q (w 0xab2032c3890586 0x5ac0a1803b0422 0x421a82fb0612 0x400b84208077) (w 0x5c03c8484802f 0x10c03280010076 0xa841df40118022 0x9a4188801f043a))))) (q (q (q (q (w 0x423f82870712 0x70c25a40018022 0x10c00082cb05ea 0x4603784fa8003) (w 0x37a00bc31d0a05 0x7e17382e5006e 0xf8a01dc28106e1 0xfbc0b140438546)) (q (w 0x3c00383bf036e 0xea032c2670016 0xbf416b403b853a 0x76400b406b8386) (w 0x9cc049401786a6 0x34427a84ec80f3 0x28e00084608127 0x29620f80010839))) (q (q (w 0x1362056c18f06d9 0x2d606080bb05f2 0x91205dc0b10931 0x114c04240bf84c6) (w 0x143a060c0a10232 0x8dc28840338066 0x3460ee8162818f 0x35e1f781d7000d)) (q (w 0x36609b83dd0281 0x36206fc30b0709 0x17c0f340d98716 0x17e20e80a50366) (w 0xef2052c2ed072d 0x17c21140e186a2 0x8c417f814480bf 0xc8415980e081d7)))) (q (q (q (w 0x5e179801681c3 0x10a2028c0ab00a1 0xdfc253405f80be 0x43c09184da81db) (w 0x3e61bf835506ee 0xc52082c23d09a9 0x1154167410f819e 0x4dc1e981ae8223)) (q (w 0x60403d8389030a 0x732089c00107ca 0x84c00182ab03b2 0xa04110811b05ee) (w 0x5540898289085e 0x15c1c4818107ca 0xd8a001c0b10002 0xdcc217829f061e))) (q (q (w 0x11b41aa834f02da 0xc4c00184310776 0xe1c4800100ae 0x24a02bc287085d) (w 0x99c068406f80de 0x2fe11980be8127 0x472068c38b0425 0x7fc032411385f2)) (q (w 0x37e0e080de80cb 0x5c09581c100c9 0x12da032c2d90126 0x24e1a982cb05ea) (w 0x45e20980010811 0x145a05fc1cb017d 0xdf208cc23504fe 0xa6424f83770652)))))) (q (q (q (q (q (w 0x57c12881870522 0x1ac00a841b0682 0x36c20980cd05fa 0x123421481c302c2) (w 0xf4200ac46b0906 0x5dc21e406b8152 0x63422b8497014a 0x372052c43d0312)) (q (w 0xdec03e80e5002a 0x6341cb839d01fa 0x9c05281a70312 0x57c04282070112) (w 0xaec24b845700f6 0x1d200ac43d0156 0x69c00a8129014e 0x2241038027014a))) (q (q (w 0x10f4055815f010a 0xdda00ac07b08ae 0x127a013c35b0562 0x52c1a6834f09be) (w 0xda428a83b504de 0x70c16583fd038e 0x1d62148235039e 0xd4c157803304c1)) (q (w 0x89c0f740338472 0xb401983f30382 0x24c00b83530a1e 0x35415540178596) (w 0x46422484828067 0x37c03d803307e6 0x127c00b847908d6 0x1d424140178276)))) (q (q (q (w 0x11ac06f83f30232 0x7740ec81e108f2 0x23c0ac4017802e 0x1d60e4810e8067) (w 0xfc07e82ed0791 0x4ba01fc09f026a 0xec401ec08b007a 0xe3407b80fd05da)) (q (w 0x1dc03984cb094a 0x144286817502ee 0x143403b803f0156 0x99c05d40518036) (w 0x31203ec38f045a 0x8c4022408f8706 0xfe401f4045828e 0xb405e403f8156))) (q (q (w 0x32407780f5005b 0xb12049c13d05f6 0xbcc00f409f81b2 0x7e1a7831b0596) (w 0x4940a384e505a5 0x29e0bf805e814b 0x17a05bc0b700bd 0xaa411d40bb8302)) (q (w 0x1b422740bd853e 0xdd41348482818b 0x326033826508f2 0x14c11780b30325) (w 0x21c04e803907a2 0xff41ba84830332 0x21e152848280a7 0x21a042c0850142))))) (q (q (q (q (w 0x5fc0a980cf003a 0x11e41fe81970326 0x14e03380c500a6 0x14c1fe84e30325) (w 0x1d400e40538826 0xa9c12484830016 0x21403880610326 0xff403380c902e2)) (q (w 0xa9c25140618496 0x33c03ac01d0906 0x65c0c9817f02b6 0x20c042c24b07fa) (w 0x5bc23c406180c2 0x11e2030c18700c2 0x57c038807b010a 0xd2c03080c5030e))) (q (q (w 0x104c029833f0692 0x1d4179806e80a7 0x1ec06d84790926 0x1860af815d00e2) (w 0x16a037c2690955 0x43402780490452 0x6aa027c14907fa 0x5a4046405b87fa)) (q (w 0x124012804d012a 0xe441d281c50142 0xdd4147806904d6 0x9e402d8173029a) (w 0x184009814908ae 0x120c1cc83d100fe 0x4e23c807b067e 0x13c00981c5048d)))) (q (q (q (w 0x1bc241839907a2 0xed41b3847900f6 0x4e062834b0296 0x4600980110919) (w 0x124a00bc2f5002d 0x11e400b80258606 0x34c20980e70093 0x104c02980130022)) (q (w 0x4e1528011818a 0x77c13281c30181 0x92c241801d00ce 0x120c00e80e7009b) (w 0x44209824b0026 0x124c00b848c8023 0x4e23c84130606 0x39c00e40118022))) (q (q (w 0x13406240178496 0x39a00bc483002e 0x14b2018c031018a 0x25c0d4807900da) (w 0x98c12c80310132 0x31405f4031854e 0xc40408083076a 0x104c0098017091a)) (q (w 0x7425640118022 0xf42009c1a10496 0x1ec0448041015e 0x4c23c40318136) (w 0x2c400b40138062 0x4c02484130022 0x133a008c4130022 0x423140138712))))))))) (q (q (q (q (q (q (q (w 0xc6040825e802f 0x7e2024c1db03d5 0x28c23740198032 0x5e00b8470809b) (w 0xbaa027c01d00bd 0x742054053800e 0x2c029401d88de 0x9dc02e81b680a7)) (q (w 0x11c2010c2410042 0xd4085405b854e 0x9640408394806b 0x1024132836708b2) (w 0x45c20582b503ae 0x1164010405d80be 0x13240988357055e 0x102c11982650876))) (q (q (w 0xf5c2098117080e 0x962010c05d0812 0x8ac009405d8102 0x1860a5805e8027) (w 0x1341f2809f08c5 0x147a034c24b0892 0x1a421880ad05b6 0x132034c4650a3a)) (q (w 0x1a412584490006 0x3c40a780f28007 0x1b6036805e80d3 0x17a037c16500bd) (w 0x33402f407182fa 0x1e6083805e80eb 0x17a03dc3e700bd 0xd9c02f407f8956)))) (q (q (q (w 0x20e0f2805e8103 0x17a042c36900bd 0x44c02f4087838e 0x236063805e8113) (w 0x17a04ac0c500bd 0x7402f40118022 0x17e034805e803b 0x11ca00fc01f08e5)) (q (w 0x11e2034c195014a 0xe3c05881b10176 0x266205806f0286 0xa9418883890129) (w 0x8cc1338243054e 0x9fc018800e812b 0x62018c095050a 0x6611f81ed0202))) (q (q (w 0x8cc00c833d03f1 0xa1c1fe401983ae 0x8b415182a50032 0xfcc13380950062) (w 0x254143827f050a 0xf9406884628033 0x1d416b40318176 0x7c238409585fa)) (q (w 0x3fa00fc40b05e2 0x11c403780b70126 0x10cc1f4831b0646 0xf2c10b84428127) (w 0xa4417f80eb066a 0x264237819b06f2 0xe1c07181430126 0xbe400e40938866))))) (q (q (q (q (w 0x761c383350576 0x7423783870a71 0x110c1e5401d8336 0x26614882170462) (w 0x264237822b0179 0x2661c3819b06f2 0x1a620583e900d1 0x7603480990039)) (q (w 0xf2c09a8041011d 0x29c0d782c90136 0x58403b80730336 0xc8c239801f01b6) (w 0x102c034801d0636 0xe1c22283e90126 0x26c01a401d8866 0xc24088401f8582))) (q (q (w 0x12201ac28f06ca 0xd2024c00b043e 0x6ec0f58241045a 0x2d40dc81f703f2) (w 0x1a60e1808d05f2 0x126024822700b1 0x1ce043834700fd 0x1cc0e1804900d1)) (q (w 0x2e4206404985f2 0x85c00f8069879a 0x14cc033811903f6 0x164118827104f2) (w 0x7f419d81710596 0x23405a82f900e6 0x8d40e1824104da 0xcb402f401f8092)))) (q (q (q (w 0xbc01b801f012a 0x2d403981fd00b2 0x12411a8533011a 0x25a00fc1c305f2) (w 0x9c4033808b0136 0x8d4299824104da 0x7c4014802b0072 0x1cc02481fd003e)) (q (w 0x70c04680b505f2 0x1d42908068803f 0x85c118801f09b2 0x904033827900b2) (w 0x46411a81fd0a66 0x2d404680730092 0x104a00fc2f90386 0x89c1f94029878e))) (q (q (w 0xa41e8402b843e 0x284015851500ce 0x85c0e1852104f2 0x45407d40298462) (w 0xd1c02082830152 0xb3c205823b0796 0x70c01483090002 0x8c400f826505f2)) (q (w 0xd2014c21f044e 0x2a41e5402b8506 0x252017c06b0002 0x25201ac1c30612) (w 0x24407f85270656 0x127c1ad83fb04ee 0xd423c83f30532 0xb0415f82790522)))))) (q (q (q (q (q (w 0x87c1138217016a 0xbc0e18029061a 0xa600f82650462 0xbe11b823500a5) (w 0x25419683b701e1 0x7a417c81c300ea 0xbc014826508de 0x7c1348227043e)) (q (w 0x10404e825c806b 0x99411883cd08de 0x87c0178029081a 0xd400f8269044e) (w 0x9c194835c8053 0x9940268482804f 0x11e2017c01f04d2 0x1124184801f04ca))) (q (q (w 0x70c04a8035805e 0x3a421682e0806f 0x102c23982f101b6 0x401280208073) (w 0xb5c06180370072 0xbe40e18035070a 0x96014801f04ca 0x401780110029)) (q (w 0xcbc10a802a8023 0x3b4084837f04b6 0x9a417c81c30612 0xcec19c4015803e) (w 0x102c01f802e8057 0x9423d801d08ea 0x4400f82650036 0xc8415c802a8023)))) (q (q (q (w 0x11ec00a8478803b 0x94014801f04ca 0xc3405a83fa802b 0x7600e81c30022) (w 0xb5c00e802706c9 0xd0419d82f9044a 0x70c008830d07f6 0x127c0088075016a)) (q (w 0x600a8001004a 0x4417c807509b1 0x117403d40018002 0x8c168401186be) (w 0xaec017845e802b 0x7e07a8020803b 0xe82011c0750041 0xe02012c2b5055e))) (q (q (w 0xe6c18482f9002a 0x641d44015837a 0x5600a83b4804f 0xa9c012400d801a) (w 0xa60578044804b 0x42015c0010111 0x50c010401186c2 0xd617d8020805f)) (q (w 0x8201bc06f0041 0x12c0104039808e 0x860778020807f 0x120a022c0e302cd) (w 0x2400640478146 0x3c0134005800a 0xa2414080070016 0x3616a82028013))))) (q (q (q (q (w 0x1401a80230022 0x2c0038014804f 0xac2314007801e 0x1a005c46b07ca) (w 0x38407c800f8506 0x562015c35101da 0x2140418061020a 0x5c412b81e3098e)) (q (w 0x99416680010102 0x126002823306a2 0x124002802b0015 0xadc00580190016) (w 0xae18080ac8033 0x1a024c2af000d 0xe24009803b0086 0xee00280fe8027))) (q (q (w 0x42021c00501ad 0x142634011800a 0x84016801e800b 0xfc01c8014803f) (w 0xb1c1a08202805b 0x127c00c84788073 0x3601a800c807f 0x4e13182870025)) (q (w 0x122007c28b001d 0xbc2694049856a 0x9d402e80148097 0x3c0e28043056a) (w 0x99426482450506 0xe2007c43b0466 0xe60118389006a 0x142021c071079d)))) (q (q (q (w 0x4005846d08ce 0x11ac0008030809b 0x13602680010862 0x136026800108c1) (w 0xe402b8221004d 0x9e000846b0712 0x3400482210021 0xd401183890072)) (q (w 0x36013804c8013 0xb1403c811f0075 0x461c4804307c2 0x1141e280650926) (w 0x4401f40278342 0x684022824b004e 0x72006c04d001a 0x4005846d0006))) (q (q (w 0x6026800108d6 0x4840104003801a 0xdc017804b003e 0x8c032822d087a) (w 0x1340018009006a 0x10f402280108013 0x24001804d00fa 0x116400a40018002)) (q (w 0x124001c08104ca 0x26007843b00da 0x18c1d880550079 0x57c1ce80f700ee) (w 0x1294015810302ea 0x6c0c784cb0346 0x2e00080ab009e 0x2e0058001086d))))))) (q (q (q (w 0x11bc23080090905 0x85c0df400b8016 0xad415782bf000e 0xb400280030522) (w 0x4fa001c2650102 0x16030806d0066 0x99400480a10006 0xc423540038466)) (q (w 0x52001c00b0006 0xc23e4005800a 0x402780038002 0x27408a80ca800f) (w 0x11641e680250082 0x1413282330052 0x8cc04082650012 0xc003800b08c2))) (q (w 0x1124001c00108e2 0x400b848c800b 0x140238002800f 0x16c00984628007) (w 0x123400084710006 0x92c00340038002 0x6400340038006 0x18001091e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2696382 : (runProg 5 (evenMask 217) (s2696382,get4 s2696382 0) p2696382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h58 h60 h64 h76 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2696382 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1907 37),Z4016,(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 Z551 79),Z2358,Z4136,(R u79 Z551 79)⟩,⟨(R u21 Z1077 21),(R u37 (R u21 Z2716 21) 37),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1539,Z3293,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z2045 120),(R Z4041 u26 26),(R u65 Z70 65)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u79 Z2412 79),(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1168 85),(R u120 Z2840 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1606,Z3351,Z1606,Z1606⟩⟩,⟨⟨(R u12 Z158 12),(R Z2164 u122 122),(R Z4081 u42 42),(R u12 Z158 12)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u120 Z1223 120),(R u121 Z2939 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 Z1750 100),Z3825,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u65 Z449 65),Z2222,(R Z4115 u42 42),(R u65 Z449 65)⟩,⟨(R Z988 u91 91),(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z3204,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1801 100),Z3991,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1961 37),(R Z4023 u42 42),(R u65 Z26 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2369,(R Z4142 u50 50),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1107 85),(R u120 Z2790 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u27 Z1554 27),(R u120 Z3304 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u65 Z115 65),(R u100 Z2050 100),(R (R Z4048 u26 26) u62 62),(R u65 Z115 65)⟩,⟨(R u12 Z795 12),Z2416,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨Z1193,(R u120 Z2887 120),Z1193,Z1193⟩,⟨Z1639,Z3501,Z1639,Z1639⟩⟩,⟨⟨(R u100 Z180 100),(R Z2169 u122 122),Z4085,(R u100 Z180 100)⟩,⟨Z922,Z2487,Z922,Z922⟩,⟨(R u121 Z1268 121),(R u121 Z2943 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1755,Z3898,Z1755,Z1755⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u100 Z2260 100),(R Z4119 u42 42),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2643,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u21 Z1461 21),(R Z3210 u122 122),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u100 Z1862 100),Z3998,(R u100 Z1862 100),(R u100 Z1862 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1987 101),Z4028,(R (R u65 Z34 65) u69 69)⟩,⟨(R u79 Z660 79),Z2382,Z4148,(R u79 Z660 79)⟩,⟨Z1129,(R u120 Z2794 120),Z1129,Z1129⟩,⟨Z1562,Z3317,Z1562,Z1562⟩⟩,⟨⟨(R u65 Z127 65),(R u120 (R u100 Z2056 100) 120),(R Z4068 u42 42),(R u65 Z127 65)⟩,⟨(R u79 Z813 79),(R u79 Z2424 79),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1213,(R u120 Z2907 120),Z1213,Z1213⟩,⟨Z1658,Z3545,Z1658,Z1658⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4089,(R (R Z298 u69 69) u78 78)⟩,⟨Z929,(R Z2589 u122 122),Z929,Z929⟩,⟨Z1331,(R u121 Z3037 121),Z1331,Z1331⟩,⟨Z1785,(R Z3916 u62 62),Z1785,Z1785⟩⟩,⟨⟨Z512,(R u101 Z2311 101),(R Z4125 u50 50),Z512⟩,⟨Z1038,(R u60 Z2656 60),Z1038,Z1038⟩,⟨(R u85 Z1490 85),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u100 Z1868 100),(R Z4002 u50 50),(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2026,(R Z4036 u26 26),(R u65 Z63 65)⟩,⟨(R u79 Z775 79),Z2388,(R Z4159 u62 62),(R u79 Z775 79)⟩,⟨(R u21 Z1144 21),(R Z2830 u56 56),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1588,Z3322,Z1588,Z1588⟩⟩,⟨⟨Z141,(R u121 Z2102 121),Z4073,Z141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z2428 79),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1218 120),(R u121 Z2935 121),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3668,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z404,Z2218,(R Z4100 u62 62),Z404⟩,⟨(R u27 Z944 27),Z2594,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R Z1339 u122 122),(R u121 Z3138 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u100 Z1797 100),(R Z3983 u26 26),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u12 Z521 12),Z2329,(R Z4131 u62 62),(R u12 Z521 12)⟩,⟨(R u85 Z1060 85),(R u120 (R u100 Z2685 100) 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1527,Z3261,Z1527,Z1527⟩,⟨(R u101 Z1894 101),Z4008,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1936 101),Z4019,(R u65 Z19 65)⟩,⟨(R u79 Z556 79),Z2361,(R Z4139 u62 62),(R u79 Z556 79)⟩,⟨(R u21 Z1078 21),(R u101 (R u85 Z2736 85) 101),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1541,Z3294,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z2047 120),(R (R Z4042 u26 26) u50 50),(R u65 Z71 65)⟩,⟨(R u14 Z791 14),Z2413,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u85 Z1170 85),(R u120 Z2841 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3352,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R Z164 u36 36),(R Z2166 u122 122),(R Z4082 u42 42),(R Z164 u36 36)⟩,⟨Z883,Z2482,Z883,Z883⟩,⟨(R u120 Z1226 120),(R u121 Z2940 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u100 Z1752 100),Z3854,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u65 Z450 65),Z2250,(R (R Z4116 u42 42) u50 50),(R u65 Z450 65)⟩,⟨Z989,Z2627,Z989,Z989⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z3205 u122 122),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨Z1817,Z3992,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1969 37),Z4024,(R u65 Z27 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2372,(R Z4143 u50 50),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1108 85),(R u120 Z2791 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1557,(R u120 Z3305 120),Z1557,Z1557⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z2051 120),(R Z4049 u26 26),(R u65 Z116 65)⟩,⟨(R u12 Z796 12),(R u79 Z2417 79),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1196,(R u120 Z2899 120),Z1196,Z1196⟩,⟨Z1653,Z3517,Z1653,Z1653⟩⟩,⟨⟨(R u100 Z183 100),Z2170,Z4086,(R u100 Z183 100)⟩,⟨Z923,(R u121 Z2516 121),Z923,Z923⟩,⟨(R u121 Z1271 121),(R u121 Z2944 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1758,Z3908,Z1758,Z1758⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z2276,(R (R Z4122 u42 42) u62 62),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2644,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u85 Z1475 85),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u100 Z1865 100),Z3999,(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1995 101),(R Z4032 u62 62),Z35⟩,⟨(R (R Z669 u69 69) u78 78),Z2383,(R Z4152 u62 62),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1131 21),Z2797,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u79 Z1582 79),Z3318,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z2093 121),Z4069,(R u65 Z128 65)⟩,⟨Z823,Z2425,Z823,Z823⟩,⟨(R u120 Z1215 120),(R u120 Z2909 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1659,Z3651,Z1659,Z1659⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4090,(R u79 Z331 79)⟩,⟨Z932,(R Z2591 u122 122),Z932,Z932⟩,⟨(R Z1336 u122 122),(R u121 Z3039 121),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z1787 u36 36),Z3917,(R Z1787 u36 36),(R Z1787 u36 36)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R u101 Z2317 101),Z4126,(R u27 (R u12 Z515 12) 27)⟩,⟨Z1040,(R u120 Z2674 120),Z1040,Z1040⟩,⟨Z1500,Z3258,Z1500,Z1500⟩,⟨(R u100 Z1870 100),Z4003,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2034 u36 36) u56 56),(R Z4037 u26 26),(R u65 Z64 65)⟩,⟨Z777,Z2390,Z4160,Z777⟩,⟨(R u85 Z1156 85),(R u120 Z2837 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u79 Z1589 79),Z3325,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z2106 121),Z4074,(R u12 Z149 12)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2435,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1219,(R u121 Z2936 121),Z1219,Z1219⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3670,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z405,Z2219,Z4101,Z405⟩,⟨(R u27 Z945 27),Z2613,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1340 u122 122),(R u121 Z3143 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u100 Z1798 100),(R Z3984 u26 26),(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R u14 Z2333 14),Z4132,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u85 Z1062 85),(R u120 Z2686 120),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1530,Z3262,Z1530,Z1530⟩,⟨(R u101 Z1895 101),(R Z4013 u62 62),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1959 37),Z4020,(R u65 Z22 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2366,Z4140,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1103 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1544,(R u120 Z3298 120),Z1544,Z1544⟩⟩,⟨⟨Z87,(R u100 Z2048 100),(R Z4044 u26 26),Z87⟩,⟨(R u14 Z793 14),Z2414,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1182,(R u120 Z2842 120),Z1182,Z1182⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3445,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u100 Z174 100),(R Z2167 u122 122),Z4083,(R u100 Z174 100)⟩,⟨(R (R Z908 u26 26) u50 50),Z2484,(R (R Z908 u26 26) u50 50),(R (R Z908 u26 26) u50 50)⟩,⟨(R u120 Z1227 120),(R u121 Z2941 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u100 Z1753 100),Z3866,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨Z455,(R u100 Z2251 100),(R Z4117 u42 42),Z455⟩,⟨Z995,Z2641,Z995,Z995⟩,⟨Z1431,(R Z3206 u122 122),Z1431,Z1431⟩,⟨(R u100 Z1846 100),(R Z3996 u42 42),(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1972 37),Z4025,(R u65 Z31 65)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z2377 u78 78),(R (R Z4146 u50 50) u62 62),(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1109 85),(R u120 Z2792 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u27 Z1558 27),Z3306,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 (R u100 Z2054 100) 120),Z4065,(R u65 Z117 65)⟩,⟨Z797,(R u79 Z2418 79),Z797,Z797⟩,⟨Z1199,(R u120 Z2901 120),Z1199,Z1199⟩,⟨Z1654,Z3521,Z1654,Z1654⟩⟩,⟨⟨Z247,Z2188,(R Z4087 u50 50),Z247⟩,⟨Z924,Z2537,Z924,Z924⟩,⟨Z1319,(R (R u121 Z2945 121) u122 122),Z1319,Z1319⟩,⟨Z1763,Z3909,Z1763,Z1763⟩⟩,⟨⟨Z495,(R u101 Z2304 101),(R Z4123 u42 42),Z495⟩,⟨(R (R Z1015 u28 28) u148 148),Z2645,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u85 Z1481 85),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u100 Z1866 100),Z4000,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1998 101),Z4033,(R u1 Z37 1)⟩,⟨(R (R u14 Z695 14) u142 142),Z2385,Z4153,(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1133 21),Z2798,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1583,Z3319,Z1583,Z1583⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z2096 121),Z4070,(R u65 Z129 65)⟩,⟨Z830,(R u79 Z2426 79),Z830,Z830⟩,⟨Z1216,(R u120 Z2910 120),Z1216,Z1216⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3661,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4092,(R u79 Z346 79)⟩,⟨Z936,(R Z2592 u122 122),Z936,Z936⟩,⟨(R Z1337 u122 122),(R u121 Z3132 121),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z1788 u36 36),Z3981,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u12 Z516 12),(R u101 Z2320 101),Z4127,(R u12 Z516 12)⟩,⟨Z1041,(R u100 Z2676 100),Z1041,Z1041⟩,⟨(R u14 Z1503 14),Z3259,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4004,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u100 Z2042 100),(R (R Z4039 u26 26) u42 42),(R u65 Z67 65)⟩,⟨(R u14 (R u12 Z788 12) 14),Z2409,Z4161,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1157 85),(R u120 Z2838 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u79 Z1595 79),Z3327,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z2109 121),(R Z4077 u62 62),(R u12 Z152 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1221 120),(R u121 Z2937 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3689,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u65 Z437 65),Z2220,Z4102,(R u65 Z437 65)⟩,⟨Z959,(R (R (R Z2615 u49 49) u59 59) u179 179),Z959,Z959⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u121 Z3144 121),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1799 100),Z3987,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u27 Z528 27),(R u14 Z2344 14),(R Z4133 u50 50),(R u27 Z528 27)⟩,⟨(R u85 Z1069 85),(R u100 Z2689 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1533,Z3263,Z1533,Z1533⟩,⟨(R u101 Z1898 101),(R Z4014 u62 62),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 Z1960 37),Z4021,(R u65 Z23 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2367,(R Z4141 u50 50),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1106 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1553,(R u120 Z3299 120),Z1553,Z1553⟩⟩,⟨⟨(R u1 Z92 1),(R u120 (R u100 Z2049 100) 120),(R Z4045 u26 26),(R u1 Z92 1)⟩,⟨(R u12 Z794 12),(R u79 Z2415 79),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1187,Z2849,Z1187,Z1187⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3495,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u100 Z177 100),(R Z2168 u122 122),Z4084,(R u100 Z177 100)⟩,⟨Z920,Z2486,Z920,Z920⟩,⟨(R u120 Z1228 120),(R u121 Z2942 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u100 Z1754 100),Z3868,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨Z459,(R u100 Z2254 100),(R Z4118 u42 42),Z459⟩,⟨(R (R Z1011 u28 28) u148 148),Z2642,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),(R Z3207 u122 122),(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩,⟨(R u100 Z1855 100),Z3997,(R u100 Z1855 100),(R u100 Z1855 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1986 101),(R Z4026 u50 50),(R u65 Z32 65)⟩,⟨(R u79 Z657 79),(R Z2379 u78 78),(R Z4147 u50 50),(R u79 Z657 79)⟩,⟨(R u85 Z1111 85),(R u120 Z2793 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u27 Z1560 27),(R u120 Z3310 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z2055 100),Z4066,(R u65 Z118 65)⟩,⟨(R u79 Z811 79),(R u79 Z2421 79),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R Z1205 u56 56),(R u120 Z2906 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1656,Z3524,Z1656,Z1656⟩⟩,⟨⟨Z286,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z4088 u50 50),Z286⟩,⟨Z927,(R Z2588 u122 122),Z927,Z927⟩,⟨Z1328,(R u121 Z3036 121),Z1328,Z1328⟩,⟨Z1765,(R Z3910 u50 50),Z1765,Z1765⟩⟩,⟨⟨Z505,(R u101 Z2310 101),Z4124,Z505⟩,⟨Z1037,Z2647,Z1037,Z1037⟩,⟨(R u85 Z1487 85),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u100 Z1867 100),(R Z4001 u50 50),(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2011,(R Z4035 u26 26),(R u65 Z62 65)⟩,⟨(R u79 Z772 79),Z2387,(R Z4158 u62 62),(R u79 Z772 79)⟩,⟨(R u21 Z1140 21),Z2806,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u79 Z1587 79),Z3321,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z2100 121),(R Z4071 u50 50),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z2427 79),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 Z1217 120),(R u120 Z2911 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3665,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z403,Z2217,(R Z4099 u62 62),Z403⟩,⟨Z943,(R Z2593 u122 122),Z943,Z943⟩,⟨(R Z1338 u122 122),(R u121 Z3137 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u100 Z1796 100),Z3982,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z2325,Z4128,(R u27 (R u12 Z520 12) 27)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u100 Z2679 100) 120),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u14 Z1514 14),Z3260,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u101 Z1890 101),Z4006,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 (R u100 Z2043 100) 120),(R Z4040 u26 26),(R u65 Z69 65)⟩,⟨(R u14 (R u12 Z789 12) 14),Z2411,(R Z4167 u62 62),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1159 85),(R u120 Z2839 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u79 Z1599 79),Z3328,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u12 Z155 12),Z2161,Z4078,(R u12 Z155 12)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1222,(R u121 Z2938 121),Z1222,Z1222⟩,⟨(R u100 Z1749 100),Z3756,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u65 Z443 65),Z2221,(R Z4114 u42 42),(R u65 Z443 65)⟩,⟨(R Z983 u91 91),(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z3200,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1800 100),Z3988,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R u27 Z532 27),Z2356,Z4134,(R u27 Z532 27)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 (R u100 Z2692 100) 120),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1537,(R u120 Z3292 120),Z1537,Z1537⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4015,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2696382 ok2696382)
