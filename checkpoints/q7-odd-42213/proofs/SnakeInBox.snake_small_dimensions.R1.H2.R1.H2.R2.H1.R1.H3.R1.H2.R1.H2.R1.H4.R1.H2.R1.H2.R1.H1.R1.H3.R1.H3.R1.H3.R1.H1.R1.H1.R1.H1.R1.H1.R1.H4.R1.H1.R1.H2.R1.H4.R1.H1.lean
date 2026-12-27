import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021539) (lf 57349) (lf 57349)) (lf 7315267629) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 9887797121270329483268) (lf 125356540198966) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557187603) (lf 14295916691) (lf 1117027413064843444)) (node (node (lf 14429905047) (lf 131956697071716) (lf 14429905047) (lf 14429905047)) (lf 33538661785629) (lf 123160135155924) (lf 1157564758318907584)) (node (lf 303139) (lf 1614019) (lf 486445941139456036) (lf 3293515))) (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 7449731143) (lf 62129722695761)) (node (node (lf 7674566190327676371080) (lf 131954281152576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988905898004) (lf 9003002017000365523092) (lf 17181909238)) (node (lf 10738630792) (lf 69823350956079) (lf 140202833862875) (lf 3326221)) (node (lf 99517145063557) (lf 125908377182341) (lf 468430992672604198) (lf 3342691))) (node (node (node (lf 2617434119) (lf 1376323) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 53331750412305) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 9076798001593970114710) (lf 8188166204)) (node (lf 10805764239) (lf 140200551866551) (lf 1843297) (lf 3309861)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 1621357445551800420) (lf 100065222246416))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 123709085556881) (lf 2023651)) (node (node (lf 14295670933) (lf 125358687682646) (lf 14295670933) (lf 14295670933)) (lf 16845889723) (lf 6510321755) (lf 9445881521099197104318)) (node (lf 53328528777233) (lf 106115691323553) (lf 1153045214564941984) (lf 3277119)) (node (lf 792726454291169416) (lf 1679555) (lf 7315693645) (lf 12214255644)))) (node (node (node (node (lf 286727) (lf 12885426211) (lf 286727) (lf 286727)) (lf 4094009357) (lf 14832771277) (lf 132507192058031)) (node (node (lf 112161729912964) (lf 131953610063926) (lf 112161729912964) (lf 112161729912964)) (lf 12282405043) (lf 1744981) (lf 16712130743)) (node (node (lf 12282159239) (lf 15772467302) (lf 12282159239) (lf 12282159239)) (lf 95507501207548606221221916) (lf 1826911) (lf 3195139)) (node (lf 1351843) (lf 1613893) (lf 1062975421309026468) (lf 3293521))) (node (node (node (lf 9463472261) (lf 876579) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 4058707078566841466894) (lf 508967238281003056)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098981675319574676) (lf 52232641470487) (lf 1007707)) (node (lf 12550627475) (lf 11732696719620923932718) (lf 15101321431) (lf 3211543)) (node (lf 125905692565637) (lf 56630687883271) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 10134560903) (lf 15033761888) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 12396644407632502292496) (lf 1007699)) (node (node (lf 46732801122323) (lf 17046683715) (lf 46732801122323) (lf 46732801122323)) (lf 1107989974220161174) (lf 8255168603) (lf 69827243532351)) (node (lf 14966841505) (lf 17114325175) (lf 53332622934096) (lf 3309863)) (node (lf 127005875364007) (lf 114362498449544) (lf 876643) (lf 116557896908816))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 132503030833321) (lf 16174948497) (lf 2056403)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026805) (lf 53332555767885) (lf 141304358969569)) (node (lf 1297089471455658000) (lf 141300197630113) (lf 1859683) (lf 3178821)) (node (lf 385059) (lf 1794255) (lf 132507057823917) (lf 14227767324)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 15906611405) (lf 140203773452463)) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 46734747664404) (lf 16577781975)) (node (node (lf 10805764245) (lf 16108052592) (lf 10805764245) (lf 10805764245)) (lf 105565801365676) (lf 69825498701911) (lf 3293443)) (node (lf 1351717) (lf 11953940561512599404548) (lf 1892455) (lf 3178845))) (node (node (node (lf 10000375941) (lf 16107462768) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 14027448463) (lf 141303419363537)) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 47834259308566) (lf 8255135803)) (node (lf 33537319477275) (lf 140200686117051) (lf 140202699612375) (lf 3326231)) (node (lf 8412526040113556504708) (lf 15503843527) (lf 1108012517094375590) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1925288) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 14027448465) (lf 679987)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 16846135515) (lf 69827176415294)) (node (lf 855771900466610318) (lf 35738356260897) (lf 53332488618016) (lf 3260715)) (node (lf 8486285992611741450374) (lf 647245) (lf 1925347) (lf 126453501706256))) (node (node (node (lf 11342585993) (lf 136351522422836) (lf 11342585993) (lf 11342585993)) (lf 132504104607913) (lf 5839167571) (lf 1728691)) (node (node (lf 1237139) (lf 126458870415456) (lf 1237139) (lf 1237139)) (lf 4094124085) (lf 53332555702301) (lf 141304358772929)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 8634112179769926238370) (lf 3211591)) (node (lf 1532077) (lf 1053962173398220994) (lf 1957999) (lf 15435874332)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 2951695233922430500872) (lf 125357211287616) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988906012708) (lf 1098999269653364932) (lf 140754200477940)) (node (node (lf 87970997764232) (lf 17047576702) (lf 87970997764232) (lf 87970997764232)) (lf 35738356244535) (lf 12913153249393756520526) (lf 3178761)) (node (lf 10773348923200854310916) (lf 15369674949) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 16040845519) (lf 141303419117745)) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (lf 34088551858198) (lf 999917328870719638) (lf 1144052309766652090)) (node (lf 3394471143134332141580) (lf 12953575599) (lf 14967038159) (lf 3244321)) (node (lf 10846928735012479320070) (lf 15503777927) (lf 66527500755045) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (lf 11216124826914795126800) (lf 15101206733) (lf 2007267)) (node (node (lf 14295408787) (lf 131955623329876) (lf 14295408787) (lf 14295408787)) (lf 12819341499) (lf 16846119067) (lf 141304358887615)) (node (lf 999903581619536014) (lf 292768064666468384) (lf 123709890896033) (lf 3309875)) (node (lf 97318121824393) (lf 745551) (lf 62129722662989) (lf 286748))) (node (node (node (lf 15944059559941) (lf 13087719478) (lf 15944059559941) (lf 15944059559941)) (lf 8855301943827497320592) (lf 5839151123) (lf 16712114357)) (node (node (lf 1499287) (lf 136354475212896) (lf 1499287) (lf 1499287)) (lf 4362575925) (lf 6241755165) (lf 141303419248833)) (node (lf 15100813457) (lf 565315) (lf 59930162520101) (lf 3162443)) (node (lf 1925307) (lf 7315529805) (lf 69826572574799) (lf 16643981340))))) (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (lf 4094009381) (lf 7315496973) (lf 110621361578709332567638062)) (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 3959873587) (lf 14698602707) (lf 17114800375)) (node (node (lf 12282159251) (lf 136354743648356) (lf 12282159251) (lf 12282159251)) (lf 4094074925) (lf 123160135155916) (lf 1157561459784024256)) (node (lf 319523) (lf 1630403) (lf 468429893160960036) (lf 3342667))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 5302181903) (lf 62129722695729)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103915996881045) (lf 1098999269653250196) (lf 17181909236)) (node (lf 1269787) (lf 69823216705591) (lf 15101321435) (lf 3178773)) (node (lf 125906229469349) (lf 8412670172895966150788) (lf 495453140528185382) (lf 3211625))) (node (node (node (lf 4764917767) (lf 1597608) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 62128917192781) (lf 1153054011731607728)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 1794139) (lf 8188035132)) (node (lf 12819112087) (lf 17114325179) (lf 53332690051153) (lf 3326245)) (node (lf 100616656707719) (lf 14027382981) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 11342520455) (lf 117659824472116) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 132505178579089) (lf 2023635)) (node (node (lf 117110136283269) (lf 126458199326806) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 53330676293661) (lf 106115557105825) (lf 9445746397716005126304) (lf 3309887)) (node (lf 92919873962120) (lf 1794253) (lf 7315693613) (lf 12885426204)))) (node (node (node (node (lf 286739) (lf 12886237248) (lf 286739) (lf 286739)) (lf 7315365933) (lf 15906513101) (lf 140203907735759)) (node (node (lf 9731956871) (lf 136351656640566) (lf 9731956871) (lf 9731956871)) (lf 12550840499) (lf 51132995510293) (lf 17114783975)) (node (node (lf 14429642887) (lf 131956831289446) (lf 14429642887) (lf 14429642887)) (lf 106115557187765) (lf 53332690034775) (lf 3227907)) (node (lf 1368227) (lf 55531042086981) (lf 1099004218327990436) (lf 3342673))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 14027448519) (lf 508967238012370992)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 1098977826827436180) (lf 52232641372183) (lf 1007675)) (node (lf 14698111123) (lf 11732696719070832541742) (lf 140202833862863) (lf 3227927)) (node (lf 125906229436549) (lf 12027664488512300269574) (lf 1108016365720846534) (lf 3211631))) (node (node (node (lf 11208302727) (lf 15302197348) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 12396716465226540220432) (lf 1007667)) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (lf 1107986125593821334) (lf 4501428942933745877018) (lf 69826438225983)) (node (lf 10403111055) (lf 17114325167) (lf 53332622934048) (lf 3162411)) (node (lf 127005875298439) (lf 13289160840) (lf 1007723) (lf 117657408552976))) (node (node (node (lf 11342520453) (lf 12080472116) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 132506252353681) (lf 2056371)) (node (node (lf 47832446984199) (lf 136353804124246) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026781) (lf 6510321749) (lf 141304358969537)) (node (lf 1319057) (lf 869299194305052832) (lf 6913040483) (lf 3227973)) (node (lf 483375) (lf 1925327) (lf 132507057627309) (lf 14362001436)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 15906480269) (lf 9372026984762366017742)) (node (node (lf 13892706439) (lf 116561118134336) (lf 13892706439) (lf 13892706439)) (lf 12550824083) (lf 414377900465750036) (lf 16577781943)) (node (node (lf 10134659209) (lf 16643981419) (lf 10134659209) (lf 10134659209)) (lf 103916332548268) (lf 69825498701903) (lf 3318163)) (node (lf 55528894341157) (lf 14295867589) (lf 61029942616135) (lf 3211615))) (node (node (node (lf 11074117765) (lf 16643981347) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 14966972615) (lf 141303419363505)) (node (node (lf 3422740499) (lf 15301640259) (lf 3422740499) (lf 3422740499)) (lf 34638307680279) (lf 51682885550102) (lf 17114816731)) (node (lf 33537319477269) (lf 106115691372719) (lf 14967070935) (lf 3293467)) (node (lf 1368103) (lf 13893165191) (lf 1108016365720617126) (lf 3187075))) (node (node (node (lf 13355835527) (lf 16107503728) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 132506252353743) (lf 67076786634802)) (node (node (lf 10182836931262867980292) (lf 126458065109076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094124083) (lf 14832853147) (lf 69826371108926)) (node (lf 999887088542466190) (lf 292768064666468384) (lf 123710025212065) (lf 3309867)) (node (lf 8486322024707295297670) (lf 630851) (lf 2056427) (lf 15771762704))) (node (node (node (lf 1187977) (lf 139650057355316) (lf 1187977) (lf 1187977)) (lf 132503030800529) (lf 6107603027) (lf 9224480056518695862450)) (node (node (lf 12282159251) (lf 15033262176) (lf 12282159251) (lf 12282159251)) (lf 4094124061) (lf 6510321693) (lf 141303956250849)) (node (lf 15100813457) (lf 1153027620231053472) (lf 1876069) (lf 3227975)) (node (lf 1925293) (lf 1679437) (lf 69826572574823) (lf 876572)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 6376005711) (lf 1974385)) (node (node (lf 114908697059465) (lf 126456722931776) (lf 114908697059465) (lf 114908697059465)) (lf 32988906012692) (lf 990909030104334484) (lf 140754200477940)) (node (node (lf 10738647188) (lf 136355548954736) (lf 10738647188) (lf 10738647188)) (lf 69823350956091) (lf 12913288357932669026382) (lf 3211529)) (node (lf 99517413531813) (lf 14295801989) (lf 61029808136231) (lf 3342687))) (node (node (node (lf 13221798021) (lf 12080971828) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 16040714383) (lf 1153054011731837136)) (node (node (lf 10403111059) (lf 876611) (lf 10403111059) (lf 10403111059)) (lf 30239925518358) (lf 1108007568553951382) (lf 8255283293)) (node (lf 3394471143134332092428) (lf 140200686117039) (lf 17114587351) (lf 3326241)) (node (lf 10847144907794593103878) (lf 127008023109831) (lf 66528037642343) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 105565196386356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 16174948557) (lf 2007251)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 999903581216882830) (lf 35738289045536) (lf 141302345474209) (lf 3178813)) (node (lf 97318121808009) (lf 876635) (lf 62129722662957) (lf 1335324))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 102157552558725185994768402) (lf 16443547861)) (node (node (lf 1761431) (lf 139653010145376) (lf 1761431) (lf 1761431)) (lf 35738221912093) (lf 105180088500219139439820828) (lf 1157564758855909600)) (node (lf 15101075617) (lf 581699) (lf 59930430971973) (lf 3195211)) (node (lf 1053944579064430754) (lf 6241755205) (lf 69826572574767) (lf 17046683676))))) (node (node (node (node (node (lf 548869) (lf 12214255651) (lf 548869) (lf 548869)) (lf 3020201997) (lf 3984911095072614285324) (lf 140203907735783)) (node (node (lf 112709673787525) (lf 12214689846) (lf 112709673787525) (lf 112709673787525)) (lf 3691405331) (lf 14430134419) (lf 16712130791)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 4094074909) (lf 121510666338508) (lf 3162371)) (node (lf 417827) (lf 1728707) (lf 1099008066820260036) (lf 3178833))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 7449862223) (lf 62129722499121)) (node (node (lf 7674638256168252850316) (lf 139650862661696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846776247694688404) (lf 1761367) (lf 2056315)) (node (lf 1270046982634954770) (lf 69823216672815) (lf 123710025162959) (lf 3227925)) (node (lf 125905424130181) (lf 1630279) (lf 495452590436827174) (lf 3342697))) (node (node (node (lf 4765048839) (lf 14228455508) (lf 4765048839) (lf 4765048839)) (lf 12819226767) (lf 53331750395921) (lf 1153054011597390000)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 855784546461073558) (lf 6376104027) (lf 7248511036)) (node (lf 14966595735) (lf 12819292335) (lf 53332690051105) (lf 3211559)) (node (lf 127005875314855) (lf 13960265924) (lf 893035) (lf 9664225296))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 16175079633) (lf 2023603)) (node (node (lf 954862087049461892) (lf 14362173526) (lf 954862087049461892) (lf 954862087049461892)) (lf 9224227824150620029082) (lf 6241869909) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 141300197728433) (lf 1153045214564843680) (lf 3326271)) (node (lf 96768366002312) (lf 1925325) (lf 110016382146554406048989228) (lf 548892)))) (node (node (node (node (lf 548883) (lf 548899) (lf 548883) (lf 548883)) (lf 3984766962290204639244) (lf 14832738501) (lf 140203907735727)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 50583239802948) (lf 17114783959)) (node (node (lf 14429905047) (lf 136354877866086) (lf 14429905047) (lf 14429905047)) (lf 106115557138605) (lf 69825498701915) (lf 3252619)) (node (lf 1466531) (lf 55531042021381) (lf 9003074083391570215076) (lf 3277139))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 14966989007) (lf 508966138500743216)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 9002857884217955877012) (lf 51682885648454) (lf 8523833435)) (node (lf 14698373275) (lf 106115691405495) (lf 15101321423) (lf 3277079)) (node (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 1108016365720846502) (lf 3285391))) (node (node (node (lf 13355786375) (lf 15436415078) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 15101206735) (lf 811091)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 1107989974220062870) (lf 14967087323) (lf 69827176546398)) (node (lf 12819030159) (lf 9371810785588751548590) (lf 436900847076114464) (lf 3195179)) (node (lf 6715398561535624495238) (lf 13960265864) (lf 1941739) (lf 123154966773776))) (node (node (node (lf 1122437) (lf 15772057652) (lf 1122437) (lf 1122437)) (lf 132504104607917) (lf 8855446076609906966672) (lf 1859795)) (node (node (lf 1252030384766599174) (lf 139652339056726) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 4362575931) (lf 53332555767837) (lf 141304358904033)) (node (lf 1581217) (lf 1153027620231151792) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 10994736881380318609442) (lf 1794243) (lf 1080994218401956012) (lf 15033171996)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 8707854109071898083468) (lf 8855513644349823500462)) (node (node (lf 927837190414786694) (lf 117660629778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 50583239688212) (lf 16577650871)) (node (node (lf 10805764233) (lf 16644923512) (lf 10805764233) (lf 10805764233)) (lf 105565801316524) (lf 69825364451415) (lf 3326211)) (node (lf 55528894275589) (lf 15369609413) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 13221601413) (lf 16644333688) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 16040714439) (lf 132507191877809)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 118211661586583) (lf 17114816699)) (node (lf 51129505521685) (lf 12953575607) (lf 17114587355) (lf 3326235)) (node (lf 56628540203047) (lf 15503909063) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 11208417415) (lf 16644374648) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 123709085573265) (lf 2023669)) (node (node (lf 10182981046450943836164) (lf 14227955796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8254890043) (lf 14967070875) (lf 141304358985919)) (node (lf 999903581619568790) (lf 35738289143856) (lf 141302345490593) (lf 3326251)) (node (lf 97318121824421) (lf 745549) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 11342585993) (lf 105565330604086) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 5704933395) (lf 16712114405)) (node (node (lf 14429642899) (lf 15772418144) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 6241820749) (lf 141303956250817)) (node (lf 15101075617) (lf 1153027620096835744) (lf 57731139264549) (lf 3293511)) (node (lf 1532079) (lf 5436448837) (lf 62129856897103) (lf 1925148)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 7449747535) (lf 62129856946281)) (node (node (lf 114910844690577) (lf 12885778496) (lf 114910844690577) (lf 114910844690577)) (lf 29140413874196) (lf 1098999269653364884) (lf 140754200477940)) (node (node (lf 10067542152) (lf 139654083887216) (lf 10067542152) (lf 10067542152)) (lf 35738356211759) (lf 12913288357382577635406) (lf 3178765)) (node (lf 95119098552453) (lf 15369543813) (lf 495453140528414790) (lf 3195235))) (node (node (node (lf 7231862348606289805445) (lf 12215189558) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 1712209) (lf 1153054011731837104)) (node (node (lf 14161207443) (lf 1925187) (lf 14161207443) (lf 14161207443)) (lf 34088551759894) (lf 1108003719927611542) (lf 7315628093)) (node (lf 10805797015) (lf 17114341567) (lf 17114587343) (lf 3178789)) (node (lf 100617059377319) (lf 118211393151111) (lf 66528037642341) (lf 11275468816))) (node (node (node (lf 145136138895364) (lf 12080144436) (lf 145136138895364) (lf 145136138895364)) (lf 97318524493969) (lf 14027432081) (lf 2007219)) (node (node (lf 12147925125) (lf 139652204838996) (lf 12147925125) (lf 12147925125)) (lf 16845873339) (lf 1810525) (lf 9445881521099734106302)) (node (lf 1318945) (lf 35738154827808) (lf 1153045214564942032) (lf 3211583)) (node (lf 792726454291169416) (lf 12175328519692063703106) (lf 7584194637) (lf 1376284))) (node (node (node (lf 9887652997286160605188) (lf 117659958689846) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3691421747) (lf 14430150867) (lf 16443547829)) (node (node (lf 12282159239) (lf 126459138850916) (lf 12282159239) (lf 12282159239)) (lf 4362575917) (lf 123709890978005) (lf 1157564758855909568)) (node (lf 123708011454609) (lf 680003) (lf 59930162274341) (lf 3244363)) (node (lf 3288703013) (lf 7315497029) (lf 69826438291535) (lf 1376291))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (lf 7315234853) (lf 14027432133) (lf 132507192058063)) (node (node (lf 112161729937549) (lf 15772074038) (lf 112161729937549) (lf 112161729937549)) (lf 92484965266054652776169490) (lf 14698569875) (lf 16712130775)) (node (node (lf 118209782145171) (lf 15435915366) (lf 118209782145171) (lf 118209782145171)) (lf 4094009373) (lf 123160135106764) (lf 3187075)) (node (lf 811043) (lf 1859779) (lf 1099008066820260004) (lf 3211601))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 7449731087) (lf 508967238281003088)) (node (node (lf 7674638256168252850312) (lf 14227767363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574692) (lf 52232641470535) (lf 1040507)) (node (lf 1270064576834265106) (lf 11732417495893935570990) (lf 140202833862871) (lf 3293461)) (node (lf 125906229502117) (lf 56630687948871) (lf 127008828350631) (lf 3178861))) (node (node (node (lf 9597689991) (lf 14362673238) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 62128917192721) (lf 1007715)) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (lf 1107989974220161190) (lf 6376087635) (lf 2089087)) (node (lf 12819112079) (lf 140200551833775) (lf 53332689952801) (lf 3227943)) (node (lf 127004935774343) (lf 114362498449544) (lf 909419) (lf 13087408144))) (node (node (node (lf 11342520455) (lf 125356405981236) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 15101206673) (lf 2056419)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 6241869853) (lf 141304358969585)) (node (lf 1297071879269613584) (lf 141300197728417) (lf 1153045214430625952) (lf 3350935)) (node (lf 96768365985928) (lf 1695939) (lf 132507057823949) (lf 1597468)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 15906480325) (lf 140203773452495)) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 50583239802900) (lf 17114783927)) (node (node (lf 118209782145159) (lf 139653412798566) (lf 118209782145159) (lf 118209782145159)) (lf 105565801365684) (lf 53332690001999) (lf 3260675)) (node (lf 1859747) (lf 11953868503918561476612) (lf 1099008066820014244) (lf 3293523))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 16040730831) (lf 132507192107185)) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (lf 1098981675319459988) (lf 51682885648406) (lf 8523833403)) (node (lf 119859250946194) (lf 12953575611) (lf 17114603743) (lf 3293463)) (node (lf 8412490009117514285188) (lf 14430101703) (lf 1071983720075411622) (lf 3342703))) (node (node (node (lf 10134610055) (lf 1376363) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 16174948559) (lf 811059)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 9076653868811560468630) (lf 14832853203) (lf 69827176546366)) (node (lf 14966513807) (lf 1581121) (lf 53332622835744) (lf 3244331)) (node (lf 8486322024707362447522) (lf 13960249480) (lf 1958123) (lf 125353990062096))) (node (node (node (lf 11342520453) (lf 131953475846196) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 1728595) (lf 1859763)) (node (node (lf 1252047976952643590) (lf 125359358771296) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 33539064504349) (lf 6510321741) (lf 141304358904001)) (node (lf 1843361) (lf 1153027620231151776) (lf 15504023779) (lf 3342661)) (node (lf 1433773) (lf 1925339) (lf 1067481769849749676) (lf 15301640220)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 44533509398541) (lf 123158187999296) (lf 44533509398541) (lf 44533509398541)) (lf 33538661720085) (lf 121510330671253) (lf 2039929)) (node (node (lf 87970997764232) (lf 17046683755) (lf 87970997764232) (lf 87970997764232)) (lf 1564735) (lf 69825364418639) (lf 3350935)) (node (lf 10773132750418740527108) (lf 13758931077) (lf 61029808365639) (lf 3293535))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 13893165199) (lf 141303419347121)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 34088551858214) (lf 1108007568553951430) (lf 16846119099)) (node (lf 51131384602653) (lf 140200686117047) (lf 140202699579599) (lf 3211553)) (node (lf 56628540137479) (lf 14430036103) (lf 62129454243941) (lf 9663905808))) (node (node (node (lf 13355901063) (lf 17047027838) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 132505178595473) (lf 2056437)) (node (node (lf 12147925139) (lf 15772319828) (lf 12147925139) (lf 12147925139)) (lf 4228341811) (lf 14698569883) (lf 141304358887647)) (node (lf 999903581619568782) (lf 35738289143840) (lf 141302345474257) (lf 3211569)) (node (lf 92919941079177) (lf 647235) (lf 7584194661) (lf 139647641436176))) (node (node (node (lf 1384585) (lf 12214362166) (lf 1384585) (lf 1384585)) (lf 8855301943827497320616) (lf 6107619411) (lf 16712114389)) (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 35738221977629) (lf 6241820701) (lf 141303956119745)) (node (lf 12953329809) (lf 1597507) (lf 59930162520133) (lf 3342663)) (node (lf 1925295) (lf 6241787981) (lf 62129856897071) (lf 16107044892)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 6375989319) (lf 62129856946225)) (node (node (lf 6493974569610265067656) (lf 15772155968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 270245118056103956) (lf 1098995421161226388) (lf 16712122612)) (node (node (lf 10738647176) (lf 139654620758136) (lf 10738647176) (lf 10738647176)) (lf 69823350956087) (lf 123710025195735) (lf 3244301)) (node (lf 125905692598437) (lf 125908377247941) (lf 495453140528414758) (lf 3309923))) (node (node (node (lf 1105927) (lf 12886278208) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 62128917192783) (lf 1085498367919390896)) (node (node (lf 14161240211) (lf 1925315) (lf 14161240211) (lf 14161240211)) (lf 279253416822489110) (lf 1108007568553853078) (lf 8188166236)) (node (lf 12819112091) (lf 12819325111) (lf 9371954918371161194702) (lf 3227941)) (node (lf 96218610196615) (lf 127008023044231) (lf 13282196226605860044900) (lf 98965710602256))) (node (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (lf 132503030849705) (lf 132506252353741) (lf 2056439)) (node (node (lf 14295408773) (lf 123159664394326) (lf 14295408773) (lf 14295408773)) (lf 12819325083) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 35736342732817) (lf 106115691421873) (lf 1013431976714698912) (lf 3244351)) (node (lf 96768366002340) (lf 1695949) (lf 7584194605) (lf 12080021532))) (node (node (node (lf 9887797112474236461060) (lf 123157516910646) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959857203) (lf 14698586323) (lf 16443416757)) (node (node (lf 14429642887) (lf 15772450916) (lf 14429642887) (lf 14429642887)) (lf 4362575901) (lf 123709890928845) (lf 1157564758855778496)) (node (lf 1335331) (lf 811075) (lf 486445941139456068) (lf 3260747)) (node (lf 4094042157) (lf 5167947789) (lf 69826438291503) (lf 1376419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24861d3850f0959 0x248e44185bb1111 0xb32492c2f70ff1 0xaba162c2c50cca) (w 0xb22152c2a50cba 0x1a9c36842af8512 0x249e23884ae859b 0x24a635f86490919)) (q (w 0xcc6198833b03f5 0x159a495c6490da1 0x14dc25b492d8de2 0x19642c7492f8d1a) (w 0x1cf40cc45898b12 0x163e00787050e0e 0x16b2498c2490129 0x24d633289338cde))) (q (q (w 0x1b6a49bc5f30d9d 0xae249cc6630cd2 0x148c1f8493b8c96 0x1944257493d8a5a) (w 0x128c32d849a927f 0x128e13e82b88937 0x12ea4a0c471091d 0x251607d89438d1a)) (q (w 0x251e07880f7003d 0x12e625c8663097d 0xaa24a4c525075e 0xe6c24f494b8caa) (w 0xa3c097494d81c6 0x5bc08f494f8522 0xcbc19c81fa92a3 0x254e0b6811e865f)))) (q (q (q (w 0x216a4aac56b0b39 0x38424e495792a6 0x23e40ba88a292b3 0x1a8c32a86a092b7) (w 0x25763da877a8d47 0x12b24afc33d02a1 0x1bc42b0496188e2 0x25960ba852f12c7)) (q (w 0x21cc23e853b1285 0x18aa4b3c86310c2 0x254c44b49698b76 0xb124b5c11f02de) (w 0xd24164496d8692 0x7142d8496f8d1e 0x226c43a83b50d22 0x16c24b8c895107e))) (q (q (w 0xed425e4973876a 0x25de35386cc92eb 0x1b324bcc5290975 0x25f6256897b8c92) (w 0x12624afc16d12bd 0x11c4248497f8726 0x9940cd81e69303 0x261635386ce9307)) (q (w 0x1a3429d83b7097d 0x256633f8958897f 0x66c0d188ff03f5 0xedc25c49878312) (w 0x262e18f86d09313 0x6fc0fd498d8d4e 0x26462dc88ee931f 0x3b24c9c9530fc5))))) (q (q (q (q (w 0x3843f447298e52 0x199415449958fbe 0x266613281fa932f 0xada4cdc27d0539) (w 0x126a117c233045e 0x9c41ba42338726 0x1a0c34388ec933b 0x2686070883a933f)) (q (w 0x1a2434f49a3908a 0x21c407088da934b 0x1c4e389872e934f 0x1cbe43980e111b9) (w 0x26a643780e111b1 0xf743a987990f01 0x18340fd49ab83da 0x70c16549ad8b9e))) (q (q (w 0x108c213897c935f 0x25f61db801e884f 0xdca4d8c3170591 0x1d524d9c16d067a) (w 0x12723aac1ed0e2e 0x1a3c16449b588fa 0x26e602c81e2936f 0xb124ddc92b0959)) (q (w 0x26fe19a89bd8386 0x25124e0c2910591 0x1ec439549458a76 0x270e2f986d28e57) (w 0x19fc4e2c2890551 0x27260a484ba938f 0x272e1e584070799 0x7ea398c7170e61)))) (q (q (q (w 0x231c00f49cd841e 0xedc25e48c7906a 0x2746148801e939f 0xb224e9c34103f5) (w 0x5ec42d49d5866a 0xe0c4be49d790ca 0x233c0bd889292fb 0x237c0bd889493b3)) (q (w 0x277613881e693b7 0x277e0c4818b03c5 0x5624f0c51f1311 0x14a425c49e38a5e) (w 0x279e073895093cb 0xb2a4f4c6ad0da1 0x45a4f5c6630ce2 0xbdc1a949ed82da))) (q (q (w 0x27be34782ca86a7 0x7b24f8c6510921 0x1a0c34e47538ea6 0x5bc297856493e7) (w 0x27de0e381e493eb 0xb2a4fcc40f0c75 0x71434983b913a2 0x133420683f093a3)) (q (w 0x27ee2b285670866 0xdca4fec5f10da5 0x22b44a349ff84e2 0x251a500c0fb1036) (w 0xb2a4a3c8a9102e 0x62c0c688070d2a 0x281613881e49407 0x281e27983050d85)))))) (q (q (q (q (q (w 0x1a7a504c5d70d89 0x28363428a0b8cee 0x23b2507c0730231 0x1a9c2eb88e90dce) (w 0x1532508c6c30d8a 0x1cc08f4a1382c2 0x285e26e86c2942b 0x1b0a50cc3a1093d)) (q (w 0xc7c15b4a1b8d4e 0x1bd42eb88d8943b 0x1b04275889311a2 0x1bac46e4a1f8d86) (w 0xc143f44a219126 0x289620785ec9447 0x1c8c513c7b30e95 0x162a514c0d503da))) (q (q (w 0x289c38e4a2b8732 0x19ca513c08103da 0xc1414c4a2d8d6e 0x28c6342869e945f) (w 0x1eae1ee895d0f55 0x192c4c54a338c02 0x144451bca1d146b 0x1d3c3d8870a9473)) (q (w 0x86c2f64a3b801e 0x79a51ec5850b16 0x28fe2f682150436 0xa62520c66b0dc9) (w 0x1ec43be4a4384fa 0x291e3238580948b 0xaaa524c2e70d81 0x14442564a4b8512)))) (q (q (q (w 0x293e0b28550949b 0x161a528c27d056d 0xb7c1a64a538346 0x1c5252ac15902a6) (w 0xa3406047158e2e 0x85431b8a248e2f 0x68c2c381e70b16 0x1234326857e944b)) (q (w 0xcfc10b81fa94af 0xa2415782ab0552 0x296e147867294b3 0x1afa52ec28f03f5) (w 0xc7c5284a5f8d4e 0x298e28484ac94c3 0x299627680cf091d 0xa72533c6790d35))) (q (q (w 0x175c4444a698322 0x17ac1f84a6b9102 0xe0c321863d0856 0x190c10a863a94db) (w 0x29c61a486dc94df 0x17ba539c6770d31 0x7ea53ac63b14de 0xbe41ae4a778d6a)) (q (w 0x29ee2ef86c094f3 0x21f253ec61f0d81 0x10f42a84a7f876a 0x13ac17c86c29503) (w 0x3a542c6a71507 0x123a385c70d0e16 0x13ac386c6bf0c92 0x2a262238550950f))))) (q (q (q (q (w 0x17ba545c6750b09 0x2a3631e86430816 0x1eba547c2e70d85 0xff435f4a918eaa) (w 0x72452e82c89527 0x30c24a4a958316 0x2a6614482a6952f 0x1afa54dc1c103f5)) (q (w 0x28ec0f64a9d8bae 0x2a7e325829a9477 0x15fa3a7c74f03d9 0x1df41ee4aa18c8e) (w 0x2a8e18581fa8efb 0x1234552c6490d85 0x2aa62768494954f 0x1b42555c2170551))) (q (q (w 0x1c140074aad8c96 0x13b424747058e0e 0x2abe276854a8e0f 0x2582558c3370db9) (w 0x39c2594ab38a22 0x2ade3538a9c956b 0x1b9455cc5090a95 0x2af617f87e09577)) (q (w 0x152a53bc5d314ed 0x14d43724abf89d6 0xe242464ac18d66 0x23842ea86491516) (w 0x284650886c50d86 0x1f8a545c1c5107d 0x9f415d4ac389da 0x30c26e849c958b)))) (q (q (q (w 0x12c432882ba958f 0x2b2e1d0858a9593 0xb22566c3490dc9 0x192c3614acf8cba) (w 0x212a569c29b15a3 0x13cc3ee4ad58bae 0x2b6613d82c895af 0x215a56dc6a710ad)) (q (w 0x1b9256ec8470a22 0x2a2c43a4adf8686 0x2b8627689409517 0x1c40534ae3819e) (w 0xc14067829a95cb 0x2b9c52687fa95cf 0x2ba6238827d074a 0x2ba4575cae70fd5))) (q (q (w 0x288c50f4ae984fa 0x1a9c33a81b31472 0x2ba433b88cd11ba 0x2acc53f4a1f876a) (w 0xe9450f887b111a 0x30c2474a1f8cee 0x28e627586c29447 0x225253fca831089)) (q (w 0x1f8c06783b515c2 0x2b6c33b8a7f1126 0x1a1407c8acf066a 0x12ea50fca1f038a) (w 0xc0c3604a7f88fa 0x287c34f4a838bbe 0x25743c94a1f8d0a 0x2b6e28e895d87ba))))))) (q (q (q (q (q (q (w 0x2842570c1630fd5 0x2846275889505f2 0x25256fc6b515bd 0x1dc0904ae98482) (w 0x5940b187b695db 0x1cc511812095df 0x11c45778af189d6 0x169c50f86eb1422)) (q (w 0x39c2584af382ba 0x5ac2388af095eb 0x169c50f86eb1422 0x2bde12b835895e3) (w 0x2be62388a650fed 0x29942a884470f6d 0x2bc457c847109d6 0x1b9c3758a1115e6))) (q (q (w 0x1f8a578c5a7143e 0xc143f14af395c6 0x169c5798a1095f3 0x169e50f86eb15e2) (w 0x1a14508ca0b1125 0x2bc62d38a1f0dd6 0x1a7c0a686570dc9 0x2540b58073023e)) (q (w 0x53602c8241086e 0xd7257dc6490959 0x2bf60b587c904ae 0x3e41a48a4112dd) (w 0x47c0ae8afc9483 0x1dc43d8ac901ce 0xe940d98845038a 0x282c46688d905f2)))) (q (q (q (w 0x1b9c34285a715e2 0x1a7a2d3c3b5143e 0x70441d4a1f8cf2 0x58c3ef4ac98b4e) (w 0x1a7c32b8aba95e3 0x2bc4559887309d6 0x218c1d28a0b10c2 0x2bf617f87de9577)) (q (w 0x1c40f38219013d 0x2a243df816b04ce 0xd240fd81cd029a 0x2afc2848abb15be) (w 0x1b9c4378ac915e2 0xe940c58ab310e6 0x13ac43685a900b2 0x218c3428a0b10c2))) (q (q (w 0x21ca0a6c5a7076a 0x53442d86eb149a 0xe94431886108e2 0x1a1450583b50b4e) (w 0x169e1868aa2829b 0x2b92544c2170621 0x287c0a64aa384e6 0x7c418a414d8d0a)) (q (w 0x1a14350430f861e 0x1b6a0a6c14d062b 0x14a42af46a18a5e 0x2b2627b87fa9577) (w 0xa6c572c0cf0ff5 0x215c0e2888d04fa 0xbe434f867711ba 0x23ec37b88a50d0a))))) (q (q (q (q (w 0x21ca57fc315029a 0x2bfe3428aff143e 0xa6a580c4f70fd9 0xaec073811d0186) (w 0x21fc13e81b300ee 0x219417c8849038a 0x1bac44b8a310cf2 0x53418a8aff0dd2)) (q (w 0x2bfe07c82c8862b 0xc14581c4f70d85 0x2c1e27b8940960b 0x102c31e4b09819e) (w 0x19342ce4b0b8c86 0x252a587c4b1161b 0x19541448a99006e 0x2c462f986cc9297))) (q (q (w 0x7ea589c4f7091d 0x147c25b4b158c22 0x121425e4b178906 0xa9258cc695020e) (w 0x1b7a58dc375041e 0x15ac2cf4b1d8a5e 0x2c863538b02963f 0x2c8e02b80590595)) (q (w 0x185a592c1910549 0x17fc4d54b27886a 0x13742ae4b298bfa 0x2cb62b785ac9657) (w 0xb24597c23f03a1 0x47a598c67113d6 0x2c8c5974b338096 0x40425e82cb0592)))) (q (q (q (w 0x2cbe2f98b1e9647 0x374090802d0555 0x2cde1318372966b 0x159a59cc6470b39) (w 0x21b449e4b3b88b2 0x14a42b2493d90be 0x2c8c0808a02967b 0x114c29285649647)) (q (w 0x2d062eb86c0967f 0x46a5a1c3a50b69 0x1a7a5a2c11f0056 0x2d263428b478cea) (w 0xaac15482d91511 0x2d2e11c83729513 0xcb4199826d03f5 0xb1a5a6c36f06ea))) (q (q (w 0xcdc1634b4f8392 0xe242c14b518d1e 0xb0c02a81cc96a7 0x17cc4694b55847e) (w 0x11c44714b5791b2 0x8ec4e64b5991a6 0x30c58987f8939b 0x2d7602685b096b7)) (q (w 0xa9a5afc0e1093d 0x16c25b0c6590cde 0x19bc1554b638d16 0x11f45af4b658cb2) (w 0x1c540074b678cfe 0x2da628f84b88e2b 0x169a5b5c5270971 0x19545584b6d84c6)))))) (q (q (q (q (q (w 0xccc2d34ab18cae 0x2a25b7c37506e6 0xd1c4e94b718066 0x2dce232864493a7) (w 0xaaa5bac4f70d89 0xb2a5bbc67d0356 0x2de614482af047e 0xaba5a7c693169d)) (q (w 0xee41e64b7b8d26 0x2aae55582aa96fb 0xb125bfc5271285 0x18a25c0c1b3062e) (w 0xb9c5924b838be6 0xb141208158964b 0x8e41624b85868a 0x2e262b585a0970f))) (q (q (w 0xaba52ccb7914b1 0x1b725c5c3370d1e 0xe640d74b8d94ee 0xf325c7c2ab093e) (w 0xcbc1b94b9188ca 0x8f453b4b9382ea 0x2e5e0678b12972b 0x2e660f781f50625)) (q (w 0xdca5cdc56f0b55 0x127a5c3c333170e 0xcd41624b9d805e 0x2e861dc8b90973f) (w 0x1b8c36f860d14ed 0x2e9617f87f09747 0x1a9415c83170dbd 0x29143b54ba78c96)))) (q (q (q (w 0x17743b5c39107ba 0x3e44b74a458bae 0x2db45a64ba98512 0x9b41ba4b4d96de) (w 0xd0c36f4b6d861a 0x1b8a5b7ca7703f6 0x24c2370c6e10cbe 0x14457446e38876)) (q (w 0x2ba60c58b549263 0x1ae20e7c18b039d 0x173c30c46b98ba6 0x184e2e786128c33) (w 0x18521e0c3830781 0xe1c2b846158b9e 0xe8e1c083a28ae3 0x74a0e6c18b0399))) (q (q (w 0x62c0e841d38316 0x185e2e7861683a3 0x17ba2f6c5cd0bd9 0x6240d745ef8b9a) (w 0x6b60c481ac835f 0x292a0d8c1890361 0x1a1c5054a4b8cf2 0x27360c489cc96ab)) (q (w 0x1a8a593c5cf164d 0x17142f24bab8de6 0x6e60c181b88bcb 0xa1a0ddc1830375) (w 0xdf423d4287830a 0xe461bc839088f7 0xeb21d5c37b0755 0x6040cb43ad86f6))))) (q (q (q (q (w 0x180e2e38602832f 0x18021c7c379071d 0x17242b646018b8e 0x6660c081988adb) (w 0x12fa4dfc109137d 0x19c4fb44bf8216 0x28ae33d8a2a93ef 0x2b2a5d6c68915fd)) (q (w 0x1a245674acb8cf6 0x2d7e33f8b5e959f 0x2a524fdc38113f5 0x7cc5364a958d26) (w 0x28fe2e68a3e94db 0x2cc2597c5b7165d 0xe0c4e84b318cc6 0x109e28b842693a3))) (q (q (w 0x2ca2522c5c51489 0x19e45124b298b8e 0x2c8e1588b22944b 0x3a2c7c1810b1d) (w 0x1c2400747118e22 0x3e387800e8e13 0x7b2387c74b03d9 0x1d440f6474b8e9a)) (q (w 0xa1e3ac828683db 0xf723a6c77907b9 0x1dfc1ee47518ef6 0x1de63c083dc8eb3) (w 0x11ea1eec78307b9 0x1e3423d477b8f1e 0x1dfe3d0856c88f7 0x15b23c0c79d0ad9)))) (q (q (q (w 0x1ecc387456d8f3e 0x1d363d9874c8e1f 0x1d2a384c7b50e11 0x1ed43a8474b8f6a) (w 0x1e063da87808ea3 0x1cfa392c7b10e49 0x1ec43a3473f8f62 0x1dce3d887728e8f)) (q (w 0x7b2007c7ad001d 0x1eb43ac41ed8f5a 0x1c9e3cc87268eb3 0x1db2399c7990e65) (w 0x1e643ba476d8f32 0x1e0e3cc87888eeb 0x1c423c4c7990f2d 0x1e643bc47118f32))) (q (q (w 0x1dee3cc877a8ef3 0x1d0a3b2c7670ec9 0x1d9c39a47438ece 0x1c863b387208e6b) (w 0x7a39dc7670e75 0xf9c00f4767917e 0xe161c2801e87cf 0x7a1c0c381003d)) (q (w 0xddc00f478d901e 0xe0e1c1801e86ef 0x7a1c3c387003d 0xfb400f43e187c2) (w 0x1e3e421801e87db 0x7a3cbc8b5003d 0x224400f47999152 0x1e7e465801e8f3b)))))))) (q (q (q (q (q (q (q (w 0x7a3d0c8c3003d 0x21e400f47ad915a 0x1ece45c801e8f63 0x7a3dac8b1003d) (w 0x1f1c00f480f90be 0x7e3f3801e8f8f 0xfc200ec01d07e1 0x541f847e79026)) (q (w 0x6600c83f0802b 0x1d9a1f8c82d0fcd 0x63c2b84767905a 0x1e360bf878c8ae3) (w 0xe1a1bbc81106ed 0x61c3bf4387831e 0x15b60c3856c8eff 0x1e3a3c0c1870f01))) (q (q (w 0x208c3cb478f8ffe 0x1e6640b87988f2f 0x1e7a3cec80b0f39 0x20c43d0479f9072) (w 0x1eb640d87ac8f43 0x1eca3d8c8070f61 0x207c3da47b3904e 0x1f9e401880e8f6b)) (q (w 0x7a3ddc7bb0f8d 0x2a54162401f8fb6 0x201e1bc8a448f8f 0x1e72407c6951645) (w 0x1632409c0fd01e6 0x19b4413c6c50baa 0x19ec24d849f09ba 0x217e0328ba09087)))) (q (q (q (w 0x21e6140827f1475 0x1194448c399079d 0x2aac01681ae9153 0x7446348ad8556) (w 0x22c648a80150032 0x22d6232839d079d 0x22e607e80f30701 0x16c245fc2f706b9)) (q (w 0x232e0e288c38d26 0x161c14585e90621 0x19f45b282a50556 0x117c31d4a458346) (w 0x14ac00c4a958bce 0x83c0d84b238a42 0x71c4fb8ba183c6 0x2ec618882a8975f))) (q (q (w 0x2ece33586b51556 0xaaa5dac27d0535 0x26da5dbc1a3051a 0xe2424f4bb993a6) (w 0x36406f878e9777 0x21bc2f98868977b 0x2f0612b835a977f 0x3f445c83830795)) (q (w 0x6841554bc381e6 0x21bc2de8866978b 0x24142de891c978f 0x22042de88889793) (w 0x2ece32b8bb29797 0x2f3646885bd11b1 0x2f3e2dc85bd1215 0xe1257ec2f915f9))))) (q (q (q (q (w 0x15725e8c9eb0386 0xe025e9c52b08a6 0x2f5624d89590902 0x273203cc0790275) (w 0x7940f182c70682 0x7143478605126a 0x3f4079878e8683 0x3f407987e697af)) (q (w 0x2f6e0e285ac97b3 0x2e5637082111729 0xcf41b9836f0dbe 0xa9a5eec68d0a76) (w 0x1da41c74bdf806e 0x160432386be97c3 0xa940c8858297c7 0x125424680c30c9a))) (q (q (w 0x2f9e4f8829a97cb 0x986135826103f5 0x27a2135c31706d5 0x110c1ee49e98a1a) (w 0xff424a4be9887e 0x2fb614282b897d7 0x12325f7c0c30921 0x14342a54bf189be)) (q (w 0x2fd62bb865297e7 0xf1a5f9c4e317e5 0x14cc45843b38766 0x17cc2ce4bf78a72) (w 0x743ce4bf98ad6 0xada5fdc0150032 0x643cf4bfd8c96 0x123a5ffc919002a)))) (q (q (q (w 0xcf41b84c0189ba 0x301619a836a9807 0x2082603c4430aa1 0x30260c081870b02) (w 0x2622605c4250c4d 0x175c2bf4c0d8216 0xde41bf88b3181f 0x304e27585509823)) (q (w 0x30562e285cb0d81 0xc2260bc6a71681 0xb5438783098eb6 0x175c2758be285ab) (w 0x30663548be88eb7 0xb4419481ed0ec1 0x1afc2e582d49837 0x172c35f42d58d8a))) (q (q (w 0x18963128550983b 0x12e260fc2830ca5 0x1aac3614c218a72 0x1b92612c2f31847) (w 0x19fc4a64c278d1a 0x41408588c6929b 0x8a411586ce9853 0xdf41bc848c9857)) (q (w 0x89c5fe8c2a985b 0x1bbc6014bfd8452 0x1e163a687849807 0xed425b4c2f8896) (w 0x89c15e4c318d22 0x171460e4c338452 0x30d60ff86c4983b 0x178452bc38b14ad)))))) (q (q (q (q (q (w 0x30e61768c22986f 0x2c7a61dc0430b41 0x160261ec22b044e 0x10942ce4c3f8ad6) (w 0x10461d4c41883e 0x310e30286429877 0x112a622c56b0afd 0x1b321ecc3d907aa)) (q (w 0x1b42623c5cb0b8e 0x18fa624c31b0d5e 0xed42d54c4b88d2 0x30ea627c605189b) (w 0x11a41e44c518ad6 0x178c0ff86c098a7 0x315e18d835698ab 0x1aec62cc5790ca5))) (q (q (w 0x317655086c098b7 0x1e5a62fc03b0701 0x1e5e00a801d0032 0x30d2630c3fd07b9) (w 0x18143814c358402 0x1b92631c6df0dca 0x11f44ba4c658c0a 0x1a3430285b298cf)) (q (w 0x317e0c48c5e98d3 0x12e2635c10d059d 0x227c5fd4c6d8a12 0x31b61d28c6c97f7) (w 0x9d63eb82751239 0x140a637c6af0d9d 0xb3a638c49f081a 0x741c14c738366)))) (q (q (q (w 0xfd41fc892898eb 0x1de43d485e498ef 0x31ee3d7860098f3 0x28ea63ec5d50c89) (w 0x18142d64c7f85fa 0x315e1768c569903 0x16aa195c7610655 0xed430284c10cda)) (q (w 0x320e1738a1a8ec3 0x1b92642c4f30ff1 0x16ac5748c878cce 0x1a443028c690ec2) (w 0x2aac5c74761876a 0x253433f828d01b6 0xedc08784bc95d3 0x31244d54b8f8d2a))) (q (q (w 0x3226239848c98d3 0x2e8a51aca350571 0x2e32645c6ef0662 0x1bbc13682630662) (w 0x323623e8c3084c7 0x50605481410145 0xf32647c3a50971 0x116c4584c91876a)) (q (w 0x15ec35f4c93889e 0x199c2d64c95891a 0x325e37386050db6 0x53436d86670b55) (w 0x325e3738c970c0a 0x326627982ff0d85 0x326e289850d0ef1 0x3276289850d0ef9))))) (q (q (q (q (w 0x2ffa5f8c47317e1 0x23225ffc919003a 0x14e45fd4c9f8a76 0x4344b74ca18a66) (w 0x329626e854a9947 0x152a653c4450aa1 0x19ac1554ca989e6 0x130433685b09957)) (q (w 0x2f941738aa6995b 0xebc1db8c74995f 0x7400c87a098eb 0x11f44a64cb19222) (w 0x32d61cb83ce9967 0xf2a65bc6a90d7d 0x28d265cc9cb0746 0x90c0e64a35863e))) (q (q (w 0xf3265dc5b10b56 0x15c2030c06108d2 0xbc1e245718ba2 0xe8c1e24cbd879a) (w 0x330606d849e997f 0xac425a8a031661 0x280e5ef82a8896b 0xf1a598c2470c29)) (q (w 0x12141c24bdf8092 0x328e1448ca29987 0x1a62662c60b14e9 0x2b6a663c6830dce) (w 0x2a443014adb8836 0x30f41ad4cc9836a 0x332e61688a6987b 0x2b7c134825f03f5)))) (q (q (q (w 0x14ec3724ccd8c7e 0x3106620854e999f 0xeaa666c6051999 0x1db43d44cd1808a) (w 0x943d4c5e50722 0x24a2669c48f0416 0x1b1266ac5e10716 0x6d415b4cd78bc2)) (q (w 0xaea66dc31d19b3 0x10642ce4cdd836e 0x31066208cdf883a 0x338605380290149) (w 0x792671c25306b9 0x6f41634ce58366 0x33a62ea86c499cf 0x1b0a675c531096d))) (q (q (w 0x6840f34ced8d52 0x313e3468c4e99df 0x191c37285f10b3d 0x16b2678c6c30d4a) (w 0x1a0c36385ab062a 0x33d617c86c099e7 0x140267bc6870d39 0x3b2280c50707c6)) (q (w 0x1a8a283c00f0e5a 0xa40444cf98dea 0x2aba014c0a5014e 0x13dc3ee40a582c6) (w 0x33f6226856499f7 0x91404a4cff8a5a 0x25da122c15502a6 0x185436e4d018be6))))))) (q (q (q (q (q (q (w 0x341637489f29a07 0x127a683c4330781 0x175c3144d098cee 0x3436032878e9a17) (w 0x343e03680dd0241 0x1bc4198830d1635 0x3c407b878e9637 0x344e2eb8c5c9a23)) (q (w 0x98e345860504c5 0x25e268ac2db025d 0x12c5ae497981f6 0x345e06787dc96bb) (w 0x344a4f9c6eb13e5 0xbe45044d1385f2 0x346e08084ba9a33 0x347642585bd10a5))) (q (q (w 0x1a8a68fc0690241 0x111c3164d218dce 0x349603283849a47 0x3c407b80690f1d) (w 0x47a693c11b0242 0x34a602f816b01ee 0xdba695c0f10f1d 0x47a696cb6d0662)) (q (w 0x1240904d2f81fe 0x1a9c64a4d318236 0x34ce5b2858a992b 0xe4269ac43d0791) (w 0x1b923b4c7050ed2 0x2aac0d746e38dc6 0x90434981d0835f 0x34de2dd88528483)))) (q (q (q (w 0x19ac3714d39909a 0x34ee33f82a88dc7 0x34f62f481a70b0d 0x34fe2d5814d0b59) (w 0x161a6a0c3451759 0xbfc50d4d438ade 0x351e23e84bc9a8b 0x34fa6a4c4390c29)) (q (w 0x1b326a5c6850ade 0x109c2144d4d8bf2 0x353e1da83c48853 0x5c60b8826106d5) (w 0x2c12130c3990931 0x43c6a34d518d4e 0x15ac2db85809aa7 0x1384285854a9aab))) (q (q (w 0xbf461a835c9aaf 0x356e23285649ab3 0x35760c18185056d 0x304645985bd1821) (w 0x1bc46afc6a71191 0x194a6b1c5611ac3 0x1bdc2b04d658d4e 0x126401c849c9acf)) (q (w 0x2c826b5c6771ad3 0x5ec6b34d6d85fe 0x135c07d84ba9acf 0x30b26b7c68709aa) (w 0xa3462f4d7189d6 0xdda6b9c2a50552 0x35ac24e8d75816e 0x35de26984d70cee))))) (q (q (q (q (w 0x19dc6bccd71114d 0xdf427b84929af7 0x229c249c7e506f2 0x29f43674d7d9aee) (w 0x35fe13e865294fb 0x1a9c6c0c37f06fa 0x21740b78d0e9b07 0x361637488c91b06)) (q (w 0x23226c3c4ed0fc9 0x35c44574d89949a 0x229c34e8d851b17 0xdda6c2c8771aee) (w 0x35f26c2cd850256 0x35dc45387e5019e 0x35f66c2867910ba 0x152a6c2cd6d0fc9))) (q (q (w 0x14440524d8d82c6 0x36146bb88a69b1f 0x361627b8c2c9aef 0x223c6b38a4d115d) (w 0x35f434188c91aee 0xdf41bd8d6f1156 0x1b826b3c4d309aa 0x9240ac4d6f8c1a)) (q (w 0x37c6ba4d778dc2 0x35f606e83769aeb 0x124e24980cf0fc9 0x357a6c8c8a710ba) (w 0x304446086530dde 0x229c33d837f06fa 0x35e26c9c27d1ae2 0x364c42e8d958cfe)))) (q (q (q (w 0x22dc2dc859c9b27 0x232436d85f10c0a 0x304446086530d4e 0x22cc1bf837d06f6) (w 0x35c4453867b1b2f 0x364c6ca885d04fa 0x35d424e4d938caa 0x364c6b888a71b2b)) (q (w 0x136426b84d509a6 0xdf46b186529b27 0x22bc0bd827d06fe 0x134c6b388c51b26) (w 0x1f926c9c87709aa 0x25646ccc8a71b0a 0x134c26b8d9310ba 0x366e232855c9b27))) (q (q (w 0x22ca6c3cd871995 0xbdc3f24d9d8732 0x367e42e827d0536 0x15fa6d0c1630fc9) (w 0x368e1bf83790b7a 0x36526d2c4670abd 0x1f926cac4d309ae 0x175c6d14da782be)) (q (w 0x229c57387e49b47 0x13646cb8da98cf6 0x21dc13e865509aa 0x23046d48c109b57) (w 0x1a9c4648dab0dda 0xdfc1be827d0ca6 0x359e6b388c510ee 0x359c42e867f1b31)))))) (q (q (q (q (q (w 0x36546c288a69acf 0x289a6b3cd670fca 0xd7418e8a27812e 0x4e461c8d5906ae) (w 0x1f9427982ff0aa2 0x223c6b388af1b42 0x1445d880d1b26 0x359e091887707a6)) (q (w 0x4e46ac8a2706b9 0x13cc0b182ff0aa2 0xf4c00288bb101a 0x22dc3458c6487a7) (w 0xdec46086030b4a 0x289e464837f07ae 0x1f92632c0730f89 0xc6418e812307a6))) (q (q (w 0xdf41bd8af49b0b 0x94c5488a269b27 0x289e45d880d04ae 0x183c548c3b10b55) (w 0x68c1524d958d16 0x1a2c30286da9b53 0x30d41138a289b57 0xa6c35581630a8a)) (q (w 0x2944329835706aa 0x20341be827d05f2 0xdfc00680051176 0x3617f87e4800b) (w 0x21dc6c28da106ae 0x11f44a24a29911e 0x36866b888a71b0b 0x52514ca29115d)))) (q (q (q (w 0x14a44a4855f08b2 0x36b645e837701f6 0x21026d7c6911899 0x2ec08c8db180ee) (w 0x36b60b78dad016e 0x36ce1be837b0961 0x30c06f8981114d 0x36d61bc806d0232)) (q (w 0x36d26dbc06b1081 0x22ac0b78db301ce 0x36d66b38a291b5a 0x36d41bb80b70235) (w 0x36b44558db301ce 0x36b66b38a2902de 0x16b2666c68b1999 0x14ac3704db583aa))) (q (q (w 0x541bb4db98c16 0x36f62298dbb803a 0x27d26dfc8bd0812 0x35143f24dc18dda) (w 0x370446484dd1a8b 0x359c5148dad1b7e 0xbdc14d4dbf911e 0x9f46e2c0cf1b87)) (q (w 0x372626e8c2c9b8f 0xb40904dcb914e 0x17b4336858d1b9b 0x4bc1d081f1093e) (w 0x19ec6b3837702de 0x373e1cc849e8b1b 0x22cc33d858d017e 0x372445384ff1b46))))) (q (q (q (q (w 0x36fc4608a291b5a 0x3746e3885c8b1b 0x35d41bb87e5114e 0x21dc447858d016e) (w 0x28a60b6811a8b1b 0x36dc0904dad8176 0x35d46d6837702da 0x6b26dfc58d1b96)) (q (w 0xe644214dc98436 0x372e13889b29087 0x5b40904dd18dde 0x375603b811c9ba7) (w 0x126c1cd8dad06ed 0x361c4574dad9aea 0xdda6c3c8a702f6 0x46c09080bb1b6e))) (q (q (w 0x25d634889749b6f 0x36da6b1c5271ac5 0x16346df8dad1b0e 0xdf46d688a717de) (w 0x16366df858d06f2 0x35f25f7c45f1b79 0x68c4204d7d816e 0x36de6d188c09b5b)) (q (w 0x22da6decd79115d 0x14bc3704dbf9712 0x182c29e86e09baf 0x37661828bb48c17) (w 0x194a65fccbd197d 0x1cfc0cc4ddb8d4a 0x377e232855e9bbb 0x16226f0c56f1455)))) (q (q (q (w 0x5b41b74de38732 0x12ec21984bc9bcb 0x379e34384ba8867 0x23226f4c16b141d) (w 0x1c408b4deb9566 0xd5a6f7c16b1bdb 0x103424f4df1863e 0x31c424e4df3893a)) (q (w 0x47409e812098e3 0x2fc1c2884100d6 0x19dc4088d7518e2 0x4f613980a8817f) (w 0x2fa6bac75704b1 0x2fe2c688c51ace 0x36f26fac2f906ad 0x36c408e40bf817e))) (q (q (w 0x37de1da89ca9b7b 0x2fba6fcc5f10b39 0xb7c36f4bef917a 0x33fc00e42e385c6) (w 0x27d42b08409025e 0x1ba445e82e302de 0x12b445549f58a5e 0xdf41bd85090a52)) (q (w 0x2ec68783769bf7 0x21746be816f0236 0x27d46bec8c91b06 0x37f637b86a293eb) (w 0x27d64fa86831af9 0x14bc6bec98d1191 0x27d443b4dff8a12 0x2fc2c688c51ace))))))))) (q (q (q (q (q (q (q (q (w 0x10f426e855e817f 0x27d627f849a8b1b 0x12ea6b3cd8310b9 0x12e2700c4b700ae) (w 0x11f47004e03877a 0x196c34f4e058d0e 0x327a703c6871c02 0x381c704c509131a)) (q (w 0x196c02684bc9c0f 0x3fc0b6869f023e 0x381e703888f0d0e 0x21da705c6870d3d) (w 0x1a62703c0bf1c0e 0x12f2706c6870de6 0x5c0974e0f80aa 0x1a1437482e31c23))) (q (q (w 0x1b7c09f856085c7 0x1a1417184d909a6 0xb8e29780bf0dd2 0xb8c4578d7b1461) (w 0x13664b088a685c7 0x1a146c18a1f10b9 0xb8e43b82e31192 0x35ee0b780f702b1)) (q (w 0x2cc636d8b310dbd 0x384e353831f126d 0x1bdc46488c1111e 0x22bc35186e90de6) (w 0xb8e43b82e3116e 0x190a70ac3990b09 0x14444c64e1784e6 0x386e2888d009c33)))) (q (q (q (w 0x1a0c70eca0b1af1 0xb8c1be837b1b12 0x254a171ce071156 0x223c0328db301ce) (w 0x381e17f835c9b13 0x9342798c2507a5 0x5743e287e51c0e 0x36cc07381191bd2)) (q (w 0x30c0708d9e87a7 0x36240918d7907a6 0x2fc0328877017e 0xf4e33d8dce8247) (w 0x1bfa6c4c3930789 0x28a26cfc541069e 0xcbc1b54dcf81c2 0x21746e78d789c3f))) (q (q (w 0x367c44786a71b02 0x367e46488ab01fe 0x3fc1db8c9f0971 0x48c4558d9f0d8e) (w 0x48e43b82e3017e 0x232407f8dcf1acd 0x19408c4c9f9b42 0x229c2488d870186)) (q (w 0x3fc1bc837d193e 0x37cc2698018993f 0x38433f8959077a 0x3604284885d0972) (w 0x3fc45e86a7131a 0x361446443bd88fa 0x35e464f888f077a 0x21021dec877017e))))) (q (q (q (q (w 0x37643f24c9f80c6 0x46406180e110ba 0xbdc42e4d6781ee 0x22cc0f083570346) (w 0x16942dc81b3056a 0x210430288b70b3a 0x381c12582571182 0x1b843f287c50be2)) (q (w 0x5b409f816b111e 0x229c1bf8d6702ba 0x29344648c9f1b66 0xdf41bd84ad0a12) (w 0x135c269849c83c3 0x22ac6b881e089af 0xb8c46280bf077a 0xf2a091c12310ee))) (q (q (w 0x298c2b041e18772 0x2d8a1dec37d06f6 0x2d8e1dc856f038e 0x11ac3e28da706ad) (w 0x15842af82ff0dfa 0x1b1c18f816f0fca 0x359e26984d5069e 0x369c12b800d06b9)) (q (w 0x1bb423388c10f8a 0x134c26a85610abe 0x30c1e9400d82de 0x359c00688c889ab) (w 0x359e2948c0c801b 0x6226cc0e109b1 0x35ec02980931396 0x19445e812f05be)))) (q (q (q (w 0x22bc00680171bfe 0x21dc05f82e30246 0xb8e6d988aa801b 0x45a6bdc0e701fe) (w 0x35ec08f4d8781ee 0x157a64fc17b193e 0xe541e34d9f88b2 0x17cc4c24da188b2)) (q (w 0x3464f888e9b4f 0x3605f8123115e 0x223a05fc0c31301 0x142437c86ed1afa) (w 0x2fba091c55f0ace 0xe6424d4bef8032 0x2f526bec0e1193f 0x3841cd811d00ae))) (q (q (w 0xa3424280c09b9f 0x626ffc0f501ae 0x48a4f0c94913c2 0x48e43b846502de) (w 0x31f2703c077079d 0xbfc1ae86c50496 0x15640ae84dd0fca 0x223a63ec1230ab6)) (q (w 0x36ea63ecc7d02ea 0x104421c8dbb8032 0x133445e86450c86 0x77c11f83729c43) (w 0x26742d3825f1c47 0x204437c88410346 0xd72712cc7d117a 0xb9c3f28e2782be)))))) (q (q (q (q (q (w 0x7ec3e2828b054e 0x92c134825f04e6 0x68c33e88bd1022 0x388671085649c53) (w 0x2fbe22988bd17dd 0x332e26e84fd1995 0x38825f7c40917dd 0x332c5f78c7d1c52)) (q (w 0x38860918e25111e 0x13743768d451191 0x12b470488aa9a8b 0x3826284837d06f6) (w 0x223c6a28e211081 0x1592710c1231c4a 0x35146658bef1c12 0x169c1238a8c97df))) (q (q (w 0x9c44ce8b6d06e6 0x1be442088bd1022 0x31f47108bef111e 0x36ea091c12310ee) (w 0x3fc701499d917a 0x31f603688b497df 0x3fc1db8da113c1 0x30c08c49e180ca)) (q (w 0xdf4248816f1af6 0xeca665c06506f2 0x13fc1cc899d089a 0x332c4538d7d09fa) (w 0x8842f64ccb80ca 0xf3a6bdc5891a8b 0x35ec01e4da1889a 0x37fc1bb80dd0356)))) (q (q (q (w 0x35ee0918ccb001a 0xf042b78dad0b15 0x368433e83cb1af6 0x11641e74d7b9996) (w 0xaaa6bdcd7b1b43 0xddc06b828d1b5a 0x332c33e8d7b073a 0x35ee24083d29997)) (q (w 0x162a665cdb11995 0x14b42af4dad8ade 0x332c6db88b29b77 0x39c17141238246) (w 0x48c6c842e381f6 0x147c292899c9997 0x36de18f83549b23 0x380e216842f0dc1))) (q (q (w 0x5ec1de8d631155 0x148c4ce43bd9abe 0x101c0b785610a5a 0xbdc14d80c30936) (w 0x360413e83bd111e 0xef40b78566877b 0x10c404d8244877b 0xb8c0a98119008e)) (q (w 0x30c0b78dfb0abe 0x358444782f70536 0x332c13e800d077a 0x48c42e8d810fca) (w 0x210c608409b90ee 0x11342b286ed1182 0x30c0c8852b02de 0x1a9c14d82991192))))) (q (q (q (q (w 0x13f427f899d060a 0x332c3f28d810136 0x48c42e887704fa 0xdfc1be8d648137) (w 0x91603b83cc8247 0xb8e34883b50b65 0x23221dec27d15cd 0x29ea421c6e91b06)) (q (w 0xc7c15c4a7b85fa 0x1a8c4624ccb84fa 0x87c2f64d5f8136 0x1a9c49b88c09ac3) (w 0x358c51888b69ac7 0x223c42e831f0cf2 0x1bcc37b88431192 0x231443b8d5f0dd2))) (q (q (w 0x3641bb409b8136 0x1a1470d88b69087 0x22ba6afc09b115e 0x357c6b1c09b1c3a) (w 0x359617c82989abf 0x357c46486831ac5 0x22bc5aa8d789abf 0x357c4558d638136)) (q (w 0x35e627987e49abf 0x210a6c1c48512e9 0x1a1c50f484381be 0x22b603b88ac9bf7) (w 0x22bc6908e191191 0x22ac6af88c10136 0x223a6b1c8771ac6 0x357c4608d6319f2)))) (q (q (q (w 0x358e0c885889abf 0xd5a704c163117d 0xcf44478e2182c6 0x3d41bb4e25862e) (w 0xedc1bb4e2981fe 0x3471484bd0182 0x16740c98cc89c57 0x194c2c186ab1712)) (q (w 0xf5c1bd85b90246 0xde445d880d06fa 0x357c4628da306fe 0x223a091c87704fa) (w 0x1bbc18b83d7800a 0x22bc2848d970dca 0x15cc352827d0136 0x48c45b86050d16))) (q (q (w 0x1a9c4648da31182 0x21dc6af88c51b02 0x12b46c288aa9177 0xdf41bd88bb1993) (w 0x360435388c90912 0xdec66448bb90ee 0x37c50c4cc986fa 0x11f434684bb1c52)) (q (w 0xcf41eb4a198cf6 0x21dc04d88af062e 0x1415a85a487af 0x17c4302888f116e) (w 0xdec36f86e50dde 0x21dc04d88af06fe 0x135414d40058a12 0x1f9400283050cc6))))))) (q (q (q (q (q (q (w 0x28644558db307ae 0x9f42448cc90a12 0x360435388c90d4a 0x1645d88b310ee) (w 0x5ac2a884470f89 0x39c1eb815502ba 0x142450c88ab1b66 0x122404d88af001a)) (q (w 0x21dc6c086a71192 0x111c63283ce89ab 0xe6426a8549087a 0x22ec45980051182) (w 0x1626e809b115e 0xdda26ac0fb0231 0x135401788bb80ca 0x22ac0ae8dff16ce))) (q (q (w 0xdf41bd84ad0a96 0x38404d88af001a 0x38a44c483769433 0x3423e8dff129a) (w 0x289a4c4ca190a12 0xd74352831d056a 0xbfc3618e2506ae 0x1f143f2888f184a)) (q (w 0x36cc0ae816b02da 0x26c4578a4d1192 0x1f1643b837d06f6 0x1b41bb84810e2d) (w 0x1f140a98119008e 0x26244558db301ce 0x286428480e1001a 0x1626e800510ba)))) (q (q (q (w 0x11e031806b06ed 0x1374002848d114d 0x78a002c37906fa 0x2edc0234989838e) (w 0x28660d1867d03ce 0x16ac1e6842f1339 0xe4c331866d08fe 0x1dc24d89591b9e)) (q (w 0x231440885b9116e 0x289e07080051abe 0xa2c0f1898f06ed 0xaac10880471596) (w 0x36a450c8bb716ca 0x19fc51388b30346 0x20446b888a701c2 0x210404d88af117a))) (q (q (w 0x263e0028d7c808f 0x362a50cc4eb0919 0x19c44ac4a278136 0x19fc07080050556) (w 0xde41bf85830322 0x289c453898f1166 0x19747154047808e 0x1424d849d0736)) (q (w 0x273c1bb498f88fa 0x263c06f80d91c52 0x22bc6b888a708fa 0x48c459498f8136) (w 0x1a4424c88b70732 0x1423e898f0caa 0x11c42e8d71114e 0x1f12002c09b115e))))) (q (q (q (q (w 0x14241eb81551af2 0x23246d984ad01ce 0x144558d810d4e 0xdec023885d1ae2) (w 0x26c457800d06fa 0x3844da400590ee 0x11e03688ba801b 0x26e24185330975)) (q (w 0x12ec1648149023d 0x121400281010d2a 0xf2c1db83770522 0x12ea091cdb1000a) (w 0x26746c883d78906 0x1f16002869508b2 0x37c3f28aa9114d 0x1f14457811d0186))) (q (q (w 0x1b41e783cb0856 0x1408083790246 0x162c01683768247 0x197433782910096) (w 0xdde00282c9058a 0x16123e2c2910595 0x196c336858b1b92 0x22ee23283ce90ef)) (q (w 0x162c4c7c0c314d1 0x9ec32e866f023a 0x1a3c1a4896f06ee 0x12c452680e71192) (w 0x22ac002837d06f6 0x2ea446443778246 0xaaa4cec0050a22 0x267442081a309b2)))) (q (q (q (w 0xddc42e82890cfa 0x48c455800506f6 0x3640234377915e 0x22ac6c9895089b3) (w 0x229a4cec3770246 0x46c061849109b2 0xdf41bb837902de 0x3cc0234377933a)) (q (w 0x11e002899d06ee 0x47a1bbc0d91af5 0x267607e84d980ca 0xd524e7c689168d) (w 0x7144204a27862e 0x319634a82ce94d3 0x2b32664c2310c05 0x6cc2d04d5f8d1e))) (q (q (w 0x143448e1c9af3 0x6cc0e28dbe9af7 0x39c4b688411afb 0x16f452684b11192) (w 0xdf41bd8d7b118a 0x35ee02388b3000a 0x144446486051481 0x12b400286930a12)) (q (w 0x23041be837b116e 0x39c0d9896c9483 0x29342588b891192 0x16e4002837d06f6) (w 0x1b9c6f54a419482 0xdec50588a70d46 0x290446280050d12 0x11c4598d7b1182)))))) (q (q (q (q (q (w 0x197403b880e808f 0x25d4421849f023a 0x11f40028101171e 0xb12459c0471156) (w 0x30c6de48c1866e 0x4041bc837d0922 0x22da520c8a7000a 0x29a600285b914d2)) (q (w 0x11c45588b31481 0x22ce03b8950808f 0xb22520c4651c0d 0x36c44a84d7b8ce2) (w 0x22ac6c98047115e 0x71416540478246 0x38433f82aa8247 0x362e0b7811a9b03))) (q (q (w 0xbe01780390239 0x35f26c8c6891415 0xd526bec00506f6 0x77c6c9c3170496) (w 0x160c0c88d7d058a 0x35f6002837f06f2 0x1a4c465866f0595 0x16e445b839b13a2)) (q (w 0x36444628d7d14d2 0x11c00288111082 0x26fc42148b7911e 0x29fa421cdd5000a) (w 0x210c42049bf8d2a 0x271a45bc8b71087 0xbe417f885d132a 0x271e1738489000a)))) (q (q (q (w 0x22dc4e38843111d 0x22de13d829a9087 0x210e02388431b39 0x14421839b1171) (w 0xaaa023c0471022 0x210e14488118cfa 0x19f40d180d70555 0x274603b811e938f)) (q (w 0x3662456c8ad0239 0x8640d64047808e 0x29fe0d985a494d3 0xe8a6bec1a31085) (w 0x365e1e28cbd081e 0x1bb41ef84531989 0x24fe49f82ba998b 0x366606b80dd0f31))) (q (q (w 0x12e425d83bf1985 0x2b451d4cc38d22 0xadc66d82bb0632 0x367611e86169477) (w 0x368e0d1828b054d 0xb1a4ccc25b1331 0x11c42584db18d26 0xe424b83a29b67)) (q (w 0x36fe34585aa9b7b 0x372620084c507b9 0x296a633c69118cd 0x1a2c2d94a5b8d26) (w 0xc944d54dcf8c0a 0x19e467b4deb8646 0x1bc40ba8bdc99ef 0x324068871497bb))))) (q (q (q (q (w 0x38762758aa69bff 0x1c5e24080db0e2d 0x62712c2df025d 0x7ea714c44d08b2) (w 0x546584e2b85b2 0x1c546e44cb19222 0x1b0c14d86c10046 0x3e41624e2d8532)) (q (w 0xa6a498c9311c5f 0x120c675487990f2 0x38940a94ceb8d1a 0x38c63538a069c4b) (w 0x141a719c3030d85 0xa8413e8281004e 0x25fa283c48b0536 0x37743a74e3589fe))) (q (q (w 0x38de10386c49bbb 0x926124843b0c29 0x10ee1818e370531 0x3ac15d80450961) (w 0x38e620c83ac9c6f 0x1e3271dc511124d 0x2ede031806b176e 0x77271ec3a50965)) (q (w 0xccc6734e3f8422 0x39063448a1e99cf 0x286a721c0c31281 0x38c5e24e4589ba) (w 0x43c4d74e478cfe 0x70c07e82ca935f 0x3f4079878c9c93 0x78c19f89cc9c97)))) (q (q (q (w 0x70c03182c503ca 0x20ac06b80dd0f1a 0x195414488ac9c9b 0x2f12726ce4d1afa) (w 0x19547268e4b01ba 0x8447154bc58512 0x68403582a503ce 0x79a715c82b02fe)) (q (w 0xc441088e4b80ee 0x5fc15285a705b2 0x3e41578b791056 0x196c0604e4d978a) (w 0x66c0fd82df14b2 0x5fc715878d1c9a 0x70c1578b791056 0x2f1414480f90596))) (q (q (w 0x35c06e878c85bf 0xb2c0e182df16f3 0xb7e1448bc501f2 0x78a5e2c2ff06ad) (w 0xb12715c1a10056 0x18fa726c1bd068a 0x7245964e4f88ca 0xb7e16f87fc965b)) (q (w 0x39462358179014d 0x28724bdc97b095d 0xaaa50ec1850306 0x279c15d4e538ce2) (w 0x6140c187fd00ee 0x46a72ac2df100a 0x279c031816f16f2 0x743c649e781ce)))))))) (q (q (q (q (q (q (q (w 0xf4a3c6c0150032 0x18941ae4e5788fa 0x31362b78c4c8c4b 0x130223dc75908f5) (w 0x1e323acc6e50cd2 0x1e3641585330a72 0x1ff272cc5091621 0x20dc18f82bf13ce)) (q (w 0x20140c281831a0a 0x37f4404867905be 0x279e2388652857f 0x209272dc187030a) (w 0x1a0c34288371c36 0x282c3328d809cbb 0x1a9c28886cc9cbf 0x398e3758a669cc3))) (q (q (w 0x37ec40c8e5d143d 0x282a72ec2bf103a 0x1a0c50f4e658d06 0x331c70c88369ccf) (w 0x206433c82df100a 0x207472e882f1bf6 0x33e440442bf857e 0xafe72e882f057e)) (q (w 0x205472ec4eb1281 0x1b92734c0c301c2 0x61428484a91bb6 0x32944ac4ddb830e) (w 0x194c40a846f0952 0x60c15d81871cb6 0x12a616f8805030a 0x32962a584f30fb1)))) (q (q (q (w 0x39ae30285a51049 0x32942558ddb0be2 0x6140c182bb030e 0x357418b8a1d106e) (w 0x2652652c2df100a 0x152c6f784f309d6 0x1b7c3fe87b90a12 0x32944178703088e)) (q (w 0x20dc2a0834f052a 0x61415d80e7143a 0xafc0c18d5d062e 0x12a435282df100a) (w 0x17c473587028f73 0x14242558ddb0dbe 0x12a435287b90a9e 0xaec2a0834f030e))) (q (q (w 0x287441b81850306 0x201415f8d5d062e 0x58c3ec44a985be 0x68c45644a98952) (w 0x61415d80e70556 0x12a433286550306 0x39a416f88050ffa 0x12a472a881c8953)) (q (w 0x149c4c688368953 0x206416f88050a12 0x272c3c647b98952 0x74c07f83b70972) (w 0x1dc0f181e704be 0x1ff441788210346 0x20cc16f85bb0b72 0x20942548819057e))))) (q (q (q (q (w 0x1a3429d87588f1b 0x39c18b85f1074a 0x35742cf85a1106e 0x20943c68a1d0576) (w 0x20140c381850306 0x1d66254881905be 0x152c2a8841b0a39 0x194c361847306a2)) (q (w 0x1e6c2758c630d4a 0x361429d8731102a 0x357441b831701de 0x60c40e8a1d0576) (w 0x61c0058009030a 0xb7c40282bf069e 0x12a440c87590d22 0x3ec5a28cc28017))) (q (q (w 0x1d640bf851d82de 0x2c3dc84a91032 0x12a65bc8bb68017 0x62398c0fb12e9) (w 0x19425c89cb0872 0x169c1548b7901fe 0x5fc2d585b10486 0x2c40486911056)) (q (w 0x120c33686710cb6 0x2bb23acc3b50e62 0x1f623c6c17b01c2 0x30c0708815160e) (w 0x1ee62408ae88f37 0x39c0b6879b0235 0x20140c281830576 0x2064005880905be)))) (q (q (q (w 0x103c51f42df8eb2 0x2a323acc5870b16 0x387a3cdc6ef0c0a 0xc2c6d1480582da) (w 0x18c254481d8cfa 0x20744cc81e70cfa 0x2024415817f0346 0x2cda005c7fd0016)) (q (w 0x34b45b685a70662 0x1aa4239865282ff 0x20541d587710ea2 0x240c284a516ce) (w 0x30242f08829101a 0x10840c085830712 0x16e40c385a10b3e 0xb7c412800b1042))) (q (q (w 0x260c182bf1066 0x1a9c35487ab0c05 0x1784414880d03d2 0x167c2108c090bae) (w 0x20842dc81870b42 0x20cc16f88250016 0x20520c1c183057e 0x194c72d846f16be)) (q (w 0xe2400488190306 0x2c41085b90b06 0xafc41982df104a 0x260c38181030a) (w 0x2440083050fb1 0x2414c88008017 0x2600581850302 0x45a005c33713fd)))))) (q (q (q (q (q (w 0x16b20c0c0fd00c6 0x6740f341838cb2 0x102c1e7418580d6 0x7a62058584830f) (w 0x45a15fc28f058d 0x13a460342df80ee 0x12a621685668757 0x194a3d5c5110a95)) (q (w 0x11942b347d98d5a 0x20063498b2c8ffb 0x181434d865919e5 0x13ac50d469b8dce) (w 0x203603581209013 0x15b240ac0f51b05 0xdfc3bf456d86fe 0xdfe1bf87808eff))) (q (q (w 0x36f23c0c4131a89 0x19dc4da440d881a 0x208623e8de69033 0x32412c0e11b31) (w 0x1a0c731400d8cfe 0x1a6e345869a9053 0x2e22415c6ed17a5 0x16e458f482f8b72)) (q (w 0x20de2dc8c509067 0x34fa4dac68b192d 0x19ec1304a1d8d0a 0x2ba634a8d52951b) (w 0x37224d7c695135d 0x19f46d14b2d8b8a 0x265e32a8996966f 0x30fa5b3c5b717f1)))) (q (q (q (w 0x6c3dc4b798b72 0x2e2627a8cd48f73 0x2eba5dbc3eb1989 0x3845ea4baf8022) (w 0x5fe377817e97a7 0x303a5eac25b1c45 0x33403c4bf98b7a 0x301e3458c6280f3)) (q (w 0x16be2d786610b65 0x2eba2d9c28d138d 0x13d461b49c780ce 0x302627a8c76975f) (w 0x303e1e580391971 0x30de42a80750fa9 0xf7261fc067118d 0x21d226fc4df09d2))) (q (q (w 0x65414e4c63821a 0x1da6004876898ef 0x1e5a64bc5710ce5 0x70c0f1479791fe) (w 0x440724ca580c6 0x1e4c28d4cc5802e 0x4bc0ad4cd58ea2 0x3a414282ba9a5b)) (q (w 0x13d4549848c850b 0x1b0c0128c7e9a7f 0x31fe004848f091a 0x24382872301a5) (w 0x347e06e8d1e9a8b 0x354e07a80d70235 0x38433f81af1b01 0x35760bd8120835f))))) (q (q (q (q (w 0x360e72386711299 0xfb41c085030941 0x13cc3624d9987c2 0x27b607089ec9b47) (w 0x7726dec5d71aa9 0x3cc3da4dc9837e 0x175c5238b409bb7 0x3dc07887b4948f)) (q (w 0x387e0b68aec9bcf 0x76e1b181db0241 0x3840ed807703c9 0x26646e481fa83b7) (w 0x31c46cc83ef00c6 0xc2c0c68671051a 0x19fc15282ab061a 0x374a1b1cd8301c2))) (q (q (w 0x36661b180e103ae 0x127c1c0816d1a61 0x19fc1548671051a 0xd8c0c48d8301c2) (w 0x76e1b18d9903b6 0x16d41b1c5cf1629 0x19540914b158d16 0x743dd4d838cba)) (q (w 0x36663e98019002a 0x1522254c4a90ac1 0x3ac6a24dd389d6 0xcf458e4e2381d2) (w 0x39560e28b50963b 0x3ba72dc2fd0d85 0x398e15c82b70082 0x39a602a80590971)))) (q (q (q (w 0x39ae024804d0971 0x4c29481051985 0x176c4d540138036 0x242c1858107fa) (w 0x1a441da8b169cdb 0x1ab428a86cc962f 0x39c649d86ce9cdf 0x157a739c7770759)) (q (w 0x145c4d54c019802 0x128273ac0090a2a 0x152a73bc6590cda 0x2ca273cc54f07ee) (w 0x243824b298012 0x3e004800e8e0b 0x1c52384c0090e11 0x2438547158012))) (q (q (w 0x1c4600487108e17 0x1d523a9c0090ea5 0x243a747558012 0x1c3e004870e8e9f) (w 0x7b23a5c0090e95 0x2416a41ed8012 0x31a60048c6885ab 0x306a4d5c0091355)) (q (w 0x2451d4c1b8012 0x37ae0048dea9477 0x21e2283c0090a0d 0x2471648798012) (w 0x37fe0048dfe9c5b 0x286a004c0091bb9 0xec0d84ddd85f2 0x18c0e181e49cf7))))))) (q (q (q (q (q (q (w 0x1a7c34288829cfb 0x1d240dd4e7f934a 0x16e44414e818e22 0x1c443a94e839102) (w 0x3a1e39e81989d0b 0x30bc744c2531355 0x360e6c189a4985f 0x18fa745c56f17b5)) (q (w 0x83c31f4e8d8c32 0x1d1c0dc4e8f8436 0x1a1448741b98e9e 0x643da4e918d06) (w 0x3a4e47a801d002a 0x32a274ac71507b9 0x41c25d4e9782c6 0x26aa74cc4850d2a))) (q (q (w 0x1b1435586a90bc2 0xb40ef4e9b8d86 0x62c54d4e9d83ca 0x3fc73581189537) (w 0x3a8608082c89d3f 0x26fa751c6710cc6 0x1e4427d49bf8202 0x8c2c74ea58e9a)) (q (w 0x16222c7c2990536 0xa6c43941a98352 0x3a9e361864b0d4e 0x26ac4c2823114a1) (w 0xbc427a84e51bd6 0x106c3134ea98606 0x1ca2755c5f90d9a 0xefc2d847298e12)))) (q (q (q (w 0x3512756c691038e 0x142c3be4eaf815a 0x6f452e4eb18a1e 0x1a2416282c914bb) (w 0xb1452e8bb89d67 0x13dc0678ad294bb 0x3ade06e8b769d6b 0x48a75cc9d30dc9)) (q (w 0x37c24d41238d26 0xcd44434ebb8736 0x3afe0e285b49d7b 0x3b06488827110a1) (w 0x2462761c0cf0fe9 0x1a4c7454ec5866e 0x3b1e275848e9d17 0x17442e6867b1c29))) (q (q (w 0x3b2e18287f49d93 0x39c08d80c3176a 0xcd4443827d0572 0x23fa766c361062e) (w 0x1a4c5ed4ecf9d92 0x3b463388b5e97b7 0x38469882a91ae6 0x173c6da4d738cfe)) (q (w 0x1642d54db58ba2 0x3b4e2e885cf0b5a 0xd846b94ed58cca 0xd86766886d06be) (w 0x35ce2e885cf0b59 0x239c76bcb070fe9 0x75415280c31b5e 0x173c1588d73039a))))) (q (q (q (q (w 0x3b4c46b85d103ee 0x3b34436835f06c2 0x2c4c3fa4d739d7a 0x1dcc1d64ebd8186) (w 0x11c475e4ed98efa 0x195434882a911ce 0x3b34436835f1ae6 0x3b541b0c36111ae)) (q (w 0x36d40e685ac9ae7 0x35cc3b380dd054a 0xd84332828d0512 0x7dc2e78ecd10da) (w 0x280a1afc35f0ba2 0xb2a1b0c6550cca 0x3b5c46b4d738202 0x221a766c0c301c2))) (q (q (w 0x2d40904ed58946 0x3f43b34ed7823e 0x16ec7604edb81e6 0xc5c6d38ec09dbb) (w 0xcf448c835f1212 0x342e2f98d0a86bf 0x221a760c4ed0aa1 0x3fc3b34edf858e)) (q (w 0x1122770ced7023e 0x144428b83f90f0a 0x2e0c4bd862b1cde 0x112645e85c30be6) (w 0x168a3c2c687168d 0xf942824c8f991e 0x177c4d54ee387de 0x1bac34186dc9dcb)))) (q (q (q (w 0x3ba606c87669dcf 0x357269ac3a51a69 0x375a6aec06d01be 0x18b422388f50de2) (w 0x2bb2775c5cf0bae 0x3bbe5da8eed8186 0x9bc6cc824b1dd5 0x24441f283ef07d6)) (q (w 0x245476e885104e2 0x174c2e7835f1dce 0x17442e68a529dd7 0x249c76488d694a7) (w 0x111c2ef862c9de3 0x14bc1738e930b1e 0x3bc407480eb1bca 0x221c529886d04fa))) (q (q (w 0x1a34347850911ce 0xf9436e86e10caa 0x23fc45e83ef07d6 0x21b2529c5d30b9e) (w 0x26ac0ed82830b1e 0x13ac27086bd11ae 0x3bc42a480e901d6 0x3a4c47f88bd0b86)) (q (w 0x1af61f783e507d6 0x5540ac8e110129 0xfbc1f581f903ee 0x21b417882989c23) (w 0x1d9c01083610332 0xa0c70880f101ee 0x3ac437289ab0e7e 0x17d435e85090a16)))))) (q (q (q (q (q (w 0x25a42ee85df0bee 0x245445e85c30c5a 0x111c2e985cf1dce 0x366452986f11d26) (w 0xd861f283ef07d6 0x173c2e9868d199d 0x257c4a782c88d7b 0x221c347893101f2)) (q (w 0xfac35e88e706c2 0x294c1b2836907de 0xfac1378d990496 0x9c448883e507de) (w 0x3b9c48a8edd10a2 0x3bac2e985cf06be 0xd9606f812086c3 0x3b240ba8ee30ac5))) (q (q (w 0x10f422388ff11ea 0x2e0c4b485090bae 0x245435385f31622 0x1e340ed46bd8d46) (w 0x245476e86bc8f1b 0x24441b089190d46 0xfac1378d9904e2 0x92c42883e507de)) (q (w 0x144401c8a008d7b 0x2bb44bb811f079e 0x1bdc749846d00ee 0x17cc1f283ef07d6) (w 0xe43b349319222 0x3b5c08f83cf00ae 0x10f403b8aed079a 0x17cc498891512d2)))) (q (q (q (w 0x9bc12589191222 0xda41b0885104e2 0x1c5473940398d7a 0xb3c1d28ab486c3) (w 0x161432a8db48d7b 0x24c62e885cd0b12 0x4840bd84eb1d25 0xe24248848d0186)) (q (w 0x3b2446b80771262 0xfac1f780391212 0x11c446b43e587ca 0x36bc76483e511ce) (w 0xe448485d10b9e 0x6c401b8e1e87cb 0x1dc14a81f303c6 0x2de05b812e9263))) (q (q (w 0x39c0b68151022e 0x714443827d0576 0x271c04a89310366 0x7dc13783e500ee) (w 0xe4484835f03f2 0x214414a83eb07de 0x1d9c76d89c082a3 0x24c607484ae87cb)) (q (w 0x253e06b80dd0ecd 0x34b24afc3b915da 0x25a600b805700a6 0x270606b80f10235) (w 0x5b44168d0f0706 0x4be06b812e94a7 0x294e529815110d9 0x7e44b0850912d1))))) (q (q (q (q (w 0x239c1d2835f07de 0xe44848a53077e 0x5444f6886c86bf 0x235c5298057009a) (w 0x173c2d5404d86be 0x13401c89090ba2 0x1b0c26e895886bf 0xaa448c82e70d4e)) (q (w 0xd7c33186650d16 0x544436867f01c2 0x2c821afc0391212 0x30c583495985ce) (w 0x239c3fa89590552 0x199434586911232 0x54443685ab0caa 0xe448485d10b9e))) (q (q (w 0xe61af88d7009a 0x472026c0551665 0x9e20a8c0f501b2 0x47a1afc3cd08ce) (w 0x142456649ed8202 0x6ba529c5cf0ba6 0x58c3fa41af8512 0x23fc4c38586956b)) (q (w 0x17442e681f903ee 0x17442e78bda930f 0x2cce55682b6959b 0xd545edc2ff0fe9) (w 0x1a2c37283171b33 0x227c12585cf0ba6 0x2dc0aa4db58072 0xb9c0ae80e7054a)))) (q (q (q (w 0xc7c6db835b057a 0x7546da8919069a 0xfbc0fc81f70366 0x227c15888510496) (w 0x5744af40b78072 0x1a2c48c831f06b6 0x173c05b85ad0b5e 0x227c428824b0ba2)) (q (w 0xbdc3fa40b78072 0x92c6dac35512bf 0x1b92708c039113e 0xc5c18f89190d16) (w 0x21b2739c5cf0ba6 0x227c73980b71c22 0x27ac25d40b78072 0x2dc56688869dbb))) (q (q (w 0xc7c4dd40b790a2 0x3afa4ddc68b1232 0x3afe2e885cf0d26 0x2462771c5cf0b5d) (w 0x3b8c0d98dbf146e 0x17442e78ebf110e 0x14244288039113e 0x37c7744a37816e)) (q (w 0x39c46b811d1dc7 0xe94284893f12c2 0xee40d981d911ce 0x2b3444380b7076a) (w 0x16b2773c851146e 0x239c4438ee71376 0x28dc1d283b5159a 0x173c42880b70a12)))))))))) (q (q (q (q (q (w 0x2de01c889f0ba2 0x1dc4ddc0f912a1 0xd7e5c8835e946f 0x82c66f8cdb1355) (w 0x192c32386ad07f2 0x24dc5c1862b18de 0x22f42e185bb0be6 0xc7c05b89090496)) (q (w 0x1fd25c1c039113e 0x9cc3e98cdf82be 0x36dc1ad8b831222 0xe444f824b063e) (w 0x167425584489707 0x17cc49b86d30c8e 0x1f4c13989110b76 0x112605b89090496))) (q (q (w 0x227c1258cdf06b5 0x1a5447384490072 0x38ba224cb83110e 0x221c2248cdf862e) (w 0x2f6c44f44499706 0x18e41e44b838072 0x160c2eb83891222 0x1b840f1819116f2)) (q (w 0x12bc1d2850900ee 0x15ac2dc85cf0962 0x12825bcc0b71212 0x3604070819116a6) (w 0x11c455288d709ba 0x2e0c2b5866316f2 0x261c2dc83170cca 0x112448c868d11ce)))) (q (q (q (w 0x128605b89090caa 0x12845a9c0e713a1 0x92c5c1835d02ba 0x92c6cc8039113e) (w 0x3a6a250c039113e 0xe9c264851b0a8a 0x11e425884af0ca6 0x22f415d81b70e16)) (q (w 0x1d2c3c9874f0ad6 0xad451d4b798b86 0x64c0ca8b7901d6 0xd7414c829b0632) (w 0x92c45e85c306aa 0x2dc484827d19b6 0x257c5bcc039113e 0x12326ccc039113e))) (q (q (w 0x257c14c4ee789ba 0x366447f85870322 0x221c250886d04fa 0x2464346868f11ce) (w 0x17442e686550892 0x3b7a224c039113e 0x64414c827b04fa 0x235c75a87f48943)) (q (w 0x12842c3867b1b33 0x17344af8355062e 0x227c224824b0ba2 0x3d43b344a18072) (w 0x18b44884edf81fe 0x3ba6125843d0c72 0x3bae01c895f113d 0x18ec3e9843d149d))))) (q (q (q (q (w 0x227c2e685cf04e6 0x333c48c4a4f8072 0x38bc4438ccf863e 0x3bce18b85cf0ba6) (w 0x173c2e985270dc9 0x3bac77983549deb 0xe444f84490496 0x3bde71788869de7)) (q (w 0xc5c01c889f063e 0x3bee29786e49df3 0x3be47758b791ded 0x3bcc4738e11062e) (w 0x1d9a250c4a111fe 0x2ad41ae4b798342 0xe444f824b1c23 0x174c372852f11ea))) (q (q (w 0x92c51384490b9e 0x227a513c039113e 0xb1a6c9c0391b26 0x36dc4438ef38512) (w 0x92c51389191b26 0x21b42248039113e 0x19f44c344498942 0xe245fc44a191fe)) (q (w 0x11265c18448930f 0x173c2e98317199d 0x80c1058580944f 0xc7c34689189707) (w 0x16e47674a27944e 0x364e17c8354999f 0x299c36e886d062e 0x1a0c12585cf0ba6)))) (q (q (w 0x18b2533c039113e 0x39ec1e74ecf8a86 0x10f434f86790cea 0x2ad46094e7b83e6) (w 0x235c03881e31cf6 0x299c37382791cca 0xe444f81f703e6 0x299e22489150d06)) (w 0x299c47a86e90d41 0x245434185cf0ba6 0x6a18892 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,32040223829836485148057604),(5,77380661380287484403196064),(6,120960709206197),(7,1805979735667294212),(9,127008694263955),(10,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,80273342496796),(20,62871669684270893737582734),(23,13221675141),(28,15772164273),(35,67),(38,11208491143),(48,132504439890055),(60,27808430067862573416587269),(77,135254628819094),(82,436900846606229533),(91,15772475569),(95,81919455436868),(145,1040432131183288470),(151,981886985496125589),(158,72845455238512378637287560),(160,7674638251220450508936),(166,1121523314164293729),(168,118211795378312),(184,70729281746455554384216209),(191,77077913385024565716205728),(192,824251651279978631),(193,1108020214481346726),(194,96768634462341),(195,130305886814344),(203,1315079681447600132),(204,1315106069726666756),(212,1062975419295572101),(214,810742502202318980),(215,8412674664949647474820),(216,1026919682631049348),(220,32038674285319895036256262),(221,1324114368627269638),(230,819750800968704134),(231,1035927981531660455),(232,1035923583082487942),(233,1035927981531652230),(237,1008923427472842921),(240,127006747459719),(244,9003042556543770403012),(246,1806001728584532012),(279,30239925592079),(281,120960574922900),(288,9113515823514512384134),(290,13960265897),(292,131957436235919),(304,1099004217925476562),(305,77077913385045457242562722),(309,869298093987987519),(314,9371815281487770419216),(322,47832447107091),(323,14905230450026009223186),(338,103366241058964),(343,1107989974220185750),(351,1107989974488637606),(354,104465886920854),(358,8523595838),(362,32644391618763516815966236),(367,92919471194260),(369,130857387614374),(388,117268165960611931365933084),(391,12886450356),(394,1121523314164293758),(405,14757962747159199006766),(407,1053948428495978658),(408,9408893426020367302818),(416,77077913385045456571408520),(425,2398355981899418304541),(431,68009383128764526972207240),(432,30830486412040401280090116),(433,9408915964908889538722),(434,117108726890629),(443,15369674899),(447,216060880781411),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459212463857246212),(456,1459221259950268420),(465,1026937276964839556),(469,508960089911697440),(470,1468229558850871302),(473,936862535100989575),(478,46732935602205),(480,1035945575865442438),(489,125908377288852),(491,1108007568822427798),(492,1513271053555212304),(494,15053020595190753755202),(496,923326993851793540),(498,9076856534643418120324),(499,932334193106534532),(502,986377388634980484),(504,119860593524899),(518,125359158239381),(531,69824827482127),(532,38387453479846891496267846),(537,1108003719927685270),(541,50581092057133),(548,1058443230553882745),(573,2150158273189152981948456065581074),(585,5704802357),(589,120960574849172),(592,129204764352612),(593,34088551882774),(596,1153045214430617760),(602,69521167678161807717236870),(604,122060220711062),(607,17114521735),(618,118208238616712),(619,1098998719897100436),(620,10738647175),(623,123314344747336099095494722),(640,15034196180),(643,230282539526695494737429979142),(654,1040455223880638626),(694,222108194734179),(696,15436906723),(708,129757741613220),(710,1013431972687224913),(711,247607957346947703477347958790),(723,8633945525140149616802),(727,130857387475110),(729,125906229469331),(754,13429734148748914294828),(758,131957301805228),(759,130307430383788),(768,13503521126143398363182),(769,13503584177088541343790),(773,1153061708514320574),(777,1144046262788341966),(778,1080995317645164718),(779,1144046262788145326),(780,1144045712428351662),(786,34156176231221088620085280),(845,140204444623079),(848,1148547109475393702),(849,2097401),(860,139654822838458),(862,609126650398519927660924878935),(880,1153061708313116862),(881,631423777164660390964994629766),(898,1751936540138848260),(899,436895898602283028),(900,1769950938648330244),(901,1787965337157812228),(902,59379802611732),(903,1751958533056086060),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,959366236768223379),(912,3350797),(914,3252501),(915,3318037),(916,2435213424755130548228),(917,3252503),(919,1143996227424780340),(920,15503909074),(921,3318043),(922,3350811),(925,3350817),(927,3252517),(929,3350821),(931,3252519),(933,1769972931565568044),(934,14352044320389790793794),(935,1783483730447679532),(936,14499618272979467206722),(937,1819512527466643500),(938,1842030525603495980),(940,73753330465096331066376328),(941,4169432590551452655652),(944,9408924972110560551080),(946,3350847),(947,129202415255684),(948,30225949706249592599789572),(949,262473514794756239832709087236),(950,3318085),(953,3252551),(954,3318087),(956,14942340130748496445506),(957,14942268070955837972498),(958,14610298737421724516418),(959,224307217989731),(960,16108069005),(961,3318097),(962,16711983319),(964,3318111),(966,117110941851817),(967,92368775725188),(971,1026940575633997924),(972,954843394345042004),(973,631422266450292404973601161388),(974,864771401797632064),(975,1143994578694602878),(976,1080944183911415920),(980,33853944789819434383802372),(981,572010485164728352),(982,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(986,1008886589873487968),(988,117110136438931),(989,657604719426961424),(994,1107986124788383891),(995,8634116662475879710870),(1004,572011034853392434),(1011,810728206269186100),(1022,1153054010859290784),(1024,1071983720276615343),(1026,8633945524590058242210),(1027,4169455102501000355844),(1028,69825498619964),(1030,92919471177861),(1031,8486470663287281696936),(1032,1031423832416878740),(1033,864791743903596608),(1034,15503909011),(1036,1121517267924459668),(1038,1031430430090764457),(1040,1121518367436087446),(1042,99515802632276),(1043,73752924623199417563578428),(1044,140204444229813),(1045,1148550411231920335),(1047,544992186539229222),(1049,544996034964398118),(1051,544992186538844167),(1057,1031424932129833108),(1071,132506655137927),(1083,8449559153044570308740),(1084,2150098844208105591415719610859524),(1096,125908377272456),(1108,1085493419378909320),(1110,9003038028203050582164),(1112,1117012568181407864),(1113,15100878998),(1114,1085493419378278533),(1115,98410317651988),(1116,887309742778802308),(1117,132506252247176),(1119,292763116058705949),(1120,1148524020133838998),(1121,1040455772025577638),(1123,1116972980930379896),(1125,1040455772025577641),(1168,463924093772251215),(1169,8855473083358559150134),(1170,1116958682648125493),(1171,51682885672982),(1172,59379802611780),(1173,69825297276990),(1174,9408852908468268966048),(1175,1148536116574019782),(1176,423386199232012307),(1177,1108016365720461478),(1178,130857387319462),(1179,572024230469492798),(1180,1153061708313116883),(1181,67624126308374),(1182,1013432525396541492),(1183,423386197419933718),(1184,50583374045204),(1185,1148539965200285846),(1186,17114521810),(1187,116558367064148),(1188,123709488226454),(1189,1112492474335928453),(1190,117112082702469),(1191,129204764188806),(1192,15100723336),(1193,12953239688),(1194,495453140528439366),(1195,810730405426102324),(1196,103912372346909),(1197,1116981226327769152),(1198,12950091770787864870978),(1199,129196978839605),(1200,51682885673030),(1201,9408852909568585900192),(1202,140202833838273),(1203,6641503475754548756532),(1204,8191336262859966857351),(1205,82472499675200),(1206,140200014823574),(1207,140200014921878),(1208,8338793068526037368886),(1209,1108012517094514854),(1210,127008023134358),(1211,8523726942),(1212,135255031472338),(1213,572017632124526614),(1214,968383332164452484),(1215,1098999269653364941),(1216,47834460618772),(1217,869294245496037512),(1218,8523726910),(1219,887275654629597282),(1220,1040424433662099591),(1221,572024229194113079),(1222,69825297129527),(1223,90719708946482),(1224,8412724170455587283040),(1225,82472499413020),(1226,81919253839900),(1227,135802303979668),(1228,8633945523490613698722),(1229,30240126828564),(1230,12282232967),(1231,136905774579798),(1232,117109263867956),(1233,92368976642100),(1234,16712106167),(1235,1116974629257904180),(1236,1080945831702069300),(1237,262470492037476332793191841836),(1238,9408924976506190790818),(1239,968374537145360519),(1240,1107986125593690175),(1241,140754602696880),(1242,9408961006405741690977),(1243,1148522370866495638),(1244,896309245586243719),(1245,15100993672),(1246,855784545856962695),(1247,122060220833975),(1248,12148015251),(1249,572019281996005438),(1250,1098981675453816980),(1251,1040456870329131143),(1252,9076766473646524080278),(1253,13758939272),(1254,1053947328648847525),(1255,16711983287),(1256,11342708886),(1257,9408893424920318804130),(1258,1107991623487602838),(1259,810736450055700532),(1260,954851638131720256),(1261,963858837386477632),(1262,1085473624411111560),(1263,11342733448),(1264,1053968221987332231),(1265,9408852891972372971662),(1266,123709488152726),(1267,549493036448129074),(1268,69825498669118),(1269,116010759012502),(1270,118209782218888),(1271,1148518522240155798),(1272,46733808001044),(1273,140204444647617),(1274,1013427027905642644),(1275,127005405552775),(1276,9445818464105330745541),(1277,77379886544987041975279776),(1278,131400163115070),(1279,9445818439365110866080),(1280,10134519894),(1281,1098981675319574661),(1282,1085473624411127944),(1283,67076719288349),(1284,62129185718332),(1285,16712122581),(1286,16711999701),(1287,87970997764241),(1288,1121531560031060032),(1289,3579091739247529664529),(1290,10738647185),(1291,14832058428),(1292,53332018872388),(1293,8523579452),(1294,1121527164602957921),(1295,16712122549),(1296,9482747966750613733440),(1297,81919790981202),(1298,636376444459064147031975338120),(1299,1058464114294644791),(1300,12953239700),(1301,125909249728676),(1302,74357940935341590908985522),(1303,29140413874205),(1304,16712106215),(1305,2271904730338006202848682145497134),(1306,572008834085085206),(1307,15100993705),(1308,67076719550524),(1309,144296838723723621971026709771024144056324),(1310,73753330487615982296203460),(1311,1080994216388403336),(1312,132506252247209),(1313,32989040255012),(1314,8892362073407936077972),(1315,508963939275997220),(1316,12684574828),(1317,1121496924677243028),(1318,572010484829143110),(1319,77380144844423025738391644),(1320,34088551882790),(1321,1148553160681775199),(1322,628940642424331266672850813070),(1323,3984965149814021595213),(1324,609140252437304072374580330644),(1325,75566866777478066511241399),(1326,631420149206578397316054794390),(1327,8523710556),(1328,571992890495377446),(1329,122601385640006),(1330,436895898602479645),(1332,810740302977540228),(1333,1080989267109191734),(1334,77380144857956366622785709),(1335,1153054011731607725),(1336,9445881521099734106295),(1337,140754200477909),(1338,77380144857965164662227148),(1339,1148555905367113890),(1340,35737685065760),(1341,67077793128493),(1342,4686022496003333521457),(1343,752161617823416390),(1344,114905475416096),(1345,67077793030189),(1346,572010484694786101),(1347,59380138156052),(1348,9002875904114224939156),(1349,1040437078246555702),(1350,125908847075538),(1351,12684574812),(1352,1108016365720846543),(1353,67076383940677),(1354,9445818464106740195533),(1355,81919790981188),(1356,1098981675453816996),(1357,8634116660276118233255),(1358,67077793423452),(1359,67623992074260),(1360,554002134774620228),(1361,8892267485169968095374),(1362,6174695484),(1363,50583239688252),(1364,436895897662758932),(1365,1098977826827509908),(1366,69825297104947),(1367,436900846605959197),(1368,9445881518350417797303),(1369,572010484829167686),(1370,129199126356001),(1371,69826572492892),(1372,122602056810528),(1373,1013430876867526816),(1374,100059920703542),(1375,53332622876704),(1376,1148553160883396798),(1377,864744461010903104),(1378,30240126844950),(1379,1098995421160382485),(1380,139646433206357),(1381,1031448573777313925),(1382,129208119910569),(1383,1121531010141839510),(1384,6174507059),(1385,50581561843732),(1386,125355600781421),(1387,11275083869),(1388,1107989974219931699),(1389,311992929939422362203423604802),(1390,1144031964371361887),(1391,1148553160883421371),(1392,963823652343128097),(1393,436896998315434013),(1394,1143983580289343509),(1395,46732801359901),(1396,968391031162069127),(1397,963817604961968178),(1398,11342708884),(1399,79171347292193),(1400,810701263603138593),(1401,7083986621302783344693),(1402,83018967040070),(1403,4169256928723025002513),(1404,105557411733557),(1405,67626274054214),(1406,12080128061),(1407,135252682399922),(1408,123151745523797),(1409,67075914039325),(1410,67075913981981),(1411,47834460299284),(1412,47834460495901),(1413,1153054011731583152),(1414,495453140528291910),(1415,4058752127208035762198),(1416,572024230469492830),(1417,46734747344916),(1418,631419243840446821342454792354),(1419,127008694296791),(1420,118210789040275),(1421,5172593872878760172897590335242388),(1422,9445881521099733999809),(1423,495453140528439334),(1424,69824693108765),(1425,9408893443614701092999),(1426,99515734925349),(1427,1144046262788087982),(1428,314470321470415540720478142508),(1429,1153045214564843613),(1430,15053034108739421585474),(1431,572019281996062758),(1432,633902378359595187678180262094),(1433,572008833883758630),(1434,1098977826827403397),(1435,1031427681311695017),(1436,554003234286264390),(1437,1153045214430601376),(1438,1153045214095081632),(1439,9445818456958974943392),(1440,67077793423420),(1441,9076870067985174544455),(1442,10738647173),(1443,16712122597),(1444,16711999717),(1445,9445602264932722991264),(1446,633898146528692003997742284960),(1447,1040435979809603759),(1448,1148524020133937318),(1449,11342708759),(1450,16711868629),(1451,8855473099851636269140),(1452,1035945576267300947),(1453,1116974629257912402),(1454,1108012517093875847),(1455,117112082825397),(1456,124807187701924),(1457,1148544913941799047),(1458,124806717800596),(1459,572019281996062790),(1460,1013430327111630998),(1461,1148541614467629206),(1462,9445818439364506919072),(1463,633902378211967181993612247202),(1464,62870636617056572025143429),(1465,1153054011597529264),(1466,59379332644893),(1467,1031423832416747653),(1468,8670784959095850025094),(1469,1040435979809628310),(1470,127007552766087),(1471,1148541614467727510),(1472,100615380787239),(1473,468429893160902701),(1474,999899734335553686),(1475,9445602261084432236694),(1476,6778691661),(1477,1148524020133961878),(1478,633902378211985178799935684770),(1479,118211594346631),(1480,132506252263560),(1481,77379886544978794094362786),(1482,633902378396380561943999946914),(1483,46734747541533),(1484,12685050031),(1485,1108016365720871110),(1486,9002970490149545255045),(1487,106115154362518),(1488,68915413343130452315144324),(1489,633902378211998707192077582498),(1490,126450682830909),(1491,77380661402821421431185430),(1492,17114259637),(1493,16712081633),(1494,136901949841586),(1495,57181383336013),(1496,73751559383985732564910228),(1497,1148555906575147156),(1498,32989040254996),(1499,1148550411433287887),(1500,77077654900915705845399702),(1501,1098995421160833093),(1502,117109263868038),(1503,8855473082259450224692),(1504,508942496181780497),(1505,824247802385203332),(1506,35738288914461),(1507,8855464075059792781364),(1508,9372026978707803414633),(1509,8855464076159304409142),(1510,8855464092651978825812),(1511,1080990362527146085),(1512,63777589254200074196631684),(1513,8117526758669507674244),(1514,9445602256685983105184),(1515,100616589467780),(1516,824257697989820468),(1517,15771115581),(1518,1148541614467588258),(1519,936857587298787463),(1520,1747442840008957956),(1521,486445941139406884),(1522,56826191711672146827321412),(1523,382843355748802580),(1524,123314603042287727034376258),(1525,490942942623146004),(1526,34088551628819),(1527,122060220784775),(1528,53332421550148),(1529,572010485097168925),(1530,4501496501875354673202),(1531,1117015317564457080),(1532,544997684097597508),(1533,981897982156210240),(1534,69822679752751),(1535,1144034165945630846),(1536,68010268644528307246350356),(1537,9408924951217557602464),(1538,869298094457880736),(1539,631424987049895369756034728126),(1540,5704917069),(1541,4169450606599095320655),(1542,14899929223),(1543,1026937276561793160),(1544,125352446664771),(1545,53332018855968),(1546,876604),(1547,69826572492860),(1548,123314972008699346889089090),(1549,38085074315869460290191404),(1550,876636),(1551,549493036112371767),(1552,118211393142934),(1553,6174507067),(1554,6174498845),(1555,9408965508355497582782),(1556,1117010915222388856),(1557,69827176046639),(1558,6174711875),(1559,152464114477142015958780054190553332850734),(1560,127008492937426),(1561,30239858483222),(1562,6174416941),(1563,136348636741648),(1564,6174548027),(1565,468430992672219143),(1566,31435871794158843363450912),(1567,9150346249170507038840),(1568,3837386691975785865248),(1569,9445881516150924902576),(1570,486445941273698372),(1571,8523702366),(1572,69825297129531),(1573,1085498367919128721),(1574,1108016365720871127),(1575,1148550411634622679),(1576,468430992873545735),(1577,1085476375001964680),(1578,67076987691053),(1579,69823350923296),(1580,4501496501875354517541),(1581,4021845122763840700453),(1582,486445941139210300),(1583,108312969494662),(1584,123314455468331288261861442),(1585,968379483134885942),(1586,7932955736241568268438),(1587,127008023158934),(1588,21103644601263457654040081686669410348),(1589,9076766462650871070886),(1590,118207567093831),(1591,69826370846779),(1592,9003020034147855515796),(1593,9076653868811560337447),(1594,70730204196258027511496836),(1595,454892702778163205),(1596,2271899778577775274351287710793772),(1597,15053047628335000698926),(1598,132506520920197),(1599,166075409194554278433489542603624016920582),(1600,9408947495606859612326),(1601,12684615772),(1602,136347495702621),(1603,9408947493957323702462),(1604,50583642480708),(1605,631423777865834847792350462114),(1606,127008492937429),(1607,67103315764164038528655398),(1608,127008023117960),(1609,1117025213370474616),(1610,4685945928214611927122),(1611,75566940623003356736667826),(1612,67076719386653),(1613,122408425186410819356295234),(1614,119688342092277903713206338),(1615,125908847075476),(1616,1004420928095387712),(1617,140202162446517),(1618,100616656683143),(1619,436899746557460497),(1620,53332622442525),(1621,1130537659036631188),(1622,74357461301979076122427542),(1623,6678189784575616131140),(1624,1080983771162443888),(1625,118211795656837),(1626,114362967720069),(1627,7248511067),(1628,1026937276561686660),(1629,74357461319984127709347974),(1630,13960265861),(1631,1026937277233332422),(1632,9002970490152766840979),(1633,8523395679379461947524),(1634,116560313360519),(1635,140204444647665),(1636,13503584177088541343783),(1637,571992890495377430),(1638,5172611207365368985342241506926754),(1639,1058463018541457511),(1640,1468220762757849127),(1641,2271899776764091374508365482336317),(1642,311992929976338370547801489474),(1643,55531511849020),(1644,463904850171019311),(1645,463906499438460975),(1646,463901001544548359),(1647,12282282047),(1648,7674638256168252850309),(1649,292766964148076561),(1650,96768365756455),(1651,9076667379610442653865),(1652,15905554492),(1653,140202431144134),(1654,6174761020),(1655,815248300919816325),(1656,5172623582532897584992720542728230),(1657,1148554810150936802),(1658,67077457584181),(1659,140754200223925),(1660,16712081601),(1661,11275051093),(1662,1153045214564835488),(1663,140752589545632),(1664,69826572509278),(1665,5192928283521803777459651633201326),(1666,140204444647649),(1667,1035950524204638342),(1668,1121513419298078868),(1669,4685981958661636661296),(1670,92368775749764),(1671,12148015237),(1672,11275526276),(1673,4169432590549506334773),(1674,119859452272786),(1675,92364681420821),(1676,508962289404616757),(1677,1108007568553951415),(1678,1080989266169765993),(1679,99516540919941),(1680,17114800369),(1681,4169450606599229276177),(1682,950348591616041092),(1683,92369715363985),(1684,1187975),(1685,92369111269508),(1686,67103426624814250410000526),(1687,118208238518407),(1688,10738630791),(1689,9003042540049216602260),(1690,107761266991175),(1691,1080956277666685031),(1692,1080990365681393769),(1693,959370086871089300),(1694,9003096601389706944685),(1695,67075914219597),(1696,136901480038575),(1697,1099008066954502308),(1698,19949194611137382822494212),(1699,1108003720128938134),(1700,1080995317645303982),(1701,1121527164602982497),(1702,572024230469419087),(1703,127008023118020),(1704,69824693051421),(1705,118209648001171),(1706,508966138433806372),(1707,53332421566496),(1708,50581897322528),(1709,1153054010859307168),(1710,123709353894021),(1711,1148555359906676919),(1712,131957301805245),(1713,129757741613093),(1714,35737685082148),(1715,15101255815),(1716,1098999269653364869),(1717,1121517267790217349),(1718,69824693149725),(1719,9445881516150320775343),(1720,6510256195),(1721,1108003718115508390),(1722,14462751783887676211216),(1723,77380661294717441678770326),(1724,752158319288533062),(1725,1108001519562055830),(1726,1031424932129874068),(1727,549493036112338997),(1728,117110136520868),(1729,1121523313090568342),(1730,17114521813),(1731,87970863448199),(1732,117111948681414),(1733,15100723348),(1734,436900847075991581),(1735,4685909891720541642781),(1736,16711852215),(1737,35738289086512),(1738,140203236540623),(1739,1067478470241157318),(1740,129206843834421),(1741,1153054010859307228),(1742,1144046262788145329),(1743,1013431976714674336),(1744,123708817047688),(1745,59380137951261),(1746,1013431976714305681),(1747,69826572509246),(1748,1031427680908943508),(1749,9445881521099398504670),(1750,1099005318040944804),(1751,130857387704535),(1752,1040435979809603750),(1753,47834460635158),(1754,1058381650721153072),(1755,571992890830938160),(1756,9445881516150522241214),(1757,1013430876397756576),(1758,62129320009764),(1759,1148548762367180998),(1760,140203907621072),(1761,292763116192899092),(1762,382841706011574301),(1763,382841706145816605),(1764,6494042136800291520647),(1765,1153061708514205865),(1766,90720447922309),(1767,1148550411634393254),(1768,140203907358889),(1769,53332622876752),(1770,11342626964),(1771,1153061708313141438),(1772,30240126771220),(1773,8264965586775809491040),(1774,69825162911797),(1775,1085491220154384544),(1776,127008962683044),(1777,129757741752484),(1778,140750441922748),(1779,123155436830816),(1780,10067542161),(1781,2576128490155799620174094440783916),(1782,761196308023378065),(1783,92918800089233),(1784,571992890830938144),(1785,1098995421161300116),(1786,35738289086496),(1787,127008023093384),(1788,1076417492459208774),(1789,16711868597),(1790,16711950529),(1791,15089819494550180372486),(1792,1108007568553951367),(1793,1153061706366836926),(1794,1121518367436087431),(1795,13960249513),(1796,436884901540003869),(1797,16712106199),(1798,1121530463808921815),(1799,9076766473646993891463),(1800,1058399243108581424),(1801,572019281995767863),(1802,1099008066820260053),(1803,9445818464105330450577),(1804,572010484829003831),(1805,572019281996030039),(1806,53332018757692),(1807,12953395348),(1808,436884902144081949),(1809,215421516141055859897210675204),(1810,67103426629303556386209934),(1811,292766964349378577),(1812,1053966022494265479),(1813,815244452427899013),(1814,20272877106370138091793196425368715270),(1815,12752183462),(1816,69825498357789),(1817,67076383744045),(1818,1099002018432434381),(1819,391858251249369095),(1820,1468229559052197894),(1821,572010484829167638),(1822,109407715909654),(1823,6973648475517619568776),(1824,16711606453),(1825,81919790997589),(1826,14832099388),(1827,959366238378991749),(1828,1107986125593845895),(1829,11812544676),(1830,100617059377302),(1831,1085498367919530160),(1832,8892344050210917433480),(1833,1098994319703179412),(1834,9408879915220948369577),(1835,125908511531156),(1836,1004372544080191591),(1837,67076383842349),(1838,53332153114644),(1839,136903493329060),(1840,69826371133527),(1841,10256777048639016419346),(1843,17114800309),(1844,122060220457095),(1845,122060220211335),(1846,153825244228829027910474014717492913881124),(1847,69826371084375),(1848,572017629976780822),(1849,8671010168207565119543),(1850,2576128491667288936085707345477676),(1851,1022438075987951764),(1852,53332622811168),(1854,100617126486151),(1855,136905573056566),(1856,30830043577577798159613956),(1857,8486529194685113376822),(1858,262463237744553761983627837444),(1859,1747451633954234372),(1860,17614096554156082120668583234478915601),(1861,1071983720276615337),(1862,628946386445504106124769886382),(1863,1085498366040055973),(1864,136905774579814),(1865,1008926177124515936),(1866,262470492037476332790507159556),(1867,53332622712861),(1868,122060220588179),(1869,262473817099998114286678687788),(1870,96768366002309),(1871,999917325514866823),(1872,1108003718585311410),(1873,118211661512887),(1874,2150173130585465956269840052797468),(1875,1144013267573112852),(1876,2576128491062752248309297376059445),(1877,4686022496006420889679),(1878,1040455773166313607),(1879,19949194611138482535448580),(1880,119687567288493311217205314),(1881,616564868735153834017265303702),(1882,46733271146525),(1883,125906229543045),(1884,5172633493308538258687149508755618),(1885,14765695109),(1886,129202616180818),(1887,1058472919314129065),(1888,436895898468089885),(1889,129198320951317),(1890,1058452028123439230),(1891,53332018872340),(1892,15772459221),(1893,15771082805),(1894,129204764188759),(1895,34156139369260889385181232),(1896,117111143178419),(1897,135255702691975),(1898,1058445972151377942),(1899,10738622600),(1900,262474119257666047147430658054),(1901,129204898422916),(1902,9076798001592157913238),(1903,129207045906564),(1904,1058464120670584964),(1905,129206911672454),(1906,2292182188181057955849465059819566),(1907,121501739794500),(1908,9482684914709985853544),(1909,129204495032373),(1910,11342708757),(1911,761196301982818357),(1912,1058471812822392854),(1913,1107989974220185766),(1914,9408947492307921985726),(1917,9408965512754617917630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2444533c5b71a15 0x36d66da886c9a17 0x2ec2685c6f31a15 0xe40fc81f301c2) (w 0x399650586650cee 0x36d273dc5171c59 0x2694443831f1cca 0xe444f824b0cee)) (q (w 0x399601b87669b6b 0xb2a77bc2f91b6d 0x269432e8ef981f2 0x3bdc4364efd8d12) (w 0xe444f824b0cf2 0x227c1258ef69dff 0x1a8477e88871232 0x3c0601c8449122a))) (q (q (w 0x7e40f98311054d 0x7cc75e8bb09e07 0x21b4238803903f2 0x199434388e71e02) (w 0x3bf44438eff0d3e 0x112448a8db511ae 0xb1a224c6a11232 0x1bb431d46a18cba)) (q (w 0x112622488509763 0x36d60cb873f0e9d 0x3af635484e50d7d 0x375e2e783171bad) (w 0xa9a77ec0fb0971 0xf0277fc6550cca 0x7640e84f0180b2 0x16457441d98096)))) (q (q (q (w 0x383a0e7c1d1039e 0x7542c34ae980b2 0x383e22485d10b9a 0xe941af4f058cf6) (w 0x6cc01c81f3105e 0x242422481f703b2 0x3c1447f835f816e 0x1d543d74f0790a2)) (q (w 0x2e0c11a86031e13 0x186c1ae835b05a2 0x7cc3e9827902ca 0x15ac12585c303ee) (w 0x23d44178b1f0842 0x333c01c889f1e0e 0x24244288f0511fe 0x180e22481b3016e))) (q (q (w 0x7dc0ec89870795 0x11240d9882f074a 0x15ac30182731222 0x24244288f0511fe) (w 0xbb41ac4603816e 0x131420086cb1652 0x15fc2a8854f040e 0xf341c4843d0b06)) (q (w 0x92c45e81650796 0xe942b581f703b2 0x244413987d3105e 0xe444f8b1f0be6) (w 0x23fc22481b3199e 0x2dc48486031e0a 0x2e4447a457f90a2 0x17cc1d289110afe))))) (q (q (q (q (w 0x23fc3018b1f105e 0x6cc4288f05199e 0x24240fb844903b2 0xe945c8457f816e) (w 0x7640d98909105e 0x180e0fb80b70892 0x12842488ec310d9 0x1642d081d10c9a)) (q (w 0x22ec1e68389074a 0x7640d984650c06 0x2dc48481f70892 0x1622301c57f11ae) (w 0x2cac246498783aa 0x2c441c485090dfa 0x191c326843d130e 0x2c7c2cf862b11fe))) (q (q (w 0x180c48882770be6 0x92c2e681f703e6 0x242434b84490366 0x1b1c2bf88d7016e) (w 0x26c41aa42778072 0xf043b382f9020e 0x195432e805903a6 0x383c4368b91116a)) (q (w 0x244442888ff0942 0xfac13b85bb0b72 0x7dc22481d90496 0xe444f80b71212) (w 0x92c45f87f484ef 0x482301c039113e 0x12441ae80c302ba 0x227c125847112be)))) (q (q (q (w 0x2dc0fb81d90072 0x261c1c4857f11ae 0x22d62e6844910a2 0x239c1aa83171de9) (w 0x21b432a88b505f2 0x92c42884a11c1e 0x9dc48c8039113e 0x9de47a835f11fe)) (q (w 0x21421afc1910531 0xbe470e48b58942 0x12844c3886d0712 0x11242e6857310a2) (w 0x227c13b857f11ae 0x13ac52749878072 0x92c3168ee91222 0x23fc2dc857f11ae))) (q (q (w 0x9dc05b8909130e 0x17dc4d54a4f887a 0x92c7758e109657 0x383e01c889f04ee) (w 0xe444f8ab504ed 0xe241e4843d1826 0x235c0fb81d90b06 0x20bc1d2856b0afe)) (q (w 0x261c47f82770b72 0x11240d980b71212 0x15f452783c89dd3 0xe940fb81d90712) (w 0x24244c388ff105e 0x293e22481b3016e 0x235c52784eb17c9 0x23fc13b85b90afe)))))) (q (q (q (q (q (w 0x3ba405b8909130e 0x38422bfce0f10da 0x9dc125857f05ce 0x9de4288039113e) (w 0xe444f824b06b9 0xe444f8ab505ce 0x9dc35189148073 0x92c68289191a16)) (q (w 0x128413b89150cf2 0x1a7a2bfc0b71212 0x23d433c80391dfe 0x245422481d50afe) (w 0x92c53c403984ee 0x180c0ae804c83ab 0x2dc0fb82b103a6 0xe601c886d0892))) (q (q (w 0x47c32d89c9159d 0x2dc0ec8101134a 0x221c344844903ee 0x15fe13b89150072) (w 0x7dc0ec8c0f0239 0x15fc1e086891416 0x273c1f580b70386 0x245401c88870892)) (q (w 0xe444380f904ee 0x1a9c360403990a2 0x175c27586be816f 0x287470d890884ef) (w 0x1bd448885d10b9e 0x1bdc47a86eb1232 0x2a7447f44498d46 0x2d5446b84eb0f0a)))) (q (q (q (w 0x23d4353844911ce 0x246437a89110dee 0xaa2224c6a30dd6 0x3b0c569457f81c2) (w 0x21b4224889f05f2 0x235c2758a0b11ae 0x180e73386831416 0x227c6c8898d110d)) (q (w 0x382c47385110892 0x261e30189190cf2 0x10f44c38dd311ad 0x1a8c2a087010c7e) (w 0x17342e780390892 0x19e470588e70a22 0x221a4c3c6031232 0x239c288898d134a))) (q (q (w 0x2464224889f1c16 0x202446b49c98c06 0x227c17c89c90cee 0x21b430189190892) (w 0x384c4434603930e 0x227c34286891212 0x246437989110892 0x1a8c30188f50dd2)) (q (w 0x27260d98a60930f 0x173c56685ad110e 0x305c48c4a4f8ba2 0x287c43682f90dd2) (w 0x2444224889f130e 0x1a8c30188f50de6 0x11245a388fe8893 0x6440f34449930e))))) (q (q (q (q (w 0x261e27586c48c07 0x3b82685c4e11651 0x354c68f876700be 0x13cc3fa4e0b82ee) (w 0x384628885489c1f 0x286a761c33506e5 0xa62707c2e71c1e 0x17f43664ee184fe)) (q (w 0x20dc3884ee98a26 0x1e9e38787a69dd7 0x31ba3abc7090ead 0x8c43aa4c6f8636) (w 0x3bee1a48efa9deb 0x3c1635484c50d7d 0x3c1e35582f10d81 0x3afe48483a51d7d))) (q (q (w 0x1a3c2e785d31df5 0xbf412a83549df7 0x3c361c489809e17 0x1a3c2e785d314e1) (w 0x1a3c5294a719232 0x1d12529c5111232 0xc4c1b54f0f8e96 0x1afc1fb86269e23)) (q (w 0x3c3c0dd43f78bba 0xc8418d87529e1f 0x26744a7811a9e27 0x3c5e07c816f1e2b) (w 0xd5a59ccb39126d 0x3c6e3e98f1982be 0x25278ec4711a7d 0x7dc6f7811700c6)))) (q (q (q (w 0x29540aa812f07d6 0x7dc0fc834d07de 0x1ac0d081dc825f 0x3dc15e87670366) (w 0x214409780e701e2 0xc7c363803902de 0x3c5c443898d0a12 0x5ec78a4a55913e)) (q (w 0x2d0475b88fe9e2b 0x1be41738edb1222 0xcd41b9836b1e2a 0xa240bd86a70072) (w 0x37ac73a8d4c9e2b 0x1fd427385dd0bbe 0xb9c48886c30d82 0xc941b9836b0df2))) (q (q (w 0x22f42e183170646 0x35360bd86a70072 0x3c5e766817b0235 0x170c7368b251681) (w 0x11943204e6d917a 0x23fc73689110df2 0x193c141823116ee 0xae415e876704f6)) (q (w 0x3c5c07380f101ee 0x1b3c21285151d9a 0x17342e78d4d059a 0x3c5444386a70072) (w 0x39ac3b3464f94aa 0x3ec6a6c11f168a 0x193c4738d530a52 0x3662327ca5502f6))))))) (q (q (q (q (q (q (w 0x18c52ac76701b2 0x214408f8b450236 0x227c17c80f902de 0x366647a864f10da) (w 0x10409a8dff1d49 0xd5c21284c5165a 0x26345da82b90d9e 0x221c13e831f14c2)) (q (w 0x1b0450d84011b32 0x170c44f86a705f2 0x23d4327886d117a 0x46c0268a549b33) (w 0x3e452ac2c5168a 0xe419a836b05ce 0x39b6327886d02f6 0x484078806b0ecd))) (q (q (w 0x30c4288a291a62 0x193c436817b176a 0x21b47658e6d110e 0x193e47a8d990c9e) (w 0x21426ccc1b30b45 0x23d4766816f15da 0x3c5637889b29cdb 0xd5c488825702d1)) (q (w 0x1b6c18b86ed06aa 0x14bc2e785d30dca 0x163431646db91ea 0x1636103843b03fa) (w 0x163c3a786ab1681 0xa6445e85c30b1a 0x2444376863c9e2f 0x1a2c4848cdb1e2e)))) (q (q (q (w 0x38dc38587390db6 0x173c2388eb50192 0x8c01c88bd0b9a 0x9f42978bb50532) (w 0x227c44382f902de 0x24647368efb10da 0x3c5a36dc8f50c9e 0xae411380410e16)) (q (w 0x5bc45e835514a2 0x2ed413e82990046 0x2eec6894f1785f2 0x1b9400486550cc6) (w 0x3c5c18b8319063a 0x170c2e785d30b1a 0xa64011816f0186 0x9f429782f9176a))) (q (q (w 0x11ac6eb8f1a8b1b 0x163448886ed0c82 0x1b6c46b87f5018a 0x3bec44382f9176a) (w 0xe42e685cf113e 0x21b4327891911ea 0x23d401c8f151cda 0x35322c6c64f1232)) (q (w 0x3ec0b78945090a 0x24642c688e70a4e 0x393a2c6c8f50c9e 0x23d401c85cd0b9e) (w 0x24442de88b48c83 0x163422489150c82 0x16ec72789108c83 0x245401c85cd0b9e))))) (q (q (q (q (w 0x16362c688f50892 0xb3402080e91cf5 0x1a9c17c8a610572 0x9f445e85c3063e) (w 0x242456688870c9f 0x190443688510b1a 0x3b5c73281e68db7 0xe403b8aed13ee)) (q (w 0x23d40bd858d1212 0x1a4452748b590a2 0x163448486db11ce 0x227c320886d10a2) (w 0x39cc52846db916a 0x190443688f50a5e 0x2b3444388b5113e 0x1a2c2d681b310a2))) (q (q (w 0x24242e886db1232 0x1f4a2c6c5cf0b1a 0x10f4234854f02ca 0x383c13546418b1a) (w 0x9ae2c68039059a 0x17342e786410c7d 0x1b6e48886418072 0xa2409189091a02)) (q (w 0x2464288885101f2 0x3a243e948b58b1a 0x5ac2108e7906b6 0x4bc1188a4d02ba) (w 0x2ccc49586d313d2 0x221c51a831f01ce 0x170c1a78c49116a 0xfac2a0853f117a)))) (q (q (q (w 0x246428884a507de 0x2afa097c8510b1a 0x144413583eb82ba 0x227c0ed88d70b1a) (w 0x24642a08851025e 0x191c2cf412f8b1a 0x14fe2f98b1104d7 0x38bc56681b31212)) (q (w 0x293245ac58d0a22 0xc5c49589c31d7e 0x1b6c2c68511116a 0x193c443858d0a22) (w 0x4bc436891910a2 0x3aec76d8a548c9f 0x286c26e84eb11ae 0x163401c836b05ce))) (q (q (w 0x3bba45ac16d066a 0x23d601c836b05ce 0x23d418b8ce514a1 0x221c0b680770072) (w 0x4bc4368919116a 0x4be327889f10a2 0x26aa327ce090b19 0x190438148b589c2)) (q (w 0x29c45298449113e 0x16342a0812f0d8e 0x2ea40b68f1091eb 0x7e40f988f5066e) (w 0x2c5247ac12f0072 0x7cc0d982b51c7a 0x7ce2e881f9105a 0xe42e685cf1895)))))) (q (q (q (q (q (w 0x28d655a858c905b 0x1d9a527c50b1355 0x3c0a529c0f719de 0x199407880f716f2) (w 0x1f4c36e8def0caa 0xd741ab8257062e 0x3b3409785cf0ba6 0x214451a8bdb113e)) (q (w 0x21b42a089110e06 0x29562c68449113e 0x37bc529c0f114a5 0x329a538c03900e2) (w 0xc644d54b1589de 0xd741ab822904a6 0x23d444388bd0b86 0x93418e835a96f3))) (q (q (w 0x2de417682fd0eaa 0x143c2858b1507ba 0x28d453887d30c82 0x227c52a88511d9a) (w 0x221c2c688bd0b86 0x201a52ac86d11ea 0x1b1425786a90a1e 0xb9c07389110d86)) (q (w 0x26cc1b582df0dde 0x123401c833d02da 0x76c46b84eb08e2 0x1234012858d0a82) (w 0x235c23884eb1282 0x2954766885103b6 0x4bc2c6854110da 0x29c6075870a94ab)))) (q (q (q (w 0x3525bcc285127e 0x2eee2c684f309d6 0x2eec2a48c190d85 0x3ac38287150e46) (w 0x22f42e18285127e 0xc643a74bbb8b1a 0x23fc0c9875297b7 0x11e41d48ef10e22)) (q (w 0x7cc25784b31212 0x4bc45e85c3056a 0x9f414d82990046 0x7ce52a88f5110e) (w 0x110c5f4876917e1 0x1c8c327862d01aa 0x1c5412a82070326 0x2de4075874f0e0a))) (q (q (w 0xc740f98285127e 0x8c45e85c30632 0x9f42c6829b0532 0x7ce52a88f5110e) (w 0x2fa42ec838b0809 0x2484358877d09be 0x3542b584710ca6 0x1c8c3a981bb00fa)) (q (w 0x1c4438587450e3a 0x163c38487050e2a 0x93c0b180eb01d2 0x294415c825504ae) (w 0x170c0f9835506ae 0xa6c14c8023117a 0x23d4443827d0b1a 0x29544af86db14aa))))) (q (q (q (q (w 0x6cc03b81dc80fb 0x64442880391776 0x9f414d82990046 0x7ce52a88f5110e) (w 0x7ca202c0391365 0x101437789111d96 0x2954097807d113e 0xd742a3862c80fb)) (q (w 0x1b820f9c255040e 0x15042e783170e06 0x112403e8509025e 0x295c06a44058b1a) (w 0x163c75887230bb2 0x3ac074870b0e0a 0xd5c15c81630a8a 0x170c48881f3080a))) (q (q (w 0x8c44f807d117a 0x9f42c6829b0532 0x7ce52a88f5110e 0x13bc39f8e9b0331) (w 0x22f42e189ab0e9e 0x15141ae44058b1a 0xc7420281fd0876 0x170e2c6827d0632)) (q (w 0x3ac074875704b1 0xae411381fd02ca 0x170c1aa835714a2 0xa6401181f30c36) (w 0x221c13e88bd0536 0x142c2878a5511ea 0x257c2c6889f00fa 0x2cb20f9ca55113e)))) (q (q (q (w 0x1b0436181990e86 0x167a12cc8bd1682 0x10142e1c22d046a 0x143c12c86470d56) (w 0x1b8437789110a16 0x1424372868b1212 0xa6401185cf0ba6 0x5b41b582e70536)) (q (w 0x4bc19e803900fa 0x221c13e858d03e6 0x10ea2ecca5511ea 0x193e10381fd1d9e) (w 0x1aac15b81b50809 0x8c32782590bb2 0x2444484829b0532 0xdac377868b05ce))) (q (q (w 0xcf40b686e10dca 0x1424287850b03e6 0x221c52a827d00fa 0x173c2e9812f11ea) (w 0xd5a03ec58d0072 0xabc18b812f946a 0x1f447386950202 0x96613d8c7283e7)) (q (w 0x30c157c06b0239 0xa440e1829b0ece 0x101616482c504f6 0x239c34a810110a2) (w 0xc5c0f9886d00fa 0x174e06f811c83e7 0x227c09781f3113d 0x398c007872c83e7)))))))) (q (q (q (q (q (q (q (w 0x1040568023001f 0x2ed42518a510532 0x289c09745d984fa 0x7cc443807d11ce) (w 0x5843fa412f913e 0x13ac46b41f38b1a 0x152c26e800d0c9f 0x1f4a006c58d03e6)) (q (w 0x1f4473800d1c16 0x152a0f9c12f001b 0x1a54202464f8c9e 0x1f447383170202) (w 0x10160f9886d10a2 0x77236dc0c31ba9 0xaec3b381b300d6 0xe407380ff01ea))) (q (q (w 0x2ed414c81910db6 0x239c202888704fa 0x7cc436885100fa 0x2ab476282c8880b) (w 0x1ac0f3471d84f6 0xe416281c307ca 0xa7c0c883350d2a 0xf9634a871d0db6)) (q (w 0x22f41f285d9110d 0x21b4202807d11ce 0x4be097885103e6 0x4bc07381011da9) (w 0x21b4202807d11ce 0x2ad4327412f83e6 0x37520f9c58d01c2 0x7cc15281a11dbe)))) (q (q (q (w 0x4bc173807d11ce 0x4ba0f9c86d10a2 0x3444f81f312be 0x34765886c801b) (w 0x1944532400d825e 0x14c0a9412f9b8a 0xe241db83c682a7 0x30c4a7849500c6)) (q (w 0x10f46ea807d11ce 0x227c0b188510aa2 0x7ce2c687f509da 0x1fd40f9812f10d9) (w 0x21420f9c58d113e 0x7cc1f2c16d13a2 0x10160b689d083e7 0xd322eccee31ba9))) (q (q (w 0x1764031896912a6 0x11f44df84b91286 0x7dc42881f311ae 0x1f447383ef03f2) (w 0x239c07d800d0a12 0x1a2c769400d80fa 0x18fc2de891080fb 0x1544436843d0942)) (q (w 0x173c0b184ed025e 0x245400680390b9a 0x7ce428858d0892 0x1fd20fbc0d10e15) (w 0x5b416f41f383e6 0x7cc1f2889e83f3 0x7cc01c8a5283e7 0x16e447f434d90a2))))) (q (q (q (q (w 0x2b3476d8909034a 0xf960068449122a 0x21b41f28ac5110d 0x7940f381b3069a) (w 0x21440f980e70072 0x126a0f9c85100ee 0x1f426e83c31dc6 0x59448c85511b7e)) (q (w 0x190421e87d30a22 0x16f4488863f105a 0x17342e78ec911fe 0x333c48480390ba2) (w 0x163400681f311ae 0x1f64738449122a 0xe44fb8ee31c3d 0x112448a8ccf1212))) (q (q (w 0x214403e889f001a 0x24246d781f311ae 0x340f988d7199e 0x173c2e88449122a) (w 0xe60218eae801b 0x1f61ad813306a9 0x18b20f9c3a90961 0x25da1a6cc090bba)) (q (w 0x145c25683e58842 0x10dc04583c087df 0x12b221bc3c9014e 0x2c1c3ee44499c72) (w 0x16362728cec8943 0xa1a2e6c5e30d81 0x1d7419445cf85ae 0x176635586c08ba3)))) (q (q (q (w 0x1da2320c31f0d9d 0x2c4c3ee464f87f6 0x1b6e1fa85508ca3 0x243a38ec96f10e5) (w 0x1cb616586930d1e 0x145c3538f1d07b9 0x64c15047438a2a 0x1d94193475785ea)) (q (w 0x17323b2c23507ba 0x11941e245cd85fa 0x1f4e4fe85ae8ecf 0x15b23facba910fd) (w 0xbb42ec482d8eea 0x21b619b82c890a3 0x14fe29f8b811385 0x7ea443c1cb0b61))) (q (q (w 0xb2c19683330316 0x27ba44fc00d0592 0x172432948bd8512 0x1ab41ee48d78b96) (w 0x239e36986d10842 0x2b402380cd0e51 0x173c210877891eb 0x311c3258aad0d9a)) (q (w 0x1abc16886d08b9f 0x18142b78dbe91ff 0x21b6347886c9213 0xb3a488c7790ad9) (w 0x13943be49158d1e 0xbc4770491989ea 0x257e72887be929f 0x193e247864f0921)))))) (q (q (q (q (q (w 0x123425680250071 0xe60238471124e 0x181448a805103a1 0x1b7c370866b0c1a) (w 0x3e41a481590d1e 0xce0198a6883a3 0x245634783370dbd 0x25a61c8876d0e81)) (q (w 0x2292120c0510481 0x3a45f649bf9752 0x5ec58d836e93ef 0x15bc2c249fd801a) (w 0xcc60068330944f 0x27ea0fdc00d03f5 0x3419749fb801a 0x1f1e00687c6865f))) (q (q (w 0x289251ac00d14b1 0x3451e4a25801a 0x169e00685a6947b 0x2d32529c00d14e9) (w 0x344e64a55801a 0x274e00689d2939b 0x2dba52bc00d1725 0x345dc4a59801a)) (q (w 0xd06006834094d3 0x6200ac00d0029 0x3400e4019801a 0x29d60068b22803b) (w 0x2c6a556c00d1915 0x346664ab5801a 0x5fe006817e959b 0x31d2131c00d04c5)))) (q (q (q (w 0x344f04b1b801a 0x5c6006817093c3 0x38a24ccc00d1331 0x344024b23801a) (w 0x1e6e006879a900b 0x3ae2596c00d1d65 0x3454d4b4d801a 0x360068a5c9537)) (q (w 0x1c540b186db07b9 0x1b6e01280471a8a 0x1ca602380ad0e51 0x27f41b9823d0b4d) (w 0x307a4fec6f102f6 0x11c3b54a5d8d56 0x21d25bcc02516df 0x5ec3f649bf937e))) (q (q (w 0x27f64fe86e09703 0x1fdc52ac6f914a9 0x21943fa88fa9727 0x2ee6125836a8feb) (w 0x5625ddc0150fcd 0xcd416282c90482 0x1fea120c28901f2 0xd725f4c7e11752)) (q (w 0xc743a9416982d2 0x2c9659286c497db 0x1aec5fa4bf197c6 0xc2638783088d77) (w 0x1ec25fac0d70f39 0x254260cc015003a 0x11345ff4c1f80e6 0x80c0cb4c4b88b2))))) (q (q (q (q (w 0x65e2eb875b0d8a 0xdba306c60d0b4d 0xd246d84c738b4e 0x322e1388ec298eb) (w 0xdcc1b7830b1331 0x23da653c33d0de2 0x1c2a666c6f10dde 0x12c406680c70752)) (q (w 0x11c45d7848f0efa 0x333e1d284b0975f 0x65a672c2970d89 0x3ac44298d4d8e7e) (w 0x5b41c6838b02fe 0x11c23887ff1432 0x1aac3aa4dd7852a 0x1b1436182250bc6))) (q (q (w 0x68415282e70b4e 0xb7c07880f70f42 0xf746e8883102da 0x11c2388a190716) (w 0xe2c6a68eb09c13 0x30c704848d071a 0x143c14a804708e2 0x35364a08dd70a16)) (q (w 0x212455a86f113f9 0x5fc47b4ab58ffe 0xcf44fe4dd7903e 0x375c6e5883113fb) (w 0x2fc26ebc16d199a 0x2ad46eb8bf18bae 0x14246a68e4302da 0x375e68b883a9a9b)))) (q (q (q (w 0x2224704c27d1c6d 0x1dc385811701f2 0xe2c064816d1d62 0x1bbc50c886f071a) (w 0x382e061804708e2 0x383e43780cf0fed 0x382e7058e299b96 0x175c3ad8ce5032d)) (q (w 0xe2c758873f032f 0x375c705848d071a 0x25046a6804708e2 0x382e6668e2899cb) (w 0x3c1466a841b1815 0x11c246838b0bae 0x35342388dd71c16 0x372c4374c0b99ca))) (q (q (w 0x302e605894099cb 0x1c2c1d280eb0961 0x1f8c21e80c70792 0x11c238815d0aa2) (w 0x21a6a6c83f00ee 0xa9410e845b08d2 0xe940d0803d0792 0x3c407b84b10f3a)) (q (w 0x26fc6a682df01ce 0x20fc03b80c308e2 0x216c06787e2843b 0x65c450821d137f) (w 0xe341c58eb10e7e 0x11c450c8e5d0712 0x2bb441f4197808e 0x250444b80c302de))))))) (q (q (q (q (q (q (w 0x37fa0cbcc0b032e 0x2db452b421d9c12 0x215a52bc6f904e2 0x22940b689411dda) (w 0x288c55a4197832e 0x2ad6238884902f6 0x2bd2306c60d06d9 0x1dc5c8811d074a)) (q (w 0xde41d5876a95eb 0x8ac09982d496db 0xd343628627186a 0x941bc876b100e) (w 0x201e5b6854705ab 0x302e0d1867d1a65 0x34ce00e80191775 0x35360cf85e90b0d))) (q (q (w 0x5b40bf880710a5 0xa5455a850f0a16 0x123401287ff0a12 0x1daa403c471091e) (w 0xd360128047069a 0x215c24788071bad 0x1e82403c19708e2 0xb7c0ee80f700d6)) (q (w 0x1b7c37283670486 0x169c332866b0662 0x36a44cc82ab061a 0x16cc40e81a30cfa) (w 0xcc628489011062 0x6340c488111045 0x11c416a848c9023 0x12340128b6d0a8e)))) (q (q (q (w 0xa54238850f0a16 0x20c637889fc9047 0xb9c2468389104d 0x68c33e8da916ca) (w 0x20c4238882311de 0x204628480c31022 0x30c4088dd10661 0x20460678b808663)) (q (w 0x3744707482393ae 0x20c60cb88070662 0xcf41b5824b0699 0x12340128b6d02ba) (w 0x9440b349fd88e2 0xf744d5873b156b 0x1b1461a86ab07fa 0x2db4023834d0d86))) (q (q (w 0x33c238848d004a 0x151c16a89fd05ce 0x142c246802516da 0x20c40cb84710a1e) (w 0xb544118aec85ab 0x201c06181970662 0x67c2f4858885ab 0xd3657288728663)) (q (w 0x11c450c83891816 0x169a39dc9050186 0xdd41a681a317aa 0x1cec47d817b0df2) (w 0x20e4482891d04e2 0x266419c83728e77 0xd3440e8da90b4e 0x1a5c2a086fb02da))))) (q (q (q (q (w 0x186c41c89050186 0xb540cb88070e76 0x2d9417388268673 0x208e0bd8aec8e77) (w 0x30c16a833911f6 0xa9216ac941100e 0xce60d1867d0e76 0x26fa006c3490019)) (q (w 0x19ac36f473b8672 0x1a3c07c834912de 0x1ce455a874e900f 0x37bc3718158904f) (w 0x60407c834912de 0xe2439d41818d1e 0x22640618471091a 0x65e0cb82d5107e))) (q (q (w 0x1b84330862f0b0d 0x29dc59b82d90dbe 0x79c0df826903f6 0x3743ce806303c6) (w 0x16cc0d1867d148a 0x65c4a041bf9016 0x5400e878e832f 0x18be4cc837285ab)) (q (w 0xdd41b7832d1331 0x1cee1a581fa8dc7 0x3dc0498e2502b1 0xa2c4d686e49063) (w 0x11c410e49ad8cd6 0x1c2c0758c32843b 0x26fe18e89f706b6 0x27f661c8d590ea5)))) (q (q (q (w 0x286641e89bf937e 0x220c36285d51599 0x1ca4069883705fe 0xf241d284b1015a) (w 0x11c4440807713be 0x1b6a522c0250712 0xe9425880ad01d6 0x302c52280770792)) (q (w 0xe2406184711432 0x29163928295004a 0x151c75887791752 0x143c284843d07ea) (w 0x123461689410a16 0x150434b870308e2 0x1c46294ab5869e 0x1f061c487c1159b))) (q (q (w 0x1d4c5bc85e30d89 0x27dc18e831906a2 0x3ac43bc872501a6 0x58c012850b0a1e) (w 0xe2c56687ce9703 0x2ea43e047cf8712 0x12c41d287cf1702 0x1f7460582df01ce)) (q (w 0x15440ae816302ca 0x30b40618295156a 0x2504238848d0712 0xd3c2a086970e06) (w 0x15f40cc47c1832e 0xa6421d873f0f9f 0x1b0c1fe864b1d62 0x2ad641d82f90d8a)))))) (q (q (q (q (q (w 0x27f41ae822906ad 0x2164566c2f913fb 0x12340128c2d137e 0x21a25eac94108e2) (w 0x2bf40d981c519e2 0x1a3c07c834912da 0x1de45ea8acd1817 0x14241fa85471d62)) (q (w 0x9455a850b0a1e 0x11c42468c2d1282 0x1f8410e8b808a8f 0x30b4285850f07ba) (w 0x2f560b18471091a 0x216461ac2f90d89 0x1b141a8893a98a7 0x30b47118cf19e3a))) (q (q (w 0x11c424683fd004a 0x2f541fe8c53186a 0x58c238848d17ab 0x151c2a8815d0302) (w 0x30c28487c1156a 0x11c42468025185a 0x28623e0c1971282 0x143c75887791702)) (q (w 0x24ea50cc0250a16 0x1b140b183511c46 0xfd41fe8f1d0aa2 0x1424403883d1432) (w 0x11c42468025185a 0xd463e081971282 0x2db249dcb81137d 0x10f4522888917e2)))) (q (q (q (w 0x9461680c30aa2 0x28664a08471091a 0x286650c816317d1 0x291625883a50791) (w 0x12340128c2d137d 0x28645c0894108e2 0x143c2848eb10ef2 0x11c42468c2d0a16)) (q (w 0x286614a81971282 0x33c25b6c3391101 0x2e06238848d07fa 0x57416f80e716da) (w 0x28641c583f50aa2 0x12341c489410186 0xa541a88471032e 0x192c14c43519752))) (q (q (w 0x15440b18bd49433 0x12344a083510a8e 0x1424403819708e2 0x1de449d43518f82) (w 0x94285850f1d62 0xe2c19c89048a8f 0x30b406182950a8e 0x215c238848d0712)) (q (w 0x8746308c348673 0xd44446833910e6 0x30b4238848d1282 0xce60cb850f0a16) (w 0x31c5d788370db5 0x2414091890f0ff6 0xd4442b8d7d01f2 0x250406182950512))))) (q (q (q (q (w 0x142c6168471091a 0x151e19c81970a1e 0x2b346f781650fad 0x30c1a8887301f2) (w 0x942a38ab50672 0x11c42468c2d1282 0xff461a4339832e 0xd4419c88730ef2)) (q (w 0x142c2468c2d0a8e 0xce60cb84710a1e 0x2db45f88af51111 0x2504061883d10fe) (w 0xd46238848d0712 0xb7a2a3cd8b1091 0x27f42a386db82ba 0x388c07582ff0e22))) (q (q (w 0x107c25880e7015a 0x123401280c3052a 0xaf23e0c94108e2 0x1c8c022870f063a) (w 0x1dfa41bc0d31a8a 0x15dc2cc893b8eaa 0x27dc1428653063a 0x388c2588837015e)) (q (w 0x3c142c68e5b05fe 0x1f04264ccd50992 0xce40cb8c3906a2 0x12340128295000a) (w 0x2bb23e0c94108e2 0x1e244df483782de 0x388c28d8b810f2a 0xf4401286c505fe)))) (q (q (q (w 0x11c424683fd07aa 0xa540028b6d0a37 0x12341c583890186 0x146c41e478988e2) (w 0x1f0414a80050f12 0x1e264a08339032e 0x6442be85891101 0x1754361864b0532)) (q (w 0xe2442c8c5305f2 0x11c40cb8789091a 0xa642be858e8f2b 0x9f461a82f90876) (w 0x123424780c91c12 0x37b43df47c188e2 0xbfc38889fd02be 0x2b471180eb02de))) (q (q (w 0x11c420f84b101ce 0x2194264883b0186 0x1419c87950f82 0x11c4247848d004a) (w 0x13260cb87891872 0xff46298c350a35 0x123c00283390992 0x11c40cb8789091a)) (q (w 0x163c0fe83548993 0x16640dd451b8532 0xba417a87528f13 0x26fe17f87dc8f2b) (w 0x27f62648ba910ad 0xe2455ac0770795 0x27f41d28471091a 0x23c457a890a959b))))))))) (q (q (q (q (q (q (q (q (w 0x48c4f781b3105e 0xce456684b101ce 0x2fc423889fd0512 0x27be4a080c30992) (w 0x27bc47d8af51239 0x30c19c847117e2 0x24124f7c9fd1282 0x27f46be89ef1752)) (q (w 0x27be26489410186 0x1b0a4fecd630531 0x2db62be8acd9432 0x20ec5c0cc3505f2) (w 0x21bc57e8a08975f 0x11c44328af517ab 0x27f257acbaf1702 0x27f62ea86c30c96))) (q (q (w 0x20ec4258c3505f2 0x12344f78af50712 0xce44a080c308e2 0x302c4394b81832e) (w 0x2e040cb89ef0a12 0x25a40cc44c98992 0x1b0c325843b0532 0x132461a82f907fa)) (q (w 0x123401289ef15ea 0x65c23889410186 0x1dc5c841978672 0x132645988fa8673) (w 0x25a60c681890555 0x4f24f7c56b0b05 0x56209ec17908d6 0xd0c3708af58492)))) (q (q (q (w 0x296652c81fb0d16 0x1f825c0c34b1aed 0x33c3f04baf825e 0x29665c08a5897d3) (w 0x123a605c16f0fd9 0x5ac3db434d869a 0x314e12581e6985b 0x1fb2630c4eb032d)) (q (w 0x30c3ee8cf1906e 0x11c466a83fb0922 0x31840028197098a 0x358e16f88489a8b) (w 0x37400f806312a1 0x1fb441b8d7781ae 0x107c6d980e70fba 0x65c27b8c611a8a))) (q (q (w 0x36a613981e49a8b 0x36ca6e5c2ed06ad 0x25bc20f8dd181ce 0xa2426287e519aa) (w 0x31840cb84f709ea 0x13dc3ef47e59a8a 0x1f963f2819718c3 0x7ea4dec0fd1379)) (q (w 0x2c026a2c25f04d2 0x34b26ebc19709d6 0x34b6124861507d2 0x1f843f186f1100d) (w 0x37b60bd87e2900f 0x201e6eb8509100d 0x22da705c5411815 0x3e40c0896f0186))))) (q (q (q (q (w 0x1f84705850905f2 0x375c3f288070fba 0x20fa0c0c19709ee 0x65c6f684dd12c6) (w 0x12c2403cdd70a12 0x131466a841f16a6 0x37b427a84710a82 0x65c0c082b1000a)) (q (w 0x3172403c8071bae 0x7f404c48b798b6 0xb7c2a34b53840a 0x2ed407380c31816) (w 0x201c20f82f90962 0x65c26284f519aa 0x142388dd70a82 0x6063f281810562))) (q (q (w 0x6022a3c7890ca5 0x2a620c0c19709ee 0x7ea3c4c67d0346 0x65a1a2c345067e) (w 0x1fea0c0c1811592 0x39c493419789da 0x201e06887288fcb 0x11c425680431282)) (q (w 0x58c01c4ac9924e 0x316e238848f0a96 0x250406186db0a95 0x33560b087dc8db7) (w 0x152c0b68a0f0f7a 0x11c424780c3107e 0x375c27687dc9baf 0x375e0c0892701ce)))) (q (q (q (w 0x1b6e49380e70db5 0x375e0c08dd709d6 0x2fea707c5f112a9 0x832712c5350a7a) (w 0xbd42ed819304aa 0x1fc32986b10e9e 0x1c7c2258cdb0ad6 0x1e2c1b083dd04fa)) (q (w 0x1064564870b0ed2 0x2b40128dff07ea 0x123462d816302ca 0x11c2a589410a92) (w 0x249c23884ad0086 0x83629e8d0280ff 0x6046eb84eb00fd 0x1ac60c089268bb7))) (q (q (w 0x14bc19e8b8118e5 0x249c0bd86f101ce 0x1ffc424883f1076 0x250406182de8e3f) (w 0x22cc44b478b82da 0x1e2e49380e70f16 0x5ec65384f70fb5 0x39c4594ac99602)) (q (w 0x1e2c56488970d62 0x1ac60c085db0e3e 0x1e2e27b8eed1281 0x1c7c35889d70fbe) (w 0x132a358c5db0302 0x13dc3f0471f8d52 0x11c447a848e9593 0x1f411382b691eb)))))) (q (q (q (q (q (w 0x178c3a788f5063a 0x1b0c1fe864b0ed2 0x33417f870b0d8a 0x123461c80ad0072) (w 0x12b40218047091e 0x375203ec92708e2 0x33ec6bb88f581ce 0x249c3f684f701ce)) (q (w 0x13dc3ef807d09ee 0x10c394407d80fa 0xe245204b81895a 0x60403e86b098b7) (w 0x1c2c48c407d8bb6 0x31ce58487ec8d63 0x9c360857d0c9d 0xa84248864b0502))) (q (q (w 0x5a2140c4710536 0x17410281fd0132 0x22dc20c84230b1e 0x1f0414c85071232) (w 0x1c6c39b880704fa 0x2b406887090e16 0x11c45cb82f90502 0xbd40c9829882d3)) (q (w 0x1f42ed8c72840b 0x108e02188068503 0x249c07382df0fb9 0x33c6f680c30302) (w 0x48a283c28100fa 0x1f944e8464f8522 0x2c1c6f687dd0e37 0xa0628382810302)))) (q (q (q (w 0x5a6021804702d1 0x306216ac01905a9 0x5a425645078032 0x176c03e8281124e) (w 0x7ea03ec18108e2 0x2e5c3fd4169865a 0xcb60bd871a8503 0x25022edc16d1149)) (q (w 0x176c16f80c3032e 0x60447d892701ce 0x2294196807d10ae 0xcb603e88570302) (w 0x1fa2edc2890245 0x39c42b84c9032e 0x1f40c0832d124e 0xc74127835a80fb))) (q (q (w 0x60633788ca80ff 0x13ac55f81610071 0x39c0b68a0f0f7a 0xe60618511124e) (w 0x46c6878d311a55 0xe4424817b032f 0xe6250883b0186 0x27dc127c22d0375)) (q (w 0xe441f432d850a 0xc942a3403980fa 0x128615c82bb0d92 0x1aec32985970ad9) (w 0x1b3447f85d905ae 0x165c76c42d78d4e 0xde43b244c98ca6 0x11c425686cd0842))))) (q (q (q (q (w 0x151c15984c88a8f 0x10c210877905ae 0x124425686cd06f2 0x250449384f509ca) (w 0x1f423886a7059a 0xd4656483508993 0x265c0cd80f9113d 0x2e4a2a3c289054a)) (q (w 0x1fb43f785d70fb6 0x151c1738b210d82 0x1a9c288816d1afa 0x208c6f38d628a8f) (w 0x17660b682a50342 0x39d46d3856d14b9 0x1fdc2eb85df1bd6 0x1b0411287ed14ae))) (q (q (w 0x176417385a71642 0x3c743bc816d08e2 0x11c28b85150d4e 0x1f4288854706a2) (w 0xa944ac87da86a3 0xd4603e83510312 0x3dc4b545478186 0x35c06e801f00c6)) (q (w 0x1f42888b0706a2 0x26640f343518a8e 0xe22a3c1a3103a 0x18c6c3435186a2) (w 0x144441b88968adb 0x3dc4e845d980fa 0x176406b80dd0f3a 0xe41a8889702de)))) (q (q (q (w 0xe21a8c07d0a22 0x1f428889d715da 0x99419745d986a2 0x1f7a35dcde506ea) (w 0x17640618737960e 0xccc0b4435186a2 0x249c073811a82d3 0x13222ecc35102da)) (q (w 0x13261a885d90186 0x5bc44b8ac30db5 0x1c6c26483510072 0x65a01cc3510072) (w 0x1444424819782de 0x5bc4ce435180fa 0x176607b84d88993 0xd4406b80dd0f1e))) (q (q (w 0x1f4288884902de 0x1d243ba83ac86a3 0x8c4022871b8376 0x12c473882bd0b36) (w 0x1f418f851708e2 0xe46c787dc857b 0x8c438d476580fa 0x1b4c59984210b36)) (q (w 0x11c42568043063e 0x1e3a2cdc07d124e 0x65c06b80dd0992 0x1d94424859b107a) (w 0x1ed20cbc03906a2 0xa1a084c1030212 0x297c2bb8653015e 0x94245876b1872))))))) (q (q (q (q (q (q (w 0x3c7423887790d4e 0x144467840af8d4e 0x600080d2850f 0x2bc24684f7050d) (w 0x145c28a819708e2 0x34e03e8039008e 0x14440698b0719e1 0x7a069c19700fa)) (q (w 0x2c1c60587e1133a 0xd4645987b4850f 0x30c06b80dd050d 0x34e03e851101a6) (w 0x65a143cc0b05bd 0xe415e80e71baa 0x15a46bc44c981a6 0x26242c581e311e2))) (q (q (w 0x2544477867d0346 0xe341c4835100c6 0x12441fd83dd0e2a 0x30c06b80dd1282) (w 0x39c25580eb0992 0x34c18f82bd13ee 0x144428a8517008e 0x65c03e803908e2)) (q (w 0x1cac48c8c7e81a7 0x1a9c16680ed0642 0x12b4021837b1892 0x2b403e892708e2) (w 0x108449384710922 0x1f423884ad12ee 0x31fa076c03901a6 0x173a0cbc0ad0916)))) (q (q (q (w 0x3b642cb86530166 0x10840cb894109ca 0xb344bb8f1d0642 0x10c1bd8c490d4e) (w 0xe44938471095a 0x3b406980b380fa 0x34e01c80d30b36 0x3b606180f91ba9)) (q (w 0x216441d84710922 0x2bc39b419781a6 0x145428b819710ba 0x2be069807d0072) (w 0x2be05780b3032d 0x137423286fd0ac1 0xb7c06189411802 0xaf443280e702de))) (q (q (w 0x2bc2cd85090a22 0xe41a780d31076 0x1f4363869708e2 0x33c60581168073) (w 0x30ac1aa40af8186 0x34e5cb87ec8167 0x144451b8c730071 0x2e5c3f0419780fa)) (q (w 0x65e0cb84710072 0xa8410380270f9d 0x18a215ec2f90d82 0x2e5c3ee43518bf6) (w 0x65c01c84710993 0x15a668b848e832f 0x123406480d10d61 0xaf419345778922))))) (q (q (q (q (w 0x1de439f875d05ae 0x122c27289190ea2 0x15dc11a86a71e3a 0x12b402189770842) (w 0x3a1215ec4710926 0x38cc47f80c901a2 0x8d415e8a1b091e 0x249c25689770086)) (q (w 0x11c435382cd0926 0x65e0cb803900fa 0xaf674e81b103bd 0x1dd432985990759) (w 0xaec15c87490d92 0xb5e28b84ab0942 0x9f43538ea91c59 0x3a52210c2b1000a))) (q (q (w 0x124414e83fb004e 0x1d3c19288e68943 0x9c10187150e16 0x2bc250420391fe) (w 0x12c407380e900ee 0x144428a851705ae 0x142388e0904fa 0x65c01c807d0562)) (q (w 0xa6c1fd8202815f 0x1413e8491053a 0x7fc04c42038562 0x2d4c14c41ff8412) (w 0x153c3a7816703fe 0x106421383250646 0x9f427484df11ce 0x1ce44b082b1000a)))) (q (q (q (w 0x1c1438c805d050e 0x33c068821d0e16 0x39c07482030186 0x2bc4b0859b124e) (w 0xac400284711c12 0x2be0cb803900fa 0xb5c25880e7050d 0x30c03e827d0a22)) (q (w 0x2bc2478e09019e 0x7fe01c819708e2 0x1f62104c0c3050d 0x38e41c883dd0ad6) (w 0x8242a4841907ea 0x7fc4b0892701ce 0x34410e876f0eee 0x2bc246848f019e))) (q (q (w 0x142388e0904fa 0x65c01c807d0562 0x12c40748420815f 0x11c4704827d05ae) (w 0x1f428b8039032e 0x123c10e874283ff 0xac4002847103fe 0x7fe0cb803900fa)) (q (w 0x11c47048d170405 0x7fc49380e912c2 0x2bc0cb803900fa 0xe423880af0ad2) (w 0x1afc27b87f28073 0xe601c85cb0b8a 0x16b203ec0f91b15 0x1ba435140af964e)))))) (q (q (q (q (q (w 0x16243c0803c832f 0x80e1ce81a503ff 0xc22104c15d15d9 0xb5e11a82878416) (w 0x1a7c344865d13a9 0xfd632e869e8723 0x108601c8b070ff1 0x109e0cd8e3f1dfd)) (q (w 0x124601c8d6d0ff1 0x1eaa210c0ed0841 0x390421044a189d6 0x219a076c0ed0e6e) (w 0x1d46d444218bae 0x3c407b88c68957 0x1fe427b86be89bf 0x256c52b891b0bae))) (q (q (w 0x38ec47c84911146 0xe4353883501ce 0x15a630485ac89d3 0x228c0b68b5b05bd) (w 0xe423884e90922 0x13a612f81e68923 0x15de0b78d0f09bd 0x1b122cbc8b30072)) (q (w 0x13dc657459985fe 0xe245408a448b37 0x58c27b84710b36 0x1fe42cb88f900ee) (w 0xe342cd45cf8072 0x1b142f08eb10e16 0x58c55f82ff09ee 0x143fc859711f2)))) (q (q (q (w 0x222c2e780eb01d2 0x2222cdc0ed0072 0x27c053845d19de 0xdac2d3830d011e) (w 0x5843ea8c3704de 0xcf43fc883502ba 0x9c430686e0813f 0x23c2d345cf8dde)) (q (w 0x1f54137836b014e 0x182641a843d088e 0x246c0b680770aa2 0x27c2a585090b9e) (w 0x23e43fc84f7106a 0x166c451833d0072 0xe4248891f0b2e 0x12462bb88b2813f))) (q (q (w 0x3741518dc9118d 0x30fa2bbc11701ae 0xb7c2bb80d701ba 0x165e29a88b08aef) (w 0x1ac121823d03b9 0x15b41a588c70dca 0x173e10f85868b37 0xaac5b2828b0622)) (q (w 0x231a306c1a30cfa 0x1ac62b6811700d6 0x2d6c0d1860d0549 0x27c4818471069e) (w 0x18246e9460d8072 0x246c26f850900d6 0x5b40bf82df0b36 0x19ac19d88f9106a))))) (q (q (q (q (w 0x137c06e8b770cca 0xcf41b585a70aee 0x23e471d891f02da 0x26640d185b30922) (w 0x27c4818835103a 0xcee01c860d1146 0x37446380630a8d 0x39c0b685b30d62)) (q (w 0x20d430688a30676 0x27e01c809f1206 0xcee03b89b90671 0x152a248c3b9181d) (w 0x3dc4a8457782ba 0x2a8454e459b80c6 0x1836031879e8c13 0x74a358c3a3079d))) (q (q (w 0xaac11c8c0f00b2 0x199403b8e4b03c6 0x1b2633c869f0d0a 0x32e41ef842b0d61) (w 0x23c45268e908d63 0xf3c1c485830ad6 0x11c40b787010c72 0x1c6e1b486850d06)) (q (w 0x1fbc44c8d6d1209 0x47c1b486830e36 0xf0402c805703ca 0x68465c83a50d62) (w 0x1a8c51286c90322 0x1a7c03b86610d0a 0x19e407684a50912 0x57c3e6409f813e)))) (q (q (q (w 0xd46615835081db 0x1d6a364c04506c1 0x8940fd471b8322 0x11c458987ec8e57) (w 0x226c375890e8e6f 0x161c1ca8d608e87 0x17dc0da859e8ebb 0x1dae2ee8ee48ecb)) (q (w 0x1f9a3b7c0c31cb9 0x35b43ef478181e2 0x65c6fe887310b6 0x39c2bb811e8f83) (w 0x1f3e27585111c76 0x4402c8ba103c9 0xf3c1e5842b0782 0x11c4252848d0712))) (q (q (w 0x1f6e21e86268fb3 0x17c42468389079e 0x219c2eb87d9143a 0x1b9c43784eb08e2) (w 0xe443886a310e6 0x1a0c34f86590cea 0x1f0443287cf10e6 0x27c01c887100ee)) (q (w 0x1f0612b862c813f 0x21a23e7c4670f7e 0x15c0a947d99b4e 0x1f9611886ce82a7) (w 0x201e2f383950b11 0x2ca2cbc53d0b2d 0x2c143fc40b38642 0x1fe2411c91f0d4e)))))))) (q (q (q (q (q (q (w 0xe404f8471172e 0x30d4245829a906f 0x9f42eb82f91a26 0xbe454f8cf4916f) (w 0x2d0458287f691cf 0xa024a0c09f05f2 0x27c23889410d4e 0xf024a0c6f30dd2)) (q (w 0x25661e583cf0856 0x20da4adc5f10b5d 0x2c143f749419282 0x1ba448286a7013e) (w 0x16224a0c8371282 0x6941ce81e70c6e 0x924372499780de 0xe742c449b982b2))) (q (q (w 0x2b9c3fc49d5834a 0x295e445827d148b 0x2f9a52ecd6d0fc1 0x332c52e4aa1804e) (w 0x1fea52ec0e7013e 0x2974446827d15ce 0x297604f8675134a 0x2ed2561c3451659)) (q (w 0x29744594b0785f2 0x22ce41b86e91282 0x250632a86610b15 0x1e7a52ec1a5073a) (w 0x30d2596c0f701e2 0xbe470e82990afa 0x222c5a9c27d09d6 0x324a5d0c0f91727)))) (q (q (q (w 0x1b643398e8f090e 0x231c14882c90daa 0x39f40f38571033a 0x3413480770682) (w 0x112a1a0c8350d1e 0x107c364444b82ca 0x11c425889270576 0x258471c85488d93)) (q (w 0xd045c946d59d62 0x122434089031742 0xd3c38186ff052a 0xe445988f9013e) (w 0x1a064cb84de8683 0x34134819f1c95 0x1a0452b8039106a 0xe438186ff0682))) (q (q (w 0x36459834f013e 0xd0643f8ccb11f5 0x20244828b531119 0x1b9c07c834105f2) (w 0x23da1a0c0e7013e 0x1a0643f88ef116e 0x222413e8ae70fed 0x27c2758d19013e)) (q (w 0x9f457387ee916f 0x22de04f88b71102 0x22cc1a080f90d02 0x302a1a0c09f001a) (w 0x23ec03b811f1ada 0xa7c6a286028d03 0x2b3c061833f15a2 0x20e403b869f023a))))) (q (q (q (q (w 0x1a2434084eb1012 0x1b0219fc09f05f2 0x1a9c32982990af2 0x21fc47788fb04fa) (w 0x2b4a2bcc2f908e2 0x1dc08e86038186 0x1a06275809f05f2 0x27c380833f0af2)) (q (w 0xd0400688b3069e 0xfd61fa896e867f 0x302c4e845798d06 0x21fc4cbc27d15ce) (w 0x1b9c2bc88b7013e 0x344598341067e 0xd0600689cf067f 0x23ec2bcc683168d))) (q (q (w 0x3404f80e71996 0xd04459887f067e 0x295e341869e916f 0x21fc45b8997013d) (w 0x74a45bc3411166 0x78c27486331a96 0x1e7c03581a503ce 0xd3c38080f701e2)) (q (w 0x265e11c81d289d3 0x13a25a9c1e703c6 0xcfc33a88b314ae 0xbe44048341001a) (w 0xaea006c09f116e 0x34340433f8366 0x15bc3ac400d916e 0x228c37888228683)))) (q (q (q (w 0x13a6006809f0072 0x1a0627a84e51355 0x1d663538b050fc5 0x13a437b86e9114a) (w 0x1fb2274c00d013e 0x23ec3538823960a 0x13a447c88970dd6 0x13a6006809f0072)) (q (w 0x1d6a459c3050ff1 0x175c27586c5052e 0x27c2758471091e 0xe740c38a3e916f) (w 0x246c45b890313aa 0x1bbc26f803900ee 0x228c0738e3b123e 0x61e01c84e9001a))) (q (q (w 0x22de15d822d1835 0x5b416f88b30c05 0x13a40c384eb1146 0x61e01c800d013e) (w 0x27a2f2c7a70bc9 0x36274800d15e6 0x19d40d2834116a5 0x180e567869e8683)) (q (w 0x61c00686890721 0x333c607439181f2 0x1e7c035834115da 0x14440b680f701e2) (w 0x249c07384710912 0x1bac37a839101ce 0x61e2748187001a 0x360c384050019)))))) (q (q (q (q (q (w 0x29020c3ce310fed 0xd06232833913f6 0x15221c8c4531161 0x117c2b344058892) (w 0x13a61a48bac8893 0x1c2c3bb8eb10809 0x3435144058e2a 0x6f46a4400d906e)) (q (w 0x195c5a889151562 0x9f44f347a78cba 0xea41d38e94906f 0x279e0db8e848753) (w 0x24d24adc3a512b5 0xd8e6d8828f06c6 0x7ea4fdc1651781 0x2fb212ec26704ba))) (q (q (w 0xcbc31742678632 0x18be6e187ec865f 0x1e7252bc9a510e9 0x7ca567c0f101ee) (w 0x39c29f41f381d6 0x1945fa4af3895e 0x343c567811f0236 0x2c1612182c4959f)) (q (w 0x152a5c9c6070b5d 0x1dc4c14ba182c2 0xe740d5858a9783 0x2f9e02a85b08357) (w 0x2fb64ef899903c9 0x2fd647b85bd11dd 0x16b24efc07713bd 0x6946d64c018c22)))) (q (q (q (w 0x2a6c5f64c19873a 0x277c3ff4bed80ee 0x2be05785b093bf 0x23f260dc5b91099) (w 0x2e4a61bc9010b76 0x2a6c6004b938762 0x1232600c68b03f6 0x19c2484c3f88e2)) (q (w 0x2a463038a908923 0x1cea4adc1b312b5 0x3e408f43438686 0x31ce3bc8f128e77) (w 0x17c42f98d4b1105 0x329e13f89aa98ff 0x357a595c5f51655 0x2bd61a480f915ea))) (q (q (w 0x31320ecc23903b1 0xa2475b4c4d8d22 0x2c763788b1c995f 0x4f2667c1791b49) (w 0x19d434e413d80e2 0x6ae33e81aa8d3b 0x2d321bcc3790ed1 0x1a4465647698d1e)) (q (w 0x32b634a8edc969b 0xd82677c0471d5d 0x1bbc005436186f6 0x80e03782028017) (w 0x14724b4c9691469 0xdec76c451d8a52 0x26b633289ac946b 0x1aea418c0171061))))) (q (q (w 0x17143b546bb82da 0xdee1bd83a88ed7 0xcb21d4c5c71655 0x11c364432d800e) (w 0x2cae1828eb48d93 0x20c24d6c18d1359 0x5b4120483187d2 0x2fc62de8bf08483)) (w 0x2122678c16f19fd 0xd039756 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182836931262867980295),(2,1491011),(4,32040223829836485148057604),(5,9408924951217222000800),(6,761166618121920597),(7,212945636320753039272520499204),(9,127008694263955),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(20,62871669684270893737582734),(23,13221675141),(25,98967322140813),(28,66527433515093),(35,67),(38,11208491143),(48,132504439890055),(60,27808430067862573416587269),(62,15100993684),(63,508942495712141344),(77,135254628819094),(79,6235476935654773530676),(82,436900846606229533),(87,76775866424604137023193254),(89,572024227247915055),(91,8523710524),(95,81919455436868),(105,1008859098794049589),(118,8264789916149140955165),(132,1008906931979452512),(145,1040432131183288470),(151,436895897461628957),(158,1085491216597000332),(160,7674638251220450508936),(166,1121523314164293729),(168,118211795378312),(169,999908529421893767),(180,869299743725289634),(184,7121298999747663904913),(191,9408924951217087725728),(192,1040440377856123049),(193,1108020214481346726),(194,96768634462341),(195,1080933737074270261),(203,17114800353),(204,1315106069726666756),(212,1062975419295572101),(213,125909249466501),(214,810742502202318980),(215,8412674664949647474820),(216,1026919682631049348),(220,32038674285319895036256262),(221,1324114368627269638),(223,5192928280801093412942544173867072),(230,819750800968704134),(231,8486470664935945076903),(232,77380661380303427321790624),(233,1035927981531652230),(234,97311141568544),(236,126455716831369),(237,1008923427472842921),(240,127006747459719),(244,9003042556543770403012),(246,1806001728584532012),(249,463918595878346759),(251,119989023840511190087385094),(252,106114214707348),(253,102266259734690),(255,72543998668459206308331653),(257,1080989815992909957),(258,454899300049502253),(260,11342610465),(262,5192928283521803777459652774052014),(270,123615875171906914477318165),(279,30239925592079),(281,120960574922900),(288,999905232430735528),(290,13960265897),(292,131957436235919),(295,1324114369768120326),(300,9076653868809680478247),(302,837766848812695697),(304,1099004217925476562),(305,9408924972108614082722),(307,14905446628856175190060),(309,554003234286264358),(314,9371815281487770419216),(315,549501283724959829),(320,1143983580289581109),(322,47832447107091),(323,269902967459890680502558244892),(338,103366241058964),(343,92918800089221),(350,8412526042313049579686),(351,1107989974488637606),(354,104465886920854),(358,8523595838),(362,119860593524904),(363,2251617368972795316747496375877660),(367,92919471194260),(369,130857387614374),(388,262462633392378466706752110620),(391,12886450356),(394,1121523314164293758),(405,14757962747159199006766),(406,1324114371378864147),(407,77378373736312819101745312),(408,1085493417432424617),(412,132506252263593),(413,1085491216597155975),(415,91812912316438),(416,1153054010858872992),(417,140200551743650),(418,105015642783906),(422,9371756706652786171986),(424,4686022496006420889647),(425,2398355981899418304541),(431,90713736257586),(432,3763487110841554223108),(433,77077544251979209758785698),(434,117108726890629),(443,15369674899),(444,3689691126247949647876),(445,262474421489161483201370275844),(447,216060880781411),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459212463857246212),(456,74962293160180313788874872),(465,1026937276964839556),(468,279808000370424893023302664236),(469,508960089911697440),(470,1468229558850871302),(473,936862535100989575),(478,46732935602205),(480,1035945575865442438),(489,125908377288852),(491,1108007568822427798),(492,1513271053555212304),(494,15053020595190753755202),(496,923326993851793540),(498,69825297244231),(499,932334193106534532),(501,88517196365909),(502,986377388634980484),(503,69824827506767),(504,119860593524899),(506,1148554810687414422),(507,549501284328996941),(514,144296673199045705004453083140682797858820),(518,125359158239381),(528,1026919678671167540),(529,3136266277794537988117),(531,9113506819064171118728),(532,38387453479846891496267846),(537,1108003719927685270),(539,569517103277352646072343863432),(541,50581092057133),(548,9445818456959310471328),(549,831929559901757939104627564577),(573,2150158273189152981948456065581074),(584,8523422699328428482695),(585,5704802357),(589,120960574849172),(592,572010484829167648),(593,34088551882774),(596,1153045214430617760),(597,132502493905041),(602,69521167678161807717236870),(604,122060220711062),(607,17114521735),(612,92364681658421),(618,118208238616712),(619,1098998719897100436),(620,10738647175),(623,136349576364152),(628,140204444147890),(640,15034196180),(643,981897982156128310),(653,2028404388097684947838993942331398),(654,127008694263970),(671,55313890842610679671480414),(675,8449478080004202184840),(692,9076883578784056729766),(694,92919471177863),(696,15436906723),(699,88517196365916),(700,17114800357),(703,1098995419684708530),(708,129757741613220),(710,6107603004),(711,247607957346947703477347958790),(715,1148554259388268664),(716,59379802447901),(717,15100878983),(723,869298644079460514),(727,130857387475110),(729,125906229469331),(737,468430992672546863),(742,67076987822125),(743,9003042556542427963556),(744,14462814842529937571886),(745,117108055801989),(748,1310855),(749,1040432131384615062),(754,277331515939669825596911108140),(758,131957301805228),(759,130307430383788),(768,13503521126143398363182),(769,1121531559897653398),(772,4169450606599498072132),(773,1153061708514320574),(774,9371707178055021658238),(777,1144046262788341966),(778,1080995317645164718),(779,1144046262788145326),(780,1144045712428351662),(786,34156176231221088620085280),(791,8264573726323791773716),(800,572024230267854903),(807,1040432130579153043),(808,92364681658388),(832,262471398990104467996261335084),(845,140204444623079),(846,140754200477925),(848,1108020211259728038),(849,2097401),(856,1026937277165666436),(860,139654822838458),(861,1153027620096778402),(862,609126650398519927660924878935),(868,252566065286988412263367589892),(874,539061437393782748522743209248337298997254),(877,6235436397760904618069),(880,1153061708313116862),(881,77378373745326065670439072),(898,1751936540138848260),(899,436895898602283028),(900,1769950938648330244),(901,1787965337157812228),(902,59379802611732),(903,1751958533056086060),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,959366236768223379),(909,6087934508263428333653),(910,6752319076777224814644),(911,423388948615282714),(912,3350797),(914,3252501),(915,3318037),(916,243207025671061508),(917,102266125434927),(918,6752310062980900307046),(919,1143996227424780340),(920,15503909074),(921,3318043),(922,3350811),(923,1008859098928291860),(925,12282232968),(927,3252517),(929,9482747976646218530880),(931,3252519),(933,1769972931565568044),(934,14352044320389790793794),(935,1783483730447679532),(936,14499618272979467206722),(937,1819512527466643500),(938,1842030525603495980),(939,454899300049461268),(940,864760953148276789),(941,4169432590551452655652),(942,73753330465096332945629348),(944,9408924972110560551080),(946,4169432591651031146543),(947,132506252263620),(948,77078245444448234050519202),(949,34156176199688194714189870),(950,3318085),(951,81920126541909),(953,3252551),(954,3318087),(956,14942340130748496445506),(957,14942268070955837972498),(958,14610298737421724516418),(959,224307217989731),(960,810730955048255540),(961,3318097),(962,16711983319),(964,1031427681043259561),(965,761196303795003421),(966,117110941851817),(967,92368775725188),(970,14905446628856040955950),(971,1026940575633997924),(972,954843394345042004),(973,77077913371533009093001388),(974,864771401797632064),(975,1143994578694602878),(976,1080944183911415920),(979,633902378175100719843279036585),(980,33853944789819434383802372),(981,572010485164728352),(982,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(986,1008886589873487968),(988,117110136438931),(989,657604719426961424),(992,4169450606598088564753),(994,1107986124788383891),(995,1040435979809554582),(999,4564059674163878467607950323621940),(1001,8523287566048020906046),(1004,8486312991665892606004),(1005,941314451910262888),(1010,572024227046481959),(1011,810728206269186100),(1018,1008875592206434356),(1022,1153054010859290784),(1024,1071983720276615343),(1026,869298093988085922),(1027,132506520756388),(1028,69825498619964),(1030,92919471177861),(1031,8486470663287281696936),(1032,7121168344774156394517),(1033,864791743903596608),(1034,15503909011),(1036,1121517267924459668),(1038,1031430430090764457),(1040,1121518367436087446),(1041,1008873393183432757),(1042,99515802632276),(1043,8032114009533835648090066039087132),(1044,140204444229813),(1045,1148550411231920335),(1046,179776997064803),(1047,544992186539229222),(1048,122059683528839),(1049,544996034964398118),(1051,4501446954583073415221),(1057,1031424932129833108),(1064,7248289851),(1071,132506655137927),(1078,1148524020133937302),(1083,8449559153044570308740),(1084,2150098844208105591415719610859524),(1091,9076838540037124972679),(1096,125908377272456),(1103,9076667379610442629270),(1108,1085493419378909320),(1110,9003038028203050582164),(1112,1117012568181407864),(1113,136347495407669),(1114,2150175606465101769137225524953132),(1115,2555846072693576652372803670343702),(1116,887309742778802308),(1117,132506252247176),(1118,1148518522441482390),(1119,292763116058705949),(1120,1148524020133838998),(1121,1040455772025577638),(1123,1116972980930379896),(1125,1040455772025577641),(1131,7181320242),(1139,59377990410260),(1146,11342610455),(1151,69825297096763),(1156,1148550411634647238),(1160,262474119626695511910847709250),(1162,9445881521098123124919),(1164,14610298739071461736514),(1168,463924093772251215),(1169,8855473083358559150134),(1170,1116958682648125493),(1171,51682885672982),(1172,59379802611780),(1173,69825297276990),(1174,9408852908468268966048),(1175,1148536116574019782),(1176,423386199232012307),(1177,1108016365720461478),(1178,130857387319462),(1179,572024230469492798),(1180,1153061708313116883),(1181,32040297805993102333558828),(1182,1013432525396541492),(1183,423386197419933718),(1184,135805055565988),(1185,1148539965200285846),(1186,17114521810),(1187,116558367064148),(1188,123709488226454),(1189,1112492474335928453),(1190,117112082702469),(1191,3959857188),(1192,15100723336),(1193,12953239688),(1194,495453140528439366),(1195,810730405426102324),(1196,1035945575193837702),(1197,127001042673703),(1198,12950091770787864870978),(1199,596755107654527193536763691024),(1200,51682885673030),(1201,9408852909568585900192),(1202,140202833838273),(1203,6641503475754548756532),(1204,9076897063191639670932),(1205,82472499675200),(1206,140200014823574),(1207,140200014921878),(1208,8338793068526037368886),(1209,1108012517094514854),(1210,127008023134358),(1211,8523726942),(1212,135255031472338),(1213,572017632124526614),(1214,968383332164452484),(1215,1098999269653364941),(1216,47834460618772),(1217,869294245496037512),(1218,8523726910),(1219,59380138156092),(1220,1040424433662099591),(1221,572024229194113079),(1222,69825297129527),(1223,90719708946482),(1224,8412724170455587283040),(1225,82472499413020),(1226,81919253839900),(1227,1035927981732978822),(1228,869296994543542434),(1229,30240126828564),(1230,12282232967),(1231,136905774579798),(1232,117109263867956),(1233,92368976642100),(1234,16712106167),(1235,1116974629257904180),(1236,1080945831702069300),(1237,262470492037476332793191841836),(1238,77077913330979720920457388),(1239,968374537145360519),(1240,1107986125593690175),(1241,140754602696880),(1242,9408961006405741690977),(1243,1148522370866495638),(1244,5172633493308612027649046307143830),(1245,15100993672),(1246,104465886945415),(1247,11274821693),(1248,12148015251),(1249,572019281996005438),(1250,1098981675453816980),(1251,1040456870329131143),(1252,752170961121763381),(1253,13758939272),(1254,105015844151461),(1255,16711983287),(1256,11342708886),(1257,1148522920622260386),(1258,129757741392005),(1259,810736450055700532),(1260,954851638131720256),(1261,963858837386477632),(1262,1085473624411111560),(1263,163),(1264,125909182636167),(1265,9408852891972372971662),(1266,123709488152726),(1267,17614360195764928077432756408097587204),(1268,69825498669118),(1269,116010759012502),(1270,118209782218888),(1271,468430992873914404),(1272,46733808001044),(1273,140204444647617),(1274,1013427027905642644),(1275,47832917008403),(1276,9445818464105330745541),(1277,508960088569397265),(1278,8449491551215497478197),(1279,9445818439365110866080),(1280,10134519894),(1281,1098981675319574661),(1282,1085473624411127944),(1283,67076719288349),(1284,62129185718332),(1285,16712122581),(1286,16711999701),(1287,87970997764241),(1288,1121531560031060032),(1289,3579091739247529664529),(1290,10738647185),(1291,14832058428),(1292,67623992074276),(1293,8523579452),(1294,1121527164602957921),(1295,16712122549),(1296,9482747966750613733440),(1297,81919790981202),(1298,77682671420237203461447816),(1299,1099008066954502340),(1300,12953239700),(1301,125909249728676),(1302,74357940935341590908985522),(1303,29140413874205),(1304,16712106215),(1305,2271904730338006202848682145497134),(1306,32040297760945562395926534),(1307,15100993705),(1308,67076719550524),(1309,144296838723723621971026709771024144056324),(1310,9003092097790079762628),(1311,1080994216388403336),(1312,132506252247209),(1313,32989040255012),(1314,1116958683990237234),(1315,508963939275997220),(1316,12684574828),(1317,1121496924677243028),(1318,572010484829143110),(1319,17614238573116594006839822205619388460),(1320,34088551882790),(1321,9445818464106672947404),(1322,72846082535909922618753184),(1323,1121530460519268406),(1324,633902377990552182424973082774),(1325,75566866777478066511241399),(1326,135805055344773),(1327,8523710556),(1328,571992890495377446),(1329,122601385640006),(1330,436895898602479645),(1331,572019281996062768),(1332,9408663734191759048854),(1333,1080989267109191734),(1334,77380144857956366622785709),(1335,1153054011731607725),(1336,119989097627488584571437060),(1337,140754200477909),(1338,1148541615004549255),(1339,1148555905367113890),(1340,35737685065760),(1341,67077793128493),(1342,4686022496003333521457),(1343,752161617823416390),(1344,114905475416096),(1345,67077793030189),(1346,572010484694786101),(1347,59380138156052),(1348,9002875904114224939156),(1349,1040437078246555702),(1350,125908847075538),(1351,12684574812),(1352,1108018014988288207),(1353,67076383940677),(1354,9445818464106740195533),(1355,81919790981188),(1356,1098981675453816996),(1357,1040433780048076967),(1358,67077793423452),(1359,67623992074260),(1360,3136216737647807332357),(1361,8892267485169968095374),(1362,6174695484),(1363,50583239688252),(1364,436895897662758932),(1365,1098977826827509908),(1366,77078097884006443927306402),(1367,436900846605959197),(1368,9445881518350417797303),(1369,572010484829167686),(1370,13289160873),(1371,69826572492892),(1372,122602056810528),(1373,1013430876867526816),(1374,100059920703542),(1375,53332622876704),(1376,1148553160883396798),(1377,9187302802008508219542),(1378,30240126844950),(1379,1098995421160382485),(1380,100061799948342),(1381,1031448573777313925),(1382,50581561843748),(1383,105565264281664),(1384,6174507059),(1385,50581561843732),(1386,125355600781421),(1387,11275083869),(1388,1107989974219931699),(1389,311992929939422362203423604802),(1390,1144031964371361887),(1391,1148553160883421371),(1392,963823652343128097),(1393,436896998315434013),(1394,1143983580289343509),(1395,46732801359901),(1396,1108003719927357575),(1397,963817604961968178),(1398,11342708884),(1399,79171347292193),(1400,810701263603138593),(1401,453124441942654536740139360338),(1402,77078245453459833969107104),(1403,4169256928723025002513),(1404,105557411733557),(1405,67626274054214),(1406,12080128061),(1407,135252682399922),(1408,123151745523797),(1409,67075914039325),(1410,1076464776828543126),(1411,35737819324436),(1412,47834460495901),(1413,1153054011731583152),(1414,495453140528291910),(1415,4058752127208035762198),(1416,572024230469492830),(1417,46734747344916),(1418,53331481591825),(1419,127008694296791),(1420,118210789040275),(1421,8043748802220791185540),(1422,1148555360443572417),(1423,495453140528439334),(1424,69824693108765),(1425,123709689569415),(1426,815232903663026213),(1427,1144046262788087982),(1428,314470321470415540720478142508),(1429,5704687645),(1430,139648111247486),(1431,572019281996062758),(1432,633902378359595187678180262094),(1433,572008833883758630),(1434,1098977826827403397),(1435,1031427681311695017),(1436,38387564232378275183771710),(1437,1153045214430601376),(1438,1153045214095081632),(1439,9445818456958974943392),(1440,67077793423420),(1441,9076870067985174544455),(1442,10738647173),(1443,16712122597),(1444,16711999717),(1445,9445602264932722991264),(1446,8523395679381877997718),(1447,1040435979809603759),(1448,1148524020133937318),(1449,8486322021958314688646),(1450,16711868629),(1451,8855473099851636269140),(1452,1035945576267300947),(1453,1116974629257912402),(1454,1108012517093875847),(1455,117112082825397),(1456,124807187701924),(1457,1148544913941799047),(1458,124806717800596),(1459,572019281996062790),(1460,1013430327111630998),(1461,1148541614467629206),(1462,4021845122213212553269),(1463,32040223973969267557703684),(1464,62870636617056572025143429),(1465,1153054011597529264),(1466,59379332644893),(1467,1031423832416747653),(1468,32040223973969267557703701),(1469,1040435979809628310),(1470,127007552766087),(1471,1148541614467727510),(1472,28412966863737468869582852),(1473,468429893160902701),(1474,999899734335553686),(1475,9445602261084432236694),(1476,6778691661),(1477,1148524020133961878),(1478,633902378211985178799935684770),(1479,118211594346631),(1480,132506252263560),(1481,132506654990502),(1482,633902378396380561943999946914),(1483,46734747541533),(1484,12685050031),(1485,1108016365720871110),(1486,9002970490149545255045),(1487,106115154362518),(1488,436900847075696657),(1489,633902378211998707192077582498),(1490,126450682830909),(1491,77380661402821421431185430),(1492,17114259637),(1493,16712081633),(1494,136901949841586),(1495,6715051738727738425397),(1496,9408924975959790854352),(1497,1148555906575147156),(1498,32989040254996),(1499,1148550411433287887),(1500,869299194304921649),(1501,65894058146388948185825332),(1502,117109263868038),(1503,8855473082259450224692),(1504,106115020202153),(1505,824247802385203332),(1506,35738288914461),(1507,8855464075059792781364),(1508,9372026978707803414633),(1509,8855464076159304409142),(1510,8855464092651978825812),(1511,1080990362527146085),(1512,63777589254200074196631684),(1513,8117526758669507674244),(1514,8855247858845023215668),(1515,100616589467780),(1516,824257697989820468),(1517,119687567144360528807575596),(1518,1148541614467588258),(1519,936857587298787463),(1520,1747442840008957956),(1521,486445941139406884),(1522,56826191711672146827321412),(1523,9076838540037124710535),(1524,819701865049923605),(1525,490942942623146004),(1526,1040437629278322857),(1527,122060220784775),(1528,6678387953955746127964),(1529,572010485097168925),(1530,8855464099249048592480),(1531,1117015317564457080),(1532,544997684097597508),(1533,981897982156210240),(1534,69822679752751),(1535,1144034165945630846),(1536,77077544414110445611589794),(1537,9408924951217557602464),(1538,869298094457880736),(1539,631424987049895369756034728126),(1540,5704917069),(1541,10805313564),(1542,14899929223),(1543,1026937276561793160),(1544,125352446664771),(1545,53332018855968),(1546,876604),(1547,69826572492860),(1548,1099005318040723589),(1549,1035920281392980069),(1550,876636),(1551,15100723345),(1552,118211393142934),(1553,6174507067),(1554,6174498845),(1555,9408965508355497582782),(1556,1117010915222388856),(1557,69827176046639),(1558,10804756496),(1559,152464114477142015958780054190553332850734),(1560,127008492937426),(1561,30239858483222),(1562,59379802447925),(1563,8855473108647326589028),(1564,6174548027),(1565,468430992672219143),(1566,31435871794158843363450912),(1567,50583374045252),(1568,3837386691975785865248),(1569,9445881516150924902576),(1570,486445941273698372),(1571,8523702366),(1572,69825297129531),(1573,1144038015041675390),(1574,130857387729111),(1575,1148550411634622679),(1576,468430992873545735),(1577,92919739514929),(1578,67076987691053),(1579,69823350923296),(1580,4501496501875354517541),(1581,132506252025925),(1582,486445941139210300),(1583,108312969494662),(1584,98962288320564),(1585,968379483134885942),(1586,7932955736241568268438),(1587,127008023158934),(1588,21103644601263457654040081686669410348),(1589,9076766462650871070886),(1590,118207567093831),(1591,69826370871355),(1592,9003020034147855515796),(1593,2576128490155799620174094575067180),(1594,1148544910854865062),(1595,454892702778163205),(1596,2271899778577775274351287710793772),(1597,15053047628335000698926),(1598,132506520920197),(1599,616563357282479176532825481270),(1600,9408947495606859612326),(1601,12684615772),(1602,136347495702621),(1603,9408947493957323702462),(1604,50583642480708),(1605,9445818439364641104032),(1606,127008492937429),(1607,67103315764164038528655398),(1608,127008023117960),(1609,1117025213370474616),(1610,4685945928214611927122),(1611,75566940623003356736667826),(1612,67076719386653),(1613,122408425186410819356295234),(1614,119688342092277903713206338),(1615,125908847075476),(1616,1004420928095387712),(1617,140202162446517),(1618,100616656683143),(1619,2150158270771006118239079124811820),(1620,53332622442525),(1621,1130537659036631188),(1622,999917327058518166),(1623,125906363785349),(1624,1080983771162443888),(1625,118211795656837),(1626,114362967720069),(1627,7248511067),(1628,1026937276561686660),(1629,74357461319984127709347974),(1630,13960265861),(1631,1026937277233332422),(1632,9002970490152766840979),(1633,8523395679379461947524),(1634,116560313360519),(1635,140204444647665),(1636,13503584177088541343783),(1637,571992890495377430),(1638,1157565304919687264),(1639,123709958094993),(1640,1468220762757849127),(1641,2271899776764091374508365482336317),(1642,92365486563345),(1643,55531511849020),(1644,463904850171019311),(1645,463906499438460975),(1646,463901001544548359),(1647,12282282047),(1648,7674638256168252850309),(1649,292766964148076561),(1650,77380661164107554523840564),(1651,9076667379610442653865),(1652,15905554492),(1653,140202431144134),(1654,6174761020),(1655,1918587497101152796676),(1656,17181712591),(1657,1148554810150936802),(1658,67077457584181),(1659,140754200223925),(1660,16712081601),(1661,11275051093),(1662,1153045214564835488),(1663,140752589545632),(1664,69826572509278),(1665,136905372270688),(1666,140204444647649),(1667,1035950524204638342),(1668,1121513419298078868),(1669,2576140873485902440565880637571116),(1670,92368775749764),(1671,12148015237),(1672,11275526276),(1674,119859452272786),(1676,508962289404616757),(1677,1108007568553951415),(1678,1080989266169765993),(1679,99516540919941),(1680,17114800369),(1681,4169450606599229276177),(1682,950348591616041092),(1683,92369715363985),(1684,1187975),(1686,4868370109736605151514842136494226),(1687,118208238518407),(1688,10738630791),(1689,981897982156111924),(1690,107761266991175),(1691,1080956277666685031),(1692,1080990365681393769),(1693,959370086871089300),(1694,9003096601389706944685),(1695,67075914219597),(1696,136901480038575),(1697,1099008066954502308),(1698,1085469776657326242),(1699,1108003720128938134),(1702,9003096601389706879145),(1703,127008023118020),(1704,69824693051421),(1705,118209648001171),(1706,508966138433806372),(1707,53332421566496),(1708,50581897322528),(1709,1153054010859307168),(1710,123709353894021),(1711,1148555359906676919),(1714,35737685082148),(1715,15101255815),(1716,1098999269653364869),(1717,1121517267790217349),(1718,69824693149725),(1719,9445881516150320775343),(1720,6510256195),(1721,1108003718115508390),(1722,14462751783887676211216),(1725,1108001519562055830),(1727,549493036112338997),(1728,117110136520868),(1729,1121523313090568342),(1730,17114521813),(1732,117111948681414),(1734,436900847075991581),(1736,16711852215),(1737,35738289086512),(1738,140203236540623),(1739,1067478470241157318),(1740,752161617890566214),(1741,1153054010859307228),(1742,1144046262788145329),(1743,1013431976714674336),(1744,123708817047688),(1745,59380137951261),(1747,69826572509246),(1749,9445881521099398504670),(1751,130857387704535),(1752,1040435979809603750),(1753,47834460635158),(1754,32038674276312695781498884),(1755,571992890830938160),(1756,9445881516150522241214),(1757,1013430876397756576),(1758,62129320009764),(1759,1148548762367180998),(1760,140203907621072),(1761,292763116192899092),(1762,382841706011574301),(1763,382841706145816605),(1765,35738289135648),(1766,90720447922309),(1767,1148550411634393254),(1768,83018967064646),(1770,11342626964),(1772,30240126771220),(1773,8264965586775809491040),(1774,69825162911797),(1775,1085491220154384544),(1776,127008962683044),(1777,129757741752484),(1779,123155436830816),(1780,10067542161),(1781,2576128490155799620174094440783916),(1783,92918800089233),(1784,571992890830938144),(1785,1098995421161300116),(1786,35738289086496),(1787,127008023093384),(1788,1076417492459208774),(1789,16711868597),(1790,16711950529),(1792,1108007568553951367),(1793,1153061706366836926),(1794,1121518367436087431),(1795,13960249513),(1796,391858251249393671),(1797,15100813340),(1798,1121530463808921815),(1799,1076417492459233350),(1800,572010485164728400),(1801,572019281995767863),(1802,1099008066820260053),(1803,9445818464105330450577),(1804,572010484829003831),(1805,572019281996030039),(1806,53332018757692),(1807,12953395348),(1808,436884902144081949),(1809,215421516141055859897210675204),(1810,1148540514217754688),(1811,292766964349378577),(1813,815244452427899013),(1814,20272877106370138091793196425368715270),(1815,12752183462),(1816,69825498357789),(1817,67076383744045),(1818,1099002018432434381),(1819,391858251249369095),(1825,81919790997589),(1826,14832099388),(1827,959366238378991749),(1828,1107986125593845895),(1829,11812544676),(1830,100617059377302),(1832,8892344050210917433480),(1833,1098994319703179412),(1834,9408879915220948369577),(1835,125908511531156),(1836,1004372544080191591),(1837,67076383842349),(1838,53332153114644),(1839,136903493329060),(1840,69826371133527),(1843,17114800309),(1844,122060220457095),(1845,122060220211335),(1847,69826371084375),(1850,2576128491667288936085707345477676),(1851,1022438075987951764),(1854,100617126486151),(1855,136905573056566),(1856,30830043577577798159613956),(1857,8486529194685113376822),(1859,1747451633954234372),(1861,1071983720276615337),(1862,628946386445504106124769886382),(1863,1085498366040055973),(1865,1008926177124515936),(1867,53332622712861),(1868,122060220588179),(1870,96768366002309),(1871,999917325514866823),(1872,1108003718585311410),(1873,118211661512887),(1874,2150173130585465956269840052797468),(1875,1144013267573112852),(1877,4686022496006420889679),(1878,1040455773166313607),(1880,119687567288493311217205314),(1882,46733271146525),(1885,14765695109),(1886,7248502869),(1888,436895898468089885),(1891,53332018872340),(1896,117111143178419),(1899,10738622600),(1907,121501739794500),(1908,572024229798355023),(1909,1002768005627685544232784904196),(1910,11342708757),(1911,761196301982818357),(1913,1107989974220185766),(1914,15089936610131060293671),(1915,571992890495377456),(1916,135252212596902),(1918,14899929286),(1919,135802303979684),(1920,1035945575865442471),(1923,7248240693),(1924,1652879341253935148),(1925,62126769553453),(1926,108307734503444),(1927,32040297616812779986280454),(1929,14905541226988472623148),(1932,292768064666312721),(1934,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb2689c42b0b55 0x34a42364d178512 0x341668288569a57 0x17c416783170da5) (w 0xb3a6a4c5af0cde 0x5232fc65f0cd6 0xf1a6a5c459089a 0x1fc2206c121081a)) (q (w 0x745dd4d61819e 0x14ac5ddc52114ea 0x306e60d884a9ac7 0x2934599895b0da5) (w 0x11346dd4b338a22 0x198433782c89aef 0x35f618f883c9af3 0xe0a6c3c2db02ad))) (q (q (w 0x29b46004d8b8772 0x4b426d4a6d9a8a 0x24142dc890e9803 0x219c2dc88689a8b) (w 0x26464c888f09b1f 0xe940738d490b61 0x14443498a4d095e 0x352607c8d78949b)) (q (w 0x369613e8dc50fd9 0x1fba2c9c5930959 0x2f3c61b4da98b72 0x1fbc2de87f6979f) (w 0x21bc2dd8868986f 0x36ee6628dd49b5b 0x332a3c0c0f70f01 0x16ec3fb4dc981ce)))) (q (q (q (w 0xa840ca88789ba7 0xdc24d47578eae 0x6340c582ca90f3 0xa6c18b8ad89baf) (w 0x379617b8ad986ae 0xd5a6f6c09102b1 0x7b41954925924a 0x8ee11d81fa83db)) (q (w 0xcae29e85351a65 0x2b2a6ffc2f70ff5 0x1af2714c56f034a 0xc5c2f885af126a) (w 0x2934324892b0d9a 0x232a35ec6930a22 0x1d4a1c3c3870706 0x132a526c2eb05f6))) (q (q (w 0x132e28a84770d5a 0xbbe17783010ea5 0xc5c2da866f1b61 0x25ec49583a50be2) (w 0xc0634984af0966 0x24ac2f88b430959 0x119c1e745b58da6 0x256c4bd4b438732)) (q (w 0xa840fe835c92b7 0x24ac599497b85ea 0x114259492b8a22 0xe02599c0eb0576) (w 0xe7c1f88019003a 0x11dc25743a18742 0x1c1439180d49c73 0x11e44984e3b808e))))) (q (q (q (q (w 0x1ca423c84ae9263 0x95c3de44799c76 0x193e079864e8e53 0x38f606c80df0f69) (w 0x38fe203842f0031 0x2ed4720c2f70fd9 0x31ee3aa8c7a9c9f 0x31da731c2f70fd1)) (q (w 0x3e44b64c778196 0x1e8606c87a09ccb 0xb1a736c0771409 0x127c163c6630ce2) (w 0x39ce2908daa9ce3 0x157273cc17b0951 0x11642ae4e7b889a 0x3a2634188fa9d0b))) (q (q (w 0x1592748c3f10709 0xd0274ac4530a5a 0xc8c3a9434182f6 0x13c627885509d37) (w 0x3882014c0910051 0x58c3ee4ea9862e 0x3ace4988e3a9d5f 0x2e7a75bc073079d)) (q (w 0x19245794b9f81f2 0x3b442bf4af39622 0xd5c12a82668aff 0x110c278425586ba) (w 0x5c60f8817089e3 0x7c62fa83a712a9 0x180275ccc47122d 0x28d2300c6cd046a)))) (q (q (q (w 0x3afe25684af0086 0x5c619a81710f8d 0x114622e845105a9 0x1f1e28584e30a95) (w 0x2ed202dc1cb00b5 0x1f9a09bc137026a 0x37c3d04ec381be 0x3b1607c89528f43)) (q (w 0x2932764c1911c95 0x1fe3bc825500fe 0x22e624d88b90239 0x1f843db80f91bdd) (w 0x3b2e1cc8e068f6f 0x3c3a538c0e914e1 0x128c15d831d0632 0x1d2c2228d749d9b))) (q (q (w 0x13c403f4445985e 0x2b660618ad8985f 0x16723a4c7750e91 0xa6a253c64d094e) (w 0x362c1e54775994e 0x38a403b83770732 0x102c2038584994f 0x37840c48ca69aeb)) (q (w 0x24ae18f892a994f 0x362e44d85b91131 0x226a6e9cdd30fe1 0x28aa6f0c8a10b76) (w 0x2262515c189031e 0x1b3a767c8a10b7a 0x20fa768c3210bfe 0x5d43fe4ed382ea)))))) (q (q (q (q (q (w 0x1c445388cdc8ffb 0x3b5618c82670e9e 0x52306c0d90c19 0x168a76cc44f08b6) (w 0x3bca15acb0f056a 0x38ea587c1c50d26 0x35f442b4e3b815a 0x1abc19186d09afb)) (q (w 0x1d2c17482988d5f 0x6ec7408745032a 0x27dc15c80eb040a 0x18520cac27d14a2) (w 0x90c2d481bb886a 0x1b84334865f0982 0x25d232fc68f0dbe 0x149c25b4edb8202))) (q (q (w 0x213c0c08e549dbb 0x22144728917076a 0x176c4274181920e 0x33d444e4e55920e) (w 0x172c2e281811dbf 0x21ac0868e548303 0x60647288850302 0x1a8a2e9c06d0ba5)) (q (w 0xe9453f4e558dd6 0x17242e384b9195a 0x245c0c0853b0202 0x21aa0c0c8e5110a) (w 0x35ec25d4a7f9dbe 0x1b4e28486d29af7 0x3b7e1628cad062e 0x12da303c6071735)))) (q (q (q (w 0x4346bd4b9b8cb6 0x3b8665e83809af7 0x172c36783171d41 0x1692750c6950b8e) (w 0x7142608907074a 0x3a8416286710366 0xc5c34a85c9109e 0x14242e385cb0d9e)) (q (w 0x6043638eb9021a 0x3a3a0c0c8e5110a 0x7bc1ef845b0c32 0x17262ea8cf48b4b) (w 0x221629184fd0abd 0xb2a040c4030101 0x33141a28289084e 0x322a201c9bd0386))) (q (q (w 0x136c00e44278df2 0x4fc32b865b0f32 0x6742d286b10292 0x274434f80771b06) (w 0x140473e8e4b139e 0x2b0c34486c704d2 0x236209fc81701f2 0x233c0b1813f15ee)) (q (w 0x2184301813f85ee 0x209444987c90fd2 0x4744a9816b0806 0x1a2440b80770e76) (w 0x1a243014af781f2 0x4fa645c0f90c07 0x224c4a88c8b062e 0x1fa40b587c912a6))))) (q (q (q (q (w 0x474201882510c2 0x4fe40b80f90e76 0x1a2409f83f511b9 0x2eac57b413f81f2) (w 0x273c4688b2f11b2 0xb2c46e83170366 0x1e64148896f175a 0x234c09f806b00c6)) (q (w 0x4fe34480f91b06 0x16b42d580590399 0x8fe11f8b4a839b 0xfd632a86611479) (w 0x1a82201c68d1639 0x148448a46a18caa 0x2bde1d784b68e77 0x2bda5a5c5251cf5))) (q (q (w 0x149467e4af78a4a 0xe0458d8766975b 0x6400e80151962 0x32c633684b69917) (w 0x2e6a67ec0cf1769 0x1a3476e4b9b8caa 0x177c2eb858e9cf7 0xbf41768e749cfb)) (q (w 0x3a8657e835c9d1f 0x1eea76ec0730f7d 0x34c4039806d01e2 0x12623ddc1210236) (w 0x37ca1d0c3a109fe 0x11e2771c65d0ce2 0x4a418844799d66 0xf72094c0f10e2e)))) (q (q (q (w 0xe1425b431189c2 0xe444a4eb38706 0x4fe09f88449dcb 0x3bc635586a90ed5) (w 0x109a779c50912ed 0x17242c4442782ea 0xa8414d81910c96 0x101c74645c985f2)) (q (w 0x1ac1c34e8d87be 0x193c0e281e3194a 0x62c0c785b09df7 0x63e40d8691076a) (w 0x3c0e29b85311a65 0x20541e28ae91dc1 0x47a770c3b50d22 0x10047524f059402))) (q (q (w 0x25764ae85189e23 0x3c5624d84dd0d89 0x6260c4818d1b01 0x6361c4857d1e29) (w 0x3a0c4c1891005 0x360613e80c901a2 0x7da78ac41f1355 0x11d424741f78192)) (q (w 0x13fc59d44758192 0x3c5e552848e9677 0x3c6e37885270ac9 0x167278fc5d70c59) (w 0x32da668c59f19a2 0x5d459e4cb789c2 0x3c8e20485609e43 0x297a792c4fd0ac1))))))) (q (q (q (q (q (q (w 0x2a945894f278baa 0x29f46db4f2989ee 0x279253ec6a7063e 0xc7c3cf49e581f6) (w 0x3cae34a868d0f62 0xe0c500853b0981 0x277c34684a5070a 0xe0c07d84bc9e5b)) (q (w 0x1eca797c9df070a 0x142479786911386 0x12e2797cf2d0f3e 0x24dc32582b901ce) (w 0x1e7c79789df0706 0x1a443d887b31e5a 0x277c7978eb30d2a 0x3cac50084bc9e5b))) (q (q (w 0x277c1c283831e5a 0xe041e54f2b894a 0x90c30b4f2d8706 0x2ada797c5b10b56) (w 0x64c50c4f3189d6 0x1e9a541ca830606 0xe0455a47a78de2 0x2ad63c789df0706)) (q (w 0xbcc18383511355 0x39221a8c4f909ce 0x20c2724c65d0caa 0x3802418c52d02de) (w 0x147c7004f338a4a 0x258e0bd89629e6b 0x1acc35a8a6d1b7d 0x1bb46d586050cce)))) (q (q (q (w 0xf2622e83c894db 0x7a61e281e91479 0x1d543b583070d81 0x3cde06f849e9b7f) (w 0xa245c5805516a1 0x3aac1a88b409e73 0xd462eb86a714be 0x3cee06b80dd0f59)) (q (w 0x3cf607980fd0f59 0x1eb269dc0e11a75 0x27c279fc06300d6 0x30f24f8cdc5019e) (w 0x2ad261ec56b0b86 0x2c8c00e8f41802a 0xec465f4f4388b2 0xa7e568829e9e8b))) (q (q (w 0x25c1ae8a291149 0x223409c80f90102 0x1cd43908e09024e 0xfe475883dd0e16) (w 0x309446489170aa2 0x81c36186a90c92 0x31406586c5159a 0x13cc14a83051d4e)) (q (w 0x37bc42b40818a1e 0x1c2c704888d01f2 0x25e46489171d62 0x9d442b807103cd) (w 0x1b0c32480970bba 0x32c3628acd0322 0xa541828ea7018a 0x22940b087d709e6))))) (q (q (q (q (w 0xdec256808102c6 0x243c6f189050bc2 0x1b0c3548649122e 0x31436285d50322) (w 0xa5475380c30196 0xc1459588dd159a 0x38dc202408189e6 0x20e42f08efb111a)) (q (w 0x16440c888c9122e 0x241433d8d42812f 0x31442b8081012e 0x19240c885d50196) (w 0x2b343628ea70c96 0x2cac18286c311ba 0x3752040c29509e6 0x215c04bc1a1165a))) (q (q (w 0x181a093c8730e5e 0x5d467f41398776 0x101601d887884eb 0x181e1e9839910ed) (w 0x2cb408f860d0235 0x183406f8dcc8c1b 0x94c133460d82de 0x1cd61828a428e43)) (q (w 0x1cd441ccd911119 0x1cd648f81910ff6 0x21de082810b0f3d 0x49e46e8735024d) (w 0x1cd644f828f03f5 0x266c3cf8b8f1119 0x11f40c8872f06ee 0x237472b80370186)))) (q (q (q (w 0x16ac21c84b690f3 0x2f9c65d489f8d22 0x243c6a289ee9193 0x241423e819112ea) (w 0x21e401d88770712 0x39da43bc12711ba 0x1e7c4b984cd016a 0xb402481d717fe)) (q (w 0xf141e5844f08b6 0x1a4463383b5191a 0x33020ebcbc91a8a 0x83c0f24ad18cfe) (w 0x6cc3cf8ad10362 0x2b3417787fa95a3 0xe3c43984dd0eda 0x2b4401081a1080a))) (q (q (w 0x16844aa83fd0462 0x243c2b585830b02 0xf2c1d283b5076e 0x11f40c8891700ee) (w 0x215c43b81d7120a 0x8646e812710f2 0xd72093c4ff0891 0x230a0ebc20b0402)) (q (w 0x177c36242318ade 0x9f46b242ef860e 0xd5c11481ec871f 0x4a43cf440586ba) (w 0x1cbc0cd81a1138a 0x1b02094c8dd10e6 0x9fc32581ed03ae 0x64448b81291aca)))))) (q (q (q (q (q (w 0x26f41ae8229069e 0xbfc1ab8317111a 0x21cc39780968253 0x2bfa04bc191071e) (w 0x223409486550cba 0xbfc1ab8317012e 0x23ea04bc7fb10ae 0x215c3fd81630c1a)) (q (w 0x203204bc8dd012e 0x183446e4129806e 0x112645b82b884ff 0x76c43980810ff5) (w 0x84476827f11f6 0x215c04b88a511ba 0x20617f8e268043 0x157204bc51f07ad))) (q (q (w 0x1d9a13fc4530de6 0x2ba45a94583876a 0xe6c79b45a183c6 0xf3c22c8a3e8c1b) (w 0x37c23b6c39d13aa 0x1bb4621487785fe 0x13ac604855090f3 0x230e07a84bc916f)) (q (w 0x5251fc42d08d9 0x3d12568cb1b075e 0x16ac79783df085e 0x10b42048d328b57) (w 0x7bc0d84ae9899a 0x13cc4ca849c95ff 0x27d258dc48909ba 0x29241ba439f873e)))) (q (q (q (w 0x1a9c2eb8a670496 0x118422a8d3286eb 0x1bdc709885a88c3 0x1bcc43786e910e6) (w 0x2bb476b80e493eb 0x27d64fa86a281cb 0x21625f3c67112f1 0x27d633a89f5134a)) (q (w 0x27d64fa8b4910d1 0x1f9a660cafd182d 0x20ea67fc0ff01ea 0x330442d4d4380ee) (w 0x21bc37488730dee 0x27d443386a30de6 0x32743568b1093eb 0x1ab63b887730ea2))) (q (q (w 0x330c08581051d65 0x114c22f8d328217 0xebc1da8b308ee7 0xdd60ba8374993b) (w 0x261418b8a4906e1 0x191432185d50be2 0x119441d82710d4e 0x13c21880948c87)) (q (w 0x25dc284815702aa 0x96c137899905b6 0x13e401837306de 0xb9c7798e450ac5) (w 0x1f6418b836f009e 0x20ec321886f177e 0x9940d8404f82ea 0x175c7658866812b))))) (q (q (q (q (w 0x92c3158629087a 0x21646a48e148863 0x17542ef867b1bd6 0xb9c5a086c110ce) (w 0x21ac42e843106d6 0x5d418b886f0d4e 0x39bc3678d010a2e 0x21bc353886907ee)) (q (w 0x36b401c8861177e 0x37f4438804f0df2 0x13ac5d0404f9076 0x2ad406c88610fbe) (w 0x2d1408d8edd00ca 0x37c3c04431823e 0x16dc622464390c2 0x34ca524c5d70fb3))) (q (q (w 0x2e8626684ff0a56 0x1a7a660ce5510e1 0x35263428a1d0cb2 0x35ee28483351af5) (w 0x1a1c6e6ce6110c5 0x19d45a4869f177e 0x186c660887310e2 0xaf60f782bc9bdf)) (q (w 0x5341d88b271b3a 0x28346a486590b56 0x16dc43486851462 0x33044388def10ce) (w 0x21826f7c61b1076 0x1a9c518867704ee 0x334213bc86710e6 0x2d546e646ad8d5a)))) (q (q (q (w 0x186c5df8f3110c2 0x3304439886704ee 0x104424c427790e2 0x21841cc858507ea) (w 0x198c3438863013e 0x9dc33a869f0cc2 0x21c4435861b1bde 0x33e443742779076)) (q (w 0x219213bc87104ee 0x9de43882771bfa 0x3c6a660c5f112ed 0x37361a7886513ae) (w 0x37be3ef8afd1c4d 0xe8633d83a11a65 0x289a09cc6910271 0x3aec67f4a278bce))) (q (q (w 0x3a9e2998d329cef 0x1302759cf031285 0x346a779c10d0d2a 0x5842a84d1b8d2a) (w 0x3d1623487bf1e6f 0x249c012804319dd 0x1db40724043895a 0x119441d8bc700ee)) (q (w 0x34ca072c5010ab2 0x34ca2acc44d162e 0x102427e8cef889a 0x15bc51e4f4781ca) (w 0x28f65e383990cf6 0x13743ef84091e8a 0x3947a38865087a 0x3947a28dac81cb)))))))) (q (q (q (q (q (q (q (w 0x219426e843d0fbe 0x113428140e59e8e 0x10827a2c4091a66 0x17c4321862707a6) (w 0x1a2c19e86e502aa 0x216c2a4851110e6 0x1f7c2a8815d02c6 0x13f426884d310ca)) (q (w 0x32344318f4508fe 0x2ba426e843d0912 0x1564280442181ca 0x1084430803910c6) (w 0x108620480e510de 0x1bbc6d54f4588ca 0x2ba41da8efc9e8f 0x3d2e07d83d69e93))) (q (q (w 0x1f7c7a3816310b5 0x1444439850309a2 0x3d2443185510a92 0x102457484dd087a) (w 0x10867a288650842 0x20ec1768e6d10b5 0x178443781b31652 0x219c2eb882f12aa)) (q (w 0x297c2ea820b0b0a 0x21cc32a86611436 0x130c42e8eb307ae 0x2b441e184cf01f6) (w 0x2ba426e8803074a 0x108443480e50812 0x3a7a759cae91dfa 0x24e44974cc5998a)))) (q (q (q (w 0x34cc19e8e02925f 0x2184204855709fa 0x39475988630072 0x195424f4e9f90b6) (w 0x1e0432186e50736 0xcf40ab81550492 0x134426984cf02ba 0x3a7c43285030aa2)) (q (w 0x2ba426e843d10b6 0xe443084210812 0x186c0728eb310c6 0x10f45788550899f) (w 0x133c321c4dd09a3 0x37be12b8dee9d3f 0x219427e84610f7e 0x218c01c88611d3e))) (q (q (w 0x133e26780e51d66 0xdca3b9c4fd0ee5 0xcf437786e10c6a 0x1544321815d10b6) (w 0x133c437877310ca 0x218457484dd087a 0x39475988630072 0x18ac1288e74899f)) (q (w 0x30943df8b110bba 0x1f7c230886f177e 0x384443284fd0ee6 0x1a9c50d8a5f0416) (w 0xe443084cf10e6 0x10844348eb310c6 0x10f4435885d01ca 0x2bf436140e589ba))))) (q (q (q (q (w 0x21c2128c6a709ba 0x108643280e513ea 0x1186217842b125d 0x1082267c6871e95) (w 0x39413b885b0c86 0x1a1c23e84b681cb 0x21cc70c88588843 0x982321c6830d12)) (q (w 0x98633d847f01ca 0x1dce43085d710ce 0x16ec26887cf10c9 0x1f62268c773087a) (w 0x98424c88670712 0x1dcc26888710cee 0x986430847f01ca 0x219a268c8510751))) (q (q (w 0x12641cc83891492 0x1dce33b847f01ca 0x219c3df85d70f81 0x39421e8a8d08ce) (w 0x21c423f87c18b76 0x1f7a3b9c8610ee6 0x24be43287d989e6 0x2ce2130c2610ee6)) (q (w 0x3b741e347738be6 0xe242a8843d088e 0xbfc0b18aa5091a 0x2d141c24a4989ee) (w 0x5bc4a280fb090a 0xe443183b71006 0x2ba450d887295d3 0x218c4f284f705fe)))) (q (q (q (w 0x1a945984ae98072 0x292434683af0d86 0x152c50d850910e6 0x2ba4432870302c6) (w 0x218c30d834f0d2e 0x2ba617f84f70072 0x218c57483b51491 0x27944324a498072)) (q (w 0x218c57483b51492 0x18943624a498072 0x18960b184f305fe 0x3a9a509c4471425) (w 0x10b432a84990726 0x39473b84b9097a 0x30ec66e442d88fa 0x14cc29c8d3295d3))) (q (q (w 0x30ee0b2835a9673 0x33762f88c4d177d 0x37a273bc0fb12a5 0xb042604e9f81f6) (w 0x90c2d842c18ce2 0x185c34883b50ade 0x1941e346138c26 0x6e602281b89d4f)) (q (w 0x3492759cc5f0795 0x14ec4394d2580da 0x3d2606c87e69e8b 0x1f7a70bc4691c2d) (w 0x18043684f4b814a 0x1afc16b89768c03 0x1a9c1668a1b05a2 0x79404a81e285af)))))) (q (q (q (q (q (w 0x443c0811e812b 0x3942b04f4d80c6 0x5b47a64f4f8aca 0x131c058847a9e9b) (w 0x11ee3468aac8163 0x1a5414881070595 0xf1c1c98b38898f 0x19407f842d0972)) (q (w 0x37c5ce442d876e 0x2e763788f4e9673 0x122425286c712cd 0x10b4761496781f6) (w 0x216c0b6811901b2 0x3ec6a18509131a 0x3b0e4b3887310b2 0xd540af824b12bd))) (q (q (w 0x326417f886506ae 0x140a4afc0530fbe 0x37cc24e84d702de 0x195406c80c10232) (w 0x9446b44f518cca 0x1a9c4af8f510fce 0x350c4ab831f0caa 0x12e44b3887310b2)) (q (w 0x3ec23e8ec30976 0x37c216838292bf 0x350c4018151023a 0x11f407d8695097a) (w 0x5bc7a7442d92be 0x1f7c31288650a52 0x259c34b834f0dfa 0x255a216c42d10de)))) (q (q (q (w 0x10b621680fb1a86 0x10b62168b5510e1 0x381441080b50705 0x13fc69944218842) (w 0x26ac17e832692af 0x1b444bb823511fe 0xc9e3bc87630d4e 0x16123b1c6f9024d)) (q (w 0x1acc598495f9af2 0x35ac210881892cf 0x13f44ab442188fa 0x185e123861692af) (w 0x16e03283b900b5 0x2cc603b83b51971 0x35a640a83b51d65 0x1b143238ae91cf9))) (q (q (w 0x16ec5da80c50d86 0x1e62702c30504fa 0x8ea3ccc0fd01e6 0x292a11dc2d90422) (w 0x292e0d081c51c56 0x320632c86551901 0x3c226ddc0571b75 0xb3430088ff046a)) (q (w 0x38ae35385151cde 0x19c41d28d9918d5 0x31ae08684bb0972 0x366634983b9110d) (w 0xb3a243c4871459 0x1a4c0e48801048e 0xb3e16c89c4848f 0x2e416780bd16f5))))) (q (q (q (q (w 0x2d45bd40b98cfa 0x19cc16e82e1138a 0xa242b786930172 0xbfc3f440b98cfa) (w 0x87c54c40bd9126 0x7240fd81a70b0e 0x2e400d867d0ade 0xa2405a82ca8393)) (q (w 0xab205ac6930392 0x19f40d38587043e 0x7ec08182468393 0x6c05c80b50392) (w 0x366200dc2890ade 0xe1c3c740b58ade 0x15bc0d5801b016a 0x19f469e401b93be))) (q (q (w 0x1a4c1df8886816b 0x233457588628173 0x1fdc58488e88393 0x2914438421f91b2) (w 0xe4422424791b6 0xe443142cf908e 0x105216cc86110e2 0x139438f40338066)) (q (w 0x19ec4af42dd88e6 0x131451942e18732 0x1b3c115861f084a 0x100460a83550da2) (w 0xbe450d86a719ea 0x36409580c0870f 0xe4c1c082d50902 0x37c1f3412b8736)))) (q (q (q (w 0x13fc16a43bf81b2 0x1aac0f6441589fa 0x105442487ab0d86 0x2041ab824d04a6) (w 0x37a426e87bd02be 0xbfc42782b10936 0xe04148812a8c3f 0x1f745de861f0736)) (q (w 0x1ef43948e268257 0x1f746f4861f85fe 0x16a394c853177a 0x24e5c987290126) (w 0x175c41d82f918b9 0xe644258d1d035e 0x21541e588530712 0x1af442b41af9b22))) (q (q (w 0x6bc42f8dcf1092 0x211c00883b900ca 0x211c049812b18ce 0x24e4ef884518ce) (w 0x7940d7c28f1399 0x3bec03b8123058a 0x26740a382c48247 0x2ad202dc1cb00b6)) (q (w 0x51e08d8b4501b2 0x5bc442405b80b6 0xe4c22d83ce8d7b 0x48e0e281229003) (w 0x1964336807d18e1 0x2ef41f487291522 0x24c42381cb0256 0x12243498c670246))))))) (q (q (q (q (q (q (w 0x26aa049c9df01f2 0x1b14095c22907f2 0x356461c835d06ae 0xa1e16882868e53) (w 0x1d261d68749049d 0x217e4178cc912a9 0x93e15c824f0575 0x1b02443c4850fcd)) (q (w 0x80617e83550402 0x1b06166823512ed 0x257e27e84ff1161 0x133a4e2c1011e79) (w 0x5b42b644cf8a66 0xd0637c83408adb 0x1cea4e6c17b1e35 0x120c79a473b8d66))) (q (q (w 0x230e24288c2945b 0x15fa230c53708c1 0xeec44f457f8cfe 0x42e348810a8777) (w 0xa1a2acc4590ab1 0x1143a442878b8a 0x1d262e38c7a808b 0x5c244fc9df14b1)) (q (w 0xfc4645417181f2 0x103e2078e8c87e3 0x1db20c5c18b1dc1 0x16f41a8476d80de) (w 0x16ae34285aa86a3 0xc9a522c0471b01 0x58c6174327988e 0x1ca660e872894b3)))) (q (q (q (w 0x23b443e8db71129 0x2bae1ca83ce9533 0x2c265b18c191e59 0x16cc0d18ca51569) (w 0x3c341e54b63995e 0x2e4e0618ab500ae 0x1db45e38b97186d 0x47c76b81211726)) (q (w 0x5ec01c847100ee 0x2e4e59587dc8edb 0x1db63b68c199076 0x2ad406b8dd10235) (w 0xe469c83a50772 0x2ad405f8d30985f 0x30bc0f483891382 0x347469c856f0cfa))) (q (q (w 0x124455a40bf8072 0x2bb42a38ed7179e 0x1db468780bf00ee 0x277c01c848902f6) (w 0x172678685c8817f 0x28d439280070001 0x13d427b84e51232 0x107c0f48389091a)) (q (w 0x11c46d98927074a 0xff41bc4001808e 0x13dc24686c503d3 0x1f743b6c2ff019a) (w 0x11c400080e901d6 0x20fc2b98d37109e 0x20f42b7867d017e 0x34e468e883b0036))))) (q (q (q (q (w 0x623886510072 0xe2424589fd1869 0x1324000448b85f2 0x1e2c6e9400188e2) (w 0x2264c0010072 0x262455a46518f16 0x1f7c0d185b30356 0x4328856f00ee)) (q (w 0x3bb42e441ab8992 0x2fc0d58b2b0fc6 0x194461b40018002 0x60b780390002) (w 0x26046d980c311e9 0xce452083a50712 0xcc40340bf8002 0x5ec6ad40338bce))) (q (q (w 0x30745bc41ab8df2 0x29fa264c48d091e 0x382c2af46518b8a 0x289a47ac5090f17) (w 0x3ae475f4919872a 0x137427b88f49303 0x423284c91302 0x1a9c78e86c70b22)) (q (w 0x38aa47ac47107de 0xf6c2c68ebd0416 0x186c23883ef11ea 0xf6e2c885730002) (w 0x163475e8cd31911 0x163623883d509ca 0x6400a83831211 0x215a47acbff003a)))) (q (q (q (w 0x15bc00088f51b2a 0x24261ed89df017e 0x18fc2d682390399 0xa061408872839b) (w 0x195433e81cd0c0a 0x11c448485e71232 0x2fc2b7800108ca 0x18145d841cd87b6)) (q (w 0x179c01984dd069a 0x1a4c54888f5072a 0x119423881cd0036 0x277c05f856f0002) (w 0x1acc739401b87b6 0x6c42b80338dda 0x6e00080bf07b6 0xe243fd84f70919))) (q (q (w 0x423888571482 0x13dc291878a839b 0x3c741f784c909ba 0x423284710d4e) (w 0x7360e685730986 0x20fc0df8b9710b5 0x14840d541bf8fc6 0x31c0f9876c8357)) (q (w 0x2d4a1a6c4711626 0x6c0d180770676 0xd343ee433b8002 0x8742e443db909a) (w 0xe42e088690f4a 0x302c6ad45c98ae6 0xd3429086ed0a82 0x6fc1ed833b0b92)))))) (q (q (q (q (q (w 0x15cc30d84710356 0x437680050036 0x2a9a0dfc1cd0a42 0x15741c484dd157a) (w 0x20f40d588751482 0x7343768521037e 0x158a0d5c00108ca 0x20fc1ad815d1dce)) (q (w 0x9a410785890712 0x274c2f48b730496 0x148436f89df062e 0x1bb4347873b0d66) (w 0x36ec1e041bf88ca 0x12242528b630672 0x400d81ab07d2 0xfbc67d84c8839b))) (q (q (w 0x73442b86a71e3a 0x11c40df84c30ae6 0x1e2a0d5c0010356 0x25da0dfc4dd09ee) (w 0x274c15f41cd8b26 0xcee4ef89d2857f 0x123416a84dd1055 0x1d9c42b8389072a)) (q (w 0x12b40e683a50672 0xe40d5800108e2 0x423281be8357 0x370442b41bf8a12) (w 0x105c2648d3f0d4e 0x1d9c45d80650782 0x6fc24683891482 0x11c4252858d0356)))) (q (q (q (w 0x15cc00084650c36 0x2fc42641ab8036 0x322200dc01b0356 0x139475e858d0af6) (w 0x13743c541ab8072 0xe24256848d0a12 0x11c419c8a41074a 0x6c60d800108ca)) (q (w 0x316c24641bf8072 0xe460d81bf09ee 0x6fe00d800108e2 0x137419ccc950991) (w 0x2604284816f0abe 0x6ac35383ef1e3a 0x119430d84710072 0x1b1c0df85910002))) (q (q (w 0xe94531855c869b 0x294c31d8d970822 0xd3442b86050dda 0x11942388489017e) (w 0x6e0df801b0002 0x16b205fc9f914a5 0x1a2c3338a770472 0x49609284ca837f)) (q (w 0xd3646b89110ca5 0xc0c05b82071485 0x36fc27d8a5e840f 0x1e441ee86a70ed6) (w 0xc1c75243db8e9a 0xfc2208ca5f016e 0x160c09c8b17072a 0x131436141398c36))))) (q (q (q (q (w 0x6c44a43f18d52 0x2032262c8a31126 0xe742c544fb81ba 0x3d407f87b48ac7) (w 0xb4c16882b88b07 0x1a442b7897285a7 0x164e2ca86c88b1b 0x17262948f231679)) (q (w 0xf922f3c6951105 0x106c4bb43e5883e 0x35340fd45e9883a 0x482333c66f051e) (w 0x3c92039c07301c2 0x1ac41e046c98a46 0x1db612581de8ecf 0x2a323c5c66b12dd))) (q (q (w 0x77a3c8c47f09fa 0x20ae0d1881d1332 0x27dc6d985950089 0x11601c80e9050a) (w 0xf22074ccdb1da9 0x14d436f43c9872a 0x19c459a45958d66 0x1bbc62148d79672)) (q (w 0x130477988c891eb 0x242624186910a66 0x36ba488c15d06b9 0x32f40f386358c6a) (w 0xed45a9497396a6 0x195c655497392e6 0x262632d8e529303 0x2dfa26cc0ff09b1)))) (q (q (q (w 0x1b7a4e0c0f5090a 0x16e462249f986ce 0x1944ed8f0493fb 0x1eb606b80dd0f5a) (w 0x35642a8841b0255 0xd7436283f106ae 0x1f7c17f81631d2e 0x1f6442e886b1872)) (q (w 0x16c0ec89b28257 0x1bbc0b689531182 0x11946e0405b81f2 0x16c095885a83b3) (w 0x764432886110b2 0x764095886480b7 0x88420985ee8257 0x178c5c180b68443))) (q (q (w 0x286c09882d68827 0x144427084cb0a96 0x132e28886c085af 0x3afa2f7cef50f5d) (w 0x1f6435f86490d52 0x21ac3168443087e 0x358c7a746c190de 0x2192513c6ed024e)) (q (w 0x350c4544a3582de 0x275c5ce48a990c2 0x20ea531c86510b6 0x1b142eb88671d96) (w 0x218426e80e514ff 0x3d3c376886f1492 0x2ce643289f510e2 0x3a8259ec6ed1b35))))))))) (q (q (q (q (q (q (q (q (w 0x57423387bf04ae 0x2025b1cf4f0aba 0x333c3df4b7384ae 0x5dc50a4b7996e6) (w 0x1d363a68be0942b 0x14ac16c8e351a65 0x1b7437086690a4e 0x1a3c378873b1562)) (q (w 0x10b44304ab1866e 0x38325cec4eb1707 0x7140c14bb18cea 0x1bc1e74183934a) (w 0x102c2c44be1873a 0x3cac24284ba97ff 0x1bc65a4c2f99fe 0x2d9c7a28c2e986f))) (q (q (w 0x9dc42d83a5076e 0x1a62617c6870d2e 0x12f429d865b0e02 0x21a2621c6870972) (w 0x33fc62183b5185e 0x1a5c13b8c37185f 0x1e14433861b13ea 0x1a5c13b8c2e986f)) (q (w 0x219c617c61b13ea 0x16dc6914c438f0a 0x310c0378df710d2 0x30dc22e87bf04ae) (w 0x9dc42d89f510ca 0x1e1443385d70d2e 0x98438d85a088bb 0x21a42db84830d0e)))) (q (q (q (w 0x219434b827710b6 0xec5a9426193ea 0xed45688261079e 0x1e1443382b11006) (w 0x986037801108ba 0x1c0238dc59116a5 0x19b434c84b71e06 0x27d434b82770cb2)) (q (w 0x33ac00a46998d0e 0x1a6450e85ab0c1e 0xe6c01d871b10d2 0x4403782610796) (w 0x186c15889f510ca 0x219c617845d0f0a 0x32643ef406f8f0a 0x1a5c13b885b0d4e))) (q (q (w 0x21ca130c9f510ca 0x1bc43782611a42 0x1176578885a80df 0x27d4432869704ee) (w 0x27d45ce88648d33 0x219455c84ba8e37 0x196c38d868713ea 0x216434c89a5021a)) (q (w 0x116c65a406f80de 0x34941db8ad10fce 0x12ec25c83d7090a 0x1bc41d46999006) (w 0x1c6e2758c3e80df 0x144455cce970fbd 0x83c01b81b095e3 0x303c0a681e503c6))))) (q (q (q (q (w 0x30be57e86c4973b 0x9844398d2117a9 0x13ac34b827710b6 0x98643089f510ca) (w 0x21643418e1910e5 0x219c33a89cf0d3e 0x1a5c13b885b04c2 0x1bc43189f510ca)) (q (w 0x9dc321885a84c3 0x218c4fa88650d2e 0x19dc130406f80de 0x1b0a037c06f0d3e) (w 0x9863538a5f050e 0x2da13bc6f90ff9 0x1974333464395fa 0x20ec40181228ccf))) (q (q (w 0x1bc439d412381f2 0x7ec53b8a5a8e77 0x169452081ac8ffb 0x6b6403839518fa) (w 0x2fe1d28e0f017d 0x1dcc2d2c31718d5 0xe9457a8873177e 0x14a40b789e50cd2)) (q (w 0x21c42dd861b12f2 0x1a54091886900de 0x168c0d98e2e92f3 0x21a403788710b76) (w 0x27d6091861b177e 0x16ec07c85090a7d 0x1bc091886910e2 0x16ec25c82d89483)))) (q (q (q (w 0x48c43480f90912 0x2906520806f10e2 0xe943b9831713e9 0x21a443885bb1482) (w 0x197a4fac06f0246 0x21cc1a4853b0e06 0x16ec16c897913ea 0x21a403788710c36)) (q (w 0x3e4244834f0246 0x20bc6a688668cbf 0x32b416481b3068a 0x19c433683a51076) (w 0x200c68d84b90cb6 0x1a5432f886f01f2 0x48c434848905b2 0x21924bcc06f10e2))) (q (q (w 0x25e428485291e96 0x25e6037848905b2 0x1a624fac16b13a1 0x1a544e882c90292) (w 0x199c38e84a110c6 0x21944fa87bf02ca 0x363c41d8a371c9a 0x3e432f886f12f2)) (q (w 0x48c03788711006 0x2bf47228b628293 0x21bc35388691cb2 0xd3c363806f0dfa) (w 0x199e5df8e608cbf 0x218c333865f10c9 0x3c9a32fc861085a 0x363c54682e109ba)))))) (q (q (q (q (q (w 0xb8603788710246 0x15ac58f82590ca5 0x219c1288a8c84b3 0x218c17084a704b2) (w 0x21a4367831712ee 0x218421686a70246 0x9442af42598292 0x946166850902de)) (q (w 0x2a3463485cd10cd 0x286c26e84e709f2 0x217443587df15fa 0x119412886cb0d4e) (w 0x21a412c85ff0bfa 0x48c0a4865f10c2 0x10b4578886284a3 0x25fa12cc14910c2))) (q (q (w 0x286c26e82510caa 0x96443287df05fe 0x377a128c14910c2 0x13740b78251127a) (w 0x21943ef82ff1436 0x524091865f04b2 0x1894437425181f2 0x1f7c0a482b100b6)) (q (w 0x16e432825110e6 0xbfc12cc7290aa1 0x8ac2d142e189e6 0x356420244a7844e) (w 0x289c57a44059872 0x1a94202862582ba 0x21ac26e8afd0d86 0x21cc02d85090562)))) (q (q (q (w 0x48c0a4886104a2 0x126432b8d5e880b 0x25545fc85f10712 0x219c6c7886f0ad6) (w 0x14242028a8d167a 0x2184128887300b6 0x21c409188690292 0x1dc1e3440580de)) (q (w 0x2fe43e0883b0712 0x2cf4433886f0ad6 0x197e0378871151a 0x1b7c77886ed10dd) (w 0xd741ab83170452 0x1a9431286a510ba 0x137457e86c30d8a 0x10141d2841f0cbe))) (q (q (w 0x16c284812310d2 0x218412888730d1e 0x2edc4ab44058292 0x107e43088a9167a) (w 0x2de453a8e491c69 0x37544ca80d90fce 0x21cc75d8bd91076 0x524430805b04a2)) (q (w 0x2bf453f462590de 0x21bc3e0862509ba 0x218402d812310d2 0x189603788710292) (w 0xe4c22c8d43078d 0x524430805b074a 0x150451a8a268cbf 0x21bc2eb84d08e3b))))) (q (q (q (q (w 0x192423b85cd0e3a 0x363c32f84ad12aa 0x34cc1d083f310ce 0x21a442e85210a56) (w 0x101412888730246 0x2184216886300b6 0x101603788710292 0x21cc202841f0c49)) (q (w 0x16e0a4805b04a2 0x20ec5e880df055d 0x218402d84811006 0x256202dc0f90292) (w 0xfe435f41498736 0x3d22128c4ef0a92 0x21ca157cdd50ba6 0x346a1fcc83b0016))) (q (q (w 0x107e19b84059d46 0x134602d816d10b5 0x9b43528a8f1805 0x1a3c3778aad122a) (w 0x200c284851110e6 0x1f64268805b10b6 0x1bbc00581d084db 0xc9a005c05b10b6)) (q (w 0x1a9c12886c305ae 0xac442e886b0bd2 0x9b41fc854900b6 0x134402d885b0fb2) (w 0x2e29d800a83a3 0xa1c09884730e3d 0x297c36185ff064e 0x17a43538977059a)))) (q (q (q (w 0x1524604800b10e6 0x21a4158885d0a96 0x218427584d10246 0x16c0e88863085a) (w 0x2c28484048017 0xcd443781d110c6 0x10c2005c05b10b6 0x21b43358af50a12)) (q (w 0x48c005861b09a2 0x74607c805b10b6 0x340443186951af5 0x186c0e888730cce) (w 0x216c09188690016 0x109c42d400b80b6 0x2c432883b00b6 0x84430a8b8c83a3))) (q (q (w 0xdbc1b9852b1732 0x1a3c19b86f114c6 0x74443281231006 0x2c02d89d710b6) (w 0x255c22c892c84db 0x1bc47a7852b1a66 0x34cc4ab8d9e850f 0x2efc2d28da685af)) (q (w 0x7446d6886f10d2 0x1a5403788710246 0x9b443943f98a12 0x122416c83f904db) (w 0x21c409181d11b5a 0x340413643f980de 0x744437886907f2 0xfe65c1826d8246))))))) (q (q (q (q (q (q (w 0x2efc73783f70e99 0x1e9c01388730d4e 0xe2424c8d5503e2 0x36b442e886b17f2) (w 0xfe4431806f10e2 0x175c09188690ad6 0x219c41d805b10b6 0x21941368861151a)) (q (w 0x7c60e8886f0016 0x2ac4027c04f10e5 0x16c42d8ce70c2a 0x21c409181d11b5a) (w 0x19c41fc886300de 0x2c432895703e2 0x20ec331826d10c2 0x2c432895703e2))) (q (q (w 0x13a0e8c26d10c2 0x2c43284d1050e 0x2184091805b10b6 0xfa41fc886304da) (w 0x4cc24a400b83a2 0x16e18e870e809f 0x254c0f381290f01 0x216c41d807702da)) (q (w 0x218c00588591256 0x9c4091c865085a 0x2c42c892b10b6 0x20ec432842d10c6) (w 0xe6c1cc8afe83a3 0x39b40f3895903a6 0x1dc00582711e9a 0x386442d883b03a2)))) (q (q (q (w 0x2164432842d10c6 0x175c36041d18016 0x329c1258867178e 0x164443785110246) (w 0x1bc43881d10cce 0x20ec216886310ca 0x194c64a882c8247 0xb3407582b3075a)) (q (w 0x2acc0e684af07de 0x216401c84710a22 0x1a9c03788710016 0x2194091886109d6) (w 0x26ac09882dc83a3 0x152420e832504c2 0x26343578977059a 0x2174435854b04a2))) (q (q (w 0x28e42758a5f0416 0x4c600588590d4e 0x37ac45b83fd009d 0x21ac18f832504c2) (w 0x13ac52f820b10ba 0x2c42c86a71472 0x13e09885130a1a 0x15440ae80fb13a1)) (q (w 0x216c138863f087a 0x219a098c83b10ca 0x7c630d8ab719ba 0x385c1258c3b0f7d) (w 0x4c41a786ff0c7a 0x297c2ea81f110de 0x218c02789850be2 0x48c43084eb03a2))))) (q (q (q (q (w 0x219403786c71076 0x48e37789fe809f 0x186c098c6ef19c9 0x74641d804f10e6) (w 0x9b621f850f0a91 0x7443ec886510de 0x143c55c428790ca 0xa1e143885b10ca)) (q (w 0x21ca16ec16305c1 0x216a095c04f0256 0x21cc41d812b0262 0x2962095c61b009e) (w 0x2bf43ef86c30d52 0x2c42c885d10d6 0x4ac437892f050e 0x390c430413190ca))) (q (q (w 0x3d3449782af022e 0x20ec03b813110b6 0x2f1c0618202850f 0x218416c8471091e) (w 0x1bc43884a51076 0x2bb2095c12b125e 0xa1c3c0812b01be 0x20ec098885b02da)) (q (w 0x11bc51182de8257 0x152c0ae894501f6 0x13ac02788731076 0x218c216886110ca) (w 0x106c17041318256 0x217417f83f10aa2 0x21843ef84ed0262 0x21940958863085a)))) (q (q (q (w 0x218c34686988407 0x142402788730256 0x61467f42878262 0x216c138847b050e) (w 0x21cc41d88030406 0x14240958863009e 0xc43f341858262 0x9bc76b81210152)) (q (w 0x111c3df8edd02ee 0x20ec7a68865087a 0x20545cd8b088063 0x36b45e38077076a) (w 0x20ec03788711006 0x4ac431804f10e6 0x216a101c1310a12 0x80c2a880311492))) (q (q (w 0x1f7c276818510de 0x218c216886110ca 0xc603788710256 0x12e438186691939) (w 0x1dc07d8953128a 0x218c346883b00de 0x142402788730256 0xc422e81d10262)) (q (w 0x13e513803190ca 0x6c43185271e9d 0x1bc438804f10c2 0xc40b780310dda) (w 0x4ae0b78030809f 0x21cc0058df110b1 0x462098cafd009e 0x34cc0a780851e92)))))) (q (q (q (q (q (w 0xc44ab88850abe 0x21820c2c0910116 0x1c455181851606 0x57c3df846b027a) (w 0xc43538afd0262 0x4ac3ef804f10e6 0x100a027c83b10b6 0x9dc018412b8d66)) (q (w 0x9d44ab4131809e 0x13c37c801b10c2 0x1bc43881310062 0x4f47908862827b) (w 0x394018804f0df2 0x39e45dd404f8262 0x4c601886f112c6 0x219c5e385d70f9d))) (q (q (w 0x21bc23f849d0cf6 0x2184072843d009e 0x1bc43888630036 0x4c442d8cef0062) (w 0x6c430849b080e 0x1bc438803110c6 0x2de442d413d81ca 0x13c43781310656)) (q (w 0x6c09e899501ca 0xc4037887110c6 0x4f67a6883a8263 0x4c601884590261) (w 0x5f47a78ba11259 0xc20bec0310de2 0x1d45a141858a5e 0x1bc438883b178e)))) (q (q (q (w 0x2ce203ac04f0062 0x2bf403a8b7902e6 0x5f442d81850fbe 0x218c00d88610a82) (w 0x21c4027886f0062 0x21ba03ac13100de 0x1d43df804f1bde 0x1d44b2885a80eb)) (q (w 0x5d42b241738062 0x1bc40b989570a56 0x2184098807510b6 0x21c401888630036) (w 0xc203ac87300de 0x37bc42d413188ce 0x394439803112ca 0x4c43df804f10de))) (q (q (w 0x4c61f4896681cb 0x1f9c41d8be1178d 0x21c43ef8cc51492 0x149c027886f00de) (w 0x218401888731382 0xc40b78075085a 0x373442d417381ca 0xc42a080e502e6)) (q (w 0x7c203ac07510e6 0x2184027886f18c2 0x2f1a072c075085a 0x13c037887119ba) (w 0x11646c4417380ea 0x2654514417d8062 0x21c442e886b06a2 0x1d4027886f00de))))) (q (q (q (q (w 0x265427382ee830b 0x219c3bf839f0eaa 0x39c1598653030a 0xfcc1ed8477095e) (w 0x142449e82cd0d5e 0x1a9c2a0885d10d6 0x21842fc85fb0b22 0x2c42c80310036)) (q (w 0x1bc43880e510c6 0x74603a804f10de 0x1f9c06f880d1075 0x6c430813d06ee) (w 0xc4037887102ea 0x61209ec0e510c6 0x315418482d301ce 0x13742af843d0c5a))) (q (q (w 0x305c2eb8a9d06a2 0x5d40e8813d10ce 0x2c42c885d10d6 0x1d42fd885b0d4e) (w 0x218c00d804f10de 0xc4037887101ca 0x5f60be8a3c827b 0x218c00d8861027a)) (q (w 0xc4037887101ca 0x5f443840e5809e 0x2bda09ec04f00de 0x15647978be1110e) (w 0x6c43186911d5a 0x2f1c2b7813d10c2 0xc403788711076 0x4f603a86c7009e)))) (q (q (q (w 0x200c2ac8cbd0215 0x142424482d90062 0x39403a813d12ee 0x177c208417d80de) (w 0x218c73a8e6f0a2e 0x5f40e8c861085a 0xfdc191832512ee 0x21ac072813d130a)) (q (w 0x1504005885910ba 0x1a9c027886f0062 0x21ac0e840e580ea 0x4f6018854110ba) (w 0xc9419186a707ee 0x21bc6d68977130a 0x216403a804f177e 0x5f603788710016))) (q (q (w 0x5f424489e505b1 0x13c01880e51b5a 0x29f2072c06f10e2 0x2164072817d95fa) (w 0x13c43780750016 0x2c0be885881cb 0x5f6027886f00ea 0x219c24d83511329)) (q (w 0xb5c2af87910786 0x217443583b112ae 0x394027886f00ea 0xc403788710036) (w 0xb640be885b02ea 0xb34284803110c6 0x13520bec07500de 0xed40be41d182de)))))))) (q (q (q (q (q (q (q (w 0x614433417d81ca 0x12b4073846f151a 0xb644ab801b0966 0xc41da83b110c6) (w 0x1bc43880e5074a 0x5f418f885b0d96 0x5f603a800b10b2 0x1e441d084810fcd)) (q (w 0x218c00d88611c52 0x5cc0c2c3b10772 0x21c40be883b178e 0x394027803100de) (w 0x2f1c1da818482e7 0xc403788711076 0x25da0bec0e5009e 0x1d4027886f027a))) (q (q (w 0x12241da82d8827b 0xfdc1918325027a 0x21643538173130a 0x21bc03780750016) (w 0x4f60be80e5009e 0xfd45688cff012d 0x218c22c83c313aa 0x191c2ea86cf056a)) (q (w 0x2d9c2ce862710ce 0x2c42c88031076 0x3941d2886f0062 0x36b403a8bbf10d2) (w 0x1bc438804f027a 0x3341bc4173887a 0x2ac130848d091e 0x2aec3f384dd07ee)))) (q (q (q (w 0x20ec0b98be11ace 0x6d40db8b6710ce 0xc40ba864d0b46 0x10b4430864110b6) (w 0x191c36782b510c6 0x2efc07283a50b3a 0x21bc09e8dad10d2 0x21640378871009e)) (q (w 0x1eb2005c0750016 0x1aea018c541069e 0x8fc736404f9036 0x206c02785a702da) (w 0x260c6418804809f 0x23b4138881b00ee 0x76c46684eb0dde 0x13e02786f911be))) (q (q (w 0x2a037c5a70015 0xfec5494075903a 0x65c4c388de8157 0xbe450588cd11da) (w 0x23ac3428a1f0016 0x30c1048356819b 0xbe4066831f176a 0x1a1450f800b0bae)) (q (w 0x3ccc00c40cd91d6 0x15bc05a40e5945a 0x27dc18e8bda816b 0x1d0439f872701aa) (w 0x11e209ec0230332 0x2ecc00541739666 0x19fc08a88d682fb 0x14441f78ebe822b))))) (q (q (q (q (w 0x7c667c891c830b 0x16ac1b4814d03c9 0x28c45ce86590242 0x23da0a6ccf9141a) (w 0x7c435186f7030e 0x2ad20c3ccf91caa 0x80e2ec81f181e2 0x176455a80d70236)) (q (w 0x5b40c3800b1a1e 0x8262988130830f 0x8da11fcd671569 0x8bc2ff81b517fa) (w 0xbc461141b5864a 0x98618287f6846f 0x15f413ac3fd0f51 0x123421d8acd0d8a))) (q (q (w 0x28e4569864901a2 0x214a13bc27d09d6 0x9f414d80c31c3e 0x9c2be87a8850f) (w 0xabe4cd870d092a 0x279a130c261050d 0x9f425182bb045a 0x1a3429883d6850f)) (q (w 0xad650b8d768567 0xb4e03280f712a5 0x384119c4ff0465 0x354c26c8ab485af) (w 0x34c455a42d99a1e 0x23644d4878d0f72 0x343c16c88e90002 0x2522000c00b02f6)))) (q (q (q (w 0x98400042df820a 0x7c2000c1871236 0xa940d081f90ada 0x2fb4185876f03f3) (w 0x1dc2a38983179e 0x98400589df10a6 0x23a401c800111ee 0x80a000c1871236)) (q (w 0xcae08d83099a1e 0x446c878d10a5 0xb62000c2610016 0x106c2a8439f82da) (w 0xe7e1cf800a8743 0xb92000c00104c2 0x9860fd833d14ee 0x2ad21d6c0770a8d))) (q (q (w 0x121440743c38522 0x2d1455a8291102a 0xf6e08084d913a2 0x2e1c2d386e310a5) (w 0xfd65c589df0df6 0xfe64ce87a10235 0xfe446c8b2b0fed 0x5b407c83f50016)) (q (w 0xfd600081871112 0x43e08781071569 0x3574081c1031569 0x23a400d88d907f2) (w 0xfd40bd899d07b6 0x61c48d80011112 0xfe61da8cbc8003 0xfee23286f91e41)))))) (q (q (q (q (q (w 0x1faa201c305016d 0x2372203c8cd1656 0x1fa2208c8ed0036 0xb1220ec7eb0036) (w 0x2b42025c04b0092 0x1a540838b19012e 0x109e28f8d9a820f 0x10b6471801b11a5)) (q (w 0x2a218c3e50e91 0x13cc3f4445d9656 0x2b44260447789d6 0xae01583e688f3) (w 0x141a1f3c4ef1a15 0x121c00e447b9aee 0x121e3258cf48903 0x10d435186d90c2d))) (q (q (w 0x196435088cb0b5a 0x13060e28685134a 0x297a268c6791461 0x3cc443d44d589d6) (w 0x1bdc33b888d10fe 0x16443518e7f0dd6 0x13044448b491102 0x39fc33c8c2e8a63)) (q (w 0x2d2444085d70b22 0x21fc43a888909d6 0x21ea2a3c4c10a62 0x151e2608547141a) (w 0x65c33c86431119 0x22042eb85911cfe 0x21d444485471692 0x1d5a0cbc4c10a62)))) (q (q (q (w 0xbf43aa403f807e 0x1f74595884485fb 0x1306268800b141a 0xed42d54197832e) (w 0x2e6c35186d70a63 0x28c41da8d490cb2 0x15660b08ca88a8f 0x317c0c186311c0d)) (q (w 0x271c77d864f0d46 0x65c5a482950d0a 0x60e424881f10fe 0x212452581090bb5) (w 0x42643f81830016 0x1ec20c1cbab032d 0x60c084457d820a 0x60e74b87e08213))) (q (q (w 0x141e227845b0a0d 0x1ec22bec0490af9 0x12f4336848516ba 0x141c64883f90afa) (w 0x21f41da86850a66 0x2e6c34f4507832e 0x1a1443e83b50a0e 0x61c0c188748a0f)) (q (w 0x2234288857d8c36 0x65c0848507136a 0x14242be81088a0f 0x353a283c1970a0e) (w 0x2fec318879d072e 0x120c50e80b91522 0x1bd408486850cda 0xed458c81970d46))))) (q (q (q (q (w 0x18c46a443978a0e 0xe5c5c7879d197a 0x141c08483b51632 0xe5e0cb86a30dea) (w 0x352444a85f11cc1 0x1a8c37a8109072e 0x19e40058a85032e 0x28c40848677027e)) (q (w 0x360c42b41098a0e 0x1b9c084850701f2 0x93a084c6a3032e 0x11c4140419781ce) (w 0xa063428a1f11da 0x25ca170c3f105c1 0x271c2a386591ad2 0xac451880771662))) (q (q (w 0xe5e26884890212 0x4c3cf45078502 0x312c65e83cd00ce 0xed428388fb162e) (w 0x1a145a388570502 0x19c50588dc80cf 0x142c71c40678d0a 0x141e2eb86088503)) (q (w 0x46a2a3c3191b95 0x87c005457d83e2 0x1a8c373848909a2 0x282c46c45a3894a) (w 0x1a142d1869b0b4b 0xcb619680d48b47 0xf2c2d78e3f0799 0x65611381948b57)))) (q (q (q (w 0x2d244688c170b49 0x173634282f91416 0x17343798477119d 0x1a1417c8a0b1436) (w 0x8c38845cd8d46 0xa6c102826701d6 0x294415d82850532 0xa1613e82b1000a)) (q (w 0x1ba446784770d89 0x2d2446885d70d46 0x1a6c2d282f91416 0x169634285cd00ce) (w 0x16962d284d10015 0x2a0a6c0770299 0x395403384d11c62 0x224c6fe88cf0fd2))) (q (q (w 0x16963428a0b0b4a 0x1afc00686211c21 0x5322e6c6a7183a 0x395426886a31692) (w 0x176e6fe88de829b 0x169426888230015 0x5340338dfd0d4e 0x2eac474414d9caa)) (q (w 0x18565d587f68c13 0x290a30bc6a7106d 0x15d617c86170aea 0x16fc3d1837f1afd) (w 0x2e5c30a437f8aea 0x169423884d10016 0xdfc00645758c12 0x42447985910d2e))))))) (q (w 0x1a6c03386a708e2 0x287c005437f91ee 0x237c44b837f0b7f 0x5342d286850aea) (w 0x1344069800a86ff 0x34e46f85a508e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107708528),(2,1491011),(4,32040223829836485148057604),(5,1474612),(6,761166618121920597),(7,212945636320753039272520499204),(9,127008694263955),(10,119860593524869),(12,119860593524871),(13,123703179010133),(14,119860593524883),(15,80273342496796),(16,139649050722388),(20,62871780490838325389951121),(21,7637681711578803675270),(23,13221675141),(24,8301998709604575518806),(25,1148550411634614491),(28,66527433515093),(31,2738387770309116216105238545154068),(33,232759024658543935502294417429),(34,4464503925739771846675),(35,67),(37,104465886683271),(38,11208491143),(39,8892294519963281334358),(45,117571946960034927953240108),(48,132504439890055),(51,139654688727166),(55,869298643609600052),(57,117110136373393),(58,1031430430090666036),(60,27808430067862573416587269),(62,15100993684),(63,18777495598732707710884520402922766365),(64,35737349365777),(73,127007888695361),(74,68915892971987167645597828),(75,1108009218089869462),(77,135254628819094),(79,6235476935654773530676),(82,436900846606229533),(85,8187912261),(87,76775866424604137023193254),(88,2150170652589545835751205056823317),(89,572024227247915055),(90,1085494519158710445),(91,8523710524),(92,1040455773166428295),(94,116561118134333),(95,5192893614550209641716158561050725),(102,4685766507861893616947533797924919),(105,1121523315842400352),(114,9076811512392852275335),(116,144296839149656702550584573363150118862852),(118,8264789916149140955165),(129,100615448477828),(131,8302003219251651166355),(132,16711999542),(133,1040453574143000708),(135,118209782145156),(138,959366236566790277),(145,9408924951217691762848),(146,698236568946338024480699547666),(147,9445818456958840709280),(148,92919806820485),(149,1148541614736203969),(151,436895897461628957),(152,77380661402831324217852123),(155,418865005472260125),(156,1085494519159070935),(158,17614299400537457159210365072445767701),(159,136903426236500),(160,7674638251220450508936),(163,117108727005318),(164,8486466161333767291013),(166,136904701386921),(168,118211795378312),(169,999908529421893767),(180,869299743725289634),(184,8523265060148270612625),(185,232759024621528839717965176836),(190,1148555906574876724),(191,9408924951217087725728),(192,7181353014),(193,819708464804143158),(194,314468810276279067181973127244),(195,16711688304),(196,14295523380),(197,1040449725517136039),(198,7858979563675088027685),(199,15503482966),(202,144296673280162957671179105701973771821095),(203,10847365614963733708806),(204,1315106069726666756),(212,1062975419295572101),(213,544997133670604885),(214,76775681912126304075489460),(215,860288146155643045),(216,1026919682631049348),(218,572013781216280623),(220,32039153918684608174850087),(221,1080995317645107374),(223,77078282337941328869294242),(228,963886880570130482),(230,4685945929314257789010),(231,8486470664935945076903),(232,123709487743112),(233,1035927981531652230),(234,97311141568544),(235,59927746158624),(236,17114734817),(237,1008923427472842921),(240,127006747459719),(244,4021840605965778468868),(246,38085074311363111413989420),(248,10134536324),(249,463918595878346759),(251,14647097636781151133702),(252,869298094323605652),(253,102266259734690),(255,72543998668459206308331653),(256,67074571878445),(257,10738655364),(258,454899300049502253),(259,69822679785517),(260,77380661402831324217827543),(262,5192928283521803777459652774052014),(270,123615875171906914477318165),(271,1080981572541087797),(272,15906668685),(279,30239925592079),(280,1040457421293019302),(281,123709353992340),(283,6174498869),(285,105016045478050),(287,123709487726724),(288,999905232430735528),(290,13960265897),(291,1117009267901005874),(292,131957436235919),(295,10847144912743133528070),(296,67076719624269),(298,122105677222655503660146720),(300,240188176235980160128348815392),(302,837766848812695697),(304,631407757643117854173751951514),(305,9408924972108614082722),(307,14905446628856175190060),(309,554003234286264358),(310,508960090381541455),(314,4132561619850535206916),(315,4132507568408065663029),(319,9187564039927511089359),(320,53332421566486),(322,262473816915472123455556984870),(323,17614360195764928077464281604348329988),(335,414364154623983636),(338,103366241058964),(343,277326377230065114390852894740),(345,140202431144086),(346,1013423726350254140),(350,8412526042313250906278),(351,77078097640790622163222690),(352,74357129229051205103542439),(354,104465886920854),(355,116011228913830),(358,8523595838),(359,963886879765110888),(361,1581191),(362,119860593524904),(363,123709353992373),(364,14429888672),(366,3579073717151499558941),(367,123709488226451),(368,240189082487568969585580572701),(369,130857387614374),(375,62128581353501),(382,15089914069593136513070),(384,69822218338743175975985174),(388,12148015255),(391,12886450356),(392,123314344747336098625716290),(394,1121523314164293758),(403,314465183056012789434508877878),(405,12148015252),(406,5963711797206095146526712759754756),(407,77378373736312819101745312),(408,1085493417432424617),(412,314468507675857754103982178380),(413,140200551833772),(415,91812912316438),(416,132506252222633),(417,140200551743650),(418,105015642783906),(422,2474706541639984282934696663859250),(424,38387859393795352796086301),(425,2398355981899418304541),(431,90713736257586),(432,3763487110841554223108),(433,77077544251979209758785698),(434,117108726890629),(442,77379554359433991134437477),(443,15369674899),(444,3689691126247949647876),(445,262474421489161483201370275844),(447,9187518997880365776992),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,4685932398172464201781),(455,35737819324452),(456,74962293160180313788874872),(459,75264155693711643820957781),(463,14429986868),(464,436901396831920160),(465,1026937276964839556),(468,279808000370424893023302664236),(469,508960089911697440),(470,1031430429688012962),(473,936862535100989575),(477,1040455773166649551),(478,46732935602205),(479,959380530956247174),(480,1035945575865442438),(481,100617327526020),(484,1031437027898433672),(489,125908377288852),(491,1108007568822427798),(492,1513271053555212304),(493,14429905056),(494,15053020595190753755202),(496,923326993851793540),(498,8523472967),(499,314470321470447075263718572076),(501,88517196365909),(502,986377388634980484),(503,69824827506767),(504,6376087612),(506,131956429299824),(507,549501284328996941),(508,127008023117957),(509,132506252402881),(513,69826236555293),(514,122060220645559),(515,117661971955765),(518,8412710707491702571144),(519,76775681912113108056670382),(520,9371959417022582866041),(521,572014334059495469),(522,1013431426489106600),(526,1013427578130604060),(527,1148539965200146615),(528,9187478468785342161058),(529,3136266277794537988117),(531,9445818456959310586071),(532,38387453479846891496267846),(534,8486515701484524347494),(536,314470623997072390003337052204),(537,1108003719927685270),(539,569517103277352646072343863432),(541,50581092057133),(546,1248986026960004440160805156375748569702187052),(548,311992928795593608199726792726),(549,831929559901757939104627564577),(552,119860794556561),(558,12080291869),(560,1153061706769506511),(570,50583239565331),(571,14227873885),(572,609133602755144512689226924182),(573,68010194902612204447858742),(576,609140252142259762632718696595),(579,59377990410291),(581,8448991629664814800917),(584,8523422699328428482695),(585,5704802357),(589,120960574849172),(592,572010484829167648),(593,34088551882774),(595,468430990793383983),(596,1153045214430617760),(597,132502493905041),(602,69521167678161807717236870),(604,122060220711062),(607,17114521735),(608,16711999656),(610,9150598488138068787264),(611,118209782268051),(612,30226540096645993136242764),(613,69825498636335),(615,16711901399),(616,16711999669),(618,69826236915797),(619,1098998719897100436),(620,14429716615),(623,136349576364152),(628,140204444147890),(632,508960089374457885),(637,99517145022597),(640,15034196180),(643,508963939276259396),(653,2028404388097684947838993942331398),(654,127008694263970),(664,628948804444721802568881856724),(671,55313890842610679671480414),(675,35738087776288),(684,53332622417937),(689,1099004218327728261),(692,9076883578784056729766),(694,106114214690951),(696,15436906723),(699,88517196365916),(700,17114800357),(702,87970863431812),(703,117111143235765),(705,1008924524165496928),(708,129757741613220),(710,127008962699430),(711,247607957346947703477347958790),(713,17447882224783805668369207009116045316),(714,1153061708849963198),(715,1148554259388268664),(716,59379802447901),(717,15100878983),(720,609136020496080744111670591624),(721,1148554809680199767),(722,16711999572),(723,869298644079460514),(725,8523377655635371950215),(727,130857387475110),(729,125906229469331),(730,609136323133165828765366542398),(735,16712122420),(737,468430992672546863),(740,1153045214095057056),(742,51081801860672895238987861),(743,9003042556542427963556),(744,14462814842529937571886),(745,14295416965),(748,1310855),(749,1121513967912222806),(754,277331515939669825596911108140),(755,1112515566226948150),(756,8523489359),(758,131957301805228),(759,13540410107939457957927),(768,110621398517234025747955790),(769,136901949841558),(771,8449568151446926557316),(773,1153061708514320574),(774,134154714497157),(777,9372026984762030350542),(780,1144045712428351662),(783,756683909819277341),(791,8264573726323791773716),(794,8892371099301170520241),(800,572024230267854903),(808,105565196861547),(832,262471398990104467996261335084),(845,140204444623079),(846,140754200477925),(848,134702926586022),(849,2097401),(854,1416251146015577968656245512340924377781076034),(855,69825297080375),(856,1026937277165666436),(860,139654822838458),(862,123709756711120),(868,1153045214363558048),(873,122604070223934),(874,539061437393782748522743209248337298997254),(877,6235436397760904618069),(880,1153061708313116862),(898,1751936540138848260),(899,436895898602283028),(900,1769950938648330244),(901,1787965337157812228),(902,59379802611732),(903,1751958533056086060),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,959366236768223379),(909,53332153114692),(912,122105418783589787157012497),(914,3252501),(917,102266125434927),(918,6752310062980900307046),(919,1143996227424780340),(920,15503909074),(921,3318043),(922,74356059173766546995822742),(923,1008859098928291860),(925,1148541614736023735),(929,9482747976646218530880),(931,3252519),(932,33854018585804027250196524),(933,1769972931565568044),(935,1783483730447679532),(936,14499618272979467206722),(937,1819512527466643500),(938,1842030525603495980),(940,864760953148276789),(941,4169432590551452655652),(942,73753330465096332945629348),(944,9408924972110560551080),(945,8892344070555909496992),(946,4169432591651031146543),(947,569521334739154296395780898948),(948,77078245444448234050519202),(949,34156176199688194714189870),(950,92919873962033),(953,4685981958661636407358),(954,17614096554156082120646062487361650708),(956,14942340130748496445506),(957,14942268070955837972498),(958,14610298737421724516418),(961,3318097),(962,16711983319),(964,1031427681043259561),(965,140204578365590),(967,92368775725188),(968,125909182669013),(970,14905446628856040955950),(971,1026940575633997924),(972,954863736451006548),(973,77077913371533009093001388),(974,864771401797632064),(975,1143994578694602878),(976,1080981018557595760),(981,572010485164728352),(985,1035908187637710950),(986,1008886589873487968),(987,761189704510177296),(988,117110136438931),(989,10738630672),(994,1107986124788383891),(995,436899197472735261),(1001,8523287566048020906046),(1005,941314451910262888),(1010,572024227046481959),(1018,1008875592206434356),(1022,5172618633494152180603390147264674),(1024,132505447014536),(1026,869298093988085922),(1027,132506520756388),(1028,69825498619964),(1031,8486470663287281696936),(1032,7121168344774156394517),(1033,864791743903596608),(1034,15503909011),(1036,1121517267924459668),(1040,1121518367436087446),(1042,99515802632276),(1043,8032114009533835648090066039087132),(1044,140204444229813),(1045,8449478080004202217634),(1047,544992186539229222),(1048,15101190279),(1049,544996034964398118),(1052,1144051208844984374),(1057,1031424932129833108),(1064,7248289851),(1071,7423673912400549873440004898406470),(1078,1148524020133937302),(1083,571992890495205405),(1084,9408924972110761820336),(1096,125908377272456),(1103,77380661375799826956157078),(1110,9003038028203050582164),(1112,1117012568181407864),(1113,136347495407669),(1114,2150175606465101769137225524953132),(1115,53332018831392),(1116,66498779216027807061704836),(1117,132506252247176),(1118,1148518522441482390),(1119,292763116058705949),(1120,1148524020133838998),(1121,135254360244371),(1123,1116972980930379896),(1124,74357461319984127709347991),(1139,59377990410260),(1146,9408924972109620846768),(1151,69825297096763),(1156,8523413695980551848104),(1160,88515048603696),(1164,1099010815733571789),(1168,463924093772251215),(1169,8855473083358559150134),(1170,9150125528253511147552),(1171,51682885672982),(1172,59379802611780),(1176,51682885427219),(1177,1108016365720461478),(1178,130857387319462),(1179,572024230469492798),(1180,1153061708313116883),(1181,32040297805993102333558828),(1183,423386197419933718),(1184,135805055565988),(1185,1148539965200285846),(1186,17114521810),(1187,116558367064148),(1188,123709488226454),(1189,1112492474335928453),(1190,117112082702469),(1191,3959857188),(1192,15100723336),(1193,12953239688),(1194,495453140528439366),(1196,1035945575193837702),(1197,69820151979125755559075862),(1198,262472306053458114634320543810),(1199,9150598491986426708088),(1200,51682885673030),(1201,1148541614937571521),(1202,140202833838273),(1204,9076897063191639670932),(1205,82472499675200),(1206,140200014823574),(1207,140200014921878),(1208,8338793068526037368886),(1210,127008023134358),(1211,8523726942),(1213,292763115857379348),(1214,968383332164452484),(1216,138000857333908),(1217,869294245496037512),(1218,8523726910),(1220,116010624778388),(1221,572024229194113079),(1222,69825297129527),(1223,90719708946482),(1224,8486529217774857560160),(1225,82472499413020),(1226,81919253839900),(1227,1035927981732978822),(1228,869296994543542434),(1229,30240126828564),(1230,12282232967),(1231,136905774579798),(1232,117109263867956),(1233,92368976642100),(1235,1116974629257904180),(1237,262470492037476332793191841836),(1238,77077913330979720920457388),(1239,968374537145360519),(1240,1107986125593690175),(1241,140754602696880),(1243,1148522370866495638),(1244,5172633493308612027649046307143830),(1245,15100993672),(1246,104465886945415),(1247,11274821693),(1248,140202833797267),(1249,572019281996005438),(1250,100615448461398),(1252,752170961121763381),(1253,13758939272),(1254,1148541614467711169),(1255,16711983287),(1256,11342708886),(1257,1148522920622260386),(1260,954851638131720256),(1261,963858837386477632),(1262,1085473624411111560),(1263,163),(1264,125909182636167),(1265,9408852891972372971662),(1266,15101255878),(1268,69825498669118),(1269,116010759012502),(1270,118209782218888),(1271,468430992873914404),(1272,382843356084346909),(1273,140204444647617),(1275,47832917008403),(1276,631424986976067844019972448417),(1277,508960088569397265),(1278,544994935452770372),(1280,10134519894),(1281,1098981675319574661),(1282,1085473624411127944),(1283,67076719288349),(1284,62129185718332),(1285,16712122581),(1287,87970997764241),(1288,1121531560031060032),(1289,4169401061505434361873),(1290,12953239697),(1292,67623992074276),(1293,8523579452),(1294,1121527164602957921),(1295,16712122549),(1296,9482747966750613733440),(1298,77682671420237203461447816),(1300,12953239700),(1301,15369674915),(1303,29140413874205),(1304,16712106215),(1305,2271904730338006202848682145497134),(1308,67076719550524),(1309,144296838723723621971026709771024144056324),(1311,8855446084306689687696),(1313,32989040255012),(1314,25995041347460474903633926),(1315,508963939275997220),(1318,14905446628856040898589),(1319,17614238573116594006839822205619388460),(1320,34088551882790),(1321,9445818464106672947404),(1322,72846082535909922618753184),(1323,1121530460519268406),(1324,2292174757820739149429402396712989),(1326,135805055344773),(1327,8523710556),(1328,571992890495377446),(1330,436895898602479645),(1331,572019281996062768),(1332,9408663734191759048854),(1333,1080989267109191734),(1334,77077913371531361771659426),(1335,1153054011731607725),(1336,14647106643980540108804),(1337,140754200477909),(1338,1148541615004549255),(1339,1148555905367113890),(1340,35737685065760),(1341,67077793128493),(1342,572019279445590071),(1344,114905475416096),(1345,62129185398829),(1346,572010484694786101),(1347,59380138156052),(1348,9002875904114224939156),(1349,1040437078246555702),(1350,125908847075538),(1354,9445818464106740195533),(1355,81919790981188),(1356,76774685616783690067050544),(1357,1040433780048076967),(1358,67077793423452),(1359,67623992074260),(1360,3136216737647807332357),(1362,6174695484),(1363,50583239688252),(1364,436895897662758932),(1365,1098977826827509908),(1367,436900846605959197),(1369,572010484829167686),(1370,9798992004),(1371,69826572492892),(1373,1013430876867526816),(1374,100059920703542),(1375,53332622876704),(1376,1148553160883396798),(1377,9187302802008508219542),(1378,30240126844950),(1379,1098995421160382485),(1380,100061799948342),(1381,1031448573777313925),(1383,105565264281664),(1384,981902929958592674),(1385,50581561843732),(1386,125355600781421),(1387,11275083869),(1388,609121813219348758730610483232),(1389,311992929939422362203423604802),(1390,1144031964371361887),(1391,1148553160883421371),(1392,963823652343128097),(1393,436896998315434013),(1394,1143983580289343509),(1395,46732801359901),(1396,3837386691972967055367),(1397,125908041703560),(1398,11342708884),(1399,79171347292193),(1401,55313042229327946379411543),(1402,77078245453459833969107104),(1403,1108009217821393103),(1404,105557411733557),(1405,67626274054214),(1408,123151745523797),(1410,1076464776828543126),(1411,35737819324436),(1413,1153054011731583152),(1414,495453140528291910),(1415,1040435979809628329),(1416,572024230469492830),(1417,46734747344916),(1418,53331481591825),(1419,127008694296791),(1420,118210789040275),(1421,9002970490146122342452),(1422,1148555360443572417),(1423,495453140528439334),(1424,69824693108765),(1425,123709689569415),(1426,815232903663026213),(1427,1144046262788087982),(1428,314470321470415540720478142508),(1429,5704687645),(1430,139648111247486),(1431,572019281996062758),(1434,1098977826827403397),(1435,1031427681311695017),(1437,1153045213960839328),(1438,1148550411231936732),(1439,9445818456958974943392),(1440,67077793423420),(1443,16712122597),(1444,16711999717),(1445,1153045214430683343),(1446,8523395679381877997718),(1447,1040435979809603759),(1448,1148524020133937318),(1449,8486322021958314688646),(1450,16711868629),(1451,8855473099851636269140),(1452,1035945576267300947),(1453,1116974629257912402),(1454,1108012517093875847),(1455,117112082825397),(1456,124807187701924),(1458,124806717800596),(1460,1013430327111630998),(1461,1148541614467629206),(1462,4021845122213212553269),(1463,32040223973969267557703684),(1464,62870636617056572025143429),(1465,62126769283089),(1466,59379332644893),(1467,1031423832416747653),(1469,1040435979809628310),(1470,127007552766087),(1471,1148541614467727510),(1472,28412966863737468869582852),(1474,999899734335553686),(1476,6778691661),(1477,1148524020133961878),(1480,132506252263560),(1481,11274985525),(1482,633902378396380561943999946914),(1485,134705074331846),(1486,5050891988524009729511836433317985),(1487,12953510054),(1489,633902378211998707192077582498),(1490,126450682830909),(1491,77380661402821421431185430),(1492,17114259637),(1493,16712081633),(1494,1153045214095073440),(1495,6715051738727738425397),(1496,1121528813736173783),(1498,32989040254996),(1499,1148550411433287887),(1500,869299194304921649),(1502,117109263868038),(1504,106115020202153),(1505,824247802385203332),(1506,35738288914461),(1508,9372026978707803414633),(1509,8855464076159304409142),(1510,8855464092651978825812),(1511,1080990369707925609),(1513,8117526758669507674244),(1515,100616589467780),(1518,1148541614467588258),(1519,936857587298787463),(1521,486445941139406884),(1522,56826191711672146827321412),(1523,135255031472307),(1524,819701865049923605),(1525,490942942623146004),(1527,122060220784775),(1528,6678387953955746127964),(1529,572010485097168925),(1530,8855464099249048592480),(1531,1117015317564457080),(1534,69822679752751),(1535,1031439227391869092),(1536,9224371956933029675195),(1538,869298094457880736),(1539,631424987049895369756034728126),(1541,10805313564),(1542,14899929223),(1543,1026937276561793160),(1544,125352446664771),(1545,53332018855968),(1546,876604),(1547,69826572492860),(1548,12080971861),(1549,1035953269896061033),(1550,876636),(1551,15100723345),(1552,118211393142934),(1554,6174498845),(1555,9408965508355497582782),(1556,1117010915222388856),(1557,69827176046639),(1558,10804756496),(1560,127008492937426),(1561,30239858483222),(1562,59379802447925),(1564,6174548027),(1566,3837386693622905561120),(1568,3837386691975785865248),(1571,8523702366),(1572,69825297129531),(1574,130857387729111),(1575,1148550411634622679),(1576,468430992873545735),(1577,92919739514929),(1579,69823350923296),(1580,4501496501875354517541),(1582,486445941139210300),(1583,108312969494662),(1585,968379483134885942),(1586,7932955736241568268438),(1587,127008023158934),(1589,609133602644351443406569668711),(1590,118207567093831),(1591,69826370871355),(1592,9003020034147855515796),(1593,2576128490155799620174094575067180),(1594,1148544910854865062),(1595,454892702778236933),(1596,2271899778577775274351287710793772),(1598,132506520920197),(1599,616563357282479176532825481270),(1600,1148552611329007782),(1602,136347495702621),(1603,9408947493957323702462),(1606,127008492937429),(1607,67103315764164038528655398),(1608,127008023117960),(1609,1117025213370474616),(1611,75566940623003356736667826),(1612,67076719386653),(1613,122408425186410819356295234),(1615,125908847075476),(1616,1004420928095387712),(1617,140202162446517),(1619,127008962683049),(1620,53332622442525),(1622,999917327058518166),(1623,125906363785349),(1624,1108010317802823878),(1625,118211795656837),(1626,114362967720069),(1627,7248552027),(1628,1026937276561686660),(1629,74357461319984127709347974),(1630,13960265861),(1631,1026937277233332422),(1632,16040058974),(1633,8523395679379461947524),(1635,140204444647665),(1637,571992890495377430),(1638,1157565304919687264),(1639,123709958094993),(1640,98531513050719486512644174),(1642,92365486563345),(1643,55531511849020),(1644,463904850171019311),(1645,463906499438460975),(1647,12282282047),(1648,7674638256168252850309),(1649,292766964148076561),(1652,15905554492),(1653,140202431144134),(1654,6174761020),(1656,17181712591),(1657,1148554810150936802),(1658,67077457584181),(1659,140754200223925),(1660,16712081601),(1661,11275051093),(1662,382838957366747165),(1664,69826572509278),(1665,136905372270688),(1666,1121530462734712958),(1667,1035950524204638342),(1668,1121513419298078868),(1670,92368775749764),(1671,12148015237),(1672,11275526276),(1673,9076870067985174896847),(1674,119859452272786),(1675,136901949841589),(1676,508962289404616757),(1677,122060220809399),(1678,1080989266169765993),(1679,99516540919941),(1680,17114800369),(1681,4169450606599229276177),(1682,116009349562505),(1683,92369715363985),(1684,1187975),(1685,8855446076609906966663),(1686,4868370109736605151514842136494226),(1687,118208238518407),(1690,107761266991175),(1692,1080990365681393769),(1693,117110606307506),(1696,136901480038575),(1698,9371981942711529709673),(1699,1108003720128938134),(1700,136905171460193),(1701,123709689569413),(1704,69824693051421),(1705,118209648001171),(1707,53332421566496),(1708,50581897322528),(1709,1153054010859307168),(1710,123709353894021),(1711,1148555359906676919),(1712,1035883995092918293),(1714,35737685082148),(1717,1121517267790217349),(1718,69824693149725),(1719,9445881516150320775343),(1720,6510256195),(1721,1108003718115508390),(1722,1099004218328096973),(1724,124807321936022),(1726,1144014372185055295),(1727,549493036112338997),(1730,17114521813),(1731,8191210156572640805006),(1733,8486529200182671515712),(1734,436900847075991581),(1736,16711852215),(1737,35738289086512),(1738,140203236540623),(1740,127008761110663),(1741,1153054010859307228),(1742,1144046262788145329),(1744,123708817047688),(1745,59380137951261),(1746,8264573737319713398837),(1747,69826572509246),(1748,1026887242541228060),(1749,9445881521099398504670),(1752,1040435979809603750),(1753,47834460635158),(1754,32038674276312695781498884),(1756,9445881516150522241214),(1758,62129320009764),(1760,140203907621072),(1761,292763116192899092),(1762,382841706011574301),(1763,382841706145816605),(1764,680113367083835445),(1768,83018967064646),(1769,1080990362527146012),(1771,135252212474006),(1772,30240126771220),(1773,8264965586775809491040),(1774,69825162911797),(1775,1085491220154384544),(1776,8855473088856117289024),(1777,129757741752484),(1778,609121813218970449762962350100),(1779,123155436830816),(1780,10067542161),(1781,2576128490155799620174094440783916),(1782,8191286718314249896081),(1784,571992890830938144),(1785,1098995421161300116),(1786,35738289086496),(1788,1076417492459208774),(1789,16711868597),(1790,16711950529),(1791,1143983578947231797),(1792,1108007568553951367),(1793,1153061706366836926),(1794,299615645461909786437234368541),(1796,391858251249393671),(1801,572019281995767863),(1802,1099008066820260053),(1804,572010484829003831),(1805,572019281996030039),(1806,53332018757692),(1808,436884902144081949),(1809,215421516141055859897210675204),(1810,1148540514217754688),(1814,20272877106370138091793196425368715270),(1815,12752183462),(1816,69825498357789),(1817,67076383744045),(1818,1099002018432434381),(1819,391858251249369095),(1821,3099179117818564100100),(1822,1008923424519667808),(1823,1076480171736342663),(1824,1008859097451700277),(1826,14832099388),(1827,959366238378991749),(1828,134702456709255),(1829,11812544676),(1831,8264573726323926016020),(1832,8892344050210917433480),(1834,17114800321),(1835,125908511531156),(1837,67076383842349),(1838,53332153114644),(1839,136903493329060),(1840,69826371133527),(1841,954809304853487669),(1842,17114259622),(1843,17114800309),(1844,122060220457095),(1845,122060220211335),(1846,132504104542374),(1848,73752334192277772777603220),(1850,2576128491667288936085707345477676),(1851,14429986952),(1853,1148541614467727558),(1856,30830043577577798159613956),(1857,8486529194685113376822),(1858,1153045214564942029),(1859,1747451633954234372),(1860,1121532111934701664),(1861,1071983720276615337),(1863,2576128491667288936085707815362606),(1864,65894242622850078675615876),(1865,1008926177124515936),(1866,1153054010859184288),(1867,53332622712861),(1868,122060220588179),(1869,122106193731488467680346156),(1870,96768366002309),(1871,14429618321),(1874,2150173130585465956269840052797468),(1875,114362498449543),(1876,860240859504279581),(1877,4686022496006420889679),(1878,1040455773166313607),(1879,92365486825505),(1880,119687567288493311217205314),(1882,46733271146525),(1883,13960249489),(1885,14765695109),(1886,7248502869),(1888,436895898468089885),(1890,12953510024),(1891,53332018872340),(1892,11812544549),(1894,2150187977402165231818591191613446),(1895,8855464081656862548032),(1896,572024229798092847),(1897,123706333732928),(1899,10738622600),(1900,132505782591621),(1901,127008023134391),(1903,7932924201696448471150),(1905,117111747141780),(1906,7896071221203576725568),(1908,572024229798355023),(1909,1002768005627685544232784904196),(1911,761196301982818357),(1915,571992890495377456),(1916,135252212596902),(1918,14899929286),(1919,135802303979684),(1920,1035945575865442471),(1923,7248240693),(1925,62126769553453),(1927,32040297616812779986280454),(1928,2211045119104011747347490360803356),(1929,14905541226988472623148),(1930,2150170653798176453410861072367660),(1931,50583239622676),(1932,292768064666312721),(1934,67076048461901),(1935,508963939276161072),(1940,46733270949908),(1942,729663413110751364),(1943,76775866424604137023455430),(1944,572019281861812309),(1947,436899746758762513),(1948,1148524020133961863),(1949,963869836059918422),(1950,963870935705747542),(1951,963863238788849750),(1952,981897982155833478),(1953,123709689569486),(1955,9408965510005369061569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c3748c1700cd 0x2c1bf80d305f2 0x33c5a487ee86ff 0x4245da85a50016) (w 0x13441bf800b05f2 0x2c3ac806686ff 0xdfc3518a1f0dd2 0x5342d2868501a6)) (q (w 0x1a6c06688e881a7 0x238417c8a1b00ce 0x2c5a48697112a 0x336275810909a2) (w 0xbe45738a090fdd 0x304a1bfc4eb04fa 0x5740b587c3088e 0xdfc03b8b9d0242))) (q (q (w 0x150408487010b46 0x1a8c268800b1692 0x16940a680cd0912 0xe94122437f81a6) (w 0x1a6c31880671566 0x352435180cd06fe 0x336069814d0b4a 0x332069c0411489)) (q (w 0x1b4c25b414d9bf6 0x34c15b4245863e 0x2d32069c27d0572 0x332c53080e70366) (w 0x78c0c88d6486ff 0xc5407a8ab500d6 0x33cc36b84b70976 0x42413e868500ce)))) (q (q (q (w 0x196475686a30cb6 0x16a415e40679462 0x16b215ecb271b3a 0x1a1479782bd1392) (w 0x1b1c32c8b490016 0x2b9c3f642bd8212 0x28c432c827d143a 0x1b4c66143158212)) (q (w 0x16a474e838301ea 0xc542f88633048a 0x19c18f82bd0de6 0x196432d8ead0776) (w 0x5340058a310d46 0x3342d281090d0a 0xe5c2d2406793be 0x225a084c0cd1692))) (q (q (w 0x42403389df0a3a 0x1bac2984067819a 0x2d2432c806719f2 0x12240668a310d46) (w 0x3ec61040678b4a 0x31740c68a46819b 0x2d745be41098bae 0x34a468f857c829b)) (q (w 0x2c943ad418d82d6 0x1302122c4eb0bae 0xb9c70e406780ce 0x55a15ec4eb17ca) (w 0x32f20abc08f0696 0x2d741e543159a96 0x54748434b8772 0x12402a85aa802b))))) (q (q (q (q (w 0xe5e4df883e8093 0x22541ddc2ff0fd5 0x28410980888983 0x647a04089814e) (w 0x232425c40a1803a 0x6400a40a79962 0x22543538c98802b 0x17e43b542138fd6)) (q (w 0xa4e149848089a3 0xa6a240c5331d25 0x9f443b8a1b026a 0x1bdc1ba451d85fe) (w 0x25440b7830886eb 0x80c4e843098016 0x15d63ac88928a63 0x166c101803716a5))) (q (q (w 0x5bc57689d101f2 0x1db22bec06700ee 0x168e5978a670366 0x169624281050975) (w 0x168e6de81910b45 0x198435180771449 0x398446745a9968e 0x17322d5cb57119a)) (q (w 0x3b2451745cd89d6 0x173429887eb06d2 0x2974351878504fa 0x31fc7304369968e) (w 0x61c4e7836910fa 0x2cac3f643698f0a 0x16ac1b4800b0a63 0x15f40338cf90f0a)))) (q (q (q (w 0x2cac3f143698016 0xda42e6c8930b57 0x12321b4c5a90016 0x11c404f84d50af6) (w 0x227414a8dfb112a 0x11c40e644d589d6 0x2254288800d039b 0x3644e80671136)) (q (w 0x15de080857713a1 0x2bb476b80370f39 0x168455f815d09b2 0x1a7c32d80770aee) (w 0x3434384eb00ce 0xde2be88971126 0x1a9c59482f10d85 0x15de447850d09d6))) (q (q (w 0x37ac43a8c630c05 0x1b3c447889d062e 0x226c2f185e10aee 0x135400586a700ce) (w 0x1afc2868513001a 0x226427586a7006e 0x15f444b889306d2 0xde7988186801b)) (q (w 0x3ba455b84ef0d59 0x135635385b70ad6 0x15f446788d5114e 0x39da2bbc06711a6) (w 0x144436d45a980ee 0x180e27585a911c2 0x180a26ac5f309a9 0xde0068369006e)))))) (q (q (q (q (q (w 0x23ba301c1b3165d 0x168e03388f10b46 0x2d5c4688e1b0aed 0x33e42d1803711a6) (w 0x19c1b4800d030e 0x3c0465c400d8afa 0x392c0f281a10d62 0x212201bc07700ce)) (q (w 0xc6402d43699a0a 0x2564008860680b7 0x34243318d25143e 0x15de1bb839900ce) (w 0x15dc0618b071345 0x21143ff89cf107a 0x2dcc4294577894a 0x119e23384650f7a))) (q (q (w 0xb520d4c2150351 0x159c2b084590a3e 0x1a3409845a3975a 0x120c2998c008c0f) (w 0x1826503800a8a67 0x1b243b18e9505a9 0xf0230ac34f1da6 0x1484098415382a6)) (q (w 0x3062098c0670d06 0x35c55a46179052 0x1ef40c68d291a3e 0x37f442487dd02c2) (w 0x212a310cc1902ba 0x2b742758ab70f0a 0x214c30b88570a96 0x37f442484eb19f2)))) (q (q (q (w 0x19dc4f946178c42 0x349a310c617108a 0x5843de8d29177a 0x21146fe88490fba) (w 0x1822312c15d0c2e 0x38040828ab51966 0x2b74410868708fa 0x1f74279854b0a12)) (q (w 0x189442b86a71092 0x185c4228dfd0c42 0x10241db8ea6820b 0x11f46388499177a) (w 0x361442b46098726 0x163c2f0877c8c2f 0x3140658e370e16 0x2ed436286490d52))) (q (q (w 0x9f4182843b0d86 0x198c4fc81208c43 0xf4c3dc8d250afe 0x1ffc5f8884b0732) (w 0x214c279810510aa 0x2c136862087a7 0x213c420885307a6 0x24822bfc0c309e6)) (q (w 0xc1431086c30c92 0x306c4f7462589e6 0x9840c881a71096 0x189400585a7055a) (w 0x31c424f84d70712 0x1b7c42686630cca 0x15fc3778dab1ade 0x15043ff884f1082))))) (q (q (q (q (w 0x69e061810510aa 0x98633486b318e1 0xcf42a080c3034e 0x5b40bf83d2834f) (w 0x376400589a304c2 0x12242a087ff034e 0x15fc6ec417f867a 0x19fc36f800b0dde)) (q (w 0xcf40bf86550cae 0x1b0c20c8afa82ff 0x6320d3c3050c42 0x1ef40d3800b1346) (w 0x14242a5854902c2 0x13cc30b884702fe 0x215c42788410912 0x2c4c061832a82ff))) (q (q (w 0x11c4595800b02da 0x98607d8a28831b 0x6344238b2b073d 0x2a0bfc17f108a) (w 0x69c0ae87bd00e6 0x21042a585491426 0x1322039c4f3109e 0x11c478e86bf0af6)) (q (w 0x192c2c982ba831b 0x1146d98025031a 0x13ac01c871b1cba 0x5fe0bf87dc808b) (w 0x20f40c6c53b083d 0x1b145658ad48577 0xa4410b878f108a 0x5c40e58b2b060a)))) (q (q (q (w 0x21b44608d790e6a 0x3e45c289b90016 0x5740b087bd0482 0x1b7c37788530ffe) (w 0x28520b8c68f066e 0x154422387bd01f2 0x1b7c377885302e2 0x2a0b8c3370d1e)) (q (w 0xb9c18281cb9406 0x1a9443686c317ae 0x5c60b886570cd6 0x19240658b81095d) (w 0xc1413d86c30536 0x2ea407c800b10da 0x2b5c41e81710a12 0x37b20b8c2bb108e))) (q (q (w 0x5c43ee42178a7a 0x215a0b8c85702fe 0x15940b888490a5e 0x5c442488570de2) (w 0x118409582d482ff 0x211c0bf86f10812 0x21540b888490036 0x211c2d18857020a)) (q (w 0x1bc408288550036 0x4ae42b81711092 0xcf4701841512c9 0x5fc0b888490de2) (w 0x3b4c42b812b108a 0x4ae0b88849069e 0x211c00d86151089 0xfec08288550df2))))))) (q (q (q (q (q (q (w 0x3c740d5833882e3 0x46a0bfc4eb0d4e 0xebc0664241977a 0x17646a9878e819b) (w 0xaee005816d1a1e 0x5c4424812b1c62 0xf940bf432b8fba 0x211c01c8ab308e2)) (q (w 0x5c4424861b0656 0x5fe095810510aa 0x132c12888ff1355 0x213c420884715ba) (w 0x1afc361820b0d8e 0xc9a195c12b0d4e 0x1f7219cc2cd1bd6 0x15ac6688b2905e6))) (q (q (w 0x1424646884d1836 0x1d442b987710672 0x186c427884118f2 0x82c095810510aa) (w 0xbce0bf8845094a 0x212c6068bbd1cad 0xbcc12885e10a12 0x1b0c0bf88450656)) (q (w 0x1a9c0b888490d7e 0x33541ec42f38256 0x23fc11a874b0f0e 0x27a44bb854b0a92) (w 0x82c30d884f0a1a 0x5c442486bf0d86 0x1522195c12b0d4e 0xcac17985e90a26)))) (q (q (q (w 0x2b5c09581711092 0x2132179c1711092 0x3ec15d8c671c0a 0x215417988531082) (w 0x2b7403942bb820a 0x214c36382bb108e 0x1f74279812b05e6 0x3e44ce824080e7)) (q (w 0x1ce0b68073107a 0x212c2eb84030fb9 0x3aec5e98c9f0016 0x214c09587ff082a) (w 0x1cc4248bbd05e6 0x2c18282b48483 0x1cc424812b0d4e 0x343c3dc878e856b))) (q (q (w 0xaec15a87dc8577 0x1cc424817b0482 0xad60618dd88483 0x21240bd85d90481) (w 0xed4053407380e6 0x313430984390d22 0x41442a8d1d1a72 0x29e09586c705e6)) (q (w 0x43c23c84850f1d 0x29c05c8cbd0ffe 0x10e421783df07d2 0x1a44626856f0c26) (w 0x1b1c68e8d39076a 0x41442a812b05e6 0xd6c2538a4c814f 0x2152087c6cb1c42))))) (q (q (q (q (w 0x377a120c84d00ce 0xaee424816f082a 0x30c5de803f1095 0x24c1cb800b035a) (w 0x35f419082d70466 0xb541668763107e 0x1424297852310ae 0x5bc42788410576)) (q (w 0x15bc70a403f9092 0x17542eb884b0cf6 0x1f741cb8b208127 0x331c32d89448577) (w 0x201c35c8c9685af 0x9ec63281cf03ea 0xc5c150829b0322 0x2ed441e810d06ae))) (q (q (w 0xbe434383e300ce 0x30c082883f05ae 0x3abc33b847d1be6 0x20fa0e7c105107e) (w 0x21120fac1051d5e 0x20fc17c81cf1012 0x73e16b8857020a 0x73c16bcdfb0015)) (q (w 0x1c0467b8c18839f 0xcae2a081050d8e 0x32b425c80590969 0x11721cfc1011a36) (w 0x349408e87dd01ba 0x3ec25f87ff0f1e 0xcac42b8945090a 0x18220e7c1cf108a)))) (q (q (q (w 0x73c33b83e30a82 0x37cc3318a1e839f 0xcae4d0800b0cee 0xbe41e9c4f315a5) (w 0x13a40f9883c87b3 0x21042a58eb10e16 0x215c033884d109e 0x13cc06280cb0f56)) (q (w 0x3b8c6f9846f0fba 0xf8e33b83f30186 0x20fc1f183d90fb9 0xcac7578847020a) (w 0xcae0e78105107e 0x13ac3d58e6710ad 0x73c423832b108a 0x21145c9800b03ea))) (q (q (w 0xdec25841cf8656 0xdee17c8ad28657 0xf6626780cd05a9 0xf621f1c5dd0d89) (w 0x165416a43d9839e 0x1eac42b43f38c16 0xa36146800a87f7 0xd74114897b0ee9)) (q (w 0x345c6be422986ae 0x3884082883f062e 0xfca20cc105107e 0x20fc34186e71d52) (w 0x211c42983fb020a 0x15dc42543f38fba 0x20fc5958c350bae 0xe5c1f98847020a)))))) (q (q (q (q (q (w 0x73c56b81f5020a 0x1fa1fdc3d90fba 0xf8c2a5850b0a1e 0x210420c8ba9107a) (w 0x211c082883f109e 0xe5c1f983fb0016 0xf6456b81f50fba 0x29ca0e7c105039e)) (q (w 0x18aa0fac6890de6 0x28621ecc5fb1856 0x75c1ae8cf503fa 0x1bc423041d785ea) (w 0x13dc09d43e3939a 0x66e0cd800a8277 0x2a153c2a70015 0xaa400542ab8556))) (q (q (w 0xc2e185800a8553 0x2a186c30d0015 0xab400540e181c2 0xa96152800a855b) (w 0x2a06bc0d70015 0x37400540db81b6 0x38e071800a81bb 0x2a1f9c6790015)) (q (w 0x19f400543fb8cfe 0x6860d0800a8833 0xc4a144c2890015 0xa2c0054313852a) (w 0x68e0d1800a8517 0xc3a0d8c2950361 0xa8c005430f852a 0x107e4c1800a8547)))) (q (q (q (w 0x2a21cc9690015 0x252c005445d944a 0x11e65c5800a88c3 0x2a253cba90015) (w 0x2aac00544af96be 0x12d6544800a8963 0x2a265cb350015 0x2d8400544cf96ee)) (q (w 0x148e5b2800a8a1b 0x2a2bbcd0f0015 0x2094005457f9946 0x1656723800a8b27) (w 0x2a2d1c8ad0015 0x32cc00545a78e2e 0x18264a6800a8bbb 0x2a305c8430015))) (q (q (w 0x16cc0054615966e 0x189672f800a8b67 0x2a0edc1db0015 0x3bfc00546279052) (w 0x190e657800a8c67 0x2a323c8bd0015 0x2dec005464f97e2 0x19664d6800a8ca7)) (q (w 0x2a32fc7890015 0x2b3c005466794aa 0x19f6587800a8cf3 0x2a33fcd3b0015) (w 0xa5412346859e72 0x194614a8650848f 0x72204ac2950129 0xa540d641c9852a))))) (q (q (q (q (w 0xa5627d800a835b 0x2a27dc82b0015 0x262400546999302 0x7e60fc800a8d37) (w 0x2a16cc2d90015 0x3cec00540318062 0x13e027800a8d5b 0x2a08ac1150015)) (q (w 0xeb400546b99782 0x2d605a800a875b 0x2a122c2450015 0xdc00542bd857a) (w 0xde23180a88017 0x118e46d806711a5 0x158a0b8c34102e1 0x13dc20e43418ade))) (q (q (w 0x5d40188aec8ac7 0x1aee13e81c88063 0x2572018c87d0062 0x1a9c36782cd084a) (w 0xc601888468d83 0xa860688aa10541 0x2334365cb2b0839 0x1bc32f88468da7)) (q (w 0x2c7c28488e1170a 0x238c2dd85f31a02 0xcd416286530366 0x5d440d84790822) (w 0x1b12329c0310da6 0xc9a36bc2e70ac6 0x18a420885f912ba 0x301432b824b163a)))) (q (q (q (w 0x22ac47281cb08c2 0x5d401882890562 0x1b5c75e8b890a82 0x233436985d70b7a) (w 0x1bc405b841088c3 0xcd479e836f08c2 0x194c46685d70dae 0x3ca219ac1750062)) (q (w 0x133c173841d0186 0x238479e84190396 0x1b4c1448653066a 0x199a0e5c031119a) (w 0xc40e588e90d96 0x72e40d88cd02ea 0x211a19ac8df1aba 0x46c08f80d91e7e))) (q (q (w 0x237c0e58335138a 0x23aa19ac34f13b6 0x188219ac3350bb6 0x69c2a4446189e6) (w 0x1b0c2e584610a1e 0xc14158800509e6 0x11865b987d4834f 0x133e35a828b0ce5)) (q (w 0x181a2edc44d1e85 0x15946ad85db162e 0xbb417e46078a4e 0x188629d8efc85fb) (w 0x1a4425b866d1b29 0x2f7c6a344b7876a 0x277c1c14629876e 0xf82329cebb01b2)))))))) (q (q (q (q (q (q (q (w 0x18a475d80d913be 0xe4c23e8e350caa 0x621c9c23308b2 0xf861db894916d2) (w 0xe046a381130795 0xe4c23e80e50ca6 0x44e4ef80d91d76 0x12641c080ff07c1)) (q (w 0x3644ef81130caa 0x44e1c9847d1d76 0x126c1cd89df0701 0x44c24e865501ca) (w 0x136a072c39308fa 0x7428f83d70176 0x195432b8af701ca 0x11f41c98113093a))) (q (q (w 0x13f416f801c8177 0xaa00ec0bb09fe 0xae24b83c71cd6 0x8fa072c0011141) (w 0x2e6c015849f0736 0x2842ed8ad10a4a 0x13fc27e847d13be 0x3c4200ec01d0176)) (q (w 0xae50d80b707e2 0x2ee49f895b0965 0x2362089cd0111b1 0x1f6c2af423f956e) (w 0x14242eb823f09ba 0x5bc46885b70226 0x44e2c88b5711b2 0x2dfc1d28df91271)))) (q (q (q (w 0xb7e376852716d6 0xe0634689390975 0x141c61280271b69 0x21f21c9c5d717c6) (w 0xaaa1e3c87b003a 0xaba1ebc6550cca 0x203a157c70d17d6 0x10743fc43e18512)) (q (w 0x211c02788e888b3 0xfa428284a8809f 0x10244b143e987be 0x37c224bc527139a) (w 0x19dc66388ed15c2 0x72c46f4499919a 0x11e224dc48909d6 0x15f44234479938a))) (q (q (w 0x3cfc22e449d91d6 0x12ac3e5445d8b66 0x29846fa81b302ca 0x117418f849d11be) (w 0x198434f445d91d6 0x1176475867508ba 0x282c4668a850b7d 0x127e475849d11be)) (q (w 0x1f2c0b284c106b1 0xd6644a824b04e6 0x11741ac84890015 0x225418f86c70e02) (w 0x2e24e88df11d6 0x3842ca8a010b45 0x199432a800b119a 0x1274380845d093e))))) (q (q (q (q (w 0x1262005c8950d8e 0x1c0400582f9150a 0x2254475849d11be 0x2e47586a30d8e) (w 0x23321acc5bf11d5 0x1faa22ec8eb1416 0x16c74344999b8a 0x3440698a43093f)) (q (w 0xd6413e84988953 0x2c475899f08ba 0x103c1d1400b912a 0x3504561802f04d2) (w 0x34644748d2101f2 0x3924466895909d6 0x1dc47085bf0cba 0x206c4e7869f1416))) (q (q (w 0x225424e88df00ce 0x23ac005887d0d12 0x22ac47284d48017 0x127446f806711c6) (w 0x1bd447486eb11da 0x238435188eb0016 0x2d4a1acc8eb168e 0x280407b8f3f0252)) (q (w 0x1a2403389d101e2 0x2c0b6835911d6 0x122c70e400b908e 0x4a6275837b05f2) (w 0x206c1738eef00dd 0x2bb44c78de280df 0x17542eb88e10d76 0xd66474827d1a46)))) (q (q (q (w 0xd6430a8f1f11c1 0x266446f87cb088e 0xdac378824b04de 0x48c474806f06de) (w 0x1be476881b067a 0x238432780c31e2d 0x76c1d68477119a 0x237c173800b1036)) (q (w 0x22137c2e71dde 0x10ec36286ab0bae 0x1bc413740098d86 0x1bc12d837306d6) (w 0x23b419e812311d2 0xeb465386ba80df 0x16ec2de88e311c2 0x206c09188e900de))) (q (q (w 0x1be476833d0016 0x9be0618dd90fd5 0x2a62037c06f108d 0x237c4de808b13c6) (w 0x57c0b183170f96 0xd3c1ae835502ba 0x1ab43f58a0118a6 0x3cfc0d183bb01ba)) (q (w 0x3cfc62943598b66 0x7721d1c1a30b66 0x1faa12ec25d067e 0x9743e5835d02be) (w 0x3cfc1dd881b01ce 0x9ec305887d0b66 0x10641ac82ab0516 0x45a12ec3a30346)))))) (q (q (q (q (q (w 0xd641d1825d1222 0x211c2d98f3f0776 0x206c1d6884684bb 0x211a12ec25d112a) (w 0x22540b6833d0246 0x884054412391d2 0x152c28782e08153 0x211c42483970fba)) (q (w 0xb8618287e08443 0xddc5158d251121 0xd6618283d2867f 0xf2c205842b0029) (w 0x19b41cc867b0b0a 0xddc5158d2508fe 0xecc0504015867e 0xe643c884ff1646))) (q (q (w 0xddc55a8065151a 0xcfe33d80150c1a 0x2ad419f842b1a55 0x102433d860d06ee) (w 0x1941e58015151a 0x19ec3068377156a 0x1941e78399002a 0x18341cc8377156a)) (q (w 0xe0a1d1c0150cf6 0xe0e1e783c500ca 0xece3f583531129 0x1eac3f6835312d5) (w 0x78c12580210766 0xc5c1a1815d03ca 0xcc4736815b02a6 0x119426e84af0912)))) (q (q (q (w 0x102400c84d3099a 0x19ec3068383089e 0x545468a2b06ee 0xedc029805900ae) (w 0x1940f083a30796 0x5740a943318732 0xedc19888490aa2 0x7841e584cd09a6)) (q (w 0x10f426e80650032 0x113c2328a8d0812 0xddc33d860d0706 0xe6400a83a31456) (w 0x641f685028033 0xe8c1c1840908ca 0xddc00a8a8d0c1a 0x561cc867b1456))) (q (q (w 0x247a00cca1b11f5 0x1faa032c7f91c62 0x1984643415389e6 0x33a42c441e18a7a) (w 0xc9e12883268663 0xaaa1a9c3970d89 0x2c3425640db81b6 0xdde28785f5074e)) (q (w 0x1f740b188410441 0x13cc110c849107e 0x9ec4db43838a82 0xe8e039883e8733) (w 0x37c02f808d0111 0xf7c3ff83bf02f2 0x5e4090805f88aa 0x1a4688811a8113))))) (q (q (q (q (w 0x17e0bc805f0112 0x31ca044c6ed1b71 0x215c50d84f909ce 0x214c12983170112) (w 0x2dcc0af808106ae 0x2104427883f072e 0x1ef403987dd082e 0x150401f405f80be)) (q (w 0x187c3ee403f80be 0x20fc20a852f199e 0x17c01f885300e6 0x1424680884c8113) (w 0x1bf405b855d0126 0x105434b808910ae 0x17c01f8853072e 0x119c3ee403f80e6))) (q (q (w 0xfe039883f007e 0xe8c1a783830fb9 0x17e01f8849094a 0x215c02f8d85108d) (w 0x1cc71887dc80e7 0x185a039c03f1092 0xfec58d83971436 0x11f401f884900e6)) (q (w 0x384130805f108e 0xfe039805f108e 0x154416e841b1d2d 0x17e27986c30d52) (w 0x21346c88e131079 0x2154082883f00ce 0x1bcc6cd4073807e 0x214c722803f10aa)))) (q (q (q (w 0x2154082839700e6 0x19dc6824073807e 0x1ce039803f10aa 0x215403981cf1091) (w 0x263442b4073807e 0x1cc2848105107e 0x14bc41e803f10aa 0x21540e7884900e6)) (q (w 0x224424408d807e 0x22601f8855039e 0x215c68081f510a5 0x19c426808d0112) (w 0x73c42480730a12 0x16fa01fc03f10aa 0x2943ee40738d12 0x23601f88450113))) (q (q (w 0x213c34083971435 0xfc422834f1082 0x24c67d8e5a8127 0x211418d83210d4e) (w 0xb344bb85fd007e 0x5e60bf883e8127 0x211468088530126 0x23441f4093807e)) (q (w 0x3a12046c0930256 0x149c6cd41f58a4e 0x8245a582d484a7 0x1a342c881f504a6) (w 0x1ef42938cce83eb 0x214c41f87dd16e6 0x23442481f50dda 0x7d604988570256))))))) (q (q (q (q (q (q (w 0x94e34186e90d39 0x7d4423801b10aa 0x24c42b808d1092 0x3132046c03f108a) (w 0x1b32049c12b1982 0x21242758a5f0c3a 0x24c42382cf0036 0x5fc09588530d4e)) (q (w 0xfc422806710aa 0x1c6c0218ec68127 0x6c42483830252 0x19c42a884708e2) (w 0x10e41f803f108a 0xfc42280891091 0x2344268093107e 0x32ec1ca81068113))) (q (q (w 0xc540a683c50f1e 0x15bc3ff8b170bb6 0x32ea083c3b50d22 0x5e34880171632) (w 0x3b640168bff08d9 0x32f41e58451085e 0x38fc0a6417f873a 0x5c0bf878f0696)) (q (w 0xed462686910ade 0x41c0444017820e 0x23442680930086 0xed42b789088087) (w 0x33ec4224017802e 0x101441e4089807e 0x18aa046c317064a 0x3b4c55d843d1772)))) (q (q (q (w 0x24e4248317107e 0x24c6be869518d5 0x1d4c64d83170a12 0xfdc6d382d1011a) (w 0x1424420884f0be6 0x1b0c10582e70d8e 0x1ef2046ca5f0d4e 0x12540b280c31d3e)) (q (w 0xff43c98519116e 0x17943a583d107aa 0x20fc61c84a5109e 0xfc422885305e6) (w 0x214c179883f1da2 0x1b0c52f820b011a 0x10c2b986a70112 0x211200bc017109a))) (q (q (w 0x29c046c03f0576 0x35d45684017802e 0x162c01683cb079e 0xe74241866d0cb6) (w 0x30341c2402d8ffe 0x14243ff8485005a 0x5c42b89450086 0x13ac0958220802f)) (q (w 0x10c00d88490a22 0xfc4228017108e 0x73c1298848802f 0x215a016c01710aa) (w 0x2154082802d0576 0x5e01f8845002e 0xb652880410945 0xdec13e843b0951))))) (q (q (q (q (w 0x192c21d404185f2 0x24e18f8e208087 0xbec1758bfd0889 0x35f40498a5906b6) (w 0x1b1c420884f107a 0x2114557851317e6 0x1402049c163007e 0x29e2a08017007e)) (q (w 0x21320bfca970559 0xda435380671622 0x212400d88550cea 0x7d601f8845014e) (w 0x82e2388f1d0991 0x1a9c00b84dd0ae6 0xda40fa85170a2a 0x211400d88550cea))) (q (q (w 0x7d60538849007e 0x21540fa8bab10a5 0x212401f88450036 0x391400b41f5814e) (w 0x215c0b7860684a7 0x211c053884904a6 0xf6a129c39703ea 0x41c00b839f0aa6)) (q (w 0x7d442380a71092 0x156c67e82d8820f 0xe5c083883d04a6 0x211c00b803f108a) (w 0x1f74053884903ea 0x5ec59582d8802f 0xfc42287dd002e 0x29c42481f5108e)))) (q (q (q (w 0x230c6868cb8802f 0x3872053c017007e 0x13ac17c8c3516da 0x34742db8240820f) (w 0x7d642980171096 0x388c493850f0089 0x2eac42a40459cba 0x12941a782210036)) (q (w 0x1f7401f884509ee 0x88601f884502f2 0xb3c42a810506a5 0x88442981f50bae) (w 0x5c42584a509ee 0x7d63ee803f108a 0x5c42583971411 0xfc42284f7020a))) (q (q (w 0x340a082c8530fba 0x29a082c105039e 0x306c34883b507f2 0x21540fa8847002e) (w 0xbcc04640a7820a 0x4045d3883c811b 0x211c34683970d86 0x15ac16f80e703ea)) (q (w 0x366c4268c1b09ba 0x23442b85270ec2 0x211c00b884b05e6 0x73e082885503ea) (w 0x25d42a883e10125 0x11bc4a280fb10ae 0x13b40fa8847091a 0x1f740b1803f108a)))))) (q (q (q (q (q (w 0x215c64d810e8127 0x21344aa85f10702 0x3ec25c83a5076a 0x1544284843d014e) (w 0x212c420884f014a 0x13b40fa8847002e 0x1f740b1803f108a 0x24c1c581cf1092)) (q (w 0xfc42280171096 0x1f7409781cf1092 0xfc42281cf1092 0x29e01f884502f2) (w 0x43e01f81791089 0x1bb44df8b2110ad 0x29c3ee803f108a 0x1aa456d40a7821e))) (q (q (w 0x26fc36180a50aa2 0x4bc049838b011a 0x29c42484ed02c6 0x212c420884f021e) (w 0x1f7401f8845002e 0xed44f2403f83ea 0x212c4df8a08811b 0x22401f8853002e)) (q (w 0x20fc1a8812a8113 0x215401f88530112 0x5c42587dd020a 0x96c00bc84f1082) (w 0x2262178d12807f 0x3b32049c02d1d01 0x1e13e8007015a 0x29e07082890b45)))) (q (q (q (w 0x2b619287e514a1 0xfdc63783211ce9 0x29ec2f98da71a02 0x19f400b41058d4e) (w 0x17f428b8428821f 0x9ac49b412b8bd2 0x67c00b41798be6 0x73e56386c2833f)) (q (w 0x5a0fac65f002d 0x29b400b41c5838a 0x2a6c27d42218a4e 0xc7c1c3407580ea) (w 0xc941038e9a8483 0x96e275887a84a7 0x3cda123c27d048d 0x6c43e4261888e))) (q (q (w 0x39ea135c87f10f6 0x1c400b42ad876a 0xaee2be801680e3 0x5a167c12f0fd5) (w 0x5ac6f642d19d16 0xb76037887c85ab 0x23320edc1db002d 0x1f2c22381db1d82)) (q (w 0x5ec4ed81770fd6 0x2254476812302ba 0x3740a9864e85bf 0x1bc43e833508f2) (w 0x238400586c70246 0x28020a9c89504ba 0x38408d8121022a 0x126c55b804e822b))))) (q (q (q (q (w 0x13e12e88e10016 0x54e47682df02a5 0x54c02781db1199 0xc2027c541069e) (w 0x237c4ed8335022a 0x5a018c34f009e 0x79c00b404f8342 0x54e0cd8016822b)) (q (w 0x5a0cdc063002d 0x68c00b41a1838e 0x35c14682aa8347 0x63e0c78f2c838f) (w 0xc40edc5a9002d 0xb7e04588c68063 0x1b606e806d0239 0x5a0eec1dd002d))) (q (q (w 0x7e400b41c18382 0xbae576801683f3 0xcba0c4c189102d 0xc2c186801713be) (w 0x233a179c16d03f2 0x5448142fb802a 0x28a414a81f08617 0x15b40fc82f306ce)) (q (w 0xe4489809e83f3 0x7e60fc8016852b 0x35c55a859b002d 0x2012179c1f901ba) (w 0x9c44ee82a38546 0x7e41a780e50d72 0xc364ef801700ee 0x245a192c5bb0071)))) (q (q (q (w 0xa5404f8627001a 0x7e40708031069e 0x189c0068904813f 0xc9404f85b71206) (w 0x7e40708031069e 0xc344ef8017075a 0x189c11f88dc813f 0x233c23b830d0c36)) (q (w 0x277c1d688d105e6 0x5c0fc80e1013e 0xe4c3b2887a847f 0xd4446e82ef0d0a) (w 0x16dc2b5823f134e 0x233c46a88d108ee 0xc3455a809f132a 0x3740238017075a))) (q (q (w 0x277c0fc80d701c2 0x2c4c3f7409f85e6 0x11c40fc80c300ea 0xc400b8063083e) (w 0x1d41d688fc80eb 0x2ad41fa85bd002e 0x7e406b80dd13be 0x1d6018801b013e)) (q (w 0x1ae403b82a303cd 0x1d400b89df04e2 0xeb4248407583f2 0x231c41a80e103cf) (w 0x24340fc80d701ba 0x1d603a8017013e 0xc403a8295002d 0x1d620685668063))))))))) (q (q (q (q (q (q (q (q (w 0x234c0c481e70b25 0x5c04f81f901c2 0xb4c3d940318062 0xc403380dd01ae) (w 0x1fda018c09f03f2 0x1fc43f687fb1c36 0x395435186f50dee 0xc46a8809f80ce)) (q (w 0x62415d88fa8313 0xc404f8a651caa 0x1224006409f88e2 0x16840c88dbc8313) (w 0x1bac3a1865b120a 0x62435180770d3e 0x1a1c033834f0f0a 0x61c34b809f0016))) (q (q (w 0x22320c4c0170562 0x135443f41e787b6 0xf6c441888106ea 0x60403380470f0a) (w 0x61c0c48e5503ce 0x5b434b809f0016 0x1a8c0068a20813f 0x3604f834f002e)) (q (w 0x198c30686030129 0x5403b86771416 0x23ba04ac031001a 0x542f980951cc2) (w 0x345aa800b1bfa 0x73c5da40958d2e 0x62600a8880813f 0x305a04ac095002d)))) (q (q (q (w 0x23f401881cf860a 0x19c04a800d002a 0x61c03380950fe2 0x79e1828da2812b) (w 0x4844a980df1659 0x254006867713e6 0x36451441f982da 0x18c035879f165a)) (q (w 0x19dc4f9801703f2 0x18e04a800d801a 0x5a04ac1e3002d 0x20540c741e3940a) (w 0x380c749418f894a 0x207c1318b0b11ea 0x1a2c19e86dd0d66 0x29420fcc6ef0c0a))) (q (q (w 0x14e42404195832a 0x98e0118e3a847f 0x238a14ac4a3005a 0xd2408742a380ce) (w 0x1ed40b1801e821f 0x1f5400d87c8803f 0x5744ce42ef8f96 0x37406b8ab485e7)) (q (w 0x1fb2179c2f300fa 0x1a457787cd02be 0xbcc0ae80dd022e 0x37a43e6406981f2) (w 0xbcc07c87ed02be 0xcbe6b688ce861b 0xcba19ac9af002d 0x23ec3f6830d01c2))))) (q (q (q (q (w 0x1faa186c2f3094e 0x265406184d91cba 0xbcc0ae80d7003e 0x5a00fc16300d2) (w 0x5940b182b10f6e 0xcd200fc30d003e 0x70c00b40698512 0x178405589fc8387)) (q (w 0x17f4747802a85e7 0x1a9c36782cd0bfe 0xc3635b85328057 0x8fa098c6e90261) (w 0x2044018423f8a52 0xb0633282c0866b 0x8221a5c5cb0ca1 0x14dc25b42098d1a))) (q (q (w 0xd6e6eb873486a7 0x19e21b3c067180d 0xfec58d43698062 0x2c61be80b086eb) (w 0x13421bec5c71465 0x5405343818bf6 0xe0e5ad89a6814f 0x2ca1c9c5b910bd)) (q (w 0xe9c09540b38d4e 0xe5e2dd8af28257 0x5a132c265002d 0x67400b426984d2) (w 0x9c61388016833b 0x5a139c273002d 0x1dc00b425f84be 0x1ae035801680ef)))) (q (q (q (w 0x5a0dec1bd002d 0x77c00b41a5834a 0x5e0f2801683bf 0xf2a0f2cc470671) (w 0x54449433980ee 0x70c3ce439f9132 0x121c6b243a390ea 0xe9e144867e874b)) (q (w 0x154420d83f104b1 0x2ad21d9c54b075b 0x174a1ddc06b098e 0x1dc00b43bf81f2) (w 0xf2e03b8094878b 0x5a21e8c4651921 0x5a604a8db1033a 0x2ad21e9c6951ae5))) (q (q (w 0x9cc01b43d58386 0x150c1ec89aa806f 0xf6635384ef0a26 0xf7e03380631135) (w 0xf86134825f03f5 0x3bc39e80030331 0xba417a87130e1e 0x6dc14d829d0f2a)) (q (w 0x9f415b80d30572 0x3be2758c348007 0x7fa0ccc0770231 0x5220dbc1a5073a) (w 0x1dc1e641498022 0xa760e28b5083ff 0x2ad215bc0d90235 0xba676b811f01fa)))))) (q (q (q (q (q (w 0x2ad215bc0f3056d 0x2ad217ac2e90336 0xbd21f6c2e90096 0x19bc2da43f19aba) (w 0x39c16282cb062e 0xc0634981c50602 0x2ad21fac19d03b9 0x184c217814d197a)) (q (w 0xed43488c4d0ade 0xfde07e8102829b 0x4720f8c0f703e1 0x31c21fcc10100ee) (w 0x19ac359886d0222 0x3ad2202c6570cd2 0x2a7c070440985ee 0x102e0848b410186))) (q (q (w 0x50e0a2814306cd 0x5161dc81a10b5d 0x135c55a80f10181 0x24d43368c710c1a) (w 0x5143458c810b5a 0x70c00b40c18c0a 0x4741ae8e3d0496 0x1dc40f81491786)) (q (w 0xb2413d8dc481e3 0xee63468357062e 0x103607e81c31181 0x103e5da80c30211) (w 0x2fd42078ec510fd 0x23e4182807711ee 0x23bc01887ed00c6 0x1dc4b54415802a)))) (q (q (q (w 0x14240d98c8e882f 0x106e2f9853f1dbe 0x107e1698e3d0241 0x6c40fd828f02d1) (w 0x5c04a8265007e 0x38f408e4169838a 0x27aa214cbc30386 0x10ae0808edb038a)) (q (w 0xf4c00b828f07c1 0x270c636877287a7 0x1116061862e885f 0x2ad2174c36505d1) (w 0x45476b804d034a 0x37d4125815d002e 0x161a026c31f1dee 0xa921b2c1150c6e))) (q (q (w 0x25f2223c0dd009e 0x8640d84451890a 0x14c02c81dd0146 0x44234806104e6) (w 0x1860e283ba80a7 0x225a051c3fb0871 0x38f210cc0631c9e 0xeee08d811f0336)) (q (w 0x252197c32f0fd9 0x5a22ac115132e 0x6be16282cb035e 0xa3c16281bd03f5) (w 0x45222eca6913a6 0xa441ea446784d2 0x1152236c96f12da 0x2564017803b01f2))))) (q (q (q (q (w 0x1dc03384a50022 0x36443b38cb888f3 0x1dc03389cf0386 0x32e410c862488ff) (w 0x1c02240c0c300ee 0x18e424084878af2 0x15402c811d079a 0x45423f887f08aa)) (q (w 0x1dc0318067012a 0x13447d44818d46 0x18c44b85790346 0x129423c848100ee) (w 0x16fc1978e88809b 0x16400b820f0362 0x19c65c86b10782 0x120403b8063112e))) (q (q (w 0x122e6f3811c865f 0x30c10c449181c2 0x5c0e980f7023a 0x12440d881ef041e) (w 0x19c43f804d065e 0x129423c848100ee 0x2f0c23f81ae809b 0x11e4240804d0d12)) (q (w 0x136252881f00ee 0x57460582ff01e1 0x164407c88cf0776 0x129402688f90072) (w 0x11a40768bc481e3 0x20041798a530056 0x17c417d807711de 0x3c443f831f0c82)))) (q (q (q (w 0xd3c08286ff11ee 0x1a9c36388f3115e 0x13447c8039119e 0x233c03b841e8057) (w 0x5b402688f90072 0x10a2015c02b112e 0x3b12076c0170292 0x2c0410540f180ee)) (q (w 0x16e435381ab0256 0x264400a88cf0b76 0x164402688f90056 0x4160d1860a8057) (w 0xe1a095c1a50129 0x23c40e288af19be 0x1a4c1448ef88363 0x82e01588f1038a))) (q (q (w 0x23c410cc1c5173d 0xac10581b1112e 0x2ad407987c48363 0x38b2105c19b00d6) (w 0x1abc19182f113ee 0x1fb2179c27d0d4e 0x1d54059832f85fe 0x14541a683dd0506)) (q (w 0x225c18f898b0402 0x15cc47988af0062 0xfbc3538f1d0056 0x6c443f82fb08e2) (w 0x35fc179893a8507 0xa0c10380ad1c12 0x15cc17d847107de 0xac35388f3115e))))))) (q (q (q (q (q (q (w 0x105a141c1b110fe 0x1802127c24f01ce 0x1a9c2f085d71cea 0x1fb2179c7550f5e) (w 0x23cc17980b7060a 0x2b4103828311de 0x21fc01588af0d4e 0x3ac12742f38362)) (q (w 0xbcc28b83e50966 0x81c479874f0e8e 0x90435380ad04fa 0xac0d8887f115e) (w 0x27dc0168e2c849f 0x1abc19182f10a2e 0x23cc457827d049e 0x93e0d8887f0d4e))) (q (q (w 0x214453e85e106f9 0x1a9c32081eb05da 0x29f4059874883d7 0xc7c35382010c82) (w 0x145428b81eb065e 0x93c01888971316 0x6c443f828311de 0xae45786a70056)) (q (w 0x26445fa81c51901 0xaa446784190072 0x13447c8289074e 0x283a059c02b11f6) (w 0x57c61987cd01ce 0x6c61ab835502ba 0x21fc18e87ed05fe 0x1cdc46740b38166)))) (q (q (q (w 0x1fd20f5c0c301c2 0x6c2100c02b0562 0x1fb4100887f063a 0x2ce0f580b305ce) (w 0x27dc66d81950a35 0xc7413e802d06aa 0x6c60e28016832b 0x6940e18ddb08b9)) (q (w 0x23bc08a8017033e 0x1c40d888f11066 0x8ac113824d0f9a 0x45a100c81f0496) (w 0xa442228ab500d6 0xb144b781c304f6 0xd540ae831701f2 0x21fc17c820114f2))) (q (q (w 0x225c05982f9032a 0x13447c88f3115e 0x23ba059c02b11f6 0xe44678833002a) (w 0x23ba100c04d11f2 0x23c402688f91066 0x13dc14f4227802a 0xcd417381910457)) (q (w 0xdcc1b681150fda 0x23dc666827100ee 0x23c411388cf064a 0xac47d804d11f2) (w 0x8b418b80b30062 0x14c40184227846a 0xc14067822a846b 0x2ca115c1910fda))))) (q (q (q (q (w 0x7e420a4235846a 0x23ec1138235119e 0xdca113c0b30056 0x333413886dd080a) (w 0x1a3c2f885f711ee 0x3cc3068ab4846b 0x6cc46082c70d42 0xe446782350402)) (q (w 0x23ec206804d11f2 0xd6a100c0b30056 0x4540cf81a51bb6 0x264447b807704e2) (w 0x1a3c20682010b76 0xac47d804d11f2 0x80647880b3044a 0x23c4018827d19b1))) (q (q (w 0x21fc19b8200846b 0x2cc01588fb046a 0x5245e14201844e 0x38f440f8077023a) (w 0xa444364235881a 0x99403583f4849b 0x19c414887fd156a 0x10340e2865d0cde)) (q (w 0x64404a424f853a 0x9ee08b80c31336 0x6cc0b680e700ee 0x93c43f8a510946) (w 0x2cc01882270402 0xac47d881f044a 0x9c012899a8167 0x39c0b6827a804f)))) (q (q (q (w 0x1742100c0770062 0x175c5418f070e96 0x89409588ee844b 0x23cc0b6827b1bce) (w 0x23ec0fc88f7069e 0x2cc10082b90062 0x1dc018802b04fa 0x30c6ec87ec8257)) (q (w 0x2b14073816d022e 0xc403b812b0366 0x71430889328257 0x806345824f053a) (w 0x23ec40f812b10fe 0x8ac08a412b8056 0x23dc00a8271119e 0x13447c85bb1322))) (q (q (w 0x1dc09588f10062 0x9f4182835e844b 0x9c443f87ed022a 0xe44678415046a) (w 0x23e42528077044a 0xc401588fb009a 0x3cc126412b8256 0x1dc0d880ec844b)) (q (w 0x129440f8039119e 0x1172076c04d11f2 0x4540cf81a50206 0x7140e1899100ee) (w 0x82c00b4103903e 0x23e434780ed0206 0x3b601588fb009a 0xe3c0f5804f0915)))))) (q (q (q (q (q (w 0x4ac44b81150322 0x4d43f6410380ee 0x3b4081887e826b 0x225c04087ec81db) (w 0x20612587cd0256 0x202081c68f057d 0x364a040c0ed04e6 0x177c4a7838f03da)) (q (w 0x71411840ed874a 0x23e401c82fa8363 0xe940768623009a 0x23dc059802b11e6) (w 0x3b609588970102 0x1f34038824b0229 0x225c04088f704ae 0x23bc07681910256))) (q (q (w 0x8c09a800883db 0x2cc479827d160e 0x23dc47780ed05f2 0x225c0f68a790102) (w 0x83436f40b38256 0xb140f7866b038a 0x1a3c07c845d136e 0x364c18b80b310fe)) (q (w 0xac47d881f03da 0x4ac0408703112e 0x10642e740b3809a 0x3b60d182a50a46) (w 0x1b7411e824303bd 0x133c076834303f6 0x1a6c1eb86990a46 0xac47d881f0346)))) (q (q (q (w 0x7ac02680810e06 0x23bc05984190256 0xe420588ce8057 0x20447b802b0b7a) (w 0x225c197804d11f2 0x6bc04a402b8256 0x3b60e1819b0167 0x206425e83b71c79)) (q (w 0x237c343847d0b06 0x170c78a404d809a 0x2ca4367895512ee 0x1602095c6a70ad6) (w 0x264209ac5e30326 0x70c0f141af802a 0x18140a241eb8336 0x7b60e08568828b))) (q (q (w 0x82e63e89e11569 0xe4a106c2910745 0x89e41789550bde 0x181443c8a6f037d) (w 0x82424b80a0837f 0x184413281fa8413 0x1b7c37083710d6a 0x8261f182088457)) (q (w 0x5ec6ae822507d9 0x2cfc0504231866e 0xfc211ac5c90d92 0x28211ec17b056e) (w 0x176a121c6c90a5a 0x9362b2856109fa 0x93429585210141 0x1ac55a424f9676))))) (q (q (q (q (w 0x86c08a427b8336 0xa4413d4215842a 0xa0e18b83988437 0xa7607980d70871) (w 0xa9614484cb05e9 0x10e432380dd07a9 0xd5a154c68f053a 0x3b9444942b79362)) (q (w 0xafe01588de8573 0xb1e43d803910f9 0x10608384eb0081 0xbb613980710229) (w 0xbce17c84eb0765 0xaa414e81110549 0xa763478419020a 0x229c23b80bd0765))) (q (q (w 0x127c7758286854b 0xd5c154c31904ce 0xbd61c782f903ae 0x14bc57a80f90f15) (w 0x19c40ae82b685f7 0xade0808d1b13da 0x21ec5da80c303a1 0x149c4e0827b056e)) (q (w 0x5bc17d41d18d1a 0x270413d82b685f7 0x2f7215bc68d0a4e 0x11dc702432393be) (w 0x21fa197c8a70fd2 0x346a19ac875175e 0x2994557846f0a12 0xcde0ae88970fc6)))) (q (q (q (w 0x27b40ae804705e5 0xbdc1dc42f380ee 0x40419b82f30fda 0xcd403b89ed02ba) (w 0x371c3f9804085e7 0x369444b4041894a 0x9f421d82ae866b 0xbcc02085aa855f)) (q (w 0x282020c2f3066a 0xace06680fb0566 0x1f82179c0e7050d 0xade59582f9056e) (w 0xbd40ae80fb0235 0x3240688d61008e 0xadc1a58b070186 0x3882020c5ab0082))) (q (q (w 0x30c17b8dc30506 0xa0e08083f90fd2 0xaa215bce631125 0x22fc71080c503fa) (w 0x290c01187e902c6 0xa0c43d82b7176a 0x233c44988a711aa 0x742141c04111a6)) (q (w 0x104449828305f2 0x74601c82ce8083 0x23da141c03911be 0x4a447842a98252) (w 0xa0c5e782a90b76 0x24841fe8b6e8553 0x6ac38d80ef0696 0x186c09787eb08e2)))))))) (q (q (q (q (q (q (w 0x4be2dc82f90542 0x4bc083812911f9 0x1041548283057e 0x4be2d580410d96) (w 0x224c3f481630549 0x75c2a2843a8507 0xa862f08c3483af 0x4bc152c283119d)) (q (w 0xade30d82fa8553 0xade15b81d911b1 0x18ac31685f50ed5 0x176c17784c304ae) (w 0xc642af8ccf087a 0x39c00484a309ba 0x14bc0ec819911b2 0x336c01180c302de))) (q (q (w 0x21ec13e838f160e 0x235434b82f9056e 0x4bc44988d3114e 0x3632004c2a90082) (w 0x75c0b940418a12 0xe3c011827d027a 0x764152413d960e 0x234c00485bb11b2)) (q (w 0x13c55a4009825e 0x4be07f80f508aa 0x4740618abd1e2d 0x21fc12d8077025e) (w 0x54e0a9846683af 0x75e004857f03ad 0x240eb857f10e9 0x2514036845083af)))) (q (q (q (w 0x277c036c0fb0c42 0x11444a142578012 0x1dc09784470972 0x152c28483ad05ce) (w 0xac400289df09d6 0x1dc097811e84b7 0x4be158825b02ba 0x24097881f00d9)) (q (w 0x202c036412f83ae 0x2a1a036c009025e 0x9142eb812f8186 0xe446f825d11c2) (w 0x89a0ebc06d0012 0x15446ac83891a6a 0x310427582bd1872 0x974470856b15c2))) (q (q (w 0x238c00486c700ee 0x75c15c88df11ca 0x5fa036c03900da 0x16242c383890cde) (w 0x2dd20bfc5d50832 0x75e34b84590982 0x974113c8e10bae 0x2fc1e642458072)) (q (w 0x23a423286ed1176 0x1dc12e88e1048a 0x1b412b88e30072 0x292036c0090072) (w 0x2fe27582ff075a 0x9162758aa51d8d 0x96e55383890661 0x374c27b82a985fe))))) (q (q (q (q (w 0x1b40048bcf0346 0xaf62dc88e0856f 0x1c6c72e80250089 0xaf447142cf8356) (w 0x144c88e83059e 0xa9c173825a857b 0x45423b83e10516 0x68c4ef8077057e)) (q (w 0x58c1d942ef8832 0x264415e847705fe 0xaf630d800505de 0xeb417f8da91749) (w 0x264423b8d71157e 0xadc15e801f053a 0xa7612b806d0012 0x56c32c82db054d))) (q (q (w 0x1541a1805107c2 0x38940a98095022a 0x1564ef807708aa 0x41417380c30489) (w 0x1064403805503ea 0x225c6c58de10346 0x1560368009053a 0x1304082c4f704b5)) (q (w 0x16e447081a308b2 0x95c02a801b085a 0x156004869700da 0x58c3e3406d854a) (w 0x1fc253887a84b7 0x58c1bb84f104b6 0x23544498009119e 0x16ec12b88cd114e)))) (q (q (q (w 0x1543f488d311b2 0x95e00480770612 0xa76161823b03b9 0x16604a805908a9) (w 0x68c46885b913dd 0x7fc1c480590322 0x234c03684651176 0x2403b825700aa)) (q (w 0x76c004c009094e 0x1f2c276826080ab 0xb1c03781770fd6 0x16ec1928055057e) (w 0x15600480010d8e 0x23c46b083590fe1 0x8240e5405580aa 0x2402a86f10036))) (q (q (w 0x23c419288de80ab 0x67c081872a80db 0x16742c481b30372 0x1afc1d485d50b3e) (w 0x192432684730156 0x3b1c17883030712 0x13ac1588245092a 0x240c6805480df)) (q (w 0x6dc061806e8157 0x1dc112840d156a 0x1b4249805513be 0x238c47280090002) (w 0x123a037c0ab0072 0x1d6c3628649052e 0xe424d8a9d0bae 0x1b401c806f11c2)))))) (q (q (q (q (q (w 0x1b600480010156 0x1ecc037c39d12b1 0x2f3c03b8225081a 0x24000806d0b76) (w 0x72a02ac0ab00aa 0x2ac02a806d8036 0xb9c0bf40558012 0x2402a80308157)) (q (w 0x21ec19788ce80ab 0x24000805511a6 0x6340378ab48207 0x1be03b8225081a) (w 0x1fa2081c0090206 0x1dc0bd8121056a 0x40c0bbc00900aa 0x40c037887a8207))) (q (q (w 0x79a037c00900aa 0x2400087e90bae 0x154467806f11a2 0xf020bbc1770207) (w 0x5ec206807507d2 0x176c37880770412 0x40c0bb887b0e76 0xc4004805500de)) (q (w 0x9c44d940558012 0x2600480550dde 0x2ca02ac5350141 0x2e40e2810100c2) (w 0xe740c740618ade 0x6841da80770672 0x6941a0406f8b1a 0xd4c4e580a080eb)))) (q (q (q (w 0x241da807719d6 0x2e409482be8173 0x32406881e88207 0x1c6c0778e0902ef) (w 0x41c47084711cba 0xafc08181d11796 0xcec1b141038172 0x1dc1e58017041e)) (q (w 0x24081817f838a 0x209c04c410393be 0xffc02e822f02ce 0xbc43a983ab0886) (w 0x1c441bc87390e32 0x3240fb87050b1e 0x123421d80271cba 0x21d413e81a71c12))) (q (q (w 0x11c444e888f02fe 0xae444a85bd09d6 0x2e408188a1112e 0xe1202ec00913be) (w 0x2dac18a84850092 0x12658b83b5055a 0x9ac13e8dc50839 0x174024854102fe)) (q (w 0x12426289df0012 0x244ef869700ba 0x63c6758ed880bb 0xb8c0a280770316) (w 0x313c33683b50c0a 0x2eba04cc00900ba 0xbe415f827702fe 0x17430d800913be))))) (q (q (q (w 0x5fc43a41038132 0x59e004810313be 0x1e942e0838b0da9 0xabc10e81f70eee) (w 0x13ac0b38e09091a 0x225c15c889508e2 0x264081888f113a 0x17430d80090b22)) (q (w 0x40e22f80a08133 0x6fc53783430db9 0x1bb4302868b08ca 0x2402e809902cf) (w 0xb84122405d93be 0x277c10082bf17d2 0x26605c805d0012 0x3241b08dd1022d))) (q (q (w 0x9b4013816d0186 0x11c471b871b1cba 0x13ac03b80010d76 0x2e404c827d057e) (w 0x9e02e80090b22 0x152435285091e8d 0x10f42ea84eb0d7e 0x18140fc88f50c7a)) (w 0x2401382710dde 0x2780ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107708528),(1,17614360279953314336466140217632792622),(2,1491011),(3,262474118335225248024327528467),(4,140203169316985),(5,14362280022),(6,16711688318),(7,212945636320753039272520499204),(9,127008694263955),(10,1876181),(11,11812520072),(12,1144037457097621564),(13,123703179010133),(14,15101255893),(15,100609676443681),(16,139649050722388),(19,9408848400464755728437),(20,62871780490838325389951121),(21,15033172055),(22,34088551882759),(23,13221675141),(24,1581108),(25,1148550411634614491),(27,8892253969422276984968),(28,66527433515093),(31,12953460911),(32,1004356049392115741),(33,67626139557933),(34,20106541052833911133890032682597056516),(35,67),(36,1148544913673740450),(37,104465886683271),(38,9187487475984462020704),(39,11074052148),(41,8892357543966765277237),(42,140202699505868),(44,1035937327917334664),(45,14352044306644888641580),(46,9408794346274111004725),(47,3578965623613214162973),(48,1108012517295841463),(49,2040001),(50,1144050652847808565),(51,2040039),(52,118209782014004),(53,1122437),(54,8301998720050741059669),(55,15504023767),(56,1187977),(57,16711606324),(58,134155922612357),(59,137),(60,27808430067862573416587269),(62,15100993684),(63,18777495598732707710884520402922766365),(64,132506184319063),(68,1108012517094465743),(70,15503990999),(73,2068969206398035638029838209662980),(74,11141415048),(75,1108009218089869462),(77,135254628819094),(79,73752334255290775910146101),(80,14631420108),(81,9076757451601110794292),(82,436900846606229533),(83,1098995419348910132),(84,71637267464309880411791496),(85,69217054195936639607873588),(86,572024226576769071),(87,76775866424604137023193254),(88,262472003489934794403223273493),(89,1107986124788383880),(90,1085494519158644788),(91,8523710524),(92,140202162684025),(93,8522967770889374326806),(94,116561118134333),(95,3579051192556225560605),(96,77077913371530811411841172),(102,1761487),(105,3173222820734921252885),(107,10000425012),(109,9002970472558433034292),(110,10000310324),(112,14295408692),(113,117107988668468),(114,16107044928),(116,144296839149656702550584573363150118862852),(118,135252212367495),(119,486442091774746677),(120,1581239),(129,1085491219885859022),(130,1031414480326066205),(131,454916894383153205),(132,7858979570274506940476),(133,1040453574143000708),(135,140203236188212),(137,72543961905601834952482900),(138,11812503688),(145,1148535560240545856),(146,698236568946338024480699547666),(147,9445818456958840709280),(148,1031377646686576693),(149,21103644626026188297274718012517597228),(151,81920864821333),(152,1148554810285105371),(154,468429893160837165),(155,418865005472260125),(156,1085494519159070935),(157,3136216726102398369804),(158,2150183035314595378455077928214556),(159,136903426236500),(160,7674638251220450508936),(161,77078245412924136774443159),(162,140203907670151),(163,117108727005318),(164,1035945576334688389),(166,9372026980363983839378),(168,118211795378312),(169,132502762094644),(171,9408839372927153684625),(179,1148550411634614434),(180,69823878667337790664015925),(184,16175079617),(185,232759024621528839717965176836),(187,32946918316157291955658758),(188,4685981958661636341798),(190,1148555906574876724),(192,7181353014),(193,819708464804143158),(194,314468810276279067181973127244),(195,16711688304),(196,117110202990646),(202,262469584900340221157644345391),(203,10847365614963733708806),(204,10738647188),(205,1122439),(206,11611185285),(207,15369347237),(208,15503515783),(209,15369281588),(210,15369281669),(211,436896996302168093),(212,1031432078687051909),(213,544997133670604885),(214,76775681912126304075489333),(215,8486511197329034125408),(216,127008962560183),(218,572013781216280623),(219,1080989814583525509),(221,1080995317645107374),(222,12282355879),(223,633902378396466152879324528802),(224,15503581351),(225,12282290311),(226,15503646887),(227,134151425646644),(228,963886874261626930),(229,8301998720050741059670),(230,4685945929314257789013),(231,572019281861451805),(233,1035927981531652230),(234,97311141568544),(235,557137703032054751274459643989),(236,17114734817),(237,1761473),(238,96768164659336),(239,11812520100),(240,1148548762098589886),(241,132504104517768),(242,314465183056012789434508877868),(243,59380137893917),(245,132504104657031),(246,1108018014988288175),(248,1237124),(249,463918595878346759),(250,125906699345972),(253,102266259734690),(255,1704134),(256,1148544911525994658),(257,10738655364),(258,454899300049502253),(259,69822679785517),(261,1085493419378925714),(262,58035191656069329460920374),(265,963875881897173078),(266,15906218120),(267,9408771827179080302737),(268,15503728823),(269,12282388617),(271,1080981572541087797),(272,9408924972110761877666),(275,4624946527335612911411248088399957),(276,17614096554156082120668584334258864148),(277,42540468488702562094593440484603216032),(280,1148541614333370551),(281,123709353992340),(282,9445818456958974992544),(283,6174498869),(285,105016045478050),(286,123709353894071),(287,122609976574048),(288,4685932398172464144437),(289,9445746398265291145376),(290,53332018692116),(291,1117009263873941557),(292,131957436235919),(294,1153045214564884640),(295,1153061707440627872),(296,67076719624269),(297,14905541226988338339893),(298,122105677222655503660146720),(300,240188176235980160128348815392),(301,436899197473005597),(302,125908443381812),(303,16174686383),(305,3099219652964123844614),(306,12953460909),(307,14905446628856175190060),(308,16174686381),(309,7896161326732369723446),(311,963852239645368373),(312,16174817457),(313,16174686353),(314,4132561619850535206916),(315,4132507568408065663029),(317,1196169),(319,9187564039927511089359),(320,53332421566486),(321,116561118240852),(322,262473816915472123455556984870),(323,17614360195764928077464281604348329988),(324,12282388532),(325,12550823988),(326,12013690932),(329,74357940935334443680751763),(330,25389729855899471700000789),(334,57733181580107307937882248),(335,414364154623983636),(336,454914145067212853),(337,136903559790678),(338,123159530963028),(339,1098981675118133300),(340,8449347426681103065117),(341,1098976176620339252),(345,17114521804),(348,7896161332229927927872),(349,2040033),(351,15034138720),(352,8191322751510859112615),(354,104465886920854),(355,7896161326732369788982),(358,8523595838),(359,2454448889930313288445033659662364),(360,130857387729079),(361,1581191),(362,999912929481638033),(363,16711868468),(364,14429716532),(366,7896075758342067175510),(367,9150242665829724356728),(372,117110270591112),(373,1310868),(374,16174579857),(377,25091328610893871687006314351854501892),(382,1842030526073380910),(384,1040432127760121943),(388,15100608564),(389,136353737015396),(390,120960977658043),(391,12886450229),(392,123314344747336098625716290),(393,103916332482613),(394,123709689479301),(401,140202833797313),(402,544997684231725141),(403,2576168106353267295535843028475958),(405,2150190460839210897409972111556612),(406,5963711797206095146526712759754756),(412,1622212),(413,140200551833772),(415,15369773269),(416,1099005318040682629),(417,140200551743650),(418,105015642783906),(421,12885778485),(424,38387859393795352796086301),(432,3763487110841554223108),(434,77682487006841314181677192),(435,77078245412924138787963070),(436,10737942580),(442,959382175861153844),(445,50581897388052),(447,571995401465826033167269027893),(448,38387564236884622717763642),(449,1116974629257887796),(451,4685932398172464201781),(455,35737819324452),(456,74962293160180313788874872),(459,55313042265361691200700503),(463,105559827841088),(464,436901396831920160),(467,117110606323764),(469,508960089911697440),(478,46732935602205),(479,14295687301),(481,100617327526020),(482,1441958),(483,1013409977488539702),(484,1031437027898433672),(485,1360036),(488,1085494518890553480),(489,8892299018064343875720),(490,100616522317956),(491,135800693096500),(492,172882219891470140211303916798662465241132),(493,14429905056),(494,15053020595190753755202),(495,16710942784),(496,132503634845858),(499,314470321470447075263718572076),(501,88517196365909),(505,16712114228),(507,12282159236),(509,16443416628),(513,69826236555293),(515,117661971955765),(516,46733606690845),(517,959328850017034300),(519,64379469327069552522485813),(520,9371959417022582866041),(521,572014334059495469),(523,10067116096),(524,16443547700),(525,64986514988227066514440295),(526,1013427578130604060),(528,9187478468785342161058),(529,3136266277794537988117),(531,9445818456959310586071),(533,15503909047),(534,8486515701484524347494),(535,64985297399527713069129790),(536,314470623997072390003337052204),(537,1108003719927685270),(539,569517103277352646072343863432),(541,50581092057133),(547,12617556020),(548,311992928795593608199726792726),(549,831929559901757939104627564577),(554,1035927980860309638),(556,1117016417009041436),(558,1148518521837469846),(560,9150233644884560453661),(561,116556286443604),(563,132502762324104),(566,140200014692484),(570,50583239565331),(571,14227873885),(573,68010194902612204447858742),(579,9482747982150689882304),(585,5704802357),(591,262473513872351470606270898180),(592,572010484829167648),(593,34088551882774),(595,17114259508),(600,1098976177224319028),(602,9002875904114023366708),(607,17114521735),(610,9150598488138068787264),(611,118209782268051),(618,314470926044064373018454573122),(623,136349576364152),(628,140204444147890),(632,508960089374457885),(640,15034196180),(646,124807187562548),(654,571992890495377437),(657,124805576818740),(664,123151745458229),(675,35738087776288),(684,53332622417937),(689,8301998720045908992085),(696,15436906723),(698,954868682642161717),(699,10738507828),(700,17114800357),(708,129757741613220),(713,81922609545268),(715,1148554259388268664),(716,59379802447901),(721,9003038026551904075828),(722,135254830145683),(723,959351393092788276),(735,16712122420),(742,116561117970485),(745,14295416965),(748,1310855),(749,15101280465),(750,118211795263540),(755,1112515566226948150),(758,131957301805228),(772,117112082309172),(780,1144045712428351662),(786,136903493189684),(793,135802303840308),(794,8892371099301170520241),(800,572024230267854903),(801,125906363392052),(807,5460781243502124826676),(812,77077913330979720786182196),(831,117110606282804),(845,116009483796532),(848,134702926586022),(849,2097401),(855,69825297080375),(862,123709756711120),(864,314468810054886610900305330238),(868,1153045214363558048),(880,1153061708313116862),(899,436895898602283028),(900,1769950938648330244),(901,1787965337157812228),(904,1823994134176776196),(906,1842008532686258180),(909,53332153114692),(912,122105418783589787157012497),(914,3252501),(918,6752310062980900307046),(919,1143996227424780340),(920,15503909074),(921,3318043),(931,3252519),(935,1783483730447679532),(937,1819512527466643500),(938,1842030525603495980),(940,864760953148276789),(942,73753330465096332945629348),(948,77078245444448234050519202),(956,14942340130748496445506),(957,14942268070955837972498),(958,14610298737421724516418),(961,3318097),(971,1026940575633997924),(972,954863736451006548),(973,77077913371533009093001388),(976,1080981018557595760),(981,572010485164728352),(989,10738630672),(1001,8523287566048020906046),(1024,132505447014536),(1026,869298093988085922),(1027,132506520756388),(1033,864791743903596608),(1034,15503909011),(1036,1121517267924459668),(1048,15101190279),(1052,1144051208844984374),(1064,7248289851),(1083,571992890495205405),(1103,77380661375799826956157078),(1112,1117012568181407864),(1113,136347495407669),(1114,2150175606465101769137225524953132),(1116,66498779216027807061704836),(1117,132506252247176),(1123,1116972980930379896),(1139,59377990410260),(1164,1099010815733571789),(1169,8855473083358559150134),(1170,9150125528253511147552),(1171,51682885672982),(1172,59379802611780),(1176,51682885427219),(1184,135805055565988),(1186,17114521810),(1187,116558367064148),(1188,123709488226454),(1193,12953239688),(1199,9150598491986426708088),(1200,51682885673030),(1205,82472499675200),(1206,140200014823574),(1207,140200014921878),(1208,8338793068526037368886),(1210,127008023134358),(1211,8523726942),(1214,968383332164452484),(1218,8523726910),(1222,69825297129527),(1225,82472499413020),(1226,81919253839900),(1235,1116974629257904180),(1237,262470492037476332793191841836),(1241,140754602696880),(1243,1148522370866495638),(1245,15100993672),(1250,100615448461398),(1253,13758939272),(1260,954851638131720256),(1261,963858837386477632),(1263,163),(1264,125909182636167),(1268,69825498669118),(1270,118209782218888),(1272,382843356084346909),(1277,508960088569397265),(1280,10134519894),(1283,67076719288349),(1285,16712122581),(1287,87970997764241),(1288,1121531560031060032),(1293,8523579452),(1296,9482747966750613733440),(1308,67076719550524),(1309,144296838723723621971026709771024144056324),(1311,8855446084306689687696),(1313,32989040255012),(1319,17614238573116594006839822205619388460),(1320,34088551882790),(1323,1121530460519268406),(1327,8523710556),(1328,571992890495377446),(1333,1080989267109191734),(1336,14647106643980540108804),(1337,140754200477909),(1338,1148541615004549255),(1339,1148555905367113890),(1341,67077793128493),(1344,114905475416096),(1345,62129185398829),(1346,572010484694786101),(1349,1040437078246555702),(1354,9445818464106740195533),(1363,50583239688252),(1364,436895897662758932),(1367,436900846605959197),(1369,572010484829167686),(1370,9798992004),(1371,69826572492892),(1373,1013430876867526816),(1375,53332622876704),(1376,1148553160883396798),(1378,30240126844950),(1380,100061799948342),(1388,609121813219348758730610483232),(1391,1148553160883421371),(1392,963823652343128097),(1393,436896998315434013),(1394,1143983580289343509),(1396,3837386691972967055367),(1397,125908041703560),(1404,105557411733557),(1408,123151745523797),(1410,1076464776828543126),(1411,35737819324436),(1418,53331481591825),(1419,127008694296791),(1422,1148555360443572417),(1424,69824693108765),(1429,5704687645),(1437,1153045213960839328),(1438,1148550411231936732),(1440,67077793423420),(1443,16712122597),(1447,1040435979809603759),(1452,1035945576267300947),(1464,62870636617056572025143429),(1480,132506252263560),(1482,633902378396380561943999946914),(1489,633902378211998707192077582498),(1493,16712081633),(1496,1121528813736173783),(1498,32989040254996),(1499,1148550411433287887),(1505,824247802385203332),(1508,9372026978707803414633),(1509,8855464076159304409142),(1510,8855464092651978825812),(1511,1080990369707925609),(1523,135255031472307),(1527,122060220784775),(1530,8855464099249048592480),(1531,1117015317564457080),(1541,10805313564),(1543,1026937276561793160),(1544,125352446664771),(1546,876604),(1547,69826572492860),(1550,876636),(1551,15100723345),(1555,9408965508355497582782),(1556,1117010915222388856),(1558,10804756496),(1560,127008492937426),(1564,6174548027),(1566,3837386693622905561120),(1568,3837386691975785865248),(1572,69825297129531),(1576,468430992873545735),(1579,69823350923296),(1580,4501496501875354517541),(1583,108312969494662),(1587,127008023158934),(1594,1148544910854865062),(1595,454892702778236933),(1598,132506520920197),(1602,136347495702621),(1606,127008492937429),(1608,127008023117960),(1609,1117025213370474616),(1612,67076719386653),(1616,1004420928095387712),(1620,53332622442525),(1626,114362967720069),(1627,7248552027),(1628,1026937276561686660),(1630,13960265861),(1631,1026937277233332422),(1637,571992890495377430),(1639,123709958094993),(1643,55531511849020),(1645,463906499438460975),(1648,7674638256168252850309),(1649,292766964148076561),(1652,15905554492),(1654,6174761020),(1656,17181712591),(1667,1035950524204638342),(1674,119859452272786),(1676,508962289404616757),(1677,122060220809399),(1680,17114800369),(1682,116009349562505),(1684,1187975),(1686,4868370109736605151514842136494226),(1687,118208238518407),(1698,9371981942711529709673),(1704,69824693051421),(1707,53332421566496),(1708,50581897322528),(1710,123709353894021),(1711,1148555359906676919),(1717,1121517267790217349),(1718,69824693149725),(1730,17114521813),(1731,8191210156572640805006),(1736,16711852215),(1738,140203236540623),(1740,127008761110663),(1742,1144046262788145329),(1744,123708817047688),(1749,9445881521099398504670),(1752,1040435979809603750),(1760,140203907621072),(1761,292763116192899092),(1762,382841706011574301),(1763,382841706145816605),(1764,680113367083835445),(1772,30240126771220),(1774,69825162911797),(1776,8855473088856117289024),(1778,609121813218970449762962350100),(1780,10067542161),(1784,571992890830938144),(1785,1098995421161300116),(1786,35738289086496),(1791,1143983578947231797),(1796,391858251249393671),(1801,572019281995767863),(1804,572010484829003831),(1805,572019281996030039),(1808,436884902144081949),(1809,215421516141055859897210675204),(1815,12752183462),(1816,69825498357789),(1817,67076383744045),(1824,1008859097451700277),(1832,8892344050210917433480),(1838,53332153114644),(1840,69826371133527),(1842,17114259622),(1844,122060220457095),(1848,73752334192277772777603220),(1857,8486529194685113376822),(1867,53332622712861),(1868,122060220588179),(1874,2150173130585465956269840052797468),(1877,4686022496006420889679),(1880,119687567288493311217205314),(1883,13960249489),(1885,14765695109),(1895,8855464081656862548032),(1899,10738622600),(1900,132505782591621),(1908,572024229798355023),(1918,14899929286),(1923,7248240693),(1925,62126769553453),(1927,32040297616812779986280454),(1929,14905541226988472623148),(1932,292768064666312721),(1934,67076048461901),(1943,76775866424604137023455430),(1944,572019281861812309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4024c9df0091 0x9e004805d004e 0x162c2ea83891251 0x15bc0d184190b0e) (w 0x2941d0807e80bb 0xeac158800509da 0x97c0e080168133 0x5fe5e582c68193)) (q (w 0x5fa0c5c1c518e9 0xa04022417f80ba 0x96c04c418d9c46 0x3974012818d02c6) (w 0x9647089010e36 0x13ac2eb812f0c9d 0xb3c0b180be8133 0x9404c88e9017f))) (q (q (w 0x96275805d183a 0x9415c805d1d9d 0x13ac087800502fe 0xafc05c80270012) (w 0xa4c55a40258172 0xd040f68d9503f6 0x2d40d184191232 0x2660a2868b0ade)) (q (w 0x7ec56f85090305 0x1a2c03b81530192 0x244ef810f0c0a 0x2b7a05ac025004e) (w 0x2b842a5810f8a12 0x4be27586050d16 0x2fe1588005017d 0x54c064812f03f5)))) (q (q (q (w 0x277c05a80bf00ee 0x9430d80b9004e 0x4cc3f140b58012 0x39742bd86c50a96) (w 0x43c44c84eb0e36 0x3240fd868b0c0a 0xae404c807702a6 0x244ef80b5112a)) (q (w 0xafc01280b9004e 0x9601380310172 0x2d601280490011 0x9c004856300b9) (w 0x2d44748227004a 0x26202ec0250036 0x6c0eb409993be 0x1bb422f863b0baa))) (q (q (w 0x88404c8bb70142 0x277c02e86050066 0x9e01280270012 0x94013832300d9) (w 0xa5402d8722804b 0x3992013c02301aa 0x9a02dc009038a 0x1e09e8193000e)) (q (w 0x1fa2013c0250549 0x21ec05c88cd034e 0x233c00489df0402 0x2c1a013c027004a) (w 0x1e0d3838f000e 0x1760048049004d 0x3c1c3248e091e1d 0x175c5418b41050a))))) (q (q (q (q (w 0x6dc4a3406d85f2 0x1b446880770232 0x2c1c0ca80c302de 0x229c46a859105f2) (w 0x8aa036c8cd11b2 0xcf458e89b3172a 0x2d6378868b0a5e 0x174036889313b2)) (q (w 0x9c2a0800913be 0x59c012805b10f6 0x9e4ef8009004e 0x94467834f0505) (w 0x16c018889280b7 0xc22012c025004e 0x96012802700ee 0x7bc1a38b050ed1))) (q (q (w 0x309c0dd82c0804f 0x19ac01382c5136e 0x1c2c11b874e804f 0x227a02dc49308ea) (w 0x3ba02ac21700aa 0x28202ec43b04ea 0x18143768033152a 0x2c1c14a838e80db)) (q (w 0x12f40a8897c8173 0x11f408080770ba6 0x17e17f805e817f 0x277c34680270591) (w 0x29ac0f387e0804f 0x3be6c2802481ab 0x43e03581a50229 0x2ad202fc16300bd)))) (q (q (q (w 0x3846f9411981be 0x2002097c3fb08fa 0xbe457c413380ee 0xf4c263827a82a3) (w 0x19040c04167838a 0x4520bfc5cb0b8e 0x277c0b3418d833e 0x24342db830a82cf)) (q (w 0x7ec14782c8831f 0x11da0c9c9df068a 0x65664286871416 0x40e08186f3084d) (w 0x4c429385db0ab9 0x372421741318dd2 0x3b5c55a41b7863e 0x157413f81028373))) (q (q (w 0x40e37485270262 0x233c23e8d6b0099 0x155413d8d2e809b 0x29cc06c87a10263) (w 0x1a1c46c84211032 0x2ad20ddc9df1756 0x35ac53980d90262 0x1a1c23e84211032)) (q (w 0x384c46e413193be 0x4c4231813f10f6 0x13602681030376 0x137402682bb1601) (w 0x7446d404d832a 0x6ee2328aba8207 0x23e43fc84f70205 0x1360268103832a)))))) (q (q (q (q (q (w 0x65644984eb112d 0x23720e0c4eb11a5 0x13dc44941d189d6 0x13b450841d78fc6) (w 0x40c03188970d0e 0x18c02687e3009a 0x4c40eb41e98206 0x40c0f4806309ba)) (q (w 0x371c46d404d809a 0x4c604d80a08207 0x7446d8b2b0ff1 0x7a62ab83ce83af) (w 0x7b64a480970141 0x43c2c481a90bd9 0x7be4ef81fa8353 0x2e8a0fbc9df14ed))) (q (q (w 0x277c5e141f993be 0x8064ef880483f7 0x42a104c9df1171 0x277c1a1410b93be) (w 0x8764ef8d24842f 0x25f2110c9df0475 0x277c1e9422593be 0x8ae4ef829c844f)) (q (w 0xf820b4c9df02d1 0x277c0df422f93be 0x8ee4ef845c837f 0x2fa05ac9df0169) (w 0xbdc50d40bf93be 0x96e06c827a84af 0x247a130c1db1145 0x246c0c781b71b0a)))) (q (q (q (w 0x1622081c103121a 0x64c0c7c215033e 0x2cc48181bd072a 0x26c458841b0b6e) (w 0x1dc0808695019a 0x14ec1a48026833f 0x243448d819f123e 0x984081888b0202)) (q (w 0x2fdc77e40278ff2 0x9c1da80771396 0x314065800e804f 0x6942c5400f84fa) (w 0x2ad432d866d005e 0x14945f784331d32 0x37c2017c1010d2a 0x1fe4065c16305ee))) (q (q (w 0x9a431f4103923e 0x6f40c986190bd6 0x33407d8077044e 0x324c458819f8d2a) (w 0x40c44586950136 0x40e01380fb019a 0x169422d8cb5118d 0x1a3429d84bf0566)) (q (w 0x984081802700ee 0x874648410391f2 0x3ec04d89751926 0x9c08188150d22) (w 0xebc0ff402783ae 0x13fc050409b889e 0x2b9455487fa8207 0x4fe09f887a836f))))) (q (q (q (q (w 0x1c020ebc0c3160d 0x251435180630576 0x876343869f0cb6 0x89e07d841b0ff5) (w 0x1f8a10ec21d004d 0x377446e42619c62 0x18c2ba88a484d3 0xdea136c6871416)) (q (w 0x9a4542827595ca 0x9a613686871416 0x9b60318bab112d 0x9b417c8bab0031) (w 0x9c10e8d2104d2 0x43c1e14019809a 0x2bc199803f169e 0x1a4c0e2856f1b32))) (q (q (w 0x1bc40ba824e804f 0x48406f84de807f 0x1dc026c16d12a6 0x361c18940af9146) (w 0x26cc1b7824904ca 0x43e19e816d0dc2 0x13446d80cf0489 0x13645187f900ee)) (q (w 0x18143cd82150c79 0xb7a0bac6ef04e2 0x37a40ac80d901be 0x136459804c81bf) (w 0x714165821b0165 0x36408c421b8d26 0x1fa045c08b01b3 0x1fe287850b02c6)))) (q (q (q (w 0x88a01bc085006d 0x20e041819d19d2 0x22c4047812d03dd 0x5ac16a815902aa) (w 0xa622b8028810b 0x23e0a58a8119c1 0x1b943188b7103b9 0x74c172866503f2)) (q (w 0xd9c047815703de 0x21401488b10d66 0x4401b8083042e 0x13cc038816b0a82) (w 0x119c696401184e6 0xa3c335823b1abe 0x1a3c1a482c90522 0x3e44b681bd038a))) (q (q (w 0x37d4390835c8053 0x1de412a403785f2 0x2314278807e8107 0x222c00c88eb1226) (w 0x10fc041407f809a 0x152c278854f09c6 0x244c462807f05ee 0x1fe448d804d1116)) (q (w 0x26ac3558c9880ff 0x335c3bc80368107 0x143c28584f305ee 0x14c26f8146806f) (w 0xdc3ea801102d6 0x23ac1a78913118a 0x5448180191116 0x165c03b804d05ee))))))) (q (q (q (q (q (q (w 0x46032807f0266 0xc7404185e103cd 0x14e279827d0876 0x50475b803509bd) (w 0x5ac139846901be 0x249402640358faa 0x13417b8cec8107 0x11042a6408589e6)) (q (w 0x244c462808500a6 0x222c27980151206 0x20c18b8035009a 0x4cc2cb830f0022) (w 0x194026834f00ee 0x482008c7f900fe 0x14e694803581b2 0x1fe203fc39b079d))) (q (q (w 0x46026801102c6 0xbe4553810700b9 0x176275837b01a2 0x464458011048d) (w 0x19407c85d308d9 0x3b406c40838022 0x6440144085823a 0x33c052829f0a12)) (q (w 0xbe4275801100ca 0x1dc026808311b6 0x14bc08740118ff2 0x247c378817b016a) (w 0x1fe405788db1aa2 0x5c400888f91146 0xa6451801111f2 0x1b246788b3b1161)))) (q (q (q (w 0x23e41a786fd02de 0x354446d404d8022 0x1fe4014891f009a 0x23e46678460809b) (w 0x137a032c91b0022 0x20c406c819900fe 0x93c032895f0aae 0x1fe40b780770a5e)) (q (w 0x4402688f90052 0x13459588da809b 0x22c08d404d8ff2 0x5bc13980711ca2) (w 0x49c364839080cb 0x1fe0b786ed1b82 0x53c048895f0abd 0x9cc0388e5100ca))) (q (q (w 0x21dc0af87d508d6 0x222c0b7807f123e 0x4447c804d0052 0x27c43fc40658ff2) (w 0xe24014806511b6 0x13403b8465079e 0xba2014c01111f2 0x1360b7807d04b6)) (q (w 0x6a2032c0f304f5 0x1f61ce81a51b42 0xa403fc0771375 0x14a008c01111f2) (w 0x14e0b5802980e2 0x1f5a041c0190015 0x2292029c8dd00a6 0xa43e1408b80c6))))) (q (q (q (q (w 0xf7c70d808a8053 0x282c51086a2811f 0x23c363868315c6 0x1a8a047c01101ca) (w 0x2342048c34f0e02 0x13cc50585791a32 0x29657180110d06 0x640528a0b043d)) (q (w 0x24404780110d06 0x20e0088083011e 0x1a8c32e84e90e01 0x11dc68c408f8d3e) (w 0x1a0c2bc8a0b0fde 0x18c3f18e130ff6 0x24600880670fe2 0x2443f08689011d))) (q (q (w 0x20c3fb801100c6 0x42031c019057e 0x22d2031c0630576 0x54482408389de) (w 0x15640ae8028811f 0x4437a87e31952 0x64005851100c6 0xa6008808b0d46)) (q (w 0x20e40b280370ff5 0x14440298917011e 0x2c0148011008e 0x18e40ff40378032) (w 0x8403b811500b2 0x19c15886a3131a 0xdc014801100c6 0x14c6c8818280a7)))) (q (q (q (w 0xa60088029006e 0x23744498e19027d 0x18c30d81870052 0x348400c800b0022) (w 0xafa014c0630022 0x6400880631756 0x112c2a440298052 0x1d6404540378a96)) (q (w 0x18c30d81871a42 0x9d2029c0110052 0xa4031808109d6 0x286c02980190016) (w 0x20402982f909d6 0x64005802900c6 0x2eac00880631a42 0x1b32008c0630022))) (q (q (w 0x179a00cc5f90a26 0x19ec04f40298d22 0xc34117405388fa 0x3bc47140638142) (w 0x48c4764081921e 0x21f4077888c8117 0xc0c2f180b6811f 0x171c73088f28123)) (q (w 0x22940778894813f 0x237c07788fa814b 0x98c18f80d2815f 0x14745838a43005a) (w 0x2d617c831f1996 0x2942067c56b0269 0x316414c40938126 0x1fec07787ea81a7)))))) (q (q (q (q (q (w 0x241407788e081bf 0x23a4077891c81db 0x43e00e88d8820f 0x46646881b110f5) (w 0xdfc0d985090fa5 0x782091c31f14c2 0x233a093cd950c1e 0x7446e4135835e)) (q (w 0x90a09fc0ef11f6 0x297a0a0c24d1676 0xb344f4838107b2 0x9446e4147930a) (w 0x53e27783108297 0x532021c0431c65 0x1bf40a040138026 0x28427e8b3c829b))) (q (q (w 0x543fd8bb70a5e 0x40a0aac2330fee 0xc6c095410389fa 0xd5c06784e709f2) (w 0x4417c85b91436 0x2cf45db8102819f 0x72c44a4103802a 0x32f40448f2e8257)) (q (w 0x1a44618810b0cda 0x73401c4089876a 0x42406188e68217 0x27120abc2f90bae) (w 0x1a4c03b80b3077e 0x744714159838a 0x22ea0acc15911e2 0xafc47489c50076)))) (q (q (q (w 0x1dc21583cb0166 0x27c201dc693038a 0x22ec4b887f10712 0x242c2b8817100ee) (w 0x56401d88f111a6 0x31f44e2403b8562 0x18415f88e90436 0x6b405041598d26)) (q (w 0x4040178695012e 0x204471890b0d8e 0x4401d815911e2 0x2f3c21588e0805f) (w 0xee00885bd0c36 0x1dc0128d9d002d 0x18421a82bf067e 0x1a4c0e282d10362))) (q (q (w 0x176c57540618022 0x1a5403b809703da 0x18447888e30202 0xbe017861b0076) (w 0x284019824111d9 0x5c45c888950762 0xbc02382bf10fa 0x323201dc13300ee)) (q (w 0xee099803b047e 0x21f447682410255 0x940238097857e 0x14c446741598022) (w 0xec03b815907a2 0xc5465c403b805e 0x23dc1da8b17003a 0xee03b803b11d2))))) (q (q (q (q (w 0x1fc20acc0470481 0x226c469819d9b8e 0x220c0b8801d034b 0xec47888e31216) (w 0x9404b403b805e 0x11c008801500de 0x6a60df8daa812f 0xec04bc02f012d)) (q (w 0x540b881a4835b 0x6b4478890b1106 0x238201dc02f0076 0x16f430d8bf5011a) (w 0x11341e641a58022 0x25c0d241ad8762 0x67444140978076 0x23f400a88d3005e))) (q (q (w 0x25c008803b0b7a 0x5ec03e81b8805f 0x1dc4f0802f1bc2 0x25c47888e311fa) (w 0x4401d861b0b7a 0xcc09980a0805f 0x21f412088ed004a 0x5c40d6889500fe)) (q (w 0x238c023801100ee 0xee07c821a8067 0xce15f803311d1 0x9f4023800f1b85) (w 0xca007c31f005a 0x2f9c1644097811a 0x67634a8101062e 0x6743f882f71e31)))) (q (q (q (w 0x6760808c1f0fa2 0x674441800f0fe1 0x234a0cec0110102 0x1fc411a83051642) (w 0x67444d817b0df2 0x4404b80811216 0xed409140978066 0x139c3bd8252834b)) (q (w 0x31450d80d30126 0xc145958c770806 0x9f447980471bb2 0x4405786a7015a) (w 0x23c40b3887f0fda 0xcc04b88ef11ee 0x24e0e787ea8067 0x59e43e800f0fd5))) (q (q (w 0x2382049c09311c1 0x24c476802502ae 0x8c416e41ad8022 0x940d6889513b6) (w 0x4415f809311da 0x234017c033005e 0x23f40e787f08127 0x37a019c0330126)) (q (w 0x23404040939b8e 0x440178033035b 0x10ac0d2887e8067 0xcc05788f1005e) (w 0x76c44b41a58022 0xbe0178033034a 0xce229852b0351 0x21f418b81c51c5d)))))))) (q (q (q (q (q (q (q (w 0x238c0238241070e 0x238c0308166834b 0x18601780970c36 0x25e00880150255) (w 0x18447680150049 0x1860178011012e 0xf6c441408d811a 0x14c469409782f6)) (q (w 0x1fc41828097077a 0x2340ce889b0d4e 0x1840d68061005e 0x1bc47840538022) (w 0xbe0178053057e 0x4cc1d886bd0141 0xac03b84651722 0x1344444053805e))) (q (q (w 0x186017802b00a6 0x1294030803b04d5 0x53201dc011005e 0x443638697069e) (w 0x14c072806182de 0x1312029c02f0056 0x14c46c815902e2 0x6c25286970076)) (q (w 0xee008802f0056 0x186c01780610055 0x1863508e7080a7 0x186c36386970299) (w 0x105a046c16f0022 0x2346ae80978406 0x14c017802b02de 0x73c20e40538076)))) (q (q (q (w 0x129401d805311a2 0x44017802b0036 0x3aec1cd81e88077 0x14c0f8811e80a7) (w 0x6c0a5816f0282 0x1dc017802b0022 0x2f2c0ab403b8076 0x23630d80111102)) (q (w 0x1b2095c0150075 0x47a019c6ed0066 0x16c2036c11b04b6 0x1f8a02bc1a100ae) (w 0x1b208fc0c31bb2 0x31f43cc414d83e2 0x36741e241578436 0x714168843502ae))) (q (q (w 0x942b9826b0232 0x30c0cc41198022 0x56446e4157960e 0xec0958119004a) (w 0x129401580110036 0x1f404b4119805e 0x131403ec07702e2 0xec095811913b2)) (q (w 0xac00d84a50d2e 0x10b201dc011005e 0x129401d802b009a 0x55a04bc011005e) (w 0x524441816f03e2 0x1294008803b085a 0x25c03b802f0056 0x5ec6ae814c812f))))) (q (q (q (q (w 0xec21680971136 0x4401784a50056 0x25e07d8c668077 0x1f8208cc0f90165) (w 0x536023812b80be 0x7520abc5910076 0x714174801702ba 0xea0abc07702ae)) (q (w 0x98c14d4007800e 0x16440ac41678532 0x16f4207415982ae 0x49c56080a0833b) (w 0x3040d98a51062e 0x4cc34581570a82 0xec0a280d90c0a 0x67408388ed0b22))) (q (q (w 0x25c00a88e105f2 0x1a050c01102ae 0x12242c880a10696 0x2860ac8157069e) (w 0x3b404583050339 0x28406f8015012e 0x1d1c196408b8022 0x3ac0b340c18e4a)) (q (w 0x8c0b9410784fa 0x49e13e829b0532 0x3ac419484ef046d 0x128c562822d024e) (w 0x8c060875f020e 0x11c14c829b182a 0x30601d81a704fa 0x452083c1a70fc5)))) (q (q (q (w 0x51613881750042 0x9f422480e71325 0x69c06083030fe6 0x22c03b84890076) (w 0x182045c0a10b22 0x3f4088833b18be 0xba4059820f01e6 0x21d43458017012a)) (q (w 0x5e03b88a51516 0x5c0b4814501a9 0x22c244801500ee 0x5e2c8803b0142) (w 0x1bea030c1070075 0xb9c1b5836f04e2 0xb34093816d062e 0x1b1c2a08697034e))) (q (q (w 0xd2045c0110a22 0x5b403b803585a6 0x164405080610183 0x2cc1df81fa80c3) (w 0x2a2c43a869300ee 0x1eea06ac0a100c2 0x32a40ae82d301b2 0x1dc0b487e10ab2)) (q (w 0xec00b8511002a 0x5e06a80610b22 0x5c05080971129 0xd60b68034802f) (w 0x21f200bc0c1002d 0x17445240618432 0x4413e802511ba 0x6ac78e818480bb)))))) (q (q (q (q (q (w 0x904449889508e2 0xd2c023805d0d4e 0x4a45e440978022 0x237445288ed0072) (w 0xd82050c011004a 0x397423a8e0901a2 0x65444a84711566 0x1a9c12080191126)) (q (w 0x11c04b861b0142 0x5c2c8803b0a82 0x940db88dc812f 0x25c1da83390712) (w 0x442c8803b002e 0x3b6424187308143 0x1dc65c89cb197e 0x5c04b83b500de))) (q (q (w 0x48c650808881ab 0x3541da8011004a 0x1dc1da89cb0142 0x2582044c017012e) (w 0x398404586af0862 0x2b4103803b0a22 0x1d140cb40978d4e 0x30c0688709022e)) (q (w 0x3974704847502da 0x2374476847109d6 0x22413e8025008e 0x4400b85910076) (w 0x34402d40a180ee 0x2ec0758e5d09d6 0x22404f85110116 0x150435380ad040e)))) (q (q (q (w 0x72405085910076 0x2240ed801704fa 0x21d4542887a80b7 0x144400b805b0602) (w 0x2252044c5910076 0x1a4c08c409f834a 0x16c012888d038a 0x28603b8011002e)) (q (w 0x2842c8809f0112 0x5a40f180268113 0x9444681c500ee 0x22402d8011002e) (w 0x39742118926804f 0x21ec04fcab30a22 0x5c2c8803b0432 0x184013808900b6))) (q (q (w 0x4c200bc05b0112 0x272c013c0fb019a 0xa4030c077076a 0x5e2c8805b002e) (w 0x1d543bc814f0541 0xc64133850f0a16 0x81417c80b9024e 0x9f40238cdb027a)) (q (w 0x241c0034029834e 0x1f8a003c0171136 0x1c0d3834b0052 0x67445040298912) (w 0x229400881d902a2 0x1fba02dc489073e 0x22600a81550816 0x6640218c3905e5))))) (q (q (q (q (w 0x314023815d026e 0x3a2021c2f9176a 0x10c1ae8df503fa 0xd2c0118089018a) (w 0x11c0eb8bb51486 0x1c02d82f904fa 0x14843cb40438912 0x2f3c0818133176e)) (q (w 0xafc0218d450b72 0x1c00a80170052 0x1dc01a84890022 0x57450081988053) (w 0x6cc0ee824b06ba 0x6440118a3b0292 0x9bc17c8b071486 0x2ba44728077008e))) (q (q (w 0x9f444a82050ad6 0x20400a80ed0b72 0xd400880170052 0x194036402980ee) (w 0x13415f404385d2 0x25bc2e9820c809b 0x229443a80f91cca 0x341c1e6405b8052)) (q (w 0xafc081846514ea 0x2344448133029a 0x540148017111a 0x822032c05b00ee) (w 0x13bc75d82290186 0xbe4023825909ba 0x153c2208c2c80db 0x355c1a5806d0a1e)))) (q (q (q (w 0x57403b804700be 0x16c026806d8086 0x36408e405b80ca 0x5240fd808480cb) (w 0x30402d408180ee 0x1a3c00b808080b7 0xa402d887d11da 0x145409b8ea48053)) (q (w 0xd5c2e284010a2e 0x11c05b8a1b059a 0x49202dc31f05f2 0x3ba41f381e50e66) (w 0x24c409386af04a6 0x39840238007040e 0x1e28886a70da2 0x312404883e71435))) (q (q (w 0x220c43a818905f2 0xd2c7308251000e 0x5c0238511140e 0x7c2040c6a70912) (w 0x47c0cc814100a6 0x1dc244805b02de 0xa404082bf0102 0x5bc35e847a80a7)) (q (w 0x286c099846509ba 0x21d404682f91112 0xa404082bf00a6 0xd603b8035002a) (w 0x1b42888ca90fc5 0xa4026804302ba 0x7ec032404d806a 0xe5c00081eb0292))))))) (q (q (q (q (q (q (w 0x10c0ae8ca90fe2 0x8f415f851100ee 0xa40088017009a 0x10940584001806a) (w 0xb344c285e101a6 0x5447080b7176a 0x2394244827d063e 0x1faa01ac2f90d4e)) (q (w 0x10c470815d019e 0x11c01a887d002a 0x447188e50052 0x30444a4029802e) (w 0x802000c0010052 0x9dc13882e7031a 0xafc6a2891d00ba 0x243c4468039064a))) (q (q (w 0x400488dd0822 0xa603b8011002e 0x11c44182411135 0x42c003887a806b) (w 0x281c1a58251006a 0x4400080170a22 0x1312003c0290d4e 0xafc135801b00b6)) (q (w 0xa40008697000e 0x5dc52f40078022 0x3cc472e8e09091a 0x25c4698b590382) (w 0xa400080171106 0x42c0454035800e 0xb1a021c5110022 0xd4021887b039a)))) (q (q (q (w 0x1c00080110a22 0x1f408940358052 0xafc0bd801b02e2 0x400880350076) (w 0x1e003834f0052 0x2b943fd8305053d 0x229413881150322 0x351448e81d10252)) (q (w 0xe419282bf00ee 0x2446e8411121e 0x2600880170002 0xae2014c09f11a5) (w 0x14440088893039a 0xbe451c8282806b 0x400b8029006a 0x2435380070562))) (q (q (w 0x2403f82be8013 0x3c40034009800e 0x139436040078012 0x1a9c02386c309ea) (w 0x2618f82f9150a 0x60038001080d 0x1c42003c05f01bd 0x1d4c143849f18a2)) (q (w 0x3141ae831903fa 0x11c06f81631c42 0x243c13e8cdb122e 0x37fc5218bb50046) (w 0x23c00b80ef014a 0x4fc0088001094a 0x8e00880010912 0x2d4095402984c2))))) (q (q (q (q (w 0x12940118029008e 0x7444b40298002 0xee1e3887e806b 0xb40b3801d1c81) (w 0x9f418f800f1996 0xec00084a50912 0x42528029006a 0x292007c0230912)) (q (w 0x7646e808f0126 0x2d443d84090fc1 0x3c2e68001094a 0x3bc252800f003a) (w 0x1fba007c0110002 0x5fc001401d802a 0x16e400e87e9036a 0x32c18f827d0022))) (q (q (w 0x32c3f88001094a 0x22001c00f002e 0x4400b813511e6 0x2004c001094a) (w 0x377426e87f70376 0x4401785bb1816 0x760048001094a 0x5bc0dd84dd04ad)) (q (w 0x2400e83bd021e 0x4252802f0b76 0xe00780030022 0x22ec1c489f10fc1) (w 0x5443d812910fe 0xc741892300ee 0xe0078011002e 0x16e41cf83bd0fc5)))) (q (q (q (w 0x44001889b10ea 0x37a001c00f002e 0x4400084a51b8a 0x351400a88dd04fa) (w 0x3c001808f014a 0x407784a5002e 0x76c00040038022 0x67a001c0030013)) (q (w 0x9c3fb800f88b6 0x3bc00b87f1044e 0x400186950022 0x1a540078026803b) (w 0xc008801701de 0x106c46c400f8002 0x2fc080801711a6 0x8e00080030d2a))) (q (q (w 0x142468d846f0e0d 0x740078023155e 0x47406189ed02ba 0x4001810100ee) (w 0x302c6f2896a803b 0x4740ae80c3003a 0x40434a807713da 0x2b6200ec0010006)) (q (w 0x1a544f6811d02ba 0x9ec00080030202 0x8e17b80030522 0x57c0578c1f0fad) (w 0xb2418b83571c42 0x29406f82f70046 0x4407784a5003a 0x400181010d2a)))))) (q (q (q (q (q (w 0x9c1ca818e803b 0x6f40078bcf0326 0x5c00880770166 0x400181010d2a) (w 0x1eea000c009003a 0x4040514003985a 0x3e000825c8013 0x36a008c50d0b0d)) (q (w 0x2200bc001051a 0x26000869501c2 0x77c04a82210095 0x2ac52f401d8386) (w 0x201c03181148047 0x40d1809b00ee 0x2ad403584548053 0xbe15487fa805b))) (q (q (w 0x150400a85010051 0x27451f4029801e 0x16473483cd1396 0xb640168115012a) (w 0x10640e3806f00ee 0x286a01ac0010346 0xd201dc0010046 0xa600780290a82)) (q (w 0x10643488919004d 0x8c51c40358002 0x150400a8893032a 0x228a011c0010d4e) (w 0x38640c140438062 0xbc46e404b8a22 0x940d184770096 0xbe0008029002a)))) (q (q (q (w 0x56c153812d1a29 0x85c11780510cb2 0x45404a859701ee 0x1dc403802d02a6) (w 0x68c20c81c70132 0x222c70c891f0002 0x2ad2026c02f0052 0x420c80750342)) (q (w 0x84410a801080a3 0x40d181150832 0x5ac1e480548023 0x3dc008821704f2) (w 0x8e4028802d00b2 0x71c03b8115012a 0x247c00081a30832 0xd3c381888b1c32))) (q (q (w 0xa4017804d0a82 0x22940d180228023 0x400a8031004a 0x400880430022) (w 0x68c03b83648023 0x2d1c33080010832 0xda2011c0110d46 0x42888e1907d6)) (q (w 0x1c0434185be8053 0x15040c380230d46 0x1a8a011c0010022 0x15040008031090e) (w 0x4600880230c36 0xd5c0af82ed0f91 0x224c0d187e9017a 0xc7c00080150062))))) (q (q (q (q (w 0x224c5d588db0296 0x5446c88cf0062 0xa9a011c0010022 0x4155402f8002) (w 0x13600080d68087 0x38a028c00101b9 0x41f940538002 0x16e00083fa80ab)) (q (w 0xa2202ec0010831 0x414540638002 0x1b6000899480cb 0x16fa037c001134d) (w 0x425340758002 0x1fe00084b080fb 0xe0a040c0010969 0x429140858002))) (q (q (w 0x22e000817c8113 0x168a046c0010aed 0x42d3408f8002 0x24e00085dc8123) (w 0x189204ac0010c11 0x431940978002 0x26e00086428133 0xda204ec0010c9d)) (q (w 0x4397409f8002 0x28e00082d68143 0xdd2052c0010cfd 0x434d40ab8002) (w 0x1ce0008072815b 0x164a058c00105b1 0x407040b38002 0x2de00083d6816b)))) (q (q (q (w 0xc205cc0010345 0x402240318002 0x13e000804e808b 0x29a00fc001003d) (w 0x40e340a78002 0x2f600081f48177 0x111a05fc001074d 0x40a940c18002)) (q (w 0x32e0008308818b 0x4ba034c00100d1 0x278401640018002 0x33605c805d0176) (w 0x2e4405c81050fd9 0x8bc032802f05ce 0xb40cd811500b2 0x1644008805d0176))) (q (q (w 0x332017c0230172 0x16600888f70b22 0x198404c875d1281 0x19605c805d00ea) (w 0x246c00d8059001d 0x4447b802300ca 0x13408d402f805e 0x176404681f1156a)) (q (w 0x23dc01a82be80b3 0xd6017801111e2 0x17405c80bb0415 0xd400d800f006a) (w 0x4e4486408d8046 0x35b422c40999762 0x2eac019891f002a 0xbc48680230132))))))))) (q (q (q (q (q (q (w 0x228c04680351756 0xd4018808d1756 0x6c00988e88067 0x242c033891b004a) (w 0x8c01780350066 0x2b2401d4023802a 0x8c00a887b0172 0x945d5888a805f)) (q (w 0x222443f802f111a 0x8e00880150046 0x544678b010075 0x32a017c0b90022) (w 0xbe017803380ee 0x236a01ac2a311d5 0x4c066403b8296 0x8c30d8015004a))) (q (q (w 0x2bc47c4013801e 0x247c02480cc811b 0x44046800f0026 0x94476400f805e) (w 0x6c47d401391d6 0xcc47c401b804a 0x44007801b0093 0x3e00a802f0076)) (q (w 0x3c011861b00c9 0x46015808c801f 0x17404d80bb1569 0x2e400e800f0172) (w 0x23a007c00f017a 0x407d80270cca 0x6007805b016a 0x47460783b70165)))) (q (q (q (w 0x407d800f00ee 0x13c1cd803c802b 0x3140b581f1010e 0x1dc0998059023a) (w 0x2334474801d816a 0x446f4015802a 0x13c0214023919e 0x1faa013c05b00a6)) (q (w 0x51a017c8ab00be 0xf62eb8f0b10a2 0x27ec3e4816b0161 0x54000887b063e) (w 0x1f2c0b580588003 0x443e831f13f6 0x1f8a000c023002a 0x227444c802386a2))) (q (q (w 0x1400088a3001e 0x10e0048001802a 0x6cc0e2817911a5 0x43416482cb062e) (w 0x1a5402188db179a 0x403180150c36 0xc840414043801e 0x2adc53d8c570032)) (q (w 0x7c2de86a7007a 0x22ac47588e111be 0xac40c08043112a 0x600780150002) (w 0x303a00ac69100c1 0x4740268051044a 0x122400cc00f00ee 0x3242000c00101f6))))) (q (q (q (q (w 0xb408a80890c6a 0x3d46148051009e 0x6603b801901fe 0x5ac08b80c31551) (w 0x57404f402d80e2 0x1340288ab4807b 0x1a40808077023a 0x225401788de8087)) (q (w 0x4ea000c0310002 0x2017c30700f6 0x146109804d8146 0x14400080a311bd) (w 0x1352028c001030e 0x238434b80351156 0x237c028800f11ca 0x2262000c001009a))) (q (q (w 0x201ac00f1c32 0x2a4322404d9c32 0x5843e1827308d2 0x1dc3f187ab02ba) (w 0x3c0008e19032a 0x14636386ff003a 0x40288e191141 0xf9c3c1803680a3)) (q (w 0x17f420982511e26 0xb344bb831b0b8e 0x1a9c28885b90ad6 0x144474b80470fde) (w 0x97c1e24037801e 0x2046d84047837a 0x1f843f88063038a 0x144474b805b016a)))) (q (q (q (w 0x144455f88d280a7 0x17602783ca80b3 0x144400f830100b1 0xde01b80530096) (w 0xefc03b81fb014d 0x16e415c804b80b6 0x14e0078899094a 0x1a4c165805d1025)) (q (w 0x18c029889b038a 0xf5201bc03710ea 0x20416d82c50122 0x1fc1fb804703de) (w 0x16c05a83bf017e 0x128446d404780c6 0x228c445801f008e 0x14400080371236))) (q (q (w 0x228c74b87f8803f 0x2ac01e87aa806f 0x40268a0b0cc6 0xa4449403d803e) (w 0xa601e80011c32 0x144474b80730fc1 0xa4000805514ae 0x8a00fc031003e)) (q (w 0xac40028e19113a 0x42888035006e 0x32dc1934023803e 0xa62de8eab182e) (w 0x144444c8e970fdd 0x30440144035801e 0x3c2eb86a70a22 0x14440118035006e)))))) (q (q (q (q (q (w 0x1c04351801f0002 0xc4363801f0c36 0xe2000c0010056 0x5bc058401f8b7a) (w 0x601980008047 0xbaa014cc290239 0x228a015c16f016a 0x13c11540358062)) (q (w 0x23bc02f87ee806f 0x240c48280250056 0xf60028001001e 0x137c02780ad0129) (w 0x12240378077023a 0x40028006808f 0x1c01980ae800f 0x24c01440078002))) (q (q (w 0x16643fc4029816a 0xf42eb84eb009b 0xa401d80191236 0x400388eb00ee) (w 0x64011808c8033 0x1e000800711d6 0x53c4d582fd19c5 0x3564527401989c2)) (q (w 0x310458a80190a96 0x16e42b58547187a 0x1fcc036800302ca 0xe2dc803900be) (w 0xc00cc02b0021 0x1c01c803b000a 0xe000803d0b72 0x1f8400cc05f0031)))) (q (q (q (w 0xe401d80050006 0x4003803d0b72 0x1152011c0470007 0x3dc26f8029809e) (w 0x1462388084809f 0x99a029c50f1d2d 0xbfc0638357005e 0x1de43be8a710656)) (q (w 0x13ac238807919ae 0x14c17f81631aae 0x5ac0278a0e805f 0x1fe4028802f0faa) (w 0x164401e80050022 0xc03b888b1226 0x400380230076 0x31c72e40038066))) (q (q (w 0x335c03c83dd0e2a 0x58c17f8d5709d6 0x11a41c48436800f 0x1dc0b5802d04e6) (w 0xb623881f28047 0x1fc47689c50475 0x16c00480b5004e 0x4a004c00100c6)) (q (w 0x2600080090086 0xec0128d450071 0xc2c880090096 0x247a004c001001e) (w 0xc004800100fa 0xc00a890e8007 0x2ad2004c00111da 0x1dc04a811d00ae))))) (q (q (q (q (w 0x5c05b80ad0112 0xec01080a100b6 0x4e0008003121e 0x6ac246838d0089) (w 0x6c00f84eb00be 0x4482848908e2 0x22340048013001e 0x50a004c001000a)) (q (w 0x474605834f0a82 0x2d403b808b0242 0x94001834f0fe2 0x1400080250032) (w 0x4e02380098012 0x85c3fc804106cd 0x1dc06480c503ee 0x118c2a084eb069e))) (q (q (w 0x247c001890d0026 0x13200ac0010012 0x13ac00a891b0bae 0xc481801308c6) (w 0x24024800f0012 0x243c02580248013 0xdc06040138002 0x1cb46d883f700d6)) (q (w 0x40318013038a 0x2432009c0090006 0x18c009891f0316 0xe00080030012) (w 0x42448021012d 0x1c01187d68013 0xb448b87fb00a6 0x2446e80a3120a)))) (q (q (q (w 0x19c4878bab11f6 0x1e00780010006 0x1c0f880f70051 0x1a5c051800b00ee) (w 0xc033888d000a 0x32c38040058002 0x14001834f0d46 0x1a0c03a400580ee)) (q (w 0x1cc0018005000f 0xc445240038006 0xea002c0010006 0xc0728001003a) (w 0xb9c33880a48013 0x2d404e81090156 0x3c44c861b1d9e 0x4004803b0006))) (q (q (w 0xc01a40098062 0xac44b40098012 0x4004803b0006 0x400480108017) (w 0x1401d800b007e 0x9401a40098002 0xc00280090912 0x1400388a4800b)) (q (w 0x1400680010006 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u37 Z1913 37),Z2829⟩,⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R Z2998 u126 126)⟩,⟨⟨(R u76 Z548 76),Z4144,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1517,(R (R Z2378 u78 78) u126 126),(R Z3314 u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z35,Z4001,Z35,Z35⟩,(R u85 Z1112 85),(R u37 Z1970 37),Z2871⟩,⟨⟨Z401,Z4075,Z401,Z401⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2168,(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1562,Z2411,Z3380⟩,⟨Z923,Z1758,(R (R Z2618 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),Z2020,Z2909⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,Z1381,Z2222,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z755 79),Z1592,Z2435,Z3495⟩,⟨Z969,Z1817,(R (R Z2670 u20 20) u36 36),Z3902⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4039,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1216,Z2052,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z501 76),Z4125,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1488 85),(R u62 Z2332 62),Z3261⟩,⟨Z792,Z1640,(R Z2484 u108 108),Z3610⟩,⟨(R Z1038 u116 116),(R u101 Z1890 101),(R u62 Z2770 62),(R Z3945 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3987,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1084 21),(R u101 Z1933 101),Z2839⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4061,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1265 121),Z2117,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z555 79),Z4149,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1521,Z2382,Z3319⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R Z2590 u116 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R Z1983 u167 167),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z405,Z4082,Z405,Z405⟩,(R Z1337 u92 92),Z2183,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z656 79),(R Z1577 u15 15),(R u79 Z2415 79),Z3424⟩,⟨Z928,Z1785,Z2639,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4025 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R Z2033 u36 36),(R u57 Z2924 57)⟩,⟨⟨Z469,Z4101,Z469,Z469⟩,(R Z1390 u92 92),(R u37 Z2290 37),Z3227⟩,⟨(R u79 Z760 79),(R u79 Z1598 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨Z980,(R (R u100 Z1867 100) u116 116),(R u37 (R u21 Z2719 21) 37),Z3907⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1221,(R u100 Z2056 100),(R u121 Z2940 121)⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,Z1501,Z2340,Z3296⟩,⟨(R (R Z799 u12 12) u15 15),Z1652,Z2488,Z3632⟩,⟨(R u21 Z1049 21),(R u101 Z1895 101),Z2792,(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2850⟩,⟨⟨(R u79 Z335 79),Z4066,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z592 76),Z4155,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1550 u78 78) u126 126),Z2388,Z3325⟩,⟨Z883,(R Z1735 u36 36),Z2594,Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u101 Z1988 101),Z2893⟩,⟨⟨(R u1 Z415 1),Z4086,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨Z674,Z1583,Z2420,Z3430⟩,⟨Z934,(R u100 Z1797 100),(R Z2644 u116 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4029 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,(R u100 Z2044 100),(R u57 Z2928 57)⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,(R u21 Z1449 21),(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),Z1609,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨Z985,(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101),Z3911⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4047,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1226,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4134,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u62 Z1507 62),Z2344,Z3300⟩,⟨(R u79 Z811 79),Z1656,Z2537,Z3644⟩,⟨(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2806,(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2858⟩,⟨⟨(R Z376 u136 136),Z4071,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u108 108),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4161,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1554,(R Z2404 u15 15),Z3351⟩,⟨(R Z906 u20 20),(R u100 Z1752 100),Z2610,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u101 Z1998 101),Z2905⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2218 u108 108),(R Z3155 u126 126)⟩,⟨(R Z695 u142 142),(R u79 Z1587 79),(R u79 Z2426 79),Z3471⟩,⟨(R Z957 u20 20),(R u100 Z1801 100),Z2649,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u20 20),(R u100 Z2048 100),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z489 76),Z4120,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3246⟩,⟨(R u79 Z775 79),(R (R Z1630 u64 64) u160 160),Z2476,Z3560⟩,⟨Z1021,(R u37 Z1879 37),Z2765,(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z258,Z4052,Z258,Z258⟩,Z1232,(R u57 Z2080 57),(R u121 Z2976 121)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4138,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u62 Z1513 62),(R u62 Z2349 62),Z3310⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1666 1) 37),Z2548,Z3661⟩,⟨(R u85 Z1073 85),(R u37 Z1908 37),Z2814,(R Z3958 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R u37 Z1915 37),Z2830⟩,⟨⟨Z285,Z4058,Z285,Z285⟩,(R u57 Z1248 57),(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨(R u79 Z550 79),Z4145,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u62 Z1518 62),(R (R Z2379 u78 78) u126 126),(R Z3316 u126 126)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u37 Z1971 37),Z2872⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,Z1331,(R Z2169 u108 108),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨Z618,Z1566,(R u79 Z2412 79),Z3412⟩,⟨Z924,Z1763,(R (R Z2619 u59 59) u179 179),Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4021 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2025,(R Z2910 u116 116)⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1384,Z2276,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2437,Z3496⟩,⟨Z970,(R u100 Z1845 100),Z2700,Z3903⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4040,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1217,Z2053,(R u121 Z2937 121)⟩,⟨⟨Z505,Z4126,Z505,Z505⟩,(R u85 Z1493 85),Z2333,Z3262⟩,⟨Z793,Z1646,Z2485,Z3611⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1891 101),(R u62 Z2771 62),(R Z3946 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1085 21),(R u101 Z1934 101),Z2840⟩,⟨⟨(R u79 Z331 79),Z4062,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1268 121),Z2135,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z556 79),Z4150,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1527,Z2383,Z3321⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,(R Z2591 u116 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R Z1338 u92 92),Z2188,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z657 79),(R Z1579 u15 15),Z2416,Z3425⟩,⟨Z929,(R Z1787 u36 36),(R Z2641 u116 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4026 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R Z2034 u36 36),(R u57 Z2925 57)⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,(R Z1391 u92 92),(R Z2299 u173 173),Z3231⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3517⟩,⟨Z982,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u37 (R u21 Z2720 21) 37),Z3908⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4044,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1222,Z2057,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,Z1503,(R u62 Z2341 62),Z3297⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1653 u92 92),(R u57 Z2490 57),Z3635⟩,⟨(R u21 Z1050 21),(R u101 Z1896 101),Z2795,(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1105 85),(R u101 Z1941 101),Z2853⟩,⟨⟨(R u79 Z344 79),Z4068,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1280 121),(R (R Z2142 u58 58) u170 170),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z593 76),Z4156,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1551 u78 78) u126 126),Z2390,Z3326⟩,⟨Z901,(R u100 Z1749 100),Z2600,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u101 Z1995 101),Z2894⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z683,Z1584,(R u79 Z2421 79),Z3447⟩,⟨Z936,(R u100 Z1798 100),(R Z2645 u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z480 u12 12),Z4117,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1452 21),(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),(R (R Z1627 u28 28) u160 160),Z2465,Z3524⟩,⟨Z988,(R u37 Z1874 37),(R u101 (R u85 Z2746 85) 101),Z3913⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4049,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1227,(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z541 76),Z4135,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u62 Z1510 62),(R u62 Z2345 62),Z3307⟩,⟨(R u79 Z812 79),(R Z1657 u92 92),Z2541,Z3645⟩,⟨(R u85 Z1064 85),Z1905,Z2811,(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2859⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2165 u108 108),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4162,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,Z1557,(R Z2406 u15 15),Z3352⟩,⟨Z920,(R u100 Z1753 100),Z2613,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4017 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2219 u108 108),(R u62 Z3166 62)⟩,⟨(R Z697 u142 142),Z1588,(R u79 Z2427 79),Z3475⟩,⟨(R Z959 u20 20),Z1808,Z2652,Z3899⟩⟩,⟨⟨⟨Z139,Z4035,Z139,Z139⟩,Z1213,(R u100 Z2049 100),(R u121 Z2933 121)⟩,⟨⟨Z495,Z4121,Z495,Z495⟩,(R u85 Z1481 85),Z2325,Z3258⟩,⟨(R u79 Z776 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2477,Z3598⟩,⟨Z1027,(R u37 Z1885 37),Z2766,(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,Z1235,Z2086,(R u121 Z2980 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4140,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1514,Z2351,(R Z3311 u126 126)⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1672 1) 37),Z2553,Z3663⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),Z2815,(R Z3960 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3985,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1082 21),(R Z1931 u166 166),Z2837⟩,⟨⟨Z286,Z4059,Z286,Z286⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z551 79),Z4147,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u62 Z1519 62),(R (R Z2380 u78 78) u126 126),Z3317⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2588 u116 116),Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u37 Z1972 37),Z2875⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,(R Z1335 u92 92),Z2170,Z3105⟩,⟨(R (R Z639 u5 5) u15 15),Z1571,Z2413,Z3415⟩,⟨Z925,Z1765,(R (R Z2620 u59 59) u179 179),Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4023 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1169 85),Z2026,(R Z2911 u116 116)⟩,⟨⟨Z465,Z4097,Z465,Z465⟩,(R Z1388 u92 92),(R u37 Z2278 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),Z2439,Z3500⟩,⟨Z971,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u37 (R u21 Z2710 21) 37),Z3904⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4041,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1219,(R u100 Z2054 100),(R u121 Z2938 121)⟩,⟨⟨(R Z510 u78 78),Z4127,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1496,(R u62 Z2335 62),Z3263⟩,⟨Z797,Z1647,(R Z2486 u108 108),Z3612⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1892 101),Z2776,(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3989,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1102 u150 150),(R u101 Z1936 101),Z2841⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨⟨(R u79 Z557 79),Z4151,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1537,Z2385,Z3322⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,Z2592,Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1339,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u79 Z660 79),Z1580,(R u79 Z2417 79),Z3427⟩,⟨Z930,(R Z1788 u36 36),(R Z2642 u116 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R u100 Z2042 100),(R u57 Z2926 57)⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,(R Z1392 u92 92),(R u101 Z2304 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z767 79),Z1601,(R (R Z2459 u64 64) u176 176),Z3519⟩,⟨Z983,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u101 (R u85 Z2736 85) 101),Z3909⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4045,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1223,Z2061,(R u121 Z2942 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4132,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u62 Z1504 62),Z2342,Z3298⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1654 u92 92),Z2511,Z3639⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R Z2803 u126 126),(R Z3952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),Z1957,Z2855⟩,⟨⟨(R Z349 u69 69),Z4069,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z596 76),Z4157,(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R Z1552 u78 78) u126 126),Z2394,Z3327⟩,⟨Z903,(R u100 Z1750 100),Z2604,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),Z2895⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,Z2211,(R u121 Z3144 121)⟩,⟨Z684,(R u79 Z1585 79),(R u79 Z2424 79),Z3449⟩,⟨Z954,(R u100 Z1799 100),Z2646,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4031 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,Z2046,(R u121 Z2930 121)⟩,⟨⟨(R Z481 u12 12),Z4118,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1456 21),(R u101 Z2317 101),Z3241⟩,⟨(R u79 Z773 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2471,Z3525⟩,⟨Z1016,(R u37 Z1875 37),Z2753,Z3915⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4050,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1228,(R u57 Z2074 57),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z542 76),Z4136,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1511,(R u62 Z2346 62),Z3308⟩,⟨(R u79 Z813 79),(R Z1658 u92 92),Z2545,Z3649⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),Z2812,(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2860⟩,⟨⟨Z399,Z4073,Z399,Z399⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2166 u108 108),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4164,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1558,(R Z2408 u15 15),Z3372⟩,⟨Z921,(R u100 Z1754 100),(R (R Z2615 u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨Z87,(R Z4018 u20 20),Z87,Z87⟩,(R u85 Z1159 85),Z2011,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2220 u108 108),(R u62 Z3178 62)⟩,⟨(R u79 Z751 79),(R u79 Z1589 79),(R u79 Z2428 79),Z3488⟩,⟨Z967,Z1809,Z2658,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4036,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1214,(R u100 Z2050 100),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z499 76),Z4123,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1482 85),Z2329,Z3259⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3608⟩,⟨(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),(R u62 Z2767 62),(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4055,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u57 Z1239 57),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z546 76),Z4141,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u62 Z1515 62),Z2356,(R Z3312 u126 126)⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),Z2560,Z3665⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),Z2823,(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3986,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u101 Z1932 101),Z2838⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4060,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1256,(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨⟨Z554,Z4148,Z554,Z554⟩,(R u62 Z1520 62),(R (R Z2381 u78 78) u126 126),Z3318⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R Z2589 u116 116),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z404,Z4081,Z404,Z404⟩,(R Z1336 u92 92),Z2181,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1574 u15 15),Z2414,Z3418⟩,⟨Z927,Z1782,Z2636,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4024 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),Z2031,(R u57 Z2923 57)⟩,⟨⟨Z466,Z4098,Z466,Z466⟩,(R Z1389 u92 92),(R u37 Z2287 37),Z3211⟩,⟨(R u79 Z758 79),Z1597,Z2444,Z3501⟩,⟨Z972,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4042,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1220,(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1500,(R u62 Z2339 62),Z3295⟩,⟨(R (R Z798 u12 12) u15 15),Z1648,(R Z2487 u108 108),Z3613⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1894 101),Z2791,(R Z3948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z2849⟩,⟨⟨(R u79 Z334 79),Z4065,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,(R (R Z1549 u78 78) u126 126),Z2387,Z3323⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1734 u36 36),(R Z2593 u116 116),Z3704⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u101 Z1987 101),Z2889⟩,⟨⟨(R u1 Z414 1),Z4085,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1340 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1582 79),(R u79 Z2418 79),Z3428⟩,⟨Z932,(R u100 Z1796 100),(R Z2643 u116 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,(R u100 Z2043 100),(R u57 Z2927 57)⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,Z1393,(R u101 Z2307 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z768 79),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨Z984,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u101 (R u85 Z2742 85) 101),Z3910⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4046,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1225,Z2064,(R u121 Z2943 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4133,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1506,(R u62 Z2343 62),Z3299⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1655 u92 92),(R u121 Z2516 121),Z3641⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R Z2804 u126 126),(R Z3953 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),Z1958,Z2856⟩,⟨⟨Z369,Z4070,Z369,Z369⟩,Z1305,Z2161,Z3052⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4160,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1553,Z2399,Z3328⟩,⟨(R Z904 u20 20),(R u100 Z1751 100),Z2606,Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R u101 Z1997 101),Z2900⟩,⟨⟨(R u65 Z437 65),Z4089,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2217 u108 108),(R u121 Z3150 121)⟩,⟨Z687,Z1586,Z2425,Z3470⟩,⟨Z956,(R u100 Z1800 100),Z2648,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4033 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,Z2047,(R u121 Z2931 121)⟩,⟨⟨(R u76 Z488 76),Z4119,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1458 21),(R u101 Z2320 101),Z3245⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2475,Z3546⟩,⟨Z1018,(R u37 Z1878 37),(R u62 Z2764 62),Z3917⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4051,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1230,(R u57 Z2076 57),(R u121 Z2975 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4137,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1512,(R u62 Z2348 62),Z3309⟩,⟨(R u76 Z820 76),Z1659,Z2547,Z3651⟩,⟨(R u85 Z1068 85),(R u37 Z1907 37),Z2813,(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z2863⟩,⟨⟨Z400,Z4074,Z400,Z400⟩,(R (R Z1313 u58 58) u154 154),(R Z2167 u108 108),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4166,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1560,Z2409,Z3375⟩,⟨Z922,Z1755,(R (R Z2616 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨Z88,(R Z4019 u20 20),Z88,Z88⟩,(R u85 Z1166 85),Z2019,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1367 u59 59) u155 155),(R Z2221 u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z753 79),(R u79 Z1591 79),Z2429,Z3491⟩,⟨Z968,Z1811,(R Z2669 u20 20),Z3901⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4037,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1215,Z2051,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z500 76),Z4124,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1487 85),Z2330,Z3260⟩,⟨Z791,Z1634,(R Z2483 u108 108),Z3609⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1889 101),(R u62 Z2768 62),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4056,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z547 76),Z4143,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u62 Z1516 62),Z2366,(R Z3313 u126 126)⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨(R u21 Z1078 21),(R u37 Z1912 37),Z2824,(R Z3982 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
