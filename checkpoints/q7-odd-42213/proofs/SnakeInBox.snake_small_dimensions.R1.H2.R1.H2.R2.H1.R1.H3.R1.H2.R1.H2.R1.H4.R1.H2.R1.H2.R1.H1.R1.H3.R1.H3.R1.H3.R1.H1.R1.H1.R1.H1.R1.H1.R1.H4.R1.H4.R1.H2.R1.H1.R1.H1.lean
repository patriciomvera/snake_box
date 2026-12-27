import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2716816 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1153027620096901296) (lf 9445881521099733975230) (lf 141838207991812)) (node (lf 118209782145171) (lf 14698602707) (lf 3342687) (lf 118209782145171)) (node (lf 11745419407) (lf 53332690034775) (lf 11745419407) (lf 11745419407)) (node (lf 1548349) (lf 8523735119) (lf 1548349) (lf 1548349))) (node (node (lf 145136138895364) (lf 972891882010476680) (lf 3293443) (lf 145136138895364)) (node (lf 122058542596238) (lf 1761367) (lf 100067638165556) (lf 122058542596238)) (node (lf 1466419) (lf 17114603743) (lf 1466419) (lf 1466419)) (node (lf 12953559221) (lf 2056437) (lf 12953559221) (lf 12953559221))) (node (node (lf 11745222791) (lf 15906480269) (lf 3227943) (lf 11745222791)) (node (lf 12282290311) (lf 15101272277) (lf 12282290311) (lf 12282290311)) (node (lf 32988906012692) (lf 9445746397716005191888) (lf 32988906012692) (lf 32988906012692)) (node (lf 11732417495893935570990) (lf 2056315) (lf 11732417495893935570990) (lf 11732417495893935570990))) (node (node (lf 1243022085866012676) (lf 6510223377) (lf 3178821) (lf 1243022085866012676)) (node (lf 15906250925) (lf 12839492372788973043788) (lf 15906250925) (lf 15906250925)) (node (lf 7010591510958326464662) (lf 1941613) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114325175) (lf 68727664902204) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 4630683653) (lf 1459212463857246212) (lf 141304359002337) (lf 4630683653)) (node (lf 118209782145159) (lf 51132995510293) (lf 3219847) (lf 118209782145159)) (node (lf 8781505959783715618958) (lf 69825498701903) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 35738221977645) (lf 7449976913) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 9731907717) (lf 181425459019852) (lf 3178761) (lf 9731907717)) (node (lf 3557138469) (lf 51682885648406) (lf 138550679928886) (lf 3557138469)) (node (lf 3959873587) (lf 14967038159) (lf 3959873587) (lf 3959873587)) (node (lf 12685058221) (lf 2023635) (lf 12685058221) (lf 12685058221))) (node (node (lf 936828446616682632) (lf 7449747535) (lf 3244331) (lf 936828446616682632)) (node (lf 385069) (lf 8255168603) (lf 385069) (lf 385069)) (node (lf 9002857885867424759972) (lf 1153045214564909264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140200686117051) (lf 8523833435) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 117110136283283) (lf 15101206733) (lf 3244363) (lf 117110136283283)) (node (lf 8707709976289488437388) (lf 14832853205) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076653869361651826838) (lf 8389501005) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 35738356260897) (lf 9445872513900345131196) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 2617434119) (lf 5839118407) (lf 141304291885280) (lf 2617434119)) (node (lf 1532059) (lf 50583239688212) (lf 1474612) (lf 1532059)) (node (lf 4362477585) (lf 123710025195735) (lf 4362477585) (lf 4362477585)) (node (lf 11658630518499585720364) (lf 7382859824) (lf 11658630518499585720364) (lf 11658630518499585720364))) (node (node (lf 11611021453) (lf 5436448837) (lf 3293463) (lf 11611021453)) (node (lf 12148056197) (lf 8191327264458147414166) (lf 12148056197) (lf 12148056197)) (node (lf 12550840499) (lf 53332690051153) (lf 12550840499) (lf 12550840499)) (node (lf 1564735) (lf 1728691) (lf 1564735) (lf 1564735))) (node (node (lf 1204243) (lf 7449862223) (lf 3309875) (lf 1204243)) (node (lf 4094042157) (lf 53332555817045) (lf 4094042157) (lf 4094042157)) (node (lf 9002857885867424645268) (lf 884772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12953575599) (lf 16980599003) (lf 12953575599) (lf 12953575599))) (node (node (lf 117110136283269) (lf 5839167571) (lf 3244381) (lf 117110136283269)) (node (lf 7449485359) (lf 15101305045) (lf 7449485359) (lf 7449485359)) (node (lf 12953526455) (lf 139104127393965) (lf 12953526455) (lf 12953526455)) (node (lf 35738289143840) (lf 9445872510601273245884) (lf 35738289143840) (lf 35738289143840)))) (node (node (node (lf 13355786375) (lf 13893165191) (lf 3187075) (lf 13355786375)) (node (lf 120958896734348) (lf 9003002018649834406036) (lf 1753174) (lf 120958896734348)) (node (lf 12953460909) (lf 140202833862871) (lf 12953460909) (lf 12953460909)) (node (lf 12953559227) (lf 1007667) (lf 12953559227) (lf 12953559227))) (node (node (lf 9731956871) (lf 7315497029) (lf 3178789) (lf 9731956871)) (node (lf 3691307015) (lf 9076798001593970114710) (lf 3691307015) (lf 3691307015)) (node (lf 1482805) (lf 53332622934096) (lf 1482805) (lf 1482805)) (node (lf 69823350956087) (lf 16443416757) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 7748434236364146507923) (lf 8781650092566125265038) (lf 3277119) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 68725987057749) (lf 7315234853) (lf 7315234853)) (node (lf 34088551858214) (lf 901190) (lf 34088551858214) (lf 34088551858214)) (node (lf 140200551866551) (lf 2072701) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1252030384766599174) (lf 5839151123) (lf 3211615) (lf 1252030384766599174)) (node (lf 4228243471) (lf 14832804045) (lf 4228243471) (lf 4228243471)) (node (lf 4228341811) (lf 909391) (lf 4228341811) (lf 4228341811)) (node (lf 9445602264933595545776) (lf 69827176546366) (lf 9445602264933595545776) (lf 9445602264933595545776))))) (node (node (node (node (lf 9798992004) (lf 1613893) (lf 9445881521099197104318) (lf 9798992004)) (node (lf 12282159239) (lf 14430134419) (lf 3285391) (lf 12282159239)) (node (lf 16040452263) (lf 69825498701915) (lf 16040452263) (lf 16040452263)) (node (lf 35738222026805) (lf 8523735087) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 9731907719) (lf 647245) (lf 3318163) (lf 9731907719)) (node (lf 53330676293649) (lf 52232641470535) (lf 105565196386356) (lf 53330676293649)) (node (lf 3691421747) (lf 14967070935) (lf 3691421747) (lf 3691421747)) (node (lf 139101174472885) (lf 2007251) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13892706439) (lf 1695823) (lf 3326247) (lf 13892706439)) (node (lf 1450151) (lf 123159866687700) (lf 1450151) (lf 1450151)) (node (lf 29140413874196) (lf 1013431976714764496) (lf 29140413874196) (lf 29140413874196)) (node (lf 11732696719620923932718) (lf 8523849851) (lf 11732696719620923932718) (lf 11732696719620923932718))) (node (node (lf 1243039678052057092) (lf 15101206735) (lf 3211591) (lf 1243039678052057092)) (node (lf 12684992677) (lf 123709890978005) (lf 12684992677) (lf 12684992677)) (node (lf 9076653869361651925158) (lf 1024109) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114325167) (lf 68727664771132) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 4630814725) (lf 14295867589) (lf 141304359002305) (lf 4630814725)) (node (lf 155035032051730) (lf 50583239802948) (lf 3309947) (lf 155035032051730)) (node (lf 1450033) (lf 69825364451415) (lf 1450033) (lf 1450033)) (node (lf 68723839311925) (lf 7449976881) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1122437) (lf 1794255) (lf 3178773) (lf 1122437)) (node (lf 3557072901) (lf 47834259308566) (lf 139650191573046) (lf 3557072901)) (node (lf 3691405331) (lf 17114587351) (lf 3691405331) (lf 3691405331)) (node (lf 139100905971885) (lf 2023603) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 936845489248256140) (lf 6375989319) (lf 3260715) (lf 936845489248256140)) (node (lf 163831125229612) (lf 4501428942933745877018) (lf 163831125229612) (lf 163831125229612)) (node (lf 9002857885867424759956) (lf 1153045214430691536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 106115691372719) (lf 8523833403) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 12147925125) (lf 14027432081) (lf 3260747) (lf 12147925125)) (node (lf 1433647) (lf 16980353243) (lf 1433647) (lf 1433647)) (node (lf 9076653868811560468630) (lf 8389500973) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 35738356162593) (lf 9445872513900345000124) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 4764917767) (lf 5839052807) (lf 141304291655872) (lf 4764917767)) (node (lf 1794203) (lf 121510330671253) (lf 1490998) (lf 1794203)) (node (lf 12953460911) (lf 140202833862875) (lf 12953460911) (lf 12953460911)) (node (lf 11658900736126696767532) (lf 7382630448) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 13758505101) (lf 6241787981) (lf 3277083) (lf 13758505101)) (node (lf 99517413499013) (lf 9076798002144061571222) (lf 99517413499013) (lf 99517413499013)) (node (lf 12148170899) (lf 53332690051105) (lf 12148170899) (lf 12148170899)) (node (lf 35738356244535) (lf 1126035163149123762) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1543675923) (lf 7449731087) (lf 3178813) (lf 1543675923)) (node (lf 7315267629) (lf 68725987057755) (lf 7315267629) (lf 7315267629)) (node (lf 1499191) (lf 557092) (lf 1499191) (lf 1499191)) (node (lf 140200686117039) (lf 16980598971) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1237015) (lf 6107603027) (lf 3277149) (lf 1237015)) (node (lf 4228243495) (lf 139103322218701) (lf 4228243495) (lf 4228243495)) (node (lf 12953526453) (lf 15906472108) (lf 12953526453) (lf 12953526453)) (node (lf 35738289045536) (lf 2089087) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 10134610055) (lf 14430036103) (lf 3227907) (lf 10134610055)) (node (lf 122056126677134) (lf 9002984002601856041108) (lf 1835104) (lf 122056126677134)) (node (lf 11879686289) (lf 15101321431) (lf 11879686289) (lf 11879686289)) (node (lf 12685107381) (lf 679987) (lf 12685107381) (lf 12685107381))) (node (node (lf 113809185431687) (lf 7315628109) (lf 3227941) (lf 113809185431687)) (node (lf 1324087980348203014) (lf 123709622509781) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 33538661834789) (lf 53332622934048) (lf 33538661834789) (lf 33538661834789)) (node (lf 69823350956079) (lf 17114783959) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1220629) (lf 1712209) (lf 3309887) (lf 1220629)) (node (lf 4094009357) (lf 68725987057741) (lf 4094009357) (lf 4094009357)) (node (lf 34088551858198) (lf 901158) (lf 34088551858198) (lf 34088551858198)) (node (lf 17114325179) (lf 68727732019293) (lf 17114325179) (lf 17114325179))) (node (node (lf 1252047976952643590) (lf 14430150867) (lf 3244383) (lf 1252047976952643590)) (node (lf 7449600047) (lf 16980353237) (lf 7449600047) (lf 7449600047)) (node (lf 4228341787) (lf 909359) (lf 4228341787) (lf 4228341787)) (node (lf 1153027620231151800) (lf 69827176415294) (lf 1153027620231151800) (lf 1153027620231151800))))) (node (node (node (node (lf 1089541) (lf 5704884293) (lf 9445881518900173848766) (lf 1089541)) (node (lf 14429642887) (lf 14698569875) (lf 3252619) (lf 14429642887)) (node (lf 16040583343) (lf 53332690001999) (lf 16040583343) (lf 16040583343)) (node (lf 68723839311931) (lf 140203773255855) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1122439) (lf 745549) (lf 3326211) (lf 1122439)) (node (lf 158333969637392) (lf 52232641372183) (lf 138550545711156) (lf 158333969637392)) (node (lf 3959857203) (lf 17114587355) (lf 3959857203) (lf 3959857203)) (node (lf 12953559213) (lf 2007219) (lf 12953559213) (lf 12953559213))) (node (node (lf 2951695233922430500872) (lf 5436465223) (lf 3162411) (lf 2951695233922430500872)) (node (lf 1515687) (lf 6376104027) (lf 1515687) (lf 1515687)) (node (lf 32988905898004) (lf 1153045214564942040) (lf 32988905898004) (lf 32988905898004)) (node (lf 106115691405495) (lf 8389615707) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 12147925139) (lf 14027448465) (lf 3162443) (lf 12147925139)) (node (lf 15906349229) (lf 139103322218715) (lf 15906349229) (lf 15906349229)) (node (lf 9076653869361651925142) (lf 893005) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371810785588751548590) (lf 68726725247036) (lf 9371810785588751548590) (lf 9371810785588751548590)))) (node (node (node (lf 10000343173) (lf 14295801989) (lf 141304358772929) (lf 10000343173)) (node (lf 155037179789339) (lf 50583239802900) (lf 3342715) (lf 155037179789339)) (node (lf 4362477615) (lf 69825364418639) (lf 4362477615) (lf 4362477615)) (node (lf 68723839311917) (lf 7449747505) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1187977) (lf 14631420108) (lf 3227925) (lf 1187977)) (node (lf 1315079681447600132) (lf 51682885550102) (lf 139652204838996) (lf 1315079681447600132)) (node (lf 11289668611578937106450) (lf 17114587343) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16980091061) (lf 2056403) (lf 16980091061) (lf 16980091061))) (node (node (lf 936845489248256136) (lf 7449731143) (lf 3309867) (lf 936845489248256136)) (node (lf 12483674284) (lf 9224371956933029675162) (lf 12483674284) (lf 12483674284)) (node (lf 9002839869819446395028) (lf 7315431461) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12953575607) (lf 13946306041455445753914) (lf 12953575607) (lf 12953575607))) (node (node (lf 14295408773) (lf 123709085556881) (lf 3293515) (lf 14295408773)) (node (lf 3288719399) (lf 123709890928845) (lf 3288719399) (lf 3288719399)) (node (lf 106115288719541) (lf 8389501005) (lf 106115288719541) (lf 106115288719541)) (node (lf 35738221944865) (lf 9445872513899808129212) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 4765048839) (lf 1468220762757849094) (lf 141304157438144) (lf 4765048839)) (node (lf 14698111123) (lf 9003002018649834406084) (lf 1572928) (lf 14698111123)) (node (lf 11879702673) (lf 15101321435) (lf 11879702673) (lf 11879702673)) (node (lf 11658900734477227950124) (lf 7248412720) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 11610988677) (lf 7315529805) (lf 3326235) (lf 11610988677)) (node (lf 1368103) (lf 9076770979996205891734) (lf 1368103) (lf 1368103)) (node (lf 12550856883) (lf 53332689952801) (lf 12550856883) (lf 12550856883)) (node (lf 69823350956091) (lf 16980549845) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 3422724115) (lf 16040714439) (lf 3277117) (lf 3422724115)) (node (lf 4094009381) (lf 68725718605909) (lf 4094009381) (lf 4094009381)) (node (lf 34638307680279) (lf 7248314404) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114341567) (lf 17114816731) (lf 17114341567) (lf 17114341567))) (node (node (lf 47832446984211) (lf 5704933395) (lf 3293533) (lf 47832446984211)) (node (lf 3154436111) (lf 15101305037) (lf 3154436111) (lf 3154436111)) (node (lf 4228358203) (lf 1957999) (lf 4228358203) (lf 4228358203)) (node (lf 35738154827808) (lf 69827243532351) (lf 35738154827808) (lf 35738154827808)))) (node (node (node (lf 13355901063) (lf 1777861) (lf 3252619) (lf 13355901063)) (node (lf 122058542629014) (lf 9003002017000365523092) (lf 2064508) (lf 122058542629014)) (node (lf 106114751766673) (lf 140202833862863) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100906021045) (lf 8187953202) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11745239183) (lf 15906513101) (lf 3309861) (lf 11745239183)) (node (lf 12282355879) (lf 14564384981) (lf 12282355879) (lf 12282355879)) (node (lf 33538661720085) (lf 53332622835744) (lf 33538661720085) (lf 33538661720085)) (node (lf 69823216705591) (lf 17114783927) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 46732801122323) (lf 6510223439) (lf 3326271) (lf 46732801122323)) (node (lf 7315365933) (lf 68725718556749) (lf 7315365933) (lf 7315365933)) (node (lf 30239925518358) (lf 573478) (lf 30239925518358) (lf 30239925518358)) (node (lf 12819292335) (lf 68727731888189) (lf 12819292335) (lf 12819292335))) (node (node (lf 12282159251) (lf 14698586323) (lf 3293535) (lf 12282159251)) (node (lf 4058562945784431820814) (lf 16980353229) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 12819325083) (lf 8523735119) (lf 12819325083) (lf 12819325083)) (node (lf 1153027620231151792) (lf 69826371108926) (lf 1153027620231151792) (lf 1153027620231151792))))) (node (node (node (node (lf 2483200005) (lf 5704818693) (lf 9408965512754617893054) (lf 2483200005)) (node (lf 14429905047) (lf 1744981) (lf 3187075) (lf 14429905047)) (node (lf 16040452239) (lf 69825498701911) (lf 16040452239) (lf 16040452239)) (node (lf 68723570860085) (lf 16040706222) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 9731907717) (lf 745551) (lf 3350935) (lf 9731907717)) (node (lf 1351717) (lf 51682885648454) (lf 105565330604086) (lf 1351717)) (node (lf 3557187603) (lf 140202699579599) (lf 3557187603) (lf 3557187603)) (node (lf 16980123837) (lf 2056439) (lf 16980123837) (lf 16980123837))) (node (node (lf 792713258540826760) (lf 6376005711) (lf 3195179) (lf 792713258540826760)) (node (lf 828759099600830600) (lf 8255152219) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6936804533563976614036) (lf 1153045214564942032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12953575611) (lf 8389615675) (lf 12953575611) (lf 12953575611))) (node (node (lf 14295408787) (lf 123709085573265) (lf 3195211) (lf 14295408787)) (node (lf 15906218125) (lf 15101305051) (lf 15906218125) (lf 15906218125)) (node (lf 9076626847213796245654) (lf 892973) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1581121) (lf 9445872513900345131228) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11074183301) (lf 1630279) (lf 141304224555201) (lf 11074183301)) (node (lf 1269907) (lf 46734747664404) (lf 1179664) (lf 1269907)) (node (lf 4362477613) (lf 12913288357932669026382) (lf 4362477613) (lf 4362477613)) (node (lf 68723570810925) (lf 7382859856) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 9731940485) (lf 1679437) (lf 3277079) (lf 9731940485)) (node (lf 12148121765) (lf 9076798002144061571270) (lf 139652339056726) (lf 12148121765)) (node (lf 12282405043) (lf 1843297) (lf 12282405043) (lf 12282405043)) (node (lf 16980091053) (lf 2056371) (lf 16980091053) (lf 16980091053))) (node (node (lf 936845489248239752) (lf 5302181903) (lf 3326251) (lf 936845489248239752)) (node (lf 3288703013) (lf 1810525) (lf 3288703013) (lf 3288703013)) (node (lf 9002857884217955877012) (lf 884804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140200686117047) (lf 17114833147) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 14295670933) (lf 1728595) (lf 3342667) (lf 14295670933)) (node (lf 4228259887) (lf 139103322218709) (lf 4228259887) (lf 4228259887)) (node (lf 12416639157) (lf 8389500973) (lf 12416639157) (lf 12416639157)) (node (lf 35738289143856) (lf 9335178535360133824700) (lf 35738289143856) (lf 35738289143856)))) (node (node (node (lf 10134560903) (lf 14430101703) (lf 3162371) (lf 10134560903)) (node (lf 120958896783508) (lf 8117540287063797563540) (lf 1736788) (lf 120958896783508)) (node (lf 106114751783057) (lf 123710025162959) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187765) (lf 1007699) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13758734477) (lf 6241755205) (lf 3244321) (lf 13758734477)) (node (lf 3691372583) (lf 9076798002144061472918) (lf 3691372583) (lf 3691372583)) (node (lf 12282388627) (lf 53332555735073) (lf 12282388627) (lf 12282388627)) (node (lf 35738356211759) (lf 16980549813) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 3025491222364862709779) (lf 16040714383) (lf 3211583) (lf 3025491222364862709779)) (node (lf 3020201997) (lf 53332555767885) (lf 3020201997) (lf 3020201997)) (node (lf 34638307581975) (lf 7449665575) (lf 34638307581975) (lf 34638307581975)) (node (lf 12819325111) (lf 17114816699) (lf 12819325111) (lf 12819325111))) (node (node (lf 47832446984199) (lf 6107619411) (lf 3342685) (lf 47832446984199)) (node (lf 7449468967) (lf 16980386013) (lf 7449468967) (lf 7449468967)) (node (lf 8254890043) (lf 1040495) (lf 8254890043) (lf 8254890043)) (node (lf 869299194305118384) (lf 69827176546398) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 7305658333200028598407) (lf 1777873) (lf 3260675) (lf 7305658333200028598407)) (node (lf 122058542629006) (lf 9003002018649834291348) (lf 2080894) (lf 122058542629006)) (node (lf 12953460881) (lf 15101321423) (lf 12953460881) (lf 12953460881)) (node (lf 16980091067) (lf 2023669) (lf 16980091067) (lf 16980091067))) (node (node (lf 13892722831) (lf 15906611405) (lf 3326245) (lf 13892722831)) (node (lf 11745419399) (lf 15101272279) (lf 11745419399) (lf 11745419399)) (node (lf 32988906012708) (lf 53332488618016) (lf 32988906012708) (lf 32988906012708)) (node (lf 69823216672815) (lf 16577650871) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 46732801122309) (lf 6510223437) (lf 3350935) (lf 46732801122309)) (node (lf 11879686309) (lf 12839492374438441861196) (lf 11879686309) (lf 11879686309)) (node (lf 34088551759894) (lf 7382548518) (lf 34088551759894) (lf 34088551759894)) (node (lf 140200551833775) (lf 68727664902236) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 14429642899) (lf 14295916691) (lf 3318163) (lf 14429642899)) (node (lf 12819226791) (lf 1826911) (lf 12819226791) (lf 12819226791)) (node (lf 9224227824150620029082) (lf 8523735087) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153027620231119024) (lf 9445881521099734106334) (lf 1153027620231119024) (lf 1153027620231119024))))))
set_option maxRecDepth 65536 in
private def p2716816 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c61088305054d 0x5860b083ab02d1 0x51e0a383a502a1 0x2ce03580b30352) (w 0x51a0a8c12f02c9 0xfea0b4c06b0162 0x9c415444b38786 0x7240e980cc896b)) (q (w 0xfc41d083ec8393 0xeec19382ae83a7 0xfb61bb83f8864f 0xaa21f8c39902b5) (w 0xe8c14b44b78736 0x48c0ad4297853e 0xed41e783e6853f 0x12ee138828c8973))) (q (q (w 0xac615883a9056d 0xa6a15bc317042e 0x74406643a9841a 0x102c1f541d1838e) (w 0x9c415344bd879e 0x13061e783ea897f 0x130e0d183b70979 0x12ae0ea81cd0955)) (q (w 0x592262c1e102c1 0x1252263c3bd03c2 0x127a264c49302e2 0xfda265c493098e) (w 0x48c0a144cd8786 0x13461cb83f6899f 0x5cc24a44d3854e 0xa56105829489ab)))) (q (q (q (w 0xfe226bc271051d 0xf3c1f444d98786 0x137609784c689b7 0xfea26fc21b0561) (w 0x1302270c3c30372 0xeac0a544c18812 0x139608c80cc89c7 0x3d607c80f502b1)) (q (w 0xfba07cc20b052d 0x10c2105c2cf06c2 0x11fc23644238846 0x10c60658229089a) (w 0x134a273c0c102cd 0xa127c24f04a6 0x109c22742538436 0xef40b2444f8196))) (q (q (w 0x6b41db83ea89a7 0x13ae1e980cc89d3 0xad2276c37707f9 0x23c02c44ef8436) (w 0x13ce033813709e3 0x58227ac1ad0295 0x76406644f7817a 0x13e61b0839483b3)) (q (w 0xa3a27dc3c907f5 0x1134065439b8736 0x13a617b84e8889b 0x25614280950599) (w 0x1002142c37706b1 0xedc27a44fd8742 0xf0c1f144f5825e 0x1406242841a89ff))))) (q (q (q (q (w 0x332281c0010892 0x11a20cec19d0356 0x140611480010a02 0xa9a282c123027d) (w 0xbac1664507860e 0x48c0ac42eb8126 0x67c0d780cc8a13 0x26c0be81e4833f)) (q (w 0x109c212409b8142 0x79603284f482fb 0x13d209ac1350199 0xf0c1ef442580d6) (w 0x142e1eb80cc884f 0x8040ff81a503a1 0x107420d80008a1b 0x1076048809c8837))) (q (q (w 0xf7a287c18b07c5 0x4bc0a445118472 0x140e28180ca8a27 0x32a28ac3990281) (w 0xe5c1ef44498892 0x11a41144517851a 0x6a40cd80cc88d3 0xa2c1cb83e28337)) (q (w 0x146617f84068353 0xc9428dc0930599 0x38c0a5451d87aa 0x5fe048817e81c7) (w 0x228fc39907f5 0x146220bc419082e 0xd8c1ef44198782 0x14860f084068a33)))) (q (q (q (w 0x13c2291c08f012d 0x9fc27944f180ce 0x149613d82b289e7 0x149e1b5818f07c1) (w 0xfa41d780df0291 0xddc1fb40df81c2 0x6640d280cc8a53 0x14b605381468a57)) (q (w 0xe061c083830861 0xbcc1a5c2690695 0x14c61b183e08a5f 0x2292c2bb0a49) (w 0xf4050417d82fa 0x7660ef81d88a67 0x59a29ac10302c5 0x334097815101fe))) (q (q (w 0x53207fc3a707a6 0x6c40b040e381c6 0xe420a8c3fd016a 0x604296453786ee) (w 0x58408080a08a5b 0xfc12c410183ba 0x100c1d3840484b3 0xade15f82b68807)) (q (w 0x93a06fc1ab01bd 0x1084000424f861a 0x620f8000880b 0x32a20fc4450195) (w 0x112c0654421888e 0x4b6228812c8197 0x8a2222c4650451 0x11ac114444788ce)))))) (q (q (q (q (q (w 0x114623682288897 0xf32114c46f0451 0x122c1e64465891a 0x107e243841e879b) (w 0x1082222c4870889 0x122422344218912 0x10b6242842c888f 0x110221dc4850875)) (q (w 0x120c0004441890a 0x32e24180ca8003 0x11d2225c4830895 0x11fc23e446788fe) (w 0x101623f840488d7 0x1172228c47f08a1 0x117c21f445d88be 0x10d622f8434887f))) (q (q (w 0x37a221c45f0885 0x5441ad40df876e 0x3941f5415186ee 0x48c0a0445f86e6) (w 0x11be0ec84d288db 0x53223ac11103e5 0xedc097847d8162 0x117e22f83e688ff)) (q (w 0x822007c00f0291 0x9cc280420988c2 0x384275446184ea 0x1002241c1d307d6) (w 0x45c0664485879e 0xc0c27d4117823a 0x97412f8228823b 0xcfc1058394890f)))) (q (q (q (w 0x1226098817e8417 0xf44191828105d5 0xa0c03f805885d7 0x194047813300b3) (w 0x122e095815a8267 0xdca246c3bb0909 0x32c22a44d3847e 0x12320cac19508ab)) (q (w 0x1236205832b03aa 0xe52193c217064d 0xa402744fb869a 0x102c2424501805e) (w 0x8b4132804e8a73 0xcfa014c02f0052 0x9441c7453b84be 0x137e04284de8a7b))) (q (q (w 0x14c229fc363069d 0x114c0c845418786 0x114e1b183508323 0x5d40e180cb08b1) (w 0x116604284ee8387 0xf8a277c1290739 0xeec2034543878e 0x3bc07883f88a8b)) (q (w 0x136e20584da8a8f 0x1526097816d0295 0x152e13d82bd0565 0x57a2a6c1e10909) (w 0xf922a7c0ef01da 0x6142a1455181a2 0x154e009835c8a87 0xa34148820508c1))))) (q (q (q (q (w 0x92c12883588523 0x154e00885528aab 0x5b41db81a30a25 0x6d41e583fa82db) (w 0x156611d834e8aaf 0xfda2adc36107cd 0x1576184833d0492 0x15421edc3db0739)) (q (w 0x21c0b540d381a6 0x83c17f82b08aa3 0x15861e583f88abf 0xefc10d80890569) (w 0xad61e983ee8437 0xee40d0806f0a91 0xc2418184508a93 0x158e04384c68607))) (q (q (w 0x8b22b2c2d90675 0x8c41a74567842e 0x15ae1e283de8ad3 0x15b610b8329055d) (w 0xe1a007c00f0295 0xf0c1f6456f820a 0x158e097856287db 0x15c6037819b0295)) (q (w 0x8522aac5550679 0x2dc0ac4215802a 0x2e40ae4573836e 0x92412283588aeb) (w 0x2f40b142498aaa 0x15de06c80ac8aab 0x1e22bcc18b07c1 0xd222bdc001085e)))) (q (q (q (w 0xc7e18f857d84c6 0xe522bfc3770999 0x6940fb458184c2 0x41608285348b07) (w 0x12f60d382fb0979 0x100c20081050a15 0x34c0fa410583b2 0x48c1ce40d3831a)) (q (w 0x100c08380a08a6b 0x1b410682968b0b 0x13be0bb84ee8b0f 0x16261da82fb07dd) (w 0xaca274c3cf09d1 0x100200ec2af003a 0x13821ffc3ff0ade 0xafc26f44e1860e))) (q (q (w 0x9a41a1456f8636 0x16360dc81ee8b17 0x56a25ec3b50979 0xa2a2c7c1230372) (w 0xa04159459185b2 0x13e627c83ee8567 0x12e2290c3bd0a41 0x5aa25cc2ef0812)) (q (w 0x52a2c9c3bd03c2 0x12dc0ae459582de 0x12260ed84888b2f 0xaaa272c11309c9) (w 0xb14114459984e2 0x6fc218459b8476 0x3dc05d459d837a 0x9622cfc35906ba))))))) (q (q (q (q (q (q (w 0x67c15a425984ca 0x17c0be42b5819a 0xb640d445a180ba 0x98c134822c8353) (w 0x168e25b815a84c7 0x15ea2d2c18f07c5 0x51409181270016 0xe1a2d3c2890282)) (q (w 0xaaa083c10704ae 0x95e03b815d002a 0x11f22d4c4510799 0x139a23ec3b900e2) (w 0x7740b040898112 0x134626882a88b57 0xbce179837307d1 0xb3c1b0818107dd))) (q (q (w 0x28c19f839503ea 0x14a22d6c11104c2 0x12ea2d7c3c3060e 0x39c1b945b185b2) (w 0xb5c29d45b38482 0x16d61e4839c8a77 0x141a2dbc23305c1 0x141e2ae8245072e)) (q (w 0x11fa2aec3c10801 0xefc044447f82de 0x15c61dc85708113 0x5b2082c3bd0209) (w 0xb5c11445b9815e 0x16cc04c45bb85a2 0x2ac0a141d383a6 0x15361de854c8b67)))) (q (q (q (w 0xc3a078c0f106b5 0x57223cc44708f2 0xa2a2dec0750256 0x1822dfc2dd0a22) (w 0x1dc2e0c4170856 0x5c40b045c380ea 0x3dc1c945c5839a 0x4bc2ca40ed81da)) (q (w 0x171e0c683e28b2b 0x56c0ac801100f5 0x5c00c82b080f7 0x8e41b38430802f) (w 0xfda00cc35306a2 0xfe2158c3c90616 0x99c11645c987e2 0x10242a6426784da))) (q (q (w 0xcf4119833a84db 0x173622584728b97 0x168411445b78b6e 0xebc05e81668b9f) (w 0xad61f782b5074e 0x2ea21ec4050879 0x16a22e8c4490882 0x16a61ce8291058e)) (q (w 0xdca0fcc4d503f1 0x102c0f381f901c2 0x68c1db84db047e 0x262070c1d50986) (w 0x1422072c0e701ca 0x167421884d901ee 0x63c0c382dd05aa 0xfdc123838e81cf))))) (q (q (q (q (w 0x5bc28941f986fa 0x136e02985c0847f 0x174e182830108d1 0x58423780bd0269) (w 0x11f60b7847c88df 0x10c22eac3070965 0x9841c9436b86d6 0x176603a82a88baf)) (q (w 0xd4228fc51f02b1 0x113a2edc0d501ba 0x10c22eec1830312 0xd722efc185031a) (w 0x10ec224435d8426 0xeac0a445e1815a 0xdec2184149873e 0x17961e183e08bc7))) (q (q (w 0xbc418d82bb0685 0x4dc03e84f08577 0x6d42b0427f84fe 0xf1416283de89e3) (w 0x17a61a6813e8bcf 0xb7a2f5c0d10861 0x8dc225c44b08e6 0x2360bd808c88e7)) (q (w 0xda41ef8233071d 0x17b61b1838e82f7 0x14961df80870a49 0x17be0dd81b50899) (w 0x16fa2f8c5530b31 0x110c05d45bf84e2 0x17d61bb835a8be7 0x165c2fbc0770835)))) (q (q (q (w 0x2e41ae45978b7a 0x1ec000842e86bb 0x17ee16c84fe8bf3 0x94612882470725) (w 0x9b22fec01309b5 0x1564145426d8642 0x84c2f84559840a 0x89e11382de8be3)) (q (w 0x84415883630895 0xb7e14283770a6e 0xcec12282d108d1 0x9c419e82a70b96) (w 0x8a4102828a8bff 0x103c17b81d28c03 0x18161e383e08c07 0x180a0c9c4550325))) (q (q (w 0x16fc1144455834e 0x180e185830d0786 0x87e1a2821f068d 0x3ec114845d0381) (w 0x127420484e888bb 0x13a6248849b093e 0x1812136c26d0925 0x103c1004185830a)) (q (w 0x38424f46078346 0x332070c491093a 0x7160b281c50396 0xfec12683c90451) (w 0xdfc1fe41cb87fa 0x63c0df84488c13 0xe400f460b8966 0xf2c0ba83fa8c1b)))))) (q (q (q (q (q (w 0xb7416a84688c1f 0x89e11182268c23 0x5de163817708c9 0xa2c15380090bf9) (w 0x14e2232c271096a 0x15a29cc3bd039e 0x73c200405780ea 0x1e415545fd877a)) (q (w 0x4114842f0496 0x17402f82710b42 0x1e603a848a8003 0x15ea217c0090b81) (w 0x20c0b0448b80a6 0x18560db844c8c27 0x14b61a8852d07c9 0x11e20c8c41f0321))) (q (q (w 0x3941b9459d8b3a 0xdce04c83ef0482 0xdca136c26d093d 0xdce0d683cf076e) (w 0x2b230bc02d0441 0xd8c22983e501aa 0x81c10284690876 0xc0409c849d0b22)) (q (w 0x139221dc271060a 0x10340ff81fb032e 0x125424f849b03aa 0xf920cbc43b09aa) (w 0x16c42298363027a 0x10ee0cb849d0922 0x48c10282570b9d 0x127424885910b62)))) (q (q (q (w 0xf5c272459184e2 0x124c20685fd03fe 0xf5e255849b0992 0xe3c2f38247061d) (w 0xa342d0848106c6 0x48c201825706ea 0x126c24881d5081a 0xf5c17f8271093a)) (q (w 0x127c21d819705fe 0xd8c2964197892a 0x95e091825687af 0x179c23c82470a79) (w 0x95c2d0424786c6 0x80408c81c88877 0xf64070420183f6 0x95c2d086008957))) (q (q (w 0x17f413884ab0926 0xc0425d840b079e 0x12ae17f8197060a 0x12ec02d84550935) (w 0x7da0cbc1970956 0x4c40e884ab89ca 0x14b60a3814b015e 0x127a22ac05b08a9)) (q (w 0x13940ff4197832e 0x8e41c741c98392 0x120c1e982f283ff 0x181c08980df09ca) (w 0x125206fc3b70346 0x78c0664197832e 0x120e1cf84e285e7 0x153a21dc2710875))))) (q (q (q (q (w 0x1e40f9841b00ee 0x34c22644e3836e 0xc142c8849281a7 0x150c069453d8602) (w 0x1dc21740d389c6 0xf92217c2ab00a6 0x11341ce83cd06de 0x1e40db81b303d2)) (q (w 0x114421680610256 0x2418083050ba6 0xdbe0c583e48257 0xfc21e6c4a10952) (w 0xfc62df83e503d2 0x65c19781e70829 0x124c09580d2885b 0xc142e98451093a))) (q (q (w 0x9c414580090602 0x78427e80e28953 0x12a409783bd020a 0xa2c02d82ff040a) (w 0x10b40cb84bb04e2 0x8e41f841058272 0x14f21f8c2710516 0x143c24e44e3820a)) (q (w 0x10041e084fd8922 0x41427183bd03c2 0x416216819705fe 0x127424985c307e1) (w 0x4e42548231067e 0x12ec138828b0012 0x127a254c53d032e 0x416254816f020a)))) (q (q (q (w 0x78421683bd0ab9 0x65c17f849f09fa 0xf5a082c1050952 0x10b625d83d780b6) (w 0x12a612585c30555 0x5420f81b702bd 0x18603085c10856 0xaac03080550739)) (q (w 0x11e416485c70b86 0x11ec23580d280c3 0x242e1830f07e2 0x9c414582250446) (w 0xa2c00484a881a7 0x18603084bb04e2 0x2409c81050926 0x150c25d82710516))) (q (q (w 0x9c41458205032e 0xe642f441b7893a 0xf340c5822387c6 0x65c0db828b0942) (w 0x62c2f4422584e2 0xa2c09182c986de 0x414112806104e2 0x9c4146828b0012)) (q (w 0x34a030c1970a86 0x18411c83cd06de 0x6dc145828d020a 0x1132030c271032e) (w 0x1272069c1830312 0x5bc216406180c2 0xe64164406180c2 0x41614584fd0922)))))))) (q (q (q (q (q (q (q (w 0x1861388061032e 0x2f4001819b02d1 0x131c0b1808300fa 0x6de09783bd03c2) (w 0x123a030c0610939 0x96c110802d0b5a 0x4e4107812b067e 0x80c24f83cf076e)) (q (w 0xa8419782c3085e 0xf6414384e90272 0x81414680610272 0x124c13881970516) (w 0xa3402d84f48257 0x184138812b02de 0x65e0f185848257 0x10ec112c2050451))) (q (q (w 0xa2c18283010922 0x8e6138828d0926 0xf9c22f823d068d 0xbdc204821e847b) (w 0x127c11c849b05fe 0x7fa10fc0610256 0xac110800104b6 0xaac001820f0426)) (q (w 0x284039808300fa 0x7842038375020e 0xa8414382c30922 0xef41e7815305fe) (w 0x80c25d8301065e 0x74a0ffc2710516 0x12140ef81d3833e 0x16c24d82f70812)))) (q (q (q (w 0xbfc0ff83bd0976 0x127c10f812b00c2 0x6cc27781f080c3 0x82c086810f089e) (w 0x130c24a8493035a 0x9c424e83cf076e 0xccc19882d9059e 0x4ae03083050b76)) (q (w 0x76400180c102c5 0x794212823f015e 0xedc1de812f035a 0x4ac0b781b682c7) (w 0x18416e82468257 0x13a20ecc49d036f 0x4ac0ec83d90256 0x7661b183548257))) (q (q (w 0x722095c12b0921 0x10341008199034a 0x69620481d28333 0x72603082d90935) (w 0x106c03c808d00ad 0x10ec0a1828f0016 0x10d413882570246 0x16ec2f885a080af)) (q (w 0x2360958061060a 0x4340a181250031 0x12541c78393069a 0x784203840b06ea) (w 0xa3c24e83cf0a9a 0xef418282ff04e2 0x16ec02b8493011a 0xc1419882d70ba6))))) (q (q (q (q (w 0x126c0958061058a 0x60c2d4408d8392 0x81c20d81270282 0x2440664125851e) (w 0x67c04c80970062 0x12042d0828e824f 0xb1423c830f046e 0x11dc02b84708393)) (q (w 0x95c16281c9044e 0x13240cc405784e2 0x13a0e4c08d092a 0x8b401b802704ce) (w 0xe401e80cd0006 0x123c048808f0126 0x444050809d0216 0x90c17f81e104a2))) (q (q (w 0x7242cc80730926 0xcbc16284790496 0xde03082dd011a 0xdc0e4c26d0939) (w 0xcbc0db4037811a 0xf6c1a741b7811a 0x35c067804483a7 0x1840db805681af)) (q (w 0x4ac01b808d065e 0x7740eb80cc806f 0xde01b849e80af 0x1252030c0910955) (w 0x5cc253408d81c2 0x4c2bd40e182de 0x14c14582a70012 0x4ae13884b50976)))) (q (q (q (w 0x38425081710945 0x5bc0b1849281c3 0xb642488493093a 0x160a095c0370256) (w 0x13240e7846f0232 0x125425a849300e6 0x17c2454163806e 0xa9c00985b1036f)) (q (w 0x12ea0e7c4b504e2 0x9c41538013036e 0x168409241d7896a 0xcf42ff82450b76) (w 0x49616b8271054e 0xc1f783710051 0x3040d7811b0a3a 0x11bc1d283b1026e))) (q (q (w 0x7841e784cb098a 0x4842c940298926 0x7b427d80c50286 0xa40db84d70b4e) (w 0x49419b80a3091e 0x124c24e81d7059e 0x9c4153801300e6 0x4ac0b181cf096a)) (q (w 0xf5c2d84029806e 0x124404684d505b2 0xce413080a4811b 0x98419c40c58aca) (w 0x69c0fe811f091e 0x10dc062849d0816 0x9c4146805f0836 0xe940bf40c5892a)))))) (q (q (q (q (q (w 0x69c0fe83eb09ca 0xb6424e83cf0816 0x1d40ea80c5059e 0x12540468257096a) (w 0x1194146408d84e2 0xe1412c40c584e2 0x24c066822d065a 0x25c07282410122)) (q (w 0xedc1f7805b0132 0x12740d683cf059e 0x11a2072c49105b2 0xde41ab82070b2e) (w 0xb4110825b071e 0x123c07284d70406 0x6b41f785ad06c2 0xb5c24e83cf076e))) (q (q (w 0x31416782d105b2 0xa1c15082c30922 0x234153820f065e 0x39601b82710052) (w 0x28c12d8617091d 0xa2c19d83390406 0xa1c15082c304e2 0x16ea08fc20f065e)) (q (w 0x4ae138843b0962 0x11b426b81ed09f5 0x49419b812b099e 0xa9c072811f05b2) (w 0xa404684b500ee 0xe72014c03704e2 0x5042d9817d02ee 0x2fc020801e811b)))) (q (q (q (w 0xa9c00981b6803f 0x26408a819e8083 0x2fe1358033009e 0x12d403984dd0925) (w 0x9342f640e5806e 0x1940358002823f 0x3960728490824b 0x124a095c3c50595)) (q (w 0x396072849102de 0x106c3088245023d 0x76208fc28f040e 0x47c14484db000e) (w 0x12d403b8075018a 0xdc13880e5054e 0x126a062c02909d2 0xd341f040298052))) (q (q (w 0x5040a2828f0732 0x23414640e584e2 0x24427281fc811b 0xc8404e81970a56) (w 0x12d4206807303aa 0x47e0148037092a 0xf6409c82710209 0x62c0db80e4820b)) (q (w 0x72401440e58026 0xdc25a82a701ca 0x396062811f04e2 0x48c082828903a5) (w 0x31408f80e504e2 0xbdc0cb81a4820b 0x16c082849d0812 0x12d4014832100e6))))) (q (q (q (q (w 0x62c0464029806e 0x48c03a80290282 0x12d4153801301ca 0x31401b8271023e) (w 0x171406181f68053 0xa6014849e806f 0x23618382d908c9 0x12741db81a30a59)) (q (w 0x124424a84d5011a 0xd42046c02900b6 0x16e415a80a706c2 0x68424e83b702da) (w 0x125425a80730926 0xa3416785b1060e 0x3840148271011a 0x69c0e680368187))) (q (q (w 0x30c25184a50942 0xc1c25a807301c2 0xde014808d0b62 0xdc27681570be9) (w 0xde0148307096a 0x29c28c828903b1 0xf0c0d0805b028e 0x29e0308096811b)) (q (w 0x30e24a808d0051 0x2bc030c1d100c1 0xb3c0d08147012e 0x272062c271051a) (w 0x1840e8809f0036 0x1860d883ec8037 0xc00d811903ee 0xb7a00dc1a105fe)))) (q (q (q (w 0x1ac00d409d8216 0x30c062802900ca 0x19605781488037 0x6e248801b0929) (w 0x6c035c4d50921 0x127420780de8037 0xdc00d80c38936 0x31606086128037)) (q (w 0x6e248801b0929 0x37e0ad83f50739 0x23200dc06b0035 0xdc061802902e6) (w 0x5e41ed406b82e6 0x1172046c60f0c0a 0x9c415383f7049a 0x3840aa839c81c3))) (q (q (w 0x12d416e82d5011a 0x9c41e184b30976 0xdc06140e18052 0x6c03580e102e6) (w 0x57a00dc491092a 0x9c415585c906ae 0x147a01bc0290372 0xa9c0dc83fd06ae)) (q (w 0x1552035c02904e2 0x5340cd8057073e 0x4bc05881690166 0xe7402a812c8187) (w 0x11441e182890a86 0x30e061800280ab 0x5bc249808300fa 0x1c2bb40e18926))))))) (q (q (q (q (q (q (w 0x154072c353069e 0x16fc186830b04e2 0x6c301843f0786 0x120c27340558052) (w 0x404028819b0186 0x4bc103821302fa 0x180c17f8055051e 0x38401482710556)) (q (w 0xa028c49302de 0x31427b805580fa 0x1654071819d00ae 0x4bc24e83b708fe) (w 0x144249816f0187 0x110c2a9859e80a3 0x14415280290c06 0x146249816f0186))) (q (q (w 0x5f421f800901c9 0x1dc0dc80790c06 0xa400d8051006e 0x30c103828e8187) (w 0x1e4138860302fa 0xdc03b80290372 0x892061c0510036 0x26a070c00902fa)) (q (w 0x10c10c8025003e 0x24c047822d0006 0x6b41178005012e 0xa2c167844b0b86) (w 0x79c1f9827101c2 0xc34185830705fe 0x1cc0dc807902a6 0x30c24e802900ee)))) (q (q (q (w 0x7e028801b006e 0x8a4021c20702f9 0x7c25d828f046e 0x6e403c803700ee) (w 0xc2c00d827100a2 0x19200fc029061a 0x40402b81670336 0x5bc06280c10106)) (q (w 0xbfc2498125025e 0x1e403b804280a3 0x8a402881b9006e 0x16c25d828f046e) (w 0xc2c00d8271003e 0x112a00fc029061a 0xde10885290792 0x124c0b781510925))) (q (q (w 0xa400f84b500e6 0x124400d801f00d6 0xfe41c581ee8037 0x62c1f085270bde) (w 0xc34228801f8786 0x10e014801b0616 0x13dc03982130555 0x12540e680a70a56)) (q (w 0x16c00080430992 0x6c13882dd051e 0x10e16780290616 0x8ec1198377071d) (w 0xc3418583070896 0x9c414580430052 0x107406640438926 0xc2c239405180ae))))) (q (q (q (q (w 0x1960148307061a 0x16fc228801f0035 0xa4185830d0786 0x60404e81f6803f) (w 0xc1c24a81cd0a62 0x7c01483c30b7e 0xf841a68144803f 0xd8c21340778316)) (q (w 0x132200fc029003e 0xa41e1801b00ee 0x125204dc01f0086 0x5c404d828909fa) (w 0xa41ec83c3003e 0x7e021801b0272 0x7e00f80650085 0x12ec18585f10001))) (q (q (w 0x81400d8029003e 0x1842000c4930086 0xa2c02e805f0836 0x1dc0e0401f851e) (w 0xb542238457011a 0x3ec1e185bf0512 0x4c266824d003e 0x140a021c271054e)) (q (w 0x1694307805d00be 0x3ec02184ff051a 0x12d415384cd0026 0xa413883c30966) (w 0xa3a021c0010036 0x6c13884b50082 0xdc01440778002 0x9c4153832f046e)))) (q (q (q (w 0xde03b80430002 0xff2021c0b506b5 0x169a046c5ef0702 0x8dc228808d0312) (w 0x126c16880130422 0x12d413882a70aae 0x12540b881508027 0x6c25a80730026)) (q (w 0xa40008077006e 0x2ec22084688027 0x4e0098492806f 0xa3400080410969) (w 0x600d801304e2 0x112a009c2a501bd 0x169a020c01f0ab2 0xc2c020806501ce))) (q (q (w 0x95c00982ab061a 0x9c400d80290246 0x6fc0e540138002 0x3540be841b0892) (w 0x50c020c60f0016 0x19614482370b4e 0x7a009c32f0025 0x127200fc4cd049a)) (q (w 0xa3c00f807788aa 0x19425f827104ae 0x1ac25a849500ea 0x95c0918013097e) (w 0x400d802904e2 0xa4183849a8027 0x8dc020401f8026 0x48c14781430282)))))) (q (q (q (q (q (w 0x36c06880448083 0x11406b813e808b 0x6f419e8449014a 0x72c122824f037e) (w 0x12fc09182d70b76 0x10a4010849b086e 0x17c21d841b082e 0x1ac25a80750082)) (q (w 0x95c009801f097e 0x400d802904e2 0xc2c18682248027 0xa3421d828b0052) (w 0x6c00082710026 0x13fc0de860a803f 0x1dc24a40218966 0x16d411440418936))) (q (q (w 0x10419c82450462 0x7c25f806b0042 0x17402f843b0836 0x48c009828b051a) (w 0x6c014827104ae 0x44c29540018002 0x6e06e81908027 0x7e066850b0911)) (q (w 0xf3c20483210479 0x7e0cd801e8043 0x332014c0eb0199 0x52c0a38131015e) (w 0xdec05b835a8083 0x1961b4836a808b 0x101a035c0f707f1 0x14542bc4077870a)))) (q (q (q (w 0x83c153408d8316 0x28408384068137 0x57407981c2813b 0x29605c85028143) (w 0x132053c0a308e9 0xbf405f40b9807e 0x30e0d98614817f 0x542066c0d50325)) (q (w 0xbca068c2a900e6 0x99402440d583b6 0x36e08680d281af 0x11f206ec3790bc5) (w 0xf740bb40df825e 0x38e05b80f081c3 0x2fa072c1bd0ac1 0x87414c40bf805a))) (q (q (w 0xbec0a583b1053a 0x39e0d6806f076e 0x5aa075c43d0159 0x142078c3a7075e) (w 0x1da028c0570a66 0x35a03bc32d03c6 0x674020403f807e 0xb9418a83448083)) (q (w 0x3de070853481af 0x163a020c3b70081 0x14e424f410180e6 0xcf2082c2ff060e) (w 0x36c0f9411f8a0e 0xe5206dc5ef03e2 0x11a096c0d9019e 0xa2023c02f004e))))) (q (q (q (q (w 0x2640698091006a 0x140368405012e 0x7d408785ee8053 0x324069403583e2) (w 0x13e201ac0db006a 0xa04cc18103da 0x19c29140c980ce 0x4de297822c81b7)) (q (w 0x35e207831f01ae 0xbec1e8827d0a35 0x25604a822c8273 0x18e20b842b00c5) (w 0x50e0318007027d 0xaa20a2c2790bb1 0x51e031848b04f2 0xd020a4c0390091))) (q (q (w 0x11420a5c2c104d2 0xf042ad41518562 0x14a41cb80d082ab 0x14a40aa853681a3) (w 0x7c408780c282ab 0x173417040c383ea 0xde4108835882bf 0x59e0ab84d082c7)) (q (w 0x11b20b4c3770561 0x6cc28141438286 0x7c400380ef019e 0x48c236813f03ea) (w 0x1d603a85f681df 0x30e22880d30185 0xe720b5c4bd0929 0x119c07082e104ee)))) (q (q (q (w 0x60c0c480d3089e 0x51419d85cb01de 0xd741f9800107b2 0x3860b581230ae6) (w 0x123c01682650171 0x8b41ca85ad0216 0xcfc0af822f0476 0x2e61e7800107b2)) (q (w 0x4e405c825f0185 0x38417f83050602 0x5ac09183b50ae6 0x30e09181428173) (w 0x1cc13b809b0c19 0x113c2438003016a 0xa406d85090b46 0x7a40c181890132))) (q (q (w 0x51401680c30302 0x123c1e783b50002 0x48c2b9835d0146 0xa60b580b905f6) (w 0x45401e83850211 0x49c05a81b1045a 0x16c2de8079017e 0x4e404c846d0186)) (q (w 0xbec01482ff066a 0x2e4051848f06ba 0x5ac1e783b50002 0xbec03783728053) (w 0x13b2014c0290922 0xc1c2fa837702ce 0x342014c029093e 0x5ac24f8495020a))))))))) (q (q (q (q (q (q (q (w 0xf601484930992 0xe240fa813b06a1 0x10c2c9409b871a 0x1cc1ce81210136) (w 0x16dc13b82c70552 0x124c00083d904ba 0xcec19e85cb0052 0xddc0a84043807a)) (q (w 0x10c24f811f006a 0xa01ac03d0b96 0x13dc060804100d2 0x10606f816f02c2) (w 0x5bc02080c500a9 0x5bc073404181be 0x124401484930087 0xa8c1ac4035806a))) (q (q (w 0x3b42f9859a80ab 0x7ca034c33f071e 0x110c05d810d01e6 0xd6c034c069090e) (w 0x26e18083050426 0xaac1af801100d1 0xc1401e80550136 0xf3c29083750602)) (q (w 0x127c014849305fe 0x51a01ac035060e 0x1560a0813f000e 0x97c1b080dd0721) (w 0x60c0c480990b12 0x9dc02a818103da 0xed400082a9096e 0xd417d83cf0922)))) (q (q (q (w 0xa02ac029007a 0x2fc019806d0292 0xc94196822d04d6 0xef41e7809d09e6) (w 0x152034c02d03c2 0x1a403982ad0426 0x28c24780290926 0x55202ac03d006a)) (q (w 0x127c20984ed03d6 0x79c19783b500aa 0x15601e803505f6 0xe4c001810b008d) (w 0xdd4083807d0106 0xef40f08521013a 0xc1c19a849f079e 0x123c021805505fe))) (q (q (w 0x124c01e80350146 0x35a014c49b0052 0xd601484950582 0xe3c0768365006d) (w 0xf615285c8806f 0x10e14282a509d9 0xddc142803d09d9 0xbbc1da8020807b)) (q (w 0x6e4021858e8043 0x117a010c021093e 0xf3c20483210296 0xed40dc8043893e) (w 0x2c075404785de 0xd441a781ef019e 0x12e426083610302 0x127a02ac2ef076a))))) (q (q (q (q (w 0x11c03c8055007a 0xd4014835d0042 0xbbc1da80428043 0x2a4248403d8052) (w 0x6ec02085d10032 0x6624981b1036a 0x6427682ff0685 0xac4109803704b6)) (q (w 0xbbc142816306b6 0x8401e82c106ee 0x65200cc029006a 0x14c03140218bb6) (w 0xf2c0de83fa8053 0x40c12a8386806b 0x100c1d680f10572 0xf8a01bc3bd0802))) (q (q (w 0xe8c157403d85b2 0x10e17283448083 0xc5c15f8217055d 0xafc18b857c808f) (w 0x10e188804280a7 0xaba020c39f0081 0x172202ac3ab0762 0xb3c1f240638372)) (q (w 0x1a6101834d052e 0x162a03cc18b0bf5 0x17c2fc407d85ea 0xa3204cc12300ba) (w 0x28e02e809b84ea 0xd6205cc2ed0695 0x15aa05dc35b042a 0xa241f240bf85a6)))) (q (q (q (w 0x14604380508183 0x72061c3170039 0xe64298401d8622 0x34609a81c4818b) (w 0x35e17c82e90459 0xaca050c0a102b5 0x33c1a840db8622 0x15d206ec3670a6e)) (q (w 0xca411640df8aa6 0x542e840e18646 0x39e2ed85e0802b 0x382064c06d0191) (w 0x3e407040eb85f2 0x6340e040e181d6 0x133407d860f0862 0x114422d83c307f6))) (q (q (w 0xe601c804a81d7 0x1262025c3d507fd 0x3be24b80ed8002 0x3c613982d50255) (w 0x133200dc1750035 0x149207cc4b301f6 0xa0400e40fb8636 0x40e1df8550803b)) (q (w 0x1412082c0930459 0x4260c785e501b2 0xb32086c07d0acd 0x3e2049c09305ce) (w 0x111410440f9860e 0x109c00d83e2823f 0xcac04e401b8786 0x8d41ef412783c2)))))) (q (q (q (q (q (w 0x12a095c2db0672 0xafc086404b8456 0x4d61258358821b 0x8b209cc2370a21) (w 0xea200ec01d0186 0x15bc001406d80da 0x24e18a80928187 0x23c2a583ab00b1)) (q (w 0x35a02cc07f00ce 0x1b42c3839f0ada 0x9ec26f80590006 0x38c07e4059857a) (w 0x6fc07a8383016e 0x57407980a480db 0xada047c123053e 0x1524248407f80fe))) (q (q (w 0x360068002814b 0x56c0ac80110131 0x1a422940118246 0x192034c363069e) (w 0x3040a0409986fa 0x2de1b180c5069e 0x1242025c3bb0095 0x71c0bf40c18342)) (q (w 0x1242062c1a10262 0x1bc248400f801e 0xc9c1d6807680df 0x2be057849080ef) (w 0x1242071c14d0921 0x53c24840b38166 0x1c6038849081e7 0x124207ac3b70921)))) (q (q (q (w 0x5cc24840fd8772 0x2c605884908263 0x124209dc16f0921 0x6b4248412f825e) (w 0x50e0d584908283 0x12420a2c5130921 0x4cc24841478336 0x5262b884908267)) (q (w 0x12420a5c5630921 0x49424840ff81fe 0x7e00f8490824b 0x16ca062c0c50921) (w 0x17aa0a6c2070736 0xe442f381750a8e 0x133426c85e503f2 0x2da0a7c3c302f6))) (q (q (w 0x4cc06141518316 0xd24025826282ab 0x2a4229404b8632 0x5661b1814e8153) (w 0x30a0aec2690575 0x19e03382bf0b0e 0xc04a83110459 0x11c1d08297041a)) (q (w 0x19c14c839f003a 0x7615f815d04f6 0xbb4171807f0459 0x5c0064047803a) (w 0x30a006c2930442 0x104006829b041a 0x8b41318567062e 0xbb4171827b057e))))) (q (q (q (q (w 0x3aa006c047003a 0x3641c840178256 0x760c4810f027e 0x11e1ea82810125) (w 0x1412033c1bb0c11 0x118c05d407f819e 0x6a2049c5610842 0xb640c5836f0446)) (q (w 0x2ee1e980c4812b 0x3ba061c05f0299 0x4da062c4990032 0x31415f804300a6) (w 0x134c1f54043881e 0x1ac284405387d2 0x424b406b837e 0x1840f0849e818b))) (q (q (w 0x33e16c851680c3 0xa206cc30d0b39 0x4bc0444007800e 0x22605781448053) (w 0x12a05cc2c10171 0xeec03b404b857e 0x2661bf809880ef 0x5840fb80bd0a55)) (q (w 0x3ae0b88087039a 0x6624e8019092d 0xa12087c0d70b0d 0x133a095c4ed0abe) (w 0xaa209bc00b0012 0x98a09fc2ab0496 0xb041a4834505c6 0xc74189822c828b)))) (q (q (q (w 0x49a05cc0b9028a 0x4ec0144127877a 0x4ec0a180888053 0x21c01b408981ea) (w 0x52a01bc32b03c2 0x2c407941438276 0x56c09280030242 0x4860998073010a)) (q (w 0x96c01780270091 0x41c04283930006 0x7ac203809d06ea 0x9e19583bb0362) (w 0x8b2017c0950939 0xe402680330076 0x464089801e8067 0x75409880c103ee))) (q (q (w 0xe60b88198803f 0x175a01dc0730139 0x21c09340498222 0x124a042c3cf0926) (w 0xde0428415006e 0x37c12485bb0521 0x11b42ee80c30246 0x23a042c1230ae6)) (q (w 0x15141ba801d0076 0x17c00881b10366 0x48c1dd82a100ba 0x3dc04d403b8656) (w 0x7a4211807b04ea 0x11b404280d30bba 0xbc2b983cf0076 0x125409182a107e6))))))) (q (q (q (q (q (q (w 0x12a017c0370936 0x54424e40378812 0x125c24a802f006e 0x412017c49701da) (w 0x13404f826504d6 0x6c40858545020e 0x124a01bc1f103ea 0x94a01dc02f0286)) (q (w 0x9bc23082b9000a 0x4a4277812101be 0x92401b80210366 0x3d41e783bb0a76) (w 0x4cc0a0832b008a 0xdc41164005805a 0x46c01880e9007e 0x48404e80d5015e))) (q (q (w 0xeec0168005004e 0x50419580f5079e 0x16b424782eb0266 0xec01780f5079e) (w 0x39a002c49b093a 0xf9429f800b008a 0xb642a1845306c6 0xec01780050936)) (q (w 0x3ca002c0ed092a 0x10402a8077028e 0x494086822d0162 0x1f42b7804702aa) (w 0x1401782bf0632 0x33a002c49701da 0x2dc1b18453027a 0x1424d848d093a)))) (q (q (q (w 0x12c24c402181da 0x14010840d0002 0x1624b8005003e 0x86018811b009d) (w 0x9e0c383c70079 0xbe19580590009 0xc626780cd08d9 0x464089808701a1)) (q (w 0x6e4080812a806f 0xefc01b80ea8077 0x63c224403782e2 0x43c001403d830e) (w 0xefc13f821b0ada 0x8b201fc2bd04f6 0x10615f82b701b6 0x143408c81d103f5))) (q (q (w 0x12e20680b8808f 0x4e2868013008d 0xa023c2650459 0xa012c02b004a) (w 0xc241fb402b8106 0x10c24e404d86fa 0x15608b848e809f 0x1de0c4807f0b19)) (q (w 0x1ee1b28569071d 0x11a03fc0570205 0x4d41fe404784d6 0xca041c1b90126) (w 0x8e28080030046 0x162019c047022e 0x12b2042c2bd01c2 0x11c0114093800a))))) (q (q (q (q (w 0x21c1df80408047 0x12540ac804e8083 0x1f402084930076 0x127c1bb831b057e) (w 0x5201dc499005e 0x14a40338399003a 0x14417f85f5050a 0x123c01680470042)) (q (w 0xbac1bb804909e2 0x125c24a8079093a 0x127c0a9803f006e 0xec24d8499005e) (w 0x8b41cf8294802b 0xca4191845901ae 0x9ec04280590192 0x22c078401d857a))) (q (q (w 0x113403284330606 0x13405180cb06d2 0x9c084842700d6 0x20a010c3c305b2) (w 0x55c047402780ee 0x441bb80dd06b6 0x9c018805f00ba 0x841bb806d01ca)) (q (w 0x127c00a84930246 0x126400e8497005e 0x562008c03b0936 0x400c801586ee) (w 0x232013c0110043 0x62c1b1806900b6 0xb401c8494805b 0x3bc1608027093e)))) (q (q (q (w 0x4400080190542 0x4240bd80d8804f 0xf0c1bb857f02d2 0xc6000801907da) (w 0x127c016804b0929 0x6401384930062 0x126c07780010582 0x4fa013c0110542)) (q (w 0xb6c08f8257000e 0xf9429f8009072e 0x2fc23685050a62 0xdd420c400786c6) (w 0x97c03d81390672 0x2fc055811f05b6 0x1841b1853f06a2 0x127c0008163077a))) (q (q (w 0x2600880270b5e 0x62c01e80750141 0x14fc0038045026e 0x48c2d780010152) (w 0x4401380090926 0x260008018800f 0x4aa003c011000e 0xddc0dc806300e6)) (q (w 0x6627084948023 0x42c048858100a9 0xb4c0fe809700ca 0x6c03780c1059e) (w 0x13420880350362 0xcbc18385d501f2 0x79c1e183f307b2 0x150c04c401b800e)))))) (q (q (q (q (q (w 0x9e16c842709b2 0x38a016c0070175 0x1c0594031800e 0xde003806e806b) (w 0x2b201cc00700e1 0x1c07a403b800e 0xfe00380fc807b 0x502020c007025d)) (q (w 0x1c0994047800e 0x12e00380c08093 0x3a026c0070291 0x1c07f400f800e) (w 0x14600380a4809f 0x2c202ac0070261 0x1c09d4059800e 0x17600380ae80b7))) (q (q (w 0x22200fc007003d 0x1c014405f800e 0xe402c8030800f 0x7424b4029807e) (w 0x13ac029401d8932 0x8c01e811b022a 0x127417580470092 0x29c08e848f004e)) (q (w 0x741f984130372 0x7624a849b0926 0x594001803500ad 0xefc02080870092) (w 0x74011c00700b6 0x7440fb401d8932 0x17406340278096 0x4a018c0550232)))) (q (q (q (w 0x4e1f980550822 0x42c05a8031004d 0xddc130839306b6 0xb40128033091e) (w 0x4c02a804905d6 0x4e24c849b003a 0x7602d80bd0b55 0x4a012c0090025)) (q (w 0x5a00cc0250032 0xc1c0fc8541017e 0x4c00c83630786 0x6c2494017804a) (w 0x5c009802500a2 0x4e24d8013018a 0x13413f802b0039 0x4a00bc0410052))) (q (q (w 0x3424b401981f6 0x4c1b6842705ba 0x20402783b2801b 0x17c00780030506) (w 0x1041df805b000e 0x2f40cf4003807a 0x10402f800300fe 0x1e02d80168007)) (q (w 0x1262007c2bf0931 0x124c009800f0022 0x3c0018498801f 0xdfc1be85de8007) (w 0x53c2f2849705aa 0xd8c0068019084e 0x3c001849d0932 0x4c02184948007))))) (q (q (q (w 0xea001c003093a 0xa006c41f0872 0x127a001c021002a 0x3e0018499005e) (w 0x97c09640098012 0x614005811f001a 0x14fc1a88045017e 0x2e000836302c6)) (q (w 0xbc414b82030a7d 0x24005849b0582 0x3c0008093006e 0x1c004c4930006) (w 0x401184ae800f 0x240038093000a 0xc24f40018006 0x600084948007))) (w 0x801f0005 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2716816 : (runProg 5 (evenMask 217) (s2716816,get4 s2716816 0) p2716816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  intro h12 h14 h20 h28 h44 h58 h59 h64 h76 h78 h79 h80 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z3932 u12 12) u76 76) u114 114)
  have u51 := (R (R (R Z3933 u12 12) u76 76) u115 115)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2716816 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1658 u80 80),Z3260,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z554,(R u121 Z2102 121),Z3757,Z554⟩,⟨(R u85 Z1167 85),Z2383,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1500,(R u51 Z2823 51),Z1500,Z1500⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u100 Z1866 100),Z3325,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R u79 Z775 79) u80 80),Z2170,Z4034,(R (R u79 Z775 79) u80 80)⟩,⟨Z1235,(R u79 Z2418 79),Z1235,Z1235⟩,⟨(R u78 Z1538 78),(R u121 Z2931 121),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1941 101),Z3501,(R u79 Z343 79)⟩,⟨(R u84 Z970 84),(R u100 Z2260 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2482,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R Z1574 u15 15),Z3105,(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u56 Z2031 56),Z3632,(R (R Z480 u12 12) u14 14)⟩,⟨(R u85 Z1106 85),(R Z2354 u14 14),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1388,Z2753,Z1388,Z1388⟩,⟨(R u79 Z1598 79),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1734 u33 33) u36 36),Z3293,(R u1 Z44 1)⟩,⟨Z558,Z2135,Z3868,Z558⟩,⟨Z1180,Z2390,Z1180,Z1180⟩,⟨Z1511,(R u56 Z2862 56),Z1511,Z1511⟩⟩,⟨⟨(R u100 Z180 100),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3351,(R u100 Z180 100)⟩,⟨(R u50 Z901 50),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4063,(R u50 Z901 50)⟩,⟨(R u57 Z1248 57),(R u79 Z2426 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u78 Z1543 78),(R u121 Z2937 121),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R Z401 u80 80),(R u37 Z1961 37),Z3521,(R Z401 u80 80)⟩,⟨(R u21 Z1044 21),(R u37 Z2290 37),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1336,(R Z2486 u80 80),Z1336,Z1336⟩,⟨Z1583,(R u57 Z3117 57),Z1583,Z1583⟩⟩,⟨⟨Z495,(R u100 Z2048 100),Z3665,Z495⟩,⟨Z1128,(R u78 Z2362 78),Z1128,Z1128⟩,⟨Z1392,(R u56 Z2767 56),Z1392,Z1392⟩,⟨Z1609,Z3206,Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u51 Z1782 51),(R (R Z3311 u120 120) u124 124),(R u1 Z102 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3923 u12 12) u76 76),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u56 Z1202 56),Z2409,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1521 u14 14),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z1521 u14 14),(R Z1521 u14 14)⟩⟩,⟨⟨(R u78 Z287 78),(R u37 Z1906 37),Z3428,(R u78 Z287 78)⟩,⟨(R u84 Z923 84),Z2218,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u121 Z1268 121),Z2437,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1553,(R u121 Z2944 121),Z1553,Z1553⟩⟩,⟨⟨Z406,(R u37 Z1972 37),Z3560,Z406⟩,⟨(R u21 Z1078 21),Z2330,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1340,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z1340,Z1340⟩,⟨(R u79 Z1587 79),(R u121 Z3137 121),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨Z505,(R u57 Z2067 57),Z3745,Z505⟩,⟨(R u21 Z1133 21),(R u78 Z2368 78),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u84 Z1425 84),Z2799,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3210,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u100 Z1798 100),Z3318,(R u65 Z118 65)⟩,⟨(R (R u78 Z723 78) u80 80),Z2166,(R (R Z3930 u12 12) u76 76),(R (R u78 Z723 78) u80 80)⟩,⟨(R u84 Z1219 84),Z2414,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u78 Z1529 78),(R u57 Z2925 57),(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1911 37),Z3488,(R u79 Z331 79)⟩,⟨(R u51 Z956 51),Z2222,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1288,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1288,Z1288⟩,⟨Z1560,(R u121 Z2982 121),Z1560,Z1560⟩⟩,⟨⟨Z455,Z2009,Z3610,Z455⟩,⟨(R u21 Z1083 21),Z2341,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1592,Z3158,Z1592,Z1592⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u57 Z2080 57),Z3752,(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1143 21),(R u78 Z2373 78),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u21 Z1458 21),(R u56 (R u51 Z2812 51) 56),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z1654,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1654,Z1654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1712,Z3261,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z555 79),(R u121 Z2106 121),Z3823,(R u79 Z555 79)⟩,⟨(R u85 Z1168 85),Z2385,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1501,(R u51 Z2824 51),Z1501,Z1501⟩⟩,⟨⟨(R u100 Z174 100),(R u37 Z1873 37),Z3326,(R u100 Z174 100)⟩,⟨Z797,Z2181,Z4035,Z797⟩,⟨(R u57 Z1239 57),(R u79 Z2421 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1539,(R u121 Z2933 121),Z1539,Z1539⟩⟩,⟨⟨(R u79 Z344 79),Z1958,Z3506,(R u79 Z344 79)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R (R Z2272 u76 76) u124 124),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2483 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z1577 u15 15),(R u57 Z3106 57),(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R u100 Z2042 100),Z3644,(R (R Z481 u12 12) u14 14)⟩,⟨(R u85 Z1107 85),Z2356,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1389,(R u56 (R u50 Z2764 50) 56),Z1389,Z1389⟩,⟨(R u79 Z1599 79),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z1749 100),Z3294,(R u1 Z45 1)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3871,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z1182,Z2394,Z1182,Z1182⟩,⟨Z1513,(R u56 Z2863 56),Z1513,Z1513⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u101 Z1895 101),Z3412,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u50 Z903 50),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4064,(R u50 Z903 50)⟩,⟨(R u57 Z1251 57),(R u79 Z2427 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1544,(R u121 Z2938 121),Z1544,Z1544⟩⟩,⟨⟨(R Z403 u80 80),(R u37 Z1969 37),Z3522,(R Z403 u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2299 u173 173),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1337,(R Z2487 u80 80),Z1337,Z1337⟩,⟨Z1584,(R u57 Z3118 57),Z1584,Z1584⟩⟩,⟨⟨(R u78 Z502 78),(R u100 Z2050 100),Z3666,(R u78 Z502 78)⟩,⟨Z1129,(R u78 Z2365 78),Z1129,Z1129⟩,⟨Z1393,(R u56 Z2768 56),Z1393,Z1393⟩,⟨Z1614,Z3207,Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u51 Z1785 51),(R (R Z3315 u120 120) u124 124),(R u1 Z103 1)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2161,(R (R Z3924 u12 12) u76 76),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u84 Z1213 84),Z2411,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1524 u14 14),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1907 37),Z3446,(R u78 Z288 78)⟩,⟨Z926,Z2219,Z926,Z926⟩,⟨(R u121 Z1271 121),Z2439,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1554,(R u121 (R Z2945 u113 113) 121),Z1554,Z1554⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1974 37),Z3598,(R u1 Z408 1)⟩,⟨(R u21 Z1080 21),Z2332,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1341,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z1341,Z1341⟩,⟨Z1588,(R u121 Z3138 121),Z1588,Z1588⟩⟩,⟨⟨Z512,(R u57 Z2070 57),Z3746,Z512⟩,⟨(R u21 Z1140 21),Z2369,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u84 Z1431 84),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3211,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u100 Z1800 100),Z3321,(R u65 Z125 65)⟩,⟨(R (R u79 Z772 79) u80 80),Z2167,(R (R Z3931 u12 12) u76 76),(R (R u79 Z772 79) u80 80)⟩,⟨(R u84 Z1220 84),(R u79 Z2415 79),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u78 Z1532 78),(R u57 Z2928 57),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨Z333,(R u37 Z1913 37),Z3491,Z333⟩,⟨(R (R Z957 u17 17) u20 20),Z2250,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1293,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1293,Z1293⟩,⟨Z1562,(R u121 Z3037 121),Z1562,Z1562⟩⟩,⟨⟨Z459,Z2011,Z3611,Z459⟩,⟨(R u21 Z1084 21),Z2343,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u79 Z1595 79),Z3166,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u121 Z2093 121),Z3753,(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1144 21),(R u78 Z2374 78),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u21 Z1461 21),(R u56 (R u51 Z2813 51) 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z1655 u80 80),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1655 u80 80),(R Z1655 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u50 Z1729 50),Z3262,Z35⟩,⟨(R u79 Z556 79),(R u121 Z2109 121),Z3854,(R u79 Z556 79)⟩,⟨(R u85 Z1170 85),Z2387,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1504,Z2852,Z1504,Z1504⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u37 Z1875 37),Z3327,(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z2188,Z4048,(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u78 Z1540 78),(R u121 Z2934 121),(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨(R Z376 u136 136),(R u37 Z1959 37),Z3517,(R Z376 u136 136)⟩,⟨(R u116 (R u84 Z1024 84) 116),(R u37 Z2278 37),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2484 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1580,(R u57 Z3111 57),Z1580,Z1580⟩⟩,⟨⟨(R u78 Z491 78),(R u100 Z2044 100),Z3661,(R u78 Z491 78)⟩,⟨(R u85 Z1111 85),Z2358,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1390,(R u56 (R u50 Z2765 50) 56),Z1390,Z1390⟩,⟨Z1601,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1601,Z1601⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z1753 100),Z3300,(R u65 Z63 65)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3872,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u56 Z1191 56),Z2399,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1515,(R u56 Z2869 56),Z1515,Z1515⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3415,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4123,(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1256 u17 17),(R u79 Z2428 79),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u78 Z1545 78),(R u121 Z2940 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R Z404 u80 80),(R u37 Z1970 37),Z3524,(R Z404 u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2325,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1338,(R u50 Z2560 50),Z1338,Z1338⟩,⟨(R u79 Z1585 79),(R Z3129 u53 53),(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u78 Z503 78),Z2052,Z3668,(R u78 Z503 78)⟩,⟨(R u21 Z1130 21),Z2366,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1421,(R u50 Z2770 50),Z1421,Z1421⟩,⟨Z1620,Z3208,Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1787 u33 33) u36 36),(R (R Z3316 u120 120) u124 124),(R u1 Z104 1)⟩,⟨(R u78 Z651 78),Z2164,(R (R Z3925 u12 12) u76 76),(R u78 Z651 78)⟩,⟨(R u84 Z1214 84),(R u79 Z2412 79),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1525 u14 14),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1908 37),Z3449,(R u78 Z290 78)⟩,⟨Z936,Z2220,Z936,Z936⟩,⟨(R u121 Z1274 121),Z2444,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1557,(R u121 Z2978 121),Z1557,Z1557⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1996 101),Z3602,(R u1 Z414 1)⟩,⟨(R u21 Z1081 21),Z2335,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1353,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z1353,Z1353⟩,⟨(R u79 Z1589 79),(R u121 Z3143 121),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨Z528,(R u57 Z2074 57),Z3747,Z528⟩,⟨(R u21 Z1141 21),(R u78 Z2370 78),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u21 Z1449 21),Z2806,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3227,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u116 (R u100 Z1858 100) 116),Z3322,(R u65 Z129 65)⟩,⟨(R (R u79 Z773 79) u80 80),Z2168,(R (R Z3938 u12 12) u76 76),(R (R u79 Z773 79) u80 80)⟩,⟨Z1222,Z2416,Z1222,Z1222⟩,⟨Z1533,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z1533,Z1533⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1934 101),Z3495,(R u79 Z334 79)⟩,⟨(R u84 Z967 84),(R u100 Z2251 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1305,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1305,Z1305⟩,⟨Z1566,(R u121 Z3038 121),Z1566,Z1566⟩⟩,⟨⟨Z469,(R u56 Z2019 56),Z3612,Z469⟩,⟨(R u21 Z1085 21),Z2346,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u79 Z1596 79),Z3168,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u79 Z550 79),(R u121 Z2096 121),Z3755,(R u79 Z550 79)⟩,⟨(R Z1154 u151 151),(R u78 Z2375 78),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u85 Z1487 85),(R u56 Z2814 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z1656 u80 80),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1656 u80 80),(R Z1656 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u50 Z1732 50),Z3263,(R u1 Z43 1)⟩,⟨(R u79 Z557 79),Z2117,Z3866,(R u79 Z557 79)⟩,⟨(R u85 Z1171 85),Z2388,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1507,(R (R (R Z2855 u115 115) u117 117) u120 120),Z1507,Z1507⟩⟩,⟨⟨(R u84 Z179 84),(R u37 Z1879 37),Z3328,(R u84 Z179 84)⟩,⟨Z883,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4050,Z883⟩,⟨(R u57 Z1245 57),Z2425,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u78 Z1542 78),(R u121 Z2935 121),(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩,⟨⟨(R Z400 u80 80),(R u37 Z1960 37),Z3519,(R Z400 u80 80)⟩,⟨(R u84 Z1036 84),(R u37 Z2284 37),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1335,(R Z2485 u80 80),Z1335,Z1335⟩,⟨(R u79 Z1582 79),(R u57 Z3112 57),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u78 Z492 78),Z2046,Z3663,(R u78 Z492 78)⟩,⟨(R u85 Z1112 85),(R u78 Z2359 78),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1391,(R u56 (R u50 Z2766 50) 56),Z1391,Z1391⟩,⟨Z1606,Z3205,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1765,Z3306,(R u65 Z69 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3895 u12 12) u76 76),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u56 Z1197 56),(R Z2406 u15 15),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1518,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z1518,Z1518⟩⟩,⟨⟨(R u78 Z284 78),Z1905,Z3427,(R u78 Z284 78)⟩,⟨(R u84 Z920 84),Z2217,Z4132,(R u84 Z920 84)⟩,⟨(R u121 Z1265 121),Z2435,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u78 Z1546 78),(R u121 Z2941 121),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R Z405 u80 80),(R u37 Z1971 37),Z3525,(R Z405 u80 80)⟩,⟨(R u21 Z1077 21),Z2329,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1339,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z1339,Z1339⟩,⟨Z1586,(R u121 Z3132 121),Z1586,Z1586⟩⟩,⟨⟨(R u78 Z504 78),Z2064,Z3670,(R u78 Z504 78)⟩,⟨(R u21 Z1131 21),Z2367,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u84 Z1422 84),(R u50 Z2771 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3209,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u100 Z1796 100),Z3317,(R u65 Z116 65)⟩,⟨(R (R u78 Z720 78) u80 80),Z2165,(R (R Z3929 u12 12) u76 76),(R (R u78 Z720 78) u80 80)⟩,⟨Z1216,Z2413,Z1216,Z1216⟩,⟨Z1527,(R u57 Z2924 57),Z1527,Z1527⟩⟩,⟨⟨(R u78 Z293 78),(R u37 Z1910 37),Z3471,(R u78 Z293 78)⟩,⟨(R u51 Z954 51),Z2221,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u121 Z1277 121),Z2450,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1558,(R u121 Z2979 121),Z1558,Z1558⟩⟩,⟨⟨(R Z429 u137 137),(R u101 Z2000 101),Z3608,(R Z429 u137 137)⟩,⟨(R u21 Z1082 21),Z2340,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1358,(R u51 Z2613 51),Z1358,Z1358⟩,⟨(R u79 Z1591 79),(R u121 Z3144 121),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨Z532,(R u57 Z2076 57),Z3749,Z532⟩,⟨(R u21 Z1142 21),(R u78 Z2371 78),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u21 Z1456 21),(R u56 (R u51 Z2811 51) 56),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z1653 u80 80),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1653 u80 80),(R Z1653 u80 80)⟩⟩⟩,⟨⟨⟨Z139,(R u116 (R u100 Z1861 100) 116),Z3323,Z139⟩,⟨(R (R u79 Z774 79) u80 80),Z2169,(R (R Z3939 u12 12) u76 76),(R (R u79 Z774 79) u80 80)⟩,⟨(R u84 Z1225 84),(R u79 Z2417 79),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u78 Z1536 78),(R u121 Z2930 121),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1939 101),Z3496,(R u79 Z335 79)⟩,⟨(R u84 Z968 84),(R u100 Z2254 100),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1571,(R u121 Z3041 121),Z1571,Z1571⟩⟩,⟨⟨Z479,(R u56 Z2025 56),Z3613,Z479⟩,⟨(R u85 Z1103 85),(R Z2353 u14 14),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1597,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1597,Z1597⟩⟩,⟨⟨(R u79 Z551 79),(R u121 Z2100 121),Z3756,(R u79 Z551 79)⟩,⟨(R u85 Z1166 85),Z2382,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1496,(R u56 Z2815 56),Z1496,Z1496⟩,⟨(R Z1657 u80 80),Z3258,(R Z1657 u80 80),(R Z1657 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2716816 ok2716816)
