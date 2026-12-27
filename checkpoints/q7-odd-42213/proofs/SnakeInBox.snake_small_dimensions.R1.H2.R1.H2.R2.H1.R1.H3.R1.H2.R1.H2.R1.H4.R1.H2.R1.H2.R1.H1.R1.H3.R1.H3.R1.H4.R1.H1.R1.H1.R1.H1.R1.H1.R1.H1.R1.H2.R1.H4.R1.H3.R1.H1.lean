import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (lf 12684992677) (lf 16040845519) (lf 62129722499121)) (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 29140480991253) (lf 6241869907) (lf 16980598971)) (node (lf 10256777044238822162438) (lf 16980091067) (lf 1843297) (lf 3318163)) (node (lf 1026915284316102788) (lf 1468220762757849094) (lf 136905372803301) (lf 3162431))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 14027448465) (lf 8892402629997261095088)) (node (node (lf 44533509529617) (lf 139653412798566) (lf 44533509529617) (lf 44533509529617)) (lf 34088551858214) (lf 68725987057741) (lf 1153060609606910172)) (node (lf 1270064576834273307) (lf 1432179320012849198) (lf 1859683) (lf 3227925)) (node (lf 100617059377319) (lf 15637979273) (lf 68727060930605) (lf 3342663))) (node (node (node (lf 4764917767) (lf 2031736) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 1794259) (lf 2056403)) (node (lf 10134659219) (lf 12416639145) (lf 15101304989) (lf 9445881521099733975230)) (node (lf 121506840682645) (lf 12819308705) (lf 130307497435301) (lf 3178789)) (node (lf 26940786647049) (lf 5436448837) (lf 1135039063399170220) (lf 3342675))) (node (node (node (lf 2751602697) (lf 126455917625396) (lf 2751602697) (lf 2751602697)) (lf 8855234388183685070992) (lf 52232641372183) (lf 9372063017957162926262)) (node (lf 99516339626131) (lf 12819341499) (lf 69825364418639) (lf 17249050873)) (node (lf 29139809902597) (lf 1153024871049330848) (lf 9076870068535266394310) (lf 3326251)) (node (lf 483375) (lf 15906480269) (lf 132507192058063) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 1712209) (lf 62129789599792)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 29140413874196) (lf 6376087579) (lf 68727732019293)) (node (lf 117657878806662) (lf 12685058205) (lf 53332555735073) (lf 3211529)) (node (lf 30239724216359) (lf 13893165191) (lf 136904835899561) (lf 3326271))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 14027432081) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 139654620758136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957911) (lf 12839492374438441861196) (lf 1153060608667254972)) (node (lf 119857237680274) (lf 1432213954964668462) (lf 15436906723) (lf 3227927)) (node (lf 127005875314855) (lf 127556637982856) (lf 13429734148748914294828) (lf 3260747))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 14698569875) (lf 1728691)) (node (lf 10403111059) (lf 16711622837) (lf 16980353229) (lf 141304359002361)) (node (lf 6509830173) (lf 17248542881) (lf 1062975421309026468) (lf 3326245)) (node (lf 26391030824968) (lf 7315497029) (lf 62129856897103) (lf 3293533))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 51682885550102) (lf 140754200477880)) (node (lf 10537312389) (lf 1548349) (lf 123710025195735) (lf 141303956250849)) (node (lf 55528894275589) (lf 15369609413) (lf 9076870068535266164902) (lf 3260721)) (node (lf 1532079) (lf 7449747535) (lf 132507191861423) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 131951059927056) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 62128917192781) (lf 141303419363561)) (node (node (lf 113809185431687) (lf 139653010145376) (lf 113809185431687) (lf 113809185431687)) (lf 846777897163571364) (lf 14832853147) (lf 68727664902236)) (node (lf 2214764553) (lf 16980091037) (lf 53332488618016) (lf 3178765)) (node (lf 56627600613383) (lf 127008023109831) (lf 16175145129) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 1376296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 16174948497) (lf 811059)) (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 12839492374438441746460) (lf 69827243532351)) (node (lf 51129505521685) (lf 17114325175) (lf 55531981545509) (lf 3195163)) (node (lf 127005875298439) (lf 745549) (lf 132507057823949) (lf 3211601))) (node (node (node (lf 11208417415) (lf 126455112319016) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 14765670596) (lf 16712130775)) (node (lf 1946329107) (lf 1531963) (lf 9298167940976811278492) (lf 141304358969585)) (node (lf 10805813393) (lf 12416589985) (lf 56631493189671) (lf 3260711)) (node (lf 101716168319113) (lf 3984911095072614285324) (lf 69826438291535) (lf 3293535))) (node (node (node (lf 756683911430455428) (lf 131953610063926) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282405043) (lf 135804653068439) (lf 8523849851)) (node (lf 1237015) (lf 33538661785629) (lf 140202833862863) (lf 9482770506747171700960)) (node (lf 95119098552453) (lf 15369543813) (lf 15638257893) (lf 3227955)) (node (lf 4094042157) (lf 7449862223) (lf 1144046262788341934) (lf 3244399)))) (node (node (node (node (lf 4630683653) (lf 1277980) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 12396644407632502292496) (lf 132507057660081)) (node (node (lf 26939175837705) (lf 139653278580836) (lf 26939175837705) (lf 26939175837705)) (lf 846777897163456660) (lf 1810525) (lf 141304224768221)) (node (lf 2147663880) (lf 9298010295745849426076) (lf 1013431976714698912) (lf 3162383)) (node (lf 10846928735012546469894) (lf 15638077639) (lf 68727060930661) (lf 3162439))) (node (node (node (lf 4764803079) (lf 1835104) (lf 4764803079) (lf 4764803079)) (lf 62125695688721) (lf 6107619411) (lf 2023651)) (node (lf 5570207763) (lf 9076653868811560468630) (lf 16980353243) (lf 69827176415294)) (node (lf 3394345040695296950284) (lf 1144019321196298414) (lf 55531914428452) (lf 3326235)) (node (lf 1384489) (lf 1794253) (lf 139104127590605) (lf 3162451))) (node (node (node (lf 1140924423) (lf 100067638165556) (lf 1140924423) (lf 1140924423)) (lf 11879653521) (lf 14765555860) (lf 17114783927)) (node (lf 3557007381) (lf 4228341811) (lf 53332690001999) (lf 17249067249)) (node (lf 123156108116112) (lf 1153025970829459632) (lf 56631426072614) (lf 3195179)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 13503521126143398363182) (lf 3195235))) (node (node (node (lf 9887797121271134814221) (lf 123159664394326) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12282388627) (lf 1108003719927611542) (lf 8523833403)) (node (lf 5838659591) (lf 11658617006051033448476) (lf 1144037465621479638) (lf 3227907)) (node (lf 125905424130181) (lf 1630279) (lf 132506789404841) (lf 3244349)) (node (lf 7315365933) (lf 14966989007) (lf 1974385) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 1179664) (lf 155653) (lf 155653)) (lf 11611185293) (lf 14966972559) (lf 62129789829200)) (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 8255152219) (lf 17114816731)) (node (lf 118209782145171) (lf 139100906021045) (lf 53332690051153) (lf 3326211)) (node (lf 1026919682362613892) (lf 1468229558850871302) (lf 16175145189) (lf 3211583))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 1771031555610981269512) (lf 138554572243056) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 34088551858198) (lf 53332555702301) (lf 1153060609606910140)) (node (lf 1270064576834265106) (lf 11732696719070832541742) (lf 6913040483) (lf 3277077)) (node (lf 96218610196615) (lf 127557309087940) (lf 68726792429645) (lf 3162443))) (node (node (node (lf 4765048839) (lf 2064508) (lf 4765048839) (lf 4765048839)) (lf 11216124826914795126824) (lf 1728659) (lf 2056371)) (node (lf 10403094675) (lf 16711622839) (lf 139103322218701) (lf 9445881521099197104318)) (node (lf 8117414157133615890572) (lf 17248542905) (lf 1062977070778040516) (lf 3195173)) (node (lf 26391030841380) (lf 6241787981) (lf 1135037413527748780) (lf 3178845))) (node (node (node (lf 9740061023700435124228) (lf 131953475846196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1466419) (lf 51682885648454) (lf 2039929)) (node (lf 10537312403) (lf 12685107379) (lf 12913153249393756520526) (lf 141304224686305)) (node (lf 55528894308389) (lf 1613893) (lf 9076870068535266394278) (lf 3178801)) (node (lf 163831125229612) (lf 1695823) (lf 132507192058031) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 62128917192783) (lf 62129655382064)) (node (node (lf 1216014781417381894) (lf 131956428636256) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 32988905898004) (lf 4501428942933745877018) (lf 68727732019261)) (node (lf 2214780949) (lf 16980091061) (lf 53332622934096) (lf 3227913)) (node (lf 56628003282983) (lf 15503909063) (lf 15638241449) (lf 3350935))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 132506252353741) (lf 1007699)) (node (node (lf 7674638247921714299016) (lf 139654889193596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015777091735) (lf 12839366271999406604316) (lf 2089087)) (node (lf 119859250954395) (lf 12819325111) (lf 1876069) (lf 3277079)) (node (lf 127004935774343) (lf 127557309087880) (lf 13429788193594314162220) (lf 3293515))) (node (node (node (lf 13355786375) (lf 117659019165736) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 14832787653) (lf 1126035161941164210)) (node (lf 12013723795) (lf 136901614280873) (lf 14832738461) (lf 141304359002353)) (node (lf 53328528777233) (lf 12685090977) (lf 1062977070777794724) (lf 3162407)) (node (lf 128105521160359) (lf 5167947789) (lf 62129856897071) (lf 3342685))) (node (node (node (lf 9731907717) (lf 123157516910646) (lf 9731907717) (lf 9731907717)) (lf 3959873587) (lf 122609976631447) (lf 136905708339384)) (node (lf 12147990677) (lf 33539064504349) (lf 140202833862875) (lf 17249018097)) (node (lf 10773132750418941878276) (lf 13758931077) (lf 9076870067985174806694) (lf 3309873)) (node (lf 12483674284) (lf 6375989319) (lf 140203773452495) (lf 3342701)))) (node (node (node (node (lf 2483101701) (lf 136349106503696) (lf 2483101701) (lf 2483101701)) (lf 3288719375) (lf 53331750395921) (lf 141303419363537)) (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 846777897163571348) (lf 16846151899) (lf 68727664902204)) (node (lf 17593662603272) (lf 139100905971885) (lf 123710025212065) (lf 3195149)) (node (lf 30239724199943) (lf 127008023044231) (lf 16712016041) (lf 3260741))) (node (node (node (lf 1006706695) (lf 1474612) (lf 1006706695) (lf 1006706695)) (lf 1450033) (lf 132506252353681) (lf 679987)) (node (lf 1204243) (lf 9076653869361651925142) (lf 15101305051) (lf 69826438225983)) (node (lf 33537050976269) (lf 17114325167) (lf 59930162274341) (lf 3244315)) (node (lf 819750800968704134) (lf 745551) (lf 139104396091597) (lf 3244369))) (node (node (node (lf 13355901063) (lf 131952670539816) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 14765670548) (lf 16712130743)) (node (lf 3556941843) (lf 4228358203) (lf 1826911) (lf 141304358969569)) (node (lf 123705863938193) (lf 17248493745) (lf 61029808136231) (lf 3309863)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 69826438291503) (lf 3318163))) (node (node (node (lf 42333143965709) (lf 136351656640566) (lf 42333143965709) (lf 42333143965709)) (lf 12550840499) (lf 1108007568553951430) (lf 8389615707)) (node (lf 3691175955) (lf 68723570810925) (lf 140202699612375) (lf 3162371)) (node (lf 125905692598437) (lf 15369609413) (lf 128108608659625) (lf 3277107)) (node (lf 7315267629) (lf 7449731087) (lf 1080995317645164718) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 12396716465226540220432) (lf 141303419117745)) (node (node (lf 44531361882121) (lf 131956831289446) (lf 44531361882121) (lf 44531361882121)) (lf 1499191) (lf 68725987057755) (lf 139105067180253)) (node (lf 2147647496) (lf 1564735) (lf 1153045214564941984) (lf 3211535)) (node (lf 10847144912193109426215) (lf 14027382921) (lf 62129722662989) (lf 3211591))) (node (node (node (lf 1543626759) (lf 1867876) (lf 1543626759) (lf 1543626759)) (lf 26941055115281) (lf 5839151123) (lf 2023635)) (node (lf 1812127763) (lf 12416639157) (lf 14832853149) (lf 69826371108926)) (node (lf 3394471143134332141588) (lf 12819341489) (lf 59380406452260) (lf 3244321)) (node (lf 26940786663461) (lf 1794255) (lf 139104127590573) (lf 3227987))) (node (node (node (lf 2751537159) (lf 117659824472116) (lf 2751537159) (lf 2751537159)) (lf 16174686377) (lf 1761367) (lf 16577781975)) (node (lf 3556941829) (lf 4228341787) (lf 69825498701911) (lf 17249067233)) (node (lf 1351717) (lf 1153025970829459616) (lf 60480052314150) (lf 3244331)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 13503584177088541343790) (lf 3228003))) (node (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 837769598330101906) (lf 1108007568553853078) (lf 13946306041455445753914)) (node (lf 5838921751) (lf 11658900734477227884572) (lf 1144037465621479630) (lf 3252619)) (node (lf 125906229502117) (lf 56630687948871) (lf 16712016103) (lf 3277117)) (node (lf 11879686309) (lf 16040730831) (lf 62129856946257) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 15906218149) (lf 16040714383) (lf 62129789829168)) (node (node (lf 918820095555379332) (lf 139652339056726) (lf 918820095555379332) (lf 918820095555379332)) (lf 32988906012708) (lf 6376087635) (lf 17114816699)) (node (lf 118209782145159) (lf 139100906021021) (lf 53332690051105) (lf 3350935)) (node (lf 1026919682631049348) (lf 14430101703) (lf 132506789388457) (lf 3277119))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 15101206733) (lf 9445818464106941382832)) (node (node (lf 2951623176328392572936) (lf 139654083887216) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 30239925518358) (lf 68725987057693) (lf 1153060609606779068)) (node (lf 120407060603027) (lf 1432213954964701238) (lf 194620404039779) (lf 3162391)) (node (lf 127005338443943) (lf 114362498449544) (lf 68726792429613) (lf 3195211))) (node (node (node (lf 2582715319200744800263) (lf 2080894) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11216124826914795126800) (lf 14698602707) (lf 1859795)) (node (lf 12013707411) (lf 136901614297257) (lf 123709890863261) (lf 9445881518900173848766)) (node (lf 1318945) (lf 12819243169) (lf 1062977070778040484) (lf 3227941)) (node (lf 22542538801160) (lf 7315529805) (lf 1957999) (lf 3195229))) (node (node (node (lf 9731907719) (lf 138550545711156) (lf 9731907719) (lf 9731907719)) (lf 3691421747) (lf 51682885648406) (lf 140754200477928)) (node (lf 12147925139) (lf 12685107355) (lf 12913288357932669026382) (lf 17249050865)) (node (lf 55528088969221) (lf 178125984538628) (lf 8781695141208057757862) (lf 3211569)) (node (lf 1433773) (lf 5436465223) (lf 140203907735759) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 53331750412305) (lf 132507192107241)) (node (node (lf 1216014783430656015) (lf 136354475212896) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 103916265447573) (lf 14967087323) (lf 68727731888189)) (node (lf 1543675913) (lf 12684992669) (lf 53332622934048) (lf 3293449)) (node (lf 30239321546759) (lf 14430036103) (lf 16712081641) (lf 3178821))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 16175079633) (lf 1007667)) (node (lf 7674638256168252850316) (lf 105015642742935) (lf 12839492374438441861148) (lf 69827243663455)) (node (lf 1286173) (lf 17114325179) (lf 59930162520133) (lf 3293463)) (node (lf 100617059360903) (lf 127557309071496) (lf 13429788191944442740780) (lf 3342667))) (node (node (node (lf 10134610055) (lf 123156577386536) (lf 10134610055) (lf 10134610055)) (lf 16174686383) (lf 14161584277) (lf 17114800375)) (node (lf 7748434236364146507923) (lf 16711622825) (lf 16980353181) (lf 141304359002337)) (node (lf 6509830161) (lf 17248526521) (lf 1892455) (lf 3211559)) (node (lf 97318121808009) (lf 7315628109) (lf 69826572574799) (lf 3162463))) (node (node (node (lf 11342520453) (lf 125356540198966) (lf 11342520453) (lf 11342520453)) (lf 3691405331) (lf 135804653068487) (lf 140754200363192)) (node (lf 12147925125) (lf 68723570860085) (lf 123710025162959) (lf 17249018081)) (node (lf 10773348923201055662084) (lf 1876165) (lf 132506789404901) (lf 3326257)) (node (lf 1417261) (lf 7449731143) (lf 140203773452463) (lf 3162479)))) (node (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 62127843418129) (lf 132507191877809)) (node (node (lf 95667176464518) (lf 131956697071716) (lf 95667176464518) (lf 95667176464518)) (lf 828761849185206420) (lf 14967070875) (lf 68727664771132)) (node (lf 2147663892) (lf 139100905971869) (lf 123710025113761) (lf 3260685)) (node (lf 56628540203047) (lf 1035945575865442438) (lf 9150666052579048063144) (lf 3293509))) (node (node (node (lf 1543577607) (lf 1490998) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 8855446076609906966672) (lf 67076786634802)) (node (lf 1543675923) (lf 9076626847213796245654) (lf 139103322218715) (lf 69827176546398)) (node (lf 51129237020685) (lf 140200551866551) (lf 59380406698052) (lf 3277083)) (node (lf 1035923583082487942) (lf 181425459019852) (lf 139104396091565) (lf 3293521))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 16174686381) (lf 14094467220) (lf 17114783975)) (node (lf 29139004465171) (lf 4094124083) (lf 53332690034775) (lf 17249067257)) (node (lf 15100813469) (lf 17248493729) (lf 60480052543558) (lf 3326247)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 61029808201775) (lf 3342687))) (node (node (node (lf 9887652997286160605188) (lf 138550679928886) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12148170899) (lf 999917328870719638) (lf 8389615675)) (node (lf 5838659603) (lf 68723570810909) (lf 140202699579599) (lf 3187075)) (node (lf 99517145063557) (lf 13758931077) (lf 136905372803303) (lf 3178813)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 1144046262788145326) (lf 3309935)))) (node (node (node (node (lf 2508919334607006007301) (lf 98966515908636) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4228243471) (lf 15101206735) (lf 9445818464107210014928)) (node (node (lf 26940249612301) (lf 136354877866086) (lf 26940249612301) (lf 26940249612301)) (lf 34638307680279) (lf 53332555816989) (lf 141304224653533)) (node (lf 1270046982634954770) (lf 69823216705591) (lf 1153045214564843680) (lf 3178773)) (node (lf 10847144907794660253702) (lf 15637995657) (lf 62129722662957) (lf 3227975))) (node (node (node (lf 2617368583) (lf 1884262) (lf 2617368583) (lf 2617368583)) (lf 62125695672361) (lf 1522266157846519826) (lf 2023603)) (node (lf 5570224147) (lf 101717107974313) (lf 15101305037) (lf 9445881521099734106334)) (node (lf 3394471141484863324172) (lf 12819341473) (lf 130307766132933) (lf 3293473)) (node (lf 22542605918217) (lf 14631420108) (lf 130307497500845) (lf 3277139))) (node (node (node (lf 1140924421) (lf 123157382692916) (lf 1140924421) (lf 1140924421)) (lf 132503030800529) (lf 52232641470535) (lf 16577781943)) (node (lf 29139004465157) (lf 8254906427) (lf 69825498701903) (lf 141304224751857)) (node (lf 29140078370853) (lf 1153025970829394080) (lf 128108608413863) (lf 3260715)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 13503584176538181550126) (lf 3309923))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 1794139) (lf 17114833147)) (node (lf 47832446984211) (lf 12685107381) (lf 1144037465621446862) (lf 3260675)) (node (lf 125906229436549) (lf 56630687883271) (lf 136904835915945) (lf 3309885)) (node (lf 12685025453) (lf 14966972615) (lf 62129856946225) (lf 3219847))))) (node (node (node (node (node (lf 141838207991812) (lf 100065222246416) (lf 141838207991812) (lf 141838207991812)) (lf 15906349229) (lf 8781650092566125265038) (lf 508967238280806448)) (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988906012692) (lf 8255168603) (lf 2072701)) (node (lf 100065692762246) (lf 12685058221) (lf 53332689952801) (lf 3178761)) (node (lf 1368103) (lf 15503843527) (lf 16712016101) (lf 3309887))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 16174948557) (lf 9445818463007429755056)) (node (node (lf 2951695233922430500872) (lf 138555109113976) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 34088551759894) (lf 68725718491165) (lf 1139548160517701820)) (node (lf 102265051635858) (lf 1432213954964701230) (lf 15504023779) (lf 3211543)) (node (lf 100616656707719) (lf 1044949476048404616) (lf 68726792233005) (lf 3244363))) (node (node (node (lf 10134560903) (lf 98967321215016) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 14430134419) (lf 1859763)) (node (lf 14161191059) (lf 12416622761) (lf 139103322218653) (lf 9408965512754617893054)) (node (lf 2214830097) (lf 17248542897) (lf 1044961022799544484) (lf 3309861)) (node (lf 26391030841352) (lf 6241755205) (lf 69826572574823) (lf 3277149))) (node (node (node (lf 11342520455) (lf 139650057355316) (lf 11342520455) (lf 11342520455)) (lf 3959857203) (lf 47834259308566) (lf 1153058410315186360)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 12913288357382577635406) (lf 17249050849)) (node (lf 55528894341157) (lf 1679557) (lf 9076843046387410583718) (lf 3244337)) (node (lf 1532077) (lf 6376005711) (lf 140203907735727) (lf 3260781)))) (node (node (node (node (lf 9798992004) (lf 126453501706256) (lf 9798992004) (lf 9798992004)) (lf 3288719399) (lf 62127843434513) (lf 132507192107217)) (node (node (lf 1216014783430647814) (lf 138553498501216) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 101716973625493) (lf 16846135515) (lf 68726792364093)) (node (lf 2214780937) (lf 16980091053) (lf 53332622835744) (lf 3326217)) (node (lf 56628540153895) (lf 15503777927) (lf 136905372803241) (lf 3195205))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 15101206673) (lf 811091)) (node (lf 7674638256168252850312) (lf 7010591510958326464662) (lf 12839492372788972978204) (lf 69827243663423)) (node (lf 33537319477269) (lf 12819292335) (lf 59930162520101) (lf 3326231)) (node (lf 127005875364007) (lf 647245) (lf 139104396091621) (lf 3178833))) (node (node (node (lf 11208351879) (lf 125355600674856) (lf 11208351879) (lf 11208351879)) (lf 11879686313) (lf 14832672917) (lf 16712130791)) (node (lf 1220629) (lf 1116994424628740264) (lf 139103053652125) (lf 17249067261)) (node (lf 1297089471455658000) (lf 12685025441) (lf 61029808365639) (lf 3227943)) (node (lf 128104984289445) (lf 6241755149) (lf 69826572574767) (lf 3211615))) (node (node (node (lf 11342585993) (lf 126456051843126) (lf 11342585993) (lf 11342585993)) (lf 11289668611578937106450) (lf 122609976533143) (lf 2056315)) (node (lf 810733704834072708) (lf 68723570860061) (lf 140202833862871) (lf 17248952545)) (node (lf 99517413531813) (lf 1613957) (lf 136904835916005) (lf 3195187)) (node (lf 3288703013) (lf 5302181903) (lf 140203773255855) (lf 3211631)))) (node (node (node (node (lf 2483200005) (lf 139647641436176) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 62128917192721) (lf 141303419347153)) (node (node (lf 113259362508934) (lf 138553766936676) (lf 113259362508934) (lf 113259362508934)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 68726725247036)) (node (lf 1476558856) (lf 139100905906333) (lf 1153045214564942032) (lf 3293453)) (node (lf 56628540137479) (lf 15637995717) (lf 1941613) (lf 3342661))) (node (node (node (lf 2617319431) (lf 1753174) (lf 2617319431) (lf 2617319431)) (lf 62125695688745) (lf 1728595) (lf 2056439)) (node (lf 3422724115) (lf 9076653869361651826838) (lf 123709890977949) (lf 69827176546366)) (node (lf 51131384569877) (lf 140200551833775) (lf 59380406698020) (lf 3293467)) (node (lf 1035927981531652230) (lf 1695949) (lf 132507057627309) (lf 3342673))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 120960373522580) (lf 17114783959)) (node (lf 1946329093) (lf 8254890043) (lf 69825498701915) (lf 141304358904033)) (node (lf 15100813457) (lf 855787295642878112) (lf 60480052543526) (lf 3162411)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 13503584177088541540430) (lf 3162467))) (node (node (node (lf 9887797121270329483268) (lf 139650191573046) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550856883) (lf 1108007568553951382) (lf 8523833435)) (node (lf 3691175943) (lf 68723570745373) (lf 1008928926708973774) (lf 3195139)) (node (lf 125906229469349) (lf 15369543813) (lf 16175145191) (lf 3195197)) (node (lf 7315234853) (lf 14027448519) (lf 1144045712428351662) (lf 3342703)))) (node (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 16174948559) (lf 9445818464107210014896)) (node (node (lf 26940249612297) (lf 138553901154406) (lf 26940249612297) (lf 26940249612297)) (lf 34638307581975) (lf 68725718605853) (lf 139104127525053)) (node (lf 1270064574820999186) (lf 69823216672815) (lf 1153045214430625952) (lf 3195157)) (node (lf 10847144912193109417990) (lf 14027366537) (lf 68727060930637) (lf 3293511))) (node (node (node (lf 2617434119) (lf 1966192) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 1761491) (lf 2056419)) (node (lf 3025491222364862709779) (lf 136901614297269) (lf 16980386013) (lf 9445881521099734106302)) (node (lf 88521223397525) (lf 12819308721) (lf 130307766132901) (lf 3326241)) (node (lf 26940786663433) (lf 1679437) (lf 1080994217999302828) (lf 3293523))) (node (node (node (lf 2751537157) (lf 125356405981236) (lf 2751537157) (lf 2751537157)) (lf 16174686353) (lf 47834326425623) (lf 16577650871)) (node (lf 10182836931262867980292) (lf 4501284810151336230938) (lf 69825364451415) (lf 141304224751841)) (node (lf 55528357437477) (lf 1153025970560958624) (lf 131407143526599) (lf 3309867)) (node (lf 483373) (lf 15906611405) (lf 140203907735783) (lf 3342691))) (node (node (node (lf 95117487743109) (lf 131955757547606) (lf 95117487743109) (lf 95117487743109)) (lf 33538661834789) (lf 6376104027) (lf 16980599003)) (node (lf 47832446984199) (lf 12685107357) (lf 1144036915530088654) (lf 3293443)) (node (lf 810742502202318980) (lf 1468229559387799623) (lf 15638257833) (lf 3326269)) (node (lf 15906250925) (lf 16040714439) (lf 62129856716849) (lf 3342715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22b61bd84d908c5 0xabe157863d056d 0xa6215bc2710565 0x1ae2457c0e702ea) (w 0xccc0f548b18ce2 0x18ac35c432d865a 0x21e1ee80869167 0xf7632b84f508e5)) (q (w 0x78c18f81890541 0x1bec3a0875b02da 0x1c37986f90dea 0x18f43238562916b) (w 0x22e62e386b6916f 0xef404480910155 0x4fc06181269177 0x22f631682a2824f))) (q (q (w 0x3a45fc63308c9 0x114c01688c181c6 0x190422948c388a2 0xa8a463c6a1118b) (w 0x19f435048c984ca 0x233632b84769197 0xa4a467c6710d29 0x11ea468c29703a2)) (q (w 0xe1423ac4750c76 0xdbc22a447b89da 0x190446ac0ed11a7 0x1d463f9875091af) (w 0x236637086ed111d 0x1a9246dc5230aa9 0x22aa46ec67d0d9e 0x1e9246fc6d50dc2)))) (q (q (q (w 0x1fcc3f348e18ffa 0x238e21685168fcf 0x2372472c67d0d49 0x1b2433248e78616) (w 0x229c36788a891d3 0x177c35f48eb91be 0x20fc32e867d0662 0x20d441e8843108a)) (q (w 0x23be2c9866c91db 0x11e2478c38b0acd 0x18ac35a48f38716 0x114247bc46311eb) (w 0x19f435148f986ce 0x23f61c6847491f7 0x1cc2472c6cd11c9 0x163433647318ffa))) (q (q (w 0x240631e829291ff 0xa82481c24f03d5 0x116210cc21d0432 0x96c1b0490586ce) (w 0x24261328288920f 0x1264485c5970d4d 0x243e2d786a8921b 0x1eaa380c7010e59)) (q (w 0x78c1da875f0fa6 0x244632886688e5b 0xa4a489c1a70569 0x245e072891584ea) (w 0x23da48cc0e5001d 0xd621f7c3ef07e6 0xe3400743f384b6 0x246e18586a491ef))))) (q (q (q (q (w 0x1d860f187050ec1 0xaca48ec43f08a5 0xcb41ac491f8cb2 0x14e2490c30b02de) (w 0xc5435249238c62 0x249e34081ea924b 0x114a394c7f90e51 0x132c1de4929899a)) (q (w 0x1c14397492b8976 0x133c2d986a88e5f 0x24b60718458899f 0xaba497c3670996) (w 0xcd40f549318342 0x24ce2cb86a8866b 0x24d612d86e506c1 0x78a49bc6770d71))) (q (q (w 0x1934334475f8ebe 0x24ee25f88e49273 0x17da49ec5c70d75 0x49424b493f87fe) (w 0x94431349418892 0x197c15a49438b6a 0x164412d81da928b 0x129417a8694928f)) (q (w 0x230e49588c29293 0x24624a5c265050d 0x123c325494d81da 0xd9c0748458929f) (w 0x110c1de800f0996 0x2412461c8c30882 0x15c1d649518996 0x10fc23b49538812)))) (q (q (q (w 0x255e0b1828492ab 0x1a524acc36d0a8d 0xb24335495b8c5a 0x257e26d846292bb) (w 0x1fba4b0c6e10cc9 0x258e2ec83b511c2 0x1af24b2c2650541 0x1fe437c49678cfa)) (q (w 0x25ae003875b12d3 0x150c2a382050b81 0x25be18981ea92db 0x25ba4b8c1630385) (w 0x25a43d343038606 0x182a4b4c3b5000e 0x994142496f8b32 0x25d6314853692e7))) (q (q (w 0xa524bbc2e90d25 0x1a40ee497984e2 0xc1418b81ea80d3 0xc5e3828702860b) (w 0xed438887fb0f45 0x9dc325470380f6 0x38607089148e0b 0x245618d866f0d71)) (q (w 0xd6a4bdc27703d5 0xba41ae497d8656 0x21b42cc887092ff 0x18940ff861c9303) (w 0x261632786649307 0x260e30e89830b85 0x11a2342c68503d5 0x994152498781f6)))))) (q (q (q (q (q (w 0x261e26d89869313 0x4624c5c5a10d25 0x105c287498d81e2 0x1bec37c8006931f) (w 0x8a411183588df3 0x18941eb85c28df7 0x18408c49918c3e 0x265607881149327)) (q (w 0xa424cbc3c90d21 0xc6c35b499984e2 0x267612c83569337 0x14424b5c96b03c5) (w 0x1d6c0f1499f829a 0x268631882a08eb7 0xed24d1c6290a69 0xbf40f547a78f4e))) (q (q (w 0x269e3218296934b 0x1ae24d4c2010525 0x1bcc00349ab8c5a 0x52428646f38dea) (w 0x26b607d84668deb 0x4624d7c0f108d1 0x9dc17349b181ee 0x26d606781149367)) (q (w 0x19f435f49b781e2 0x26ee16188689373 0x25724dec0db0235 0xa924dfc55d0c9e) (w 0x3ec4e0c4670c66 0x27161bb85469387 0x20da461c0551185 0x20d41bc838b130e)))) (q (q (q (w 0x27264ad8286938f 0x272e4e386d510ed 0xa1a4e6c9c31109 0x9944e7c0d905ea) (w 0x230c1c889cc93a3 0x61c1bc89d1105e 0x271c4e586d511be 0x237e06981149187)) (q (w 0x11624a4c6711291 0x136c42b49c786ee 0x9e432549cb9096 0x230c41949cd8886) (w 0x15743278665137e 0x1574327866b0586 0x230e22189288abb 0x1a4a4dfc5990d21))) (q (q (w 0x1f3a4e9c5a105e6 0x139c470c3b511c2 0x269618389a493ab 0x11624ebc3db0a89) (w 0x8c1d649d986c6 0x277621f845493b7 0xa244efc6310a6d 0x18941eb861e93c3)) (q (w 0x2796317855493c7 0x92c4d249e788ce 0xa424f4c35f06b6 0x18dc31e86a30a7e) (w 0xcb229fc66d0cd2 0x27ae1ad836104a6 0x159a4f6c5c70d69 0x27be327856f0a4e))))) (q (q (q (q (w 0x27c600580090211 0xd6c11381fd04c1 0x13b423949f386be 0x1114274847293eb) (w 0x40c223847893ef 0x10fc23c49f98cbe 0x27f6081800e93f7 0x197c19884ef0d81)) (q (w 0xbfc18681ea93ff 0x280e29185569403 0x1ec43c7c7fd0f1d 0x281e2c3866a940b) (w 0x79c13981810521 0x282e0aa83609413 0x283602980550569 0x17d2507c15b0531))) (q (q (w 0x174c3964a1187fe 0x18bc2ac4a138ba2 0x285e2938562942b 0x171c50cc18f0ab5) (w 0x2876126835e9437 0xd7c1b0832f1401 0x7ac500897c943f 0x25f650f8255049a)) (q (w 0x130c510c4250a3d 0x288e33886b48987 0x289621184ed0a39 0x12de27484b70a35) (w 0x15aa513c5990d25 0x3c415a4a2986f2 0x19aa516c1871457 0xd7a517c64f0ade)))) (q (q (q (w 0x9540f54a318446 0xd6c1b0832b065e 0x28d60d782b09467 0x1a9250aca1508cd) (w 0x7aa51bc6e7097e 0x12fc3544a398656 0x196419882b09477 0x28fe1b18538947b)) (q (w 0x290601080230531 0x1a8a4ffc6db13fd 0x12c2b34a438b5e 0x291e2e38a22948b) (w 0xa52524c6470521 0x10b43124a4b8c8e 0xc5c0034a4d8b06 0x293e2748474862f))) (q (q (w 0x159a528c6710d21 0x9344d24a538cb6 0xcbc51882b094ab 0xd7c19789a49463) (w 0x8fc40b4a5786c2 0xcdc19a4a59914a 0x296e0be8294866b 0xad252ec22d0561)) (q (w 0x297e13882b70452 0x298631b868103d6 0xa5251ac65d1469 0xc6c15749a99352) (w 0x171c3024a63830e 0x283e1748a0e94cb 0x50a533c335056d 0x148c2ac4a69804e))))))) (q (q (q (q (q (q (w 0x165c33786a694d7 0x299e32c8a6694db 0x29be1988659056d 0x602538c6850d7d) (w 0xa5422a8a7386da 0x12402780a894eb 0x2a602882b0809f 0x7aa53bc4bf08a5)) (q (w 0xc6253cc30f0602 0x1afa53dc1e503d2 0x19c435b4a7d8c86 0x1b042f3868494ff) (w 0xc6c3604a818d8a 0x2a0e316866f0546 0x295652b8a551465 0x295e183825506c1))) (q (q (w 0x1b0e36186370d89 0x9e01382030301 0x1992014c029010d 0xaec53740878ca2) (w 0xfbe27083ee8d8b 0x1a37fc6ff000d 0x1bf400346f78dee 0x1bf63ab81e2800f)) (q (w 0x78a3abc75903c5 0x1dc413741e38eba 0x1d763b9826e8eb3 0xed2137c76f04dd) (w 0x1e941da476f8f46 0x1dce3d483b48ee3 0xed23d1c7ab0769 0x1efc21e43b58f5a)))) (q (q (q (w 0x1ea63dd843c8f4b 0x10f23d5c7bd0879 0x1ee421e47ad8f82 0x1ee63ed8524887b) (w 0x14923ddc7df0a49 0x1f7429247bd8fb2 0x14963eb85248f7f 0x1e0233dc7ff0cf5)) (q (w 0x1fec38c47818ff6 0x1c963fd87248e33 0x1e623a5c7fb0e95 0x1fec3e647998ff6) (w 0x1f363fd87ec8f83 0x1dba37ec7fb0df9 0x1fec21e476f8ff6 0x14963fd8524887b))) (q (q (w 0x1c7a389c7fd0e25 0x1ff43a1471f8ffa 0x1dde3fe87768e87 0x1f8a3e2c7fd0f89) (w 0x1ff437b47d78ffa 0x1d5e3fe87568def 0x1dc2137c7fd04dd 0x1ff43de47718ffa)) (q (w 0x1c2e3fc870a8f7b 0x1d12390c7f90e41 0x1fe43a747458ff2 0x1e463fc87908e9f) (w 0x1d623cec7f90f39 0x1fe43d447598ff2 0x1ee63fc87b88f53 0x1c523c9c7f30f25))))) (q (q (q (q (w 0x1fcc3b447158fe6 0x1e3f980068ed3 0x1dca0f1c7f303c5 0x1f4c38647738fe6) (w 0x1c5e3e987168e1b 0x1cf239bc7d30e6d 0x1f4c3ca473d8fa6 0x1e7e3e9879e8f2b)) (q (w 0x1f223dac7d30f69 0x1f4c3e847c98fa6 0x1bfe3e986fe8fa3 0x1e923d1c7d30f45) (w 0x1e2c3c447a58fa6 0x1d263c587488f13 0x1d5239cc78b0e71 0x1e2c38747558f16))) (q (q (w 0x1dfe3c5877e8e1f 0x1db239fc78b0e7d 0xb1c490476d8f16 0x1f4e00488ba8f17) (w 0x14ea3ecc16313c1 0x248c14247db82c6 0x13c41de47dd82c6 0x110c1b7800e8fbf)) (q (w 0x1f8e25f845308b2 0x1fb6134826712d5 0x1fce145828702c2 0x10b42c1836d0759) (w 0x10b41b883ac8ff3 0x277c14247fb8b06 0x1ffe32e85668ffb 0x13ac3ef48bb8352)))) (q (q (q (w 0x248610386a48fbf 0xf6c32089238b7e 0x12fc463845308b2 0x29be19a891e93c3) (w 0x2a1621685910755 0x14e40f983c90e59 0x171c4304a878a6e 0x5d414a4a8990c6)) (q (w 0x248e49186a09517 0x2a3611f80610391 0x28e2547c4cd0d51 0xd841ad824b04a6) (w 0x2a46197835e9473 0x2a4e51c8a790496 0x255a54ac36308ad 0xad254bca270c5a))) (q (q (w 0x13e32f8105009e 0x11e254cc2630545 0xac1484a9b81e2 0x28265048273153b) (w 0x1dbc0b2878d06c9 0x1a4254fc5370a6a 0x1442550c5370c52 0x8142df4aa38822)) (q (w 0x1a9414883df154b 0x2a9e31b863d0d46 0x1aa435281ff124d 0x62c0c8896a924f) (w 0x2aae33e86c09553 0xa4c01582050301 0x1aa435286430522 0x9cc5048292955b)))))) (q (q (q (q (q (w 0x94c12581ea9413 0x72402b80b0955f 0x2ac60dc815b004e 0x155a559c0f30df1) (w 0x2ad629185c7031e 0xc740e1815f0ebd 0x24da55bc31f053e 0x10441da493789ae)) (q (w 0x166c1da4ab98816 0x2ae4287860b09ba 0xc5c37f8ab7126e 0x45402f805b01e6) (w 0x19dc35a4abb8236 0x1a9a55fcab9157b 0x20c14b85bf0c86 0x2060a180270102))) (q (q (w 0x11e2041c59b0c05 0x135c55e4ac18c82 0x2b0e2ff8ab9157b 0x2ae435b86790ec1) (w 0x46a562c9370bfe 0x63c5014ac781ae 0x1444486860a9593 0x46414f81c6921b)) (q (w 0x2b3607989689597 0x14342e284d30d79 0x1a942cb84990c0a 0x2b3e32b867d11f6) (w 0x1ae424c866f0d49 0x2abc4034ad18a16 0xd4c5048aae95a7 0x3cc37f8ab695ab)))) (q (q (q (w 0x2b2c08a805f00b6 0x404003872a956f 0x201c0a8881e95af 0x1e8c3f485ac95b3) (w 0x2b7602d831695b7 0x3cc1514adf80be 0x6243b0831704d6 0x71c0b2815f031a)) (q (w 0x9b41514ae18392 0x2b82572c0f315c7 0x1d6a56fcae515be 0xaec41a4ae18312) (w 0x2ba60a2835b15cf 0x452575c4d70a19 0x2aaa516c1c3145a 0x12644994aed8cae))) (q (q (w 0xca2577c5110c16 0x2112192c32503c2 0x2662194c8350662 0xf7c2df4af18576) (w 0xef257ac6a315e7 0x18cc1514af789e6 0x2bee2ce860495f3 0x20257ec6810d49)) (q (w 0x206440184cd01d6 0x5140a4814d15ff 0x1c8a580c1b90bf2 0x3ac2294723800e) (w 0x10fc582c4cd1607 0x1acc57d8760960f 0xed456f831f063a 0x2a8c286840b09ae))))) (q (q (q (q (w 0x33c22984990a22 0x2c1c41788251576 0x12745754afb887e 0x34418b8ab915d7) (w 0x20ec02d805f1576 0x246255dcacb108a 0x11cc22988d7071a 0x143c31b869909a6)) (q (w 0x10fc55d890d15de 0x2b7c41d469995f6 0x235e42289371572 0x7240c6805f062d) (w 0x2b7c56d81f70386 0x127425183f1076a 0x182c30485110a1e 0x1a1c34c8ae511ae))) (q (q (w 0xd8c29d469995f6 0x14dc0b2836491af 0xe2c239490d8a6a 0x56c0678a2c9233) (w 0x9c415d89990526 0x1a6441a4a2d8cbe 0x2b3a34ccb01145a 0x1a6658086990d9e)) (q (w 0x45255dc0d10271 0x452565c0f301a2 0x1a6441b4a9b9536 0x2b3e1c483a48d33) (w 0xef21eec38507b9 0x1a941ef8adf8972 0x23e2577c67d11f6 0x3b447b4afb8992)))) (q (q (q (w 0x2c2607684529603 0x2c2e29185c70aa9 0x1ad234cc30b0d31 0xa82536c60314da) (w 0x6341524b0d8c5a 0x2c463678aaa961f 0xc82589c1491031 0x2c258ac7890cf2)) (q (w 0x1ac1de8b178842 0x13c007407d80fa 0x2ace07b8ab2809f 0x37c08b4b19854a) (w 0x59458c829d04da 0x2bfa14ec721038a 0x17e40dc81450292 0x13a390c699047e))) (q (q (w 0xa4c013802b01ca 0x200c13882bb1332 0x8fc11981b9106a 0x1ad416e8760809f) (w 0x143c2ff8ac3158a 0x2c6e1c5882695ff 0x114c23980e51601 0x134c2888499087e)) (q (w 0x70429d4b018a1e 0x114406783630236 0x180c2e3889308a6 0x18dc32d86a70b2e) (w 0x144424c8b01087e 0x2b1418e87609603 0x8f411b8b011586 0x3c07888fc9603)))))))) (q (q (q (q (q (q (q (w 0x33c07280ed022a 0x143c24c84d308a6 0x192a47ec43f0a22 0x41c33e852904ea) (w 0x11dc1c5838d1142 0x2b2458ec43f08e6 0xe2c2f94b1f8536 0x2aac199847307ba)) (q (w 0x2c7c44c86cf12ce 0x33c54d4b1f887e 0x2b2445084530716 0x143424c88dd1132) (w 0x2a6e21f8b1f09a6 0x196c44c8ac91141 0x23f42ff8a9b0cae 0x17e40278b011537))) (q (q (w 0x114c4db8476809f 0x1444287849909a6 0x13c41b49b7887e 0x26da027c7210d32) (w 0x4ea4dbc8350cbe 0xb6c40c8293019e 0x9c415d876105a6 0x20d45618ac502a2)) (q (w 0x26dc57f85031006 0x4ee11e8237047e 0x4ea4dbc1511005 0x414007413b9602) (w 0xa4c23b802b01ca 0x197c13882bb0522 0x17ca561c43f10ee 0xccc58e854d07ba)))) (q (q (q (w 0x1b3c36089670662 0x10fc561867d0cae 0x11440ad88d692cf 0x21dc13882bb0522) (w 0x143424c88dd1132 0x23f4300896709a6 0x235e09d843f0bf2 0x4ec46b85f91535)) (q (w 0x1a64390804f106e 0x166429a404f8616 0x1a663388a268277 0x1c8637e877505f1) (w 0x1d8455c48d785ae 0x1a44288867305ae 0xcc437848fd8d2e 0xa824b3c36106ae))) (q (q (w 0x7040dd875b053a 0x18b431486750a6e 0x2b0e0f187849537 0x2bfe1698ac5864e) (w 0xed430483f10a1d 0x19cc54f4b019572 0x235c3484a9f8c52 0x2c0c58948d78d2e)) (q (w 0x3ac40c4b1f887e 0x2c7a590c43f08a6 0x52446b8b238932 0x9f411b823d0b32) (w 0x10fc5814b259086 0x2c862528b209607 0x2c9447e8b278932 0x210c11e82370b32))))) (q (q (q (q (w 0x1a5433989d4964b 0xb4c35b4b29919e 0x2cae3d189d50ebe 0x23f647e86010a21) (w 0x2c960278b251075 0x2cb629d805f06c9 0xb4c4584b2f8392 0xbe2598c5dd0ec2)) (q (w 0x2cbc0af8b3103c2 0x1e343f7890d0a46 0x2c043b787710efe 0x126c25285090a06) (w 0x104454f8a270d22 0x166430586050816 0x2c061358634953f 0xbbc597c6750d29))) (q (q (w 0x2cce37f87469663 0x2c944218a9f1075 0x235a592c27d009e 0x114a47ec8fd0292) (w 0x9c14b8b358c92 0x3ac18481510286 0x23f424c84a51042 0x8fc11b823d1012)) (q (w 0x21ec2cc81b904fa 0x2c9443d8883153e 0x155a027c04f04fa 0x27f247ec5cb0316) (w 0x85435b4a9f820a 0x85435d4b258422 0x1b3c47d4b378422 0x16d41968aec9673)))) (q (q (q (w 0x46a59dc6e51672 0xfc0e24b3d819e 0x1d9259fc05b0232 0x2d0612285ab0fae) (w 0x16aa5a1c1f3078a 0xf145a2c76f0fc2 0x17c0e24b4783e6 0x2d2e58388189693)) (q (w 0x2d125a6cb071625 0x2c345924b4f83e6 0x1ad2586c211041e 0x2d4631485230bb2) (w 0x9145a9c6fd0ec5 0x2d5e00c853a96ab 0x1eba5a6cb4d1085 0x2d6e20d8b598ede))) (q (q (w 0x20f448cc65b1231 0x2d6c1e085350a46 0x134c26b843f168e 0x7cc2d54b4787ce) (w 0x211432b8b1c96bb 0x1f5c5ae890d0a46 0x134c20d87b10f1e 0x2cb408d4b5f87ce)) (q (w 0x26645ae80cf02b6 0xaec3c787d70526 0x106c5af87b104e2 0x2c72596c30b07ce) (w 0x33c14b863d04e2 0x148c0ad81c10236 0xf041e285350a76 0xc2c2698b47165a)))))) (q (q (q (q (q (w 0x2cb61c283bc963b 0x2bec22984750972 0xc5c3cb4b47887e 0x2d8600c8b5f86ca) (w 0x2d8e13882bb0525 0x46406780f1168d 0x134c58e80610236 0x255258ec5110a1a)) (q (w 0x6fc1524b4781e2 0x6408d4b658232 0x1bdc3e784e696cf 0x2d340278b1c96d3) (w 0x21dc59d8870963b 0x40439783b49677 0x1d643ad4b4d967e 0xc1c540475985b2))) (q (q (w 0x1b6415d833106b2 0x255446a8a9e96d7 0x2c744214b6d887e 0x9143b683b4963b) (w 0x1a4459281f10b46 0x19c446784d709ba 0xc24573835696df 0x5145898b718652)) (q (w 0x84410782a696e7 0x3dc00e86f896eb 0x14b4297810f0216 0x1c4c31a82a300f2) (w 0x2b943b2876705aa 0x7cc57f824516aa 0x1c0b281c4803b 0xa9c3bd810f01ee)))) (q (q (q (w 0x84410782f915ca 0x19cc242801d03c2 0x7cc2d189d51652 0x6ec10882a080f3) (w 0x2a840f8862d1536 0x10f2296c6970d22 0x1a5400e8aff15ca 0x9145aa87630cea)) (q (w 0x1de200ec5a303e6 0x1a540b282f90df2 0x43c07b862d038a 0x83c57282a70542) (w 0x743bcc1e10422 0x14b40f980790766 0x5240a68b6f16e6 0x37a03cc23304fa))) (q (q (w 0x404000872d05de 0x1dbc3b9871d0e56 0x18408d8119016a 0x14441f3827d16de) (w 0x233c0f88b2509ae 0x14b633886910b46 0x1c762ec85230c69 0x1fd43968b2b04d6)) (q (w 0x2d43b987ab0f46 0x2dbc030811b0232 0x2c940f885a30a5a 0x19c446784d70d22) (w 0x14b628883e7009e 0x1cae2d281f10d2d 0x1ed434885a30835 0x9145aa876b0cea))))) (q (q (q (q (w 0x2a6e28883e70e56 0x106c3d8826f0c69 0x4640e280b50a5e 0xbe2137c27d0236) (w 0x1ddc37b80771576 0x16c20d87b10e26 0x1ecc20d4abb80be 0x3cc0b280f70df2)) (q (w 0x2aec08c81c504de 0x19cc24284890d22 0xf9c13e89d51652 0x268c348426f8a22) (w 0x9ba55dc5a30782 0x1cac54d81e1041e 0x9be03c85111576 0x18d2502ca050835))) (q (q (w 0x1c8c06f4a9b8a5e 0x228432d89548e47 0x2dbe32b89549657 0x12144ea4b2b9656) (w 0xb5459585230c6a 0x3c426986750d2a 0x2cfc3ae8a9a93ab 0xbe406b86f901ee)) (q (w 0x19cc2428b290d22 0x1d6c3e8877509ce 0x27543af86fd03c6 0x46c08c80b504fa) (w 0x2aec1378061046a 0x1e428883e70a5a 0x1e658e872b009e 0x22c459b82d316a9)))) (q (q (q (w 0xecc00e426f919e 0x235c3b587b50836 0x1de200ec72b048a 0x5340a4801d0e56) (w 0x5341378b731576 0x1cac03c850d0a16 0x8cc027827d163a 0x1e60208558803b)) (q (w 0xa62137c5230a6d 0x1552296c2bb134a 0xd92395c3eb07e2 0x17c5b3475d8f2e) (w 0x46405a83168ef3 0x1f460e081650236 0x235e18583091059 0x1e24eac30b16c5))) (q (q (w 0x2d2c4214079807e 0x18c45a18536963b 0x4645b28b750382 0x2d2e1e083649657) (w 0x14ec5b3c3c516b9 0xc5c3f287971696 0xe2c52947e58df2 0x22944508a538aee)) (q (w 0x2dd6291853496e7 0x2d225abc16516ad 0x1f843f586f30fa2 0x2dde18588fa9693) (w 0x2de615d830b1331 0x14b608d80cf0a59 0x12341ef84f50779 0xc2c46e88fb1676))))))) (q (q (q (q (q (q (w 0xd6259dc87510ee 0x1b944384b7b8662 0x128c06f4b7d90ea 0x9143b2871f0ee2) (w 0x46408d820d016a 0x7bc0e081650a5a 0x2d1206fc27d02b6 0x2a1c29b81df079a)) (q (w 0xf1c1e6853a8e3f 0x1f1c06884ae950f 0x2d163d387730df2 0x77c5bfc3210d6d) (w 0x1fd459282450bb2 0x1e8c31487850eda 0x9bc29b8773076a 0x141406f8a87169e))) (q (q (w 0x1c0a06fc4dd08fe 0xec05283cf026a 0x1c0e05a816515ae 0x2d43818a871699) (w 0x18411d81190236 0x140c23f84dd01be 0x2e421e40df8a0a 0xecc25747038902)) (q (w 0x18d429185d9075e 0x1db63e681170e06 0x3c415bc2bb056d 0x1ad418d82d90eda) (w 0x1d8c33c87c50d72 0x7041228b550eca 0xb6659b865f03de 0xac23b6c1f31681)))) (q (q (q (w 0x1f16138865f0576 0x1d9416d80bf0ded 0xd923fac24516aa 0xc843c18b418f1e) (w 0x44408787f503be 0x61c0e2805f00b6 0x18bc35c831b0f8a 0x14dc29d86310c52)) (q (w 0x53416c8a870eda 0xb6659b804f0292 0x1ad43ac83e90e39 0x2d43e687030d72) (w 0x46408d87630cf2 0x7bc0e0824516aa 0x2d2a381cb3704fa 0x17643f7871d8f1e))) (q (q (w 0x18a43bc86b507d2 0x1c0c13785370a76 0x1c0e2878b371686 0x197c29682bb14bd) (w 0x14b6030811901e2 0x24dc35c86290e3d 0x7140c382b90636 0x464078852d02b6)) (q (w 0x143c3818061081a 0x9c406f8b3705b2 0x13c00e8b7d0cbe 0x3dc07986f68e3f) (w 0x91408c87650eb3 0x1e3e0f781c102ca 0x18c43bc8acd16c9 0x2a1c5a785370a76))))) (q (q (q (q (w 0x4d403d47c5967e 0x1c4404780a5079e 0x3cc37b86f30e36 0x1e3c08c811b01ee) (w 0x1f140f781c102ca 0x1414281847f09ba 0x70414e82a6826b 0x7bc12287670376)) (q (w 0x59412287650eb2 0x2d043f7424583de 0x1e4c1b2429d8bb2 0xa741d984af0f8e) (w 0xa940df811716ae 0x43c14f81c4853b 0x18a435c86b5053a 0x9bc29b853b0c62))) (q (q (w 0x5341228a870eda 0x1762122cb0d0292 0x1be435a87f107d2 0x2cfc07986290ef2) (w 0x2cac13785370a76 0xa765868b430f1e 0x1fdc5b38b511219 0x6ec3e88b490f2e)) (q (w 0xa7c49b47118786 0x1c4638881c50f8a 0x103408c80f701e6 0x914287829d00c2) (w 0x9f438f8b0d026a 0x2ba238fc01d009e 0x21d41858ad10636 0x13c13e824505b2)))) (q (q (q (w 0x7428285090e3e 0x37e06f8834848b 0x37e06f8b0d0269 0x4d6287829d0e05) (w 0xa7614b86430d49 0x14b443a82d98616 0x14b6030811b019e 0x402381cb570fc9)) (q (w 0x1c0c5b387e10e4a 0x1264296815b167e 0x18408c811b016a 0x14b407b87108a5b) (w 0x103408c811b016a 0x2cdc287813500c2 0x1c7c00e804f01be 0x1d843f540df848a))) (q (q (w 0x1b94452413596ba 0x1b6445542458d9e 0x2472206c2451146 0x1c0e08a852d819e) (w 0x210c18588dd1089 0x37e00e80df0932 0x1e2388c38b0ac1 0x165c350471f8a46)) (q (w 0x143c1f486b48eb3 0x7c4349476d89ba 0x1a2454d47798b4a 0x1e3e4d186928d13) (w 0x1de23c9c0b50e45 0x37a3bcc5a512ea 0x7600e84991642 0x26c206fc5b50301)))))) (q (q (q (q (q (w 0x7441d47c580b6 0x1f4600b81c4803b 0x1f960b2805f0391 0xa923fac65f16d9) (w 0xfc3c948a3837a 0x1e4e0e381190236 0x1f4a486c65f056d 0x1a9400785b50cfe)) (q (w 0x3b40728afb0d52 0x97c218843f0616 0x2df44038875123a 0x1c0a4d8c90d10e2) (w 0x15c03089b101e2 0xae40c381c68e07 0x263632f898d04e2 0x2d8a4d8c8d71459))) (q (q (w 0x2c1c43a4acd967a 0x28b24d8c9b1103e 0x1c0e381832f134a 0x263419789a51599) (w 0x20d459384990e06 0x13c59389b1025a 0x177c2b44703803a 0x1f4c007498d8cae)) (q (w 0x114c2da867f01ca 0x1aa435288d515f6 0x1b94218825f087e 0x2c0c4148801105a) (w 0x1e4c02b806111ae 0xef23e9c7e504fa 0x26c623c895507fa 0x2b3621f86370cfe)))) (q (q (q (w 0x14d43d386290ed9 0x1a9435382450b2e 0x10fc2288367159a 0x33c08a80f11086) (w 0xc2c4214245923a 0x1bcc3c68365048a 0x128c56587c50df2 0x1f9459387d3093a)) (q (w 0x126400e804f0e06 0x134c23a42459646 0xe3408a850d01e2 0x114c06780e5001e) (w 0x21da381c43f11aa 0x1bdc26b80f316de 0x1f4e07884d30ee2 0x2b82566c15b0a75))) (q (q (w 0x18459481c705ee 0x2b2c37c87b30836 0x144428683e70f8a 0x91438147b39662) (w 0x23e04780a28e07 0x28e438825f100d 0x2812381cb1f0e05 0x139a502cb4b0782)) (q (w 0x139e46786950ce6 0x7841698ae5033d 0x169429182f90dee 0x1f940e18aa10a72) (w 0x2b645b84acb8eee 0x135c153881f15a6 0xb4416987710fa6 0x2b2c0af81bd05f2))))) (q (q (q (q (w 0x18402d87e504fa 0xe2c4c642d18eee 0x21bc35b8b730aee 0x624345852110e2) (w 0x61c10b818b0436 0xbe60e18aa10a72 0x1ecc1928aeb0ee1 0xc96286851107ce)) (q (w 0x8842eb8aeb0edd 0xbe40de8a6b064a 0xb4459882f70eae 0xe0427382e9145a) (w 0x1e643e087cd0116 0x1ebc3c087190e96 0x184502841b0f62 0x14341f387e500b6))) (q (q (w 0x1e4a045c5111576 0x62404742d184fa 0x1c9c3d881010836 0x2ca409986f70e36) (w 0x71c01f80b505a2 0x1f9404581190236 0x144455d850d07ce 0x2dcc57688428117)) (q (w 0xc6c2908523030e 0x2cec1518635054a 0x121c08a840d016e 0x1dc43e984d7090a) (w 0x106c3d884d30dee 0x2adc5b4408f87ce 0xa94150810d01e6 0x14d429d8631037a)))) (q (q (q (w 0x16c04783b1078a 0x1f941f38061140a 0x2de5168835011f 0xc2c3fa808f10e9) (w 0x1ada047c4d3016e 0x18f44aa40b78cf2 0x33c08c80f1052e 0x4ce0e4815b0236)) (q (w 0x25540c7865b113d 0x4cc18587f510ea 0x23c08c81c701e2 0x1444286808b09a6) (w 0x22e122801d009e 0x1342047c4cd1031 0x23ea099c45507b2 0xbe618982d18b6a))) (q (q (w 0x211421f83dd0779 0x52440c84bb0996 0x2ba192c08b0e06 0x3c03283bd0122) (w 0x1f4558829704ea 0x6e44018ad50862 0x206407584bb0996 0x17144cd407d8de2)) (q (w 0x10c412f862306ba 0x165c03e883f1006 0x1aac34386710d22 0x5240a28501163a) (w 0x233c46b407d829a 0xc940a4807d05d2 0x13c12287030116 0x1fa42d4401d803a))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc2ec404f8f46 0x7600e883a80fb 0x158a045c4090755 0x2a02048c5e3035e) (w 0x19641988b6b04aa 0x7441b42458db2 0xc961978358803b 0x1b1a273c5a30d21)) (q (w 0x26a453a45d78c7e 0x1a2e46a827501ca 0x197c1c6810508f1 0x1b641968a808e07) (w 0x9341968a708e4f 0x11423bbc6d904aa 0x148c29c47818c82 0xc240758b628f27))) (q (q (w 0x1f0626483bc8f67 0x278a3e9c26b0545 0x177c3bb85770bbe 0x10fc48c47f58db2) (w 0x107c21383bc91af 0x263634086a29233 0x41a4cdc5b50d45 0x281623b847300a6)) (q (w 0x1432516c4990a19 0x135c3d14a71894a 0x135c3d34a7589ba 0x17743024a8189ba) (w 0x2ade20985109563 0x2b2e12a824d03d5 0x235217cc2f90659 0xdac1d64ad1887e)))) (q (q (q (w 0x2b56339869095a7 0x159c2b0822d0365 0xeac01283a295b3 0x2ba6072845495c3) (w 0x3a54eca9d0525 0x10fc1c6839715d2 0x11c1d2439795a2 0x2c1e4fc800e95db)) (q (w 0x2b4421f8703072e 0x280c0dd8604872f 0xe5c41a4b1d8a6e 0xe340828474872f) (w 0x2c86223800e963f 0x194416483970cd5 0x2ad441d4397803a 0x211441f883d1647))) (q (q (w 0x15ec33486d50dd6 0xe5c32882c90cd6 0x1324465401d803a 0x1b4433243978b66) (w 0x7441b45b38c9a 0x2a7406f8290803b 0x37e31b863d0d46 0x1b4629185c71639)) (q (w 0x17d258ec6e10cd1 0x1cac2874b2787f6 0x2ca602183808e57 0x2acc595c1970549) (w 0x2cde3af875b0dfe 0x2cee1f483e50aa9 0x13cc239472b8e56 0x29c60a48a70967b))))) (q (q (q (q (w 0x2b4057801f0111 0x2262e38602803f 0xe52056c6d31271 0x166430240af87fa) (w 0x2cfe37186a08da7 0x1a825a0c4bf08b1 0x2b2c5484b438b5e 0x2d26519830114f2)) (q (w 0x1dda5a6c53d1245 0x29123bbc6550bbe 0x16c43134a458092 0x24e636a8938969f) (w 0x2d225a8c6cf1371 0x105c2884b498dca 0x295c196835a96bb 0x37e06f8aa696cb))) (q (q (w 0x602539c36f14e5 0x233a5b4c2951352 0x16645284b6b85d2 0x15842ae856296db) (w 0x2dbe29385448abb 0x1162117c22f14b9 0x29f451e4a5d94e6 0x6d253ec1af0bda)) (q (w 0x133446e4b7180a2 0x3ec2324b738622 0x2e0e2e686b49703 0xfd25c2c1ff06b1) (w 0x148c09d43ef87de 0x2e262bd866a970f 0x11425c5c43f08a1 0x88c0da4b8d86da)))) (q (q (q (w 0x189a5c8c2af171f 0x55c5494b93885a 0x145c1aa85189527 0x14725cac4ed083a) (w 0xb1c4834b97885a 0x2e66293864a920f 0x2e6e228802d08a5 0x5245cec0d90229)) (q (w 0x3a41b78458973f 0x2e8e1c385609743 0x1af25d2c6550bd6 0x2c025d3c6550bbe) (w 0x196c38842d785ae 0x2eae27886c29753 0x58c3c945e58bca 0x2ebe32d8478975b))) (q (q (w 0x1aa25d8c20502fd 0x196c4794bb38622 0x2ed618886a491e7 0x1a9a5dbc36d08a9) (w 0xc3c3514bb9899a 0x5b25ddc5bb0cfa 0x10fc5db4bbd8e8a 0x2f062938958977f)) (q (w 0x11e25e1c36d0a95 0x11da5e2c47707fa 0x16342d94bc78ca2 0x2f26266891c8b67) (w 0x11525e5c57b1309 0x114a5e6c45307b2 0x130428d41338266 0x193c2ba8664979f)))))) (q (q (q (q (q (w 0x26162b789848aeb 0x11da5e8c43f08e5 0x16fa5e9c47300a6 0x10fc5e94bd587b6) (w 0x16f40bf4bd78ca2 0x102426985168b7b 0x18ec29e866497b3 0x2bea5edc8c71682)) (q (w 0x5344c74bdd887e 0x2f7e20f83ac931f 0x2f8631b864117a5 0x11625f1c25b0c4d) (w 0x110c2294be586da 0x23ce21f88f297cf 0x17024c6c5af1319 0x1b9c48d4be98412))) (q (q (w 0xfe41fd86c297d7 0x2fbe5e9800e97db 0x11445f8c6410d41 0x15a21e9c3d307ae) (w 0x147a5f9c65b0716 0xf541e94bf5897a 0x2fde24c851087a7 0x14425fcc0cf1295)) (q (w 0xe8a4a9c11b12a6 0x107c2c18bfb86da 0xfe41d24bfd870a 0x2fb65f6862297ff) (w 0x11da600c36d1715 0x19142a14c03888a 0x151c5d88542980b 0xeb2603c6451763)))) (q (q (q (w 0x1b2c3504c09885a 0x199a605c67d0b5e 0x12fc22846678dba 0x12fc36688ca981b) (w 0x30460d482b4981f 0x23ea609c3b909f5 0x1d3c0cf4b85970a 0x112409280cc982b)) (q (w 0x305e03583a4824b 0x2c8260cc8bf0549 0x196c23a84770726 0x89e11385f49643) (w 0x17d60bb82730521 0xac2481c2471205 0x12c1ca4c1b8cba 0x30761d183ad07fe))) (q (q (w 0xed260fc6550ac1 0x1c12610c3cd08fe 0x19542b447058cba 0xc7c3964c238bbe) (w 0xbc0bf4c25863a 0x15142a18201184f 0x156410d81988403 0x10941de4c298aaa)) (q (w 0x22fc1514c2b883a 0x1fb41434c2d81f6 0x195c2228b3c8fdb 0x30be1798694967b) (w 0x30c631f83110d45 0x19ea47cc4bd11f1 0x7dc34b467b890e 0x28c2619c2f3050a))))) (q (q (q (q (w 0x10c2334a318c86 0xe0a61ac0ff054a 0x3b45454c3787ca 0x244e08289129517) (w 0x30e651e80510d89 0x42251fca3f08ad 0xac417381a70192 0xaf41388a8a9877)) (q (w 0x285e0d78a169517 0x119261ec5970a6d 0x18408d48f591ea 0x31063248294987f) (w 0x310e2ef86551371 0x1eaa388c5270e21 0x5bc0ea4c458ee6 0x312636a8910988f))) (q (q (w 0x312e33884db13d9 0x313633884db0d69 0xb24627c6eb11fd 0x1a2e221868a98a3) (w 0x17d616382fd0be9 0x2872629c1470235 0x2d9452b89a5065a 0x295e0858468943b)) (q (w 0x19925b2c36d08ad 0x77262ac64d0daa 0xf5c2a14c5782e2 0x316e07d8c1898b3) (w 0x19aa62ec2770561 0x24ca62fc653058a 0x8242df493385d2 0x190422b4c6187c2)))) (q (q (q (w 0x276606789d898c7 0x147a632c5e714f1 0x136c2864c6787f2 0x31ae1e184ae98d3) (w 0x257a636c42d0a3d 0x31be3b683e50c56 0x16fa50bc65d142d 0x16340434c7183fe)) (q (w 0x10fc53b4c738dd6 0x2fa61f08be898eb 0x2f1a300c60116cd 0x1b3c5dd4b67887e) (w 0x2f1e3658c429777 0x244a2aec64f0ab9 0x1b3c3c549138cbe 0x295615d8a548f17))) (q (q (w 0x139a3fac6550fe9 0x1b6450e44e78786 0xbe636c82f8943b 0x2a4a53ec65d14f9) (w 0x7bc3bc4a938dce 0x13e41dd84fc8ef3 0x159431c856889f3 0xcde19b8a7c89fb)) (q (w 0x24222b2c3c31575 0x5bc5bc456982c6 0x3ac462892494fb 0x31840a14925899a) (w 0x2d403c896a9577 0xa24142821105a6 0x9944b282a50386 0x7c41424c43831e))))))) (q (q (q (q (q (q (w 0x63c1328c430386 0x310c00882889887 0x148c0c781c504ca 0x1e441b24c4382c6) (w 0x5a41444c778f4e 0x64402d81c498f3 0x16d412b862698f7 0x31f63da87e884af)) (q (w 0x306263fc3db0d51 0x10bc28f4c81831e 0x10ec07a8466885f 0xb4c16a82a09907) (w 0x8444d085568543 0x3ec08b49a1842a 0x16d418986a8990b 0x46405a8b608627))) (q (q (w 0x3d42324c878236 0x322e0aa851e9913 0x3236377842d0982 0x13963b887cf09c9) (w 0xa923e7c94d08a5 0x2112136c0fd04da 0x2112647c83709b6 0x323c2864c91919e)) (q (w 0x16644ba8a269927 0x32562cc853a92eb 0x325e401814b1031 0x142a633cc670a35) (w 0x182264cc481090a 0x2e0a64dc20f0436 0x12143d54b838c56 0x11c0258474993b)))) (q (q (q (w 0xf242ce872c993f 0x27da650c5390a6e 0x305a4fbc65b0716 0x137c35a4c1786de) (w 0x22f435b4ca38cee 0x32963d08382917b 0x1432653c64508ad 0x1992654c50f0786)) (q (w 0x13da655c6510dba 0x21c4254cad891a 0x19ac327886e995f 0x174444d4c5f98be) (w 0x1d4c0ce4cb18b9a 0x1dcc3e34cb38dfe 0x13ea635cc6b196b 0x32de23c83fd091a))) (q (q (w 0x2f0643d8bc110f9 0x1882388c5710e21 0x1c1a0fdc20503f6 0x5b265cc0630de6) (w 0x1d3c0cc4b339666 0x193c4504cbb8eb6 0x28045054cbd8c9a 0x32fe0a8835c9417)) (q (w 0xa94660c6310aad 0x65418f89649987 0x197c0818476998b 0xf6463f4447888e) (w 0x31fe0b1828887b3 0x752632cc6516a1 0x2062663c1db0046 0x81c0a14cc9828e))))) (q (q (q (q (w 0x1f0c2554ccb8412 0x5c5994ccd8ede 0xd72599c285050e 0x180a667c20703fe) (w 0x33462e686b507ce 0x1e9a669c2bd1331 0x25ea66ac4d909aa 0x29be1578a6f0342)) (q (w 0xe92608c65d1821 0x335e1b784590042 0xa8a45cc6711171 0xe0a66cc26501f6) (w 0x1b4a66dc7a70f3a 0x63c0e34cdd8b8e 0x33862c1854299bf 0x281a5accb590831))) (q (q (w 0x16843964ce38ca2 0x339e0c7898899cb 0x63c62d4ce981f6 0x33b60698b6099d7) (w 0x25c2677c3791615 0x2dc41594cf1831e 0x1840e34b718562 0x33d635982a699e7)) (q (w 0x147a67bc2ed1295 0xde427e4cf982ae 0x329618b8ca499f7 0x26be15c8379135d) (w 0x33f62a28c270a85 0x18d267fc43b0c69 0x19545a84d018f72 0xb4061800e9a07)))) (q (q (q (w 0x3ec57c89ac805b 0x2be621f8c0c8187 0x341625f843f1735 0x14da683c2710561) (w 0x2a02684c1f503f2 0x3fc50a4d0b8df2 0x1d143ad4a1586fa 0x1c743d84d0d82d6)) (q (w 0x18f4148471d8832 0x34463b087f69a1f 0x172c3964d138bb6 0x345e0b1826e9a2b) (w 0x19c43494d198b32 0x347655c860a9a37 0x1ae268fc49b1425 0x166c3964d2194ea))) (q (q (w 0x34c59b4d238b3a 0x2acc3ad4d2581b6 0x34a6015817e9a4f 0x1eb2695c2e9050d) (w 0x34c4b44d2d862e 0x34c613382849a5f 0x34ce26e85d10d69 0x6460c8837d14d5)) (q (w 0x71a388c65b0e21 0x63437c4d35842e 0xc445dc4d378eb6 0x19cc23f86909a73) (w 0x143c24d8ab89a77 0x3e418b4d3d8a1a 0x17c37c4d3f81ea 0x19d417686929a83)))))) (q (q (q (q (q (w 0x35160f8872c9a87 0x3ec01c80371381 0x35263ab874c9a8f 0x167c34883c30c05) (w 0x35266a4819c8787 0x352e55c859f0c05 0x353637384c71765 0xa9a4e3c0e9138d)) (q (w 0x18a42ab4d4f830e 0x354e2e389ed1aa3 0xed255bc4a1156d 0x65c50a4d5589aa) (w 0x85c10f8556942b 0x16c07c81169aaf 0x356e02181c69ab3 0x18226aec3830072))) (q (q (w 0x119a6afc3f107ce 0x358669f831706fa 0x18d26b1c59f0c15 0xfb451144838906) (w 0x359e27084631acb 0x118a6b4c2170385 0x197415b4d6b986e 0x724107819e9adb)) (q (w 0x16c08b4d6f838a 0x35ce02181c49ae3 0x35d618586e71559 0x35de353866f0d69) (w 0x20e26bcc6750d25 0x78c3bd4d7b82aa 0x87c1904d7d85f6 0x15dc21683a29aff)))) (q (q (q (w 0x305660a875a9b03 0x298e6a98a631279 0xd6a6c1c1b10acd 0x7aa6c2c6a5122a) (w 0xacc6c3c32b065e 0xa742cb8acc9b13 0x443e8429d8d52 0x4400b81c88fa3)) (q (w 0x362e2bb8c22959b 0x36361f283ed0c05 0xed211ac2350eb5 0x57445a4d8f8cee) (w 0x1ae26c8c16304ca 0x181a6c9c67905a6 0x181e11b81c70436 0x18d26cac7a30f7d))) (q (q (w 0xc4440f47bf8f7e 0x196419889b89b2f 0x8f411b875a9b33 0x36761e685ac9b37) (w 0x152a11ac23b0469 0x34c211dc5af0b06 0xc444174d3185da 0x368631686909b3f)) (q (w 0x217c4328c0b10c5 0x19fc1de486590ce 0x35ce01c8d729817 0x119c01f80350389) (w 0xcc45884d739ae6 0xbc41454da38cb2 0xcc43604da582ba 0x171c3df4da78cb2))))) (q (q (q (q (w 0x19f46d346ad8d5a 0x150a3dfc86710b2 0x1b3c3df4da98c7e 0x15b42a147bf90ce) (w 0x3f607e8ae29b57 0xe0a571c5bb02fd 0x149c6d54dad831e 0x19d633a8b009b57)) (q (w 0x283e5508a0f0d2d 0x2c0610d821714fd 0x222a6d7c41d0779 0x283a6d8c6db0db2) (w 0xc1c1964a0f8b32 0x35ee6bd88189b67 0xcb26dac1a11349 0x36de1ad8361049e))) (q (q (w 0xa4c3c582731205 0xfca3c5c30b0532 0x240c1af4db985f2 0x1b3c6dc4dbb865a) (w 0xcac4814db98616 0x2a426dec36106b6 0x36f41808a791206 0x7ac13b8c3a9523)) (q (w 0x30a261dc65914de 0x18b41424dbf80f2 0x1b0a6e1c6951b83 0x16445c94dc58b8a) (w 0x372634786049b8f 0x97612e859103b5 0x36dc17f830d1b75 0x16408c42ff8db6)))) (q (q (q (w 0x334e0bb8cd2861b 0xd64123824f1875 0xffc35e4c3b8662 0x13da6dbc39507fa) (w 0x36ee55589b90802 0xe52537c33514dd 0xe941d680530afe 0x1892278c4f10a2a)) (q (w 0xd626e5c42d0b22 0xca448f4dcd94f2 0x85c0ce4dcf81e2 0x374e060800e9ba3) (w 0x96c2c88c1d1b95 0x375e2e786b69bab 0xa126ecc5210ad5 0x1bbc4be4ddb83ee))) (q (q (w 0x37762e7860492fb 0x2d0c2c285af1b51 0x2c5610b8b149b53 0x377e663818503a9) (w 0x17da6f0c16d0511 0x91c5004de3883e 0xe926decdbd143e 0x1c821b5c42506d6)) (q (w 0x9726f2c21f03f2 0x178c2b1425d80de 0x37a607d81149bcf 0xd5a6f5c5e90c45) (w 0x268c4df4ded82a2 0x37c637c8cd49bdf 0x37726f9c4ff0a2d 0x5bc0f54df5964a)))))))) (q (q (q (q (q (q (q (w 0x37de149829904e6 0x37e62e581950aad 0xef2672c59f19c9 0xc4440e44c5898a) (w 0x37f610d86b69bf7 0x37fe30583e90c09 0x152a6dec1551b79 0x14e2700c5b106d2)) (q (w 0xfdc1ca42818502 0x13f2701c3a9075a 0x18e42a34e058b8a 0x3826506800e9c0f) (w 0x6da705c0370ab1 0x61c15241b78446 0x383611986088447 0x2bfa707c5890cd5))) (q (q (w 0x384e1528e11842e 0x5345ae4e1599b2 0x240c1a38c5c96bb 0x35ae6b5850a868f) (w 0x189a215c42b0a3d 0xb046de4e17884e 0xbfe0aa82fe9b7b 0x25a61be837b12d1)) (q (w 0x381270cc19712d5 0x17469f4e0586f2 0x25fe18d897e9c37 0xb4c70ec1f51af9) (w 0x16d46c383589c3f 0x30ea710c2c104b6 0x279a61dc2c10cfa 0x3642711c0f906fa)))) (q (q (q (w 0x8944934d9182c2 0x1aa42cb87da9c4b 0x11940788a629c4f 0x38a62c3886c94c7) (w 0x1afa5ddcbbb0659 0x209c53c832d0bda 0x38ae33e830f0622 0x19f435f84011555)) (q (w 0x264e0a689929c5b 0x94c3408af5124d 0x94e1ae8aaf0496 0x189a57ac14d187d) (w 0x1d3c6cd4e2f8862 0x37a718cd6f0392 0x38ce37082c90616 0x38d615886fb16e1))) (q (q (w 0x216271bcda50fe5 0x1f6271cc2c90586 0x199271dc28b1266 0x8b42f94e3d8b0e) (w 0x39062da832c9c7f 0x1514187830b184d 0x17843124c278a86 0x150c57185469c87)) (q (w 0x2f1c720861e95c7 0x151a5e3c7770bbe 0x159a1b8c37102fa 0x91c1ac4e4180a2) (w 0xef420f86269c8b 0x150c33f8acb06d2 0x392613b8c1a9c8f 0x391a725c90303b5))))) (q (q (q (q (w 0x16bc521898d0c7e 0x340e2f68d029c8f 0x2374555848d1b75 0x2f1a555c6551776) (w 0x361c60d4bc78aee 0xb1c13881a914fa 0xc3c1968d029c9b 0x1846294d0394f2)) (q (w 0x391e2c18e469c9f 0x20d2728ca7d1b0d 0x6846ef4e5381f6 0x83471b4ddf8582) (w 0x26364c68aca9cab 0x7aa721c41f1c85 0x2443548e578b6a 0x3966352863f0d02))) (q (q (w 0x290a2f0c5e11745 0x16bc31b86390402 0x3812100c5810dba 0x2440f54ba3830e) (w 0x2dba702c63f0d02 0x17cc4dc456d8ada 0x26e62058ada8be7 0x17ca5b7c05b0231)) (q (w 0x17b450b45f39c5a 0x285e2e48d148bdb 0x380268ac15d0509 0xb1c3c54e018b06) (w 0x36e61638db88f17 0x2425cbc6e9172d 0x15dc2f040918cba 0x4d60f981348bc3)))) (q (q (q (w 0x2a424bec15512f9 0x1b3c7154a918582 0xd1e1a983469c57 0x26821a9c6e51c41) (w 0xa6c6e749a1832a 0x30ee3678c3a9b9f 0x3ac2668b350525 0x23fc2df4e21862a)) (q (w 0x19b429e86a5040e 0x1a8431d845107b6 0x1b7c3348637097e 0x373e3558dce9cb7) (w 0x395a333c58d0ccd 0x395e35286a90d02 0x17a43124305860a 0x133c60545e9883e))) (q (q (w 0x161c44c44cf8d4a 0x397e60e861c9cbb 0x31c63518c7106c1 0x398631b86430571) (w 0x398e2e685c71949 0x336a732c1f90c09 0x5bc4cc4cdb831a 0x34442ee49998606)) (q (w 0x399e0b082889a23 0x1432040c3150101 0x23a2734c6f919aa 0x13ac1de464d8c9a) (w 0xae418d86ba91d3 0x159c27e86470b8a 0x257c232837901e2 0x7aa2b3c4db0cba)))))) (q (q (q (q (q (w 0x1a92181c30315fa 0xf945ad4afd8c7e 0x39ae654850f15d6 0x38ea09ac2670269) (w 0x9a41444e3b82c6 0x39be07a81149cdb 0x118a738c0f90229 0x1e7c3d18c370902)) (q (w 0x39ce2cb87d8986f 0x199273ac43b1cc5 0x19fc4914e778dbe 0x39ee22083bc9cf3) (w 0x2564571802b1681 0x2d06293857106da 0x230a3e0c4b90f81 0x15ec4b048c381c6))) (q (q (w 0xb0c58e4e7d8c9e 0x38b61988e2c9cff 0x272e2698da31395 0x23725d9c4cd1765) (w 0x178c3124e819a06 0x2102742ca791d07 0xac5344e879cfa 0x15c41b6895915c6)) (q (w 0x1162571c527099a 0xddc4e28e898056 0xd74125892686ef 0x19f449088ca9d17) (w 0x143426d88ec9243 0x39a2746c54d0d0e 0x17c07a8e698822 0x356408d81150a22)))) (q (q (q (w 0x1a1c4764e8d9d1a 0x3a1472c48ed8a9a 0x20fc401857704be 0x136c28784090cba) (w 0x2ae2476caf511da 0x3a1621c8e59862e 0x143c2058ca508c6 0x3294742895e9d1f)) (q (w 0x3a1626d850f0816 0x3a14748ce811089 0x46c08a805f01ea 0x12642a688ed1ab2) (w 0x29e2476c8311d1a 0x39561748d971caa 0x3a2a476c8ed1069 0x3a3640888290622))) (q (q (w 0xc4474589150d49 0x3a44401881909b6 0x5240a68145011e 0x1f6444a408f91da) (w 0x39a420648ed90c6 0x2456286851109b6 0x2262476cae311d9 0x3a1457188670fb2)) (q (w 0x3a3a476c54d11da 0x143a571c6f919aa 0x136c1da8e6998de 0x103424e84a3062e) (w 0x128c5714e8f9052 0x3a3e7478e85105e 0x23b441f83cd15c5 0x24547478311136e))))) (q (q (q (q (w 0x46c08a805f01ea 0x15343438af51ab2 0x1ad2476c6cf0dca 0x364c31689ab1afe) (w 0x4c3c3828b0512 0xd42058e85186e 0x4542868ca90a1e 0x214c42b8e6f0236)) (q (w 0x1b3c47688471396 0x23c2a6845b0dca 0x364c7184847906a 0x10e455c48ed8516) (w 0x1fca48ac50b1ad6 0x182c3038d9b1b26 0x1f8448a85091b3a 0x1bcc18b86f90f36))) (q (q (w 0xae2303c4db0dee 0x58c303491584c6 0x43c476815d02c2 0x181e26d868701ea) (w 0x11a447a805f1ce9 0x323c303811708ca 0x3564419883f108a 0x153422d86e50d9e)) (q (w 0x23e4188847011e 0xa1c6c381af1229 0x1974174830f14f2 0x165c2fd8d768c0f) (w 0x1dd410f86fc908f 0x364c17d89ab1aee 0xa2c14485970b3a 0x167634381630fb2)))) (q (q (q (w 0x3292476c1611add 0x9a445f846707d6 0x15c44ac49158c66 0x3bc22949ab8a4e) (w 0x249c0d78e609397 0x20e2493c35d0d4a 0x181c4934ae3811e 0x16ec3ec883a924f)) (q (w 0x29e40f58a3b0b2e 0x3c4493832f0656 0x2032493c6e7097e 0xa240b1842f1682) (w 0x45c030805f122a 0x1b9c25f854d124e 0x245641888331ab2 0x46c41880611005))) (q (q (w 0x24540a28157124f 0x38941b0491595c6 0x394c08a4ae386b6 0x395457181451683) (w 0x21ac6ac84bf0dce 0x24544248859059e 0x23e0478e870cc6 0x75466382050309)) (q (w 0x89e11381d6922b 0x752112c22503d5 0xd146c386a3040a 0xb0460882af0c86) (w 0x189a571ca910352 0x26ba1a9c25b06a6 0xc6c2e284fd116e 0x159c31588b30d6a))))))) (q (q (q (q (q (q (w 0x89a2b3c65d09b6 0xa2445d815b07fe 0x6a41318647116e 0x2914036800e844f) (w 0x19743238279044e 0xa2c0b387ec844f 0x3c43038ae28fdb 0x181e5488145022a)) (q (w 0x45a45bc6e71066 0x76c02b82271456 0x181c37286cf068e 0x89e16081a90cba) (w 0x219a1a3cd031875 0x6a4113885d0ace 0x116c2bf8347116e 0x5429c408f811e))) (q (q (w 0x23e0478834844f 0xae21a3c7310241 0x99c143456784ee 0x15ac3238c1a8c0f) (w 0x22cc1bc85c50636 0x1974232846911ea 0x1714514846290bb 0x30a45bc6bb1166)) (q (w 0x3ec45e85c519f6 0x32ca45dc0fb1a9e 0xb4c6a448bd8876 0x252c10b8d4703ea) (w 0x242466c82a5190a 0x23d24d7c0fb04ca 0x2ed40774a299746 0x2e3422c86410886)))) (q (q (q (w 0x28ae1b686e7097e 0x99448488a3135d 0x1534642883301f6 0xc7c45e408f811e) (w 0x3ec6168c1908ca 0x22f625f8e809147 0xa94522c04308d1 0x10dc2324ae381fe)) (q (w 0x1ff60b187fc9747 0x18121b9c3730779 0xe46524cfb878a 0x1a943208928994b) (w 0x42c7424d03899a 0x353e06980db01f2 0x33c40c83111a05 0x3a2a681c08f01b2))) (q (q (w 0x50c66580291b0e 0x1b9c41c40298622 0x36440c4ccb9a06 0x119421b89289ad7) (w 0x136c067854d1a9e 0x332c6b586e5107e 0x2dba665cd03011e 0x10e45ad4b6f81f2)) (q (w 0x264c23288f507da 0x20ca681c4db08d2 0xa46314ccb9996 0x1b9c0aa8d4d0d4a) (w 0x1c8a014c4cd0622 0x29144514c63831a 0x208a451c0fb1832 0x3a4245ec82f117a))))) (q (q (q (q (w 0x364665882f099a 0x13646524a45811e 0x35aa652c46508ce 0x23e522808f16e6) (w 0x29161db83b909ed 0x1582665c08f1065 0x18dc31f856b0396 0x15ae21c84648397)) (q (w 0x4bc4ab4d6f89be 0xc7c0c489649aef 0x3fe07f8b0e9aff 0x2a52587c2e90fb9) (w 0x38ec3ee8d9d819e 0x1f744ec828a9c4b 0x1d8403e49d982c6 0x38c6132895680fb))) (q (q (w 0x2eda716c6591c59 0x16bc1b68583180a 0x395606e8c78980b 0x29146dd84b91245) (w 0x19f432c8da30662 0xa2c1348b609cc3 0x12e422084509ceb 0x3a1e06c8de89d0b)) (q (w 0xa6c747ce53173d 0x3a4e5b988191d23 0x36ec63284b911b9 0x116c19488350cb2) (w 0x2dd274ac6ab0a02 0x13da74bc59706c6 0x1b0c25c869f17da 0x1a7e7498e9489ef)))) (q (q (q (w 0x2fb631d86490561 0x38da74cc62f08c5 0x36408a80d901f2 0x3a760a48de89d37) (w 0x3a4641f8e911d29 0x2dcc748869f1051 0x8340a48e9a9d23 0xba41888a79105e)) (q (w 0x36766ce87da9d2b 0x28fe21b862f147d 0x21944658e9708a1 0x179c63284f70c76) (w 0x218456581eb065a 0x1a1c185830f0602 0x33ac41844f7978e 0x2f1c41e88331b72))) (q (q (w 0x1b0c2e28ac890cb 0x20ec6dc82f91062 0x21942698833107a 0x140427b8a43178e) (w 0x20d217cc67d08b6 0xcb46dd48658cb2 0x12e42da82f910ca 0x116c27b88dd1672)) (q (w 0xb1c1ac42f98a02 0x3ec4c944f784b6 0xb1c0b7829090cb 0x7940f383389673) (w 0xc3c1968c648673 0x319620b880c978f 0x365a675c5b90779 0x16343324db9973a)))))) (q (q (q (q (q (w 0x209c06c8c7e9d2f 0x3a861078b549d3f 0xdca5dac4cd1769 0x36a65a18da90cfe) (w 0x232c49183db08b1 0x14fc7194ea38cfa 0x14fe18582c90cd2 0x83406c8d591c6d)) (q (w 0x3a961b187da9c67 0x3a9e320859708ae 0x19043188c3d167d 0x58c25f8e2512ae) (w 0x28ec75386a4967f 0x38ec0678b3f05d2 0x38cc4124b3f897e 0x3a9e174831114f2))) (q (q (w 0x34a62a48d2908ad 0xc0453c8acb1bd5 0xaec54e81809bd7 0x3aa6185827116f2) (w 0x29dc4dac1451369 0xa72755c4bf18da 0x246c320830b152a 0x20d407d8eaa853b)) (q (w 0xc4c754891b0c82 0x16442f44a95897e 0x395e53c8e569d5b 0x1f8a199c3331755) (w 0x192c13d800d018a 0x9ee330867f0882 0x133e40f8d97099d 0x79412d85911bbd)))) (q (q (q (w 0x1f8e1cb88e88cc3 0x25aa474c74f0fe1 0x9b450a8df904d6 0x148c1378165054a) (w 0x345c7534eaf831e 0x22f44134eb19062 0x20c40b1883a917b 0x3ac445e80d90516)) (q (w 0xba460785970d56 0x22f625f8b7311ca 0x20ca757c0fb1d5d 0x22f625f88e7117a) (w 0x2e324e1c18f1385 0x12fc6078ceb0882 0x302e60589229d63 0x29e44178e3310cd))) (q (q (w 0x1a945da8beb05d2 0x17bc1994e33897e 0x12fc4728a790667 0x13c402381089d67) (w 0x13c632c8a6f139a 0x3ec26189b51d45 0x26d633e84bf1246 0x5a429a8d610eb9)) (q (w 0x20ec318863304d2 0x1d7606c82870516 0x2a4416084f11b45 0x19f449183db1242) (w 0x12fc7408529181e 0x21bc3ae881e89e3 0x2dcc22d8e8109e2 0x23941748c0f0b2e))))) (q (q (q (q (w 0x19f425f8923077e 0x26d42788859136a 0x13c625f88e708b6 0x246c0bb86430521) (w 0x37123aec30b058e 0x3ec06189e70636 0x248620e851691cb 0x39ea4dac0c101dd)) (q (w 0x28ea537cb8d1242 0x190c1858b390b7e 0x145a59cc4bf1246 0xb0c3344425884a) (w 0xb344774c0f8ca6 0x3716266882291df 0x188a73dc6411819 0x18dc73b4ea38bee))) (q (q (w 0x12fc5ed8a769cef 0x1a9429e8e7a97b7 0x303273dc4bf1476 0x12fc1b98ceb17e2) (w 0x1a9473d8e7697e3 0xb045bd4ceb897e 0x2dee32c825b178e 0x11a273bc3130605)) (q (w 0x239607d88e509a6 0x39ee32982c30ccd 0x224a75acccb10a1 0x5244134eb79996) (w 0x3aee25185109d73 0xc5a75ec0d71a7d 0x39c41da8b5b00ba 0x2bac06c811b1cde)))) (q (q (q (w 0x39c626d850f1952 0x14345b084991c4d 0x1a7c4224e279952 0x389c5b08b0e8d3f) (w 0x28fc2328d73016a 0x143424c8e3b019e 0x211205ac1631952 0xbe62fc869f05f2)) (q (w 0x33c51f810b08c9 0x2c4a34fc1631c76 0x2d434f8a3f899a 0x249458940b589b6) (w 0x2d02587c8330d3f 0xc4c14e8ea9019e 0x136c28684991066 0x389e75e8af49683))) (q (q (w 0x20c405a8b0f1681 0x39ac4c340b585f2 0x2c3e07d84db1326 0x2d641c80b51075) (w 0x1cae5ad85230e55 0x34a25a0c5771c85 0x1904187830b06da 0x16bc5a1890f0c7e)) (q (w 0x37ae6f587c09a53 0x1ad42e2898d0c45 0x16bc6f58a430cde 0x1264285840909b6) (w 0xbe617c84db1a52 0x2d0c487863f184d 0xbe405a4a438b5e 0x1ff475340b59072)))))))))) (q (q (q (q (q (q (w 0x20c4419859705d2 0x215c712886685f3 0x27b475a4b439132 0x332c544485390a6) (w 0xba47128ea6984f 0x136c35a8853184e 0x1a84320866f1686 0xbe617482f91196)) (q (w 0x1f1408a80d71689 0xc2c17c485381f6 0x24c00f42f9816a 0x17bc361401f955e) (w 0x24e1878a79065a 0x18c4133820d1941 0x22940b1895714f2 0xef4049889910ce))) (q (q (w 0x136c26c84d505d2 0x3a5443345ef89a6 0xa2c08588be9687 0x29e2650c16312ae) (w 0x7e1878301003e 0x10244318417100a 0x225400f8c648603 0x10241de83011942)) (q (w 0x17bc286850b028a 0x1324418830b05d2 0xbe424c84cd0972 0x367471d401f816a) (w 0xaec74e887685f3 0xa74556882f019e 0x190417c8867124a 0x1aa435288990b2e)))) (q (q (q (w 0xcc4167429d91ba 0x23ec63885bf199e 0x143442281450cfa 0x33543c88b4a859f) (w 0x1f643ed8b570782 0x23ec2cb883b1066 0x1ff2180c45b191e 0x20cc40c8569025e)) (q (w 0x16fc66783291076 0x17be0a288fb0b2e 0xca41328d770ad1 0x219c0a5881704a6) (w 0x5142f78899105e 0x198c16783010a22 0xa7426484cd0932 0x2c4c286414b9062))) (q (q (w 0x3292129c4cd0932 0x3abc22e811901ae 0x20fc40c8e531d3a 0xc6c19480fd0186) (w 0x16542278c1c859f 0x2c4431e8655052e 0x814331845b0d86 0xc0626488fb0b7e)) (q (w 0x102418082cf1075 0x368c26684990a22 0x16fc0f6859709a6 0x133458984c911f6) (w 0x20c414e814b04a6 0xa74129845b191e 0x27b475b414b9062 0x1a9433784db112a))))) (q (q (q (q (w 0x7b417c8c2683db 0x1ad432086a90b2e 0x7b6352866f09b6 0xaec40c8e9d1069) (w 0x115c1028a72853b 0x33c14e42cf85b2 0x7b44928aad059e 0x20c435486a50c82)) (q (w 0x7b605a801f0296 0x3ae42e381491051 0x94c0f642f99996 0x2d400f814b09b6) (w 0x14d40b28b4a803f 0x35744af862f0a6e 0x17fc3d387910f3a 0x136c2878ca915d6))) (q (q (w 0x2d441f414b8da2 0x94e1068e9a83db 0xc0641982e914f2 0x366421c8b811b2d) (w 0x1a1c30285c518d6 0xa140dd8c5a8bdf 0x37ec17485ef04ca 0x11f41de8e2d1b2e)) (q (w 0x1434343830118d6 0x165c287840b1952 0xc0618588cb0b72 0xc06180830b1685) (w 0x180c2e28bbb0d85 0x37406a8e5888fb 0x20d4132894b01fe 0x369c26a82e908fa)))) (q (q (q (w 0x330a06ec4d30cfa 0x1b0c2e28a1908c2 0x37441940ff831e 0x323c46585970616) (w 0x195441340dd88b6 0x37ea23ec3111c56 0x33a46cb45b98616 0x16e433e8da708fa)) (q (w 0xc0426980dd1b3e 0x37600f883103da 0x143426980930779 0x132422d850d191e) (w 0x24e06e84990972 0x20ca06ec3111625 0x37404941ed8616 0x19f451f86a48127))) (q (q (w 0x2eec07f883c81bb 0x134c22d88351556 0x126428684d31b4e 0x24c418867d0d4a) (w 0x24c06e40ff803e 0xc82049c84501fe 0x37649e89ed05ba 0xba418882531031)) (q (w 0x354c58a89ec81ff 0xc061da8253927a 0x20c441980ff14f1 0x42c14340ff8616) (w 0xbe435a88f50c5a 0xc2c18882e909b6 0x1326337875888fb 0x3fc185847d1065)))))) (w 0x298a07fc0b50126 0x23ec9ed0c56 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,1026920227353051177),(15,633901773084929522338835996759),(19,125355601207437),(20,1139534413065068692),(22,108312298430598),(39,33853944789827131569438764),(52,70124486732194071404748933),(60,56631425687559),(62,33854018585804027250196524),(64,42041703709569996394174902972007481489),(65,508967237811044429),(67,140754200363223),(68,572019282331623504),(69,127556637491281),(71,1139537711398051893),(72,8892375605650314944687),(73,633901772937103345080282652759),(81,819752446477123600),(84,74355948497810652570771591),(86,140204444491960),(87,1035950524204638342),(90,9445872508951200071767),(91,69826370846779),(97,47833453936695),(110,96114288641321130665623598),(111,633901773785923822537653264552),(112,846777897163399315),(126,47832917008403),(127,633901772937197943762201616471),(146,8080475631340185878675),(147,102265387180181),(153,9298167939327006572692),(154,307042983687456028572718080046),(157,563012082607079492),(165,172882219992892092958876131523325415653405),(200,463926292795170823),(219,1035927981732978822),(229,9261337508720391168169),(241,220455974060076),(246,16980090932),(253,8892402627796626940069),(256,76473745681695617137934504),(268,30239925592079),(273,91812912316438),(274,105015844151468),(275,454917440850173957),(279,9076874545743393079471),(282,1783457341564592145),(285,1139543212245418148),(290,1148550411030290613),(297,15090008671576409227318),(299,77380587593332631719485585),(302,1085468676608802961),(310,47832447107091),(311,59380540940324),(317,345768926657647279279565553580026075988148),(320,3726683693039764267029),(334,6826110544573505396756),(336,33539064520742),(343,855785096552431766),(347,1107989974220185750),(359,633901773416952924360869740692),(360,9445881522748665594029),(363,441397847553171511),(364,9445872497403442266260),(380,5132043895350147438618098478538785),(383,1148541612387016861),(384,314470925933343370130961825846),(385,9445872497403442348204),(386,9445872508950931685533),(390,17593662578695),(393,9445872508950931742893),(395,224851335888900),(402,9445579743636588200111),(404,12818825270),(406,17114325164),(409,1153061707440578735),(410,140200551833772),(411,9445881510650212442287),(412,139650796011693),(419,1769964135472398363),(425,633901773564580919047032856745),(437,1013422629388877957),(440,1044961022799421573),(441,125908712800453),(443,1044961022799741061),(459,1153061709319905485),(474,224306412503116),(481,563017031214809165),(489,140754468610253),(492,1153060606586691772),(494,140202162667727),(503,38387453479846891496267846),(505,9445818437715709329577),(518,141295700902000),(530,1153045214564942029),(533,9445818456959310471328),(535,1153045214430232721),(542,1751949738842415122),(547,122060220588179),(570,122060220711062),(573,123709488226454),(574,55617339782623201728381015),(577,441403896880578610),(603,9445746396066401747101),(609,1153060607928934560),(610,1013431426824650909),(612,1153060607592718445),(615,633901773564526874751589072924),(626,4649011904371877331020),(627,563017030409265229),(632,633902378470248623925267603543),(635,9445818437715709305001),(636,139653010940118),(638,1071984270166769830),(658,213861857525859),(662,14765711381),(671,1153060609539350696),(686,9187550532977523703905),(690,68726255394893),(691,9076653871010919268502),(692,454893802491289620),(693,51683154124822),(694,1085497268072390820),(698,140754200436967),(718,344402312907281286623813553490683056324628),(729,17114800369),(734,71637304344289428509073540),(747,9408947493957323702462),(752,1108018014988288207),(754,9445881516150522241214),(756,9445818460806728515759),(758,9408884439714383716527),(761,633902378470275652120437309614),(762,125906632220841),(768,1639378441399312433),(771,32989308690452),(806,140204713124072),(816,8892357564860439322793),(819,1139547611433148600),(826,563003834994483255),(829,15053110685878018891834),(834,140204578291884),(836,37782953708079925550268453),(837,101167217836179),(844,572025879736918076),(847,1153060604975259681),(854,1000293939306824141793743487026),(865,1153061708313116862),(866,140200014946454),(872,4685981960860659916841),(873,563012083211083824),(889,213856219611140),(890,53332622934045),(891,216055242866692),(892,218254266122244),(893,1153024871049322663),(894,213858904293420),(895,222652312633348),(896,3318039),(897,118211594346631),(898,9224412492627606724791),(901,3252489),(902,3318025),(903,3350793),(904,130857387729111),(905,3219725),(906,3285261),(907,3318029),(908,3186959),(910,29017208394613598147706884),(911,56631627014151),(912,2250764014361342476316),(913,1918587496001439842308),(914,3186967),(915,1148553161084747948),(916,3252503),(917,2271884921786035894806909462773776),(918,3320765255823988736044),(919,3350807),(920,3219739),(923,3318043),(924,3350811),(926,3318049),(927,3350817),(929,3219749),(930,3252517),(932,3350821),(933,3186983),(935,3252519),(936,3285287),(938,3350823),(939,216057927548972),(941,217707194990636),(942,9445872502353861976233),(943,222105241501740),(944,224854020571180),(948,3285297),(950,572024229395554336),(951,213861052039244),(952,216060075294796),(953,220458121805900),(955,140203907670193),(956,68726255132717),(959,3350845),(960,16846127300),(964,3350847),(965,1148557005348479124),(967,563009333827764284),(969,56631627382820),(970,3318085),(972,3187015),(974,3252551),(975,3318087),(977,222657145061452),(978,1824007332880343058),(979,217709342736460),(980,1787978535861379090),(981,1801489334743490578),(982,1837518131762454546),(985,12282405021),(986,3318097),(988,218259904036963),(989,224307217989731),(990,216060880781411),(991,9335052399378812026932),(992,16980353230),(994,30239321489415),(996,3318109),(998,3187055),(999,120960373399686),(1000,22542538678277),(1001,34088820334614),(1003,3219821),(1004,486444288650321940),(1005,486444289657053225),(1006,454900949786730537),(1007,140202833862860),(1009,77380661434357071029723342),(1010,55528558764037),(1011,3285357),(1014,30527590793274302167826436),(1017,18135842856281025699545094),(1018,140203907670221),(1020,132506520920200),(1021,1085493419378278533),(1023,8560329705973257527462),(1059,626464157735029014700755763281),(1065,20604920421614839721337883504798859293),(1070,571983915489803958286568579094),(1074,436896996302069777),(1105,38387158331941710465400836),(1110,463924093772251215),(1111,6936804533563372576901),(1112,69827377741886),(1113,69825297276990),(1114,21103522817663573781386730943262277636),(1115,609136323133165828765366542398),(1116,572025879736934462),(1117,8560329651539981877303),(1118,77078356079878328294309975),(1119,51682885394454),(1120,86321663099012),(1121,16979828883),(1122,16846127252),(1123,1153060608667254932),(1124,34088551882774),(1126,1148539965200285846),(1127,69827377725500),(1128,6936791021115222950025),(1129,14094073989),(1130,14094344325),(1131,15503966423),(1132,141303955292256),(1133,60480052568134),(1134,140204712886460),(1135,29139205799955),(1136,192970331111500),(1137,1153054010859307228),(1138,9445881440274957778999),(1139,140204712886453),(1140,3006759),(1141,141295700902008),(1142,727939572700690847966047551493),(1143,17181909161),(1144,9076843046387410722982),(1145,15503909014),(1146,572017632124526614),(1147,118210855846020),(1148,15101214925),(1150,508963389318750249),(1151,140754200436920),(1152,1112492474403037332),(1153,12483698857),(1154,14765629588),(1155,9445818436615727816864),(1156,30240126828564),(1157,1139548159443697773),(1158,968378385771700374),(1159,9445872508951536042172),(1160,140754200223928),(1161,7932928714643804070023),(1162,586853704731351957705168593062),(1163,103366442524819),(1164,16175022289),(1165,1153060609606779061),(1166,14765711508),(1167,9408695262688423854230),(1168,1153045214564942031),(1169,77380587633869427754893516),(1170,140754468380829),(1171,92368640671764),(1172,139102315061396),(1173,14832746653),(1174,120959433678995),(1175,13758603411),(1176,7010591510958125162646),(1177,1153060607592603709),(1178,9335137972173671833760),(1179,69825498669118),(1180,17114800312),(1181,140204712927420),(1182,572019281996005438),(1183,1144045712428294318),(1184,9224371956933029240979),(1185,77380587593332631719485609),(1186,7932928714643804045462),(1187,1085468676608802952),(1188,572025878662783005),(1189,32989040254996),(1190,12147925126),(1191,9076816019291618558130),(1192,13758603412),(1193,8560172009060684791828),(1194,135254830145686),(1195,454896551270432809),(1196,127558718603428),(1197,68725651243059),(1198,136905708339381),(1199,572010484829143110),(1200,139104933036264),(1201,33854018585810625662386222),(1202,34088551882790),(1203,5111781310923520660451726948958368),(1204,31133160660864922755940356),(1205,2140029502323630850052),(1206,76171182117838041390874820),(1207,563012082606932016),(1208,454892702644117542),(1209,32989040255012),(1210,563012082606768164),(1211,103912238432364),(1212,828762948898160788),(1213,100617327853740),(1214,1085491217603944605),(1215,1153018272368025661),(1216,8855464076159572877366),(1217,633901471333153050184327495884),(1218,140754200355045),(1219,572010484829044791),(1220,30240126844950),(1221,563017031214399533),(1222,9445872508951535780017),(1223,62128917299217),(1224,633901471333153050184327233708),(1225,53329065590801),(1226,10133700628),(1227,563017029805252677),(1228,76471347316702669704634537),(1229,9445872513900143411373),(1230,7010609525905987731601),(1231,53332488618001),(1232,56628540219439),(1233,67627213692996),(1234,12685058222),(1235,1130506872711053460),(1236,828761849185280148),(1237,15504023716),(1238,47834259308599),(1239,3763527634444456624148),(1240,9076779987195460681878),(1241,9224227824150620070042),(1242,810733704968315012),(1243,10805813264),(1244,2515298598248603998723620597235756),(1245,1121513967375269942),(1246,29139205685253),(1247,563017031214735452),(1248,391851654179504150),(1249,463918595073040425),(1250,1044961022799282309),(1251,125908846616709),(1252,563000534983155732),(1253,8117513247320467193988),(1254,1126035161940942995),(1255,68723033915421),(1256,68723168157725),(1257,563017031214342189),(1258,139100503318676),(1259,8560320698774472663204),(1260,990847447385677865),(1261,1044949475913932933),(1262,14430011540),(1263,59380406312996),(1264,9445872508401713160340),(1265,9445818464106941358256),(1266,60480052420678),(1267,495452589698629654),(1268,9445588750835708592273),(1269,9445881487010712256657),(1270,572024230469492830),(1271,1121523316177813670),(1272,14362534021),(1273,633897844481691030827545395344),(1274,9076811512392852299974),(1275,127008694296791),(1276,118210789040275),(1277,135254360244374),(1278,968374535333134468),(1279,1148555359034204343),(1280,12685000861),(1281,60480052568102),(1282,9076798001593969983634),(1283,136905708314808),(1284,8412562077158187901096),(1285,9445746376822331130013),(1286,9076694401758298259591),(1287,55617266090229096805867612),(1288,1144046262788087982),(1289,38387490413869084560539692),(1290,56630687752199),(1291,34156250045217882449068076),(1293,4685981958109665878057),(1294,1148550408480137376),(1295,9445561728687853011101),(1296,1153045214430601376),(1297,69827377872990),(1298,9445818456958974943392),(1299,563017031214735420),(1300,574473998380395573308752715798),(1301,1139536614907084932),(1302,121502545199136),(1303,136904701681848),(1304,77380513828847945061359776),(1305,9445818436615929258144),(1306,8523251547150365376687),(1307,139104999973052),(1308,9445579743636588069009),(1309,1153060608667295932),(1310,1148519072331612326),(1312,846777897163235461),(1313,77380587593332633129156776),(1314,123160269340877),(1315,572025879736934494),(1316,1022420481855627428),(1317,1022418282630906004),(1318,9445818464106740195504),(1319,1013430327111630998),(1320,69827377856604),(1321,1085494518957662374),(1322,1153054008040399008),(1323,423386198426525717),(1324,9372026932528314458153),(1325,8449437547608159715461),(1326,990886487297138836),(1327,9076626847213997645974),(1328,76473819184913246393303190),(1329,455617247499249268558897274962),(1330,572019282331623472),(1331,9408668240540769550486),(1332,66497856797758229383905413),(1333,56631627399206),(1334,626464157735029014700822872144),(1335,9445764413763916366028),(1336,68725987065885),(1338,1824027674583752780),(1339,139103322128532),(1340,16980091054),(1341,1135011022027219100),(1342,1139511323186798761),(1343,69827377872958),(1344,1783495277937418316),(1345,77380661402821421431185430),(1346,1085491218543353992),(1347,55531578957860),(1348,8855473082259450224692),(1349,100617462030469),(1350,62125158727697),(1351,1153060608666992797),(1352,1153060605110067360),(1353,1139534413132390545),(1354,633901773564562913993902325847),(1355,4612194980714644938793),(1356,98410451886102),(1357,4501496501875354517541),(1358,846777897163571333),(1359,118209782145156),(1360,563009333827960868),(1361,508960090381459488),(1362,1080994217999302821),(1363,633901773785977887723682726069),(1364,31131979875570177766735876),(1366,633901773084911518939671339176),(1367,12483698833),(1368,906210194089666827543604756526),(1369,218256749289476),(1370,4685981958111746252841),(1371,563003284902903825),(1372,1837530776884428881),(1373,594282856124500891624589729940),(1374,69826371133531),(1375,123315119582654135588864081),(1376,1130538760830238870),(1377,175375997321260),(1378,567488191557648428),(1379,17594132267013),(1380,495452590638030889),(1381,16174760113),(1382,26391030702085),(1383,936862535100989575),(1384,14429888645),(1385,1044949476517675141),(1386,68726725247067),(1387,3173083187703512612868),(1388,609136625549358428175966994566),(1389,37480722248671019093557292),(1390,1841994788790935556),(1391,139103053660364),(1392,127557309087877),(1393,423386197420032007),(1394,4161200147),(1395,12416622646),(1396,115461875736723),(1397,572010485097168925),(1398,936857587298787463),(1399,1153061709319618748),(1400,103366375415972),(1401,1080994217999442092),(1402,53329065574417),(1403,1148540514956067020),(1404,139103322169540),(1405,16980263117),(1406,1153060608063275196),(1407,567488191758975020),(1408,69827377356839),(1409,120960708944029),(1410,139102315258013),(1411,968382783817826436),(1412,120960373399685),(1413,572019281996062790),(1414,69822679752751),(1415,314470623480495993147825061917),(1417,10469777441),(1419,7637744768020833730696),(1420,1787959291991605252),(1421,968383331761438748),(1422,139104933036216),(1423,122060220588167),(1424,1040453574142902404),(1425,8412287316893551222825),(1426,69827176046639),(1427,1144046262788169902),(1428,1468220762757849127),(1429,463901001544548359),(1430,119861197504711),(1431,68725651243067),(1432,68725651234845),(1433,247606143699950350403966746630),(1434,14765416596),(1435,255033179546539802133392408580),(1436,633901773527669425848026833065),(1437,56631426162767),(1438,140202431144134),(1439,77380587593328776247156777),(1440,1153054011261837488),(1442,307037240588845604124800106500),(1443,135254830145559),(1444,1139543209225412768),(1445,178126320082948),(1446,5192923331761425261500518847054021),(1447,77380144830940816776732848),(1448,1148557009711120574),(1449,167679415926828),(1450,4132331908230449299472),(1451,486444287844851717),(1452,3542180230654153293840),(1453,4132476041012858945552),(1454,62128917282833),(1455,342311506039324676),(1456,342311506240749574),(1457,103366375415956),(1458,125908847050900),(1459,136904097587350),(1460,68915560935102388437680260),(1461,103912372674652),(1462,572025879736918108),(1463,47831507533831),(1464,609136019573626447386241253544),(1465,17114833053),(1466,59380540940356),(1467,1153061709319864501),(1468,139100503318692),(1469,9445881522748665553065),(1470,1157525168114761782),(1471,96114288681857373186736174),(1473,572019281391935567),(1474,77380661434329030999867565),(1475,563012082741321796),(1476,136905708331192),(1477,14765711556),(1478,15369732306),(1479,1035925232349929606),(1480,569509848836932696514374058118),(1481,9445818463007429894320),(1482,1013430876867518649),(1483,1121528813467713696),(1484,9224480049372071608498),(1485,14765670533),(1486,29139205857302),(1487,53329870954518),(1488,14765236357),(1489,116004785676310),(1490,1148545463832297679),(1491,9445881521099398504670),(1492,1071984270166999255),(1493,9445881514501254799550),(1494,463926291520200745),(1495,1040449725517054102),(1496,70126147164355531113824388),(1497,140754468831389),(1498,140754468946077),(1499,15369650324),(1500,1139548160517439645),(1502,14647165178680061501444),(1503,15369691284),(1504,8560253110688288637014),(1505,129757943210148),(1506,1108003719927685270),(1507,1148557009711145149),(1508,139102650605716),(1509,17181909223),(1510,14094540948),(1511,1153045214564450461),(1512,135254830145734),(1513,1108007568553951367),(1514,1080994217999245484),(1515,136904097587335),(1516,1153045214429700177),(1517,9445872513349582594196),(1518,16980304077),(1519,1085495067438252168),(1520,138003609215111),(1521,9445818463007429755049),(1522,15369732244),(1523,14765162643),(1524,138554573168781),(1525,1139548159779504309),(1526,950363987329343654),(1527,9076798001593969688708),(1528,9445872502354197823694),(1529,1071984270166909094),(1530,1153045213625295008),(1531,121502545084448),(1532,81917643251765),(1533,127558718456006),(1534,132506520838351),(1535,1004416529646256264),(1536,15369732311),(1537,1108007568822427798),(1538,139104396026004),(1539,70126147096801536703266948),(1540,1085495068646211720),(1541,77380587588826833874436300),(1542,139103322128580),(1543,17181909175),(1544,8523224525002509721750),(1545,1144037465621381325),(1546,30829748465705265861550086),(1547,114362498031749),(1548,423386197419933718),(1549,8523251547150365376678),(1550,8818588628804915822788),(1551,9408911461862038323398),(1552,1837528577726980174),(1553,9408924972660920205478),(1554,38386715538020300621275180),(1556,88859848212345678522023942),(1557,15101280465),(1558,51682885484599),(1559,563017029805056045),(1560,1153060608667312285),(1561,563000534513369133),(1562,391858251249369095),(1563,8214628457660128986473914811645958),(1564,9408668240540769599623),(1565,9408979005957958197417),(1566,130298906689572),(1567,22542136016913),(1568,950360688592978068),(1569,463926290647785513),(1570,3320801288470640820242),(1571,70124486754715918436475046),(1572,140204444410040),(1573,4686036006804967399511),(1574,572025879535558743),(1575,16712081592),(1576,16712081589),(1577,15944260919304),(1578,17114800360),(1579,70124486732196270763475077),(1580,8560320698774741164228),(1581,51682885427238),(1582,9076653871010986516646),(1583,9187523484987318648886),(1584,131957302001805),(1585,136189121869855490242397749252),(1587,1153045214430617760),(1588,572010485164728352),(1589,37480131907819716311875612),(1590,1153054010859290784),(1591,4685909891720273322016),(1593,16712081623),(1594,139103322169492),(1595,405366852517666820),(1596,454892702778163205),(1597,56627600588807),(1598,2990417),(1599,454892702778335252),(1600,3800452665381587591190),(1601,5839044627),(1602,47832446959624),(1603,342311506978865158),(1604,51682885648403),(1605,1153045214430625949),(1606,16175079581),(1607,139652338819167),(1608,139646366089276),(1609,1144031959606591520),(1610,563012082606833700),(1611,85771571437601),(1612,53332421533776),(1613,62127776063527),(1614,1801492083522560018),(1615,122060220211335),(1617,69826371084375),(1618,252569087675446006927650267140),(1619,124809335308436),(1620,53332622811168),(1621,1139547611097530583),(1622,1008928926910300366),(1623,9445854489601129496616),(1624,1080990362929848399),(1625,30829305680793252013326340),(1626,191870819483724),(1627,628947897160025248592247275670),(1628,1475820599486753849348),(1629,17531416839961858464342022),(1630,136905774579814),(1631,9445588753034396278929),(1632,60480052158502),(1633,495452587550883862),(1634,572013781216305199),(1635,8560118009301034123397),(1636,10469253137),(1637,139103724535895),(1638,3542193746400837730332),(1639,1153051809486839968),(1640,572024230469533775),(1641,1031427681043259561),(1642,1783478785128718412),(1643,120960239321221),(1644,47832917008437),(1645,252566971723193293342576549927),(1646,4686036006804967432240),(1647,463901001410486280),(1648,1085497267938148548),(1649,136904567349432),(1650,37783101318059662709833774),(1651,463901001746030614),(1652,463918594066391081),(1653,9445872513349582594236),(1654,342311508388257798),(1655,896286152419237989),(1656,3800484172986658979881),(1657,26391030841361),(1658,4685972946511357853718),(1659,562982392705753108),(1660,1153045214430625937),(1661,508967236468842544),(1662,71335183677961894102401192),(1663,549493036447842323),(1664,14647264289761727758386),(1665,314470623480496007443825106966),(1666,139103322169477),(1667,9076653869361651949734),(1668,55531914371117),(1669,38386973868998523199995908),(1670,17531343052985563626119172),(1671,1112492474403037348),(1672,38085258954455229361668140),(1673,38085295888475773427105836),(1674,270245118056177705),(1675,486445391383273513),(1676,4612194981816908029993),(1677,69827377856572),(1678,15053052130285025181744),(1679,2576175538225075449395465706487852),(1680,14942434723934132338750),(1681,34156176249234388490338350),(1682,255033179546553315131432206357),(1683,2140070035821533782020),(1685,103907406004244),(1686,3320801288466613714948),(1687,27203708975707365268570116),(1688,68723436593188),(1689,572024229798355023),(1690,283753167957860360),(1691,143617668984422448746939432964),(1692,139105000063133),(1693,68726725271643),(1694,15053106176229332729888),(1695,224855966539780),(1696,1787951593262489606),(1697,68726724976693),(1698,27203708975711765798461486),(1699,47832446869511),(1700,30829748429675369062522886),(1701,123315045795677840750624845),(1702,139104060448925),(1703,314470925896463391131479236629),(1704,67627347927078),(1705,572019281996005414),(1706,15052980065543490486348),(1707,56631426015279),(1708,47831507435527),(1709,319781964573900807),(1711,62128782958640),(1712,15089900570890291265540),(1713,563012081197621296),(1714,572025878461669447),(1715,572025877991931983),(1716,283753167957860388),(1717,10469416981),(1718,1040435979809628310),(1719,69825095983126),(1720,22541464928263),(1721,391858250309730311),(1722,76472970819353781642633384),(1724,68726724984891),(1725,10805313564),(1726,4575067281746162974748),(1727,571987392802971689),(1728,1085494518890414276),(1729,74357498236005667501957255),(1730,633901772789619496371608346718),(1731,12819292332),(1732,9076626847213796294806),(1733,1148550411634393254),(1734,62129655373895),(1735,1837538475210555468),(1736,314454301432251563378183651334),(1737,69825297096763),(1738,3763586205431351590988),(1741,1783487578738401321),(1744,68726725247027),(1745,140204712902839),(1746,238715522013962260),(1747,1153061709118423223),(1748,77380587593330983257620649),(1749,1085497268072390852),(1750,98530332310453589293457414),(1751,123709689569484),(1752,141304357847136),(1753,140200551882933),(1754,851280947035054247),(1755,633902378359595182179548192902),(1756,76471531779569980063088662),(1757,633902378470275643323539177662),(1758,1153045211947278493),(1759,88859848212345678522023959),(1760,67623992074276),(1761,563000534983155748),(1762,1139533865858891804),(1763,9445818463006959730857),(1764,4612194985664661921840),(1765,9445818464106471358633),(1766,9445872480910969274542),(1767,1148519072331612183),(1768,10847144917140509089798),(1769,83023128215684),(1770,633898146381262183640384176297),(1771,572024230469156911),(1772,9076870067983295496291),(1773,490925348289396781),(1774,572019282331172911),(1775,574473093752453557095543177385),(1776,722987208043732522256977526788),(1777,9372031488361724780718),(1778,33551713168274343802077212),(1779,74357830281905344559308966),(1780,47832447057940),(1782,7010609525906457469073),(1783,4612194984565687418948),(1784,29319956398883712532529156),(1785,633902075205685974649395609806),(1786,572024230469533743),(1787,6936804533563708219540),(1788,508963389318815791),(1790,572024227046481959),(1791,62129655373872),(1792,132506520756388),(1793,8560325195776425787526),(1794,626473529050466816413817823404),(1795,1112516666678870180),(1796,74356280539203979342659716),(1797,463924642386616327),(1798,97314363261008),(1799,1121531562514907305),(1800,567488191758958631),(1801,38083487882363923601915926),(1802,311987186287242951571613777942),(1803,9445818463007429730480),(1804,255033179546521786635035754500),(1805,1842020077893984265),(1806,4575067281746162917404),(1807,4575076290594685100060),(1808,139100570427549),(1809,60480052453383),(1811,123616244115781842282668049),(1812,1121524412534521910),(1814,1153061709319626935),(1815,9445818463007429492881),(1816,454896551404675113),(1817,633902076238838754608335740969),(1818,5192905994554401272992831171346600),(1819,18135842856279375626797062),(1820,136901613240372),(1821,77380587498685011130130452),(1822,140754200477925),(1823,1080995317645164711),(1824,74357498236005667501695111),(1826,9445588753034933297321),(1827,1153060609002873020),(1828,8523251548799699968166),(1829,8560127020898335375496),(1830,1139537711600148649),(1831,22541934690321),(1832,1139515721367593129),(1833,12214525975),(1834,454892702778236933),(1835,1153060609002799278),(1837,139104932864184),(1838,1144051210187161700),(1839,633898146602654646518786162884),(1840,633902378470248623925200863415),(1841,38387564236863727164506116),(1842,508967235126427693),(1843,238718270792957957),(1844,4685909895568966672416),(1846,29139474219027),(1847,47830903455763),(1848,314470623480496005793014087709),(1849,1067408640581115924),(1850,22972136493605244360753158),(1851,9445872508950931742894),(1852,77380587588826833874542796),(1853,139104932995255),(1854,16980582631),(1855,139104933036215),(1856,140204712976604),(1857,77380144830941916288123055),(1858,16980336836),(1859,391843407708028957),(1860,120959433744517),(1861,77380587498733948458238097),(1862,5192923328738372630991675618197520),(1863,819708464334282781),(1864,77380661434286143938682933),(1865,9408978941629748928565),(1867,140754200477937),(1868,54432134520902),(1870,436896996301971476),(1871,69518990471414865811882025),(1872,4132331908230315040784),(1873,5192925804921273132636621099106478),(1874,887268506998317097),(1876,9335079422629535645864),(1877,9445872508951267524630),(1878,9445818447060752785577),(1880,1148557008570163406),(1881,1153061709319774415),(1884,1035913683048079393),(1885,436893149487693853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a457a89b71d19 0x361c5b28e71019e 0x1aa435285bb0c82 0x143c438849918de) (w 0x23c44d8ce90a1a 0x2bd22dcc4db04fa 0x27546378b5b019e 0x21c42878ca915d6)) (q (w 0x249441484db161e 0x3fc41885b910c6 0x7e05a801f0126 0x36141ac8aaf02b1) (w 0x249416780cf053a 0x1ae418d883d1996 0x1904337868113da 0x143424c86a90d4a))) (q (q (w 0x3fc04984db003e 0xa763c086a4803f 0xc6c0a68e8b101d 0x1a9433789ed0d72) (w 0x1e2406e42cf828a 0x85c0c785b99572 0xbe46a9893d1946 0x1264266850b1d72)) (q (w 0xb3e26d8ccb059e 0xb3a2f7c18f1aa5 0x2d441f88310d3e 0x7e00f80ff0126) (w 0x2992049c18f1985 0x20e207fc9ed0992 0x117c47a401f803e 0xb3e2e38b0b14c6)))) (q (q (q (w 0x3740cc87510f09 0x23d41be821701f6 0x171c5858a03127a 0x9c4d38bb88333) (w 0x3ac1aa81431576 0x104475d40279c42 0x117e65a84ae86ab 0x389c5ad44c9950e)) (q (w 0x143c63783b51a06 0x136c0a48aeb1952 0x1d66372801e8d3f 0x39d43ee47818a02) (w 0x323a3c8c16312ae 0x10323fec45b0d9e 0x34fc55c469f8d3e 0x45408d8015093a))) (q (q (w 0x3645d6850d0a1e 0x34fa402c8a10292 0x46c55c88cb80be 0x3642878aeb022a) (w 0x332c34f88050292 0x1cb2402c68704fa 0x181433c8237047a 0x31bc423814b0d6a)) (q (w 0x14342878aeb0932 0x128c285414b9952 0xb3c43048fb8822 0xc2c4298ccb10b2) (w 0x2bac0a58c6f069a 0x21140a4850d0a1e 0x1a7c47d86cf100a 0x16c5a2414b8d0e))))) (q (q (q (q (w 0xb3e69f81150232 0xb3c1a6c05f158d 0x201602f89bc859f 0x2b720a5c14b1075) (w 0x34fc08a811901a2 0x5241aa83b5069a 0x136426a8687081a 0x52e0a5840d89b6)) (q (w 0x202429c37b11b5 0x1b3c422408181d6 0x269e280801f11f7 0x1434285814d16b5) (w 0x13340404a1988be 0x226c65888528103 0x53440880811996 0x9ba429ce69028a))) (q (q (w 0x226c0b18bad0792 0x20440408ccb10c6 0x20a46548145029a 0x140400f88310296) (w 0x4d44b840818f02 0x148c13785530c6a 0x332c431889b02c6 0x87c07d88710f66)) (q (w 0x24dc651895f08ca 0x20450c84390cee 0x52c343882910a6 0x269c280801f1062) (w 0x133401340818f02 0x355c06e40278622 0x209c35d8c430a46 0x2d2a09ac81d05f2)))) (q (q (q (w 0x21842ce87db01b6 0x133418888470da2 0x2c4a09acccb026a 0x1e343c28135004e) (w 0x1dbc3b9850d0a16 0x269c040868708be 0x7c41887810296 0x1bf43e141358a02)) (q (w 0x12bc11b823d0cf2 0x173428586090d6a 0x52c34381350816 0x269c280801f1062) (w 0x353c2ce41358102 0x2a2441384cd0622 0x10e42328ca31996 0x207a17cc67713da))) (q (q (w 0xbe401388271ada 0x27b418d80f101f6 0x10e433b893708ca 0x1e040a589a70102) (w 0xbe6280801f1062 0x119402080f51cc5 0x59429a862f12be 0x142c30184c9078e)) (q (w 0x4d41d784110b36 0x1a1c4d3808105f2 0x140400f88310296 0x29b40c585b88103) (w 0x171c6748d531946 0x2264665885f1126 0x1b3c2668311004e 0x52c0408895104a)))))) (q (q (q (q (q (w 0x140400f88310f02 0x9e280801f0ffa 0x372040c4db1cd1 0x3766a9893d042e) (w 0x4d635a821f0bb1 0xed20a5c62b1166 0x1a7c24e840b059e 0x1034343850d0a1e)) (q (w 0x67c02f81c682cb 0x1d4c3d080fb1a7e 0x27b42ff8c370706 0x119410f8041107e) (w 0x19dc49b8ca308c6 0x23ec7348c6b0872 0x594343850d0a1e 0x140400f88310f02))) (q (q (w 0x596280801f0ffa 0x7c0b287fd1951 0x10841de41658a02 0x328c180419f8852) (w 0xb3e2e385ef115a 0xb3a17cc6450a91 0xb3e26d89ed0c56 0x171c167841114d9)) (q (w 0x1b9441f430189b6 0x20f2206c501003e 0x394c23244af9996 0x3ac3d98457086e) (w 0x20641888301095e 0x10344d3836d1062 0xc060b280270292 0x3ae429385710a85)))) (q (q (q (w 0x142c40d8411059e 0xc0424c84cd0d3a 0x524206836d134e 0x9c0b28501003e) (w 0x7c22d86cf191e 0x2a4530401f8a02 0x2ae2013c2710c6e 0x2a6287850d093a)) (q (w 0x2f8a0b2c5c71945 0x2fdc6d442cf8dca 0xb3c30f840907f6 0x16bc2c286e504b6) (w 0xc066d18834859f 0x2dcc40c43fb991e 0x34c18b440d8292 0x12745a244af81b6))) (q (q (w 0x1434654846907ca 0x104c75d44c98a1e 0x1c2403184c919aa 0x4406886f90dee) (w 0x1e2c5b9881c8827 0x4640678d470826 0x3ec0dc8687022a 0x132600f8e93081a)) (q (w 0x154c0a588e90339 0x6e442288f507da 0x11a40218465003e 0x1e7c3a9458581f6) (w 0x27b40ce83830b3b 0x18ac2c288451706 0x11a423282170086 0x7c0dc8c2d1832))))) (q (q (q (q (w 0x116c64780fb0992 0x3bc5b244c98992 0x395c4a18dde8b0b 0xb3c372825b0b22) (w 0x162c1b683a6859f 0x176615e8e208b73 0x36e22ffc6cf1d21 0x32e234ec8dd1ca6)) (q (w 0x45408c843b01b6 0x24c42f9469f88ca 0x3c419482c10d9e 0x1a7a3c0c6590d56) (w 0x1a743c0846906fa 0x12642ff85f9082e 0x7c0dc850f0a1a 0x16122ffcccb0992))) (q (q (w 0x8bc22089f104f2 0x36ec6568e611262 0x38b45bd8b510be6 0xb043678b730662) (w 0x17fc42c87bf0cb2 0x7c280845b0d56 0x133a2c2cccb0992 0x39c472b825b1d5a)) (q (w 0x21dc4388b7d1cd2 0x133e28684990d0e 0x143424c8409059d 0x161426782cf8a1e) (w 0x133e41f801f0992 0x171c3c18ca30ee1 0x133c205884501ba 0x1614264850f1952)))) (q (q (q (w 0x2164167801e899f 0x11f443142cf8992 0x216443382c1059e 0x132400f8585099e) (w 0x1c8a167cccb107a 0x4401c84130876 0x46408a846508d2 0x26f40b482268827)) (q (w 0x134c2648300899f 0xb3e167845b191e 0xb3c13e8e530825 0xc06343801f0372) (w 0xaf452f899914cd 0x104c07883010cb2 0xb3c13e81b90d0e 0x1bec12e4301803e))) (q (q (w 0x28b418582c71cae 0xc2c483892502b2 0x1404343887116fa 0x97616784c9003e) (w 0xc2c72886e509ed 0x161600f82cf0827 0x148c0138c3d0d4d 0x3940ad8895001e)) (q (w 0x29f47288b7919a6 0x12642c2830b13aa 0x7c54582bd0a1a 0x2a2013c2cf04ba) (w 0xb1c710881f04a6 0xb3c264801f10ee 0x32e2129c301004e 0x11a444c8039044e))))))) (q (q (q (q (q (q (w 0x18bc21d847d0226 0x3a089c41708ca 0x44c07882af034e 0x334c06780e502b6) (w 0xc2c4ea8e5116f2 0x2a2c15e83010372 0x9c287801f059e 0x134c1fd402784a6)) (q (w 0x89e2c589588227 0x116c2648113004d 0x44e2648834804f 0x7c72680271079) (w 0x1034013c113059e 0x5145a4882884a7 0xc4449a883e84bb 0x7c0a282c104ba))) (q (q (w 0x97608980270292 0xb3e188847d105d 0xc0640b83291339 0x97416082cf08fa) (w 0x514264801f04a6 0x44c013814d0292 0xc44160830084a7 0x51426d840d105e)) (q (w 0x974129883c84bb 0x524264801f1996 0x94e0898027029a 0x44c12985d91031) (w 0x7e00f80270292 0x9e73b82491d05 0x44e725832b1c91 0x94e4d581771995)))) (q (q (q (w 0x9764498ce910d9 0x238c2698ba31d55 0x1b9405a8e53097e 0x19fc2f484fe816b) (w 0x39dc48d88e7049a 0xc063718a94859f 0x20ca189c3131d51 0x1b8c418883b167e)) (q (w 0x160c72f43fb8eb2 0xfea206c5af06da 0x103425f80b50626 0x116c3ac86e3085a) (w 0xc4e7598eb0816b 0x62c33c823d1585 0x354c4f680ff01ba 0x62e00f883881bb))) (q (q (w 0x182200fc01f1179 0x3fe2e380ff17b2 0x6fc08b846101b9 0x2c2c55a8a0301fe) (w 0x20c400f88450b8e 0x20fc4f080cf097e 0x1b9c41d80b50316 0x12c1d1401f8316)) (q (w 0x17bc06e40ff875a 0x180c204851709a6 0x20fc1898e330b8e 0x2e3432086a10b2e) (w 0x62c00f86e7097e 0x7e41e80b51062 0xa7205ac4150c05 0x37659c830b06ce))))) (q (q (q (q (w 0x7a46ef827b09fd 0x198c22d8e570fc6 0x7c12d84bf0a52 0x372c4a182cf0802) (w 0x96c2c8842d11c6 0x12fc372801f08b6 0x319c60541e98316 0x13c4422427b8986)) (q (w 0x118458542cf8dce 0x6e441f81150332 0x1b9c25f80dc8333 0x5140cc82ce81bb) (w 0x278406784bf04f6 0x7c0c5883b0dce 0x7bc532419983d2 0x3e41be846883d3))) (q (q (w 0xb3e21d8c8884f7 0x89a189c6e70eb9 0x28ac0bc8b8d0c8a 0x6640c584bf0626) (w 0x7441d6401f803e 0x7e00f883c8333 0x7a0e8c32b1365 0x2a9414b42279996)) (q (w 0xf6422b43138d4e 0x1aa410286410b7e 0x1b9c18582d917d6 0xc0411342d9897e) (w 0x19fc61543018316 0x12fc3738beb0a3e 0xb640678de9028a 0x2b9c6ba42d98316)))) (q (q (q (w 0x89c18082d9097e 0x10b401342d98316 0x7c06e857f0dc6 0xb64113818b097e) (w 0xaf432e8d06804f 0x150414b40dd8352 0x30ac1c783a285b3 0x297474280e5001e)) (q (w 0x89c0be818b097e 0x15c42a182530b76 0x9c29389ab06da 0x345c44c401f803e) (w 0x52428740279142 0x2ee41ed83128317 0x2c1422c86410c92 0x89e26680eb062a))) (q (q (w 0x94e33c831d0d71 0x24e2180c4991801 0x3b452d43138586 0x109c2fb81fa87f7) (w 0x34da206c1e5076e 0xf9c74c44c38312 0x130c58c44c99676 0x13c613280d301b6)) (q (w 0x6ca2c2c1951405 0x6ce2b1856100aa 0x29dc24b82e5024d 0x1a9425a867f0882) (w 0x49e25a851b0cfe 0x12d637382e589d2 0x20da2ddc4eb1b4d 0x303c42044b5896a)))))) (q (q (q (q (q (w 0x12d42ecc01f0dce 0x104c3308e56896b 0xa722f9c4bf0dce 0x2de41858a3b0a82) (w 0x335a2a0c4bf0dce 0x28ac20e85ff87fa 0xedc25f86e714de 0x12d4373854117e2)) (q (w 0x198600f88408a83 0x1bec1588637146d 0x361c1ac898d04c2 0x9c418586e702f6) (w 0x1a7615d8a9316f2 0xaec34e84bf1ae9 0x1a7e1c284728d3b 0x10fc68280ef14ed))) (q (q (w 0x1c0c5968b068d43 0x12d421f8d0517ba 0x36401488208dc7 0x212c43d8e3b019e) (w 0x1b9c25f86e310b6 0x2482014c5d90d3a 0x111c5f7469d89da 0x10fc6828bf109da)) (q (w 0x1b9c25a88370cbe 0x2e72014c5d90052 0x29e449886e381e2 0x1b8c6084759867a) (w 0xc6c35b85c710fa 0x19bc340890306b2 0x30ec35288850c86 0x36f441084bf0582)))) (q (q (q (w 0x21fc3738a91028a 0x17642a080290be6 0x2084160885b0eb2 0x1b9c54881451b7a) (w 0xc0a2ecc5d90052 0xc2c53e8e511c8a 0xa416086e70bb2 0xf6459c45d9897e)) (q (w 0x17ce373830b0826 0x13b419e83d90779 0x9e408184470566 0x17cc6de8a910d42) (w 0x15042ec865f15f2 0xa416084b50dce 0xcf44988a788053 0x13b434f433d8582))) (q (q (w 0x150655481c6896b 0x2c7c2238ae1001d 0x1766276841d070a 0xb941de84bf0d39) (w 0x18dc56045f38dce 0x17ce5ee85f28d3b 0x2bfa34fc009020d 0x173435d46a185ee)) (q (w 0xe4460f46e389ba 0x166459947598bd6 0x4408a475d8b42 0x2adc1da40118232) (w 0x1e161798d148f03 0xed23c5c6491799 0xe42ac47a18936 0x1efe38f8119006e))))) (q (q (q (q (w 0x18f631e864908e5 0x1f6e3b087eb0b59 0x151a041c4110105 0x9dc56547e38ade) (w 0x20465b8835f0ffb 0xd6a40eca170c05 0x303a423c1551402 0x26946fb48538dd6)) (q (w 0x13d457b4859858e 0x21862c08bb090bf 0x57c13781f30385 0x15b62d7856c90c7) (w 0x138a433c3cd1999 0x126434b48b391c2 0x14ce1b1853308b2 0xbea45ec3eb0e59))) (q (q (w 0x12f4510477f8efe 0x238617a8a9691bb 0xf62474cb530481 0x2da47dc6e10622) (w 0x2ca42aa4907863a 0x126c56a49258aae 0x18b434682869263 0x5a44ef8c788d1b)) (q (w 0x24f63298e7e926b 0x2f424a1c6ed11dd 0x1304581495f89da 0x1f263e484aa9333) (w 0x2e324cec037022d 0x167c34849a78966 0x277e02d8d409367 0x2b62501c79d1249)))) (q (q (q (w 0x161c4b64a198af6 0x105c11f860a9443 0x28de2cc87d89457 0x274c17981671b81) (w 0x28663278a18947f 0x296e17a80d91391 0xbbc17b8df50e59 0x2f4a52ec4a7093e)) (q (w 0x13a45e94a5f89da 0x298e315846694c3 0x25b2366c6cd024d 0xbdc3494a6798b2) (w 0x33e2536c76119ca 0x30e2537c6ef0866 0x289a539c2710576 0x19c45288cd114ba))) (q (q (w 0x34c37b4a278b32 0x3f466c872294bb 0x29de4ad895681fb 0x199253ecbdb13c1) (w 0x18ec32083db169a 0xf6e2298459118e 0x1442463c64f1711 0x1bb46074a898942)) (q (w 0x36417a828a9517 0x2a560178e889527 0x2c5a552c36d180d 0x92c500415182a2) (w 0x28065528bb68497 0xbe017802b08a9 0x25ec6c44aa5887e 0x12341fe837292f7)))))))) (q (q (q (q (q (q (q (w 0x196c21f8b2108f2 0x158420084729557 0x390456c4aaf8cb6 0xbe01781829577) (w 0x60e32d839113e9 0x23e24fac4b30779 0x86c6894ac1887e 0x2b1e291855911b6)) (q (w 0x1ffa215c4bd0855 0x35542864ad58a4e 0x2b762218ae895b3 0x34c06d82ed0985) (w 0xa9448489730f0a 0x1941d344c384ca 0x168434b4ae7871e 0x384c1514ae985ee))) (q (q (w 0x2c162748c0295ef 0x114a3f1c5270fc5 0x130428c4b078976 0x110c07284529617) (w 0x2c462c68caa961f 0x7be0f881ef0515 0x2c4e01580c5001d 0x134258ac5b71c2d)) (q (w 0x2fea58bc3b70776 0xfe421a4b198b0e 0x8cc4bb8360886b 0x25de338859919ba) (w 0x18e447c836d1441 0x27cc35f4a218c76 0x2c7e25e83bc93e7 0x1dc4540867713d9)))) (q (q (q (w 0x3ba590c79b0f3a 0x1bb471e4b298012 0x9342fb4b398ca2 0x9640344b3f8c3a) (w 0x1ff63fe835880d3 0x15d25a1c23f19e5 0x2cfc31345758dd6 0x24965908924967f)) (q (w 0x28e25a2c4db1161 0x2d3a125ca1f0496 0xcac2b34a1f884e 0x29e44c645678cbe) (w 0x124c325498d849a 0x30406284771473 0x2aac065864a818b 0x3142298455091e))) (q (q (w 0x32e293865b087e 0x2e9a555c5b11b55 0x19445e84b4b8db2 0x27721fbc3f7169b) (w 0x1e45954b4f819e 0x1b9453c8e4680f3 0x2636372898c9657 0x2f741b68b2d0745)) (q (w 0x2d4e3e08c0096a3 0x1ae25bcc3b71825 0x97c65f49a39346 0x4d609a86b896f7) (w 0x288a1cbc6cb072d 0x233c16986911bca 0x3112365c6711162 0x1c9a05cc4850172))))) (q (q (q (q (w 0x2f1c1684b7d8cae 0xb46372865716fa 0xad25bec393175d 0x2e0632f82790206) (w 0x16e25c4c6e51cad 0x24b22dcc0670712 0x3a4460492d86da 0x2f5c6e98b669747)) (q (w 0x2e9e0fa853a96cf 0x1ada5d7c1490d95 0x2ebc2864bb19aae 0x87c6c98320975f) (w 0x1e1c33886b91446 0x1bbc2154bb98f46 0x2ca60068b288857 0xb6228802d092d))) (q (q (w 0x10fc5cd8b671239 0xdbc54f88f29777 0x297606d8a5c978f 0x1a5c31480790eb9) (w 0x9944a580d50d2a 0xf9426440d585ea 0xb840fe822487cb 0x36c0098908844b)) (q (w 0x36441042e1937a 0xd923aec85b0993 0x18bc6df485b802a 0x10ba5e8c46908c6) (w 0x12b20a9c1530982 0x360a217c4b10762 0x253a256c65d071e 0x39414b44498892)))) (q (q (q (w 0x5f44e2800e8963 0x5ec578494f801e 0x150a5ebcd87134a 0x12ec5944bd986e6) (w 0x2f8e220845508a2 0xdcc5ec85bd0fc5 0x37422dec56f0a4e 0x314a2cec3830b3a)) (q (w 0x2dbc37c4bd981b2 0x10c07e4beb869a 0x30c6f482a70022 0x87c5114bef81f6) (w 0x1b3c7164bf79162 0xcce36d833297f7 0x1092366c4eb0d99 0x1b7c5ed4425897a))) (q (q (w 0x302e36f8cea97b7 0x29822ddc6830b75 0x160c50f4445888a 0x298636f8a7c943f) (w 0x391a53ec32f17ad 0xe445574bd78dca 0xfde1fc83f68723 0x38122cec0430b39)) (q (w 0x7946ef4aaf8c6e 0x290e3728a429823 0xd4a609c0d31cd9 0x240c62343538dca) (w 0x6a406e832b1b0e 0x96c16081d481bb 0x2aae1b48aaa983f 0x3172092c2790249)))))) (q (q (q (q (q (w 0x108c2034335866a 0x309e6ca86348847 0x1fdc1da84df0269 0x7dc4b94c2d9b1e) (w 0x294261bc2f31a36 0x19c46728a6d0956 0x1f0e3b787c3076a 0x29b615d8d870561)) (q (w 0xb5616a82d30545 0x196c293857111e1 0x2f9e0718be691e3 0x26b423284d90b39) (w 0x19fc5da4c3981f6 0x131c63383bd1877 0x21f400f889d0dbe 0x14540938dae987b))) (q (q (w 0x227436f83d3187a 0x1b7c645887d003e 0x21f400f889d098e 0x49c1ec8af8824f) (w 0x55463343d98622 0x131c17283d9077a 0x3592093c6e7024e 0x4c446742e587d6)) (q (w 0xf9c511412f825e 0x87c2ad413187d2 0xb2433443d9842e 0x13045d043e99066) (w 0x19a61b18bac8a2b 0x7524d3c441134d 0xb1c0bb85f51206 0x2be62a988f48beb)))) (q (q (q (w 0x315a33dc2dd0cf5 0x5e40ee4c3d80da 0x1bee53d86fa9887 0x311e07d84db1901) (w 0x7f44f98a3104c1 0x7f6198835f06b6 0x19aa130c161062d 0x335405442bf857e)) (q (w 0xd6e39186f9062e 0x2e124a2c2711289 0x6a4089430f861e 0x454465811a8227) (w 0xed455c8a889197 0x27ce69e84d909aa 0x82610483e10b85 0xf862d28d091a35))) (q (q (w 0x216a518c4db17ed 0x2d8464388cb0f2e 0xd8c64a4a8996de 0x16644988ab8970b) (w 0xdd61ba845898a7 0x2b4a117c22f16e1 0x844ee4ad380da 0x301c011895898af)) (q (w 0x27340074c598c8a 0x7ac3428704939b 0x142c1e286908d0b 0x110c5b247058942) (w 0x310e0368c4296cb 0x1b6c17f824b03f9 0x92e26c850a83fb 0x23a217fc6ef11c5))))) (q (q (q (q (w 0x23a6301860903e6 0x317607d8cf518b5 0xc2c4c68a091595 0x243c556498d84b6) (w 0x28264d28832921f 0x265a556c42d1ba9 0x7c4214997878e 0x14dc1e48a8898cb)) (q (w 0x297c1de4a898a72 0x1f443914a5f888a 0x6600c8c768e47 0x1f4632a86830d81) (w 0xb7435887610cf5 0x1cb46eb804e8cf7 0x31ae45886b707e2 0xdd2637cbc70751))) (q (q (w 0x26341b04375897a 0x154c4c3498d8616 0x20cc628883e8aa7 0x32060308b5498e3) (w 0x321e5d08be7001d 0x1152469c0e911a5 0x1bac4774c898cd2 0x228467488569917)) (q (w 0x218264ac877110a 0xdb45db89590056 0x2f2c12e48618b1a 0x3a5c31c863b10c2) (w 0x322212ec27d0dd6 0x136c45f8c7f019e 0x201c0518e2e9913 0x9bc5448597029a)))) (q (q (q (w 0x322407a81630a46 0x325412e863b19d2 0x1bac5e58c551d2e 0x322c62782c30b1a) (w 0x2f2c41e8c71107e 0x322c418883f0dd6 0x25fc71840a3907e 0x63c67889650466)) (q (w 0x21ec42589bb10fa 0x18e431d88610146 0x1bac13e8bcb1d2e 0x31c441f8c4f1916) (w 0x35fc1508c808147 0x33c471881c503e6 0x7ce0c781631a2e 0x1bac2c680870145))) (q (q (w 0x194443e40a3907e 0x21824bfcbcb0cca 0x260a430c6390c76 0x10041fe84bf1632) (w 0x147c2468bf5077a 0x21ac544c42d172e 0x28c429858d0dd6 0x1bac5444853907e)) (q (w 0x339c4264a898b1a 0x2f2c4444b1981f6 0x1bac63988791632 0x322c4298a891633) (w 0x28e638883f0146 0x214e1328d171d3d 0x58c429826f10dd 0x97443d48539cf6))))))) (q (q (q (q (q (q (w 0x39ec5888bcb10a6 0x1bac74b8637176a 0x2124743881a90a7 0x2ed42cb8853195e) (w 0x3a5c1a586370d46 0x1634375814511fe 0xd2c33348539cf6 0x9f4429820117ae)) (q (w 0x21843758e968403 0x2a4c40f466784fa 0x21aa429c16302aa 0x322441e48619632) (w 0x23fc1618bcb04ba 0x20c43758e970c76 0x207c0f9882684bb 0x972544c8251036))) (q (q (w 0x1bac47f82c31ca6 0x21ec0f9897e84bb 0x218412e88691096 0x325417a8a8902aa) (w 0xb0c0438bcb18aa 0x9762c686eb11fe 0x225c44f81f310e9 0x38c441d485590aa)) (q (w 0x394c644425d84ba 0x21bc4dd885310c2 0x325431d825d10da 0x21c5e58e9718aa) (w 0x163437588ff0586 0xb0c64a88551062 0x23fc5e58c55010e 0x1bac05182010cce)))) (q (q (q (w 0x378c30f40a38b1a 0x23bc05142018c4e 0x314441940a38dd6 0x712051c83f0146) (w 0x3dc6c88909021a 0x2594673831d01e6 0x2684110410d831e 0xc7c10c85d3032a)) (q (w 0x16361708ab284bb 0x23da333cb0d0441 0x214e34184f31282 0x1e1c06d8cf7064d) (w 0xdec38287a312d2 0xb3c234862b0872 0xa940ca8cd908ca 0x2cba3c3c26501f6))) (q (q (w 0x30cc57f485585da 0x351c08c85050d2a 0x36c3158cb315c6 0x85c4d78c3901a6) (w 0x336413280fb054a 0x130e0b184c290c3 0x3872477c155179d 0xa9415182d5042e)) (q (w 0x23fe24c8a768547 0x12643478ea508b1 0xa9410b8e189283 0x24124bfc2651192) (w 0xe241d14905897a 0x26860688df08713 0x17d24ddc0cf177d 0x1a40ac45f59b6a))))) (q (q (q (q (w 0x256a034c175115e 0x256e4e782f5094a 0x33fa544c2bb1065 0x1241d24ae384d2) (w 0x14c1d24b1180aa 0x14e58882af008e 0x310c5698c3d0b85 0xb0412d85911726)) (q (w 0x2b4e21686ef0052 0x243415786fb12f5 0x2dc237dcd870cbe 0xb8e53d831905c6) (w 0xdd218cc7fd1c69 0x11bc1de836b0042 0x25f437d84ed09d2 0x170a1b5c0290dde))) (q (q (w 0x9c4171437587be 0x2e4c3118577045e 0x10b43778029069e 0x15dc1c58ae08df7) (w 0x17642fb86248ffb 0x24fc4af45d9885a 0x13b4203493f8bee 0x12cc28b4407870a)) (q (w 0x16dc20383bd09d2 0xcbc04a893f0c46 0x55c1a28d870662 0x197c0048a330632) (w 0x2b4c21687fd0dde 0x25ee49f86228a2f 0x361c197833b040e 0xcee32f842d0dde)))) (q (q (q (w 0x2046126834f1021 0x188c37d81e5127d 0x1bbc1af865f085a 0xdd41b588e28df7) (w 0xdae01486ef040e 0x1bbc19d88110df5 0x8ba37dc97d0cbe 0x13bc4ff86c30c86)) (q (w 0x25e2117c65f0662 0xb8c0be87fb0042 0xc6437d820706d6 0x8bc4be865f0052) (w 0x1bbc569842d0ffa 0x5f419d851682fb 0x1ff456986ef045e 0xf7c311417d885a))) (q (q (w 0x2c1428f85f7077a 0xcbc19f834108f6 0x1ff432f86ef0556 0x101c4fa422f885a) (w 0xf7c6678157012a 0x256004802906ea 0x2e6a171c2f51a35 0x16dc0f5856708d6)) (q (w 0x238c5ca84e9077a 0x8bc377860d012a 0x2b4c00481b502fa 0x25ec21687fd0b06) (w 0x1ff432f86ef0bb2 0x131428f4095885a 0x1bbc0aa84b7144a 0x144c21289f48677)))))) (q (q (q (q (q (w 0x3643ec433f8dde 0xdae41788571132 0x238c2748ac10779 0xcec53d835d067e) (w 0xaec0148095085a 0x2560be822f0dde 0x2c7a117c38512bd 0xd4428e851f09d2)) (q (w 0x10b4117817d012a 0xef204ac6ef0cbe 0x25427785bb084a 0x256377865f045e) (w 0xe520bec2551629 0x12f466b84ff0fea 0x1bbc1db83b9084a 0x8be04a8009085a))) (q (q (w 0xcc42dd85e50779 0x15dc60442558dde 0x335c22c83950042 0x2421683bd0966) (w 0xe1c6c0433b86de 0xd141a88b90867f 0xdac5288842868b 0x81401880ed1066)) (q (w 0xe742cb82090b86 0xd143128623149a 0x1474471849913e2 0x10b437780af07fe) (w 0xa428a82550012 0xdbc19d833f15a6 0x20cc15d8a408063 0x210c46782e905ea)))) (q (q (q (w 0x12640148819108a 0xdbc0188cd7074a 0xc612a842d0a2a 0xcee28e848d0a3d) (w 0x20fc04a822f0061 0x25617a8c908063 0x206404a8a551065 0x323401488430dde)) (q (w 0x2563778c6d0932 0x8be15d827116d1 0x8bc41980d91af5 0x16442c18927019e) (w 0x11c157433f828a 0x3c6c387f90092 0x9c434589a9045e 0x364493422f8576))) (q (q (w 0x249a117c22f1066 0x5146bd822f019e 0x332117c50102ae 0x4ac1ac8279055a) (w 0x79c103800f122a 0x113c2e1806710b2 0x238c1b6844b0756 0x2d042008c1d07fe)) (q (w 0x96c6e58dc70bd2 0x140419f822f0582 0x323421686ef0052 0x95404a8157077a) (w 0x17dc0d48c1e812b 0x371c2e181e5040a 0xa412d85911b96 0x2bc44e540cd8dde))))) (q (q (q (q (w 0x4ae1d58071001a 0x4ac1c7855f1399 0x32342e18205040e 0x197447184930882) (w 0x269c06680291306 0x1bbc2598a6f0776 0x74456540cd885a 0x9540668b93069e)) (q (w 0x1254249842d0676 0x33637784b311c6 0x17dc59f81e50b85 0x1bbc0148983019a) (w 0x269c1dd8255085a 0x12cc19d8a6f067e 0x10b43778501012a 0x2cb204ac031107e))) (q (q (w 0x197c08189f9160a 0x111423d83bc819b 0x3a095c65f020a 0xc404a812b019a) (w 0x2b2c2db8ea2812b 0xedc1958d87065e 0x13fc53981088257 0x109448280c1136a)) (q (w 0xee41db86ef191a 0x3bc22188f883cf 0x109448284ff0d8a 0xee456081e7191a) (w 0x1bbc0188095076e 0x165c1714031907e 0x79e3d98832812b 0xaec209830b121d)))) (q (q (q (w 0xb041f9422f8dca 0xab60fb828a84ab 0x334a19fc2f31a36 0x280c54043458bea) (w 0x139c17b82ef1426 0x21ec2918511119e 0x135c26d867110fa 0x1a41ab435189ba)) (q (w 0x244c4868103001e 0x1ada034c2bb04e2 0xbdc177831b1426 0x1444467806909ce) (w 0xd445b5883d1076 0x96c2c880dd068a 0x135c0a486710576 0x106c63e85a880d3))) (q (q (w 0x144457a80dd878a 0xbdc5b180cf14a2 0x7434a852b05d2 0x136c26e80691062) (w 0xc441f81490dea 0x200a034c6711066 0x14440a2835704be 0x294457a81f901ba)) (q (w 0xba45b180cf14fa 0x20c400e86950a56 0x136c33882bb107e 0x111c007425f89ba) (w 0x20644898309115e 0x134c13882bb191e 0x1a436586ab04be 0x1ecc40c40699066))))))))) (q (q (q (q (q (q (q (q (w 0x210c4198069094a 0x2e3a034c0311072 0x97e1ac84f70eee 0x2ac522806b13f9) (w 0x188c2c182090b86 0x8260ac84310c4a 0x26941a785e70456 0x28f412f8309060e)) (q (w 0x287412286c514e6 0xaec44883311b62 0x824362434584e2 0xaec36c8a1d048a) (w 0xbf456583070612 0x2694116822b035a 0x1dc42d38756835b 0x15641f685db0fde))) (q (q (w 0x2cc431486730aae 0x228425286970d2a 0x28d40d688ab105e 0x61c4d28d87041a) (w 0xba41a282710576 0x21120d6c3070612 0x9c415d81ad147a 0x29cc12f8a3c835b)) (q (w 0x6b442283310db2 0xaec018883f00d2 0x4aa034c83304e2 0xcc42138b150aee) (w 0x6b6032800e8257 0x5647048431074a 0x50422780df122e 0x26341178a9d17ae)))) (q (q (q (w 0x1b94209830b13aa 0x20cc15d827100d2 0x562034c031107e 0x1d7408a407f80fe) (w 0xad45c080f101bf 0x190c31b81b5001e 0x3c408280de8283 0x2554649887881bf)) (q (w 0x17dc200814101be 0x1fc04284310c46 0xcbc2bb802f0416 0xcac5658d870256) (w 0xbe0a286410c6e 0x189c03fc43102b1 0xcbc5958b49005e 0x1a8c24c832b1596))) (q (q (w 0x16d435484cd003e 0x20da017c6e51b0e 0x7c01782ab1362 0x18dc1958acb0256) (w 0x16d4351867f0c82 0x9f401886e51b0e 0x562017c83f00d2 0x6a41cd87ff1862)) (q (w 0xd4c10084310226 0xbc16085911522 0xc46c38acb0b6a 0xcbc195883f0dca) (w 0x3a017c32f14f2 0x2b2c31140858042 0x192c20086810d36 0x2f141c282a908e6))))) (q (q (q (q (w 0x10fc5c487c1083e 0x197c18c865f0dca 0xbc12a8bd70a52 0x117a06fc83f0dca) (w 0x7c43e41139952 0x50600f88368257 0x502100c01f10f1 0xf2467640df81be)) (q (w 0x82e08081168413 0xd9442d800301b6 0x1f843f487250f2a 0xf243c88d090b56) (w 0x58c5d68c7b04de 0x324094422b8a46 0x32624888f3099a 0x1334351875d1ce5))) (q (q (w 0x2e24064884b10f6 0x1b9412a8bd703a2 0x7aa064c27d1996 0x32637280c91336) (w 0x2abc2f0817d0779 0x1974064863f0cfe 0xbc03480df0aee 0x25a064c83f0dca)) (q (w 0x189415c804d0862 0x6bc5a086470462 0x15dc32e80910bc6 0x21ec3ae87d88123) (w 0x20f204bc27d1096 0xa6c418883b0456 0x244034801f0d0e 0x1b940178255049a)))) (q (q (q (w 0x20fc5eb80c9107e 0x46c01a8e36805f 0x20940a480d9173a 0x2d82048c887109e) (w 0x14dc41383c918f6 0xa2c318826901b2 0x3260b189570fba 0x3643df84cf0fd9)) (q (w 0x214440d85230292 0x32442640df8192 0xc44174809101be 0x25a048ca79041a) (w 0x187c27e85970716 0x15dc2f181af1996 0xc44372827d0122 0x21ea048ca79049a))) (q (q (w 0xc40484097803e 0x246034883f005e 0x287c2f48adf1485 0x93437280910b06) (w 0x24641f802f14f2 0x304466389b51809 0x1644548833d0342 0x29e412680910582)) (q (w 0x1a413e802f0622 0x347a017c83f0dca 0x1e0c19040918942 0xb3451740c98eae) (w 0x1b54626887681bf 0x15742e28875130a 0x21a4435856f0a4e 0x2df20bec9850dda)))))) (q (q (q (q (q (w 0x16f20d7c3931576 0x32c1de837315ba 0x10fc0d78391001e 0x193c293856f01be) (w 0x32c55289c48197 0x32e0be856f0a4e 0x32e06586e11309 0x2cca06fc0db1a5d)) (q (w 0x33f20bec28701a6 0xb0c46341af8b82 0x8ae27587d083a3 0x317a065c1d10195) (w 0x7462be854d059a 0x2a843ec80cf1281 0x91654b822f82c6 0x32c43685991092))) (q (q (w 0x32e43881d11c72 0x231c0658e7d10e9 0x7460aa81fc8197 0x27620fec5990489) (w 0x18b4349424591fe 0xc5c4f94255850e 0xaa646589f284bf 0x32e46382c30195)) (q (w 0x20ca155c331061d 0x17e4051401d803a 0x2c9a065c0cb0577 0x8b402483ab0c26) (w 0x32c14d89ef1432 0xb3433540498a4e 0x15a217ec64f0af6 0x81c2e1430b819e)))) (q (q (q (w 0xc3e13a84b0840f 0x15aa035c06b0359 0x16646f741ad89aa 0x230c074800e8633) (w 0x284402440e99792 0x32c14d864f0366 0x1264c2856f0a4e 0x27a2065c5eb1755)) (q (w 0x2c1a0d9c9eb1b66 0x14cc4ba432b8882 0x1f8a197c5990f1e 0x11fc22f433d93ae) (w 0x3ec41b43458a1e 0x193c2bd895c869f 0x113416c43519066 0xb2441942d98c92))) (q (q (w 0x3b454a8c408593 0x149c19e43539612 0x25d4443433d8ade 0x5242528c6886d7) (w 0x2b9437c4373904a 0x3ae075883286eb 0x26121c3c5cd19c9 0x276c0bf43918daa)) (q (w 0x33f41b4833d07ae 0xbf402481e5035e 0x39f41a8827d0722 0x1262ba85270af6) (w 0xd4441d81fd1061 0x12605182fd0092 0x1260248e7d1085 0x308a0d7cab31191))))) (q (q (q (q (w 0x376c34941e5830e 0x13c43ad42fd85e6 0x9943c2894b067b 0xb2e165883286a3) (w 0xeb21c8ca4710ed 0xe4e1b689a71856 0x109c1b481991c01 0x2db425089248333)) (q (w 0x171c33885231a66 0xfce2668ba0873b 0x19fc25c802d08a5 0xc261848832880f) (w 0x335a005c00b0d3d 0xee473c44139b6e 0x5ec18382908773 0xee625c83b882f7))) (q (q (w 0x20ca212cb8d1245 0x30945dc4445953a 0xc7c3e1444b9162 0x29fc48383c309c2) (w 0x11363388ca31446 0x2722235c9991065 0x12944e444918932 0x9d613a88328927)) (q (w 0x12562e78b250c11 0xbb4133869902f9 0x1c22258c67113a6 0x7dc5324347868e) (w 0x75c14781da896f 0x5be0b7883283af 0x20ca147c2911065 0xa4c4194291852a)))) (q (q (q (w 0xa5618388328527 0x20ca14bc2971065 0x9f407742998532 0x39e073883281df) (w 0x20ca072c0e51065 0x3b4419428d851a 0xb1e163883281db 0x20ca0bac1751065)) (q (w 0xaf4419430791a2 0x9c61388832857b 0x20ca139c2731065 0x9f40bf417782ee) (w 0x61613e818482ff 0x20ca18ac3151065 0x26a441944c58d8a 0x13ae524883289cf))) (q (q (w 0x20ca27bca4b1065 0xadc4194515954e 0x145e5788832856f 0x20ca299c68b1065) (w 0x239c419454d91aa 0x15764a688328ab3 0x20ca2afca1d1065 0x246c41945679606)) (q (w 0x15be13e8c068ad7 0x20ca2bacad11065 0x343c419457b8f9e 0x169e50788328afb) (w 0x20ca2d4ccd31065 0x38441945ab9202 0x16d6710883281c3 0x20ca1b8c3711065))))))) (q (q (q (q (q (q (w 0x9f4047453f8a7e 0xc0e1818832811f 0x26d22dbc27d1229 0x89c41945bb84fa) (w 0x16f65878832844f 0x20ca2e1cadd1065 0x29cc41945d9922e 0x178e53e88328bb7)) (q (w 0x2f8a2f2c94f1065 0x9f459445e984fa 0xfee1fd88328bd7 0x20ca2faca6d1065) (w 0x9f462c45f7928a 0xafe15f88328c1b 0x20ca309c98d1065 0x2ddc419430f861e))) (q (q (w 0x9f613e8a008c3f 0x20ca0d9c1b31065 0xd4c41942d985b2 0x5ee0bd883286a7) (w 0x35c20ebc1d71065 0x2acc08b462381ee 0x4be09781188c4f 0x9941528d7f1a4d)) (q (w 0x1a2e06d8e668c9f 0x5744b2831d0c9d 0x2c946a2415d82c2 0x33443028d3b05a6) (w 0xf0c5118a7f1a36 0xba44ba464f8ce2 0x17943228bb68d37 0xe8c1d6804b0aba)))) (q (q (q (w 0x13dc2a3469f8b86 0x1aa65d088c089ef 0x39ba1eec43f07b9 0x17ac04246c581a2) (w 0x2e341c98be50886 0x1c0c5cd800e8727 0x2b0406646cb887e 0x27dc41e46cb8d96)) (q (w 0x10fc0c1883c8df7 0x1c2437d83bc8e13 0x27ea37dc43f11f2 0xbd440c472595da) (w 0x11ec01683bc8ebb 0x10fc31b8b9b0b76 0x134c17f402d9582 0x1e565c388aa8eef))) (q (q (w 0x20fc41d8b871085 0xd8c3bb85f30f67 0x1bec600843f08a2 0x41c58289b08eef) (w 0x293c1de47bf94be 0x210a3e7c38d08f6 0x17cc41f8845148e 0x3c3e7847105fe)) (q (w 0x10fc3df86571736 0x1ddc56086fb0d96 0x13a40168c0285ff 0x16f4060847b077a) (w 0xb617f8ac1001a 0x20ec41f8b871af9 0x97448482d503ea 0x21d217fc2651296))))) (q (q (q (q (w 0x2dd45c385971a9a 0x2dd2274c86d10e2 0x226445287951216 0x13a44a582ff05d2) (w 0x3c431b80cf025a 0x11441b18ac10f9e 0xb42358657087e 0xbfe60086cb0df6)) (q (w 0x184424b84230779 0x238c28c83ab027e 0x11c02682ff085a 0x10fc1c687cf08e2) (w 0x3c31b802d1582 0x1efc01680e31742 0x1b2c21f802d01c6 0xb621f84531582))) (q (q (w 0x5a44a582ed12fd 0x35ac132828902ce 0x2722071c83b1086 0x296c43a413f85ea) (w 0x371a071c0e3103e 0x81c17fc6ef04b6 0x38c31e8a85060e 0x2cc59684ed01e2)) (q (w 0x3045df84990982 0x33425983bd08f6 0x81e01684bf097a 0xc3c0ad87931075) (w 0x14cc377851d0696 0x11541b180e3040e 0x1074276843f01e2 0x126426080b3019a)))) (q (q (q (w 0xef423d80c1177e 0xb425f84bd0966 0x12cc1de8183107a 0x2ce21f802d097a) (w 0x22844498b6d1135 0xc6441f40cd913e 0x2cc421883b06c6 0x11ec0608bbf08aa)) (q (w 0x12fc24c843f077a 0x2ce01684bd0966 0x2161d28c9f0109 0x38e21f836d176e) (w 0x1eca042c44f0109 0x10fc22a836301c6 0x60c0718085019a 0x30ac59683dd09da))) (q (q (w 0x12fc24c843f077a 0x2cc01684bd0966 0x20ec5648830810b 0x41c0238a85106a) (w 0x11ec0428bfd0166 0x10fc25a865f070a 0x13408340478e12 0x2cc02385c50846)) (q (w 0x2141c284ed08f6 0xef421f84b50cbe 0xb601684b3097a 0x11e60c8a2908d1) (w 0x2160c78c5d1985 0x3432059cc4d0899 0x2a8418c8b310036 0xd2436340cd8b32)))))) (q (q (q (q (q (w 0x13cc35e40e38d7a 0x20d20c1c6570d06 0xc7c42188390052 0xaae36782aa840f) (w 0xc1e1b485b119c1 0x1154015820502fd 0x18e431d8e070a86 0x162c0bb854a8693)) (q (w 0x160c48c83ac86d3 0x108e5b98882883b 0x87e10d821f12c9 0xbc617582f11a4d) (w 0x14dc48482090f25 0xe0450d42098a46 0x11ae1ea84d0889b 0x2b3a238c2f50925))) (q (q (w 0x252445444218842 0x11ee446882b114e 0x2002249cc970a21 0x2f6440a4497933e) (w 0x208c5ec880a896b 0x15c4ad84b489d3 0xef425c84e9092e 0xf542168431083e)) (q (w 0xea41d180570812 0xe8e24c858306da 0x242443a8471103d 0x33c5898b990cba) (w 0x1344220848f176e 0xe544d58aab02b6 0xe8c22d801f162e 0x2ff45a943d58a02)))) (q (q (q (w 0x123e0a4895288e3 0xdb45df80cf1032 0x208224bc4990b06 0xf5424b84c9091e) (w 0xf5624c858306da 0x2a4a100c4bf0401 0xe544d5848f82b6 0xe8c4478823162e)) (q (w 0x1892100c3d50402 0xef40e683ff0dde 0x150c011820502fe 0x160c1b686391c0e) (w 0x1fe425e89a7085a 0x12d63778aac892f 0x55c5db802100e1 0x2bc25a851d0c1a))) (q (q (w 0x1fe4216858306da 0x17841de40718dde 0x12f424b80710a4e 0x1c61d18201134e) (w 0x1b4010860d176d 0x2542a140af86da 0x255446686391122 0x256016843f06da)) (q (w 0x38020e6c1cd02fd 0x80624684d1091e 0x160c05785bb012a 0x208c238888f177e) (w 0x123e1ea8071005a 0x2565df80c10129 0x185c0c182e31121 0xac2a585970c1e))))) (q (q (q (q (w 0x11ac2468095001e 0x223c411848f075a 0x1c45df802d08e2 0x1c62c1836d07aa) (w 0x185c043818308f5 0x10741d6854b0c1e 0x160c1b680210056 0x11ea010c02d177e)) (q (w 0x842dd8b67119a 0x8621f802d177e 0x25601684710401 0x19ac206819902fd) (w 0x66670085830b66 0x66445380951055 0x11ac70083ad0046 0x84246846d09a2))) (q (q (w 0xdb4016838b08e2 0x8603883a30b06 0x229c0ad8a931055 0x734310402380e2) (w 0xac1ff8e0303f6 0x16bc3e0808f1232 0xdb40118e85180a 0x1c444083a30b06)) (q (w 0x36424840238042 0x8c11d88a705ea 0x8e038836d1056 0x250c37483491d2d) (w 0x1872015c58306da 0xac58b85af0dba 0x380c1ca839b07fe 0xe8c01080230092)))) (q (q (q (w 0x1342010c58306da 0x191403383070ff2 0x17a45db8c0504fa 0xdb401080090bd6) (w 0xddc07740098b06 0x114422c86450886 0x262c1836d0012 0xc1c0338bdf0779)) (q (w 0x1914220856f001e 0xdb422889c717ce 0x16e2010c0090b06 0xef42b7800f083e) (w 0x8e2c1836d0886 0xae1de841f0711 0xac01188c1176d 0x2401084cb0976))) (q (q (w 0x1072011c36d0b06 0x8425d8023015e 0x262c1836d0012 0xcac322802b0bc9) (w 0x160c0758951176e 0x861b680090b86 0xdb400485c3001d 0xac21380fe8047)) (q (w 0xdc4322854c8057 0xdb4015802280e3 0x8e2c1800900e2 0x208c4058e4f1099) (w 0x269c01084090926 0x10c424c8bb7019e 0x160c038800f01fe 0xdb400484510b86)))))))) (q (q (q (q (q (q (q (w 0x21a2015c0230882 0x75a04ace53069e 0x15401583690c32 0x1c400780ff0096) (w 0x8c2208bb70b86 0xae1b685830012 0x12e6648c971015 0xac1d480570236)) (q (w 0x2edc06789a70042 0x3c07f84310882 0x242e180710046 0xd82004c36d0b06) (w 0x17e40344021828a 0xae13a864a8047 0x316c4c38af91145 0x1c606d84db01f6))) (q (q (w 0x175a042c0fb0109 0x27b444e40af8c72 0x19603284208333 0x2efc2ba80e5001d) (w 0x232c5b784ae839b 0x279423141d793e6 0x7ee26c85c906f6 0x23d2008c01104bd)) (q (w 0x171c47a420189b6 0x3ec190423b89b6 0x30b421c878908ca 0x18c4140425f92c6) (w 0xa0632982be84fb 0x354215fc0431975 0xb8e2e384951936 0xc1e592820f1aa1)))) (q (q (q (w 0x64e18f819312c9 0xcae4b2803f1191 0x2e9a1a4c62d1865 0x339c450434f83f2) (w 0x1244a188310a7e 0x221407d801f1152 0x3a1b4c02d0dce 0x17ac31d84430826)) (q (w 0xef41e9890511f2 0x3a0453c86cd0666 0x12fc49d8b730ab2 0xb41b4867d0dce) (w 0x18dc1f488408667 0x50425f86e70ad6 0x96c6e54369805a 0x25c5ba812a86e3))) (q (q (w 0xce41ac81cb0332 0x1aac51d85970b7e 0xff426989430666 0x19bc41f802d0536) (w 0x30341b186811206 0x10041b889230c82 0x12fc37383b71242 0x9944f080cf1a56)) (q (w 0x2484200837106d2 0xe4a04bc6e7097e 0x319c0aa80970b16 0x25e1b484bf0dce) (w 0x37ca0ccc9a717e1 0x12fc37383b91856 0x29e411685b68397 0x13fc33f86a50696))))) (q (q (q (q (w 0x164417f825b06e2 0x6640e588e318da 0xccc35586e7012e 0x25e1b484bf005a) (w 0x7c0478ce71139 0x17e40518837012a 0x20c41b4802d0536 0x38ec41d41cb812e)) (q (w 0x1b9c0e589e1019e 0x25c4188369097e 0x2ed42ff80ee812f 0x19042218c2b1242) (w 0x2e344d38be50332 0x1b9c25f8369012e 0x6661958cb2812f 0x14dc00a859b16bd))) (q (q (w 0x2bcc35241cb8a72 0x37f44b2422d8d46 0x13841f742ff863e 0x20c2098c1310ba2) (w 0x3dc37943338b52 0xa4434436981e6 0xc0314371812e 0x24641d243778202)) (q (w 0x7760ee88308713 0xa4a1c9c3090531 0x5dc418439583da 0x1bbc126836082ef) (w 0xe6e3728612849b 0x11bc5bc84350749 0x12645c284568747 0xf4e7078830876f)))) (q (q (q (w 0x20c20ecc1d91061 0x18fc5a543d5928e 0xfa61de84f50eb2 0x158c1bc81871381) (w 0x7921f7c0fb0ac2 0xc6c06182a706f2 0x177c07d83ef015e 0xb4c05b40af8caa)) (q (w 0x2f742038b2c816f 0x1f20f2c38d087e 0x81c6eb407d87e2 0x2262cf808885a7) (w 0x2dd21f7c01f1041 0x22821fec5a3132e 0x22ac4528899170e 0x101e016889087ff))) (q (q (w 0x20c2206c01f10d1 0x133407742c7858e 0x20c2209c45508a2 0x1b3c30f441d8b22) (w 0x10860048a20883f 0x1612213c2710be9 0x31c06244358ba6 0x31e10a8306818b)) (q (w 0x4c210ac5cf070d 0x8bc122413186f6 0xc1e2c78830845f 0x20c2127c24f1061) (w 0x5c4418425184a2 0x5be0b7883082e3 0x20c2123c2471061 0x96c418425984b2)))))) (q (q (q (q (q (w 0xe1e2c4883084b7 0x20c2220c5931061 0x162c41844438ae6 0x115e2bc883088ab) (w 0x20c2236c57f1061 0xb3441842c5858a 0xb061608830859b 0x20c2124c2491061)) (q (w 0x1bc41841cf839e 0x19e033883080df 0x20c20bac1751061 0x68441842bd857a) (w 0x68e0d188308343 0x20c20d2c1a51061 0x6a441841ab8356 0x5ce0b988308353))) (q (q (w 0x20c20bcc1791061 0x69c418406d80da 0xb2e1658830834f 0x20c20eac1d51061) (w 0x76c41841d383a6 0x6d60dc81b483b7 0x5fa0c0c1b90301 0x6e42ca417f8372)) (q (w 0xe8e1d184f88373 0xada237c0f311bd 0x8140bf42b78bc6 0x76a0bfc5430a8e) (w 0x174c5d8447184b6 0x6a416082ae88f7 0x18c43478536891f 0x3a82248c2890516)))) (q (q (q (w 0x124e0e481c50ef2 0x96c24bc2c106bd 0x1e443198d72896b 0xcfc06444bd850a) (w 0x94c1f6825e8993 0x28c462689870e0a 0xfb633884db168a 0x13465668c63038d)) (q (w 0x36c08b80130511 0x11c6160847089d3 0x76460d81711b0d 0x6a40e941718582) (w 0x13e6163835889db 0x137428184950e59 0x28f2281c6710942 0xac228cc1a90582))) (q (q (w 0x3ac1c945338582 0x26b42a889888727 0x152229fc62f01f6 0x191c45b4547994e) (w 0x3c415782b50636 0x152632e81a910ba 0x2d7a2a5c01702d9 0x10408b454d8fca)) (q (w 0xcc424b45518072 0x9e451c8b2c892f 0x11dc00789fb0a52 0xdbc1b38a9f178e) (w 0x11de21f87030cbe 0x214a2acc92b1741 0xf742ac8b3d0976 0x186c30a81828977))))) (q (q (q (q (w 0x15be0ad869a8ac3 0x13f22b9c2cd1891 0xcba27ec38f0356 0x27122bcc94b019e) (w 0x5e6221852702f2 0x15fe236838b18dd 0x160e24c8c01110d 0x281c34f863914cd)) (q (w 0x19aa2c2c36d0b0e 0x5c22c4c441059a 0x91c0c281eb04ee 0x6a40ed81d9049e) (w 0x1104335417188da 0x5fa13bc2c5030b 0x9462b417f8c8a 0x2d9c0608cb6804b))) (q (q (w 0x194421f89dd1716 0xacc11481b48183 0x6d613c81031702 0x76213bc65304ed) (w 0x7720dbc1dd036e 0x86c4b8425184a2 0x2b1210dc2370da6 0xace2cc8a3f1a86)) (q (w 0x1192162c2ed0c0d 0xed21f5c46707d6 0x33942cf8d3104c2 0xcd632c833484c3) (w 0x119e0d4844315a9 0x896158822503a9 0x161c1b6817f08a1 0x288c6ab88bc82ff)))) (q (q (q (w 0x148c50986b711b6 0x136c13d42b18ce2 0x163e00488868b17 0xa5450481a1084d) (w 0x10740d38470884f 0x6946f3459180ce 0xa4437459388ae 0x5ee163817a8b2b)) (q (w 0xef20d9c1570365 0x1e2a065c0cb0456 0x9e44ff81090bd6 0x14640e882af0c86) (w 0x32c32a82c10352 0x12cc61541098662 0x23743ef851d0a36 0x260c20084fe83a3))) (q (q (w 0x8ae215851d0676 0xaf40d381050bed 0x10ae24084828677 0x2072191cac30645) (w 0x120e24d84a10d1e 0x452259c1470231 0x5bc12844ff8b1a 0x5600a879284a3)) (q (w 0x1560ec8055036d 0x7720dbc2591bd9 0x46a0ecc25900de 0x211a0eec1151c36) (w 0xd7e0aa835f048e 0x1fa28dc14906a9 0x179c4c88625149a 0x7b436c855f1412))))))) (q (q (q (q (q (w 0x1a1203fc2950612 0xcdc5f686470556 0xcc416081a90a32 0x60c1f442958d9e) (w 0x3a155c5df0db2 0x76a19bc06700da 0x69622b8249034a 0x177c22b89e30555)) (q (w 0x70a124c25b0db2 0x70e7088aff046e 0x1062155c1bd1211 0x29a414b43e99bfe) (w 0x128455140e781ce 0x157e20885ac8a3b 0x14144d9458d8c0a 0x17c00889690c5a))) (q (q (w 0x270c62d826d054a 0x6b40c78a1519be 0x9ac562401181f6 0x3212135c2a7054a) (w 0x10622d4c05f159a 0x7e434845af8aca 0x189c3ad41f98d2a 0x12f60b184bc8b63)) (q (w 0x2f7442f81e508e5 0xe920f2c43f0cae 0x11ac47b800f00ce 0x15d422885c31256) (w 0x16ce1de8367087e 0x16de435895b103d 0xba40ad817706d5 0x39413a85d90522)))) (q (q (q (w 0x41c49783bc86d7 0x2062083c3dd0976 0x2f4c08380f1173e 0x16e632b8955087e) (w 0xbd406a85790b05 0x2224435888f1046 0x25540f281070b72 0x20fc21f865717a6)) (q (w 0x2e7c41640d5805a 0x15e64ad8818820f 0x20e407881e5020e 0x35454f8559005a) (w 0x3561ee865712aa 0x23dc34185290055 0x3542ba85b3039a 0xf740f28bd308e6))) (q (q (w 0xae21f8657005a 0x35644f88db112d 0xaa1a2c3450a21 0x24bc596402b91ae) (w 0xf742ac84bb11ee 0x35446485b687bb 0x60c36085c50636 0x2cb41bc83dd0d06)) (q (w 0x255458a847301e2 0x1b64393841d0012 0xb4421f865704b6 0x92401540d58056) (w 0x262206ac0d50307 0x112409942499566 0x15741ee857b04ea 0x2f4c239852911ee))))) (q (q (q (q (w 0x10fc32b80090aea 0x60c06a802b05a2 0x77c0278d4281ab 0x41e083888e809f) (w 0x15840ac86d9092d 0x1b41d684311232 0x111c00783dd06de 0x195c20e8bd308e6)) (q (w 0xb406a802b087e 0x3c41ee81068057 0x195c0f2895508e6 0xf742bc40d5887e) (w 0x35421f865708e6 0x73400e40d59072 0x10fc32b845b17a6 0xb441c80d50056))) (q (q (w 0xef41cb88428057 0x35601584f509e6 0x20944e98a1711b5 0x126c34682c51636) (w 0x107441f884312b6 0x11e41d6837907ba 0x45408d80f100ae 0x10246008459019e)) (q (w 0x195c286850f0932 0x2f741df84d3087e 0x13d427983bd06ce 0x1cac41241078056) (w 0x3544ad849b1636 0xeb41ee81b90bf2 0x3c402b88f308f2 0x33c08a811b15ea)))) (q (w 0x12642048c0108b2 0x195c331850d0a1e 0x41c1df84d3087e 0x13d427983bd06ce) (w 0xd58056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,1974501),(5,12215050373),(8,309519165776215358179436265513),(10,463926289372356613),(12,405366852517666837),(14,1026874047126208553),(15,16979533911),(16,1153024871049330721),(17,16174735412),(18,14429528197),(19,76775276074692850508800041),(20,16980385975),(21,17114579159),(22,1843415),(23,1144053405854933104),(24,15100993648),(35,70126220505419381507285014),(36,2040039),(37,123155772473377),(39,309518863434048459936100737077),(41,7674728344656092258439),(42,574473698805677192465142054952),(50,113812608000135),(51,9195020328),(52,12281839668),(53,9799082121),(54,9195003944),(55,9731907624),(56,38386973832958183658029077),(60,463924641380319239),(62,33854018585813373099032620),(63,77077913376015167639650356),(64,572010484829118496),(65,508967237811183693),(66,572013783363805225),(67,140754200363223),(68,4686036006804967260237),(69,127556637491281),(71,139103723774005),(72,314474553005990655443782287404),(73,495452587550908438),(74,14362787863),(75,16980385847),(81,2039920),(84,15053052124237509427229),(86,140204444491960),(87,77077913376038259933241399),(89,4686036006805437079607),(90,508967238280781841),(91,69826370838587),(92,3505268729207736336405),(96,76775977033002187136065668),(97,47833453936695),(98,9076816018191837995155),(99,69825900978223),(100,283758665985802284),(101,9445881510652964077758),(102,2535581005434108679326955175477277),(106,9408807818038719455264),(110,33853944789822183766851600),(111,3320765255823652986886),(112,846777895552704564),(113,9408965512754617893025),(114,10000425012),(115,66497856856305024539598900),(116,139102650605702),(117,10537312308),(118,10000310324),(119,702643465285042229),(126,26296424220596698611761156),(127,127557309071495),(132,633902377990592743960085962792),(134,572013781216305193),(137,307038449662306733038468595740),(146,8080498149338322731155),(147,1139537164662710374),(149,1139537163924217958),(151,4686035960620042592264),(152,572025879065714767),(154,110621398517234025747955790),(157,563012082607079492),(159,563000534513197076),(160,16980295801),(165,110621398472192531379150926),(168,7637744766371566289032),(169,140752589136017),(174,4685720721841541398565),(178,572019281995980887),(183,95118829191208),(184,69823878626805392272171048),(185,125905692565544),(186,90718635196456),(187,125905154768936),(188,127008962027560),(189,1031422182812975144),(190,30225359338372845508296710),(191,9187509993977162407977),(192,1026915284114505769),(194,136905707946024),(197,53332622835741),(200,463926292795170823),(201,571987392802971655),(204,2068959300762027352157247196250116),(207,14631444625),(208,100617059360808),(209,96218475716648),(210,8892371076208741384232),(211,100616522227752),(212,127005875298344),(213,127004801294376),(214,53332421566486),(215,1787963140617969668),(217,9445881507351677247540),(218,609136020495963651069638131753),(219,7010609525905182302248),(225,38085332565781791944024100),(229,34155881087788719414517766),(230,125908510883892),(231,128104984256552),(232,140754602959008),(233,6789194543930004275240),(234,8560118009300832780328),(235,37783101264014816236085280),(236,1044936279626752040),(237,8560118009300832550952),(238,1842020078497988625),(241,220455974060076),(242,17114833111),(243,12282208308),(244,4685981960860659458085),(246,16980090932),(247,29140346839060),(249,38387527307363277884268585),(252,68727664771117),(253,508963389251969103),(254,563012082606710825),(256,572017632325853206),(259,572025328839942191),(260,3800484172986658881542),(261,84023517546402781887266822),(266,38388006967750691788636218),(268,30239925592079),(269,4612194980714175127593),(271,61026586763311),(273,91812912316438),(274,4990047223805073543605530114949160),(275,1139542662422175796),(277,42540448221151261597989143113425879200),(278,77380587633869427754631340),(279,563009333827641385),(282,1783457341564592145),(285,4685981958111478079510),(290,563005482785480745),(291,11879702568),(292,1787959292192931844),(293,436899747228942415),(294,8892344056810604716192),(295,11879686184),(296,72846340749789057327202344),(297,69825297080375),(298,563009331076177940),(299,77380587593332631719485585),(300,11879456808),(301,16174686248),(302,572013781216280623),(303,172882053839377762447931434243574162997294),(304,20771479616322655425964912011175411718),(309,4648827229846032924694),(310,47832447107091),(311,59380540940324),(312,12282388532),(313,12550823988),(314,12013690932),(315,16711606312),(317,56631157776391),(318,454900949316952085),(320,136904768413748),(326,103916265185332),(327,846777896962129972),(328,828760198978109492),(329,846777896961998900),(330,1148557008704036904),(331,846774597487591476),(332,846777896022474804),(334,1153060607593316540),(336,33539064520742),(337,37478951158555966760517654),(340,37783101264014815430705172),(341,2029380561430907093001),(342,490925348289355796),(343,855785096552431766),(344,314474552710833739215743172652),(345,38085775512841533849509934),(347,1108011414696673332),(349,2040049),(350,101717106917416),(351,21460573363691889757585447),(352,12416639016),(354,68723436593172),(355,12415565864),(356,16711622708),(357,136901613223976),(358,16711622696),(359,6308945939),(361,4686031508153813434415),(362,33539064520726),(363,441397847553171511),(364,8744788131264694026292),(368,30240126795781),(369,572019281995890735),(370,69827377619015),(376,18438148129687273929367556),(380,1062975420302393508),(382,563017027187785773),(383,572024226576769071),(384,15369691229),(385,9445872497402972569652),(386,9445872508950931685533),(387,136905372803112),(388,12684861492),(389,671091873506828329),(390,17593662578695),(391,103365100068916),(393,17114800311),(394,139100905775156),(395,224851335888900),(396,563012082607030340),(401,4648863265240792809516),(402,9445579743636588200111),(404,12818825270),(405,34088551882759),(406,17114325164),(407,666601471911698492),(409,1031427681042202664),(410,9408681751889541693606),(411,9799016488),(412,139650796011693),(413,968374534258720808),(414,17531453764976303055118357),(415,572025875709927444),(418,37480279436734660312563740),(419,1193503383168974875),(420,563017579560869933),(422,22542136090629),(423,55529901105197),(424,37781145733485025370161193),(425,120958628175924),(426,508960089374457885),(429,18777313049618029261631753796550967300),(431,9445746380121402744872),(436,213858702778372),(437,554652753611458405849723469864),(440,139103322161238),(441,68914527674210739202826327),(442,1787963140617584644),(443,5639163528149804608873601035214854),(451,136904835899432),(452,1085487370252877960),(456,76773504723383865611894838),(457,101166076895284),(458,1139511872741081140),(461,1139543209225224244),(462,38388006967746293205311574),(465,628946083771295812900294361224),(474,224306412503116),(475,63474066329025932306391076),(476,1153060608935755995),(481,563017031214809165),(489,1121531562514907176),(490,1085468676407230504),(492,56629546967087),(493,9445872513350320750740),(494,140202162577565),(496,572025878931587117),(498,56630687965263),(500,831929862539108768027209236496),(501,47834259382294),(502,38388006963242143553609783),(503,1139528363938881564),(505,16979828869),(507,136903627776207),(509,1031425481684066356),(510,563017030543646797),(511,76776087785532471915823172),(515,139652406165600),(518,1139528365683712054),(521,9334998364980719419445),(526,16175145000),(527,140204713017396),(528,1135044011872788705),(529,1148535563260756054),(530,77380587633869427217940684),(531,1107989424463314984),(533,53882311630898),(535,1567320846489067548),(538,572013784303329327),(542,1751949738842415122),(544,16712015912),(545,128108608659496),(546,846777896961876020),(548,9076816019291618295955),(549,314474552378742799696000426028),(550,6612380001716377865541539248545798),(554,15638241320),(555,132506789404712),(559,4575211414528572620828),(563,1040457421293019176),(565,9298167940976811319452),(566,15638257704),(567,30240126795795),(568,8892375579258008961064),(570,122060220711062),(571,125358755586231),(573,572024229798363183),(574,55617339782623201728381015),(577,2535581006038756241241284419207212),(583,1040435979809374248),(584,4612140933120600080404),(585,309518863470797812551794163720),(586,572024230469304367),(598,1044962122311065735),(599,224853684822022),(600,38388006967722100727808006),(601,15944395137032),(602,9445818437715373588520),(603,4685981958108189401125),(606,3726634157842379481129),(609,4612140912229879193622),(610,140200014692404),(612,314474551234900538742249209876),(615,454917441991213061),(616,136189122128118914473586212872),(626,4649011904371877331020),(627,828760199582089268),(628,29140413759493),(629,1022420481855488052),(630,69822255308819459793289256),(632,119988027666791615414214677),(635,70126147029240944149037108),(636,9445588753034395418664),(638,1071984270166253608),(639,1787959292192882708),(641,2576175538829316989266697464004652),(650,633901773785977887723682725940),(651,103366375276596),(652,1148544910854864936),(653,62128917159965),(654,563012082338471968),(658,213861857525859),(662,14765711381),(665,9076653868811560468520),(671,463925193283657781),(672,255033179288258360753170481156),(675,8707894648065009942676),(676,69822255308792517060386856),(677,10773348923201055662101),(678,30528181161143355832418310),(680,4764893191),(681,38387490413872933589409831),(684,13825712261),(686,10000318516),(687,901257829469620001630811988012),(690,68726255394893),(691,120960708747316),(692,454893802491289620),(693,1153060609606778932),(694,1139543212379906212),(695,851271047671849061),(697,140204444409896),(698,14429495348),(702,1112492474402897972),(703,1040449723704606760),(706,9298280541413594038324),(708,16712122408),(709,572013784035155975),(710,7383104139015163946847759224930348),(711,132506184351840),(712,132503433175080),(713,9076883578784056729640),(714,1139537164662259766),(718,3763487110844574400551),(723,55616048501530842670792756),(724,391843407372558341),(725,1112492474402766900),(727,101554380988563622422233104),(728,17531453733450004541014020),(730,139100570230836),(731,8264961085924356571189),(733,702644564997996597),(734,14765154356),(737,13154541620),(748,103366442246196),(749,140200014569524),(753,125906900672564),(754,8560320698770512724020),(758,9408884439714383716527),(759,4685981958111276490793),(761,16980386007),(768,1639378441399312433),(785,30239321391111),(798,122060220711091),(806,140204713124072),(807,572025879736991852),(816,16980574295),(819,38387453335714109019439118),(820,887265758219247657),(826,563003834994483255),(829,4575346525265165926444),(836,37782953708079925550268453),(837,29140413915141),(844,572025879736918076),(846,138003139313814),(847,1044961021591584820),(848,4649142491166938611741),(852,120956816367750),(854,1000293939306824141793743487026),(865,1153061708313116862),(866,47830903529491),(872,4685981960860659916841),(873,563012083211083824),(881,572019281593229374),(890,53332622934045),(891,216055242866692),(892,218254266122244),(894,213858904293420),(895,222652312633348),(896,3318039),(897,118211594346631),(898,563017030140936269),(901,3252489),(902,3318025),(903,3350793),(904,130857387729111),(905,3219725),(906,3285261),(907,3318029),(908,3186959),(910,29017208394613598147706884),(911,56631627014151),(912,2250764014361342476316),(913,15717548459156403866714118),(914,9076766472547482501255),(916,3252503),(918,3320765255823988736044),(919,3350807),(920,3219739),(923,3318043),(924,3350811),(926,3318049),(927,3350817),(929,3219749),(930,3252517),(932,3350821),(933,3186983),(935,3252519),(936,3285287),(938,3350823),(939,216057927548972),(941,217707194990636),(942,85770296074293),(943,222105241501740),(944,224854020571180),(948,3285297),(950,572024229395554336),(951,213861052039244),(952,216060075294796),(953,220458121805900),(959,15089995132187204485148),(960,123315045723609250320875537),(962,562979093835259945),(963,311998672632244966467196870709),(967,563009333827764284),(968,3726584609449915523078),(972,3187015),(974,3252551),(975,3318087),(976,15053106167432971141196),(977,222657145061452),(978,1824007332880343058),(979,217709342736460),(980,1787978535861379090),(981,1801489334743490578),(982,1837518131762454546),(986,3318097),(988,218259904036963),(989,224307217989731),(990,216060880781411),(992,16980353230),(993,2576175538829280073252304631316526),(994,30239321489415),(996,14942295096402295488540),(998,3187055),(1001,34088820334614),(1003,3219821),(1004,486444288650321940),(1005,37480722248663321169739820),(1010,55528558764037),(1011,3285357),(1017,18135842856281025699545094),(1026,29139809861637),(1066,68725651234869),(1071,140202699579596),(1072,311998672595351474469339570216),(1073,463926289976598566),(1074,436896996302069777),(1075,4021822604766240948252),(1105,38387158331941710465400836),(1110,463924093772251215),(1112,69827377741886),(1113,3542202753600629358668),(1114,21103522817663573781386730943262277636),(1116,572025879736934462),(1117,8560329651539981877303),(1119,51682885394454),(1122,16846127252),(1124,34088551882774),(1127,69827377725500),(1129,14094147717),(1131,15503966423),(1132,141303955292256),(1136,4612194980714175078429),(1138,9445881440274957778999),(1140,34156213048129349400985616),(1141,141295700902008),(1142,727939572700690847966047551493),(1143,140752589668509),(1144,127008962699430),(1145,15503909014),(1147,118210855846020),(1149,1139547608681324701),(1150,508963389318750249),(1154,15101173908),(1155,69826370822199),(1156,30240126828564),(1160,140754200223928),(1166,14765711508),(1167,9408695262688423854230),(1172,139102315061396),(1173,14832746653),(1174,125908846616723),(1176,68726725288027),(1177,1153060607592603709),(1178,486444288650149893),(1179,69825498669118),(1180,17114800312),(1182,16980582583),(1188,572025878662783005),(1189,32989040254996),(1192,13758603412),(1195,454896551270432809),(1196,127558718603428),(1197,68725986730013),(1200,139104933036264),(1201,33854018585810625662386222),(1202,34088551882790),(1203,5111781310923520660451726948958368),(1204,31133160660864922755940356),(1205,2140029502323630850052),(1206,76171182117838041390874820),(1207,563012082606932016),(1208,454892702644117542),(1209,32989040255012),(1210,563012082606768164),(1211,633880916605347103157181538405),(1216,8855464076159572877366),(1219,572010484829044791),(1220,30240126844950),(1221,563017031214399533),(1223,62128917299217),(1225,53329065590801),(1226,10133700628),(1227,68727664648261),(1230,21441953300487),(1232,240189082819655379114799448068),(1233,4685959439013628117054),(1235,15369773275),(1237,15504023716),(1239,3763527634444456624148),(1243,10805813264),(1244,2515298598248603998723620597235756),(1245,15369691157),(1246,29139205685253),(1247,563017031214735452),(1252,563000534983155732),(1255,68723033915421),(1256,68723168157725),(1257,563017031214342189),(1262,14430011540),(1263,218255809724425),(1267,495452589698629654),(1270,572024230469492830),(1272,14362534021),(1273,15053106176229332672544),(1276,118210789040275),(1277,135254360244374),(1282,9076798001593969983634),(1283,136905708314808),(1284,12685000756),(1285,9445746376822331130013),(1286,9076694401758298259591),(1288,1144046262788087982),(1290,56630687752199),(1297,69827377872990),(1299,572025879736918045),(1301,508966138030661649),(1302,121502545199136),(1304,572025878663061551),(1307,4612194980714175078420),(1309,1153060608667295932),(1315,572025879736934494),(1320,69827377856604),(1321,1085494518957662374),(1323,423386198426525717),(1324,9372026932528314458153),(1325,68725651185693),(1326,216057591799814),(1328,1139547611030364308),(1329,67625804152854),(1331,76171182117838041390915780),(1333,56631627399206),(1336,68725987065885),(1338,1824027674583752780),(1339,4612140932571314167849),(1343,69827377872958),(1344,1783495277937418316),(1345,77380661402821421431185430),(1347,55531578957860),(1348,12416639028),(1349,16711950519),(1350,62125158727697),(1351,1153060608666992797),(1353,68723033800733),(1355,4612194980714644938793),(1356,98410451886102),(1357,4501496501875354517541),(1359,118209782145156),(1360,563009333827960868),(1364,31131979875570177766735876),(1368,906210194089666827543604756526),(1369,218256749289476),(1370,4685981958111746252841),(1371,563003284902903825),(1372,1837530776884428881),(1374,69826371133531),(1375,123315119582654135588864081),(1378,567488191557648428),(1379,311994743623349224523654709292),(1387,3173083187703512612868),(1388,123314012683421475182051360),(1389,37480722248671019093557292),(1393,549493036447866899),(1394,4161200147),(1395,8560329696077518348423),(1396,563012082002665501),(1397,572010485097168925),(1399,1153061709319618748),(1402,53329065574417),(1403,4648854256392002174998),(1405,16980263117),(1406,1153060608063275196),(1407,567488191758975020),(1408,69827377356839),(1413,1013431975908999325),(1414,69822679752751),(1416,114362363994247),(1422,139104933036216),(1424,98834371735454046510235724),(1425,8412287316893551222825),(1426,69827176046639),(1430,119861197504711),(1432,68725651234845),(1434,14765416596),(1435,255033179546539802133392408580),(1436,136904567431383),(1437,56631426162767),(1441,62125158744081),(1442,572025878663061566),(1443,135254830145559),(1446,136904097587398),(1447,14430011413),(1448,9335097462319295946960),(1450,4132331908230449299472),(1451,486444287844851717),(1452,3542180230654153293840),(1453,4132476041012858945552),(1454,62128917282833),(1456,342311506240749574),(1458,125908846542995),(1462,572025879736918108),(1463,47831507533831),(1465,17114833053),(1466,59380540940356),(1469,9445818437715709108369),(1471,96114288681857373186736174),(1472,968375087236694163),(1473,572019281391935567),(1477,14765711556),(1478,15369732306),(1485,14765670533),(1486,29139205857302),(1487,53329870954518),(1488,14765236357),(1489,10537312390),(1490,1148545463832297679),(1492,1071984270166999255),(1494,463926291520200745),(1495,4686035998008270356532),(1497,140754468831389),(1498,140754468946077),(1500,314474552378742799696000426038),(1501,136904097628375),(1502,14647165178680061501444),(1503,15369691284),(1504,8560253110688288637014),(1505,129757943210148),(1506,1108003719927685270),(1507,127008023027895),(1508,139102650605716),(1510,14094540948),(1512,88859848194340626935234600),(1514,1080994217999245484),(1515,139104396026044),(1516,29139004432392),(1517,1139547610292166804),(1518,16980304077),(1520,138003609215111),(1522,15369732244),(1523,14765236371),(1524,138554573168781),(1525,14647106630235101306898),(1527,391847256132943900),(1529,1071984270166909094),(1531,69827377741871),(1532,81917643251765),(1533,140204712779959),(1535,1004416529646256264),(1536,15369732311),(1541,1139547610292166844),(1543,17181909175),(1545,3557064723),(1546,30829748465705265861550086),(1547,114362498031749),(1548,423386197419933718),(1552,1837528577726980174),(1554,38386715538020300621275180),(1555,302088200883787143912926838834),(1556,88859848212345678522023942),(1557,15101280465),(1559,563017029805056045),(1561,563000534513369133),(1562,391858251249369095),(1563,572025875844210733),(1565,140754468692125),(1567,22542136016913),(1570,3320801288470640820242),(1571,4685936918815998140457),(1573,4686036006804967399511),(1574,572025879535558743),(1577,15053106176229601189969),(1578,17114800360),(1581,51682885427238),(1582,572018181410316326),(1584,131957302001805),(1586,8322490455),(1589,21104030036376312445122396702735024172),(1594,139103322169492),(1595,405366852517666820),(1596,454892702778163205),(1597,56627600588807),(1599,454892702778335252),(1601,5839044627),(1602,47832446959624),(1603,14765236358),(1606,16175079581),(1612,53332421533776),(1613,62127776063527),(1614,1801492083522560018),(1618,252569087675446006927650267140),(1625,30829305680793252013326340),(1628,1475820599486753849348),(1630,136905774579814),(1632,60480052158502),(1634,572013781216305199),(1636,10469253137),(1638,3542193746400837730332),(1640,572024230469533775),(1644,47832917008437),(1645,252566971723193293342576549927),(1649,136904567349432),(1650,37783101318059662709833774),(1651,463901001746030614),(1652,463918594066391081),(1655,896286152419237989),(1657,26391030841361),(1661,508967236468842544),(1664,14647264289761727758386),(1668,55531914371117),(1669,38386973868998523199995908),(1672,38085258954455229361668140),(1675,486445391383273513),(1676,4612194981816908029993),(1677,69827377856572),(1678,15053052130285025181744),(1680,14942434723934132338750),(1681,34156176249234388490338350),(1682,255033179546553315131432206357),(1686,3320801288466613714948),(1688,68723436593188),(1689,572024229798355023),(1690,283753167957860360),(1692,139105000063133),(1695,224855966539780),(1697,68726724976693),(1699,47832446869511),(1700,30829748429675369062522886),(1701,123315045795677840750624845),(1707,56631426015279),(1708,47831507435527),(1709,319781964573900807),(1711,62128782958640),(1712,15089900570890291265540),(1713,563012081197621296),(1715,572025877991931983),(1716,283753167957860388),(1719,69825095983126),(1724,68726724984891),(1725,10805313564),(1726,4575067281746162974748),(1727,571987392802971689),(1731,12819292332),(1733,1148550411634393254),(1734,62129655373895),(1737,69825297096763),(1741,1783487578738401321),(1744,68726725247027),(1746,238715522013962260),(1750,98530332310453589293457414),(1752,141304357847136),(1761,563000534983155748),(1762,1139533865858891804),(1764,4612194985664661921840),(1766,9445872480910969274542),(1767,1148519072331612183),(1771,572024230469156911),(1772,9076870067983295496291),(1774,572019282331172911),(1776,722987208043732522256977526788),(1780,47832447057940),(1786,572024230469533743),(1788,508963389318815791),(1791,62129655373872),(1795,1112516666678870180),(1797,463924642386616327),(1798,97314363261008),(1802,311987186287242951571613777942),(1806,4575067281746162917404),(1807,4575076290594685100060),(1809,60480052453383),(1812,1121524412534521910),(1816,454896551404675113),(1821,77380587498685011130130452),(1822,140754200477925),(1823,1080995317645164711),(1833,12214525975),(1834,454892702778236933),(1837,139104932864184),(1838,1144051210187161700),(1841,38387564236863727164506116),(1842,508967235126427693),(1847,47830903455763),(1849,1067408640581115924),(1858,16980336836),(1863,819708464334282781),(1870,436896996301971476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254435484290e49 0x200c1b384cb07ba 0x195c0a4814d1032 0x41e27a84f3077a) (w 0x11ac47b8725001d 0x2f3422885c301d6 0x3542ba8bdd06ce 0x13bc21f8657020e)) (q (w 0xac27a84f3077a 0xae01584ef1072 0x3564848e1d1295 0x41e18f821f0d75) (w 0x3a099c0b71af9 0xa220c1c65f036a 0x3120dcc2871c3e 0x3004062c3bd0a52))) (q (q (w 0x16ec0778bc517ba 0x110c2a241df887e 0x22642b4887685a3 0x24745cd81de872f) (w 0xeb63288049087e 0x6d2093c1271111 0x363288049001a 0x2f1460083670189)) (q (w 0x24745cd85bb01de 0x1944024843f1716 0x3be166866c818b 0x224a0dac6eb060e) (w 0x28c24c89ed1c76 0xb34043866f0a7a 0x2c743708bb3176a 0x24741d684d3019e)))) (q (q (q (w 0x12424c8bbb1716 0x24cc71843078ca2 0x291c43a43bf9a2e 0x24743818ba287bb) (w 0x21c2214c43f0932 0x7ce44d889503e6 0xf741328c7f1075 0x224c2b4886e87bb)) (q (w 0x10a418081f307ba 0x33c5dd84d30092 0xc1c24c80c5123a 0x7ce32885890576) (w 0x9a11cc2390c11 0x2dcc5d985970a7a 0x1245c583ad010e 0x9e34388eb0932))) (q (q (w 0x23ac01382cd1221 0xd9c42f40278d0e 0x3c3818c01072e 0x2e6c0628be7019e) (w 0x10fc5dd8b8b123a 0x38fc35f40878932 0xabe48f82af0c86 0xd8c0da83d307fd)) (q (w 0x19440248b8b0ae6 0x9c24c8087059a 0x2f1c0ef402783e6 0x10fc48e84511736) (w 0xb0419240878cbe 0x9c42041b5848e 0x25c0148872804f 0x86464d866683bf))))) (q (q (q (q (w 0x361c6e641f3863e 0x1bc23882570342 0xb0412d841d0862 0xbb4179875a8343) (w 0xe2212bcab30433 0x1b41b783bb070a 0x2db444943018ab2 0xc963288588860f)) (q (w 0x2d321b1c39d10d9 0x1f045a88b2d07f2 0x2bec1b68c011d0a 0xc944204367887e) (w 0xe16024883c864b 0xe142c38b231089 0xe263288961107e 0x17bc67384d3168d))) (q (q (w 0x21041c48842873b 0xfdc07f4389864a 0x20bc07fc92b1746 0x30045df836d139e) (w 0x34641ce8e5d1132 0x9943288049107a 0xeb607b8380873b 0xc94420839d107d)) (q (w 0x2ae404443898712 0xc1a044c4d714ea 0x24f4161889f19c6 0xc1e02488a110de) (w 0xd9c1cec2c310e9 0x21b21b3cce30b0e 0x104a1ddc897127a 0x2c334843f0182)))) (q (q (q (w 0x1b841dc83bd178a 0x2e21f85010ca2 0x941b78c170745 0x2f145a68a9f07f2) (w 0x31425c87c1165a 0x2bec005870301d2 0x2e21f85010ca2 0x11ac1cc848d1699)) (q (w 0x30467783a48183 0x2e6c01288d306de 0x1c0c335800d001e 0x194400588750586) (w 0xeec21f8501107e 0x2e41f830706ce 0x2c455893d10ed 0x2efc2c380fe8017))) (q (q (w 0x207a012cc0106da 0x338c16180251292 0x234c09f8824804b 0x26fc161800d001e) (w 0x3621f87030ce2 0x27ec13c84491659 0x2f341b78a9f001e 0x3406789dd123a)) (q (w 0x9429483630e06 0xc1c22d86510092 0x20ba012c43f107e 0x60c44c88d311c2) (w 0x21dc161870319c6 0x20fc024843f004a 0xb4435400b8016 0x9600588d9181e)))))) (q (q (q (q (q (w 0x21ac59c89810d21 0x3161618ce28183 0x3140068477169d 0x101c338883f0182) (w 0x9c1c4800b004a 0x38f2005c3251082 0x20ea006c6510daa 0x210c024883d1a32)) (q (w 0x2c00681e5107e 0x210415d8841064a 0xf341e385348017 0x2fac3d3400d88be) (w 0x52406c84a31cde 0x1384511400d801a 0x3ec11d40258b9a 0x3066ac87f2804f))) (q (q (w 0x137c4588bf70191 0x3ec1328e14818b 0xe601c811881d3 0x3fe160833702e1) (w 0xb4209fc51904f2 0x110c2b141838a4e 0x2cda0f2c5270352 0x744115427995c6)) (q (w 0xb46377842d0012 0xc12183c14d0619 0x1b9418884cd036a 0xc3602e86fe836b) (w 0xcb2192c6db03a1 0x77c4534363849e 0x2fec4ca82ae83bf 0x20da157c3310586)))) (q (q (q (w 0x2bec21243318016 0xd9e33286370c76 0x321b7ce8f0661 0x7ec291850d093a) (w 0x281c1dd400d89b6 0x24f4455889f001a 0x12441f82770586 0x3642086530536)) (q (w 0x1b54157839d1271 0x2104329829b0092 0xdbc0a480d9001a 0x3ba006c95b0662) (w 0x339c41340ef8882 0x452157c0fb0092 0x110462a882f00e2 0x20b21b7c0fb055e))) (q (q (w 0x312c4174389927a 0xe2402488270626 0x20a41b78389903e 0x3400588211082) (w 0x96411181da86df 0xabc22082cd00de 0x20041c4826501f6 0x2084414836f029a)) (q (w 0x20e4420800b001a 0x88e1668e5a801b 0x28ea157ca8b1081 0x25c1a58e291ce6) (w 0xeea1a5ce5b0dbe 0xd2c14d836f9c76 0x11041dc8c2b0a3e 0x29841b380cf0b0e))))) (q (q (q (q (w 0x210442186df097e 0x1bb4077434b801a 0x38f21ccc8410713 0x2384449439d8842) (w 0x1a1c02486ed073a 0x21b421086648747 0x252c3768d191c52 0xbd434380d90746)) (q (w 0xabc41f88410732 0x207a157c34b001a 0x25da1a5c0970052 0x20bc1c388251af6) (w 0x140416680ad0cda 0x2b63768049104e 0x2b468c839d1049 0x20b43768049104e))) (q (q (w 0x3441488410696 0x1b841b3400d855e 0x2b6024889f099a 0x3be07786e11085) (w 0x19674280650779 0x224a077c0ef1081 0x161c1ed886f0616 0x2b426686e1127a)) (q (w 0x21040068049113e 0x28ac6238806815b 0x21ac1df8886855f 0x7fc1cb8151055e) (w 0x2f540678c61077a 0x5fc2cb88fb0742 0x2a3c14e83db06ce 0x30ec5b983f3127a)))) (q (q (q (w 0x3418884cd0dc2 0x3bc05688431082 0x2e41f800b106e 0x1432056cba102fd) (w 0x2b41b740ef8226 0x342638223012e 0x210c53080cf0dbe 0x2152005c8410016)) (q (w 0x6b44b441138936 0x99407d898709d2 0x20e20a8c4db059e 0x210400583851896) (w 0x3154422417f8662 0x21040bf82238882 0x3e437c417f907e 0x1a446d08a630d16))) (q (q (w 0x141442a875b19ca 0x21da14ec4d503ae 0x2262157ce2918aa 0x194c1618313140e) (w 0xabe6748d19055e 0x2c198838509b6 0x291c1c242c39082 0xcc41c282c3055e)) (q (w 0x20e4420800b02fe 0x2a2c437417f907e 0xe240bf42af8092 0x2a3440742c39082) (w 0x224c376816302a6 0x33a426080ad0092 0x340bf82c30662 0x134c1c840ad9082))))))) (q (q (q (q (q (q (w 0x1bb44778a8b03a2 0x2c05682af02aa 0x20fc420800d02fe 0x141416789688017) (w 0xa0c34b400d8942 0x154c60c40ad9542 0x2a0a9c4db0402 0x223a005c8410576)) (q (w 0x26ba0bfc4531b8a 0x1acc059407180e2 0x7840ce82a0855f 0x1dd437b82fb0e9a) (w 0x7d4151836901e6 0x1d6c6a482488577 0x37742cd88b28493 0x41c58684871abe))) (q (q (w 0xaec175824905a6 0x7ca161c1f504ca 0x1e8a0f9c265043e 0x1d7c250849b19a2) (w 0x19c41768b6d0b32 0x47c5598732859b 0xc7416f84d71192 0x25cc00b867904a6)) (q (w 0x99414380d301b2 0x2cdc0fb81e88617 0x25cc143801701a6 0x7c473241e984ca) (w 0x2260448a4683e3 0x149431a8c990879 0x1ad20fbc16d0e82 0x792189c5cd09ba)))) (q (q (q (w 0xc2c1a843318cba 0x8dc69a8dd68697 0x4ae095889e86a3 0x5021b3c3ef1059) (w 0x6ba1b4c00b0056 0x2154619875b158a 0x108c1b341af84ca 0xdc61b8888286df)) (q (w 0xa2a1c2c2c50b61 0x155a0f7c1ef096e 0x99c15fc555057e 0xe4609982870c62) (w 0x21da0f7c1f103dd 0x1fca1cbc0970052 0x171c0f743998266 0xe7663a837083df))) (q (q (w 0x1be2084c6db0211 0x22aa1d0c74f11da 0xf6406443a3803e 0xeee16288b9067e) (w 0x35bc06280f90961 0x21b21dfc67113a6 0x29fa0c1c86f0306 0x1f606488b100fa)) (q (w 0xc441828afd0b25 0x20dc40c865b099a 0xac43b43058dca 0xac43e431190d2) (w 0xac44143d39142 0x14240fb43db9156 0x25cc46780db01a6 0x30dc13286711296))))) (q (q (q (q (w 0x32741d9814a87bb 0x3114344414b8f52 0xbcc2d28d1a87df 0x1fc4540813487e7) (w 0x2c9458081c6826b 0xb1403e43f78ce2 0x219c42a43ff867e 0xac42244139a86)) (q (w 0xac4484421906e 0x34b416b442390f2 0x20d2212cae5126e 0xc2a0dac843036a) (w 0x994692442985da 0x126c1f7804e885b 0x99c6988d4310aa 0xfbe0168838809f))) (q (q (w 0x21d2218c4210015 0xab412a440d881a 0x327431a42ad85e6 0x252c0fa8908887b) (w 0x2c94580897083eb 0x152c4a544418ce2 0x1c44436444392e6 0x35f2223c86f10d2)) (q (w 0x994221842b0dea 0x182c55c89370192 0x1f6c53a898f0482 0x1d943b087bb0ebe) (w 0x11263ad87450eae 0x1aec3018c2116b9 0x79441d445391d2 0x17140f2c4470cba)))) (q (q (q (w 0x32441e845308d7 0x104428d8d7d0886 0x1d6c3a28449075e 0x1e9416b44498ec2) (w 0x6743a687530f7a 0x135c57289650656 0xb5e129831d0616 0x114e088810b0089)) (q (w 0x66c1bf842b0a1a 0x149455c808d14ea 0x104438c874b0f32 0x1d043a38749082e) (w 0x5c069816d03ee 0x99c142828702fa 0x20f200bc6790626 0x5c175813308d6))) (q (q (w 0x182a00bc44905ae 0x23a20bec7db07d2 0x1eb431a86af19f6 0x35244b2817d0762) (w 0x51c00180010482 0x36448484ff02da 0x1edc13284431afa 0x1d5c3b287610f76)) (q (w 0x225a0bec75b0e8a 0x2dfa1f4c8870052 0x904207872d0cee 0x1d943ed86030c0a) (w 0x1aea224c7570f06 0x21a2235c32109c6 0x11c643a886b0be6 0x49e44f8127104d)))))) (q (q (q (q (q (w 0xcc444f80291111 0x11aa198c44707d2 0x171422483af0762 0x1f543c1817d0662) (w 0x5f600b87610eae 0x1d343a887bd0879 0x2b944b2832b033a 0x19e41338253063a)) (q (w 0x21ac1c58466887b 0xe740938879110e 0xa1c42180cf01b2 0x10f419885c5016e) (w 0x5e00b817d04ce 0x1374302841115b5 0x41c58681f30cee 0x20ea05bc5cf05fe))) (q (q (w 0x794508883508ce 0x1aac2fc80b7107a 0x22ca05bc017041a 0x7cc3028d5f078a) (w 0xfa20bec5cf161a 0x17c4508847108ce 0x19dc35d817d0662 0x173c05b82d3040e)) (q (w 0x1aac2fc8017041a 0x3954178894a802f 0x2de13280d9173e 0x31e40dc832b0575) (w 0x5f613289091296 0x34720ccc19912c9 0x2a6c30541f39a46 0x18bc245420d9932)))) (q (q (q (w 0x8342fd85090a6a 0x9040f983b106ca 0x173435986af131e 0x1d5c3b287610f2e) (w 0x23a453a8abe841b 0x46410683070106 0x25cc08e8989006e 0x9246be87371566)) (q (w 0xc743b0875f0eb6 0x5f406d80d30332 0xa1a106c265016e 0x2a2169c26705d6) (w 0xb4c3b0875f14ea 0xbae06c81490a36 0x14d412083c716b9 0x1d843968d2303e6))) (q (q (w 0x24da178c7570eca 0x18c417883218642 0x1d5c6be8783050e 0x105c1a242f185d6) (w 0x45408d803500c6 0x18c08b433198f2 0x18d43d58005017a 0x904305852f000b)) (q (w 0x1d8c198814d0a0e 0x1e9c3b787730e16 0x2ea2198c28918f2 0x13b21c5c86908da) (w 0x14d4290838b0582 0x46c2888057078e 0xf442988004873b 0x1da4389870d00ea))))) (q (q (q (q (w 0x141412087650ed6 0x182c119839d029a 0x24dc19884110b36 0x6e441e8d9302b6) (w 0x19e463c82870512 0x5c10682f104ce 0x162e685c505d6 0xc1c1e7803b0149)) (q (w 0x9040a68b5d00b2 0x1d843968ab903e6 0x1e0c19087570eca 0x1d63af87570dfe) (w 0x47c29d828305bd 0x31dc1a287350bf6 0x752052c2670ee6 0xe2c16081a908da))) (q (q (w 0x8cc0ad85350a42 0x14443058a87078e 0x171405284110b36 0xdfc0468044814b) (w 0x1be438d808d8336 0x1e9c3b8874f0f3a 0x1d2c3cc808c823f 0x1d8c52e808d8e32)) (q (w 0x166c30582410eca 0x534283811f0337 0x1ae405281110216 0x34c03a883d0cf2) (w 0x8342e6800501b6 0x66a052c2eb002e 0x444085811f0822 0x294359898f01de)))) (q (q (q (w 0x1406d80d305d6 0x29600b820d0b9a 0x6a432e846d0ac5 0x47e21585210716) (w 0xd945b0808d0f19 0x42c2fd862f0a6a 0x1434285848b0222 0x24dc4c782db023e)) (q (w 0x20f405283b109ae 0x34c03a82670cf2 0x17142e6800501b6 0xbc2002c017041a) (w 0xa1c31682670626 0x9042978604811b 0x117c3b5863516ba 0x1ad426b8a750172))) (q (q (w 0x1d41338679050a 0x23406980db0106 0x23a203ac2eb0266 0x1b8c189898f05ba) (w 0x1403a84dd0816 0x2622002c017041a 0x252c16180f7133a 0x99406c8e551212)) (q (w 0x27429883d080eb 0x1e9420a860b0c6a 0x2363af872d1a46 0x14d42fd85fd014d) (w 0x122c03d83650c5e 0x1acc357808d0762 0x1c5c3b087970b9a 0x348c05a408d8ebe)))))))) (q (q (q (q (q (q (q (w 0x284302409d8e5a 0x2e431a40a18c06 0x27604e86770d6a 0x1e941fa867b0c69) (w 0x14bc04e83b3081e 0x23402180a10b36 0xf401b8119029e 0x25cc217811d1312)) (q (w 0x1f2c39b873d1566 0x1d7c3ad82491afa 0x34c0cc831d0ec2 0x99403a817d01b6) (w 0x18c40e5820a80eb 0xc0008c7902d2 0x4e405d86f8811b 0x2f640a38059173a))) (q (q (w 0xf2c1e0860b0482 0x138c4d180d9078e 0x1d843ea872d1a46 0xb4c3ad87570eca) (w 0xd408d409d81b2 0x28606c8b9d006b 0x14e2052ca9b0511 0x4f4052863104fe)) (q (w 0x106412080770c16 0x9a4052860a80ef 0x4e437c80990136 0x1dc5ec814700b2) (w 0x121423f848906ca 0x2741d886770d72 0x1edc3cb875b011a 0x1d7c38087170ec2)))) (q (q (q (w 0x36416987570eca 0x1de06c82d30192 0x2fca01ac0350229 0x210c014887908da) (w 0xa62e284710352 0x21e2046ca9b0509 0xa4093409b86e2 0x5c03a85cd00ee)) (q (w 0x2ec09c4029800a 0x2645ce86f90952 0x9045ec814700b2 0x1aec3168d5f1caa) (w 0x3241d983af0d6e 0x1d5c3ad87cb0eca 0x16603b82d30ec2 0x18b413380c90d6d))) (q (q (w 0x16602c8133050e 0x364016843f02fd 0x26c0148059019e 0x1600b800500ea) (w 0x64c63c83751501 0xa61328107063e 0x18a02cc4170471 0xed4316870f18f2)) (q (w 0x40203ac6e31bae 0x1cbc1bb40778006 0x8443048ab90e1e 0x2bac08d80a100ea) (w 0xa402c8149173e 0xa1a014c5cf0106 0x1e8c316877d05f6 0x7843718dd7126e))))) (q (q (q (q (w 0x1ad428384ce80eb 0x26663c862d0c62 0x1c2c08d803500c5 0x2ae204eca810a0e) (w 0x18b433b82870efe 0x182404c809d0d6a 0x78401480750422 0x1d62e780590106)) (q (w 0xee01f803b0441 0x46401b80330441 0xce1a286010076 0x326c30482130089) (w 0xcc088810b0a0e 0x1fa4257879d06fe 0x1e8c1da87a70a6a 0x24dc35d80190c52))) (q (q (w 0x173c04186e31bae 0x114c077403381b2 0xbec1bf808d0d62 0x12bc3ce87a904fa) (w 0xed43d380190efa 0x2af406980d90f46 0x84430286090816 0x1d40198217043a)) (q (w 0x662e781e10106 0x134c04d88d71079 0x173c00c82070d76 0x2a2002c017000a) (w 0xb4c3b08d1107e2 0x25940f240178292 0xa240b68001033a 0x1fdc13387430eaa)))) (q (q (q (w 0xf4c2ee8d110fde 0x37fa000c5c50016 0x1f5c3b385ad0482 0xcac0ce874d0e9e) (w 0xfc44c781e512ca 0x2c1e98001075e 0x99419140018b8a 0x5c00081b904ce)) (q (w 0x1d9420b82408003 0x1f6c3ab86030c0a 0x226200bc51b05a6 0xa540d4888511e2) (w 0x18142af86088033 0x1f5c3b382410067 0xb843a6874f029a 0xa8407b8199033a))) (q (q (w 0x252c15180f30372 0x400b80d51212 0xf6c00c831104ca 0x2ac2000c00b07a6) (w 0x1fac3b382410b5a 0x105c20584110f9a 0x7dc3a087490e8a 0x2bfc16e844312e6)) (q (w 0x36c0698199158a 0x6418882650002 0x600583db07a6 0x6a44428b8101fd) (w 0x20ba00bc2c1052a 0xdba01dc8851792 0x33c01fc03b0056 0x5c18880b702fa)))))) (q (q (q (q (q (w 0xf6c1e980010a56 0xe5c44840018016 0x1161ed809b0056 0x20e08d82e11971) (w 0x23664d820f0b19 0x2344b282110065 0x52417d877b0fce 0x2bdc07b80f30106)) (q (w 0x99410f894b00b2 0xf6c1e980190622 0x2c022800103c2 0xaec0a480828033) (w 0x16457b80f701e6 0x87c484894b18f2 0x14ac00b831104ca 0x41ed83d30032))) (q (q (w 0xfa000c00b008a 0xf6c00080cf01b2 0x21ea000c00b000a 0x3a002c8990056) (w 0x22d200bc179125a 0xb4c05082e108de 0x24241328149016e 0x5f416b80d48033)) (q (w 0x1cc09c40198032 0x1ccc54081230946 0xce0a484ff0106 0xcc15d81691075) (w 0xc7c0c9867715ca 0x640f082ff020e 0x24244a5815b0ada 0x364182401984ca)))) (q (q (q (w 0x441f883d0032 0xce01788688033 0x14b201fc1b51031 0x2e7c01f40738932) (w 0x6401988f301e2 0x20f400586ab107e 0x26a000c8430002 0x2c210800107de)) (q (w 0x454039850c8003 0x23cc46b80f109a6 0xce04b85948033 0x26240c388f11075) (w 0x149c2568016807f 0x2c6328000802f 0x5c5d2892a8003 0x209a039c46d0a4e))) (q (q (w 0x20e06780d91792 0x23621f89291031 0x25e0fa80cf01b2 0x15fc41a40018002) (w 0x23cc078811700ae 0x24a45e3881e8133 0x26406780d913ba 0x361c29940a5887e)) (q (w 0x4052883c8153 0x23c41b40019086 0x2c000808f8256 0xcd42f681ea8003) (w 0x6a423682c1027e 0x60008842814b 0x24dc12987ab0d59 0x35f41cc86ff000e))))) (q (q (q (q (w 0x524079829f107e 0x46c08b8bd71112 0xa1c0de82e90066 0x5846bf815d0c46) (w 0x20c2b489091126 0x2c132845b07a6 0x94c6be8956800f 0x3c42698b9f007e)) (q (w 0x99447988d707de 0xce00080071afe 0x52401d8af717f1 0x994479801901e2) (w 0x114005802b08b6 0x1c019800b08b6 0x2b6a000c0970002 0x2b5c205826918fe))) (q (q (w 0x8dc2e78ddd0c12 0xd540508aeb100a 0x1e5cf814905d6 0x20d40828ba31031) (w 0x23cc0788b9f011a 0x6000883d07de 0x210a00cc02f10d9 0x210c005808f0002)) (q (w 0x26241558c848003 0xbac099403381f6 0x171c48381e903e2 0x2c210826504ba) (w 0x3cc170896a8077 0x52416981f501ee 0x109201fc0d9173e 0x9944a580d50372)))) (q (q (q (w 0xa0c185403f807e 0x59c0b4803f085a 0x97429180790412 0x2c210883b04ca) (w 0xee01d883f0012 0x31c01489b91bb9 0x2bac0f782eb05c6 0xa606c814906aa)) (q (w 0x7bc43680750721 0x300464380cf0e06 0xa440c84cd1252 0x401d843f0b8e) (w 0xa401788348053 0x401d800b0056 0x3c45e287c08053 0x10fc0968b9f010e))) (q (q (w 0x1334643402f8cbe 0xc44381802f105e 0x10fc01d8029005f 0x20dc005802b0002) (w 0x1082014c00b003e 0xee005801f021a 0x1e06c8da5000d 0x1144381866910d9)) (q (w 0x24a42668ba31802 0xa401d80071032 0x10fc005801f0002 0x31c1338b54800f) (w 0x15346848af518fe 0x9bc1e4879116c2 0x2eb42918c7b1826 0x20fc004801902c6))))))) (q (q (q (q (q (q (w 0xa41b4803b000e 0x10fc017800b0002 0xda401d800b003e 0x7c41b80010052) (w 0x7c04d40018016 0x6600583ef000f 0xafc61485d10701 0x1d5c3a6875f0f3e)) (q (w 0xbe4dd88868053 0x154408b803714d5 0xc32014c0290e3e 0x45408d803501ea) (w 0xfe01584068077 0x642180010031 0x326451185fb14a1 0x18d43d48c9d0936))) (q (q (w 0x1d140b687b90006 0xb1410c81e3059a 0x252c4848265067e 0x262200cc67105fe) (w 0x9241c28ab3006e 0x1d64a58219058a 0xc63c814b1a01 0x78c00c87ef00ea)) (q (w 0xcfc16282190eae 0x19c417f894b04ca 0x26441b40038002 0x2942001c003107a) (w 0x22c449b82150a06 0x1ca403b401994fe 0x2a0404e8035022a 0xf0c51180590a0e)))) (q (q (q (w 0x6406485cf092a 0x16619f82c50ce2 0xd74174869907b9 0x1a1c33185f90de2) (w 0x96400586ab0a02 0xcac18d83071012 0x262401b8119028a 0x314c4b7407581ee)) (q (w 0x1d8403a8bbf1076 0x1d9407b83070482 0xbfc2148c370eae 0x294c41b40758ce2) (w 0x52c31a8521107a 0x26240c38075107e 0x78c3ad80f70fde 0x99406982490eae))) (q (q (w 0x19c417f8429186e 0x400180cf01b6 0x15fc0368a9e8007 0x20f441b883511e6) (w 0xb1426440038006 0x1a645de8d3080db 0xefc22580c90f4e 0x19c438289d30626)) (q (w 0x136c458806d01b6 0x295c04040759462 0x97a03bc4db05ca 0x1d403b89630226) (w 0x3134458870500da 0xc03884db1462 0x2082001c0010ce2 0x922038c82f0056))))) (q (q (q (q (w 0x108203acac50656 0x4fa040c00b0006 0x5cc4d5407380e6 0x16dc041c0a5027e) (w 0x1cc41a4087905e 0x21840438073908a 0x20441e850112b6 0xe12001c0010006)) (q (w 0x148c63c807900c6 0x1e661b826504ba 0x1e4040c0091075 0x13fc044814d107e) (w 0x1d6c3b0875f0e0e 0x99412e842d0dfa 0x2c2108429186e 0x21e22a8bc280f3))) (q (q (w 0x162044c009107d 0x11ec014405980f2 0x20fc004883b0a46 0x1e419f82c500b2) (w 0xa600080030ce2 0xf6428380410071 0x5b469880c905c6 0x2a042cc87470df2)) (q (w 0x274c1e1864f14ea 0x19c42e388b913da 0xed42d180ac8073 0x3243b08091126e) (w 0x21b4291847b057e 0x2cb2020c6711a66 0x3c4fc8103024a 0x164441b830112a2)))) (q (q (q (w 0x2154250804e80b3 0x16443683f30082 0xe441f80091032 0xa406780db01a6) (w 0x19c4699807912b6 0x2c21080010006 0x86424d88ce8053 0x36c25786f9076a)) (q (w 0x22c4382815100da 0x34cc51884db059e 0x37a201cc6710b16 0x136428284a101be) (w 0x13a40d68787035e 0x26240ca819704ca 0x3722020c03901f6 0x11842ab850d041e))) (q (q (w 0x18c43b08c290b96 0x4c145828905e6 0x46c01a87551a7e 0xd616289f3022a) (w 0x472027c4a10f41 0x10e4339848b059e 0x339468e405989aa 0x1d8c120804f00b2)) (q (w 0x1d843af86fd0e6e 0x326c660828680f3 0x172c16285090906 0xb0412c8966811b) (w 0x2c33185b71002 0x6dc401400b8d0e 0x53419488350582 0x2344e482e90072)))))) (q (q (q (q (q (w 0x7ec162814d00f2 0x2c020803512b6 0x1e404689c905d2 0x7ec2fc895b0a02) (w 0xd40a68145058a 0x400180290082 0xbcc2d082548017 0x382a005c0010016)) (q (w 0x358408c837d0c5e 0x36c4f98d3f095e 0x34234403581a6 0x25a2006c1ad0a0a) (w 0x388c4f384af1a96 0x42c0d680d301b6 0xbcc34b408f806a 0x23c2e5807919ca))) (q (q (w 0x42c0d6800d10aa 0x2c06d8035029a 0xa40fd800112b6 0xf94287400b8006) (w 0x18c4614403589b2 0x4c287828908c2 0x77469f87af0836 0x126c027876f0eaa)) (q (w 0x45407c811b0942 0x36841444079806a 0x17602e801301ba 0x17469f87811971) (w 0x144426a8461158e 0xe401a80790a1a 0x3d407c811b058a 0x20fa02ec041022a)))) (q (q (q (w 0x5a424840798102 0x246027831700f2 0x1d342aa85d50ead 0xdec4568bd10c5e) (w 0x141413d82cf0122 0xab402e82c50082 0x560b480148083 0x18c1348347017d)) (q (w 0x117408b80151972 0x561be84d508c2 0x106c02c87310f61 0x54285856516b6) (w 0xb1401c895b158e 0x2cec1254015855a 0x204291801500c7 0x1740a6883f0082))) (q (q (w 0x34fc1834015855a 0x2b62020c0db095e 0x10655b8041009e 0x34fc3178e0b0231) (w 0x13c4b484af1ac2 0x34c06d84a10936 0x1594040405d806a 0x143428884d516b6)) (q (w 0x20fc01a804100ba 0x168c4b44035802a 0x20fc0408ac7015a 0x10642a80d301b6) (w 0x10202ec349185d 0x174040852300c6 0xd408581ad001a 0x20fc01c801501b6))))) (q (q (q (q (w 0xc01480010016 0x2e01688368007 0xba00ac0031072 0x123c4494029805a) (w 0x45c0788183010e 0xc6c3a2816d0026 0x56c3388c6b0f4e 0x18cc2538d670b2e)) (q (w 0x2a4c4678d1b0d32 0x26bc06282f5139e 0x5a009c2ad058a 0x20d440c883b0982) (w 0xbe4d7883d08da 0x45c07c80f50df1 0x182c120803b013e 0x1d6c37e85650ec6))) (q (q (w 0x33446fa8ccd0ebe 0xab42cc8b6d126a 0x3140178671058a 0x4c15682c5135e) (w 0x20c43540139072 0x2262017c8891122 0x21c0c188930212 0x9540ad85970b32)) (q (w 0xd62fc82f51526 0xee6bd83251089 0x26bc009802f006a 0xbe01888348027) (w 0x4c4d780359072 0x336415788a28027 0x134c1cf8b0a8083 0x5c2a4817108b2)))) (q (q (q (w 0x20d440c82c10982 0x1046bd883d08da 0x36406d80cf1072 0x400180150026) (w 0x167c3e48746802f 0x3a44b9869302da 0x30d4240862b13a6 0x85c65982b3035e)) (q (w 0x99466c80fb1312 0x20f403988188083 0x36406d80170082 0xc00a801301a6) (w 0x107416840178002 0xdc08c81451072 0xc7418f89891a92 0x1a1c66c80fb186e))) (q (q (w 0x29c0a7404188b6 0x1da439f807b0486 0x12ac3e387cb0e2a 0x1a4c20983cd07ce) (w 0x11a417e80e900ea 0x10c08c84810c56 0xdc01e81af186a 0x1044c482171966)) (q (w 0xd41328cd901f6 0x3640698017107e 0xc000801301b6 0x13a413c4013802a) (w 0x14fc6628c37063a 0x19c41328cd901f6 0x18c42748de0802f 0x1d841dd8d5708c2))))))))) (q (q (q (q (q (q (q (q (w 0xed42588745095e 0xf0c71185990f4e 0x171c52389d30c9e 0x4c433888b902ca) (w 0x5e00b8035002e 0xd615680e91295 0xc9c25583af0825 0x297425787830f96)) (q (w 0x6540d7842b006a 0x27442748989032e 0x99466c80fb0a7e 0xfac2728464806b) (w 0x18cc24f84a71b9e 0xb044e78a5b04c6 0x21c44c8981006f 0x9540ad85970b32))) (q (q (w 0xec2fc82f51526 0xf600b80351072 0xbc448803710d5 0x35ec6d884b4806f) (w 0xbc448886b0652 0xd401e883f006e 0xec41c402f802e 0x4c00b802f01b2)) (q (w 0xe0018001002a 0x207c009c1550649 0xe0a00ac03110ee 0x10e46b7846301f2) (w 0x86200bc3b309be 0x6f40ae402f89e2 0x277c10c4035870a 0x11041228c130926)))) (q (q (q (w 0x20e457a883b02c6 0xde162883f0012 0x9a405e83bb184d 0x1e7437c81150702) (w 0xf0c26b8a810a0e 0x125402f805b1446 0x6406483f70b9e 0xc4c51b82c5055a)) (q (w 0xde01b88390ce2 0x3243af85a31a41 0x58c220822f1a62 0x20ea01dc6711076) (w 0x2441c803b07e6 0x86c166403d907e 0x10633889d3152e 0x151a00cc0c90031))) (q (q (w 0x350c24c815b0b2e 0x342a02ec8551a62 0x173c02d8a230786 0xdb402e801907ee) (w 0x274c43c804110f6 0xec41c40418ce2 0xf44e98041177e 0xdc06780db01a6)) (q (w 0x95c71840378ce2 0xee132868b0986 0xbe1a58429005d 0x246bf803b1075) (w 0x35fc01a8908807b 0xd6132868b186e 0xd4017802910f1 0xdc61b8d7f0076))))) (q (q (q (q (w 0x2e000800b0006 0x35fc61b802f0069 0x3142d182b08053 0xfcc1178d3100fa) (w 0x21b2017c1630882 0xbc41f80090062 0x1bfc02f83a0805f 0x1d6c45c87bb15c6)) (q (w 0xb14036875f0ec2 0xd633889d31ab2 0x138403083c316b1 0x2fdc1a885cf092a) (w 0x274c16280c5006a 0x35a46eb40358ce2 0x29446728283046e 0x126406283e3119e))) (q (q (w 0x269c5f2805d077a 0x33c482883b06da 0xbc4e981fd006a 0xcf2017c5010ce2) (w 0xcc6bf8c37063a 0xc000802f19b2 0xac403e402f8016 0xab422087d90b46)) (q (w 0xe41ff4035858a 0x20fc01a858f1462 0xcc15682c5018a 0x1d6c0c886f8806b) (w 0x11041f98d3100fa 0x222c004888702c6 0x5a01bc0d301b6 0x1c1409a89630f3a)))) (q (q (q (w 0x313426d803900ee 0xda00bc6711462 0xd400b888b007a 0x9842fe8d5a802f) (w 0x4446a181ad08d2 0x1b400c82cf0216 0x313426d8029168a 0x274c41c81d71462)) (q (w 0xbc00b80250ce2 0x2e00180010016 0x5e3c2862d13a5 0x5200cc00b0861) (w 0x91454982f301d2 0xc000807902c6 0x2e3200ac00b0032 0x56c24c859705f2))) (q (q (w 0x3645498a5b04aa 0x7f441d881906da 0x5400180010eba 0xad41a182b88053) (w 0x147c269846501e2 0xcc41a81551616 0x192421b80cf1622 0x2e345f28c870c76)) (q (w 0x269c61580290982 0xc0fe883b06da 0x5600a80010032 0x2004014c1570649) (w 0x2a1c25e402f905e 0x8d2019c16314ee 0x26f40e48b6f0df2 0x20e44018061029a)))))) (q (q (q (q (q (w 0x206436c832916f6 0xcc17482f301d2 0x2a4c6098d31108a 0x2c001800102c6) (w 0x20ec41f80150032 0x22fa019c83f0012 0xa146e1810b0a0a 0x17f434b40358516)) (q (w 0x304085808f001a 0xd40b08017046e 0x234060400d83ae 0x20f40eb80171392) (w 0x5c0068540806f 0x20f40eb803502c2 0x33c069811100ba 0x56c4d5836d006e))) (q (q (w 0x20e441d81d7006a 0x6400a803303fa 0x3392006c0010006 0x13c39a869100b2) (w 0x18c447e876103c6 0x7ec4ad80170c5a 0x2aa46cd81c6806b 0x356408b80f50df2)) (q (w 0xed455c8d62806f 0x48421d80be8073 0x6b401c8739062e 0xa2401b81c1021e) (w 0xd60fd80350d16 0x10c23484d90539 0x71411b8aa9182a 0xa0c08581110392)))) (q (q (q (w 0x366a01bc0db01a6 0x329201cc1c90742 0x18cc01c805f021e 0xe66ac8c130512) (w 0xe40ad89ab1079 0x256c00b8d59006a 0x75c41d803703ae 0x3400b80e905da)) (q (w 0x5401981fd1072 0x400180190016 0x15c4533869e8003 0xe000852706da) (w 0xadc54483fb153d 0xea2005c65f04e2 0x73422a838d00ce 0x13aa006c00106da))) (q (q (w 0x11544ac81ed058e 0x56000884302ee 0xdb422a8e070449 0xccc15e827102ee) (w 0x2bd440140178002 0xdb40e680cf00ca 0x660008bbf17ba 0x194405804b187d)) (q (w 0xdb40e680cf01d6 0x40168bbf17ba 0x6600a88430032 0x210400c81411085) (w 0x34e416c84588067 0x133407583151252 0x133407588c50002 0xb2433640358002))))) (q (q (q (q (w 0xde00086dd0b02 0x2f6c72d828d1815 0x381c0c240398002 0xe1c165817706da) (w 0x62c40f403b8002 0xdb434f80350812 0x311c26d82810002 0x203a01ac5870002)) (q (w 0x21bc0cf80fb1326 0x161c34f82811d0a 0x4024803506da 0x63c5a1880a806b) (w 0xa04742886b033e 0x22241b685870d3e 0xe402480351116 0x20dc00a80370002))) (q (q (w 0x5642180330032 0x67c52c8cf3102d 0x161c34f8e850c9a 0x240c7800106da) (w 0x193443b40198076 0xd600085870502 0x228465e86c91c79 0x5402480350032)) (q (w 0x1a7a00ac0331086 0xdb422a89a71856 0x3443f40198002 0x165c32740338012) (w 0x5dc00a85c7010e 0x11545e040358002 0x5dc2958035001a 0x3621080010066)))) (q (q (q (w 0xce13a80e50521 0xd600082c70725 0xde07d815307d9 0x2d144c3859d18b5) (w 0x3ec01284db0476 0x33c0a68de8804b 0x11540ec84f71002 0x5dc01a82c706da)) (q (w 0x351c1ad40398002 0x3a7406b811901a2 0x407d81490a36 0x22400680390077) (w 0xf5c02a83a6801b 0x5ec1b585c1066e 0x26ac4ac8647058e 0x1a1c1b68455010e))) (q (q (w 0x17e40bb829b002a 0x64044800d0002 0x660008032801b 0x36b2006c00d1081) (w 0x10ec1368c8307d6 0xce07d879d0df2 0xe600080eb177d 0xf64138b210899)) (q (w 0x7e45988c2518d5 0xf42528aeb14a2 0x1db428e87c50072 0x22400a86710a56) (w 0x1e6c1d6403d87de 0xb943188757054a 0x193c2ad85570b42 0x22e42e3831d063e))))))) (q (q (q (q (q (q (w 0x2062020c87d031e 0xf41f781490072 0x108400a80890082 0x17e434380028073) (w 0x3401c80150112 0x3ec0978c848073 0x31743828cda807b 0x3ec100898709b6)) (q (w 0xc41e40418ce2 0x2242fc86870087 0xe40068015010a 0x4411e826a8097) (w 0x3ec0c780930b96 0x2fa41ef81428023 0xdb42b8854312da 0x3ac29380150d0e))) (q (q (w 0x20f44db83090002 0xe400688650022 0x12c04485f9002a 0x2d942f2404f8002) (w 0x25b457383df0aba 0xdb42b88a670a86 0x20f4293804f1002 0x1a1c01d88650022)) (q (w 0x12c00a8039001a 0x4600080890bf2 0x1cea027c0010e45 0x45c02f814f0066) (w 0x9b45a1804f1bd2 0xce07d818f142a 0x228441380131111 0x5434380330006)))) (q (q (q (w 0x262c13540038bf2 0xa942e5862d0d42 0x3ec0c78093054e 0x4400180430027) (w 0x12c00a80390d0e 0x210400680890bf2 0x436d81b28007 0x4600081e6801b)) (q (w 0xaa2001c0031069 0x146c1a68b6f1342 0x5a01cc14914e2 0xfec00c800f034e) (w 0x40bb8271057a 0x660088002802f 0x2e41b80010015 0xa011c0010045))) (q (q (w 0xe440c400b8016 0x8c41f8015002e 0xc00580191072 0xfec029800e8017) (w 0x170c13885e31512 0x269c615800106da 0x1612001c00b0006 0xc00a86870592)) (q (w 0xa3a001c0090002 0x414840098002 0x5600082928017 0x2a2200bc0010591) (w 0x414b40198002 0x10e00082988047 0x392025c00101d5 0x4076404f8002))))) (q (q (q (q (w 0x156000816a80a7 0x9ca02cc00104e1 0x40f6405b8002 0x17e0008a0880bb) (w 0x139a031c0010989 0x428a406d8002 0x1d6000851680e7 0x111200ec0010039)) (q (w 0x42b340778002 0x1ee000856a80f3 0x15f203ec0010ae9 0x42d340818002) (w 0x21e00085aa8107 0x382044c0010e41 0x4181408d8002 0x2460008226811f))) (q (q (w 0x176204bc0010b79 0x42ed40998002 0x27e0008bae813b 0x1a2050c0010735) (w 0x418740698002 0x29e000841e814b 0xd4a056c0010b69 0x418440b58002)) (q (w 0x2e600080cc816f 0xe5205dc001058d 0x40ba40bd8002 0x306000816e817f) (w 0x1fa062c00109f1 0x4128407f8002 0x32600084d0818f 0x109a066c0010675)))) (q (q (q (w 0x407340d18002 0x34e05b80148003 0x35611e82370ebd 0xd8206bc4231119) (w 0x2dc0aa835f06c6 0x1dc00740d98db6 0x14c00740778132 0x1b942df404f809e)) (q (w 0xc02e807b0d4e 0x113c5ff87c080f7 0x21c04080c100f6 0xcdc4fd84750d3a) (w 0x2ec02e809911ee 0x2ec1ea408180fa 0x1004123823081b7 0x1a045f084fb03d6))) (q (q (w 0x74a03dc07b0cfe 0x37605d824f0182 0x194123815906ad 0x21c173844f03d6) (w 0x10fc502863d17c2 0x20402880dd11ee 0x4a419b807d001e 0x2ec02e80990972)) (q (w 0x73c11881ea80cb 0x113c05e804300b6 0xfe420083ab074a 0x23dc03d87c100ca) (w 0x20402880dd009a 0x26419b807d001e 0x312026c0bb00ba 0x14602e825b0dca)))))) (q (q (q (q (q (w 0x3c032c0bf0085 0x19c0d180da80f7 0x3340688076810f 0x33605d80590cbe) (w 0x4540678a990179 0xc6c41a88190292 0x2f74040804d01e2 0x2ec05680cd0d56)) (q (w 0x14c032404d9086 0x20c41f4053801e 0x20ec03c80870932 0x5402d80c103d6) (w 0xd405f800f0096 0xc05d80b7011a 0x10d441e40659032 0x168c46b87a30ebe))) (q (q (w 0x135c26e82f705de 0x233c528883b09a6 0xc25281490a1a 0x1960668065106a) (w 0x13203cc09900f5 0x12c069404d80ca 0x14e04c805280cb 0xc00e804d1071)) (q (w 0x38340ed404d9072 0x11b427e81ab0b8a 0x13441b407b80ce 0x16c04381ea809b) (w 0x2dc03280790182 0x16e05d804b006a 0x76c1148a2d011d 0x68420e806f0672)))) (q (q (q (w 0x1b9412d80bb0d56 0x1b40c0405180a2 0x284028815880db 0x8405d804d09b6) (w 0x96c421805d0dca 0x227a010c0bb00b6 0x54c44e4051810a 0x14607d8051003e)) (q (w 0x3ec0288577008d 0x1034439404789b6 0x84023806900a3 0x86026845b107e) (w 0x8601080370099 0x28c01080691069 0x21b400883728043 0x1c145dc40378006))) (q (q (w 0x136c66886991262 0x210a023c5990ce2 0x61202dc04d0cc2 0x1a602e86e100e6) (w 0x2ec2fc8027113e 0x21d2013c0030092 0xc05d806904ee 0x17e4026805b004e)) (q (w 0x3543f240278042 0x6341c18e630f3e 0x261c23282531706 0x311c26d820118b6) (w 0x209c0a486c501f6 0x311c449889f0122 0x16c02480270bf2 0x9e001804d0042))))) (q (q (q (q (w 0x136c44f847d10e9 0x2c72034c0170092 0x1a402e86e100e6 0x13402d8017004e) (w 0x9e00180210bf2 0x960268021004a 0x2cc24d85cd0081 0x9462384db013e)) (q (w 0x960268021004e 0x1340128047006d 0x8641c80270042 0xc41d4025805a) (w 0x2dc1268a0a804f 0x96c05d86ef02aa 0x960128836806f 0x116c28080071085))) (q (q (w 0x1cb461287d2800f 0xf8441a8027086a 0x19c429183fd0262 0x10601280271ade) (w 0xc6c0d2805f06b1 0xf422b88bb00ae 0xdc3778819107a 0x10441a825b0042)) (q (w 0x8201bc0251ca6 0x1c01b80318062 0x210401280210176 0x940038020806f) (w 0x8c1018180808f 0x323440c40018002 0x55c2bb822a8047 0xf403088030866)))) (q (q (q (w 0x116c355883d0046 0xc01086ef0d0e 0x947298041106a 0x40a140238062) (w 0x11a000c0030096 0x8e42080370046 0xc6001806d0015 0x77a011c0a30045)) (q (w 0x8c41f4007800e 0x14c23684fc8047 0x265c1a740378176 0x140451387c30112) (w 0x19c46fa8cd10042 0xb5401180470b32 0x166468d80fb1ade 0x9601280470046))) (q (q (w 0x171c012803710dd 0x346c174864f0b8a 0x11c01180270b32 0x960128026806f) (w 0x12c0aa8b350001 0x94513881f0003 0x1a645b682e90932 0x8c0108037004e)) (q (w 0x19740544025808e 0x69c060804b104e 0x16403b8009002a 0x289c32785c70582) (w 0x9c2cc8d1b05d2 0x2601280470046 0x6c45068dd90a6d 0x1d432e807702b6)))))))) (q (q (q (q (q (w 0x16400888270032 0x94513864f0b8a 0x1a6417485990da2 0x8c0238009004e) (w 0x8c55a883c8013 0x260048840802b 0x8e00483890041 0x605b84c10001)) (q (w 0x1240118015004d 0x14a00ac8350012 0x2a2c010402381a2 0x362a004c0150012) (w 0x316c234818706f2 0x5607d80af09a6 0x2112010ca83137d 0x31c19640258012))) (q (q (w 0x1fc02980c500ce 0x96c36c80bb083a 0x108201bc83f004a 0xedc041403d8012) (w 0xd4025864902b6 0x206201ac0bb00ca 0x6c02a40418076 0xc645748aa10e92)) (q (w 0x207c0a484a513e6 0x9c2cc80350082 0xdc01e801f1086 0x2ba405c40419082) (w 0xba40ad8042808f 0x10e2cc832f04de 0x33c0418137065d 0x210c01a88868093)))) (q (q (q (w 0x2ec0128b7301b2 0x10441c40358006 0x1e003809a8097 0x31dc59d85c90c05) (w 0x6c023849f094e 0x148c5ba826f1bf2 0x22c03d401b8b32 0x25c0078337071e)) (q (w 0x82007c46d016a 0x195400784990a26 0x254192801b10fa 0xac002831100e2) (w 0xc00486db0176 0x10c0658826800b 0x45418d80cf120a 0x1b6c4008cc917de))) (q (q (w 0x452007c0fb001a 0x6e19281450092 0x1401380fb001e 0x12c00388350176) (w 0xac01b8041006a 0x18c457b4005804a 0x16643c7813b069e 0xbbc6bc400f8012)) (q (w 0x1600288408043 0xb0432c809d0045 0x241118025000a 0xa9c6ab826a800b) (w 0x218c0028009031e 0x2394049854f1076 0x15dc011c83d031e 0xc002801d01f6))))) (q (q (q (q (w 0xac00a80228057 0x1400e80fb0db2 0x20e401288350006 0x1f44f84015907e) (w 0x18c04e804f0062 0x8e00280590032 0x200a00ac025002a 0x25408c806102ae)) (q (w 0xb436b81d1028a 0x54012883f000a 0x35a00ac0250046 0x140018009003a) (w 0x1ed42d78602803b 0x8dc11f80d51a22 0x8e00280090b32 0x1ca015cc650039))) (q (q (w 0x101407186c30682 0x1ac05580b10806 0x2944328813033e 0x8b4630820503fe) (w 0x174053867d15de 0x223447588a70772 0x116c028802b1152 0xc00a85f9003a)) (q (w 0x1da015c009000a 0x210c02e8845013a 0x2401580590032 0x16a42088c768057) (w 0x542cc896f1bfe 0x2d5c07e402d800a 0x6ec64289750386 0x8dc135818d037e)))) (q (q (q (w 0x1664007802d047a 0x1400a80fb035a 0x10ec33a402d8012 0x57c29880c91a22) (w 0x1b4c6ff800f0312 0x8fc5a18a8d190a 0x542cc80fb00c2 0x20e2018c0050012)) (q (w 0xac013801d005a 0x1403084b2805b 0x2b146c680c2806b 0x166411e82370046) (w 0x8e0028009002a 0x182c2d485650e39 0xd400780231bfe 0xec0098021001f))) (w 0x540138599005a 0x1400e80fb0056 0x2092011c8350012 0x16c0030022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100780585),(1,229),(2,40),(3,1117016417008320608),(4,127),(5,101167016476820),(6,140202833543313),(7,1393950400484659209500309957259994159758155798),(8,1499293),(9,311998673001206865688713830429),(10,112),(11,2039993),(12,1515703),(13,631417428901862094297352085526),(14,16644833366),(15,16979533911),(16,68726724976669),(17,16644833462),(18,254),(19,100),(20,17114603665),(21,16644833404),(22,12281741340),(23,1013395686521274384),(24,37782695453659593269542929),(25,34155954865785855027781660),(26,1946337297),(28,4612194978517433524253),(30,991318),(31,118205956694112),(34,567521730890563670),(39,1220742),(40,1117010367546884150),(44,1499315),(59,103366442500230),(78,17114259591),(402,17114603680),(435,963856090486743068),(465,1143983582907146327),(695,851271047671849061),(1180,17114800312),(1767,1148519072331612183),(1833,12214525975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x13c03b856f0015 0x44417809d0017 0xb400480590032 0x5401c8011802a) (w 0x64005402d800a 0xb44488887013a 0x8c02c802b002a 0x2e0048003003a)) (q (w 0xd9c01a80291029 0xe8c028800101f6 0x1404022845b003e 0x7600480050016) (w 0x207c0198031005d 0x5400585010002 0x24013803d003a 0x4c0074001800a))) (q (q (w 0x2c280887701f6 0x166401e80010042 0x1400e8015004e 0xd440140058012) (w 0x1419281571ca6 0x601e800b0002 0x2032002c501000d 0x22640068dcf006a)) (q (w 0x24001801900b2 0x946e7801a8007 0x1400c80110006 0x2c2808015007e) (w 0x2104004800100b2 0x400b89388003 0x4a 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h58 h59 h64 h79 h96 h100 h106 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3896,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u101 Z1998 101),Z2875⟩,⟨⟨Z287,Z4130,Z287,Z287⟩,Z1296,(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨(R Z538 u15 15),(R u96 Z1530 96),Z2435,Z3326⟩,⟨(R Z932 u81 81),(R (R Z1787 u33 33) u36 36),Z2684,Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3951,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R u100 Z2044 100),Z2908⟩,⟨⟨Z373,Z4153,Z373,Z373⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R Z3205 u122 122)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1574 u15 15) u32 32),Z2488,Z3415⟩,⟨Z967,(R u100 Z1860 100),Z2768,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3978 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1203 u32 32),(R u121 (R u106 Z2096 106) 121),(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R u96 Z1425 96),(R u106 Z2368 106),Z3260⟩,⟨Z710,(R u96 Z1638 96),Z2586,Z3488⟩,⟨Z1001,(R u37 Z1906 37),(R Z2803 u117 117),Z3706⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4043,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1231,Z2188,Z3050⟩,⟨Z491,(R u85 Z1475 85),Z2399,(R u96 Z3303 96)⟩,⟨Z897,(R u96 Z1658 96),Z2641,Z3525⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),Z2838,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),Z2011,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3166⟩,⟨(R (R Z560 u76 76) u79 79),(R u96 Z1538 96),Z2450,Z3352⟩,⟨Z941,(R u100 Z1798 100),Z2688,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3957,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u100 Z2050 100),(R u57 Z2923 57)⟩,⟨⟨Z400,Z4166,Z400,Z400⟩,Z1370,(R Z2350 u42 42),(R Z3210 u122 122)⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1578 u15 15) u32 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3425⟩,⟨Z971,(R (R u100 Z1868 100) u108 108),(R Z2776 u53 53),Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),(R u96 Z1433 96),(R u106 Z2372 106),Z3291⟩,⟨(R u12 Z790 12),(R u96 Z1642 96),(R Z2592 u122 122),Z3496⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2812,Z3747⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u106 Z503 106),Z1500,Z2409,Z3307⟩,⟨Z903,(R u100 Z1750 100),Z2645,Z3548⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),Z2842,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),Z2025,Z2890⟩,⟨⟨Z333,Z4140,Z333,Z333⟩,(R Z1336 u122 122),(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z576 12),(R u96 Z1542 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3372⟩,⟨Z946,Z1808,(R u100 Z2692 100),Z3635⟩⟩,⟨⟨⟨Z87,(R (R Z3963 u15 15) u79 79),Z87,Z87⟩,Z1180,(R u100 Z2056 100),(R u57 Z2927 57)⟩,⟨Z405,Z1389,(R Z2355 u42 42),Z3227⟩,⟨Z684,(R u96 Z1586 96),Z2551,Z3443⟩,⟨Z982,(R u37 Z1875 37),Z2791,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3028 121)⟩,⟨(R u12 Z460 12),Z1447,Z2379,Z3295⟩,⟨(R u96 Z817 96),(R u96 Z1649 96),Z2610,Z3503⟩,⟨Z1029,(R Z1931 u166 166),Z2823,Z3755⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4061,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1265 121),Z2215,(R u57 Z3106 57)⟩,⟨Z512,Z1517,Z2416,Z3311⟩,⟨Z921,(R u100 Z1754 100),(R u100 Z2676 100),Z3557⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),(R Z2854 u117 117),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3940 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R Z2033 u36 36),Z2901⟩,⟨⟨Z365,Z4147,Z365,Z365⟩,(R Z1340 u122 122),Z2329,Z3187⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1551,(R Z2483 u108 108),Z3382⟩,⟨(R Z957 u17 17),(R u100 Z1850 100),Z2764,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3972 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1192,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨(R u1 Z415 1),Z1393,(R u106 Z2361 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z693 u142 142),(R Z1605 u79 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3449⟩,⟨Z989,(R u101 Z1891 101),Z2796,Z3697⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4034,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u96 Z1225 96),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3038 121)⟩,⟨(R u12 Z471 12),(R u21 Z1458 21),Z2387,(R u96 Z3299 96)⟩,⟨(R (R Z825 u76 76) u79 79),(R u96 Z1654 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3519⟩,⟨Z1039,(R u101 Z1936 101),(R Z2829 u53 53),Z3767⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4124,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u121 Z1277 121),(R Z2220 u108 108),(R u57 Z3118 57)⟩,⟨(R u12 Z521 12),(R Z1521 u32 32),(R Z2431 u79 79),Z3321⟩,⟨Z925,Z1765,Z2680,Z3601⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),Z2859,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3897 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,Z1305,(R u37 Z2284 37),(R u121 Z3143 121)⟩,⟨Z554,Z1533,Z2437,Z3327⟩,⟨(R Z933 u81 81),(R (R Z1788 u33 33) u36 36),(R u100 Z2685 100),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2045,Z2909⟩,⟨⟨(R Z374 u136 136),Z4163,(R Z374 u136 136),(R Z374 u136 136)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,(R Z3206 u122 122)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1575 u32 32),(R u57 Z2490 57),Z3417⟩,⟨Z968,(R (R u100 Z1865 100) u108 108),Z2770,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3979 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1204 u32 32),(R u121 (R u106 Z2100 106) 121),(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),(R u96 Z1427 96),Z2369,Z3261⟩,⟨Z723,(R u96 Z1639 96),(R Z2588 u122 122),Z3489⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R Z2804 u117 117),Z3742⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4046,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨(R u106 Z492 106),(R u85 Z1478 85),(R Z2404 u15 15),Z3304⟩,⟨Z898,Z1712,Z2642,Z3545⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,Z2839,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,Z2019,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4137,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3167⟩,⟨(R u12 Z566 12),(R u96 Z1539 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3353⟩,⟨Z943,(R u100 Z1799 100),(R u100 Z2689 100),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3958,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2051,(R u57 Z2924 57)⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,Z1373,(R Z2351 u42 42),Z3211⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1580 96),Z2541,Z3427⟩,⟨Z972,(R (R u100 Z1869 100) u108 108),(R Z2777 u53 53),Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1216 96),(R u106 Z2148 106),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z446 65),Z1435,(R u106 Z2373 106),Z3292⟩,⟨Z792,(R u96 Z1644 96),(R Z2593 u122 122),Z3498⟩,⟨Z1024,(R u37 Z1912 37),Z2813,Z3749⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4056,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1248 57),Z2209,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u106 Z504 106),Z1506,Z2411,(R u96 Z3308 96)⟩,⟨(R Z904 u17 17),(R u100 Z1751 100),Z2646,Z3550⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1969 37),Z2849,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1132 21),Z2026,Z2893⟩,⟨⟨Z336,Z4141,Z336,Z336⟩,(R Z1337 u122 122),(R u101 Z2316 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1544,Z2465,Z3373⟩,⟨Z953,Z1811,(R u100 Z2693 100),Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3964 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1182,Z2057,(R u57 Z2928 57)⟩,⟨Z406,Z1390,(R u106 Z2356 106),Z3231⟩,⟨Z688,(R u96 Z1588 96),Z2560,Z3445⟩,⟨(R Z983 u81 81),(R u37 Z1879 37),Z2793,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1222 96),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3029 121)⟩,⟨(R u12 Z462 12),(R u21 Z1449 21),Z2382,Z3296⟩,⟨Z818,(R u96 Z1650 96),Z2613,Z3505⟩,⟨Z1036,(R u101 Z1932 101),Z2824,Z3756⟩⟩,⟨⟨⟨Z262,Z4062,Z262,Z262⟩,(R u121 Z1268 121),(R Z2217 u108 108),(R u57 Z3111 57)⟩,⟨(R u12 Z515 12),Z1518,Z2420,Z3317⟩,⟨Z922,(R u106 Z1755 106),Z2677,Z3559⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),(R Z2855 u117 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R Z2034 u36 36),Z2905⟩,⟨⟨Z366,Z4150,Z366,Z366⟩,Z1341,Z2332,Z3192⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1553,(R Z2484 u108 108),Z3384⟩,⟨(R Z958 u17 17),(R u100 Z1851 100),Z2765,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3973 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1194,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨(R u1 Z417 1),(R u96 Z1421 96),(R u106 Z2362 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z694 u142 142),(R u96 Z1634 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3471⟩,⟨Z990,(R u101 Z1895 101),Z2797,Z3701⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4040,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u96 Z1226 96),Z2170,(R u121 Z3039 121)⟩,⟨(R u12 Z473 12),(R u21 Z1461 21),Z2388,(R u96 Z3300 96)⟩,⟨Z883,(R u96 Z1655 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3521⟩,⟨Z1040,(R u101 Z1937 101),(R Z2830 u53 53),Z3769⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1282 u81 81),(R Z2221 u108 108),(R Z3129 u53 53)⟩,⟨(R u12 Z522 12),(R Z1524 u32 32),(R Z2432 u79 79),Z3322⟩,⟨Z927,Z1782,(R u100 Z2681 100),Z3602⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2862,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z295 u69 69),Z4132,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨Z558,Z1536,Z2439,Z3328⟩,⟨(R Z934 u81 81),(R u100 Z1796 100),Z2686,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u100 Z2048 100),Z2910⟩,⟨⟨(R Z375 u136 136),Z4164,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,(R Z3207 u122 122)⟩,⟨Z651,(R (R Z1576 u15 15) u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3422⟩,⟨Z969,(R (R u100 Z1866 100) u108 108),Z2771,Z3663⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R Z3980 u15 15) u79 79),(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1206 u32 32),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R u65 Z440 65),Z1429,Z2370,Z3262⟩,⟨Z777,(R u96 Z1640 96),(R Z2589 u122 122),Z3491⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2806,Z3743⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4048,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u106 Z495 106),(R u85 Z1481 85),(R Z2406 u15 15),(R u96 Z3305 96)⟩,⟨Z899,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2643,Z3546⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),Z2840,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2020,Z2886⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4138,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1326,(R u101 Z2304 101),Z3168⟩,⟨(R u12 Z567 12),(R u96 Z1540 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3357⟩,⟨Z944,(R u100 Z1800 100),(R u100 Z2690 100),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u100 Z2054 100),(R u57 Z2925 57)⟩,⟨Z403,Z1384,(R Z2352 u42 42),Z3225⟩,⟨Z671,(R u96 Z1583 96),Z2547,Z3428⟩,⟨Z979,(R (R u100 Z1870 100) u108 108),(R Z2778 u53 53),Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4025,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1217 96),(R u106 Z2152 106),(R u121 Z3026 121)⟩,⟨Z455,(R u96 Z1438 96),(R u106 Z2374 106),Z3293⟩,⟨(R u12 Z795 12),(R u96 Z1645 96),Z2594,Z3500⟩,⟨Z1027,(R u37 Z1913 37),Z2814,Z3750⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4057,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1251 57),Z2213,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u106 Z505 106),Z1507,Z2413,(R u96 Z3309 96)⟩,⟨(R Z906 u17 17),(R u106 (R u100 Z1752 100) 106),Z2674,Z3551⟩,⟨Z1076,(R u37 Z1970 37),Z2850,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),Z2027,Z2895⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4144,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R Z1338 u122 122),(R u101 Z2317 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1545,Z2470,Z3376⟩,⟨Z954,(R Z1817 u97 97),Z2695,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3965 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,Z2061,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z408 1),Z1391,Z2358,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z689,Z1592,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3446⟩,⟨(R Z985 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2794,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1223 96),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨Z465,(R u21 Z1452 21),Z2383,(R u96 Z3297 96)⟩,⟨(R u96 Z819 96),(R u96 Z1651 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3506⟩,⟨Z1037,(R u101 Z1933 101),Z2825,Z3757⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4063,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u121 Z1271 121),(R Z2218 u108 108),(R u57 Z3112 57)⟩,⟨(R u12 Z516 12),Z1519,Z2425,Z3318⟩,⟨Z923,(R u106 Z1756 106),Z2678,Z3598⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),(R Z2856 u117 117),Z3824⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3944,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1143 21),(R u100 Z2042 100),Z2906⟩,⟨⟨Z367,Z4151,Z367,Z367⟩,Z1353,Z2333,Z3198⟩,⟨(R (R Z639 u5 5) u15 15),Z1566,(R Z2486 u108 108),Z3412⟩,⟨(R Z959 u17 17),(R u100 Z1854 100),Z2766,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3974 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1195,(R (R Z2086 u33 33) u42 42),(R u121 Z2938 121)⟩,⟨(R u1 Z421 1),Z1422,(R u106 Z2366 106),Z3258⟩,⟨(R Z696 u142 142),(R u96 Z1635 96),Z2579,Z3473⟩,⟨Z992,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2798,Z3703⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4041,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1227,Z2181,(R u121 Z3040 121)⟩,⟨Z476,(R u21 Z1462 21),Z2390,Z3301⟩,⟨Z894,(R u96 Z1656 96),Z2630,Z3522⟩,⟨Z1041,(R u101 Z1938 101),(R Z2832 u53 53),Z3773⟩⟩,⟨⟨⟨Z284,Z4126,Z284,Z284⟩,Z1288,Z2276,(R u121 Z3132 121)⟩,⟨Z528,(R u96 Z1527 96),(R Z2433 u79 79),Z3323⟩,⟨Z929,Z1785,Z2682,Z3603⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2863,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3902,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1111 85),Z2009,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3158⟩,⟨(R (R Z559 u76 76) u79 79),(R u96 Z1537 96),Z2444,Z3351⟩,⟨Z936,(R u100 Z1797 100),(R u100 Z2687 100),Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u100 Z2049 100),Z2911⟩,⟨⟨(R Z376 u136 136),Z4165,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2349,(R Z3209 u122 122)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1577 u15 15) u32 32),(R u121 Z2516 121),Z3424⟩,⟨Z970,(R u100 Z1867 100),Z2773,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1213 96),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),(R u96 Z1431 96),Z2371,Z3263⟩,⟨(R u12 Z788 12),(R u96 Z1641 96),(R Z2591 u122 122),Z3495⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2811,Z3746⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4049,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3100 u122 122)⟩,⟨Z502,Z1496,(R Z2408 u15 15),(R u96 Z3306 96)⟩,⟨Z901,(R u106 (R u100 Z1749 100) 106),Z2644,Z3547⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),Z2841,Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3911,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1130 21),Z2021,Z2888⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4139,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1328,(R u101 Z2310 101),Z3178⟩,⟨(R u12 Z570 12),(R u96 Z1541 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3359⟩,⟨Z945,(R u100 Z1801 100),Z2691,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u100 Z2055 100),(R u57 Z2926 57)⟩,⟨Z404,Z1388,(R Z2354 u42 42),Z3226⟩,⟨Z683,(R u96 Z1584 96),Z2548,Z3430⟩,⟨Z980,(R u37 Z1873 37),Z2790,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1219 96),(R u106 Z2161 106),(R u121 Z3027 121)⟩,⟨Z459,(R Z1444 u76 76),Z2375,(R u96 Z3294 96)⟩,⟨(R (R Z801 u15 15) u32 32),(R u96 Z1646 96),Z2606,Z3501⟩,⟨Z1028,(R u37 Z1914 37),Z2815,Z3752⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4058,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1256 u17 17),Z2214,Z3105⟩,⟨(R Z506 u76 76),Z1510,Z2414,(R u96 Z3310 96)⟩,⟨Z920,(R u106 (R u100 Z1753 100) 106),Z2675,Z3555⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),Z2852,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3917,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),Z2031,Z2899⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4146,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R Z1339 u122 122),Z2325,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1546,(R Z2482 u108 108),Z3378⟩,⟨Z956,(R u100 Z1847 100),Z2753,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3971 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1189,Z2064,(R u121 Z2935 121)⟩,⟨(R u1 Z414 1),Z1392,Z2359,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z690,Z1597,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3447⟩,⟨(R Z988 u81 81),(R u101 Z1889 101),Z2795,Z3696⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,Z1224,(R (R u106 Z2168 106) u122 122),(R u121 Z3037 121)⟩,⟨(R u12 Z470 12),(R u21 Z1456 21),Z2385,Z3298⟩,⟨(R u96 Z823 96),(R u96 Z1653 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3517⟩,⟨Z1038,(R u101 Z1934 101),(R Z2827 u53 53),Z3765⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4064,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1274 121),(R Z2219 u108 108),(R u57 Z3117 57)⟩,⟨(R u12 Z520 12),Z1520,(R Z2430 u79 79),Z3319⟩,⟨Z924,(R u106 Z1758 106),(R u100 Z2679 100),Z3599⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R Z2858 u117 117),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u100 Z2043 100),Z2907⟩,⟨⟨Z370,Z4152,Z370,Z370⟩,Z1358,Z2339,Z3204⟩,⟨(R (R Z640 u5 5) u15 15),Z1571,(R Z2487 u108 108),Z3413⟩,⟨(R Z962 u17 17),(R u100 Z1857 100),Z2767,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3977 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R u121 (R u106 Z2093 106) 121),(R u121 Z2939 121)⟩,⟨(R Z429 u137 137),Z1424,(R u106 Z2367 106),Z3259⟩,⟨Z698,(R u96 Z1637 96),Z2580,Z3475⟩,⟨Z995,Z1905,(R Z2802 u117 117),Z3704⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4042,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u96 Z1228 96),Z2185,(R u121 Z3041 121)⟩,⟨(R Z484 u42 42),(R Z1470 u157 157),Z2394,Z3302⟩,⟨Z896,(R u96 Z1657 96),Z2632,Z3524⟩,⟨(R u21 Z1046 21),(R u101 Z1939 101),Z2837,Z3774⟩⟩,⟨⟨⟨Z285,Z4129,Z285,Z285⟩,Z1293,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨Z532,(R u96 Z1529 96),(R Z2434 u79 79),Z3325⟩,⟨(R Z930 u81 81),(R (R Z1786 u33 33) u36 36),(R u100 Z2683 100),Z3604⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z2869,Z3872⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
