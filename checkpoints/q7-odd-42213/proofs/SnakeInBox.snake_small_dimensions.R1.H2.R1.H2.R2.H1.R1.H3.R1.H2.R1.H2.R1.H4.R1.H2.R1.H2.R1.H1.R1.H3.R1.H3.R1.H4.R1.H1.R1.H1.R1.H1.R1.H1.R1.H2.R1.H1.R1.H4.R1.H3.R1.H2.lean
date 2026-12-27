import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 14832738445) (lf 2023651)) (node (node (lf 110510650499205) (lf 123157382692916) (lf 110510650499205) (lf 110510650499205)) (lf 11215841098488869093392) (lf 1540282755446358086) (lf 3162371)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (lf 136901614297257) (lf 15101321437) (lf 3408183)) (node (lf 14899429518) (lf 13758931077) (lf 68727060930661) (lf 3539301))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (lf 483363) (lf 16040714439) (lf 16577781975)) (node (node (lf 918828891648401540) (lf 15772074038) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686353) (lf 2039961) (lf 3211535)) (node (node (lf 10268893319) (lf 16108052592) (lf 10268893319) (lf 10268893319)) (lf 16845873339) (lf 1062977070778040516) (lf 3211591)) (node (lf 55528357437477) (lf 127008023060679) (lf 130307497500845) (lf 3441009))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 62128917192721) (lf 17114816731)) (node (node (lf 97316511015053) (lf 16107724912) (lf 97316511015053) (lf 97316511015053)) (lf 33538661720085) (lf 1567320846287716428) (lf 3277089)) (node (lf 101715094462601) (lf 16980091053) (lf 8781695141208057757862) (lf 3490125)) (node (lf 125906229436549) (lf 15638012101) (lf 132507192058063) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 13087604776) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 6107586579) (lf 1720444884831944766)) (node (node (lf 14161207443) (lf 139651399532616) (lf 14161207443) (lf 14161207443)) (lf 1396149973036711958) (lf 12913288357932669026382) (lf 3162411)) (node (lf 14832328845) (lf 811075) (lf 132506789388457) (lf 3318163)) (node (lf 100617059377319) (lf 1794243) (lf 13577312605488510795824) (lf 100065222246416)))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 5436465223) (lf 2056403)) (node (node (lf 110512261177481) (lf 131953475846196) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 14430036119) (lf 3252619)) (node (node (lf 1482901) (lf 15772450916) (lf 1482901) (lf 1482901)) (lf 136901614280873) (lf 6913040483) (lf 3522871)) (node (lf 19328139280) (lf 47834058006599) (lf 68727060930605) (lf 3457383))) (node (node (node (lf 11074084997) (lf 1597475) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 16040714383) (lf 2040041)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 6376104027) (lf 3178773)) (node (node (lf 14429642899) (lf 16913358972) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 1062977070777794724) (lf 3375433)) (node (lf 55528894341157) (lf 127007486173319) (lf 9298226494919463764140) (lf 3539313))) (node (node (node (lf 11208302727) (lf 1925283) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 132505178595473) (lf 2072701)) (node (node (lf 936845489248256140) (lf 16913031292) (lf 936845489248256140) (lf 936845489248256140)) (lf 11363464594523139899412) (lf 1843421) (lf 3227941)) (node (lf 828746454143238280) (lf 16980091053) (lf 132506789404901) (lf 3408215)) (node (lf 8412526037914533249156) (lf 647245) (lf 140203773452463) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 125355600674856) (lf 22541666230281) (lf 22541666230281)) (lf 11745419407) (lf 14698602707) (lf 1148555360443678942)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 100617327796375) (lf 14967070935) (lf 3309867)) (node (lf 14832607373) (lf 1859779) (lf 9150666052579048063176) (lf 3473761)) (node (lf 127005875314855) (lf 5436448837) (lf 16175194321) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 7449862223) (lf 1728691)) (node (node (lf 1155085) (lf 12214362166) (lf 1155085) (lf 1155085)) (lf 11879686313) (lf 2040023) (lf 3416479)) (node (node (lf 47830433718291) (lf 139653278580836) (lf 47830433718291) (lf 47830433718291)) (lf 9150418326558640242840) (lf 1603340847750594628) (lf 3211583)) (node (lf 417827) (lf 47833655336967) (lf 110016382146554406048989228) (lf 3342701))) (node (node (node (lf 13221601413) (lf 13423108168) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 62127843434569) (lf 8523849851)) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (lf 12282405043) (lf 16846135515) (lf 3473689)) (node (node (lf 14429905047) (lf 138554572243056) (lf 14429905047) (lf 14429905047)) (lf 1423205656064114732) (lf 1612349146651181094) (lf 3490121)) (node (lf 99517413531813) (lf 40136939708425) (lf 62129856897071) (lf 3506547))) (node (node (node (lf 13355835527) (lf 2031779) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 132505178579089) (lf 1711436586065559612)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 1826911) (lf 3309863)) (node (lf 155037179789339) (lf 1432213954964701230) (lf 136905372803303) (lf 3539287)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 16644374568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 1810629) (lf 2089185)) (node (node (lf 10268876947) (lf 138552827412566) (lf 10268876947) (lf 10268876947)) (lf 9076626847213796245654) (lf 17114587343) (lf 3211569)) (node (lf 120958896783500) (lf 55530236715013) (lf 909419) (lf 3162467)) (node (lf 127005338427527) (lf 7315497029) (lf 1007715) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 14966989007) (lf 16712130743)) (node (node (lf 13758505101) (lf 123157516910646) (lf 13758505101) (lf 13758505101)) (lf 132503030833297) (lf 2040033) (lf 3547567)) (node (node (lf 47832446984211) (lf 16644882534) (lf 47832446984211) (lf 47832446984211)) (lf 8254890043) (lf 130307497681061) (lf 3178821)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 132507057823949) (lf 3309935))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 62128917192781) (lf 8523833403)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 1810525) (lf 3293467)) (node (node (lf 1677910037) (lf 139654889193596) (lf 1677910037) (lf 1677910037)) (lf 16980091067) (lf 127008828350631) (lf 3244363)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 17046986878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 8855446076609772716176) (lf 2089087)) (node (node (lf 10403094675) (lf 15772221512) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 69825498701911) (lf 3424553)) (node (lf 12550627475) (lf 12617973936) (lf 136904835915945) (lf 3244381)) (node (lf 56628540203047) (lf 1925325) (lf 62129856946225) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 12080144436) (lf 92919001325703) (lf 92919001325703)) (lf 26941055115281) (lf 1761367) (lf 2040049)) (node (node (lf 12147925139) (lf 15033262176) (lf 12147925139) (lf 12147925139)) (lf 136901614297269) (lf 6510338141) (lf 3473717)) (node (lf 14966513807) (lf 15369576645) (lf 1958123) (lf 3391845)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 811059) (lf 10200834072))))) (node (node (node (node (node (lf 548869) (lf 10201096216) (lf 548869) (lf 548869)) (lf 1333091880732508196) (lf 15906480269) (lf 2023635)) (node (node (lf 92919001325701) (lf 125356405981236) (lf 92919001325701) (lf 92919001325701)) (lf 11216124826914795126800) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 12147957909) (lf 139653010145376) (lf 12147957909) (lf 12147957909)) (lf 12416622761) (lf 1843423) (lf 3424567)) (node (lf 14899396750) (lf 15369543813) (lf 62129722662989) (lf 3359079))) (node (node (node (lf 4630683653) (lf 12214255651) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 13893165199) (lf 16577781943)) (node (node (lf 1216014783430647814) (lf 131953610063926) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8855234388183685070992) (lf 16711753881) (lf 3490065)) (node (node (lf 12282175639) (lf 2031723) (lf 12282175639) (lf 12282175639)) (lf 12550824091) (lf 1062977070778040484) (lf 3227975)) (node (lf 29139809902597) (lf 127007083520135) (lf 9298240007368016167116) (lf 3457393))) (node (node (node (lf 4764917767) (lf 876579) (lf 4764917767) (lf 4764917767)) (lf 90673421238059478307602444) (lf 132505178595529) (lf 17114816699)) (node (node (lf 97316510998665) (lf 2031683) (lf 97316510998665) (lf 97316510998665)) (lf 1387141674136125476) (lf 1810651) (lf 3293473)) (node (lf 10268893321) (lf 2072765) (lf 9076843046387410583718) (lf 3359055)) (node (lf 6641602578041397330052) (lf 13490495625) (lf 132507192058031) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 109962437656616) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 1761491) (lf 1720444884026638398)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 12913288357382577635406) (lf 3195179)) (node (lf 14832607387) (lf 1614019) (lf 136904835899561) (lf 3375457)) (node (lf 96218610196615) (lf 1925339) (lf 1657386792661942320) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 7449747535) (lf 2056371)) (node (node (lf 7379454313395251101828) (lf 16644472884) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702673) (lf 9076798001593970114710) (lf 3293443)) (node (node (lf 12147925125) (lf 131956697071716) (lf 12147925125) (lf 12147925125)) (lf 12416524441) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 1335331) (lf 56630151028807) (lf 62129722466349) (lf 3506535))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 8781650092566125265038) (lf 2039993)) (node (node (lf 11745239183) (lf 13422362691) (lf 11745239183) (lf 11745239183)) (lf 3557187603) (lf 6241869907) (lf 3227925)) (node (node (lf 118209782145171) (lf 17046683755) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 1892455) (lf 3408201)) (node (lf 55528357404677) (lf 127008023044231) (lf 1957999) (lf 3359091))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 132505178579145) (lf 68726792364093)) (node (node (lf 936845489248256136) (lf 17046683715) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136010772) (lf 16980353229) (lf 3309861)) (node (lf 1269787) (lf 69823216705591) (lf 136904835916005) (lf 3424599)) (node (lf 8412526040113556504708) (lf 745549) (lf 131407143362735) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 14430134419) (lf 2089213)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 828762948696850582) (lf 17114587355) (lf 3326251)) (node (lf 103364428988556) (lf 1613893) (lf 9150666052579047833768) (lf 3490145)) (node (lf 127004935774343) (lf 6241787981) (lf 16175194289) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 7449731087) (lf 1126035161941164210)) (node (node (lf 24740152582149) (lf 13087719478) (lf 24740152582149) (lf 24740152582149)) (lf 97318390276241) (lf 1761433) (lf 3449251)) (node (node (lf 30238247673863) (lf 15435915366) (lf 30238247673863) (lf 30238247673863)) (lf 1531963) (lf 1603340847750594596) (lf 3277119)) (node (lf 811043) (lf 56629748359175) (lf 110016824881924623630434348) (lf 3211631))) (node (node (node (lf 11074183301) (lf 14362001443) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 62128917192783) (lf 8389615707)) (node (node (lf 13892706439) (lf 15033172035) (lf 13892706439) (lf 13892706439)) (lf 12550840499) (lf 16846151899) (lf 3490073)) (node (node (lf 118209782145159) (lf 139654083887216) (lf 118209782145159) (lf 118209782145159)) (lf 12685107381) (lf 1612345298024710182) (lf 3539273)) (node (lf 95119098552453) (lf 1477224663142154308) (lf 69826572574799) (lf 3539315))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 132505178546321) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (lf 828761849185206420) (lf 53332690034775) (lf 3326247)) (node (lf 1269907) (lf 1548473) (lf 132506789404873) (lf 3359067)) (node (lf 30239321546759) (lf 1695949) (lf 9372026984762365821102) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 1810581) (lf 2072825)) (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (lf 1107986675685179542) (lf 9371954918371161194702) (lf 3375413)) (node (lf 120958896734348) (lf 11953832472922519257092) (lf 876643) (lf 3228003)) (node (lf 127005875298439) (lf 7315628109) (lf 1007699) (lf 16644177936)))) (node (node (node (node (lf 1409359877) (lf 11274616867) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 16040730831) (lf 17114783975)) (node (node (lf 11610988677) (lf 125356540198966) (lf 11610988677) (lf 11610988677)) (lf 11879653521) (lf 1843353) (lf 3383707)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 4228341787) (lf 125909316706469) (lf 3227973)) (node (lf 1859747) (lf 98531217821735768159698950) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 62128917192777) (lf 8255135803)) (node (node (lf 26939175854089) (lf 15435874371) (lf 26939175854089) (lf 26939175854089)) (lf 12550824083) (lf 68725987057755) (lf 3326235)) (node (lf 1677910025) (lf 1548469) (lf 131407143297191) (lf 3260747)) (node (lf 125905424130181) (lf 1477224663142137864) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1728595) (lf 69826438225983)) (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 34638307680295) (lf 69825498701903) (lf 3457321)) (node (lf 14698111123) (lf 565315) (lf 128108608430249) (lf 3277149)) (node (lf 56628540137479) (lf 1695939) (lf 62129722499121) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 13087703092) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 52232641470535) (lf 2040033)) (node (node (lf 10268876933) (lf 15772418144) (lf 10268876933) (lf 10268876933)) (lf 12416639145) (lf 6510338129) (lf 3506485)) (node (lf 10335993998) (lf 13490495621) (lf 1925347) (lf 3424613)) (node (lf 1384489) (lf 14027432077) (lf 679987) (lf 10939990040))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333088032240467976) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 110512261111941) (lf 126455917625396) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 12147925125) (lf 126459138850916) (lf 12147925125) (lf 12147925125)) (lf 12416622745) (lf 1843409) (lf 3473719)) (node (lf 6509764625) (lf 8412634141899923931268) (lf 62129722662957) (lf 3408231))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 16040845519) (lf 16577650871)) (node (node (lf 9731956871) (lf 16644489270) (lf 9731956871) (lf 9731956871)) (lf 1466419) (lf 1117015867253129368) (lf 3358995)) (node (node (lf 100615582834823) (lf 2031851) (lf 100615582834823) (lf 100615582834823)) (lf 16845856923) (lf 1044961022799544484) (lf 3293511)) (node (lf 55528894308389) (lf 127008023109831) (lf 8855504637150434525356) (lf 3482023))) (node (node (node (lf 4765048839) (lf 1925155) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 114912858284177) (lf 16846119099)) (node (node (lf 792713258540826760) (lf 2031811) (lf 792713258540826760) (lf 792713258540826760)) (lf 1387141674136125460) (lf 16980353243) (lf 3326241)) (node (lf 12416393367) (lf 12685058221) (lf 9076870068535266164902) (lf 3457359)) (node (lf 8412526040113757855906) (lf 15638077641) (lf 132507191861423) (lf 3473789))) (node (node (node (lf 40133852209157) (lf 117659019165736) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 1794259) (lf 17114816735)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036613654) (lf 15101321435) (lf 3244331)) (node (lf 12684796045) (lf 1630403) (lf 128108474212521) (lf 3408225)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 1657386792527724592) (lf 109960827043856)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 7449731143) (lf 1859795)) (node (node (lf 7379454317793767399558) (lf 138550545711156) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16174686383) (lf 1843415) (lf 3326211)) (node (node (lf 1237015) (lf 16644866148) (lf 1237015) (lf 1237015)) (lf 16711622825) (lf 15504023779) (lf 3178813)) (node (lf 303139) (lf 43435608825863) (lf 68726792429645) (lf 3539303))) (node (node (node (lf 10000375941) (lf 1597603) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 1712209) (lf 16712016057)) (node (node (lf 13892722831) (lf 13423370312) (lf 13892722831) (lf 13892722831)) (lf 3959873587) (lf 6376087579) (lf 3375385)) (node (node (lf 12282159239) (lf 17047576702) (lf 12282159239) (lf 12282159239)) (lf 68723570810925) (lf 61029808136231) (lf 3424585)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 69826572574823) (lf 3391859))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 114912724066449) (lf 1711436586065690716)) (node (node (lf 936845489248239752) (lf 17047249022) (lf 936845489248239752) (lf 936845489248239752)) (lf 103915996881045) (lf 1810637) (lf 3211559)) (node (lf 155035032051730) (lf 69823216672815) (lf 128108608659657) (lf 3473751)) (node (lf 1368103) (lf 876621) (lf 140203773255855) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 11275165736) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 1810643) (lf 2089209)) (node (node (lf 1243006692703223812) (lf 131955757547606) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1107986675685277862) (lf 14967038159) (lf 3457325)) (node (lf 120956615032972) (lf 55530505183301) (lf 9150666052578913616040) (lf 3514795)) (node (lf 100617059360903) (lf 7315529805) (lf 16175145169) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 16644243480) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 100949364644900102929432590) (lf 17114800375)) (node (node (lf 9731940485) (lf 109963377180726) (lf 9731940485) (lf 9731940485)) (lf 11879686289) (lf 16711950551) (lf 3482023)) (node (node (lf 47830433718279) (lf 15772467302) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 1603336999258325028) (lf 3309887)) (node (lf 1351843) (lf 56630687948871) (lf 110016824868412175078228012) (lf 3244399))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 53331750395977) (lf 8389615675)) (node (node (lf 13892968591) (lf 15033983072) (lf 13892968591) (lf 13892968591)) (lf 12148170899) (lf 14967070875) (lf 3522841)) (node (node (lf 7896026202252887867526) (lf 16913465468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1548475) (lf 1612349146650951718) (lf 3162443)) (node (lf 125905692598437) (lf 12101424440460528091144) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 126457259802696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 69825498701915) (lf 3375401)) (node (lf 1532059) (lf 1548465) (lf 132506789404841) (lf 3490139)) (node (lf 56628540153895) (lf 1679555) (lf 9372022478413690945710) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 1613973) (lf 2072817)) (node (node (lf 12147925139) (lf 125359358771296) (lf 12147925139) (lf 12147925139)) (lf 1107986125593821334) (lf 1843297) (lf 3391797)) (node (lf 10403111055) (lf 11953940561512599404548) (lf 1007723) (lf 3309923)) (node (lf 6715398561535624495238) (lf 100344827939109294114897932) (lf 1007667) (lf 138548129792016)))) (node (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 14027448463) (lf 17114783959)) (node (node (lf 13758472325) (lf 126456051843126) (lf 13758472325) (lf 13758472325)) (lf 16174686377) (lf 2040009) (lf 3178761)) (node (node (lf 10268893331) (lf 139653412798566) (lf 10268893331) (lf 10268893331)) (lf 94905178124558541550665754) (lf 130307766132901) (lf 3293509)) (node (lf 1351717) (lf 127007486189767) (lf 139104127590605) (lf 3375473))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 53331750363153) (lf 16980599003)) (node (node (lf 3288473609) (lf 15436636262) (lf 3288473609) (lf 3288473609)) (lf 6863008549520194945170) (lf 68725987057741) (lf 3211553)) (node (lf 1677893641) (lf 16980091061) (lf 9076870068535266394310) (lf 3293515)) (node (lf 125906229502117) (lf 13490512069) (lf 110621361574202983892762670) (lf 3375485))) (node (node (node (lf 40133315338247) (lf 100066832859176) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 6107619411) (lf 1720444884832075870)) (node (node (lf 10403111059) (lf 16644636744) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 69825364451415) (lf 3506473)) (node (lf 10403094669) (lf 581699) (lf 136905372803301) (lf 3293533)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 1657386792662171728) (lf 92368640737296))) (node (node (node (lf 84122371432581) (lf 109963242962996) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672337) (lf 47834326425623) (lf 1974497)) (node (node (lf 1253525) (lf 131956428636256) (lf 1253525) (lf 1253525)) (lf 12416639129) (lf 6510321745) (lf 3522869)) (node (lf 122056126677134) (lf 125907571875973) (lf 2056427) (lf 3457381)) (node (lf 26940786663461) (lf 15906480325) (lf 1666398938913718322) (lf 92369177608216))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 1333091880732508168) (lf 1695823) (lf 2056419)) (node (node (lf 92919001391241) (lf 12080472116) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 1220741) (lf 15301697636) (lf 1220741) (lf 1220741)) (lf 16711622837) (lf 1859683) (lf 3506487)) (node (lf 19327549456) (lf 1630279) (lf 68727060930637) (lf 3424615))) (node (node (node (lf 10000343173) (lf 548899) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 14966972559) (lf 9372063017957162926262)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 3691421747) (lf 1794139) (lf 3391763)) (node (node (lf 12282159251) (lf 16912449643) (lf 12282159251) (lf 12282159251)) (lf 1126003273486450842) (lf 1062975421309026468) (lf 3342663)) (node (lf 29140078338053) (lf 118211393151111) (lf 9298240007368015970476) (lf 3506545))) (node (node (node (lf 10134560903) (lf 1335403) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 123709085573265) (lf 9372081034554964132026)) (node (node (lf 936828446616682632) (lf 16912449603) (lf 936828446616682632) (lf 936828446616682632)) (lf 1387137825643986964) (lf 15101305037) (lf 3178789)) (node (lf 12416393353) (lf 16980091061) (lf 9076870067985174806694) (lf 3359063)) (node (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 140203773452495) (lf 3506557))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 1728659) (lf 17114718431)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 15101321423) (lf 3260715)) (node (lf 14832279693) (lf 1728707) (lf 132506789159081) (lf 3440993)) (node (lf 100616656707719) (lf 1679437) (lf 16175194349) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 10201423896) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 5302181903) (lf 1859763)) (node (node (lf 7379454317793767399556) (lf 139650057355316) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 132503030849681) (lf 1761481) (lf 3350935)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 16711622809) (lf 1876069) (lf 3277117)) (node (lf 319523) (lf 56630687899719) (lf 68726792429613) (lf 3178861))) (node (node (node (lf 11074117765) (lf 13422362659) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 53331750412361) (lf 2056315)) (node (node (lf 113811198713999) (lf 14362001475) (lf 113811198713999) (lf 113811198713999)) (lf 3691405331) (lf 104576584825608357357961242) (lf 3408153)) (node (node (lf 14429642887) (lf 16644964464) (lf 14429642887) (lf 14429642887)) (lf 1423171021246464044) (lf 1612349146651181126) (lf 3457353)) (node (lf 88255274378863047984037892) (lf 1646665) (lf 62129856897103) (lf 3473779))) (node (node (node (lf 11208351879) (lf 2031651) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 123709085556881) (lf 1711436586065690684)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 846777897163571364) (lf 2072797) (lf 3227943)) (node (lf 155037179535378) (lf 1432179320012849198) (lf 128108608659625) (lf 3490135)) (node (lf 30239724216359) (lf 876635) (lf 9372026984762366017742) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 1071953480082833550) (lf 1728661) (lf 2089201)) (node (node (lf 1243022085866012676) (lf 16644751446) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 1107986675685277846) (lf 17114587351) (lf 3178801)) (node (lf 120958896783508) (lf 42336097181701) (lf 893035) (lf 3539297)) (node (lf 127005875364007) (lf 6241755205) (lf 8892402629997261095088) (lf 9664552976)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 14027448519) (lf 16712130791)) (node (node (lf 11611021453) (lf 117659958689846) (lf 11611021453) (lf 11611021453)) (lf 16174686381) (lf 1843401) (lf 3514795)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 4094124083) (lf 1603340847750348836) (lf 3350935)) (node (lf 1368227) (lf 56630687883271) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 62127843418185) (lf 8523833435)) (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 1253401) (lf 17047683198) (lf 1253401) (lf 1253401)) (lf 16980091067) (lf 128108608413863) (lf 3195211)) (node (lf 99517145063557) (lf 1477220814650114056) (lf 69826438291535) (lf 3449251))) (node (node (node (lf 13356032135) (lf 17046683683) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 8855446076609906933904) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 13422649416) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 53332690001999) (lf 3408169)) (node (lf 1794203) (lf 1515697) (lf 136904835915977) (lf 3178845)) (node (lf 56627600613383) (lf 1794253) (lf 1974385) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 100067638165556) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688721) (lf 120960373522580) (lf 2072801)) (node (node (lf 1220755) (lf 126458870415456) (lf 1220755) (lf 1220755)) (lf 12416639157) (lf 53332690051153) (lf 3424565)) (node (lf 14966546583) (lf 125907840344261) (lf 1941739) (lf 3375461)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 811091) (lf 139647641436176)))) (node (node (node (node (lf 4630585349) (lf 12080021539) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 14966972615) (lf 17114783927)) (node (node (lf 13758734477) (lf 12214689846) (lf 13758734477) (lf 13758734477)) (lf 132503030800529) (lf 1646745) (lf 3227913)) (node (node (lf 100615582834835) (lf 16107044971) (lf 100615582834835) (lf 100615582834835)) (lf 12685107379) (lf 130307497435301) (lf 3342661)) (node (lf 29140078370853) (lf 113812943986823) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 62127843385361) (lf 16980598971)) (node (node (lf 82209907429028706310520840) (lf 16107044931) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1482805) (lf 1567305453124927564) (lf 3244321)) (node (lf 1261021641035644936) (lf 1548461) (lf 9076870068535266394278) (lf 3342667)) (node (lf 125905692565637) (lf 13490512009) (lf 140203907735783) (lf 3391869))) (node (node (node (lf 22541666164743) (lf 11274838056) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 5839151123) (lf 1720444884832075838)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (lf 1396149973036711974) (lf 69825364418639) (lf 3522857)) (node (lf 12684845197) (lf 680003) (lf 132506789388489) (lf 3211615)) (node (lf 88859811120685952352403462) (lf 1925327) (lf 1657386792662171696) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 117659824472116) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 52232641372183) (lf 1144052860462170336)) (node (node (lf 99516071190661) (lf 16644833376) (lf 99516071190661) (lf 99516071190661)) (lf 16711622839) (lf 1585320401457348688) (lf 3359031)) (node (lf 14899429526) (lf 15369609413) (lf 1941613) (lf 3506533)) (node (lf 22542605918217) (lf 13758931085) (lf 2056439) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12021e2c3c508a9 0x135c240493b871e 0x133c32b493d872a 0xbac30282f2927f) (w 0xbce15882ee85d7 0x250608281b705ad 0x5aa4a1c6310cc1 0x19824a2c24b049a)) (q (w 0x1f043bc49478be6 0x2824a4c79f0ef3 0xc14168494b87fe 0x253e3e68746929b) (w 0x254e24389518e52 0x1c1c29985f905c5 0x1d3c34a86970f12 0xe3c0ea84870e9a))) (q (q (w 0x25563e686fe8d2b 0x1d944abc7c10f7d 0xb7a4adc64d12b3 0x6bc111834d039e) (w 0x1a0c34486c70dca 0x1b1e00286810d0e 0x14fa4aec26d016d 0x197a4afc6050c1e)) (q (w 0x17d417049618b5a 0x1f4438389638cc2 0x1d2c3a786930d2e 0x1a5e2fd84828d27) (w 0x1f2a4b2c2a705c1 0x25a63de89678f9a 0x19344b5c9570f3d 0x19ec480496d8bba)))) (q (q (q (w 0x21f24b8c67312df 0x23724b9c88b093a 0x20124bac4a1093e 0x25d440a8977893a) (w 0x19b4339893892f3 0x25f63dd873692f7 0x405183d10d42 0xc2c43840038006)) (q (w 0x1f343b140a3861e 0x17f2350c7cb0617 0x1bda3d5c69b0f56 0x19ac49b46f78f6e) (w 0x26064bd893512ff 0x260e3c487a50e99 0x1d1a4c2c61f05dd 0x1db43b5430b8616))) (q (q (w 0x261e2f9865c8ed7 0x1eec35b49898902 0x262e30282d08d6f 0xb7a4c6c2910461) (w 0x1f343ce498f8dfe 0x264e3e0879e9323 0xf4437487610e79 0xad416849958446)) (q (w 0x3e400b499781f2 0x103c20989889333 0x104e0d882d6881f 0x1bae111868f0dd5) (w 0x1bd24c4c5f90a29 0x231400b499b8f82 0x160440548c590a2 0x267e3088476933b))))) (q (q (q (q (w 0x26860ca81970429 0x19824d1c7cd0f05 0x73402c49a58c6e 0x1ba63748222934f) (w 0x178c4c8c9910f95 0x85a4d5c6631353 0x6c410c49ad83d6 0x251c24149af8522)) (q (w 0x26ce14282169363 0x664412862505e1 0xa7410b49b5832e 0xe7446749b78ace) (w 0x1bfc17149b9874a 0x1bdc3e149bb8d36 0x26f63db87c28def 0xb2c4dfc6f70ca1))) (q (q (w 0x270e08589989383 0x23924e2c0cb0fcd 0x199432349c78a46 0x8b6116822b0966) (w 0xd62332c9690c9d 0x1f0436b49c984ca 0x12d427949cb8dea 0x60c0bd841f096b)) (q (w 0x273e1bc8524939b 0x16ec1e8897d0f25 0x274e06587d893a3 0x1f443a5c7b70e95) (w 0x1edc39649d58902 0x1c0a4ecc76713af 0xb7c381c7d10f6e 0x1b44e949db8cc2)))) (q (q (q (w 0x274e39483b900b6 0x1f624eec10d0305 0x274c1dc829500da 0x1ed434349df8e52) (w 0x26724f0c0050dca 0x169c1b585e50a42 0x274c4ef83b304e2 0x175c40887290f3a)) (q (w 0x121a4cec8170876 0x27763a389d393ba 0x13641c3899d0d36 0x277626c89dc933b) (w 0x2f42da82370501 0x16042f285dd0c9e 0x1a0c377871906ea 0x12f425d83d10e6a))) (q (q (w 0xee41d984ff003e 0x1ca43b1879d0f7a 0x200c40789dd0d36 0x2776318843b09b2) (w 0x1484292824f0b4d 0x924127821893bf 0x26744ee49e38b4e 0x101c1e98673102e)) (q (w 0xeb42118417083e 0x14e424e880506ca 0x201c29b838700ae 0x1edc36c499d8922) (w 0x4344e646d98f42 0x27963de864c93bb 0x26744f3c6791025 0x256e4ad84fe933b)))))) (q (q (q (q (q (w 0x19a24f4c587097a 0x1efc32849eb8c16 0x256432849ed8d22 0x27c61c189de93df) (w 0x1ce24f9c2a70585 0x17c428949f58f6a 0x27e615882d293ef 0x26744fdc66d1031)) (q (w 0x27f626c8480933b 0x12da4ffc07f0431 0x1482500c157098a 0xa9c16f4a038b3a) (w 0xce41a48230940b 0xd26347868c8673 0x184a346c2b501c9 0x1dac27f468f856e))) (q (q (w 0x1d3a504c7d5140f 0x282e383874f8eda 0x80a506c0dd0269 0xadc1184a0f834a) (w 0x226c2c088a29423 0x15fc2c089c69427 0x285624e83ac938f 0xb8a50bc6430461)) (q (w 0xa9c2438a199416 0x127444a4a1b822e 0x287e26c8a1a943b 0x2732510c49d10c5) (w 0x288e24e83ad0846 0x1b74398c76d0e61 0x1ad634c86b4944b 0x1a1e34486870009)))) (q (q (q (w 0x5fa344c69b131d 0xfc4326498f82aa 0x7bc50882ee944f 0xac41674a29832e) (w 0x1b7e34c86de9457 0x5a384c6990e11 0x28b61688941056a 0x2222517c1e50461)) (q (w 0x28c644185810cf2 0x1bc519c43b0771 0x28de0aa8170946b 0xd6234cc6990df9) (w 0x278411146fd8536 0x27e617c89f893c3 0x88a51cc43b0765 0x17c428846e58dca))) (q (q (w 0x1ce639c83d09477 0xcce1a283330461 0x1e8a516c309145a 0x182c16a47a38f4a) (w 0x12de0ab84b6947b 0x1aba51fc64109d6 0x1caa520c6f50f82 0xcc1684a438ef2)) (q (w 0x291e3d2872e948b 0x38c15e4a498d62 0x95604b825481c7 0x28aa525c09502e5) (w 0xbe41794a2b85f2 0x29362cf852285e7 0x1a0634186810009 0x2662341c15302fd))))) (q (q (q (q (w 0xccc51582d10066 0x1b6a4ccc2b105f2 0x286424246db8f4a 0x294608b82a7149f) (w 0x266250bc57d142d 0x7d24ccc19703de 0xc9a516c197145a 0xbfc44b4a53856e)) (q (w 0x295e1b28a1494ab 0x29041634a598922 0x297615382e294b7 0x23ca52fc491112d) (w 0x12744704a618922 0x236624e88d894c7 0x12741d683df1459 0x270c0f481e50922))) (q (q (w 0x28b61b2819700ae 0x299624285fb05c5 0x2992533c3830a49 0xd62532c6ff0e8e) (w 0x29a6132833b060e 0x12741d683df1331 0x28b453481f50922 0x266602b819706ca)) (q (w 0x229a516c1a50409 0x295a534c8f1143e 0x27741714a5780ae 0x193c0ce89c693bb) (w 0x1ac4e249c78586 0x17941dc827100b6 0x54c0b749c58b02 0x11c423a801714d7)))) (q (q (q (w 0x271447289df13e2 0x1e743de89c70652 0x1bfc34d86f30e52 0x105c4dc843b13ba) (w 0x23b452b83d30846 0xa9c50f88eb0cf2 0x15c0cb84f506ca 0x18c432c85390a6e)) (q (w 0x2674339849114d2 0x28e24dcc387039a 0xe744ef889506d6 0x175c450838707a6) (w 0x15c1b28a150e52 0x228633985390a6e 0x1d1c243810d1445 0x196427a838706ca))) (q (q (w 0x32a3a3c89709b2 0x1f8413889c580b6 0x10ec0c285e50772 0x108c20b839d112a) (w 0x1e744508a1314ae 0x175c3a3869b0e52 0x26743398a6900ae 0x12444dc8387039a)) (q (w 0x1d1c33c88a28e8f 0x25c06447479372 0xb142fa86509143 0x1a4634886f50f7e) (w 0x22a237ac49114ad 0x271e3a389b98cda 0x6741da813d058d 0x24444ef852306d6))))))) (q (q (q (q (q (q (w 0x1ef4326857f0b02 0x299434d86f30e52 0x45c21d85f309f2 0x23cc4708a511436) (w 0x1bd41e983a5073a 0x19e44bd892d1266 0x1d1c4e382a70cda 0x14e429b81cd070e)) (q (w 0x5ca29bc673133a 0x41c118833f0136 0x49c0c0801702aa 0x191c23686128d37) (w 0x27340aa82e90d36 0xf740cb84f50302 0xeb420f842307be 0x124424e805706ca))) (q (q (w 0x19cc29c86170cda 0x322174c53703de 0x1bc51642998532 0x219426c88748a6f) (w 0x119c15c86128a73 0x3dc0a980e48d37 0x1e943a689d28deb 0x222426c8a350e5e)) (q (w 0x216c3368679111e 0xe1c174887f10fa 0x108c20f8999133a 0x60a174c39d074a) (w 0xba40f48181141a 0xe94211841f00ae 0xba6250805714b2 0x522397c9511465)))) (q (q (q (w 0x1f3436a4747821a 0x5ba37fc6ff1333 0x1604326499d82ae 0xc941918612938f) (w 0x1624196864e864b 0xc2e18584fe93a7 0x138c1e8897d0ebd 0x25f6321866889c7)) (q (w 0x177a05bc269016d 0x9d44eec65d1322 0x126447e4a0d8b6a 0xba424c89029427) (w 0x287e36c8206942b 0x1dda50ac66d1429 0x17e42894a238f9a 0x81a528c2c71473))) (q (q (w 0x17dc2974a5780de 0xee2532c48514b3 0x2d40c04a69887e 0x29be05580ca94db) (w 0x1f2a538c5ad0cb9 0x26a432e47cb9446 0x288e3db87d09353 0x185c2a5850d0a85)) (q (w 0x29d62e4823094e7 0x28aa4dec9bd0ef5 0x8c2522c2b1148a 0xb3a53bc335067e) (w 0x29e611382b3038e 0x29ee02a805705e1 0x5ca53ec4210ba5 0x17dc2994a7f849a))))) (q (q (q (q (w 0x270e1b289c29503 0x1e82541c50d0a7d 0x1e742f14a858f6e 0x2a262f8852e950f) (w 0x1e1a3bdc7b70ef5 0x18c44d44a239446 0x1e263d287889353 0x193a3c1c9990f05)) (q (w 0xe1c2a349998b02 0x1df63d2877c9517 0x1794396ca850e59 0x1b421f8a858776) (w 0x2a3e055826e951b 0x2a460e683870a85 0xc9a549c1ef05d9 0x187c1764a9582aa))) (q (q (w 0x2a660aa816e952f 0x2a6e476838f11b5 0x179254ec04b0a85 0x2a863268a9f92d6) (w 0xeea551c60f059d 0x183c1694aa5887e 0xd261a48004954f 0x2a82554c61b0a7d)) (q (w 0x9242934aab8c62 0x2abe03683ba955b 0x14d2558c1f305e1 0x2ac0c14ab3871e) (w 0x2ade05280ca956b 0xee255cc1c105a5 0x10fc2d685e30e5a 0x2af628485309577)))) (q (q (q (w 0xbaa549c6231525 0x16b42ef4abf839a 0x1efc4c985de9583 0xbac13481828f7f) (w 0x2b0e01781729327 0x2b161c785090a65 0x1f663ec827f1025 0x312563c0ad0855)) (q (w 0xbb2564c049009e 0x1edc3c34acb80a6 0x16641bb85208f0f 0x2b36286853c8f6f) (w 0x197a332c6651285 0x27d438d4acf8c62 0x181c29349f587a2 0xbc12681c695a3))) (q (q (w 0x2576214895c95a7 0x2da4a5c0311295 0x65456940b7809e 0xaf60cc82bc95a7) (w 0x17522bec57d0c8d 0x15e42e745d58af2 0x17462bc85d08b9f 0xe121d6c3650759)) (q (w 0x65c0fa438586c6 0x7e60cb81f883eb 0x174a0fbc19703ed 0x15dc2d145d38af2) (w 0x16962bb85a48b47 0x16a22d3c5770b4d 0x6540e345a98aee 0x70e0ca81c2838f)))))) (q (q (q (q (q (w 0x72a0e4c1950391 0x6540e241cb832a 0xbce30c82f2838b 0x29f2071c32301c5) (w 0x15bc2ca43238af2 0x164e2b785928b2b 0x77a2c8c56f0b21 0x63c0ee41df831e)) (q (w 0xdd61ad837483bb 0xe621cdc35d0735 0xd6c1b9439986ba 0x16f62b885bc86e7) (w 0x142a2ddc5710b75 0x6340d7450b8ae6 0x191e18189ae835f 0x28a24d7c2f91489))) (q (q (w 0x15dc4f14a298c46 0x8be1178a788aef 0x2a32207c4df081d 0x63436349e384fe) (w 0x1a2e34580048d8f 0x352002c6850009 0x1a9c06a46858d4a 0x1a96370822281ab)) (q (w 0x88a353c6e30445 0x1bb412142238dce 0xc76385831c8487 0xf42370c73507a1) (w 0x1cec1e846e38e6e 0x1bb639e83d08dcf 0xfd21e8c73f07a1 0x1d0c20a43f58e82)))) (q (q (q (w 0x10563a284148e17 0x12ba39ac753095d 0x1dcc28544af8eaa 0x1cee3ba850a8e6f) (w 0x17f2285c7710a15 0x1ecc2fe473d8f5a 0x1d063d885fc8e7f 0x1a122fec7af0bf9)) (q (w 0x1f3438546858f9a 0x1cd63e687348e17 0xc7206ac7c101a9 0x1f0439e431d8f82) (w 0x90e3d282428e7b 0x1a8a20ac7a50829 0x1db435946a38eda 0xfd63b683f48d67))) (q (q (w 0x1a92257c76d095d 0x1ee437046a58f72 0x142e3dc850a8dc3 0x1a9a002c7bb0009) (w 0x1eec37146a78f76 0x1a7e3da869e8dc7 0x1b22355c7b50d55 0x1ed436746c98f6a)) (q (w 0x1c6e3da871a8d9f 0x1cda391c7b50e45 0x1e5c11147378f6a 0x1b9e3cb86e68447) (w 0x1b0a35cc7610d71 0x1d8438e46c38ec2 0x1c963b087248e3b 0x1a2a3a1c7610eb9))))) (q (q (q (q (w 0x1d84376468b8ec2 0x1aee38b86ba8ddb 0x1b12369c7170da5 0xf6c00b46c58e2e) (w 0xd9e1b3801687b7 0x5a1b1c363002d 0xd9400b47179052 0xda61b4801686cb)) (q (w 0x5a1eac3d5002d 0x218400b43e187c2 0x1d4e45c80168e8b 0x5a3aac8ad002d) (w 0x233400b475d9192 0x1db646080168ec3 0x5a3b8c8b1002d 0x22f400b47739126))) (q (q (w 0x1e5e45a80168eeb 0x5a3d2c87b002d 0x541f240178fc6 0x1eb641683e4802b) (w 0xf92005c00b07c9 0x21243d640118022 0x38e0cc80e287cb 0xda238bc18b0e2d)) (q (w 0x64c39d43698336 0x142e0c9850a8e77 0x1d1239bc1930e6d 0x20f43a94745903a) (w 0x1d5641887548ea7 0x1d823aec8550eb9 0x21343b6476190b2 0x1dc641a87708edb)))) (q (q (q (w 0x1dd23b9c8250ee5 0x20e43cb47759082 0x1e9641087a48f2f 0xbaa00bc7db002d) (w 0x69452847ad9452 0x1ec60d285168f5f 0x1ece0d289890585 0x1ed615582a913c1)) (q (w 0x1ee616582c50346 0x1ece4cd87790f65 0x2c00880151189 0x47c1b147bb924a) (w 0x47c46247c1824a 0x28e416147cd824a 0x1f243e186990ef6 0x1f6e0d285810c9e))) (q (q (w 0x7a43f1c6230a85 0x1f5c38482e09053 0x117c1c88686905b 0x1792424c483090e) (w 0x110410488618db2 0x144a43dc27f00d2 0xb0c2f886f90efa 0x224e2c081a50fb6)) (q (w 0x224a456c36b08ed 0xb3a3edc7db0bea 0x8be11782b30066 0x224e16b8ad302e5) (w 0x255c28985f10c99 0x10ec1dd48b18ef2 0x7440eb89e0916b 0xacc11782d09173)))))))) (q (q (q (q (q (q (q (w 0xa541458230845f 0x23060878686917b 0x14242d681d50a61 0x151c1d0856c9193) (w 0x233626a89a48743 0x10ce219843907a1 0x195a069c0d3029d 0xb542d2814f8c16)) (q (w 0x5cc56980970132 0x26962c185dc9313 0x2a52514c1d51579 0xe8429f4a458566) (w 0x7340fe85130a0e 0x175c2d585d903f6 0x11a450043a18c42 0x392234c63d09d2))) (q (q (w 0xad4235c46b0252 0x23122ecc0f502a6 0x22f43f94a0180ee 0x22f2528c851124a) (w 0xb82117c357045e 0xbba157c10f055e 0x189415882f70262 0x2b40644a79914a)) (q (w 0x2a36052818294fb 0x11dc4c482531295 0x133c084865702e6 0x5cc56982d49313) (w 0x262256ac4cf0212 0x71a4c4cad50c16 0x7542994ad5848a 0x2b6624788dc95af)))) (q (q (q (w 0x13a43dd4adb8876 0x118c4c44add89da 0x26260fd85d711de 0x142456fc5ad0a5d) (w 0x26261a3898895c3 0x1d82571c1d305c5 0x2b96496800b0022 0x2b9e04a80810199)) (q (w 0x332574c077156d 0x254040800b088a 0x2bb604b80c495d7 0xbdc1774aef814a) (w 0x64c289883a95e3 0x44c4604af3831a 0xe861d089189183 0x1d8c384896712c5))) (q (q (w 0x160428849638ede 0xd8445b88c715eb 0x18c44cc48c786b6 0x1a94386832e95ef) (w 0x88c38943198632 0xc62197c31506a2 0xc6632a864d0aea 0x1c361ff80310709)) (q (w 0x2be6084817308ee 0x2be257dc5750c99 0x194257ec463091e 0x14241d04aff8c6a) (w 0xb540ce8513040a 0xe8648680e7027a 0x2c065738ae91189 0x4fa581c4c30f75))))) (q (q (q (q (w 0xe6c15780ef0226 0x232432d86a90e42 0x1c2427186e10dc6 0x1ef44d187c90d6a) (w 0xe8409f40ef8822 0x122c334810d0c16 0x3bc26a89370c3a 0xeec1c3837106da)) (q (w 0x123c46e806f146a 0x13fc2ee84d10b56 0x29e423188c31246 0x1b7c35a833b11de) (w 0x1f0c3bd89d70f92 0x1f1c3b587c50f46 0x9ec13a884f0632 0x262449a890d0b02))) (q (q (w 0x2c0446e40ef857e 0x2bf2157c42d0876 0x12e4077439b8676 0x23bc2ec82af0736) (w 0x3be13f87f304e2 0x10ec46e848f11dd 0x6840e78318855f 0x1bc36f88b1040e)) (q (w 0x177c46e87a90f3e 0x13bc33485ab091e 0x18bc31889370c3a 0x160442782bf0c9a) (w 0xabc2f241a1921a 0x29e40d087c50f46 0x3bc49a858111de 0x23120d0c989121a)))) (q (q (q (w 0x2a12157c129025e 0xdac46e806f0876 0x118c0848477091e 0x160407781a10972) (w 0x262448688ef126a 0x96c12e865e81df 0xa0c35286ee8343 0xc6611d85928507)) (q (w 0xe6e1b983490e3d 0xb421d0c35b0046 0x144a208c2b105ee 0x15bc57d44e38ae6) (w 0x10e02185328b27 0x1c8612e82591579 0x10a464c33d0821 0xfa41b940438082))) (q (q (w 0xc661f683189313 0xbd253cc5090a21 0x1972542c6250262 0x11da57dc5750ae2) (w 0x1bc1dc4afd88c6 0x138e2b784e2960b 0x2c1e2c782370c9d 0x2bc2584ca3b0c9d)) (q (w 0x10bc1dc4af18562 0x2c3601a83629617 0x2c1e2c789f7160d 0x1d4a587c0210409) (w 0x2c4600580150022 0x1d72578c62515e1 0x42423b4b138216 0x2c3258bc463162b)))))) (q (q (q (q (q (w 0x18bc3344b0d832a 0x1e563ca85ba9633 0x32258dc6390cbd 0x13b4224817d02c2) (w 0x5f609780a50022 0x2c7605684490191 0x11242e083a50855 0x16ea58fc4ed015a)) (q (w 0x7bc29f4b218f36 0x443b84b238b86 0x2c9647580150016 0x19a24ecc9d90775) (w 0x118c2454b278c0e 0x2cae31f86569653 0x2cb619d84cd15f1 0x1042597c371076d))) (q (q (w 0x812598c33b0212 0x26f42884b3383aa 0x2cd62c683e90c9a 0x1424514840d0a65) (w 0x112c3dd4b3783aa 0x2cb458144438886 0x112e19d846315f2 0xf6c581c0950191)) (q (w 0x130c0be80ad0892 0x118c57c844b165a 0x176419d892510a2 0x114c580417d8542) (w 0x1764150817d0897 0x23bc49781850fe6 0x5f624880ef81de 0x1e32596c00b0709)))) (q (q (q (w 0x1354376478d8e12 0x135439c4b3989b6 0x1a2436a4b3b89b6 0x24b400a8ae48d13) (w 0x2cf62c085e495cb 0x8c259fc4210cd1 0xb3a14bc297051a 0x13fa167c199032a)) (q (w 0xcec16b49d993b2 0x2d0e318895a9683 0x2d1616a8ad302d5 0x7d25a3c6330c99) (w 0x2d262a1853d04d6 0x1972258c4b10af9 0x2640b94b4b8c62 0x2d3e05580c8969b))) (q (q (w 0xccc1684b51851e 0x2940624b538212 0x2b4c30882d496ab 0x2d6620d85d296af) (w 0x1f9c19d822f06b1 0x20d447581fb030a 0x3be0be80ef060e 0x5f61b6858d0a21)) (q (w 0x1a2c46081db05c5 0x22aa117c6e90dca 0x16361ae835b0766 0x14fa475c1290ea5) (w 0x196429e8a15942a 0x4341754b5b8c2a 0x16b4318896c96bb 0x16b431889dc96bf))))) (q (q (q (q (w 0x2ac63118ab093bb 0x2aea54fca9f0c9d 0x12454e4abb871e 0x2d862f98482953b) (w 0x17925b1c0ab02f5 0xe2c2974b658882 0x16b43314b678b5e 0x2dae124865696d3)) (q (w 0xd625b6c29506b1 0x2a0449d4b6f867e 0x166c0de85229503 0x14f4174853e96e3) (w 0x3ec03e814896e7 0x152c286852096eb 0x1d125bcc57f16ef 0x29ca5bdc127025a))) (q (q (w 0x2b2c1794b7d83e6 0x121a565c2b10c32 0x14345b94b7f871e 0x19725c0c6170a96) (w 0x4541a44b838b66 0x1ce41e888490222 0xe24207870a970b 0x103e4b3894f0b66)) (q (w 0x121c385c9830a5d 0x2bd62848af4970f 0x17725c4c9830a65 0x16b453889919322) (w 0x2e3645e83589717 0x2e3e014802f0189 0x2aea5c8c19d1161 0x1ac5524b9380d6)))) (q (q (q (w 0x253c4d18a64972b 0x2e5e39483b894cb 0x144a5ccc1051571 0x5dc0b64b9b8a12) (w 0x2e7608b848482ef 0x2c325cfc50d0c25 0x11dc16b82d1056a 0x2e8e2d58b809743)) (q (w 0x70a5d2c4a11005 0x12444574ba7849e 0x2eae34c87809753 0x1eac5d6c6f30589) (w 0x2ec618382d0975f 0x14525d9c4a11185 0x1d025dac6f90efa 0x10942e947418e9e))) (q (q (w 0x2ede2a1853d03e2 0x17725dcc12f0915 0x70a5ddc5111292 0x25445ce4bbd8b42) (w 0x181c5ad4bbf876e 0xecc52188c69783 0x2e72463c35b06ba 0x2e965d2835f06ba)) (q (w 0x122a5e1c2a70589 0xcec0b743a7874e 0x2f1e086817e978b 0x14925e4c2530b4d) (w 0x12644614bcb8a1a 0x1ca44a78ba4979b 0x1274455843b0b1a 0x2ea45e688b31122))))))) (q (q (q (q (q (q (w 0x24ec4a8858c9123 0x16361af88ab0876 0x22464488679117d 0x11445d2c0990199) (w 0x2f3604a816a9753 0x1482448c8911185 0x18345d3c525174e 0x2f462bf85e4979f)) (q (w 0x2b7a5e9c62505e9 0x77a56fc36106ba 0x9340e14bd58d9e 0x2f6630f866897af) (w 0xb8a5edc159064d 0x99c2e94bdd8d2e 0x2636142898c97bf 0xf425f0c62305d9))) (q (q (w 0x1a3a5f1c3f30952 0xd344ca468f8c46 0xd40e14be58696 0x2fa6286882897cf) (w 0xee2563c445158d 0x424169413b8276 0x2caa5f5c2b105f2 0x1a32595c2310672)) (q (w 0xb825f6c46701f2 0x253c4aa81170d2e 0x841a48be297df 0xb0c32882c50c9e) (w 0x1ed63da82c497c7 0x149a5f8c32d0ca1 0x153c5f44bf38b42 0x46c57181ae97d3)))) (q (q (q (w 0x1ba4372868b0d92 0x9b421485d08d93 0x26c626c89b08ba3 0x20da5fac5810a25) (w 0x6dc40d80ef092a 0x4cc09587171572 0xbe415889f91066 0x2b144c18486892b)) (q (w 0x1274417481b871e 0x20dc26c881b17ef 0x1c5a5fcc18f0932 0x2fee4d782d101ae) (w 0x2ff606b810b0e2d 0x215a38bc1270e2d 0x20ec5fc8bff8cda 0xccc0f7883f021a))) (q (q (w 0x1c5a0c5c18b108a 0x14c24a818b0382 0x2fec0298bfd13f2 0xbb417c82b100a6) (w 0xbcc17c86190562 0xbce24888328317 0x62c24ac4a10ff1 0x2bcc4de864c8317)) (q (w 0x213a38bc83b0b02 0x7bc541418b8316 0x261e4c38482908b 0x213a24ac1170929) (w 0x1b642f149bd8ce6 0x27e6381865e8db3 0x2a0e33486090915 0x63c24ac49505c5))))) (q (q (q (q (w 0x20cc0c588230322 0x12525fcc7090922 0x2fe43c044958e12 0x6340c985810a26) (w 0x20fa0c9c9bd10a6 0x2fe632e8a711746 0x6440c784950fad 0x1244419818b1046)) (q (w 0x125626c865c8317 0x62c5ff88238c62 0x12444198499106e 0x2ffa0c5c9bd10a6) (w 0x20ea419c18b0b5a 0x20cc41f8b810326 0x126441b818b0b56 0x62c33c884a8317))) (q (q (w 0x10841d6418b909e 0x213a419c53f0327 0x1a845fc483b8942 0x177238bc71709fe) (w 0x2e043d189bd8b56 0x2e2c5fc883f0fa6 0x136438b864b15e6 0x19b442588570876)) (q (w 0xb0c24c88370cf2 0x207c3bc899b031a 0x62e5fb81910316 0x11da0c6c139090d) (w 0x62c427419186f2 0x207e4dd86d48317 0x62c427863117fd 0x20fe33c884e8317)))) (q (q (q (w 0x1c4c1a7811717b9 0x16cc25d84bd0dce 0x136441187171286 0x88410e818f0c62) (w 0x1d243808843104e 0x10ec41d87f90f9e 0x12744178499106e 0x20fc425884f0316)) (q (w 0xbb20c5c84f17fe 0x1a64161418f856e 0x100c12985a4843b 0x62c33988528443) (w 0x1c5e30484768317 0x21123fcc3eb0981 0x62c42748278c46 0x15f4309418b85e6))) (q (q (w 0x38e19280e302ae 0x213a179ca2314e1 0x2ecc401418b8316 0x1cee1b0873a9007) (w 0x142a39bc3610e6d 0x100c5e4450b86c2 0xc662ed8318905f 0x2dca41bc2f91595)) (q (w 0x185c5cf483b8c2e 0x210e1f58b34907f 0x103a422c235160d 0x1c047440f89be) (w 0xf4c22b408d811a 0x18042a2408f88b2 0x10c420744578a82 0x21c404487f2881f)))))) (q (q (q (q (q (w 0x21c403d88c488b3 0x151611081728a83 0xc54068804313c1 0x80c16382c304b6) (w 0x1b7c34c8a0505c6 0x62c0ea82a70e12 0x80c11b82c284b7 0xa9c36f869904b6)) (q (w 0x1a24101425b83aa 0x28a40ea872104c6 0x10c068868a8d13 0xb1c28a82e30046) (w 0x1b544cd877912aa 0xb6444882a70dae 0x62c0ea81a50a12 0x96c00d82c68087))) (q (q (w 0xb6444882a70d32 0xec41f8837284b7 0x1e0428a8513003e 0x1c74021820504b6) (w 0x14240ea85330dd2 0x15c40d282a70d12 0x1cfa021c18b1452 0xdca230c63b08c2)) (q (w 0xfc431dc7390e36 0x1a24230839a8d13 0xec41f8823b0086 0x96c3c085150a26) (w 0x15c459b82d91122 0x81401f82031452 0x62c28481d50a66 0xe6e0d682c684b7)))) (q (q (q (w 0x75e0eb805f0409 0xec64aa894f17b9 0xe3c22f81110909 0x1a265da82c688c3) (w 0xb7a38ec5630421 0x14ba16fc315062e 0x45c09f452f871e 0x1cfe4848b108e43)) (q (w 0x1382425c1110905 0x1212270c6e30ebe 0x160c288475f871e 0x11da427c5f706da) (w 0x16f21dec9c3077a 0x13ac3dd485384c2 0x1724334485789e2 0xcec14283589213))) (q (q (w 0x249411849bb860a 0xb4415982cf1376 0xcec18282d70362 0x26624ddc4a10206) (w 0x128447f49c393ee 0x27de2c08b5e93c3 0x186c2a3857914e9 0x28a617d82ea9447)) (q (w 0x29d612c82610bc5 0x1eba565c5f31705 0x16144ca4af38ef2 0x62c28a851307e2) (w 0x18dc26e865c960f 0x1c9e39383989623 0x62c26e84df1329 0x113c223800a966b))))) (q (q (q (q (w 0x2dce3068476966f 0x22e23dcc18b0f71 0x62c34048b98316 0x160c580048d03) (w 0x1a1a1a4c18b0691 0x62c34546878316 0x1ba60c586e88d17 0x1b92375c18b0dd5)) (q (w 0x62c35246e58316 0x1a9e0c586a68d4b 0x2122111c18b0445 0x62c4ca48498316) (w 0xa0e0c58282932b 0xcba1d0c18b0741 0x62c460432f8316 0x8be0c5822e9183))) (q (q (w 0x2f925c1c18b1709 0x62c3da4b858316 0x2ece0c58be28f6b 0x21920c5c18b0d91) (w 0x124c47746c98922 0x12844034493902a 0x124e2498bb58922 0x2f264ca836d0a21)) (q (w 0x23125f1c4a11025 0x772078c0f101f6 0x1d6a5f2c68b0da2 0x1fe63fc875b8dce) (w 0x14ca5fbc68b0dd1 0x153c29f4bf98726 0x21925fdc50d03d2 0x17ba5fec8e5034a)))) (q (q (q (w 0x1a725ffc24f048a 0x26aa34ec0710d02 0x10ec2f149ab8876 0x185430b891c9803) (w 0x2c00887968c2b 0xf42601c8fb002a 0x27e45024c058692 0x16e60ec85b9069a)) (q (w 0x8424fcc1a5058d 0x5ca603c2170052 0x28ba604c25304a2 0x1d5c25f4a2f832e) (w 0x134c39c4c0b8dc2 0x7845084c0d89ae 0xc0430c82eb05de 0x181c30783269423))) (q (q (w 0x2a2e0e68a8a981f 0x3046153811705c1 0xeb25fdc62317f5 0x6941044c138096) (w 0x1ce43918398982b 0x2ee61d58bb88e47 0x258260bc1d51409 0x124459249618c62)) (q (w 0x306e2c489949833 0x10a503ca070f4d 0x305c161834b0482 0x268c4aa899b054e) (w 0x1b5c3bc85130daa 0x3062021c509034a 0xf661ec83df07c6 0x80a1efc4a11021))))))))) (q (q (q (q (q (q (q (q (w 0x3f40a442038086 0x20461c783b287c7 0xa9c10489cb0585 0x45c1d84c19834a) (w 0x307e08b8486983b 0x177a393c3490e4d 0x2f9c2904c218b02 0x117c39e4c238a46)) (q (w 0x309e39b873c984b 0x120a614c3830a4d 0x13c0c14c2b8232 0x9042894c2d80a6) (w 0xb40b74c2f847a 0x6941014c3182e2 0xe3c540420383aa 0x87610e87d69503))) (q (q (w 0x2a02619c06f0411 0x2652540c94f1346 0x1e0c55e4c358b62 0x4ec2434783941e) (w 0x275c46c843b071e 0x16b441187d10e96 0x24b426c86731252 0x20ec48a83df0cda)) (q (w 0x19e4490857b0af2 0x4ee1ec867b11f6 0x4ea1ecc68b0da1 0x17dc297413b8c52) (w 0x1f443a587871276 0x13fa1efc4d91046 0x15ee21d857989b2 0x23662888a430765)))) (q (q (q (w 0x23ee2c285831329 0x1a5e34986971059 0x14ba416c9d514e1 0x20b43e885f70f0e) (w 0x20b61c785ad14e2 0x2fd248ac1a50585 0x1b92490c509034a 0x136460f49299182)) (q (w 0x27560748c04925b 0x1972521c2a90585 0x12025fac4db0b6e 0x307e1c7845d09ba) (w 0x1bd261bc6a50f1d 0x1bd623382b9024e 0x62261cc1cd05d9 0x1bc1dd4c3b8d86))) (q (q (w 0x1b940e98686987b 0x31060318686987f 0x310e31a832b0c9d 0x16d43724c45932a) (w 0x31263188a70988f 0x774625c6a70d99 0x4ee09d8924989b 0x14c2492c03102e5)) (q (w 0x16b45388c4f8be2 0x314e0ea8a8098a3 0x3b262ac11b0d0d 0x14c2354c6810d52) (w 0x179262bc25f04c6 0x10ec27f42418482 0x17c08a813e98b3 0x82412c81de98b7))))) (q (q (q (q (w 0x1a41044c5d840a 0x3186022820498bf 0x247a631c71106a1 0x5540bd4c658bba) (w 0xcc4111870e98cf 0x31ae17e82ea98d3 0xbba5eacbd50dc9 0x2afc6284c6d85fa)) (q (w 0x31be0f98542957f 0x162587c01b161d 0x1772638c0a500e6 0xf42204c409081a) (w 0x198c330840d0c6e 0xa9c0cf86c698e7 0x29402c46c7834a 0x18e418a866098eb))) (q (q (w 0x31b630f8c6c98ef 0xe241c786ed0e75 0x9ec13a86e498f3 0x165c2af852898f7) (w 0x290e1958a4298fb 0xe3c1e886d303bd 0x17d432646d38712 0x320618282d698ff)) (q (w 0x320e0c184290cd1 0x81201fc03f18c1 0xfc24280410076 0x1060178bd6807f) (w 0x70a5ebc5490a41 0x14345eb4c618b3e 0x8c609d823097af 0x1eb24f8c13b13e1)))) (q (q (q (w 0x4ec19c47ad8276 0xcce09d83328673 0x29da4efc13b13bd 0x4ec0054a778276) (w 0x22f609d88bc8017 0x52008c13b0021 0x4ec57540158276 0x2cb609d8b2c95d7)) (q (w 0xa5a5a9c13b16a5 0x4ec5c642978276 0x263609d898c971b 0x2cda595c13b1655) (w 0x4ec5084b378276 0x4ee09d8a2e9423 0x223a517c2ad0f55 0xb6c3d54c858cd6))) (q (q (w 0x28be31a8a2e85b7 0x1382643c12d05d5 0x30242d244e1970a 0x1dca644c6570806) (w 0x5ca645c00b002a 0x166c2914c899912 0xee22cdc561036a 0x9dc0c3405d80ba)) (q (w 0xee01d83b884ef 0xda646c98d06b1 0x17d41614c8f812a 0x2f2e2a78bca9923) (w 0x60a649cc910ca1 0x2642d24c958ba2 0x325e0b98657012e 0x145a484c61b1211)))))) (q (q (q (q (q (w 0x2ac06245178b02 0x326e0aa82309933 0xce40b9816f012e 0x2dbe1488b6e993b) (w 0x322a64fc10d1309 0x16c42f14c8b8022 0x328e12f81dc9943 0xbb2646c1551919)) (q (w 0x188c0f488290c1e 0x329e646816e994b 0xd64200829b0141 0x10066468ca702d6) (w 0x1e5a646c11d0d05 0x197a3cbc127025a 0x8fc1614ca78b6a 0x32ae4c782309953))) (q (q (w 0xeca656c5b50bbd 0x49c4624caf87d6 0x20cc2a14cb1825a 0x14fa659c5591067) (w 0x260c3af4cb58646 0x14a441780369307 0x32e601188b4996f 0x314265dc5d10301)) (q (w 0x1d343a787890faa 0x32fe6098216997b 0x29c432e8ba31109 0x4d602381349747) (w 0x330608e81211189 0xcec4a084130801 0x111c22787ba8827 0x8c450b8a449283)))) (q (q (q (w 0x2e265c48b9c9987 0x2e7614481e3042d 0x1fca662c4e70f75 0x32c3f94cc7830a) (w 0x2bbe03a8aee9993 0x332e2078389172d 0x271a544c5ad1511 0x4743a94a3b9476)) (q (w 0x148c1fe85a6823b 0x7941438210999b 0x32b60d08cac999f 0x8c22efc2350bbd) (w 0xb4416b82b30362 0xa4c5774cd18666 0x334e336891c95df 0x197a60dc5871835))) (q (q (w 0x115c48c4cd584c2 0x17362e6866899af 0x33662cc83770a51 0x115a66dc3870901) (w 0x7a41754cdd8b56 0x33861c78ae099bf 0x338e26f8395170d 0x27ae0c185d113d5)) (q (w 0x32ca672c3911809 0x18042924ce783d2 0x33ae0ce8b9a99d3 0x1d720fcc26503f1) (w 0x2e5a3aec127025a 0x33b62d6838f14ca 0x28461868b6f1421 0xb8c5b7c25f065d))))) (q (q (q (q (w 0x10cc27f4cef9822 0x30de61b859099e3 0x33ce21d830b1275 0x2de62ee836b16f1) (w 0xe3c49d85f10e15 0x1864673470b905a 0x33d60ab816c99cf 0x84267bc32d16dd)) (q (w 0x72a67cc195032e 0x185c6594cfb980e 0x20a41df82169967 0xe5460243bf83d2) (w 0xe1c66e4cfd872e 0x33fe05680ca99bb 0x23fa680c72d0bb9 0x19244c0867709b2))) (q (q (w 0x34161d685469a07 0x31a2683c32902e5 0x342618a823d847a 0x2e02685c30119bd) (w 0x1e742ee4d0d8646 0x16b43854d0f881e 0x34464d1825a8e17 0x120a363c1a30d8d)) (q (w 0xe445274a199432 0x1441d64d1383a6 0x120c0868abe9a2b 0x2afe4a789a312ce) (w 0x344268bc06d1549 0x144c3c087770dbe 0x34461538509034a 0x2d2268cc06d1465)))) (q (q (q (w 0x6a46254d1b8326 0x1b3c63d41dd83ba 0x336a625cc5d0412 0xbfc43b4cdb929e) (w 0x54c4a24d1d860e 0x348636382c69a3f 0x8c2520ca41027d 0x74c50c4d238162)) (q (w 0x31842924d258236 0x263410b4c618a42 0x6ec5e549a19342 0x32d42a1437d86fa) (w 0x1eec2228b009797 0x5cc0ab81530132 0x443aa4cb582de 0x280a3aac0150016))) (q (q (w 0x17045724a0386ee 0x154c46e4ae58b7e 0xa3c53745538aa2 0x55c04f87ba851f) (w 0x195a04fc16f02e6 0x1972262c63d098a 0x73466e4a6f92ce 0x29be2d58a6e99bb)) (q (w 0x138a693c25302d5 0xfa3e5cafb0f96 0x227201fc6d70e92 0x34a62d585ad1702) (w 0x2c0a0efc3d903bd 0x12b40a843d9966e 0x103c2d98a86895b 0x289445a4a878862))))))) (q (q (q (q (q (q (w 0x209e2e48826944b 0x2f6259bc5af1869 0xb0a5ecc123192a 0x3ec5254c35833e) (w 0x5bc09080f081f7 0x325608d8d129497 0x2d4058826d1a09 0x2d62af8cd88163)) (q (w 0x29b266cc3ef0741 0x188c5914a6d89e2 0x1c9e1ae87269647 0x330a652c2fb1949) (w 0xd743914cc38666 0xd861b08c788e47 0xefa209c3030825 0x15bc60d43bf8ab6))) (q (q (w 0x23ee2b788fa9837 0x2cda63cc35d19f9 0x9a40584b378ae2 0x332e2188cca8163) (w 0x1b4a12dc1a504b5 0xd7463946d38722 0x2c1e2718b0698e7 0xf0c1e08b9d0b49)) (q (w 0xacc11883fd070a 0x1c12781c7059e 0x184423b851f1742 0x133c168860b0cae) (w 0xb3e1a3810905ae 0x1b4a1a3c57306c1 0x2bec639436186ba 0xf0e03787208783)))) (q (q (q (w 0x96a28fc2670461 0xbd22b9c9a30db6 0x33122d2c5ff0c16 0x16b439346d389ca) (w 0x2ad465547218b66 0x14ce3c685328e4f 0x2ad627885c7158d 0x5fa563c3a318e9)) (q (w 0x68c1634b9d82ae 0x2e242fc8a4e9743 0x28941044b89822e 0x173627885cc944b) (w 0x14342a585c716b5 0x31ce3d1870496b7 0xbba662c94b02e5 0x1d8267ec6010c1e))) (q (q (w 0x16fc5544d05825a 0x2aa60cb819b10b2 0x2202689c49911a1 0x4542414d2b8932) (w 0x2bce4cd8af29a5b 0x120c4c3845f0e41 0x34c624b88fe9a5f 0x219a699c49911e9)) (q (w 0x1dc63a4d358932 0x34de0f983a3025a 0x226269cc4d91909 0x18fc5284d3b8932) (w 0x23140f98ac69a7b 0x2b1e08380f71962 0x1fcc64b8d3d1969 0x28045634c978686))))) (q (q (q (q (w 0x1fcc64b810701ee 0x229423c84a5099e 0xcc5614a0189ea 0x15341bc89cf18c2) (w 0x1294563c50d099e 0x19d40c283431402 0x19cc40a847909ea 0x280433b88fe9403)) (q (w 0x171c3344a018ce6 0x6640cb82f098c3 0x32d61f78374992f 0x8c269ec45d1329) (w 0x41c0b94d3f83de 0x2b40c14d41812a 0x273a6a2c4e71a87 0x32a6a3c50d0a9a))) (q (q (w 0x352605681830832 0x156467380551051 0x26c64d8893699cf 0x2634603855b0949) (w 0x28a41768cb1056e 0x21440f4862305f6 0x19dc3398a2988f2 0x352c33988a49a97)) (q (w 0x6ec5334a019402 0x10dc1fa4d4b8a1a 0x1ce21fac58306da 0x120c424845d109e) (w 0x253c26c840f109f 0x353e15482c49a9b 0x16ac2a3860f17c1 0x259c2438987070e)))) (q (q (q (w 0x2f926a8c623129e 0x33744c34d5388be 0x355649683b119bb 0x354a535c0f714d5) (w 0x2fbc1d88483069a 0x45c16c8891129e 0x253c4b38d549aa7 0x19826aac4d9022e)) (q (w 0x6026abc7090fae 0x10641378c9b9936 0x1e744de4d598836 0x15fc6aa84571ab7) (w 0x1154262855b0746 0x19d44978d590022 0x3140658099085a 0x23140f58aef014a))) (q (q (w 0x133c6a08a6b0536 0x16c0c287f30686 0x23fc4288117027e 0xe6c6a94d5d8cee) (w 0x24b42a78045121a 0x266c4a78d550762 0x13646ae86af0d5a 0x7ec08b852b11fe)) (q (w 0x19cc4bf8677054e 0x19cc4454d5d9402 0x117c6904d5d9aba 0x224426c834b0906) (w 0xa9c17181d305b2 0x253c60889811a43 0x1abc356899b12aa 0x357e49181170c92)))))) (q (q (q (q (q (w 0x253c4b38d2f1259 0x24bc0d282c70de6 0x24dc33a8d03121a 0x23741a1866b158e) (w 0x4fc1e18c5b00c6 0x21c433b88ff1abe 0x28041538d5d022e 0xdc46a64c5b8ce6)) (q (w 0x35542a88889116a 0x221c08b82d91122 0xe1c5398883190a 0x34e41d88487039a) (w 0x253c52384991102 0x1abc35686b10ef2 0x127443e83c300de 0x357462d888b10b6))) (q (q (w 0x33fa43eca01022e 0x11424348818112 0x21f643e88149403 0x316e28985071075) (w 0xd8a43ec67310f9 0xdfc1f28011002a 0xd9c23b4c858706 0x440058b2d002a)) (q (w 0xdb46724b2d87ca 0x1202672c3bb0772 0x1e521aec35d06be 0x121c4c38849081a) (w 0x1e5602a82ea86bf 0xdd2697c4790949 0xebc2524d398e32 0xa2c057826e9abb)))) (q (q (q (w 0x2cac3dd81ef0b96 0x23745638545098a 0x5cc04c80971aba 0x133c51481850fe6) (w 0x229442888ff0686 0x39c23c86770cea 0x98c4a340af90fa 0xd7e1af89870906)) (q (w 0x62e0d2819f0315 0x1a4c38487d71361 0x136408b86591822 0x23146a08cc6898b) (w 0x1c824d8cbe50072 0x129446283af0072 0x1f5c32e84770062 0x286438485f308b6))) (q (q (w 0x5cc4d882e31436 0x11e4262834d14d6 0xa9c16c8891022e 0x7ec33b88ff09b2) (w 0x133c1a1892f0a56 0xd641458c9c898b 0x23fc1a181850fe6 0xc4442884cf0cee)) (q (w 0x2bc16c80e7098a 0x19d443e80e901d6 0xec45008d52815f 0x222a262c94f022e) (w 0xd7a057c673015e 0x62a1afc94f12ce 0x62e16c8891054e 0x1c8633580af126d))))) (q (q (q (q (w 0x2bc390864912f5 0x17621f805c815f 0x1374390c45d0905 0x1aa640186a890fb) (w 0x17942f1858b188d 0x162e39c8c7b086e 0x20524d8c45f1855 0x3443544a01815e)) (q (w 0x28063398a009453 0x2b1e1a681cf1409 0x31a615c49b11fd 0x46c5714c47814a) (w 0x2c863758b2095c7 0xe826a9c2a71229 0xbb21d0c2cb0556 0x60a6aec6030c22))) (q (q (w 0x2ac6a4817b096a 0x1fcc03588dc896b 0x358623286129abf 0x184c23b80db0579) (w 0x1a6458789f881b7 0x34445cd87810dbe 0x2c3e0ea82a7034a 0x2fba4fec5fb13f9)) (q (w 0x266c4aa894f1a42 0x1f82688c6af0d5a 0x6143f54d21830a 0xb8c2fb85329ac7) (w 0x34441e14533949e 0x14ca527c11709b2 0x2b125c4cb890bf6 0x40c4a64ac583aa)))) (q (q (q (w 0x2e2608b8b88929b 0xe3c5c44d1183aa 0xea42a34d6583aa 0x30126b3c5cb03e2) (w 0x180c23b4c0588ba 0x296e52d83c29ad3 0x4fa1f2c3e506cd 0x1440c14d6b81ce)) (q (w 0x35be07381909adb 0x2afa6b8c12305d5 0x1c2a55fca710be6 0x11da385c82d0be6) (w 0x127c386482d8206 0x5cc49f860908ee 0xd0c26780fd0a8a 0x2b4c51e893e8e1b))) (q (q (w 0x151608481730a8a 0x28f657c8b5702e5 0x1eca260c75b0981 0xe860d289150742) (w 0x22d23adc0730291 0x32223d9c06706e2 0x133c2a24b57899e 0x98c2dd45458686)) (q (w 0xacc5c64c898cba 0x14a4286856a9ae7 0xdac2bf819d0a4e 0x1b455785e50412) (w 0x83a557c3af04fe 0x16b45884d758536 0x213e1c4884e9623 0x319262ac11918a9)))))))) (q (q (q (q (q (q (q (w 0xdd2632c56f0ae2 0x35de1dc83b3003e 0x35e607580e90691 0x104a67fc44519fd) (w 0x216444784138212 0x1c9639286d09af7 0x15962b28379078d 0x341255fc967157d)) (q (w 0x1bf43fb4d05824e 0xfe41fb85209afb 0xb1a6bfc45507ef 0x35be15286111ade) (w 0x28fa6c0c4d10e15 0x4b417a4d8388ca 0x2cbe0328b2e9b0b 0x361e08a8397090d))) (q (q (w 0x2992425c45f1095 0x14d26c4c115072e 0x362e4d18a6505ba 0x121a62fc27f18bd) (w 0x1824456484f909e 0x22b60f98d848c13 0x1c2a614c1c11851 0x237448c892f1a06)) (q (w 0x19cc33a86491302 0x361626c870a9a07 0x28026c6c6a50ddd 0x19d468185450e1a) (w 0x1c3631582ce8a8b 0x340e31c834b0cc1 0x363e48f843b18c9 0x3646491849111d1)))) (q (q (q (w 0xbba566c5c11599 0x73c61f4d9385fe 0x122453d83ac987f 0x14fc2a182f10b82) (w 0x30fc46082e285e3 0x29ee15380e901d6 0x14fc29e805703e9 0x17fc3028a9480af)) (q (w 0x28b412c82089b2b 0x308a6cbc1a500de 0x34fa6ccc523049a 0x34fe2868547032e) (w 0x198e26d85b30cc5 0x2e226c1c4c31b05 0x144a5c4c1db072e 0x152c29e41ab8356))) (q (q (w 0x2f6a6cdc6170a1a 0xa8a19bc63f066e 0x30d25edc2270456 0x2a9c5334c35865a) (w 0x10fc5574aa78382 0x1bac3c88594955f 0x269621c89a48b2b 0x306a6cec54b0a49)) (q (w 0x17726cfc6350c66 0xac2bb4da1966e 0x33461818cd08aef 0x29ca5d3c55d174d) (w 0x8a611481971a1a 0x34363fd84a110a1 0x20ca6d1c4a10ff5 0x20ce0cd8197001e))))) (q (q (q (q (w 0x148a657c3ef195d 0x2a0a6d2c19b032a 0x60c30e84230852 0x6542af89ce9507) (w 0x2d745324da78336 0x244624b5d8b5a 0x1dc26d4c00f0026 0x6645424dab8922)) (q (w 0x361442c4dad832e 0x4c5f08a970eea 0x65c00780090332 0x36a20cccdad106a) (w 0x121a0ccc19905fe 0x6643b94dad8712 0x66600780090026 0x65c30b89bd0a8d))) (q (q (w 0x23143b9c43b0336 0x1e7c39c88410b06 0x11741c3838f0712 0x120c24388490ef2) (w 0x3c0048013109e 0x2712415c8471056 0xeb420b8a330846 0x9fc3b98017070e)) (q (w 0x21542c085e504e2 0x4c65987450a8a 0x66c0cb800f0012 0x143c23c843b075e) (w 0x21443a687a3148e 0x16c1868d74882f 0x6141dc881d002e 0x1dd4686838f158a)))) (q (q (q (w 0x3c0048013082e 0x291c21d8197032a 0x664428874d0f12 0x15146598850882f) (w 0x11e40cd8197001e 0x1de43cf87728337 0x21542c0851110a2 0xe3c1b888410336)) (q (w 0x121c41585f7070e 0xebc28784170906 0x29cc5ad83ac8337 0x8a60cb800f0452) (w 0x207414d830d0e39 0xe3c0c28d11002e 0x175c11487751a1a 0x65400780090026))) (q (q (w 0x11e40cc83af032e 0x4c462819b107a 0x368a00bc00f0012 0x23140cc8017022e) (w 0x5e00780090026 0x36aa0cccd8d0501 0x3c0098009002e 0x19b442c401790a2)) (q (w 0x5c248883509b2 0x3c0048013118a 0x66e24888c4802f 0x2d1a114c71f06e5) (w 0x28e41cd44178976 0xe6e0d6899b0ef2 0x36a400b849d1061 0x1bcc2b986f8802f)))))) (q (q (q (q (q (w 0x126441c4573854e 0x3a45fb4017802e 0x2400b88c48e3b 0x34b200bc00f0026) (w 0x12fc345845d09ba 0x1d0e3a180eb01d2 0x193a3a2c2c10a2d 0x1dce2bf882f1a0e)) (q (w 0x2652393c1310e4d 0x9ac2e9481d96ce 0x3102415c5430a7a 0xaac1548c7b00be) (w 0x6944fc8a0f040a 0x1e243eb8c5080bf 0x29da418c7050e12 0x25c0b548398156))) (q (q (w 0x211e24e88c49083 0x274c19681a91921 0xf84423875490ab 0x1d5600b83d507b6) (w 0x277a423c4b91629 0x92c53f49bd8ac6 0x28e66048527138b 0x20aa53fc2451559)) (q (w 0x36143ba86170c52 0xd941b485d70ec2 0x1264601819b164a 0x5c1f083d507b6) (w 0x14ba0cdc66d0eaa 0x32b44ca43e18b5a 0x1d560cd88c48a5f 0x2ae23bac5f30909)))) (q (q (q (w 0xc92556c2b105ee 0x358255ccbed08ce 0x16cc5a54ac58c82 0x2c9624e8544962b) (w 0x311a5a3c0e90009 0x255c6494b6780ee 0x17c43284bed9336 0x26b603a89ac97ef)) (q (w 0xc1c0848d7305a1 0x240c42c81850fee 0x2b32601c8190932 0x359447043a5874a) (w 0xcec6014c41923a 0x300e49b888f0942 0x22c252ec1d514b9 0xa9c52d4c478b02))) (q (q (w 0x33f4314852094b7 0x35944548d0505fe 0x70c1278b77123a 0xafc01984750392) (w 0x1274470849111e6 0x312628c8751032 0x1fda648c0cd083a 0x13340058c91030a)) (q (w 0xa412288190986 0xafc56981c50392 0x8120e4c4991206 0x277c36b860f1872) (w 0xbfc33c862917da 0x277a649c9390c32 0x2e042a5850d15ca 0x277c0aa8c0e95cb))))) (q (q (q (q (w 0x19e41948629171a 0x359445482ff1926 0x6143fb8ae5123a 0x72426784c3099a) (w 0x67442c84b908e2 0x124447984991206 0x206424e88e100de 0x18a44f841c990ea)) (q (w 0x22a46c98d050cf2 0x1194572891d1aca 0x11dc5b986030c22 0x1274470881910ea) (w 0x2f9a572c49111e6 0x27164818ae5138a 0x15762ae85990a41 0x3504066828b14ed))) (q (q (w 0xbc2bf887b0fee 0x2f3c2908d7f0052 0x24cc481819d10b2 0x2dcc2ae862910ea) (w 0x27141e9837f08ee 0x5ca4e2c49d1032 0x2b4c0e2824b8496 0x314424c82bf138a)) (q (w 0x72649b86730392 0x27160ea838f0a65 0x72649b84a10391 0x1932569c4a1126d) (w 0x253c3e48ae58eea 0x2e3a5e7c6f30d32 0x284453b8d050156 0xc3442c88a91afa)))) (q (q (q (w 0x1bf2508c7f70536 0x3140558b8f94ee 0x2f9e14d8029005e 0x2bbc3b080f71a3d) (w 0x8b441f85ce95df 0x5ec0c080df084a 0x1d43b0846702a6 0xb8c0e689a104de)) (q (w 0x23cc379811712aa 0x29dc24889f30156 0x1bf42b18329066a 0xa9c5f38aef0396) (w 0x6143fb829b1422 0x19ec33c86731206 0xafc0ce8859061a 0x24dc0e48ad31032))) (q (q (w 0x8b62fa89988393 0x1df434c87c50586 0x26862c08b9b0f02 0x8c20e4c1c91805) (w 0x2cca508c2ef056e 0x32440054aef80de 0x2a599c4cd0986 0x30fa601c4cd0986)) (q (w 0xfa41ba4c518656 0x34162868d9c9927 0xb22683c4e91909 0x1df434c87c5045a) (w 0x8b62c08b9b0f02 0x31d2164c45f1809 0x2944e684b504ca 0x8dc11a82ca84cb))))))) (q (q (q (q (q (q (w 0x185450a8d9a980b 0x304c4d946158a1a 0x199c41585d305d2 0x199e21286170c56) (w 0x253c60e8a91090d 0x20c45ee49b3822e 0x2232418c1d5197a 0x124443f488d8ce6)) (q (w 0x2a462288b50942b 0x15da4ffc29b13fd 0x6ec291852507fa 0x15de6c28a1487fb) (w 0x259c4e38ba31105 0x28563b2876312ae 0x2d4644686310af6 0x333c1c2851b1965))) (q (q (w 0xcd453b80990276 0x29ac23b816d067e 0x66c23380f702a6 0x6143ef829b135a) (w 0x21fc3ff8b510972 0x15dc44284910942 0x2a3a0cdc3af1042 0x22f45c68a7703de)) (q (w 0x19842d5834f0626 0x213a28dc6311046 0x1de43a589d70f66 0x283428d87cf0fa2) (w 0x221c43c88831462 0x361444286311042 0x21dc44686791112 0x22343188a148a37)))) (q (q (q (w 0x220e4f784fe8aef 0x25ca50ac66d1115 0x12444454a318876 0x2f7621d85dc9747) (w 0x250a609c6791115 0x55c0c046978d2e 0x34b613d85e49a1b 0xd345c2879d1836)) (q (w 0x221434b8d550696 0x45c66584bd0976 0x21fc26c8b511b0a 0x25cc21d806f0922) (w 0x3474316885b0ffe 0x221c43c830d061e 0x222c4468a15111e 0x27fa68ecc131112))) (q (q (w 0x34b442d819b17ce 0x1f7c3148d550f3a 0x12f44428185170a 0x1ffc26c8b511b0a) (w 0x221c24884a110fe 0x21e460d8d1d1042 0xd2c445888d069a 0x222421d8a15111e)) (q (w 0x13fa0cdc9731826 0x12ec26a85771462 0x24b22bbc88b111a 0x21fc3ff8a318712) (w 0x1d2c4b984910942 0x16cc26d8b4b0fa2 0x66a5f3c88b111a 0x304c4448be70aee))))) (q (q (q (q (w 0x1a5a0cdca15111e 0x1ffc2bbc4d9022e 0x223424884a110fe 0x222c50a888f0336) (w 0x257c09681928337 0x186417482ed05d6 0x27c41e9882a8327 0x49c28d87a50a1a)) (q (w 0x1864324810d025a 0x1bc66586ed0e2a 0xebc0c98ca510b6 0x3614442819b10ee) (w 0x6143ef8d1d0c52 0x12ec44384a10ffe 0x22245a884bd10f2 0x2e8c43f84d91826))) (q (q (w 0x222c4468a15111e 0xadc19f8b8c8327 0x1f7c0c982ef0f5a 0x221425087ff030a) (w 0x20845d1887f1b0a 0x304c4448a15111e 0x66c43b86191a3a 0x222c69589731116)) (q (w 0x66e31083a48327 0xba6642859917ad 0xe9609886250915 0x122e03280610d0d) (w 0x60228dc13102fd 0x19a23d2c3591072 0x1c6c6bb47df9976 0x20865b687ac8fff)))) (q (q (q (w 0x19820cdc5490335 0x10bc27f485b9912 0x19bc2ea487789b6 0x3dc23b45d58bde) (w 0x11aa43cc37908ce 0x31dc1a7415982b2 0x18c43308b4b04c6 0x12da235c6ed0e2a)) (q (w 0x130c67a44b78986 0x1c561c08afc8cc3 0x28da43fc0a50191 0x221614588bd14ee) (w 0xe9a443c38315f9 0x255c58443a7825e 0x3ac5a348898ef2 0x22362268b669117))) (q (q (w 0x5ea447cc671179 0x55417a895f816e 0x7c1b94973856e 0xeb420f8b3e942b) (w 0x188c1d18c6e946f 0xb44173868c8747 0x7bc17a42e78562 0xeb259fc6230d1b)) (q (w 0xc8c09580150f6e 0x1f8c29f82f50842 0x184c50b8645001a 0x188c28682b108ce) (w 0x1916113822b0026 0xc8432280f905cd 0x188c2338613064a 0xb52173c2b10a1a)))))) (q (q (q (q (q (w 0x148c128832581f2 0x14340f78231037a 0x191617380130562 0x191415880d705e9) (w 0x94416a47b78c46 0x525a3c1bd0a46 0xef231eca030c7a 0xeb4309863d0962)) (q (w 0x209c59f812b01c2 0x10843db8b470462 0xb9c32287e30a7e 0x1434311800d0026) (w 0x369c41940e18562 0xbd2173c017109a 0x14ec1d682f580aa 0xef62e086230562))) (q (q (w 0xd8e2928a6706c5 0x2c34258c5e70a41 0xef42a181f306c6 0x188c17380e10a1a) (w 0xd940e08362877b 0x143429f853d03e6 0x14ee31182e701c2 0x70431ec7550ed9)) (q (w 0xbd43f1464586c6 0xac4286864503e6 0xb9e31182e701c2 0xb9c1de83790961) (w 0x14f2173c50d0a76 0x2c341b285210bce 0x3841b186450382 0x14fa070c6230a1a)))) (q (q (q (w 0x5c4268da50bce 0x188c28680e1032e 0x188c1d58c6e81c3 0x38628682e701c2) (w 0x317200bc0171099 0x1c641ba8001004a 0x637186e10d9a 0xac4311868d0461)) (q (w 0x65e0708549002e 0x65c0de834505a9 0x188c07c82b11572 0x174a0cbc1270a1a) (w 0x195a173c57d07ba 0x188c45642f58996 0xef60de8bf286c7 0x42258c2b106c5))) (q (q (w 0x2ac2265c5c7158a 0x42c556453b824a 0x3842a484b10c7a 0xbf41ac40e1832e) (w 0x12c66428520832f 0x2ef468246458b42 0x152c2868c850962 0xc8c115857c8d1b)) (q (w 0xe643928ca28edb 0x18562a586148733 0xb8a392c1210eb5 0xeca3adc2e11946) (w 0x103c205859106e2 0x1a1a1d9c5710dda 0x26541d9840b0076 0x121c240845d08be))))) (q (q (q (q (w 0x1b9459a87911696 0x259c4a786e90dd6 0x250c1318b4a8077 0x102e0aa81808767) (w 0x5a2c8c8850199 0x369c00b47919552 0x1f8e2a78d4a8f6f 0x56230ac52b0c29)) (q (w 0x42c55341598576 0x213630c8d92904f 0x12da456c5491599 0x13c454144b788ca) (w 0x16562b785949407 0xe62541c6231a7d 0x15c45904399808a 0x96e153825a954f))) (q (q (w 0x21222dbc5b719c5 0xfac3fc484986ba 0x107620e8d588ff3 0xbc251ec1091479) (w 0x266c1d042f18c46 0xd761ae884e8743 0x2aba235cafb08d5 0xdf431e484f83f6)) (q (w 0xa7c440437d8572 0x2aa6005863c9103 0x2ab631984a90ca1 0x1dec2f282350a25) (w 0x17dc3e287a30f86 0x2abe17b82ec846b 0xb8255cc631138d 0x320218bc317062a)))) (q (q (q (w 0xea445640ff81fe 0x185c286855d0022 0x223604c888c8abb 0x15cc00f801b0d11) (w 0x75402189f3040a 0x6e0d28509054e 0x8c22b9cb730a49 0x4cc5e9459b8b36)) (q (w 0x183c15b859a915b 0xce619c893e8b37 0x98e12f82630a69 0x2b161dc8c93076d) (w 0x4fa566c4eb1739 0x1ac5ca8a499492 0x295c37f82e4961b 0x27e4075825a85cb))) (q (q (w 0x1e2436d87011336 0x1bfe171825b8e0a 0x20aa558c12d1561 0x4344264b21875a) (w 0x14b62968986967f 0xc0c10b86470275 0x7a41df82f08c8f 0xeb402a89cc85e3)) (q (w 0xefe19184210162 0x20c25a3c3ad1691 0x1f7a418c11709b2 0xd223efc64102ae) (w 0x16ac4d54b498346 0x2d4625089349357 0x16a258bc4cf162d 0xeca2d4c2530806)))))))))) (q (q (q (q (q (q (w 0x7442984b6789b2 0xe2458545318b62 0x17ec4c18ad69617 0x27b24c1c9c50bf2) (w 0x2fa24f6c7650be6 0xa625b6cd0b0912 0x17241374299812e 0x8c450b868e973b)) (q (w 0x13fc1f6864c8d1f 0x114c57443ed897a 0x6ec2b54ae98542 0x34b25d1c5210a4e) (w 0x12ec4e84bbd8b12 0x8ec0cc4bd787da 0x2e325f3c5dd0bc6 0x64a5f4c16b02aa))) (q (q (w 0xfbc513433d867a 0x2fce25e8aaa944f 0x237a589c0f91625 0x170c5474c13893a) (w 0xab41a5831c98cf 0x253c1ae42ad8c72 0x221464c431d8ef2 0x48408e4c6f94ee)) (q (w 0x119418f80e4823b 0x29439f82310ea6 0x20f40bd80ad0156 0x12dc1908230863f) (w 0x2b40bc80ab0e7e 0x5e604c8097107a 0xc8637a812d0ea5 0x22f413781cd1839)))) (q (q (q (w 0x12de41e8a77066a 0xfb422e823f1329 0x18c450c8d030c9e 0x243c0e682a70586) (w 0x22f412b826f0326 0x29dc19d8343066a 0xca445b883d120e 0x12dc3b186f30f7a)) (q (w 0x11dc24e8384847f 0x120c22d890d070b 0x360c48844b78e96 0x16ac21288230e7e) (w 0x360c278873e9913 0x101c212823e9927 0x24341c284650e7e 0x4340b484b70fa2))) (q (q (w 0xc8444d811d1016 0x604649891109a2 0x2540b2831f02f2 0x8fe04c815f012e) (w 0xe1627284e70e7d 0x8fc472812f11d5 0x5e40c0838511ea 0x25404c8097063e)) (q (w 0x1cfa0bcc15f02ca 0x267211fc4ed09d2 0x1284405431f8986 0x13962788180896f) (w 0x7d441885471209 0xa8414d890b10d2 0x20c448548eb9136 0x151c18889050cf2))))) (q (q (q (q (w 0x226c43481f5168a 0x224252499d9016 0x32c1ac899d061a 0x23d43a982bb11d6) (w 0x202c607822b11ca 0x242c41888688113 0x151c150829b120a 0x22402380530196)) (q (w 0x474190880b1136 0x5546ca8c0f02f6 0x2862044c8e511ea 0xa9c5f884391a7a) (w 0x2ec433c81931216 0x1d8c1a584ff121a 0x18c460e86970f7a 0x47406f890f1016))) (q (q (w 0x5ec25c84cf021a 0x1bd40a98a6b1136 0x9bc0e680490ea6 0x8c445e82570196) (w 0x244447a88e50112 0x8fc2128419083e 0x241c2688c93070a 0x2b42038095116e)) (q (w 0x2640bc831f0e7e 0x32a044c83d012e 0x1d4c0238053083a 0x6040c188bd02a6) (w 0x1cfc05680890816 0x26404b883d063e 0xb1a044c179012a 0x1a64171813f03fe)))) (q (q (q (w 0x1f5c43487090d6a 0x243c33f8c89061a 0xa9c2f48221127e 0x2394649838511ea) (w 0x106439f84b3047e 0x21a4186867e81bf 0x242c11088311656 0x47647a8911107a)) (q (w 0x19e42f682130621 0x303c2a38905023a 0x37c13782311b2a 0x5e441e80cb06b2) (w 0x25c0e5816701ce 0x202c0298055008e 0xe14190889b01fa 0x43408481931926))) (q (q (w 0x60411f88e502f6 0x25407b8753014a 0x37e04c808902ba 0x234c4828557176d) (w 0x21a45278831121a 0xa6c6ca8c0f1216 0x226c06f88bd0542 0x15448888f511ca)) (q (w 0x324c1c2823f0642 0x20f4483818102f6 0x57407381790132 0x4240c980fd1016) (w 0x22407b8753014a 0x2d8c53b4089812a 0x2b2c5c240df82be 0x102c45e411d928e)))))) (q (q (q (q (w 0x59e0f48be082bb 0x1fc20bcca8914e1 0x127446d423f830a 0x1a603482828643) (w 0xe1608380f70c79 0x199220cc49111d9 0x75437f441d8c62 0x2b1c16f80688aaf)) (q (w 0x6c102856f0476 0x2c3c101804304b6 0x10e0ea82a7034a 0x1852034c491119d) (w 0x19e419042038b7e 0x30d437b8bf08477 0x1a624e806884b7 0x2f0a190c2a70aad))) (q (q (w 0x8ec49745578656 0x20404a8c6e8bd3 0x5fc213817a8bdb 0xbde17b8192884f) (w 0x18f230ac2ab1849 0xbaa095c1330256 0x2a62023c049008e 0x2cc40c94665820e)) (q (w 0x7b4053826e8dff 0x1cfe388834e814f 0xa3414b8a771531 0x1cfe353873e8ea7) (w 0x11bc41d876d107d 0x19ec33688991056 0x185c07382c7054a 0x277c1e983d70a1a)))) (q (q (w 0x6740dc819308ea 0x3412237c50d0ab2 0x1f5c34c846f08ea 0x22a43188d29092a) (w 0x19b445188a71132 0x225c33c86730cf6 0x19e433685d288df 0x14346668d04892b)) (w 0x20f60e1876d8a96 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3300654586055792112926621250818261932707225608),(1,32039854985043496312889349),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(13,38387195256940211869229097),(29,309073252423276170384538187657179788771233073170071596),(31,15348082927576656674823),(32,98967322140813),(33,314470623701919972427928248345),(35,101167351799943),(43,609138438975003871658447847592),(46,12101573059248230899719),(47,419277059774614987902954369941925930410004),(52,16710811720),(68,125354057506916),(70,900812294652559497),(71,1080987069898621072),(79,9150575965740274655380),(81,12416393256),(83,8781474434586323853447),(87,9335092931777203462169),(88,74357461319992925010387087),(90,1085493418036633764),(91,113260906021007),(105,155037179535383),(106,126033542186047456325828627),(109,5071211535724672334564730135298228),(111,851269400082391181),(112,127008962437301),(113,628949711360424914528582926491),(119,8412530502476195242009),(120,136349710721158),(125,990895282383364229),(127,846776246755074181),(142,519972560441801814625563555334750055358508),(149,1080982120351064196),(154,7896026202252887867529),(157,1040433780048076967),(167,1139540462862303411),(172,118210050556051),(174,999896434928132238),(179,1040432681274720425),(187,1004423673317326988),(188,115465624213973144219402310),(190,13134644785966536564809),(197,421967749017621098016838501415330152333316),(198,12617996332615759765525),(199,1107988325019869350),(200,1031445275041407124),(201,1474612),(203,103366375375001),(204,32038674262801896899411984),(205,1085494519158989007),(208,1720444884831576111),(213,13134568224772871004165),(215,10773348923201055662084),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,17047003262),(229,1026919682631049348),(235,10920936384940078211079),(238,17614340000011127101951973209923690502),(239,252559717282696764445979361284),(250,819750800968704134),(251,1035923583082487942),(252,1035927981732978822),(257,9408961006405741748350),(270,1724911646188912676),(272,131957302001805),(273,1806001728584532012),(276,1837510434241421316),(278,309519165776233357734404456468),(279,3456759802610970293228846808983953707041439748),(280,102266259734690),(282,115154353768898377913335853),(285,16711024712),(286,4575269945379467411493),(287,1080943082923106329),(288,13577312588992682000429),(289,128452353101016640017170444),(293,990887036851486860),(298,8707709976289488437393),(301,37783433282871452972195881),(305,1612345296145604655),(306,628941247698866274838120562823),(315,1297098818378391576),(321,33853833920188962826453008),(327,1085481871150817416),(331,132503634845858),(332,1085481871016599694),(342,15385156547615750807578),(343,136353871487108),(350,837769598330101906),(356,262469585527588075255755751428),(359,16980050101),(365,124826092322162295106363431),(367,1396149423549374502),(370,180757986115227590320183255062),(371,76776087835077566113726638),(372,8892371100950639263949),(373,101167352037526),(376,4888635188482085828447941007114409),(377,13245334269153927553118),(378,1139548160517578940),(379,12416639028),(389,1544788004811014224),(395,1396149423549374486),(396,1639378441399312433),(398,69294386195261537154377452120183062532),(399,14698381460),(400,31133566345106709893292054),(401,1144046262788087982),(402,846776247694688403),(407,4649056922774018572332),(409,103915996954786),(411,139100771729555),(412,1139548160517324962),(414,16980090932),(419,30226798351064124178899015),(420,1842008532686258180),(430,59157582676319694354885823030704128004),(431,68623971425745345577507974570825662468),(432,2150158273491089243907087965470759),(433,127005875388551),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(441,1459208065542299652),(442,1459221259950268420),(446,594281042772579386687822831750),(450,16107348102),(460,30830486416546752706707495),(461,15385071001762416197637),(464,1032472520945181810018459394054),(465,8560329705973458854023),(466,999917328870719671),(467,9076798001593970188423),(470,963883583378350214),(472,15237433991081509568534),(473,1720444885033271343),(478,8449626711987857039533),(479,42207978933217037973738369961749446855),(480,123324527485173324740878398),(481,84628017435285879810891796),(482,8855486617253091852492),(488,15053020595190753755202),(490,923326993851793540),(492,8302016714654820188293),(493,932334193106534532),(495,38388006954235494054682697),(496,108203546837467422681391177),(497,101165338640520),(498,65894242622850078675615876),(502,114860939934234693262360653),(506,129661463572743782413180940),(507,1044961022799651021),(510,623994323909329235072704127109),(512,56826302698418751839305860),(516,1657386792527716423),(517,14899699854),(519,15237582624165011775561),(520,103366375415956),(521,12148088994),(522,128452427041132916653998094),(523,1711436585126076507),(524,136905304703062),(526,4686036004055584063548),(531,13892796566),(537,123314603042287727034376258),(545,1117025213370474697),(549,9150670538582864838801),(555,1071984270166769830),(556,1117003217700716560),(560,12618036865012607426579),(564,16980336855),(565,63473212974262819592171896764212158518),(567,616563963479774777880735817782),(581,14647043593583743614985),(585,704536),(586,136905238364334),(598,155037515333659),(599,129661795582611912733114394),(600,8707908163813708087502),(602,628941247698870792181978898568),(603,136904499298328),(608,37480611536681379444654146),(610,8376949633909195151582347344945156),(613,631423777792034362898391646343),(624,17614218290707897049534109230584750124),(625,195720251220004),(626,140201625337998),(645,213861857525859),(651,13134644792563807584292),(653,122060220588186),(655,1076462577402609826),(662,7748727257969004527485739950465046),(663,34897455101275552221723189660698893114725278105644),(664,13208377720165357707305),(665,31133049903827740552118294),(667,89464237222577360865640473),(668,9371909852130196578344),(669,8523224525002509590663),(672,9150490364358582894632),(674,1139536063473451095),(681,132506789404744),(683,11363757331797789548564),(686,75264524642111616764641415),(690,8449545644995675234440),(697,8560320695475333529748),(699,38388006895679900456771609),(700,12987079838376689066064),(701,106390158108042179981795401),(702,1144052860663316666),(709,539068416266718458408634578121970246172713),(710,60450460408816211336028227),(712,8117504230224869556360),(713,208915598762076),(714,37480722248663321169739820),(717,72846230064824316528500898),(721,1135039063399366860),(722,138000991568022),(723,1135039063399170220),(724,138554371768461),(731,4685936919365754150934),(732,4686022490505305563183),(733,13503521126143398363182),(734,13503584176538181550126),(742,1148555360443424943),(743,1144046262788341966),(744,131957436235919),(745,1144046262788145326),(746,596758434119235748101247860910),(748,14429888659),(751,13577312605488510509093),(756,16107044936),(758,8117472719872025829509),(766,1909593318791725106),(772,138003474448453),(778,15385134050510213914643),(797,262470492037476336092465086468),(798,131951194325124),(802,70126147164367627486863533),(803,70126220771179594251575432),(816,14698053772),(817,14093884491595690663998),(818,120958897053829),(819,338961119141198626360490886471325427507297),(832,1751936540138848260),(833,14899396755),(834,124824616366432827151122451),(835,1787965337157812228),(836,30528992813381748808515604),(837,1823994134176776196),(838,5050891988826462662457761843183748),(839,631419243840500862888850063522),(840,15385147558008749203476),(841,12655038443398636167190),(842,31133308234815862091358230),(843,38388006882169101574660118),(844,3547445),(845,1126035161940942995),(846,178283314408939000453610389508),(847,3252489),(848,3137889),(849,3514641),(850,1751958533056086060),(851,1769972931565568044),(852,108097937136992260),(853,3252501),(857,3514649),(858,3547417),(859,3219739),(860,3318043),(861,3350811),(865,3318049),(866,3350817),(867,421971238626495623837783361260723659489286),(868,136900472651816),(871,3252519),(873,136354543165644),(876,1337631219118637104),(877,3481897),(879,3547433),(880,14352044320389790793794),(881,14499618272979467206722),(882,1783483730447679532),(883,14794766178158820032578),(884,1819512527466643500),(885,1842030525603495980),(886,14942340130748496445506),(890,1499283),(891,3121461),(894,103366442426513),(895,1499188),(897,3137847),(900,3547447),(901,4685981958111276752969),(902,16980582581),(906,990910129280024709),(907,138003474841748),(909,3252549),(910,17613609726801040847736056702350442500),(912,1540282755714834454),(913,262474119257666047147497807878),(914,828746454008995975),(915,8191322743263783567505),(918,3023177),(919,12654975394653858742280),(920,3514697),(922,124826092304153396034289690),(923,218259904036963),(924,14610298737421724516418),(925,222108194734179),(926,1878068121400131634),(927,3910993502292410744876),(928,1544801748974714930),(929,551314261484843848226273820464185927213077),(930,881451091072472774498098520085),(931,828746454008922135),(933,3449175),(935,3514711),(937,1085488468354941076),(938,80273342496881),(941,767611684168060962188527058950),(942,1135007721545826428),(943,12618036865013211799574),(944,1143994578694602878),(949,3514721),(950,76171514195261264894460068),(952,963850593599782998),(953,940910601039029360009824673914),(954,1540298698364862486),(956,3416421),(957,3449189),(958,3481957),(961,33249260523574189116170278),(963,3449191),(964,3481959),(966,2941239),(968,127558852305022),(970,896317493198766215),(971,1008906931979452512),(977,3481969),(978,8191183127826373230737),(981,1860053722890649650),(982,1040432681274671254),(983,107605761626495690282967060),(984,13134568224770857803817),(985,99136086627477144262221829),(986,51177427936563469212387987540404125700),(987,15369576611),(988,51177427936563469212387987541813526534),(989,136354073264332),(991,1715933587817988144),(992,7268841412844082880644),(997,572015983326904356),(998,1116993323170717828),(1004,8855121781692070961176),(1005,4612194980714644938793),(1007,9408947495057036656859),(1009,127008962322565),(1020,37480611536681379645997122),(1023,119997989111268247358480454),(1025,548888),(1032,12101528030949210136644),(1037,31133566520765789206003734),(1038,3991987215781190081523141789265487285484634156),(1039,1337599329254555670),(1040,8523242539951110406289),(1041,14093884498193632993367),(1043,1044961019980849285),(1044,8560329705973257527465),(1045,628947897750361596845895565510),(1046,990907379897245849),(1047,138554573168781),(1048,314470925933356879279032705049),(1049,9076843046386605293731),(1051,136901480063111),(1052,103914721648783),(1053,9187550532977523703905),(1054,5111783786803857670274693641601156),(1056,846771848037433489),(1057,4612235513113841639501),(1058,14021128846212858257453),(1059,115461875736669),(1060,119998505593084561550655492),(1061,1540282755445891091),(1062,136901480038550),(1063,61151141169391593414703951042989858833),(1065,13503584176538181550119),(1066,114859316620751259287593005),(1067,140204377366732),(1069,945896811412547764048678862926),(1072,1337631218984419376),(1083,12987079838376689000521),(1084,125908846977171),(1085,34156139337704901708029969),(1086,1540300897656692758),(1087,936845489248239751),(1088,8892267506063440683153),(1089,37783433305411993916276796),(1090,990889235673391244),(1091,1031445275376517253),(1092,15385147566807593812028),(1093,14499438108649850052614),(1094,112713431916679),(1095,797226204553945230),(1096,1491011),(1097,68916889132204192324452500),(1104,936845491127328910),(1110,968374537145335943),(1112,15385147566807594008612),(1114,12101573072442572177416),(1116,2150190453584585897409895756611588),(1118,102266460979345),(1120,14647012062339038109700),(1122,136349240836228),(1123,9298185895992430764099),(1124,139100503318676),(1126,1720444883154198590),(1132,32644723813294625893433412),(1149,279807395833728110513388732462),(1156,1148555359436914863),(1162,11363649245956354228265),(1168,107599010140683813456879657),(1170,990900232534524037),(1172,2150098843603716468584700197396484),(1174,103367843486942513972305945),(1181,12618036868861838114889),(1182,12618036870511105556559),(1183,139105000063164),(1184,1117016417277452433),(1185,1720444885033271358),(1186,95118830026900),(1188,3023205),(1189,108313439240333),(1190,103366241173657),(1191,3383639),(1192,2810185),(1193,1481735960290443286),(1194,3383607),(1195,3416445),(1196,3121505),(1197,37783433354953239219109968),(1198,131401304367238),(1199,927833342795235472),(1200,14093884498193834369086),(1201,13023973324872827199510),(1202,1396149973036736534),(1203,3383679),(1204,3137917),(1205,3121521),(1206,37783433377478385121067088),(1207,138555176222816),(1208,16711123040),(1209,9076725928604957065360),(1210,1253448),(1211,136899398795288),(1212,589848),(1213,16711139452),(1214,1148553160883421371),(1215,16980574334),(1216,1032316),(1217,31133049917346786107006998),(1218,1148519072331612310),(1219,115465033918161135642271766),(1220,1459210814321369092),(1221,1112492474403037332),(1222,102266461036706),(1223,14899699862),(1224,1724940787072729168),(1225,999900284628361366),(1226,262470492037476332793191841836),(1227,103366442524819),(1228,14020088513050473963580),(1229,3416373),(1231,120959433859220),(1232,37783101291044111051563044),(1233,3383655),(1234,13577312605488041173069),(1235,7305586271207541497895),(1236,38388006967750141026107440),(1237,591773726342585597382237863984),(1238,70126220762169645747806343),(1239,1121499673590669445),(1240,1540282755446136851),(1241,8377244302933689243461209767206937),(1242,968375085894385718),(1243,8892235968219517862024),(1244,136901412503606),(1245,12148088985),(1246,623997044287571273169042440361),(1247,1391681012522254396),(1248,37783433282875301464145940),(1249,940942028867029695485570416676),(1250,31133049917338539434254358),(1251,14020088513050473963612),(1252,103366442475687),(1253,2531625),(1254,9371954913422083276942),(1255,1044961022799585444),(1256,2271904730338006202848682145497134),(1257,14020088513050473570349),(1258,17614096554156082120614521895129235460),(1259,3449161),(1260,29319919527915765965029384),(1261,38387896201690914952200230),(1262,38388006967749042118574128),(1263,76171182117838041390874820),(1264,15033639008),(1265,4169450589554852831249),(1266,1855551774141546588),(1267,136899399122968),(1268,37783433377471237355864141),(1269,77078097879507244292661398),(1270,1589839394113216572),(1271,1589839396126556220),(1272,76171182117838041390874757),(1273,1387141674270367780),(1274,11990861078954968186946),(1275,38388006967746293205270608),(1276,11363649242107862130708),(1277,136899399237656),(1278,12618144956902162350131),(1279,8560118005452407709829),(1280,1139537711398584407),(1281,140202162643094),(1282,1396149973036736550),(1283,1661881595122647120),(1284,1724931989905834064),(1285,2810167),(1286,38387896287284599256899625),(1287,10920927384338698674214),(1288,74355727132373220223893654),(1289,136905304703072),(1290,1459208065542299657),(1291,1148555905367113890),(1292,28412966863738020437475350),(1293,28412966809694825110355993),(1294,136901412061238),(1295,1661854653530554376),(1296,136900472537128),(1297,631419243840446821342454792354),(1298,279803768023152502811975254024),(1299,1711436586065436741),(1300,108099036849946628),(1301,1121499673590669476),(1302,10920927384338228887560),(1303,15237573608719084118071),(1304,846789373845033079410140831769),(1305,12101573072442572193800),(1306,99136086609449551411879961),(1307,77078245480472634164043910),(1308,8449626720234194182292),(1309,940942028867029695485570678852),(1310,8412706199493357772968),(1311,140202498285778),(1312,1391626030229389320),(1313,1387177408666705956),(1314,137451571470517),(1315,3481929),(1316,1481698022776799240),(1317,9150575955842388140183),(1318,9335097462319832473764),(1320,136351925542928),(1321,1126003273486491802),(1322,1121513967375269942),(1323,10920801280799883444249),(1324,1612349146651058246),(1325,215423631761244696245591810068),(1326,11437445226701668032534),(1327,136901412175926),(1328,139654687866966),(1329,139654687866952),(1330,15237506057473788264470),(1331,1044961022799282309),(1332,12101573059248230899720),(1333,14765490323),(1334,140201625510042),(1335,1860118046267359326),(1336,14093884496544566927454),(1337,1121523316177813670),(1338,1657386790648406055),(1339,12685000866),(1340,1603340847884836932),(1341,540419908405385789073630399235132445892629),(1342,936862533758886028),(1343,1031448572636569773),(1344,15237474527328594370598),(1345,71939609694265668510605484),(1346,118209782366374),(1347,4685981949314176983088),(1349,9076870067985173766183),(1350,122055858200711),(1351,1071953480082833553),(1352,1085480221883375756),(1353,1040432681274720431),(1354,137451571470514),(1355,1148519072331612326),(1357,8855401035659521876039),(1358,9076843046387410083975),(1359,37783433377477283730128944),(1360,37783433377477284535599152),(1361,1022420481855627428),(1362,12101573059248096681992),(1363,33854018585804027250196524),(1364,8855419053362740609158),(1365,38388006967749041380261936),(1366,1711436584253612092),(1367,1107986125795246246),(1368,1040432681274720391),(1369,13208364209365737611302),(1370,9408879922918737887377),(1371,936845489248206983),(1372,14020097521898996146268),(1373,314470925933311835585707646984),(1374,1612349146651205670),(1375,1022594089789506730268404990039),(1376,13577375657532561612848),(1377,990895283188695173),(1378,99143871148959455724503044),(1379,11437553313092724973609),(1380,792725353370058887),(1382,17114554518),(1383,1720444885033402430),(1384,1130533264211607716),(1385,17046904958),(1386,1026918033095172228),(1387,13208332681418425950249),(1388,16644759624),(1389,1117010912671965265),(1390,136354408882380),(1391,1612358493171146819),(1392,13208440776058035019846),(1393,11437373169107428777991),(1394,940937797626638517488289628182),(1395,936859235224002693),(1396,132504641216647),(1397,8043699260974079025285),(1398,792728651904958600),(1399,89464311009554755215458329),(1400,118209782390934),(1401,15385071001762416369684),(1402,13134644792563942072388),(1403,14020097521898996146236),(1404,8412706204991721275573),(1405,210015244607582),(1406,120960709066900),(1407,1711436584052031547),(1408,9150521919795161612433),(1409,936845489248256133),(1410,12101424440460527869977),(1411,59152937974807478921969944492704645156),(1412,114861087508179586625601596),(1413,12101501009351378804744),(1414,34154847935006555813085201),(1416,14093884491596093415511),(1417,1135006621899997308),(1418,14093884498193834295375),(1419,139102650925237),(1420,1148553160883421307),(1421,1720444884026376251),(1422,1085481321462112396),(1423,1085494518219399313),(1424,42207978933214922353554038862598701190),(1425,8892375605650314944687),(1426,1139547610224590935),(1427,1148553160883462366),(1428,1108007568553853078),(1429,9335115471767049961634),(1430,68916889267324277317238932),(1431,12101519016052702519301),(1433,8154253593838028390533),(1434,2576128491667288936085707345477676),(1435,279808000370424893023302664236),(1436,122408425186410819356295234),(1437,119688342092277903713206338),(1438,13577366650332836921392),(1439,136901480038423),(1440,101167217803412),(1441,38388006945224996063772752),(1443,40878466961410820634118651451989622918),(1444,123615100264526885496700934),(1445,1720444885033402462),(1446,990904630581035153),(1447,936845491261546636),(1448,16912687228),(1449,828761849185288354),(1450,792713258406576263),(1451,9335178533160573436052),(1452,1144046262788169902),(1453,1148554809681158351),(1454,8377090783557078043452415968731206),(1455,38388006967749042118557776),(1456,1540298698834763798),(1458,13577312604388260708369),(1459,14093884498192760496175),(1460,14093884491596093440062),(1461,9335178522162772713645),(1462,9187519006129790574761),(1463,4649056922774018555943),(1464,8892375604550803300525),(1465,124809335308436),(1466,828746454143213701),(1467,1121526065091354820),(1468,911199133069738041490151178309),(1469,824251100920053800),(1470,9187519006128649724039),(1471,12618036868861838041110),(1472,1121527164602982497),(1473,465523892125557326400555437718122614956036),(1474,2576128490155799620174094440783916),(1475,33249260510085932839911446),(1476,463918594066161671),(1477,38387896287284599861264464),(1478,846778996876394641),(1479,828758000290513041),(1480,15385327720139007500380),(1481,314470925933311835585707712529),(1482,12101573059248096747537),(1483,1855527031841275912),(1484,1031425481885761669),(1485,1603340847884836900),(1486,9408879905874562564238),(1487,9224480049372071608498),(1488,11363433067675876753413),(1489,5030631864259581138656470505128069),(1490,936861434247258248),(1491,616566985794377865346520776836),(1492,1085480221950484616),(1493,2924853),(1494,1855516035382657044),(1495,36875853429412795251048468),(1496,1121499673456427156),(1497,34714098371530974360876913147404806476809793323014),(1498,16710811672),(1499,5152341178370962201361577613508743),(1500,9076838537839242788999),(1501,34156213174253781957345348),(1502,13577366650331427348521),(1503,215426352508498191853126098952),(1504,9408970018003512787175),(1505,1387141674270367764),(1506,120958427021460),(1507,14899429399),(1508,3969679664935280474793129573946818688950059052),(1509,628947897750361596845895303334),(1510,846761402274291845),(1511,93394131737687874263891990),(1512,1657454962584191024),(1513,968374537145335958),(1514,262474118076966323544475885574),(1515,284381912989084402944574317364699373442528071626801198),(1516,77078245453459833969107097),(1517,1080966726785761424),(1518,13577312605488510935113),(1519,1144046262788145329),(1520,1040432681274720422),(1521,136905304703000),(1522,252559716987521837668862312452),(1523,7464206541842064321420503518871568),(1524,6936804523116602728588),(1525,136901480063140),(1526,15385147558008749203492),(1527,15237433991081979469849),(1528,14020088513049064284205),(1529,314474553079800149735885086768),(1530,14093884496543895789647),(1531,1711436584522055740),(1532,13208332681418627137543),(1533,1071983720276615337),(1534,8412679160296561352741),(1535,8892402627796626940069),(1536,13577312605487772540976),(1537,14832746629),(1538,1387137825576951828),(1539,8560118009301034123397),(1540,130306893258900),(1541,32040076413534073967444034),(1542,119687567288493311217205314),(1543,124807187751066),(1544,11437373172956055117849),(1545,138555176222792),(1546,10920927384338698674184),(1547,11437445230550093045801),(1548,30527590802285351592599560),(1549,309519165997544756919495245870),(1550,15237433991081509568537),(1551,12618144960200965808201),(1552,13577366650333441073200),(1553,71335183677961894102401192),(1555,126045163959114853190877234),(1556,1062975421308903557),(1557,16644251744),(1558,14899536007),(1559,1603336999258267693),(1560,120958896783493),(1561,10920801280799883427865),(1562,11363757328498919055401),(1563,277331515939669825596911108140),(1564,1107986675685277735),(1565,27179876368),(1566,12101424440460393652249),(1567,2150098843603716459575852614696964),(1568,628943060570866151695617171481),(1569,1711436585125765173),(1570,517249969098023311461261407400700556984364),(1571,15385147569556373078052),(1572,14093884498193834369118),(1573,49183728018801218013165088064927760390),(1574,262474118076930293647676858374),(1575,1612356293946564646),(1576,170158797070203461017491916287379673071620),(1577,124825391327875845084078121),(1578,14647106643980540108804),(1579,1612345298024652847),(1580,12987016787982040137801),(1581,7221154384979205387013652677926948),(1582,732949363068065805943653335046),(1583,10920981420936351916049),(1584,9408965512754148131023),(1585,1765480327390117934),(1586,202326246514768),(1587,8892371071810695118993),(1588,4575269945379467411500),(1589,100616455266454),(1590,1148518522240049302),(1591,8117418661831949516936),(1592,7305658334849832984711),(1593,3023159),(1594,7305658333200229924999),(1595,1720444882952626235),(1596,262474421489161483201370275844),(1597,14610330271413866733609),(1598,9335137994714801275044),(1599,1711436585126035507),(1600,846776246755074196),(1601,9408965512753544028310),(1602,125908712800453),(1603,101167352037511),(1605,981897982156128310),(1606,14899421331),(1607,7231862348606625349765),(1608,932341889620869256),(1610,26297162171439285639913479),(1611,1107986675685154966),(1613,999894786331918478),(1614,9335043388883439091857),(1615,1148519072331612183),(1616,13577312601638340788271),(1619,14093884496544566591535),(1620,11363685274753373192237),(1621,999894786331918486),(1622,115465993148859566883962927),(1623,1477231810236194886),(1624,136351724003460),(1625,616563963369094323334083297414),(1626,1459221261091119108),(1627,5111761501465224958596606862622853),(1628,99136086609449548123275269),(1630,12655038453846748413990),(1631,4706048928651060985213798170566822),(1632,136349710737540),(1633,1148517422460141730),(1634,8117454704924431646864),(1635,136349106315289),(1636,9150521906048984481808),(1637,4685981949314176983048),(1639,70126220762169095992148113),(1640,815247201408401556),(1641,136904633729126),(1642,14093884496541143916583),(1643,9150657044827889516646),(1644,3431418694817707868166),(1645,1860096053819924562),(1646,63477573957288180182837350397078986774),(1647,1040432681274646678),(1648,108203546837467422882717769),(1650,3657466509065925752195006043365936717879115780),(1651,616563963369094323335022846103),(1652,1112516666678870180),(1653,1603372184301789285),(1654,314470925933311839435676106760),(1655,421971072473048145111643598972307040837654),(1656,8276094662233603991441755194736706),(1657,279805582297442758076450619465),(1659,38085775481295445602770983),(1660,1044936280432255139),(1661,4706083584322330994628697534021797),(1662,124806919282838),(1663,932355635596632200),(1664,1481746407194722384),(1665,1720444882952609847),(1666,1121523316177797284),(1667,1031446924644434117),(1668,4575269946479180365861),(1669,1121523313090568342),(1670,14899961998),(1671,314470926191660835908545536073),(1672,3800421130838347161625),(1673,136902620217416),(1674,963883583378350223),(1675,12101573059248096878609),(1676,99136086609449551411879953),(1677,40878608940755437874414784485063458950),(1679,95118829977747),(1680,819734303528632345),(1681,837764099563708551),(1682,28412966863738020437499911),(1683,1067456477390913684),(1687,1117015866313211991),(1688,16644644960),(1689,136904499298400),(1690,136900472733736),(1691,1040442027123286151),(1692,1747451636101980164),(1693,136901412257846),(1696,120958896709765),(1697,122059683446929),(1698,123708950888593),(1699,127008962584740),(1700,932341889956454536),(1702,4605588466690855702943667074354803879377551364),(1703,1387141674538803220),(1704,8377207150223629689048501349703702),(1705,11363649245956488470569),(1706,1022608598670229528097451335705),(1707,1400689311288639550),(1709,1855614445700350032),(1710,116010826260646),(1711,1117002668414541833),(1712,1126035161941237938),(1713,1026899886589354009),(1714,3800421132487614603289),(1715,9076838540037728886919),(1716,135804451586196),(1717,1261089810957910024),(1718,122059146576007),(1719,93095737710014636380037156),(1720,101167352037529),(1723,99143871148963304418385990),(1724,15089733919008555704326),(1725,139649319157812),(1728,8227819876156455968841),(1729,2089179),(1730,4685981958111478079561),(1731,12618036868861837647879),(1732,15237506057473787895815),(1733,124825649622825273462874167),(1735,1657456611449118793),(1736,876630),(1738,16577429691),(1739,89464237222577361268318233),(1740,71335183677961894102368397),(1743,37783470270965980770877486),(1744,61146779985817524438604509915531132972),(1750,12617996332616364138518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d642e984291141 0x944693483f844a 0x322a128c9450a46 0x9ac53b46458c8a) (w 0x26b441f84011966 0x11bc0c287e10536 0x2094336830d0cf2 0x152c2868d3b1076)) (q (w 0x127425088010fc6 0x3ac4ea446f8922 0x1d2c4fe82c28fc3 0x208c3eb87d10d32) (w 0x285c320864491d7 0xaf46b04905904a 0x1c41e82270c8a 0x12744828b47001a))) (q (q (w 0x80c23786730c2e 0x20ec2e48b5b0cb2 0x12442a5850d1a76 0x366423a824a8407) (w 0x15fc29085231846 0x92e328864f0972 0x192c24e8bdd1129 0x19142bd8a1c8c8b)) (q (w 0x11bc33c88a30496 0x1dac3e987a30c62 0x208c3e789570faa 0x152c286883b0b56) (w 0x19cc45382031152 0x22d2101ca5f1a76 0x20ec2d5843b16f2 0x2ec2125c54b0a1a)))) (q (q (q (w 0x2dc419982310566 0x1e8c12588a30b86 0x208c3e887d313ae 0x225c037866d1152) (w 0x12440848801112a 0x229c41284a1093a 0x34ec41d85ab0ce6 0x11bc42e854b0a1a)) (q (w 0x166c17842038406 0x2c8c18085eb19f2 0x2df2178c50d0a96 0x205a237c1f30f2a) (w 0x339c685459b8942 0x2d6c34680148bd7 0x185c34d82e70c82 0x20f411382250a1a))) (q (q (w 0x169c61142e781c2 0x115620d84548c83 0x19162868b6d0bd5 0x92e52387a30495) (w 0x2df44f882e707b5 0x143424a832307a6 0x19b433980170a96 0x29cc23783ac85cf)) (q (w 0x127417381ef0b96 0x2c82173c2ff0922 0x93c0e183d3000e 0x185c5bb8d0513be) (w 0x1a6a191c54b0a1a 0x18f41ee82270afa 0xe0c0f983ad0c82 0xc8c29f853d06fe))))) (q (q (q (q (w 0x143430b849d05ce 0x19cc33c80e10a96 0xb9e10184910cda 0x1f0431e82b91309) (w 0xe8c1be4323802e 0x2fec178864502ce 0x152c10182e70602 0x12242f541678a1a)) (q (w 0x337c176860f1052 0x15640f483010c2e 0x29ac3aa4203893a 0x33ec66742e79a82) (w 0xb9c19f8a7703ca 0x5c315829b135a 0x1cac45a42f18ab2 0x1941b880eb0736))) (q (q (w 0x104c1788d2080cb 0x18c426c895b0972 0x160400b866d1152 0x226c45384a11002) (w 0x2264451843b02ce 0x28741018a5f0406 0x80e24c86730406 0xc0613f886118bd)) (q (w 0x28b462580451469 0x69403786d70e56 0xe8e506899486fb 0x255c4b3846b1611) (w 0x30f439587290ef2 0x18c44ad84bd0976 0x1d24579819287b7 0x11dc5c180e70212)))) (q (q (q (w 0x12ec25e836b06e2 0x332c4ad83db0972 0x227c44884d90c62 0x160442e806f0876) (w 0x208a1edc89b1372 0x22a42d5846f9322 0x1604314866d1076 0xf6c30681671136)) (q (w 0x124444b8545114e 0x226421d84a11002 0x22540b388a30406 0xd8a1edc499093a) (w 0x2ac431e44898c22 0x2a4c19989af132e 0x125615882f9002e 0x18f40aa81071799))) (q (q (w 0x1fc437a8363171a 0x2a4c00b8a77030a 0x2f8c1ed849911fa 0x15f6336893286c7) (w 0x2f5c32845eb89b2 0x1f2441183b31616 0x1a644b38a470ed6 0xb0c37986f90df6)) (q (w 0x2e3411f46418c62 0x19b449986410652 0x17ac48f88bf002e 0x21bc0d2886f00de) (w 0x14ac24e88db17c6 0xa9459289311216 0x64c47e8363056e 0x80c1ed8499092a)))))) (q (q (q (q (q (w 0xf6c17f841902ce 0xd8e5858ce4847f 0x124a20cc2ff07b5 0x3bc0c9464188f2) (w 0x19160f78d5081df 0x41ac86d514ee 0x14ac25c84bb110a 0x35ac5f4400189b2)) (q (w 0x19443b783290d6a 0x1ca234dc6310af2 0xd6461e8a770c8a 0x12e425e88850002) (w 0x1bc66584d90876 0x15e44ac869a8003 0x22433689110002 0x106400b81850fd6))) (q (q (w 0x243c0378907116e 0x10ec15f8137015e 0x59c24888e5047e 0x2e346b1400187b6) (w 0x4343d68227067e 0xf6c00b88d30002 0xd8a000c1670832 0x255c39884e3082e)) (q (w 0x317436b86dd0ef2 0x44408a868b0da2 0x18a462d408980de 0x19b414a8779107e) (w 0x36443f3837d0f5a 0xf6c295810d0112 0x192446384910832 0x21ec032843b02ce)))) (q (q (q (w 0x1f6c19581a50b02 0x122423b4089847e 0x12e4073836b05ce 0x1de44588af30a2e) (w 0x14ac6c887e706fa 0x160443d849107b6 0x1f6c1958329034a 0x25441ae4111847e)) (q (w 0x13e420b80e906c6 0x1de44ab88b115e6 0x1bc21d81a506fa 0x1f6c195858100ca) (w 0x31944a484e286fb 0x231c044811106fa 0x6940b3852b0c92 0x77a044c23f0876))) (q (q (w 0x1ecc51a80e9008a 0x1cc409f8d97145a 0x1e043bf86b50dbe 0x35344c0411180de) (w 0x1b3462e86d503bf 0x69451a83911116 0x3ac088892700de 0xdf40ef872886fb)) (q (w 0x446088892701d6 0xb1c02f82a51871 0x1abc358899b0db6 0x231c4938111027e) (w 0x4dc15f852b015e 0x17e037843b034a 0x17c088c67311e1 0x22420c83db0c2e))))) (q (q (q (q (w 0x59c11f84910002 0x1be436d8a2c80bf 0xa9417589f9039a 0x4e4086806f167e) (w 0x420c83db00be 0x1d5406e87ac80bf 0x5cc0b78d41012e 0x26243bd85168113)) (q (w 0x12e44e3895b0f86 0x3a434380390112 0x1c6c2c080e701d6 0x1f3c1a789428113) (w 0x2834111871315e6 0xcac26c85810c62 0x1b9404487db065a 0x238426c8631141a))) (q (q (w 0xcb419587e50cda 0x16043ed887b0652 0x22ac46780af11be 0x40d2805f11ae) (w 0x106411f83db026e 0x2012000c2bf0922 0x16cc687405f8942 0x1ba425e84bb0dda)) (q (w 0x10ec3188a0d12b6 0x37625089fa8113 0x37426c87cb0111 0x16043ed832d0656) (w 0x15142cd81a51006 0xa8a044c05f176a 0xd646a08173048e 0x77e083801714ee)))) (q (q (q (w 0x59c10180010111 0x59c00084b7047e 0x128c2a24001893a 0x2e0a044c8651402) (w 0x12f425d894f081e 0x18c457b895b0f7a 0x21b4336853910ea 0x218c21d858110be)) (q (w 0x77a111c7fd10ca 0x8ac4ad8b7b0972 0x21d45c686311042 0x61433687dd0a72) (w 0x88c19487fd002e 0x10ec25087fd00ca 0x16041ed849d10c6 0x124415f808910e6))) (q (q (w 0x4434823f0832 0x64a000c20302ce 0x61ed8001092a 0x16043bc89571385) (w 0x2a4c1588b528113 0x128440442238562 0x88e00b822286fb 0x365c62f8c3b0dd1)) (q (w 0x1e5a20cc1a50dae 0x1844549884d03be 0x69428b836b08ee 0x2bcc25c80e710ce) (w 0xcac20c87791162 0x69447c87db065a 0x1284404849d11a2 0xf6c111819310ce))))))) (q (q (q (q (q (q (w 0x23d411f85810406 0x59e24c81670002 0x2404500849111c5 0xf6c11184a102ce) (w 0xf6c17f84990002 0x140427940018cf2 0xad41924167884a 0x80e269872083bf)) (q (w 0x148a111c3071681 0x1dcc488850d0a96 0x30fc19786350fb6 0x24e41718c35039e) (w 0xa9c60880e901d6 0xf0c11181931402 0x1c2435a869912ae 0x45c61e87330e56))) (q (q (w 0x10ec25084751032 0xb6444884991206 0x127447081c91256 0x8fe499800106d6) (w 0x14342918c090ed9 0xc9623a86730ab2 0x24cc0c282f10fed 0xf6e48184a11032)) (q (w 0xafc0e4867b064a 0x7941428210864b 0xc940c98cd10833 0x21d42ac830d08ea) (w 0x19e40e48859047e 0x255c51d423f94c2 0x8fa192c5810ef2 0x424111423f88e2)))) (q (q (q (w 0x28b2244c1930447 0xcac0748c3f103e 0x1943ed8a5b065a 0x88c0c982a7034a) (w 0x224433c89330b02 0x1bc08b892b05b2 0x443a85451272 0x3414488849d11c2)) (q (w 0x124447981c9047e 0x128440c84991206 0x128e15f8d7a892b 0x29dc2d182550801) (w 0x333c14d8473099a 0x6143fb83db13fe 0x206433988590946 0x125431586290942))) (q (q (w 0x341433c84991206 0x19a211fc1c9047e 0x177426885ab1782 0x185c3b2879f09fe) (w 0x122c524836284ab 0xf4435d815101aa 0x120a06ac4d7181a 0xdb42f980d50616)) (q (w 0x105c4e386550582 0x255c45883251886 0x10ec2c0806504aa 0xa9c08b82d91122) (w 0x26cc6ad40d58002 0x54600086171076 0x9563cf831d0f39 0x662185cdad1705))))) (q (q (q (q (w 0x1de44ab88451886 0x177412e830b0e92 0x160403282550bca 0xb8c67b82c4863b) (w 0x45c38386fb1822 0x19b411f4363854e 0x46c1c8848687b7 0x12ec3198882882f)) (q (w 0x67410e865c8917 0x14345c085230b56 0x18c42bf85811016 0x87626c8001054e) (w 0x69c049827d0485 0x2e143628349030e 0x103c20b89b107a2 0x1ef43e284bd129e))) (q (q (w 0x87420e864f12b6 0x416c88910916 0x10ec31884d9101e 0xd6413885e08127) (w 0x2e1420785b30f3a 0x69e40782d91122 0x10ec11f85b30bb9 0x16d413b85e0843b)) (q (w 0x8741e889950d8a 0x69c4a187d30f46 0x22444ad84bb097a 0x1364407800105b2) (w 0x69e21d823f0c62 0x13fc5c08a6f0ec5 0x69c2c0864b1016 0x24c194832d0656)))) (q (q (q (w 0x10ec11f863109b2 0x69e3fd84128127 0x1244403866d0125 0x202424e88050ab2) (w 0x280440b89e70932 0x124440381a70326 0x69e4e98c448127 0x259c3d582350239)) (q (w 0x20ec28381a70f7a 0x11bc2d585b50b66 0x10ec4ad84bb097a 0x415382d91122) (w 0x4762c084d90c62 0x24e18684a10125 0x2f2210ec49906f9 0xcb46284235985e))) (q (q (w 0xb0c121c2d91122 0x9f626c8b4284ef 0x2ddc1bf8455156d 0x26a42bf82710fb2) (w 0x16ac27a84d908de 0x11e45c08d1b153a 0x143400082d9075e 0x10ec2eb86170a96)) (q (w 0x87404984a10ffa 0x132c1eb868c86fb 0x279c1be83da8827 0xdf62508673102e) (w 0x204c08ec11d07b5 0x205c10e880f0cf2 0x202c0c983af0a8a 0x18a404984a106fa)))))) (q (q (q (q (q (w 0x12e419d8a3c883b 0x19b413e823e88ab 0x204c21d858108aa 0x151440b841d0cf2) (w 0x1284049837d1016 0x25dc5da821d075e 0xe7455a40938942 0x40e081819284fb)) (q (w 0x21021bec0ab0301 0x54c1be8cc30666 0x9b4064439d81ea 0xf92136cbdf0ba6) (w 0x32142ae43e58016 0x44554441d8b82 0x1df42fe4455802a 0x1c340c944958a22))) (q (q (w 0x14fc4e480568947 0x12de21f830080af 0x132e2a183bf0a7d 0x42c07c81eb0c79) (w 0x2a8c00b8cd11796 0x3e600b84190666 0x42e1ac8a951319 0xa143078a9d0c8d)) (q (w 0x33445d8863d0456 0x5c19d8109132e 0x156433680f9036e 0x64c30b83070cf2) (w 0xacc28f805681f3 0xd645d882450c1e 0xb6430b833b0446 0x19e400b83070002)))) (q (q (q (w 0x12ec319895a80af 0x254c585422389a6 0x64a199c4d70712 0x441f245018212) (w 0x64c084805687cb 0x16cc60d40578c52 0x15e07c80568213 0x143400387e3168d)) (q (w 0x20ac1358cbe81f3 0x4fa135c5d317be 0xb8a28bc7070d66 0x25544fc851f8272) (w 0x28b436b86d51336 0x1ce22a2c06f054e 0x1ecc61e868706da 0x259c52388cd0cc6))) (q (q (w 0xb744fc86f30df2 0xb64448810f0272 0x15762a2843b054e 0x18c2cdca4113f1) (w 0xfa42f2406381d6 0x9dc17143e98f62 0x9de15387090d32 0xff22d1c5b31709)) (q (w 0x6ec291862b0bce 0x166e037859a8ba7 0x74c121855d01d2 0xa1467d84188abb) (w 0x29aa2f0c22503ca 0x26f453b877108e2 0x132c1e985cb03d6 0xc3433c85d304d6))))) (q (q (q (q (w 0x20d424e86730c2e 0x238c5c0854b0a1a 0x174e33684910932 0x29dc23a831f0839) (w 0x15c15f85c3174e 0x174c68d8007106a 0x12644718b810a96 0xb642868491093a)) (q (w 0x20fa20ec6170002 0xefc5db883d02ba 0x346c00380a5083a 0x6143f3866d0ba6) (w 0x24c00082d90c2e 0x12743398057057e 0x2e042a5850d106a 0x1076248849911c6))) (q (q (w 0x156418685e1171d 0xafc2a288650b87 0x23940008057106a 0x1f9c24e88cf083a) (w 0x24c24c88e3030a 0x347c0e545d38922 0x301c108847306d2 0xa6c26582f1135a)) (q (w 0xafc30b8559061a 0x107433c88ed00ae 0x238c0c287e7093a 0x73424880930932) (w 0x15743ed41cb8ba6 0xa9c2e981cb10ca 0x23c42c0806511d2 0x420e88e50ce6)))) (q (q (q (w 0x238c02b867911da 0x124446780930932 0x2f0a032c23f093a 0x329a0e5c64f0dee) (w 0x10761a685b51322 0x17742f2825d0dd1 0x255c3d188551886 0x160438087051336)) (q (w 0x19633680648abb 0x1942b8846f07b5 0x61417887e48ba7 0x234402b85d7057e) (w 0x104a2f3c093093a 0x8945398bcb0842 0x1c41e8227057a 0x3402b82bf0ce6))) (q (q (w 0x11e424e854b1a36 0xb6430b850d00ca 0x12b4342400d8002 0x68c0c5884908be) (w 0x1ba453d86b914b6 0x253c16c88910dca 0x45c4aa82e3039e 0x126447c42bd854e)) (q (w 0x22d41c48c0a8827 0x28bc1ba8ac508ba 0x1a2c340873b0e32 0x68c328858701d2) (w 0x290c31a8c431786 0x30d457182bd0656 0x266c4ab8955148e 0x224435786ad0d62)))))))) (q (q (q (q (q (q (q (w 0x108603782a705b2 0x345c2f283f106e9 0x9fc21f8a470f46 0x19442c384be87e3) (w 0x6241f887c51886 0x25b21f8c6350656 0x16f439c84bd0b0e 0x11741f8843b0666)) (q (w 0x1d6439d8719145e 0x1a2c34086bd0f26 0x2b8c1a5888b0d0e 0xb6444889551822) (w 0x3a408b806f054e 0x87c21083c301d6 0x1b8469c421f8c6a 0xfc619984bb116a))) (q (q (w 0x1a2c241873b0e81 0x12fc1c8845d155a 0x194438c8757158a 0x2c142ed8206895b) (w 0x12b4340839103a6 0x310c328858707e2 0x87c3de86d50e52 0xb64448832b0c6a)) (q (w 0x3a408b806f054e 0x87e21083c301d6 0x1c6c34383911589 0x1b54394820718f6) (w 0xb6444882bd187e 0x272c61943f180de 0x12b613d819f186a 0xf0c07580e907e1)))) (q (q (q (w 0xa9c2568421043e 0x54427c896c843f 0x104c03280930876 0x15c4483850d0a96) (w 0x14ac10f856f0aea 0x15c03280930002 0x4ec214840a843f 0x132c1358667107e)) (q (w 0x1fbc32c830d0536 0x23e40c28b8107b6 0x21b4286854b0932 0x12740498617120e) (w 0x28c209dc06508f2 0x274c25d89950e96 0x13fc1f6834b0fa2 0xd3441187bd0ec6))) (q (q (w 0x18c46aa84d90aee 0xf6c21d82d91122 0x4ec2a58b810b56 0x402b85d7043e) (w 0x1faa09dc09300ca 0x61409d88690b86 0x175c00b8057057e 0x34cc09dc21f0126)) (q (w 0x3dc128840087e3 0x18f42338a7701c6 0xff426581eb03ca 0xb6430b830d0cf6) (w 0x12743398057057e 0x5c000806508f2 0x196469a854b0a1a 0x87c09d83f107b6))))) (q (q (q (q (w 0xdb43a140e38bae 0x10fc5ca813f0aba 0x12e417887e900d6 0x291c359874f1572) (w 0x1c04382870712ae 0x8fc5e581cd05c6 0x23e4186866d0bc2 0xafc16c88910c2e)) (q (w 0x408b8057054e 0x143c04980650bae 0x174c08e413b81c6 0x160403280570876) (w 0x87c24c813a843f 0x35429c413b81c6 0x219c21d815109f2 0x15c09d886d0932))) (q (q (w 0x160403284790126 0x12f418e40d581c6 0x19408e80568277 0x47669a886d01c6) (w 0x31344ca8391195d 0x21546218ab9069a 0x1cc43e28c1105c6 0x11743848699081e)) (q (w 0x1e043bb877f0efa 0xb644488511092a 0x18c42c08117054e 0x5c194810a82a3) (w 0x6a4270410b8bae 0x131460889f308ba 0x1c2434c840f0f56 0x42c57b87c90f7a)))) (q (q (q (w 0x18c40a8836d06e2 0x14ac186866d047e 0x415382d91122 0x181c049806500ae) (w 0x23e406a85070c1e 0x38c08e821f0932 0x136409d895a81ab 0x160421d82230c62)) (q (w 0x1264433818507b6 0x224406a855910da 0x15c000811705b2 0x356071809300ca) (w 0x1f146c784bf0b25 0x138c3bc877d0f3e 0x30fc3ac83cd079e 0xcac0e980e90d0e))) (q (q (w 0x151425680630b36 0x38c06a81a50fb6 0x45c15382d91122 0x175c000809300ca) (w 0x13644d840d580ae 0xb8c0e78c3f065e 0x224438087491822 0x38e08b82a705b2)) (q (w 0x13e466c85f71a49 0x22c43d8851301d2 0x2344071877915e6 0x45c15380630932) (w 0x4049806511ae 0x15c195832d034a 0x15c2c087db093a 0x223c57640e381aa)))))) (q (q (q (q (q (w 0x2a740528053107a 0x1f9468d800d000e 0x126446881851702 0x38c469850d0a96) (w 0xafc16c861703f6 0x19cc049800100ae 0x5c0328479093a 0x326a071c0d50bae)) (q (w 0x199c41f81e50852 0xa6c26583bf1056 0xf6c5c087e50cb2 0x24c30b84f5030a) (w 0x5c0328479093a 0x175c689850d0ab2 0x35424e80e310c6 0x12e43de8ab88217))) (q (q (w 0x23441ed85e71aaa 0x156408588d30932 0x406a80e310c6 0x356032849d0126) (w 0x12a432982430a89 0x121434383890e72 0xdb42f885f7192a 0x1f241ae87b10a26)) (q (w 0x3a413b87510f02 0x16042cd8063034a 0x45c15382d91122 0xb8c125870481c7) (w 0x7ec037800d039a 0x408b8057054e 0x127446f80930bae 0x3544b78b8100ca)))) (q (q (q (w 0x29dc173400d8ce6 0x1fd425c85cb03d6 0x6142bc826b0996 0x19646aa8763061a) (w 0x2e04006887307b6 0x430b850d0a96 0x11e424c85d7002e 0x25bc21d809300ca)) (q (w 0x19cc24e80d511be 0x1fd425c82f0801b 0x35543b181850af2 0x15c15f855907b6) (w 0x10ec04985d70002 0x35424e88df12de 0x42e00680650ce6 0xd7463d83150d25))) (q (q (w 0x1bcc3bb8c151aa6 0x340c2c5411d8daa 0x4744a789670406 0x9542a281d30d0e) (w 0xb64448823f09b2 0x1bc1998063124e 0x42c439859b01d2 0x344878065022e)) (q (w 0x127406a88df12de 0x15c00082a70ce6 0x24c2006c66d0126 0x3406ac6730cf2) (w 0x29ec50588488217 0x45c16c88910dca 0x19e448f411d81d6 0x3411d83c3023a))))) (q (q (q (q (w 0x24c000806500ae 0xa9c35686f3186a 0x476085800100ae 0x236c485806306bd) (w 0x4746aa85510a96 0xa9c16c88910a56 0x13640068117093a 0x1942bb834d0696)) (q (w 0x4049810b00ae 0x15442ac886e80c7 0x67420c410b801a 0x1bf41948a770586) (w 0x21bc0c2830d0fe2 0x15c0068001054e 0x185c08588330126 0x15e0328479093a))) (q (q (w 0x4761968ca90c9d 0x3554379867900ad 0x24c00080630216 0x30d415e400180ca) (w 0x29ec3724057854e 0xb644488c351786 0x19e45094063854e 0x19b411f8001001a)) (q (w 0x3618481928003 0x64a032c33b0325 0x28246244093860e 0x28846c286c88217) (w 0x1264433800110d6 0x35da09dc67910de 0xa020a8c5810b0e 0x87e2ee85e50b62)))) (q (q (q (w 0x4ee09d866d10e9 0x32a111c33b1489 0x6b43444135826a 0x92e1508ba4847f) (w 0x13bc12ac1290d05 0xaf6083871484d7 0x320a178c8470325 0x2b24173430789e2)) (q (w 0x350a184c4cd0132 0x2e14235431d89e2 0x177c289432f9286 0x1984596433b8b0a) (w 0x25457e88870702 0x18d430a43bf9806 0xad615a8192879b 0xeea182c3050325))) (q (q (w 0x64a1e7ca27086e 0x6c40c94345868a 0xb4e16981928363 0x64a168c2d10325) (w 0xb540c942f985f2 0xb5e16b819285ab 0x64a082c1050325 0x3cc0c940f581ea)) (q (w 0xc0e181819281e7 0x64a0dbc1b70325 0xacc0c942b18562 0x6e60dc81928567) (w 0x64a0dec1bd0325 0xafc18841c18382 0x70e15f81c28623 0x64a0e2c2bf0389))))))) (q (q (q (q (q (q (w 0x28ac0c942cd859a 0xfc6551819287b7 0x64a1fec5d90325 0x23240c9440195e2) (w 0x106657c81928827 0x64a208c4110325 0x224c0c94421906e 0x12165d8819288d7)) (q (w 0x64a256cbc50325 0x2fac0c944bf9732 0x13864dd81928997 0x64a271ccc30325) (w 0x262c0c94511932e 0xb3e16781928a73 0x2ba2a5c94d0325 0xafc06d40af857e))) (q (q (w 0x1546614819281b7 0x28022acc8270325 0x32040c94575857e 0x166e41681928b27) (w 0x64a020c2bf0081 0xef40c940e181c2 0xef65578192857f 0x64a2decb170325)) (q (w 0x77c0c940ff81fe 0x170e589819283bf 0x64a1cec39d0325 0x68c12141938446) (w 0xee41c6868a8447 0x18d46cf85db0dd2 0xee21c6c6510caa 0x1dc22e9c2071516)))) (q (q (q (w 0x1152093c12d024e 0x14922ecc4c3099a 0x39c5b9819d0c5a 0x176e1538bc30586) (w 0xa9c1718ac71251 0x17861a586c68bbf 0x1b6c577849d119d 0x239c18688650df2)) (q (w 0x23ca2f3ca550002 0x179c2f086178cda 0x2814171810f0226 0x22bc47486f312aa) (w 0x29540ea8093054e 0x4473830d10ca 0x44e33c88ec821f 0xa9c0878139058d))) (q (q (w 0x176a2f3c09314aa 0x9d41b5838d0972 0x2bbc10388b50582 0x1c144ab86db148e) (w 0x75445788e90e02 0x447382a7186a 0x147c07480eb00de 0x19cc478810f03aa)) (q (w 0x44c52a8093054e 0xc34432800111ce 0x295c2d886d88583 0xb8a1c6cc7b0dca) (w 0x68c1c688c10a2e 0xb045e182c70656 0x126403788e30876 0x75445788e900d2))))) (q (q (q (q (w 0x43c61a800111ce 0x19cc4788a55054e 0x44c049830d10ca 0xb060758ba0821f) (w 0x179c190810f11c9 0x2954049800111ce 0x2ff21c6c30d10ca 0x24c186838d021e)) (q (w 0x28141a585de821f 0x2bbc1c6c1a3033e 0x1bcc37c89550db6 0xb5c25c8b908a2f) (w 0xca4044446b88d6 0xf52235c58108d6 0x5fc3dd80a502a6 0x32c43ef831d0306))) (q (q (w 0x332200bc0170c3e 0x2ca21eac42d0882 0x6a44d0451f8c3a 0x337424345db865a) (w 0x177e4b3894f0762 0x89c3f98a5115d9 0x16642af8520844f 0xc3c403437786ee)) (q (w 0x4477410f821e 0xa2c1ac430f91ce 0x124e09b84928bcf 0xb4230ecbb511dd) (w 0x94c01b462b856a 0x1ed20dfc1bf0a4e 0x67c0d185f90a62 0x3282129c2cb058a)))) (q (q (q (w 0x11941f2462d84ea 0x14b426243e588ce 0x136408b8c1d125a 0x2c9a232c967129e) (w 0x144065452d8c02 0x1fcc1508077078e 0x23fc1d78979030a 0x12742af8379092e)) (q (w 0x191603281de80a3 0x1564082835305a9 0x12740288645118a 0x1462af89cf0c1e) (w 0x23fc1d78cc712f1 0x1442298497093a 0x19162298cc680a3 0x1364323c66f126d))) (q (q (w 0x123c32ec8ef0ca7 0x198624e849711fe 0x198e0e681d519ad 0x15fc3318c1d13c9) (w 0x6040b3841f0bde 0xbc426687bb015a 0x119c53581530c62 0x19bc18f8b01126e)) (q (w 0x1940c287f30542 0x21c44bc86610a02 0x1bfc45280510372 0x123c47783790abe) (w 0xebc24e849711fe 0x125c24e88ff0c8a 0x195a028c3af12f2 0x18342678191059a)))))) (q (q (q (q (q (w 0x165c63e85210c0e 0x157c1bc8051126a 0x17142f74051893a 0x110c3dd8a77051a) (w 0x1edc28c84c3099a 0x1fca0b3c49d0abe 0x29dc146818514fa 0x130c0b484430f76)) (q (w 0x1edc0b38377059b 0x125c47f83af12f2 0xb3447f4167893a 0x25e43db8167016a) (w 0x59e24e8497075e 0x2c041ac86f50621 0x1fcc3dd88810542 0x256c21681850986))) (q (q (w 0x19bc49b863109b2 0xde405a85290afe 0xebc4bc855f093e 0x123c477849711fe) (w 0x127426789350972 0x70a05ac16700a2 0x1fcc44082a115d6 0x59e3dd8443030a)) (q (w 0x10a40c280c90fe5 0x59c1228bff049a 0x130c26684430f76 0x125c47f8051016a) (w 0x157c24e83af12f2 0x2d607b8b0080a3 0x2d40c884671601 0x6143f984530542)))) (q (q (q (w 0x127447f83af12f2 0x2462028c051092e 0x15942a688711062 0x1444978379078e) (w 0x23bc698849f102a 0x351c48c40b5891e 0x24bc43881c31062 0x34c424f881500a2)) (q (w 0x261a0b3c48f11de 0x35ba166c94f12ce 0x16b430982cd0de6 0x24fc48c86270a32) (w 0x5940ce867f015e 0x59c14d80c50426 0x12cc45280b5078a 0x434096805300aa))) (q (q (w 0x5ec280818109b2 0x28fc0ab8191126e 0x1dc22a83e5044e 0x24bc00380a5111a) (w 0x6143f984f500a2 0x23bc24f88151a62 0x17b417340c5891e 0x20c445241658c7a)) (q (w 0x215c0968919126e 0x574447854d10e2 0xe7c58083c70aca 0x223403b80c5088a) (w 0xde43db8165014a 0x6143f98051125e 0x23bc24f88151a62 0x1bfc45240c5891e))))) (q (q (q (q (w 0x10406180b502cb 0x107c293816b126e 0xcd40aa8c0f10ae 0x22f414d815d0b4e) (w 0x11140568b01052a 0x176423984cd099e 0x1441bc87b7018a 0x205469881850fe6)) (q (w 0x139433f4041893e 0x21e42ec84cf015a 0x6143f9804102a6 0x20540288d3109ea) (w 0xbdc1754041893e 0x30e0958400816b 0x253c4d18a590901 0x31626b85af072a))) (q (q (w 0x261a095ccb119f9 0x59e4b3894f09b2 0x5ae26c85ad0599 0x2d320c8c1bd05a9) (w 0xd0c6a041bd899a 0x4ec43842f1899e 0xdde1948bc28277 0x6860d08259189d)) (q (w 0x64a12ccc571039 0x2dfc47743798c7e 0xd24114439f91ba 0x1454289801f0b06) (w 0x8a61798ae0803f 0x24fc0aa822102e1 0x28120b8c63f099e 0xd344aa896719aa)))) (q (q (q (w 0xbce08383be8443 0x4ce09981ed17a5 0x68c12988b917f1 0xb2c2fc82a90556) (w 0x109c4af41ed858a 0xefe4c8865e84a7 0xb5a10cc2190275 0x183c16843c580ca)) (q (w 0x6e60dc813a878f 0x3fa1f2c2b505a5 0x1e3456b40ff8382 0x3ce079862a8803) (w 0x107e4628cc11519 0x11dc48c8d670bb1 0x27643b1836b18a6 0x252c2cd442789fe))) (q (q (w 0x1b421384b902e6 0x110433484d112ea 0x2944133892f0cfe 0x23fc1ac85e7051a) (w 0x3f442882310926 0x3fc07988c50c92 0x104445283c70a72 0xc1416886110c16)) (q (w 0x1c9428888c481e7 0xa3618282ce84cf 0xacc33f829706b1 0x13d418288510a96) (w 0x3ca146c8ff051a 0x4ec1338ad517b6 0x2d441ac824509c2 0xa3433783050cd6))))))))) (q (q (q (q (q (q (q (q (w 0x2d943f940f38b26 0x16042358be90f3e 0x3cc07f802f121a 0x13840ce88ff125e) (w 0x9c42c981950cde 0xc143358b5106b2 0x3ce2508671051a 0x23443f4827f1575)) (q (w 0x3fe47e890311ee 0x3cc24d84a10519 0x1e409d40f380ca 0x3ce08180f280f3) (w 0x19ec081c66d1205 0x85610a813a832b 0x2c6a122c9b70275 0x9644b04267862a))) (q (q (w 0x268c4b38c4313a6 0x12ec3cf879d12ae 0x14245af85dd097a 0x16b421d86310b02) (w 0x161c25e8b5e84b3 0xc160108a28851b 0x195a1e3cd5712c9 0x19e431e441195a2)) (q (w 0x159c09d4427918a 0x11ae0008cd28853 0xcda057c137015d 0x4c409343378576) (w 0xba61e982e8824f 0xef2125c4510495 0x325c50843bd8562 0x124e2b78c3688e7)))) (q (q (q (w 0x18ea259c57113a1 0x254599435b86b6 0xe76009839c89c3 0x4220d0c25d0341) (w 0x68c0c541098b6a 0x9762c183e88317 0x4ea148c2910275 0x6cc09d42938526)) (q (w 0x6c60d8813a8367 0x4ea142c2850275 0xa7409d429b8536 0xfa62b1813a853b) (w 0x4ea272c5610275 0x155409d45158a9e 0x14e62ad813a8a33 0x4ea186c30d0275))) (q (q (w 0xc0c09d42fb85f6 0xa7e14f813a8607 0x4ea144c2890275 0x82c09d4287850e) (w 0x21e043813a8417 0x4ea041c0830275 0x1d409d407f80fe 0x1ee03d813a80eb)) (q (w 0x4ea0dbc1b70275 0x78409d420d841a 0x78e0f1813a83c3 0x4ea0f2c1e50275) (w 0x7a409d41eb83d6 0x6d60da813a83d3 0x4ea0ddc1bb0275 0x79c09d4085810a))))) (q (q (q (q (w 0x36006813a83cf 0x4ea108c2110275 0x85c09d420f841e 0x4ee109813a842f) (w 0x7da0fac1fb03e9 0x7ec0e341f783f6 0x70e0fd81c2838f 0x2320e2c1fb0389)) (q (w 0x7ec151408d83f6 0xa8e0fd856c8427 0x22a2a5c1fb0ad5 0x7ec188408b83f6) (w 0xc4657d832e83f7 0x1492197c5d7109d 0x93c0e1454d8372 0x150a127c5210a4a))) (q (q (w 0x14f2290c62303d2 0x18f42df879106ca 0xbaa1b2c76106d2 0x14f60f4836985f6) (w 0xbac1ac81e114ed 0xb6417d8131136a 0x18f428c83648a9f 0x6221b2c7610c36)) (q (w 0xb1a2aac88b0d7a 0x76075813f003a 0x109a2adc2fb17c1 0x1284406455f83ce) (w 0x311c49a45618002 0x1a1a2b1c4b9099e 0x2cec0e980d10006 0x31dc16f8317119a)))) (q (q (q (w 0x16142d98c69062a 0x1794600825d158e 0x24405f8b3d1302 0x27e4073856302e6) (w 0x25544b386a30f52 0x1b7c194899b0ef2 0x306436b86d50dba 0x230c491827f182a)) (q (w 0x69421e806d054e 0x1f543c5817881a3 0x7a417d8a9682f3 0x44005842683a7) (w 0xa6c066400b802a 0x1acc09f805b1abe 0xa9c08b82c70df6 0xeb402a87ac802b))) (q (q (w 0x4aa02ac52105f6 0x2b3c5c288a505f6 0x1e244ab87d313a6 0x16b426f84dd0f0a) (w 0x24dc318870b07c2 0x248c33b8671126a 0x4ae28389191186 0xb7e3f98d5f14d1)) (q (w 0x12c429481bb0255 0x23bc1eb83e707a6 0x125c46e837f091a 0x1264201867d125e) (w 0x57c5e38cec862f 0x2643f98d5f087e 0x149c106820b06b2 0x126c40a8503062e)))))) (q (q (q (q (q (w 0x2464201867d125e 0x1234477849711ba 0x1264338893706fe 0x2dcc016812a8417) (w 0x123447783e70416 0x125c46e84c706fe 0xb624c867d125e 0x5fa095c2df11b9)) (q (w 0x35c33889371b02 0x119c23b80d781b2 0x1d42cc8427125e 0x113c066840500fe) (w 0xdfc24688ef0536 0x126424b88dd098e 0x307c0d081a681b3 0x24dc3188b931996))) (q (q (w 0x15fc2ce89350ce2 0x686461892307ce 0x45c0e683691149 0x16b46768535021a) (w 0xfc2105c919071e 0x6e4181852700ca 0xdfc2638405005a 0x82c49b402d8a0a)) (q (w 0x10fc39489a30ce2 0xe3c3f98d5f0256 0x20bc06c88dd1232 0x19f4497802d0b3a) (w 0x205424688ef092e 0xb624c89190936 0x60c05a80a503ed 0x12fc2818cb11326)))) (q (q (q (w 0x359445282b105ee 0x125c46e849b102a 0x109a05ac4991232 0x21fa06bc8dd01ae) (w 0x2dcc06b80d9910a 0x12344778851049e 0xa4013857281af 0x2d406b8591004f)) (q (w 0x23bc48c849710a2 0xef2014c499091a 0x6740e681a119d2 0x268c4b38c5f14ae) (w 0x1ca436f8957129e 0x4ac13f87330e56 0x24bc2a580290fe6 0xe3c2cc83f9105e))) (q (q (w 0x3594452867700de 0x237424d8815005a 0x12344778919092e 0xa624c84c706fe) (w 0x14a436f819d18bd 0x175c095854b0e66 0x19f449740b58fe6 0x2054016838f016a)) (q (w 0x246424b88dd0936 0x12641bf848d11de 0x264202402d8052 0xdfc014802d089e) (w 0xa1c5a74029898e 0x2d665882ea805b 0x1c7c1c38375177d 0xe40f583490a86))))) (q (q (q (q (w 0x180c22d846706ce 0x4f407580e908ee 0x23bc428801501ce 0x229200ac8dd1186) (w 0x6740dd801500aa 0x14942ce882f0b42 0x145425883f70a9a 0xdfc28783e707a6)) (q (w 0x5628683d705d2 0x35e37a80d9084d 0x336a0d0c49910a2 0x1643ce845d09ba) (w 0x7cc05885e51816 0x109c1188ccb1556 0x32c437a8973126e 0x23413f843f0ce2))) (q (q (w 0x15fc2d081a10fe6 0x248c1f383d3080a 0x24bc28688c310a2 0x5403783d705d2) (w 0x24d424b88dd09ea 0x23bc24d8815015e 0x1264263837f091a 0x70a0d0c0290c46)) (q (w 0x6842018527049a 0x205401480150a1a 0x123424b84990936 0x149a0d0c4c706fe) (w 0xda105c403005e 0x2a0a106c08d020e 0x350419a867104da 0x16841eb82e907a6)))) (q (q (q (w 0x131c286820b080a 0x1474415426d86fe 0x1014136820d0ce2 0x68400383ad0416) (w 0xf5c174850d07a6 0x126c40a8497002a 0x1264263837f091a 0x68628280290c46)) (q (w 0x1b544cd8a4300ad 0x9fc0ce82090dae 0x25041fc87f30a4e 0x82e037892307ae) (w 0x1014126802f0385 0xcc6b4426d8a4e 0xce28e81c301f2 0x350453b8885169d))) (q (q (w 0x125c24d84c7041a 0x70e417849910a2 0x9fc21f8631153d 0x36433887f3126e) (w 0x5cc23383670652 0x24d4497885108ee 0x15a106c82f0afe 0x1abc356899b0aae)) (q (w 0x70c10680e70786 0x82c13685a10066 0x2bc49a81a1114a 0x1434477892307a6) (w 0x541eb82e9125e 0x131c1bf848d0052 0x126c40a849711ba 0x1940b940338932))))))) (q (q (q (q (q (q (w 0x167441780af8a02 0xa401983d705d2 0xc69c41a1898e 0x2e5412b8ccb0dc2) (w 0x8c449b887d017e 0x19c44a786a30e62 0x317c36a86dd0326 0x1c5c3f9827f087e)) (q (w 0x143c1f385010132 0x24bc46188511246 0x5403783d705d2 0x45c15f849711ba) (w 0x205401980e1114a 0x126424688ef0936 0xa42868527033a 0x131c0d084050122))) (q (q (w 0xfec057400386fe 0xe26380330006 0x83a00ac5010789 0xaac16340298366) (w 0x2fdc56b403381d2 0x1bcc34c89a30f92 0x4940f38c6a8123 0x14340dd8a66815f)) (q (w 0x100460b40bf8a2a 0x8c415b855a81c3 0x7a410b8291050a 0x7e410a41258a72) (w 0xae42af41938432 0x109a0d0c98505d6 0x60c0a981551a46 0x21c0a441b382fe)))) (q (q (q (w 0x30841308a0e8387 0xae463641f984ea 0xa4404180288417 0x184415c868f084e) (w 0x74c05781e90c1e 0x1a9c63140298146 0x160442a8c43041b 0x9862ec82e6842b)) (q (w 0xf42143c32b1a9d 0x306c2c38a431692 0x14fc29c8a368557 0x1724305860f1446) (w 0x2bc0f482250456 0xa630d802903a6 0x63a057c11f0415 0x1d45aa411f8c3e))) (q (q (w 0x82e52082ca831f 0x229a15fc4d91b0d 0x2e0a16fc91b1aca 0x24ec2fd845d0582) (w 0x6d60da852285ef 0x20c21343178b3e 0x39c0e1407980f2 0x70e11b82408107)) (q (w 0x8de5018acd0015 0x32c04c80a908a9 0x111c22a40a990fe 0x2aca120c0a9089e) (w 0x4844ae43ad839a 0xf0e056800a877b 0x4c004800f084d 0xa4414284e28013))))) (q (q (q (q (w 0x192c6d0400f86b2 0x2a009c4bb097a 0xd6a1e2cacd063a 0xa6c09d43d38032) (w 0xf5e14d83588277 0x3e0328303001d 0xd921f8c9e11011 0x3321b2c07b010a)) (q (w 0x85a149c0970526 0x85e28c828903ca 0x7ac03a812f18e9 0xe4402e42898756) (w 0xeae07e874680bb 0x7da1ecc8bd07b1 0x2b0c16a426984d2 0xd140c843f7820a))) (q (q (w 0xd160f9863c8323 0xd8419584d30915 0xe3c21d8a7517aa 0xf3434043618722) (w 0xdd438c86a50a16 0x295c10282750346 0x2ef403783610a6e 0xd861c8838f0876)) (q (w 0x5d453b864314a5 0x334063828b117a 0x16940278268818f 0x13e091818317b2) (w 0x2bfa134c2a71869 0x1fc31e428b8656 0x2640c743cd80ea 0x63e179800b084e)))) (q (q (q (w 0x2d321fdc107110d 0xf0c065440181fa 0xf0e14f80cb9752 0x2ea406584490015) (w 0x55412940cb853e 0x11542768726853f 0x242ce859f08d2 0xd643058b6a8807)) (q (w 0x2b42768182880b 0x124a22ac131089f 0x300224dcc35122a 0xb1a263c5b504ea) (w 0x1fca271c2c51a12 0xf0e22184590786 0x1eea15ec2bd0f75 0x341a0cdc19b05d2))) (q (q (w 0x10c460d42e989da 0x13b62d689dd1352 0x32441208095084d 0x2640054241879a) (w 0xf344a08241019a 0x141e0ea85168483 0x26541c6870317e9 0x7541538287058e)) (q (w 0xe3613486310b72 0x142e0bc87311469 0xee21dfc5ad077d 0xe2c20a82810176) (w 0x1a944ca86ef0862 0x275c3e985ad09da 0x1efa05dcc490fa2 0x10562c489d3180a)))))) (q (q (q (q (q (w 0x1a6420a82870175 0x18c42d68c490fae 0x13b60358be68177 0xe2e1c583930fc1) (w 0x4cc02482271655 0xb9c0a788ad014a 0x12e40c287f30806 0x4ce0048343125e)) (q (w 0xbd2113c3a7084d 0xc2406c85a507f2 0x2940c18add0132 0x6143f98a5105ce) (w 0x24bc25c813102e2 0x4ce00481330686 0xabc052888f06b1 0x6143f982f105ce))) (q (q (w 0x241a1892f0972 0x205447f813303f6 0x109a099c4910cea 0x63a17ac385110e) (w 0x11a414d83cd1a92 0x4bc663834314d6 0xe4e47f84b9031f 0xe14213892515f9)) (q (w 0xd0c5358393074f 0xe4e33a848f0972 0x8c21bac02506e9 0xe4a201c0ab066e) (w 0x4ce24888150266 0x2c041ea82930805 0x23743f984590536 0x24216843b0882)))) (q (q (q (w 0x2b746a187ba8527 0x250a1c9c4690262 0x259c4e98b4b0b46 0x18c43b2876312ae) (w 0x100e56d892e87ab 0x162434c878703d9 0x1f5c3e8838b0c96 0x12f4624850b1716)) (q (w 0x142e21d86310976 0x4cc28bc6590cfd 0x1fc637451d8922 0x14860048d41012a) (w 0x54c53580df02d9 0x343206fc00901ee 0x1d412580cb15ba 0xabc06f8427014a))) (q (q (w 0x23fc0c287f30a42 0x18845dc40758972 0xb041a5871c8197 0x16e44ed8269071a) (w 0xa9c31881d50a0e 0x66c27480ca8497 0x35b41d2438d88c6 0x114404c80d889d3)) (q (w 0x114666380d98012 0x92c45284e915ba 0x248c01c838d1232 0x10446e84631186) (w 0x2bf2125c3fb055e 0x109c07b825505d2 0x29da125c3fb0496 0x1fcc0e68d4118ce))))) (q (q (q (q (w 0x10c48c81850a8a 0x1d4c125890d0bae 0xaf2283c009020e 0x146c0c181570846) (w 0x141c4528131074a 0x229215ecad908c6 0x32c48c804309d2 0x118c15e82af084e)) (q (w 0x13e4125890d0bae 0x10e25c84bd0976 0x71401b8a910119 0x5cc2478a77067e) (w 0x24083809d0702 0x2342288426811b 0x13e4125804315ba 0x12f425d851d00ea))) (q (q (w 0x23fc40a8133126a 0x36a021c4910972 0x182c3078add07fe 0x39412a816d0c0a) (w 0x4a437a815302b2 0x118c25c804301ee 0x148466340438922 0x12e424888ff102a)) (q (w 0x109c6b6851e80eb 0x236277826b055e 0x1244021893700ea 0xca417387f280eb) (w 0x16040d287db0602 0x23400383fb121a 0x2b64497843b000f 0x1d433784b9126a)))) (q (q (q (w 0x4cc0218937102a 0x10e246849111fe 0x32203ac7db1219 0x2444283591072) (w 0x1b6c52385d28193 0x36e09b86408197 0x63c1d340438086 0x133c1a1848f14d6)) (q (w 0x1fc64840f791fe 0x2b40c182af012a 0xa14239407f8536 0x18942a781310522) (w 0x3dc40a412985f6 0x25844b4828a81ef 0x135426d8b85132a 0xa345af810b0b12))) (q (q (w 0x230c49180430806 0x2464318892f0b72 0xabc06f84268267 0x1fa0c7c52102b3) (w 0x63c26685d915ba 0x20540c287f30512 0x23fc07b89350266 0x148403f85d881ef)) (q (w 0x6143f984ef011a 0x3dc49b881511fe 0x3dc09488a481ef 0x4a64df8bc281ef) (w 0x4ce26684c30015 0x343426180a5031d 0x1fe56e807f0016 0x1fc26680d9031d)))))))) (q (q (q (q (q (q (w 0x23fc07b81850fe6 0xcb4372407f902a 0x7ec1ac40f78656 0x53a125c2d9031f) (w 0x26454280d707f2 0x92c45283930612 0xb9c15780a5111e 0x133c0c287f305e2)) (q (w 0x1fc47f88150686 0x1764442424b8012 0x2444780c1015a 0x24bc125867e84ab) (w 0x7ec0b183588497 0x2b4098818102ba 0x1c26685d9046e 0x24d40c287f309de))) (q (q (w 0x237421d824b0cd6 0x24bc03f88ff102a 0x362003c48f0012 0x109c2748add099a) (w 0x1bd422a813105e6 0x4c645280d988c6 0x24dc31880430252 0xa840c741638cde)) (q (w 0x1fcc0b1832901b2 0x1c33a8935030a 0x123c40a88ff00fe 0xbcc261815881b3) (w 0x56658f819b071a 0x1b6c1458283040d 0x16e4380870512ae 0xa9c12d81d514ba)))) (q (q (q (w 0x1f2414541638c62 0x6942a28277187e 0x58c48c8159121a 0x248c02182a704b6) (w 0x237403785d71186 0x24dc33a89350c62 0x1fcc09887f30cde 0x3a407581850272)) (q (w 0x205406c88ff091e 0x1e246800700fe 0x285a021c0090461 0x2453b407f8012) (w 0x4c600488bc81b3 0xa5a09cc00906cd 0x245c641598012 0x63e0048caa82c7))) (q (q (w 0x1e920cdc0091939 0x242c842318012 0x92e0048338846f 0x1d4a135c00917d1) (w 0x2463742778012 0x576004815c8507 0xa20d9c0090365 0x2400740298012)) (q (w 0x4960048124801f 0xf6206bc00901ad 0x2406342898012 0x1e06d80068013) (w 0x16b40ea8a1f1801 0x2b1c63984c6818f 0x1b413f80c681b7 0x1c945ba88c4852f))))) (q (q (q (q (w 0xbce1958c1a857b 0x18b413a81d1143d 0xc06298899483a3 0xb82003c491000d) (w 0x1a640f6430996de 0x1e143e4819f15be 0x18c434886511382 0x3842f889da83db)) (q (w 0xce627a84a481c3 0x32bc6054367800e 0x12a426f83818e52 0x16b41c7870b14ca) (w 0x237449188c31232 0xe3600388ef022e 0x5b406c837d1295 0x6d2128c25102de))) (q (q (w 0x10ac2e580431812 0x18f43dd83a90166 0x9440a9815502ae 0x277c36984750a0a) (w 0x143405f85150006 0x1d1444441b58cee 0x2a94586872b0ef2 0x45c46e87f31abe)) (q (w 0x9462c0800711de 0x1ca408e805d1899 0x28641a587bd0de6 0x13742558697098a) (w 0xfbc1b8841d1816 0x18c43f98251087e 0x23bc46e8117054e 0x14ac4618923000e)))) (q (q (q (w 0x357c6658581071a 0x94600388dd11de 0xb9c12080a51a19 0x8c2120c92f14d6) (w 0xd4c064815f82be 0xa6c28185050482 0xe340da890d04a2 0x23fc33b89350972)) (q (w 0x2054497893706ce 0x268c1d68b5c8193 0xe04118c38f0b5a 0xe3c38584a909be) (w 0x23bc49188c31232 0x90649b800711ba 0x90405f81e90169 0x172c02a40b585f6))) (q (q (w 0x7a45e5853f044a 0x15628685150c46 0x2d649783670169 0x26646218cad0469) (w 0x1ef43bb879d0fa6 0x8c425484df0f12 0x18c43858ce10a12 0xd5410742258b02)) (q (w 0xd4018802b02e6 0xbac658838508ee 0x7a417d8c871aba 0x24341128919006b) (w 0x32445282fb016a 0xd9c47f8677126a 0x24dc49789231186 0x1c46e84b911de)))))) (q (w 0x24646c288fe816b 0x1c47785750cee 0xfac6808cae8193 0x230c605420f87e6) (w 0x1c2c254820f1246 0x24646c285ad071e 0x1bc00388ef1996 0x107c81511ba)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,15369773261),(2,1769950938648330244),(3,1761333),(4,77076695670209027729621128),(5,14631420108),(6,136901613223976),(7,17113186344),(8,119860593524871),(9,500916415587222887709215670744273933254700),(10,12349374516),(11,631424382291833152560337920132),(13,38387195256940211869229097),(14,93097618525725993520513029),(15,59152937974807478257833098148273266694),(19,8560320695475333308549),(20,9408879926765820256296),(22,936844939492425768),(25,1387137824704372755),(26,9150666051478864977960),(29,309073252423276170384538187657179788771233073170071596),(31,15348082927576656674823),(32,16644874441),(33,12483674284),(35,101167351799943),(39,77077876473537962840367145),(40,16175112393),(42,628946084029577261428885610536),(43,562197647966791730944219014152751562432537),(46,12101573066945013620743),(47,136902620020760),(49,422001312795365075836505977658005979996185),(50,1548340),(52,16710811720),(58,74961813094416700242567209),(60,84122438541352),(61,110510113611816),(63,140204578291884),(65,6789090952341205876757),(66,110510113595432),(67,84122371432488),(68,15385147569556372815908),(69,7379346223155702169641),(70,140204377301124),(71,1080987069898621072),(72,765084727010671615886188011561),(73,16711622708),(79,9150575965740274655380),(81,12416393256),(83,8781474434586323853447),(84,72543592894139377095082119),(87,140200014717075),(88,74357461319992925010387087),(90,628948502213127245532771033128),(91,113260906021007),(93,95044101707482679588596769341290212388777770495574036),(95,127008962027560),(97,1080982120350908468),(98,15237519568273341603919),(99,2576145825246059492003441606467592),(100,76473708360302825170346037),(101,70620227338165436563151446210335023112),(104,5030317386683448703493744760266769),(105,155037179535383),(106,16711123056),(107,8117504241769741648004),(108,1548462),(109,314470925711887846411140980777),(110,16711139352),(111,120956346589329),(112,21103583754028601479540343600329334822),(113,20771479608898340068388040859938267161),(119,8412152194057900466201),(120,136349710721158),(121,1253428),(122,10000425012),(123,14610384314609596538926),(124,4990047236500454996152754202132613),(125,990895282383364229),(127,42207857213996080662117167804149211144),(129,136904231075936),(130,10000310324),(132,314474553079813667132507963450),(133,314474553079777631738687881296),(135,136903560470614),(136,136903559970902),(137,136903559872598),(142,114859316620756203868667949),(143,1148520721666203814),(146,8523301086746266107944),(147,100615448461398),(148,37783433282875301598502932),(149,99141067694259250158682137),(152,12483698833),(153,1810638),(154,4340950693250418919928809309479054),(156,116008275722372),(157,8560036937909060829224),(167,1139540462862303411),(168,812186593374793230411010482246),(172,16174760113),(174,122057670140046),(175,8191205650223496044685),(177,103366576767121),(178,16643440692),(179,15237582622516415488022),(181,124826276857168573766492182),(184,1139542662422429883),(187,1004423673317326988),(188,15790984946377372188742),(190,13134644785966536564809),(197,51509734987502575441508606129801043986),(198,12617996332615759765525),(199,122057469034646),(200,1031422182813761588),(201,574473698252265853157117050920),(202,16711139424),(203,103366375375001),(204,32038674262801896899411984),(205,1139531663681945745),(208,9408668240538688847912),(211,4237311749177297981555786200275051154778791982),(213,13134568224772871004165),(215,10773348923201055662084),(216,95118829191208),(217,122057334636676),(218,74962256293719812521820200),(219,90718635196456),(220,125905154768936),(221,125905155432488),(222,112712559526033),(223,69219341984059481622904965),(224,125905155432500),(225,1657386790648520749),(226,1026915284113858601),(227,1026915284114505769),(228,17047003262),(229,37783433354932895636430868),(232,4169428075403597389832),(233,1148544910854864936),(235,10920936384940078211079),(238,17614340000011127101951973209923690502),(239,103365100068916),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,172884213875445638384110065866998651625492),(250,819750800901324841),(251,1035923583015108649),(252,911213334036886345598858813481),(253,9150418326556760252457),(257,1540284404982276118),(261,18135842811234582790307848),(262,4649056922773817245740),(263,5030607094575584903014519679655977),(264,8560118009300832780328),(265,8855234388183684874281),(266,63144577093940101678641795301426765870),(267,8892371076208741384232),(268,8560118009300698333224),(270,16710893592),(271,7464679435843839591967667626770448),(272,15237582629110666403887),(273,2535563662182935433296210846588946),(275,74357129229057803783651460),(276,38387896287281850947977286),(278,309519165776233357734404456468),(279,3456759802610970293228846808983953707041439748),(280,1022594089789506730268404932681),(283,990906276962730120),(285,16711024712),(286,4575269945379467411493),(287,30528992813381748808384517),(289,2535563662182935433296210846433284),(290,8892235968219316289576),(293,139105000063150),(295,70126147164355527891656745),(297,91819556913296),(298,131953274830993),(300,21104030014092485154350856366438498357),(301,37783433282871452972195881),(302,911231467481404650877782196265),(304,8855365000267647991921),(305,1612345296145604655),(306,628941247698866274838120562823),(307,1720444884026368059),(308,11363757329598632009769),(309,846777894948708492),(310,4787215711312213236697871264686121),(315,132505916547220),(318,1148544912465666193),(321,990895831602266248),(322,11879702568),(323,1387177408666705940),(324,8302016720152378327173),(325,1711436584052023349),(326,38388006967746292936736845),(327,1085481871150817416),(328,11879686184),(329,9335169456133538193448),(331,314470925933356871582451310609),(332,1085481871016599694),(333,11879456808),(334,16174686248),(335,102815545606288),(337,9150666052578913615913),(341,28135300469020532069232304747031250388287192449030),(342,15385156547615750807578),(343,136353871487108),(344,12282388532),(345,12550823988),(346,12013690932),(350,74960189907059350239854737),(351,103367843513969610435272711),(352,11363433067675876794373),(356,262469585527588075255755751428),(358,15237582622516214161430),(359,16980049972),(360,846777896961998900),(361,828760198978109492),(362,846774597487591476),(363,846777896022474804),(365,124826092322162295106363431),(367,623991299749632836744430034969),(370,180757986115227590320183255062),(371,990895281846403185),(372,125909048418501),(373,101167352037526),(376,16979730565),(377,2535581007851886648684505255551022),(378,8855468600655961276550),(379,31243031957005462884253126987209399862195376168985),(380,136901614297140),(381,12416639016),(384,3991987215781190081523141863065974379204935721),(385,12415565864),(386,166646381895917574),(387,1148555360443424918),(388,6287858970060702717543058422161430),(389,465523892125557326400481637227177852452868),(390,16711622696),(391,14362132566),(392,63473212974262819592171896764212158508),(395,9335097462319832473640),(396,1639378441399312433),(398,140201625305233),(399,14698381460),(400,31133566345106709893292054),(401,631421962853566745937617928324),(402,15385147569556373078084),(407,7464738912279247193402483138699281),(409,3579060206902842671112),(411,16980074643),(412,1117010368755073121),(413,111234309995293603084910637),(414,16980090932),(418,8855477587511029678212),(419,30226798351064124178899015),(420,1842008532686258180),(429,32039854985043498058162180),(430,59157582676319694354885823030704128004),(431,68623971425745345577507974570825662468),(432,171562331702812975095863241117752873751840027120813927238205775897),(433,8681183309035657821822893972201492),(434,8523301065852458090536),(435,1117002668952002613),(436,100616455241768),(441,1459208065542299652),(442,1459221259950268453),(443,1387212592770359316),(444,16980074548),(453,17614360255191490793514664174337335317),(460,30830486416546752706707495),(461,15385071001762416197637),(462,1148539960636350516),(463,103372308125991632708026390),(464,1032472520945181810018459394054),(465,11602029745596728857628841806401344117648094756905),(469,101165338525719),(472,15237433991081509568534),(473,1720444885033271343),(478,1076444433715691663),(479,38387896287284599861149758),(480,123324527485173324740878398),(481,9150670547930390528016),(482,140201423978641),(483,38387896201690914952224790),(486,1080944184649654312),(487,940933566386332928225162371080),(488,15053020595190753755202),(489,40200694617296899001614405),(490,480499806122379202895107205605555138125877),(491,103366442229800),(493,1121499673590530100),(495,38388006954235494054682697),(496,108203546837467422681391177),(497,101165338640520),(498,828752501322965044),(500,136904835899432),(502,114860939934234693262360653),(504,15033171992),(506,129661463572743782413180940),(507,990895284060987444),(510,14429610036),(512,990904630581076113),(514,9335043396581497135277),(516,1657386792527716423),(517,14899699854),(519,15237582624165011775561),(520,76473265985273360310304932),(521,139100503048244),(522,762608847633171727719290216468),(523,12617996332615961337863),(524,8412706204991721275444),(527,9150584943799652458628),(528,136901479686196),(531,9798992004),(532,132506789158952),(537,123314603042287727034376258),(545,1117025213370474697),(549,9150670538582864838801),(551,118211392749713),(555,1071984270166769830),(556,1117003217700716560),(560,12618036865012607426579),(562,1022576859423557065249462099972),(564,16980336855),(565,16711139430),(567,314474553079809162983594713168),(569,9076626847213527859350),(578,1121499673254854708),(580,16711450676),(581,4612122919274396909628),(585,33853944789819433645621292),(586,36876222449883555029352498),(589,419248647505930095806747381927993737068585),(593,16980582452),(598,120956615032884),(599,129661795582611912733114394),(600,8707908163813708087502),(601,277332120254960645426268094510),(602,628941247698870792181978898568),(603,34156139229618510651138065),(607,1031425481684066356),(608,37480611536681379444654146),(611,111225861386500695405223977),(613,136901479923764),(624,995392284404023429),(625,762608544811195802385639653396),(626,132506789388328),(630,500914421684389404026014313828180451074057),(640,1220660),(645,11602063196714194285724807919770436574274168102937),(648,103366442246196),(650,128108608659496),(651,1135043461647171711),(652,132506789404712),(656,120956010930216),(662,140203706310878),(663,34897455101275552221723189660698893114725278105644),(664,13208377720165357707305),(665,31133049903827740552118294),(668,128108608430120),(669,8523224525002509590663),(670,127005875159080),(672,9150490364358582894632),(677,9150666052579047833641),(680,1062975421308510260),(681,132506789404744),(682,29016654879673355409162246),(684,1044961019980455988),(686,1000349550337257283003001471029),(688,16710942744),(698,1139537709519003701),(699,38388006895679900456771609),(700,12987079838376689066064),(701,106390158108042179981795401),(702,136905304817776),(709,539068416266718458408634578121970246172713),(710,60450460408816211336028227),(714,37480722248663321169739820),(724,138554371768461),(731,4685936919365754150934),(732,4686022490505305563183),(733,13503521126143398363182),(734,139102650925108),(737,1134989028707237940),(742,1148555360443424943),(743,1144046262788341966),(744,131957436235919),(745,446499651826177397732060062507843207897096),(746,596758434119235748101247860910),(748,16107937998),(749,4612194981816908029997),(751,1022608598670229526448183894038),(752,421971238626495625348940635779010127872006),(755,103366442475665),(756,16107044936),(757,9187559474197087117399),(766,1909593318791725106),(772,138003474448453),(778,15385134050510213914643),(779,136903559987286),(782,14362001432),(790,13577312601638340780073),(798,131951194325124),(803,16644972670),(809,1117025205249368151),(814,1117025213101121631),(817,74962182511230063470780455),(818,120958897053829),(832,1751936540138848260),(835,1787965337157812228),(837,1823994134176776196),(840,15385147558008749203476),(841,12655038443398636167190),(842,31133308234815862091358230),(843,38388006882169101574660118),(844,3547445),(846,178283314408939000453610389508),(847,3252489),(848,3137889),(851,1769972931565568044),(852,108097937136992260),(853,3252501),(857,3514649),(858,3547417),(859,3219739),(861,3350811),(865,3318049),(867,421971238626495623837783361260723659489286),(871,3252519),(873,136354543165644),(877,3481897),(879,3547433),(880,14352044320389790793794),(881,14499618272979467206722),(882,1783483730447679532),(883,14794766178158820032578),(884,1819512527466643500),(885,1842030525603495980),(886,14942340130748496445506),(890,1499283),(891,3121461),(895,1499188),(897,3137847),(900,3547447),(901,4685981958111276752969),(907,138003474841748),(909,3252549),(913,262474119257666047147497807878),(918,3023177),(919,12654975394653858742280),(920,3514697),(922,124826092304153396034289690),(923,218259904036963),(924,14610298737421724516418),(925,222108194734179),(926,1878068121400131634),(927,3910993502292410744876),(929,551314261484843848226273820464185927213077),(933,3449175),(935,3514711),(941,767611684168060962188527058950),(942,1135007721545826428),(943,12618036865013211799574),(949,3514721),(952,963850593599782998),(954,1540298698364862486),(956,3416421),(957,3449189),(958,3481957),(961,33249260523574189116170278),(963,3449191),(964,3481959),(977,3481969),(982,1040432681274671254),(983,107605761626495690282967060),(984,13134568224770857803817),(988,51177427936563469212387987541813526534),(989,136354073264332),(998,1116993323170717828),(1005,4612194980714644938793),(1020,37480611536681379645997122),(1023,119997989111268247358480454),(1032,12101528030949210136644),(1037,31133566520765789206003734),(1041,14093884498193632993367),(1047,138554573168781),(1048,314470925933356879279032705049),(1057,4612235513113841639501),(1060,119998505593084561550655492),(1061,1540282755445891091),(1062,136901480038550),(1065,13503584176538181550119),(1067,140204377366732),(1069,945896811412547764048678862926),(1083,12987079838376689000521),(1085,34156139337704901708029969),(1086,1540300897656692758),(1089,37783433305411993916276796),(1091,1031445275376517253),(1093,14499438108649850052614),(1094,112713431916679),(1096,1491011),(1104,936845491127328910),(1112,15385147566807594008612),(1114,12101573072442572177416),(1132,32644723813294625893433412),(1141,2576175537922622588514282166984740),(1149,279807395833728110513388732462),(1156,1148555359436914863),(1162,11363649245956354228265),(1168,107599010140683813456879657),(1174,103367843486942513972305945),(1182,12618036870511105556559),(1183,139105000063164),(1184,1117016417277452433),(1185,1720444885033271358),(1189,108313439240333),(1191,3383639),(1194,3383607),(1195,3416445),(1197,37783433354953239219109968),(1198,131401304367238),(1200,14093884498193834369086),(1201,13023973324872827199510),(1203,3383679),(1205,3121521),(1206,37783433377478385121067088),(1207,138555176222816),(1208,16711123040),(1210,1253448),(1212,589848),(1213,16711139452),(1214,1148553160883421371),(1215,16980574334),(1216,1032316),(1217,31133049917346786107006998),(1218,1148519072331612310),(1220,1459210814321369092),(1223,14899699862),(1226,262470492037476332793191841836),(1229,3416373),(1231,120959433859220),(1233,3383655),(1234,13577312605488041173069),(1235,7305586271207541497895),(1236,38388006967750141026107440),(1237,591773726342585597382237863984),(1240,1540282755446136851),(1250,31133049917338539434254358),(1251,14020088513050473963612),(1254,9371954913422083276942),(1257,14020088513050473570349),(1259,3449161),(1260,29319919527915765965029384),(1261,38387896201690914952200230),(1263,76171182117838041390874820),(1265,4169450589554852831249),(1268,37783433377471237355864141),(1269,77078097879507244292661398),(1270,1589839394113216572),(1271,1589839396126556220),(1273,1387141674270367780),(1274,11990861078954968186946),(1275,38388006967746293205270608),(1277,136899399237656),(1283,1661881595122647120),(1290,1459208065542299657),(1292,28412966863738020437475350),(1293,28412966809694825110355993),(1294,136901412061238),(1298,279803768023152502811975254024),(1299,1711436586065436741),(1305,12101573072442572193800),(1306,99136086609449551411879961),(1308,8449626720234194182292),(1315,3481929),(1317,9150575955842388140183),(1318,9335097462319832473764),(1320,136351925542928),(1326,11437445226701668032534),(1329,139654687866952),(1330,15237506057473788264470),(1331,1044961022799282309),(1333,14765490323),(1334,140201625510042),(1336,14093884496544566927454),(1340,1603340847884836932),(1343,1031448572636569773),(1344,15237474527328594370598),(1345,71939609694265668510605484),(1347,4685981949314176983088),(1350,122055858200711),(1351,1071953480082833553),(1353,1040432681274720431),(1354,137451571470514),(1357,8855401035659521876039),(1360,37783433377477284535599152),(1363,33854018585804027250196524),(1365,38388006967749041380261936),(1369,13208364209365737611302),(1372,14020097521898996146268),(1373,314470925933311835585707646984),(1374,1612349146651205670),(1375,1022594089789506730268404990039),(1376,13577375657532561612848),(1377,990895283188695173),(1379,11437553313092724973609),(1383,1720444885033402430),(1384,1130533264211607716),(1385,17046904958),(1390,136354408882380),(1394,940937797626638517488289628182),(1395,936859235224002693),(1396,132504641216647),(1401,15385071001762416369684),(1402,13134644792563942072388),(1403,14020097521898996146236),(1408,9150521919795161612433),(1409,936845489248256133),(1410,12101424440460527869977),(1411,59152937974807478921969944492704645156),(1413,12101501009351378804744),(1416,14093884491596093415511),(1418,14093884498193834295375),(1420,1148553160883421307),(1422,1085481321462112396),(1431,12101519016052702519301),(1434,2576128491667288936085707345477676),(1435,279808000370424893023302664236),(1436,122408425186410819356295234),(1437,119688342092277903713206338),(1445,1720444885033402462),(1451,9335178533160573436052),(1455,38388006967749042118557776),(1456,1540298698834763798),(1459,14093884498192760496175),(1460,14093884491596093440062),(1465,124809335308436),(1473,465523892125557326400555437718122614956036),(1474,2576128490155799620174094440783916),(1475,33249260510085932839911446),(1476,463918594066161671),(1482,12101573059248096747537),(1483,1855527031841275912),(1485,1603340847884836900),(1486,9408879905874562564238),(1487,9224480049372071608498),(1489,5030631864259581138656470505128069),(1493,2924853),(1494,1855516035382657044),(1495,36875853429412795251048468),(1497,34714098371530974360876913147404806476809793323014),(1498,16710811672),(1501,34156213174253781957345348),(1502,13577366650331427348521),(1505,1387141674270367764),(1511,93394131737687874263891990),(1512,1657454962584191024),(1516,77078245453459833969107097),(1520,1040432681274720422),(1521,136905304703000),(1522,252559716987521837668862312452),(1526,15385147558008749203492),(1527,15237433991081979469849),(1528,14020088513049064284205),(1529,314474553079800149735885086768),(1530,14093884496543895789647),(1537,14832746629),(1540,130306893258900),(1541,32040076413534073967444034),(1542,119687567288493311217205314),(1544,11437373172956055117849),(1545,138555176222792),(1548,30527590802285351592599560),(1549,309519165997544756919495245870),(1550,15237433991081509568537),(1555,126045163959114853190877234),(1557,16644251744),(1558,14899536007),(1559,1603336999258267693),(1560,120958896783493),(1564,1107986675685277735),(1566,12101424440460393652249),(1567,2150098843603716459575852614696964),(1568,628943060570866151695617171481),(1569,1711436585125765173),(1572,14093884498193834369118),(1574,262474118076930293647676858374),(1577,124825391327875845084078121),(1578,14647106643980540108804),(1579,1612345298024652847),(1580,12987016787982040137801),(1584,9408965512754148131023),(1588,4575269945379467411500),(1589,100616455266454),(1590,1148518522240049302),(1592,7305658334849832984711),(1595,1720444882952626235),(1596,262474421489161483201370275844),(1597,14610330271413866733609),(1599,1711436585126035507),(1602,125908712800453),(1603,101167352037511),(1606,14899421331),(1607,7231862348606625349765),(1615,1148519072331612183),(1622,115465993148859566883962927),(1624,136351724003460),(1626,1459221261091119108),(1627,5111761501465224958596606862622853),(1628,99136086609449548123275269),(1630,12655038453846748413990),(1632,136349710737540),(1634,8117454704924431646864),(1635,136349106315289),(1637,4685981949314176983048),(1644,3431418694817707868166),(1653,1603372184301789285),(1655,421971072473048145111643598972307040837654),(1656,8276094662233603991441755194736706),(1657,279805582297442758076450619465),(1662,124806919282838),(1663,932355635596632200),(1665,1720444882952609847),(1672,3800421130838347161625),(1673,136902620217416),(1674,963883583378350223),(1676,99136086609449551411879953),(1687,1117015866313211991),(1688,16644644960),(1691,1040442027123286151),(1693,136901412257846),(1696,120958896709765),(1698,123708950888593),(1700,932341889956454536),(1705,11363649245956488470569),(1706,1022608598670229528097451335705),(1714,3800421132487614603289),(1716,135804451586196),(1720,101167352037529),(1724,15089733919008555704326),(1729,2089179),(1730,4685981958111478079561),(1731,12618036868861837647879),(1732,15237506057473787895815),(1733,124825649622825273462874167),(1735,1657456611449118793),(1738,16577429691),(1743,37783470270965980770877486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a644ab8c4300ad 0x30f4399872b0e52 0x8961f983ef07d6 0x1cf4031873701ed) (w 0xd341a587090d32 0x21f434b87510e92 0x89460584dd0956 0x332c31882a7022e)) (q (w 0x32c4546406380de 0x8966a086d305ce 0x1fcc4ab864f0652 0xfac1dd89e30e56) (w 0x12e41f383f307de 0x8d645289370c62 0xa1c2fe87430e75 0x274c4a1873f0552))) (q (q (w 0x1f143a687d30df2 0x26a42d585b50196 0x18c4037827f087e 0x32c2120c52b00c6) (w 0x2b46a283350512 0x1fcc00187bb044a 0x137425384b90482 0x188c11a8c0b0956)) (q (w 0x18c47f850d114a 0x24dc665850f0a56 0x1c477892f00de 0x83c1b388c31246) (w 0x24bc49b80c9126a 0x18e40a88dd016a 0x136425d84bd0745 0x26406b420f8c62)))) (q (q (q (w 0x250406bcd41044a 0x129c25b87f3044b 0x83c47f82351816 0x2294194832b065a) (w 0x69407185810fb6 0x24d46658063121a 0x237405a806f0192 0x24bc40a89231186)) (q (w 0x12e400388ef126e 0xfcc1f78bba80c7 0xda205ac4c10ff2 0x2af4452810d039a) (w 0x1d2c3c382a710fa 0x2c443e787d10e7a 0x24dc2d686370956 0x38e284800711de))) (q (q (w 0x16b449188c30169 0x1d3c49e42358a12 0xe5411481790be6 0x38c11a417989b2) (w 0x24d433b88ff02f2 0x243400388ef126e 0x14c463440e38082 0x1e8c1d0833b0552)) (q (w 0xe5c3bc873d0f0e 0x8a43e787d10fa6 0xf2c31b84ab1622 0x14240bc80e3016a) (w 0x23fc2d6890d09b2 0x15d433b89190082 0x24dc49188c3126a 0x2d61d7800711de))))) (q (q (q (q (w 0x1924071c4f50cfd 0xa1c20a89948453 0x8d60d387c90d32 0x63c02186651961) (w 0xbec06c83590522 0x9063818ace831f 0xae45f042519822 0x7a409280850a82)) (q (w 0x8a4698408585f6 0x18e4978063016a 0x5ac6bc86f309c5 0x2d608b8b89069a) (w 0x1bcc15f8d790589 0xbec12f8abf197a 0x18e405a88a5069e 0x230c5388b690bea))) (q (q (w 0x19dc47f84d91246 0x2d600388ef126a 0x35e434381ad0595 0x1a643a582bf1096) (w 0xa2626c87d70fa2 0xd3c37989a318ad 0x17d431c801b122a 0xa245388b69016a)) (q (w 0x19dc47f84d91186 0x142400388ef126a 0x5ac3bb8c2e8037 0x2d62848117170a) (w 0x2d41a7821b0661 0x13642d68b6904ce 0x230c37387130e1e 0x19dc47f81791246)))) (q (q (q (w 0xa4c2bc40b5926a 0x23fc05a87d50ed6 0x1e0a05ac9350cee 0x99c1a7827504be) (w 0x20c426c85ad16d2 0x7c18c820882d7 0x75c0198b9b0af2 0x1b7c34c87790ed6)) (q (w 0x5ac3eb87cf0faa 0x1e3c00d80b5034a 0x1b9c37083d10e26 0x142449188c30e72) (w 0x2374020890d02f2 0x23bc49a867711fe 0x281c4d2401b800e 0x4c4580401f8872))) (q (q (w 0x133c0b8842d14d6 0x1dac3f985790686 0x24bc58887d5030a 0x6c020867711fe) (w 0x1364020890d003e 0x19dc06488ff11ba 0x24642d68063102a 0x1c47789350aea)) (q (w 0xd3a00dc937125e 0x2e0c0758bc3050e 0x1b9c38983b31286 0x35e423f813e803f) (w 0x2e4035805d0256 0x1c46e88ef1186 0x1f0c4eb87c90d6a 0xd6264803480bb)))))) (q (q (q (q (q (w 0x1a6400f805d0311 0x15ec4b3894f0f92 0x1b041e887c70ed6 0x103c49188c30dce) (w 0x18c403186510f7a 0x1c4778815126e 0x17600d892f11ba 0x2ef41c885550f71)) (q (w 0x229402a832f160a 0x32b42ee865b1822 0x161c31889231186 0x24dc46e892f086e) (w 0x177a035c00711de 0x145402a88a5022e 0x229205ac93711de 0x28e41898d031506))) (q (q (w 0x39c34586e90992 0xe443dc836b06de 0x2c145de8c3d070e 0x1ac2d5884b016a) (w 0x248c4618cad0bba 0x1f2434c86df0e12 0x275c3de8967129e 0x23fc3e287a30f86)) (q (w 0x19443e3876b0af6 0x1c47789370c62 0x237449784370b0e 0x4a2035c90d0a1a) (w 0xd437888a51116 0xeec11c80610502 0x32b455587b1172a 0x10dc035836d07ea)))) (q (q (q (w 0x2464461805d0b0e 0x275c3de8967102a 0x1f143d187c30ef6 0x1f1c3b5857b11fe) (w 0x24dc00d86310ca2 0x23bc46e892f00c6 0x9043ad4035800e 0xe41538117069a)) (q (w 0x2fc02a863d114a 0x16d448c800711de 0xb9201cc92f126e 0x9d408b834d039e) (w 0x8241ba83ba80bb 0x1ea43d086df13ae 0x35c3f940618bc6 0x184216843f00d7))) (q (q (w 0x1bc13a805d114a 0x1c6c2648a6b0072 0x1ce447f85b50d9e 0x230c26f84d9166a) (w 0x24bc49b88ef1246 0xe6486800711ba 0x42421884ed1995 0xf1c3268b85069a)) (q (w 0x22943de879d022e 0x248c4618055016a 0x24dc318892f11de 0x62202ec00711ba) (w 0x1b044d4843f0876 0x265437385b504ea 0xe402e806f1996 0x24dc47789231186))))) (q (q (q (q (w 0x1c46e8919125e 0x16d41284039921a 0xcac26f8b35170a 0xca401c405d865a) (w 0x18c40a832d0656 0x14ba01cc0350036 0x1f144b3840f0f46 0xe42c089c70f7a)) (q (w 0x18c47789231186 0x237449b8631125e 0xd4196832b000e 0x13240da40398036) (w 0x33c1a240619232 0x188c3438d410a8e 0xe441b787f30b56 0xcbc4b688a5070e))) (q (q (w 0x15c2c58b05187a 0xca449188c300c2 0x1ef421b83c90656 0x275c3e486990dbe) (w 0x13243e287a30f86 0x1f1c3b5857b11fe 0x24dc31885870c9a 0x1c47788dd125e)) (q (w 0x18c40a89190a1a 0x1ec40cc40618036 0xdb45558cad172a 0x1dec3d18061121a) (w 0x1f0c3e2896713ae 0x161c21b864d0f7a 0x24bc03189230072 0x205446e89370c62)))) (q (q (q (w 0x6c01a832d0656 0x23bc6aa8d30806b 0x2144524039800e 0x1ef401cc8150072) (w 0x18c4020890d138e 0x24343ed8539126e 0x2c5418840618082 0x3da05ac32d00ba)) (q (w 0x7e407583730e36 0x229404287af0f62 0x1dec3d18061016a 0x1f1436f869912ce) (w 0x271c3e487bd0f86 0x230c020890d0b02 0x1c47788151246 0x18c1d789370c62))) (q (q (w 0x18648c801b125e 0xe629c8039126d 0x24bc2c3864d0f7a 0x6c03189370c62) (w 0x104486892f0fb6 0xfc34340858036 0xcc63d80eb0bee 0x69412e87af0a26)) (q (w 0x2434042832b0072 0x205449188c30082 0x255c48c800711de 0x1dec3de87c90d32) (w 0x19343e287a30f86 0x24bc01a80610b0e 0x18c00d89370c62 0x1c4435b814c8067))))))) (q (q (q (q (q (q (w 0xecc18d8117069e 0x1cd443e884b1286 0x18c43de894f12ce 0x1c477845d09ba) (w 0x1d2461380f6806b 0x45c1e3887d069a 0x117426e8631054e 0x250c1d9873e8073)) (q (w 0x89201fc4dd12ce 0x129c19787f30992 0x1d8c3ce857b11fe 0x15401f86d50e52) (w 0x24341948039114a 0x2ae4145865117e2 0x205449188dd006a 0x6c318892f00c6))) (q (q (w 0x23bc01989371232 0xd44e34039800e 0xe43188041121a 0x6c03188150066) (w 0x2b02019c92f126e 0xbec15582c303fa 0x73413188a505d6 0x258408681170bf2)) (q (w 0x1e8c23083e11566 0x268c4b38d8914ca 0x1ef43e28699129e 0x248c46186510f92) (w 0x13741c785ad0c62 0x23bc46e870b09be 0x10dc5af4035800e 0x18c42dc805d1836)))) (q (q (q (w 0xe619584df09ba 0x9d455d842d00d5 0x95c0c7806f03a2 0x23fc264870b09a2) (w 0x10dc1df403f9b0a 0x18c44ca873f1836 0x23bc01f881480ab 0xe44528055000e)) (q (w 0xd4194832b065a 0x237438584dd09be 0x1c47789231186 0x941ad4035902a) (w 0x27dc57a8b9b1086 0x10448685810a12 0x137c1d786311246 0x1f0c4b3877b1892))) (q (q (w 0xe600388ef0f7a 0xfe55c80411219 0x6c01980350072 0xe6497893700c6) (w 0x2c443e78957007d 0x23bc01980350072 0x24dc00d8063000e 0x19ac49a401b925e)) (q (w 0xd633888fe8067 0xe608b82a719dd 0x1acc3a7801d0615 0xfe38087071336) (w 0x15600d83670069 0x1a44094874916c1 0x1d3c5724061822e 0x18e380870712ae))))) (q (q (q (q (w 0xb8a01ac0350035 0x1bb4391855d008a 0x1ae15384bd09ee 0x1c2417183991821) (w 0xa9c32a87db0f92 0x2692042c581022e 0x18bc1ad86690b56 0x22c43d1864d004a)) (q (w 0x1c043828957064a 0x1ac042832d0072 0x13442c081170cb2 0x310a035c4d709a6) (w 0x214c1a885dd12d6 0x15741718c1104be 0x1b8c37687130f26 0xa9c25e84f70dce))) (q (q (w 0x135c2698581022e 0x1fcc22c813a810b 0x1c241718185039a 0x27cc3e48539033a) (w 0x45c15386550fb6 0x160400388ef114a 0xcb40318038816b 0x1ac0428bcf016a)) (q (w 0xebc32c89231186 0x229408b89190c36 0x18e00388ef0b02 0x17643dd888d05cd) (w 0xca40c287f304fa 0x24ba035cd83125e 0x1574171406380c6 0x1bb4391804509fa)))) (q (q (q (w 0x11625e84bb054e 0x2fbc042c25f0429 0x1e7434c8957183a 0x112064c7a90f3e) (w 0xebc46185810812 0x196445280c9022e 0x116491800711de 0x1a644ab80851821)) (q (w 0x121c3a887490e12 0x196449180451436 0x1c47788a5022e 0x195437b80b4808b) (w 0x18c022806b0b02 0x24644978041121a 0x6c40a8035126a 0x23bc48c857500aa))) (q (q (w 0x34dc1304045800e 0x492031c7f304fa 0x74c15c82fb06ca 0x21ec031406b8cb2) (w 0x1ac0d287db0652 0x2054020890d0b02 0x15d449a80550036 0x1c47780451232)) (q (w 0x2cda01ac035125e 0x17cc2ee81cb0656 0xd8c3a7848309fa 0x12ec2c081170192) (w 0x1162ed84f9097a 0x10cc1e885af1775 0x1140748d7919b2 0x160425d84bd1712)))))) (q (q (q (q (q (w 0x1044868d310a12 0x196449789231186 0x23bc01a8033075e 0x205400d8055000e) (w 0x1c450a823e808b 0x18e606869f0e36 0x18c1f38cff0f75 0x61402d87f30536)) (q (w 0x230c1b186b3027e 0x45c15383af1246 0x2a82031c00711de 0x83431a81850502) (w 0x15741718c1103b2 0x222c34584330de2 0x18c07580e91af2 0xa9c49188c309a6))) (q (q (w 0x45c19085090b02 0x1c47785db1712 0x1a72031c041121a 0x26c40c287010736) (w 0x1acc3a78039027e 0x160408b836300c2 0x18cc22e84948073 0x61410f84331312)) (q (w 0x35e4445871f0de2 0x18c064803901d6 0x196449188c31b06 0x14242c082a7075e) (w 0x176c5c481170642 0x23bc0198041121a 0xd44978d31000e 0x11440a801b00aa)))) (q (q (q (w 0x1f1431a81a68073 0x2eec3be85b1166e 0x116284858114f2 0xbec2908cb10341) (w 0xcac3cf801280c3 0x1fcc03087db15e6 0x12e4461818509fa 0x310a031c5db0b02)) (q (w 0x2e1c3a48b3712ae 0x3ac0748c79090e 0x160449188c300c6 0x176c25e84bb0a12) (w 0x267a031c00711de 0x68464f837b020e 0x7e2035c10d05f6 0x1de4038c6d70f3e))) (q (q (w 0x1ddc19580c5132a 0x18c03589210fb6 0x12e449188c30bb6 0x1c4778041121a) (w 0x24bc27c84bd0976 0xd401c88a50066 0x34c440a801b00aa 0xf4c00b406380aa)) (q (w 0x61427d87f3008a 0x134429589231186 0x23bc2ed84d709a6 0x8da022c92f000e) (w 0x5c2228081012a 0xf9c3dd81850fe6 0x134429583af008a 0x20404a8008808b))))) (q (q (q (q (w 0x2600b8445063a 0x1044868d830089 0x17640048cc6802f 0xcc268852b002e) (w 0x6c01a8039114a 0x33c2004c81500aa 0x1dac03886eb0406 0x1dfc3bc832b129e)) (q (w 0x176c49087db0eee 0x17646588d48802f 0x1164030829b09c2 0x230c0c287f3002e) (w 0x23bc020890d1246 0x4200bc92f000e 0x1fcc173831d111a 0x6943ed887b0652))) (q (q (w 0x104486858100d6 0x256a008cd83021a 0xc1c3f9862f0882 0x43400885d9063a) (w 0xcc2c0861f002e 0x244978041121a 0xd401c88a500c6 0x34c402a88150036)) (q (w 0x19dc252400980aa 0x5e33e88fe8023 0xd6200dc00906ce 0x183c058403381b2) (w 0xf740c283c2806b 0x361a01cc8150012 0x8bc34587070e9e 0x1ef4379811d0dd2)))) (q (q (q (w 0xa9c07580e908ca 0xd2c1a684d90c62 0x16a42ea40458aee 0x116422980cd051e) (w 0x205401c81850fe6 0x19d4028829d0852 0x243202ac01b0012 0x2402880550642)) (q (w 0x205445281170036 0x34c448c800711de 0x29ac22540558036 0xca40c281330fe6) (w 0x20540048bc30072 0xa3c06c4039914a 0xf0c22c8453063e 0xe407381850fe6))) (q (q (w 0x19bc49b8d550de6 0x241d78553053a 0x1c4778815114a 0x18615083588073) (w 0x61448a87f30652 0x19bc49b8d550de6 0x144486803903f6 0x154c40a88a5054e)) (q (w 0x1c4778009075e 0xe600d80551a62 0x20540c2844b0fe5 0xa8466340558012) (w 0x2437a881500aa 0x114c1508b008013 0x6a02ac1850fe6 0x6c69880390012)))))))) (q (q (q (q (q (q (q (w 0x10c19b863c8013 0x115c52681e503d6 0x6e28a80bf0a1a 0x6c48681ad06b9) (w 0x1c4778923033a 0x13644bf401b925e 0x14542ef8bac8073 0x6c5834063854e)) (q (w 0x340c2d585b50bee 0xb343be887d0906 0x1bcc37c894f12ce 0x230c031890d058a) (w 0x24bc49b8d851232 0x23bc1c48387054e 0x331200dc8dd000e 0x12e423384770686))) (q (q (w 0x5242bd8079010e 0x177c66083170ec6 0x2428a80bf0a1a 0x23bc6c28919126a) (w 0x27ca031c0e7000e 0x31340d681ab1756 0x16d447d85f717ca 0x21f424189b11a06)) (q (w 0x253c4b382cd0762 0xd2c6268a1880d7 0x1aa4349845f069a 0xb0c01081a906ba) (w 0x243403586f30eee 0xe241c8801b00c6 0xe409b89231186 0x24dc6c28009126a)))) (q (q (q (w 0x2374497800711de 0xf40ee401b854e 0x18c48683b90586 0xd341a582e3058a) (w 0x1a4c3848699148e 0x6c24387510e9a 0xe421d8923054e 0x23bc49b8d85126a)) (q (w 0x6e46e892f000e 0x6c45281e91ae1 0x24dc6c289190012 0x2374497800711de) (w 0x345200dc9350cd6 0x6a010c9cd0846 0x30fa00dc0090146 0x259c1d889b11a06))) (q (q (w 0x67c0d18bad129e 0x2e1201cc4d9054e 0x82445a827b07de 0x15ec2c5884900ce) (w 0x1dac170887d1a06 0x259c36d8a470f46 0x1be437d8955129e 0xe2401c82cb0de6)) (q (w 0xb2a01ec4d9054e 0x121c3a886990072 0x31c201cc4d9007a 0xb9c0cd8cc103e2) (w 0x1fcc25c834301f6 0x1d8c3ce832f0af6 0xf607386d50e52 0x162c42480671971))))) (q (q (q (q (w 0x27cc37c8a470f46 0x21f44d88d030bc2 0x25544a7896705c2 0xe1c1c48391007a) (w 0xa9c4e2891900c7 0xbf4452803909b2 0x1c47789350012 0x82035c8c31246)) (q (w 0x121c4a7803d028a 0xa9c4e2891900d6 0x229401c84d90cb2 0x237427a800905fa) (w 0x248c00388ef126a 0x177c379406b9186 0x1c648682a31aa6 0x246449784d900d6))) (q (q (w 0xbf445282a7138a 0x237400388ef0012 0x22035c01b1302 0xa9c4e2891900c6) (w 0x23bc49a803909b2 0x18e4618923000e 0x843f982f11981 0x291c3d1803d065e)) (q (w 0x1d443a6894f0dbe 0x24640048063090e 0x136432c82a7138a 0x24d446e84f50072) (w 0x230c491800711de 0x246449784d900e2 0x1c47782a7138a 0x6e00d898111ba)))) (q (q (q (w 0x182c1ac82490495 0x1eb40f782ef0682 0xbac6c289190c46 0x22943358123126e) (w 0x24477806b0036 0x23744978007126a 0xe624f80088037 0x754299401b8036)) (q (w 0x19d400d403d854e 0x192428b401b926a 0x10a035c4f500c7 0x17340b48161064e) (w 0x1eec300860f16e6 0x26c04e8ad11746 0x6ec1c18037105e 0x117c07640379b06))) (q (q (w 0x30343a486ab0ebe 0x6741b68089045a 0x1604284819311b2 0x6401b890d0ad2) (w 0x3f40a48cc10242 0x2409b89231186 0xe3c497843b0c92 0x237400388ef1232)) (q (w 0x246468078806f 0xde268803700e3 0x20614281e51739 0x20401982910085) (w 0x2c2040c17502aa 0x21630d89090c0e 0xa444ae897d0085 0x21406c803307ae)))))) (q (q (q (q (q (w 0x52409080810302 0x2426880a301fa 0x1c449b861b000e 0x24dc268803700e3) (w 0x6c00480a300d6 0xbbc3058bd8806f 0xdc30f80290246 0x1ac49b800709a2)) (q (w 0xa600d80090146 0x178c0a885af13e9 0x148466040378bca 0xdc05e87f30113) (w 0x12e425e80fd0292 0x1d8c1dc84ff00b6 0x1d344a78a470f46 0x230c48c838f073e))) (q (q (w 0x10ec24580091246 0x1c477892f11ba 0x253c5b08650806f 0x31643b2876312ae) (w 0x27453687ba8163 0x3304618816d01b2 0xd407240818102 0x29ac0a980d902f6)) (q (w 0x2040a4807908ce 0x3f430d80071b06 0x2c425c80358012 0x23bc46e892f006e) (w 0xa40358937000e 0xe400480a30036 0x1ce42c787fe8053 0x193c4a18bf5170a)))) (q (q (q (w 0x1d3c4ab8a470faa 0xe3c1cf87490e9a 0x136446e89231186 0xde318800711de) (w 0x85c10c80d91585 0x10f401b89190a32 0x12ec25e80890fe6 0x330449b88dd0972)) (q (w 0x3f40a48123114a 0xde004829d0cde 0x1ef44a7839f06bd 0x330400c80370ca2) (w 0x136446e88c30292 0x24dc318800711de 0x242eb866f01fa 0x5b419f894a806f))) (q (q (w 0x54c2338a6b08ee 0x1ac25c888280d7 0x1e404387f3087a 0x136446e80fd006e) (w 0x24dc318800711de 0x25d201bc0090cde 0x28c0148037075e 0x2ef2014c01b0012)) (q (w 0x23aa01bc9d312d6 0xe246658a870402 0x12f401b8b850b66 0x18c434b80b10916) (w 0x18f2040c43b09b2 0x5cc04f809b0166 0x60c04280d90086 0x3f46468145131e))))) (q (q (q (q (w 0x7f45e885268113 0x1a643d189f3033a 0x286424187510e9a 0x215c1bf847708b6) (w 0x12e407e808909a2 0x2464286892f0876 0xbf445282a7138a 0x1c47788dd0012)) (q (w 0x7f40ff80ca816b 0x1c2434c82e313e6 0x18bc32887c90f8a 0x2f630d82a70cd2) (w 0x171c064c5d90111 0x2d405884d1017a 0x271448c850d0876 0x24dc3ed890d054e))) (q (q (w 0x2417e88a50102 0x1c477892f11ba 0x19fa05ac8c31246 0xf445240cd8c92) (w 0x23bc48c804f071e 0x10a01ec009000e 0x184448480d9152a 0x2f2027c4770e2e)) (q (w 0x13c25c85d90b8e 0x5246608383037e 0x1f6c486850d01fa 0x10ec004803d125e) (w 0x237411480b5125e 0x229409183e2817b 0x2f600480b5017a 0xcc021824702e5)))) (q (q (q (w 0x60c4c7808501b2 0x7d2067c0fd0286 0x50c6368183010a 0x28cc1c38547185a) (w 0x18bc32887c313ae 0x171c29686690c16 0x237406784b90bb2 0x21602d861b125e)) (q (w 0x1c268803d017a 0x8a400480b511ba 0x330206bc01b0052 0x52442b8177013a) (w 0x2411480b5017a 0x2374042803c817b 0x8a400480b5000e 0xe3c397839e81cb))) (q (q (w 0x1772073c8ef11ba 0x214c39e87a31b3e 0x28643a4874d039e 0xdfc23b845b0906) (w 0xa9c3ed890d0e76 0x1e6400388ef1186 0x1eb419f809e81d3 0x246407488a50246)) (q (w 0x39442b84f101ce 0x2f402d83330dda 0x2c425c84bd01fa 0x248c46180d70916) (w 0x10ec00388ef0012 0x196405a892f11ba 0x2d600d80290452 0x24bc05a804100e9))))))) (q (q (q (q (q (q (w 0x126a03ac0290036 0x1bcc3b1864f07da 0x12f412d40b58f7a 0x121c20684b3154e) (w 0x2d44a781670406 0x18c434b834d0696 0x230c32380bd854e 0xa9c4e286530bae)) (q (w 0x237400482fd114a 0x197206bc00711de 0x1a5405e40e5800e 0x52409188a5017b) (w 0x24461893701fa 0x19bc00388ef11ba 0x39e06b80e50bae 0x3a61c78a81172d))) (q (q (w 0x56401981ef1232 0x94c3f98155087a 0x1bd417582bd039a 0x3f405e88a50246) (w 0x175c00488c3126e 0x35c07280e700b6 0x19bc46e800711de 0x6c01480750072)) (q (w 0xa603c81488037 0xd0c26780fd14d6 0x6c49a810d0012 0xf8a03ac0090146) (w 0x13440bf815300f2 0x27b467940bd8012 0x1aa06bc43b09fe 0x3f40a48079010e)))) (q (q (q (w 0x35a035c0090972 0x1ac46e8919017a 0x21e00388ef125e 0x8a432c84d100e1) (w 0x56c0bf407180ea 0x64258863d09d6 0x1ce42a18c5503d6 0xe1c1c4850d0a2a)) (q (w 0x161c1838481121a 0x18bc2f9857f0b02 0x255c4a786510caa 0x122c27f87650ec6) (w 0x8a4043861b00e2 0x248c461892f0876 0x28c03a806b11ba 0x23bc00d810d0012))) (q (q (w 0x20c3f94071800e 0x1dac27f843d058a 0x19443e487c70d32 0x19bc49b84d90c62) (w 0x23bc46e82a700e2 0x28c03a806b000e 0x1c600d810d0012 0x187c63684d113d5)) (q (w 0x23bc497822901ae 0x24640358009000e 0xa7401940838a7a 0x229417581e10106) (w 0x28c00d810d00e2 0xe403a88dd0012 0x15fc65a89e280e3 0xe0c34084110e32))))) (q (q (q (q (w 0x282017c019005e 0x165203ac59d0b3e 0x8cc39583f3055a 0xdac4a588b513c6) (w 0xbc03a893f0e2e 0x1fcc03680d1121a 0x36c08d81191186 0x52c0b988dd00e2)) (q (w 0x23bc00d80fd02de 0x1c26783430012 0x12d40cd4083926a 0xab43638208810f) (w 0x1dbc3b287090dbe 0x20c036827f0af6 0x46449188c30fe6 0x52c03888dd0236))) (q (q (w 0xbf445280fd02de 0xd0c00488ef0036 0x2f649a8007099e 0x3f405e8255010d) (w 0x6c08684f5099e 0x24bc00389350012 0x1f409c40bd926e 0x51c05e40e580e6)) (q (w 0x2f649a866b0012 0xa9c1c781d501c1 0x39e33a893481c3 0x2f6004849f017a) (w 0x250c06982ad0f9d 0xf445c289950d76 0x34c2c38bf281a7 0x122c036827f1996)))) (q (q (q (w 0x332a076c43b09b2 0x1af4069800500ce 0x4642bc8187097a 0x1626c843b0236) (w 0xf544ab84bd0ca1 0xdc07680050eca 0x136431880db0916 0x18d40c540058876)) (q (w 0x81c1048bb3039e 0x1c2436f869912ae 0x11fc68c87330e56 0x46c08c82a709ae) (w 0x3462076c27f00da 0x3de1c78c530e52 0x9b4417835302e5 0x1c044885706fe))) (q (q (w 0x426286800901fa 0x31642e380cb0ed1 0x143408484b90bb2 0x3b407b89190c36) (w 0x2e4036827f011e 0xbf445289231186 0x10ec27a86490012 0x24bc3ed890d11ba)) (q (w 0x321205cc00711de 0x299c292863d02b6 0x24429689f3033a 0x243448c854b0ba2) (w 0xa0a048c92f0fb6 0x17640de8099028e 0x1fcc18e80fd078a 0x24dc004810d0172)))))) (q (q (q (q (q (w 0x248c461892f000a 0xbf44528071026e 0x237405e80090036 0x2e5a04cc00711de) (w 0x10f4036838f18a6 0x1e643e7885a8173 0x11f41a386ed0e7a 0x340c24940f78712)) (q (w 0x259c11082690c9e 0x1cac394869912ae 0xa9c07b83b90e66 0x2c2c069411d8c62) (w 0x1be413c8273148e 0x1b408e8d531832 0x136405c843d0916 0xd3425988ea81a7))) (q (q (w 0x198c62a89db0346 0x230c20385c10e72 0x13642eb82a71246 0x2464318800711de) (w 0xe0c6b480f8823b 0x230c25e80d281f3 0x237449b85d71246 0x23bc00482fd114a)) (q (w 0x27bc2bc4121800e 0x23bc46e843d0242 0x48649b8631000e 0x1e64379896710b5) (w 0xe2407b86ed1aa6 0x55c0bd40f7854e 0x93c2138c85014a 0x434010811d01f2)))) (q (q (q (w 0x3dc00480fd09ea 0x248c2eb84d90c62 0x23bc46e89371186 0x152428688a5000e) (w 0x163c01d40f99232 0x291c3e48d030c9e 0x1be434c89670442 0x3e44868d530de6)) (q (w 0x229449188c301ee 0x23bc26c85d711ba 0xee49b8631000e 0x3842dc834b0169) (w 0x18c426c82a718a6 0xee06f803a816b 0x43425c84bb097a 0x24dc05a81210fe6))) (q (q (w 0xbf445288dd0bae 0x37e00388ef0012 0x259c4f98d030d8d 0x1f243de87090d32) (w 0x18c406f80e18ca2 0x248c461893709b2 0xbf4452811b0232 0x19bc00388ef0012)) (q (w 0x2f400d80710132 0x27cc681818a8133 0x26601c8098817b 0x3f40418a6b0579) (w 0x24d404c810d0686 0x20e25c80090036 0x1c2434c89670179 0x20c62c876f0ec6))))) (q (q (q (q (w 0x237449184d901b6 0x23bc00d811900e2 0x20e4978981000e 0xd04311840505dd) (w 0x24dc6c289190f5a 0x2374497800711de 0x229433584cf021a 0x26400d89350106)) (q (w 0x8141828bc28107 0xee439986df0d32 0x2f608d838f03aa 0x1b7c4eb85c90ba5) (w 0x5cc3d487a101b2 0x9b42bf882f0bca 0x3943f9808f04fe 0x215c1bf847708ce))) (q (q (w 0x246430d850d019e 0x3f40a4805b017a 0x13d408681370972 0x2432488dd0876) (w 0x23bc49787db121a 0xc7404840bd800e 0x5fc0c187f3014a 0xe3c06b84d101da)) (q (w 0x43449188c31232 0x1c477892f11ba 0x2965f6872a8123 0x1d94348830517d9) (w 0x52404284d118b2 0x43409b809101fa 0x2408d892f11ba 0x24dc05e800711de)))) (q (q (q (w 0x4dc49188c3000a 0x264038801b0012 0x1c477892f11ba 0xac19140058106) (w 0x3f40a48477008e 0x11e63686110972 0x24645ec84d101ad 0x11da042c92f11ba)) (q (w 0x4040a4802b1806 0xc1c04281f30c7a 0x182c30f8c6b015e 0x8a40238c6d0c22) (w 0x23bc0418005114a 0x6c0868009000e 0xec3f940058132 0xb6449188c301a6))) (q (q (w 0x12f425d85d7016a 0x24dc33a89350972 0x1c477810d11ba 0x24dc26c863101c2) (w 0x46c08c89231186 0x1c4778675126a 0x10f4074402b8cde 0x7340f787f31232)) (q (w 0x9dc1758033057a 0x3f40a4805b0dea 0x229449b84d90972 0x26446e80050056) (w 0x2400d810d00e2 0x1a9a01dc00711de 0x12bc3c982330636 0x12cc2dd87ad08ba))))))))) (q (q (q (q (q (q (q (w 0xbac0e68a811232 0xecc2bc8877086a 0x259c3b589431696 0xec32887bd0f8e) (w 0x24dc26c80e70c62 0x237408689231186 0x22942eb800711de 0x1c404c80050056)) (q (w 0xe4002866f0036 0x6e0e18c68800b 0x1a4c015c7a30696 0x7c40cd403b8e9a) (w 0x278c05980590fe6 0xffc1f9863d0f76 0x13040a3836b0062 0x116c1c3838908ee))) (q (q (w 0xec1018483090e 0x3f418f8a6b02e6 0xca449188c30972 0x36c21d84d9000a) (w 0x24bc6c289190146 0x2417e88a5126a 0x24dc00388ef11ba 0x1da4015896280b3)) (q (w 0x51402c402b89b2 0x14491802b0af6 0x36c21d800711de 0x22940518937125e) (w 0x16646e800905fa 0x16202dc64b041d 0x1fca02cc4f5019a 0x12e446180fb005e)))) (q (q (q (w 0x1824512402f921a 0x1d4036827f127e 0x3443f940718fe6 0x5cc46e80fb005e) (w 0x14194800901fa 0x2cc4d3402f8972 0x32140a3802113b6 0x8f43178717062a)) (q (w 0x243403a8071127e 0xa9c26c87f301a2 0x3f40b9831f021a 0x46c49a802f0c7a) (w 0x36c53580590232 0x28c25c8923125e 0x2294002832909ea 0x23bc46e800905fa))) (q (q (w 0x21a010c937000e 0x18f4010825500e6 0x12e407e8a6b005e 0x24bc27a80050652) (w 0x46c08c810d0146 0x2417e88a500b2 0x8649a800711de 0x28cc1b782dd0781)) (q (w 0x1a2c03389d9040a 0x70c37586e90316 0x259c4eb87a31a06 0x1d9c3b487090dbe) (w 0x13642bd876f0ec6 0x46c08c80db0876 0x16c2d9846e8107 0x84195832d0c96))))) (q (q (q (q (w 0x24bc21d80590106 0x237400289231186 0x28c00388ef126e 0x8600482fd114a) (w 0x33040d940598cea 0x13cc04f87bb013a 0x248c4618b85080e 0xed2042c173126e)) (q (w 0xb1c1c4842f0046 0x275c4ca80670346 0x1f440e782430d32 0x250c4ed81190fae) (w 0x12ec25e80850d2e 0x136449188c30972 0xcb41958631054e 0xca400480fd063e))) (q (q (w 0x23bc49b84f511ba 0x2c2c42d4023800e 0x1d8c3b3896713ae 0x1a54036843d0af2) (w 0x1e6c361818709b2 0x1a5c1a686eb0dd2 0x18c426c88dd1246 0x1a8442d4085926e)) (q (w 0x136421e80b90af2 0x1cc1328042810f 0x109c04387f3012e 0x1ba43cd868b0032) (w 0x13d449188c30dd6 0x23bc46e82fd114a 0x1c0c5634073926e 0x27c0d9409196ce)))) (q (q (q (w 0x554039840709e6 0x13d4535817302de 0x1a2c00c80fd063e 0x6646189230dd2) (w 0x2c74056816102f5 0x101c04387f30542 0x1bac3cd80190266 0x43408c811b0122)) (q (w 0xcac1968023010a 0x175c02c89350c62 0x28c17e88a50042 0xca400481371246) (w 0x23bc49b88dd000a 0x1c5c5ab4019800e 0x860b980bf0062 0x3f45358cc10051))) (q (q (w 0x133c07e80210012 0x6400283290012 0x23bc4978d851232 0x38c46e8937000e) (w 0xca414e83588043 0x860108019000a 0xdac1f989e30fe5 0x330423b84c1057a)) (q (w 0x121c017845b0712 0x26c420b82030906 0x10ec00c84d90076 0x29ac07e893501b6) (w 0x8400488c31246 0x237400283290972 0xa649b800711de 0x17fc18a89ab0a8d)))))) (q (q (q (q (q (w 0x1d4038893f047a 0x9fc068890d0a1a 0x1fcc045804b0092 0x46c15e8149005e) (w 0x5cc014810d0232 0x248c25c80fd14d6 0x6426c80050652 0x246401080db0012)) (q (w 0x24dc00388ef1b0a 0xaa014c93511ba 0x230c014857b0106 0x1c47780051246) (w 0x8449b80db0876 0x13d449780cd11ba 0x3f413b83588053 0x21c03087f28057))) (q (q (w 0x1e6c0158133080e 0xcb401180910dd6 0x19d449a86310656 0x2449180290bae) (w 0x24dc46e80050652 0x8400c800711de 0x22c0a7853a8047 0x524604809b012e)) (q (w 0x84a014c1730f5a 0x11dc1ac86111526 0x1f3407d809b0062 0x12e407e81730052) (w 0x6400283290012 0x246401188a50042 0x237449b892f1b0a 0xa600388ef126a)))) (q (q (q (w 0x1e8c63b84c70035 0x15ec3b1876912ce 0x136400289230052 0x23bc49780210876) (w 0x33446e8937000e 0xa7c0ac401b89ea 0x48c17583590542 0x6401188a50036)) (q (w 0x6600283290012 0x6e00c86591301 0xca425c8a4b00d5 0x8600480a3000a) (w 0x263c33483bd0815 0x246409980348047 0x253c1d58007073e 0x13442788c590ec6))) (q (q (w 0xaec03c80210046 0x10c0aa8a951b2a 0xf5c142829100fe 0x6446e832906b2) (w 0x24bc00480a3000a 0x8e25c80888043 0x1c1460d81cf05c5 0x1b413f80cb1542)) (q (w 0x5042708cc08053 0x18bc01487f3063a 0x171c334852d06ae 0x237446180890192) (w 0x186c17e88a5125e 0x323407d841e8057 0xf4011802a805f 0x10ec002801b0656))))) (q (q (q (q (w 0xa9c01088dd125e 0x6400482fd114a 0x23bc26b84d309a2 0x88c104402b800e) (w 0x346439986df040e 0x4ca018c06d04fe 0xc43f9802f063a 0xac086811908fe)) (q (w 0x2374194892309a2 0x1400d800711de 0xbf44528021125e 0x2432015c0190012) (w 0x1fcc04780d10212 0x12e401188570802 0x237419484f5000e 0x1400d86490032))) (q (q (w 0xbf44528021125e 0xc241d840238012 0x31643b787630e12 0x248c34a89190046) (w 0xcb400c865911ba 0x23bc49780050036 0x229415380070042 0xbe015800905fa)) (q (w 0x2464629879d0025 0xcb419588c30046 0x1c47780050036 0x24bc46e80210876) (w 0xac00482fd114a 0x81c0e7818a8027 0x8e036827f0412 0xf1401ac5d90801)))) (q (q (q (w 0x1b7c01187f3063a 0x4c62c876f0e12 0xac017810d0232 0xcac00c83291246) (w 0x1c47780050036 0x229449788dd0042 0x84a009c00905fa 0x278c12b836b14fe)) (q (w 0x230c25e864b132a 0x14343f9892f1246 0x91c4a5804e8057 0x2c64014402f82e6) (w 0x3f401781330b8e 0x344486850d0056 0xcb419588c30fe6 0x135c269892f0876))) (q (q (w 0xa9c009832906b2 0x1400d803d0c36 0x237400388ef0012 0xa600c84d10042) (w 0x13406080f104d5 0xd640b1815d131e 0x46423f8030805f 0x24bc46e89230052)) (q (w 0x23bc01787f30042 0x6c00984d1000e 0xa600480050652 0x60c05b860b060d) (w 0x187c09182eb18da 0x13440178029114a 0x2400280190652 0x12ec01540298026))))))) (q (q (q (q (q (q (w 0x253c4d880228057 0x1dbc3b187090dbe 0x17943968b0a8047 0x8c62c864b0056) (w 0x34405c890d1232 0xcac49187f300da 0x23bc002801b065a 0x2374010843b000e)) (q (w 0x6e1388029125e 0xbc42b84f10069 0x6419483590036 0x6e0098009000a) (w 0xc1c07e85d908ed 0x2764305861106d6 0x10ec091804718da 0x1b430f88dd125e))) (q (q (w 0x714647402391ba 0x1f42368471173e 0x1f3407881f701f6 0x47c15b847300a6) (w 0x29442f382950c86 0x187c0cb80230fe6 0x4c014801b114a 0x1400c83290042)) (q (w 0xe400c866f0012 0x146158008800b 0x260f382ea800b 0x304c48d8d851271) (w 0x4e00088f11262 0x42b081171139 0x1fa46c287e48033 0x1f9c3f887ed0fee)))) (q (q (q (w 0x8625088188037 0x16b44b38d8b12c1 0x4339891a8047 0x4446c289708053) (w 0xac33988de8057 0x1c002802912f6 0x24c2014c005093a 0xa600280290ce6)) (q (w 0x4a2015c4450015 0x136c27c823505e6 0x10ec14685ad09aa 0x2ea017c6310b72) (w 0xa34017810b0976 0xbe31885b90876 0x6bc0a8832b0149 0x1b2c38d85891836))) (q (q (w 0x2ce459d838b16be 0x96426a84db09f2 0x18c42dc843b051a 0xe2c1dc403181d6) (w 0x1f4425d813d13ae 0xbc0188c490216 0x22bc30b843b051a 0x4473802911d2)) (q (w 0xbe00388cf000a 0x33f429481bb024d 0x11c45af89df0afe 0xc632484b9099a) (w 0x6ec1c18027196d 0x243b84027820e 0x1bd40188027024e 0x192412c88e507d2))))) (q (q (q (q (w 0x43c47488af0052 0x1c002800111ce 0xbc44b86170876 0x12740028007119e) (w 0x26002800711c6 0x106c212815f0059 0xb8c0e6826f0b9e 0x122c05884bd007e)) (q (w 0xf5c01983290156 0x45c0c287ed0536 0x244c45d8659054e 0x321a013c43b09b2) (w 0xb637a842703ce 0xa6c29083cd09c1 0xbc0c2801a805f 0x2274018c6f5005a))) (q (q (w 0x23dc46a830d004e 0x19640028001000e 0x31e2013c0290012 0x45c496801d0406) (w 0x7626c884b054e 0xb637a802f0059 0x6143f2801d112a 0x255c3a5876b07da)) (q (w 0x1f443ea86b50d32 0xc3446b87d70f9e 0x18c426c8d851046 0x289c4fa401d8b5a) (w 0x18c440885dd02a2 0x137c26e838f0b5a 0x1e7439487bd0e16 0xce6058650805f)))) (q (q (q (w 0x1ef4017843700ba 0x13741c786310046 0xba01ac70b09be 0xb4118801b087e) (w 0x234418680351132 0x9c00e88b311f2 0x19640028001000e 0x1424e80290012)) (q (w 0xa6c3148210803b 0x433681c90036 0x14cc0e68185061a 0x238200dc117071e) (w 0xa9c00d80278cda 0x1400e846b000e 0xc445440098012 0xc3400080070cda))) (q (q (w 0x1274004801d000a 0x1400e8195000a 0xf5c34c83768013 0x24cc022892d0ea2) (w 0x1fc4016866d1146 0x448b830d030a 0xa454d891f117e 0x23b40028001122e)) (q (w 0x127400488fd000e 0x275c51a4009800a 0xa2c0f687c30716 0x135426d89950656) (w 0xa3403781d109f2 0x6e21d8631006e 0x23cc00d850b0215 0x23a445780290cda)))))) (q (q (q (q (w 0x10ec002800111ce 0x1424e8007119e 0x7626c846a8037 0x22ec00c80811139) (w 0xd2200cc0011226 0x4fc0d186af0c2a 0x2eba016cd790416 0x43423e884d054a)) (q (w 0xf441a38d79005a 0x7a016c39100de 0x1ca434c894f12ce 0x640168a350e66) (w 0x244c45d87db0916 0x10ec31889e90002 0x15c1b08a348033 0x1b7c34c89d70f46))) (q (q (w 0x1d943b187670ed2 0x16c2bd89d90ede 0xdc4f480190656 0x244c45d86311996) (w 0x11ac037843b0002 0x401488d5003a 0x4543434019800a 0x193463f87750582)) (q (w 0x13e414586e51836 0x19b4465401d89a6 0x12f417b401d803a 0x2ef400e858d18b2) (w 0x1e9c3b484611b1e 0x1a644ab894f018a 0x1cac3948731148e 0x1bc51a81d10e66)))) (q (q (q (w 0x761c78d850876 0x7e00e84d9004d 0xaac3dc83950319 0x361c25d84fd0c5a) (w 0x274c32786511096 0x1a644ab874b0f46 0x1f5c3e787d10fa6 0x235c01386311892)) (q (w 0x9e00f801d1156 0x954176812d03ed 0x58c1ac822b056e 0xb6000861905fe) (w 0x11743c483ed0601 0x1ef43b185f30bee 0x297460e8a190e0a 0x2254153811703aa))) (q (q (w 0xe540c287e5005a 0x7c00e88ab11ae 0x9c196832b0652 0x61401687e4803f) (w 0xca400f8d11112a 0x1400c801d004e 0x1274004801b0052 0xca40194019800a)) (q (w 0x1ef4394802d079e 0x137426f823101fe 0x23e445986590c62 0xbfc468800111ee) (w 0x359444c806f0206 0x6e00088f711a2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,15369773261),(2,2031669),(3,1761333),(4,1080987059428327449),(5,14631420108),(6,136901613223976),(7,17113186344),(8,1139547059529515160),(9,76776087826070365180756065),(10,12349374516),(11,16644972640),(12,8855446023826032730137),(13,338961118836883222102497809803610423631897),(16,139654687866904),(17,1022576860456691853358942175287),(20,16107143221),(21,981899631423725713),(22,9187559515984300744745),(32,16644874441),(33,12483674284),(40,16175112393),(42,9150670538580851171353),(47,136902620020760),(49,1117024664016642173),(50,1548340),(52,16710811720),(61,110510113611816),(70,140204377301124),(73,16711622708),(83,8781474434586323853447),(84,72543592894139377095082119),(92,255044968012293730547548889105),(97,1080982120350908468),(99,2576145825246059492003441606467592),(106,16711123056),(108,1548462),(110,16711139352),(119,8412152194057900466201),(121,1253428),(122,10000425012),(130,10000310324),(136,136903559970902),(137,136903559872598),(152,12483698833),(153,1810638),(154,4340950693250418919928809309479054),(174,122057670140046),(177,103366576767121),(178,16643440692),(190,13134644785966536564809),(200,1031422182813761588),(202,16711139424),(216,95118829191208),(217,122057334636676),(219,90718635196456),(220,125905154768936),(222,112712559526033),(224,125905155432500),(227,1026915284114505769),(228,17047003262),(239,103365100068916),(241,96218475716648),(264,8560118009300832780328),(268,8560118009300698333224),(270,16710893592),(275,74357129229057803783651460),(285,16711024712),(290,8892235968219316289576),(322,11879702568),(331,314470925933356871582451310609),(332,1085481871016599694),(334,16174686248),(343,136353871487108),(344,12282388532),(345,12550823988),(346,12013690932),(356,262469585527588075255755751428),(358,15237582622516214161430),(359,16980049972),(360,846777896961998900),(361,828760198978109492),(362,846774597487591476),(363,846777896022474804),(365,124826092322162295106363431),(367,623991299749632836744430034969),(371,990895281846403185),(372,125909048418501),(378,8855468600655961276550),(380,136901614297140),(385,12415565864),(391,14362132566),(398,140201625305233),(399,14698381460),(412,1117010368755073121),(414,16980090932),(444,16980074548),(462,1148539960636350516),(493,1121499673590530100),(495,38388006954235494054682697),(498,828752501322965044),(504,15033171992),(507,990895284060987444),(510,14429610036),(521,139100503048244),(524,8412706204991721275444),(528,136901479686196),(531,9798992004),(545,1117025213370474697),(551,118211392749713),(564,16980336855),(578,1121499673254854708),(580,16711450676),(593,16980582452),(598,120956615032884),(607,1031425481684066356),(613,136901479923764),(626,132506789388328),(640,1220660),(648,103366442246196),(677,9150666052579047833641),(680,1062975421308510260),(684,1044961019980455988),(688,16710942744),(702,136905304817776),(731,4685936919365754150934),(734,139102650925108),(737,1134989028707237940),(756,16107044936),(757,9187559474197087117399),(782,14362001432),(890,1499283),(895,1499188),(900,3547447),(901,4685981958111276752969),(926,1878068121400131634),(942,1135007721545826428),(956,3416421),(1037,31133566520765789206003734),(1047,138554573168781),(1048,314470925933356879279032705049),(1086,1540300897656692758),(1091,1031445275376517253),(1096,1491011),(1104,936845491127328910),(1174,103367843486942513972305945),(1191,3383639),(1200,14093884498193834369086),(1203,3383679),(1207,138555176222816),(1212,589848),(1216,1032316),(1217,31133049917346786107006998),(1218,1148519072331612310),(1233,3383655),(1265,4169450589554852831249),(1277,136899399237656),(1294,136901412061238),(1308,8449626720234194182292),(1315,3481929),(1329,139654687866952),(1331,1044961022799282309),(1333,14765490323),(1344,15237474527328594370598),(1351,1071953480082833553),(1357,8855401035659521876039),(1374,1612349146651205670),(1385,17046904958),(1390,136354408882380),(1395,936859235224002693),(1396,132504641216647),(1403,14020097521898996146236),(1409,936845489248256133),(1410,12101424440460527869977),(1422,1085481321462112396),(1431,12101519016052702519301),(1474,2576128490155799620174094440783916),(1485,1603340847884836900),(1498,16710811672),(1521,136905304703000),(1545,138555176222792),(1564,1107986675685277735),(1566,12101424440460393652249),(1568,628943060570866151695617171481),(1577,124825391327875845084078121),(1578,14647106643980540108804),(1584,9408965512754148131023),(1602,125908712800453),(1637,4685981949314176983048),(1653,1603372184301789285),(1672,3800421130838347161625),(1673,136902620217416),(1687,1117015866313211991),(1693,136901412257846),(1714,3800421132487614603289),(1729,2089179),(1730,4685981958111478079561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x234400d870b0329 0x238c24e800111ee 0x1401480070032 0x1ca458240198012) (w 0x7345818a81085a 0x2ac0538a8f084e 0x1fc401680d906aa 0x1bd41ef85ab030a)) (q (w 0x245c68888a30bd6 0x2a6c46d857d0002 0x1400089170052 0x23f424e800711da) (w 0x2600280090032 0x44068d8513f5 0x1c1f8861d12f2 0x2f8c00480050942))) (q (q (w 0x1424c80050012 0x23da002c0050cf2 0x113401540078932 0x221c17482268013) (w 0x109a00cc463190a 0x6e1508ae915ce 0x2b9c21380770151 0x6a00ec0090262)) (q (w 0x6f4005401b88a6 0x14079400b863e 0x261425f875c803f 0x109a013c0050562) (w 0x86402485c307ca 0x139414e85590422 0xa600283030372 0xbd4005812f089d)))) (q (q (q (w 0x14267850107fa 0x104c08280c28057 0xbe2488934805b 0x140178303059d) (w 0xb6002802c8063 0x246414b802b0fe5 0x23fc02088dd067a 0xb4452892f0cee)) (q (w 0x1401780310cea 0xff423480188057 0x188426785010b7a 0x2604002802f0056) (w 0x10400840198922 0x4600c801f126a 0x64014866d0025 0x42014c01112de))) (q (q (w 0xbe4013402b9826 0x64088802b05be 0x44000801f102e 0xaa013c0050052) (w 0x24e433c89311b0a 0x44b7891b004e 0x6600c80110222 0x9e4068d8512f1)) (q (w 0x42014c8310bd1 0x2052008c0190ce6 0x194005401981e6 0x1400c400b800a) (w 0x5741ce81348033 0x2427880ad063a 0x142808d830016 0xad407a82d28013))))) (q (q (q (q (w 0x1418180148057 0xae002802a802b 0xb600281b90029 0x25c21585cb0085) (w 0x111c05681550752 0x12b4173817309ce 0x140403284c90016 0xabc0d9402f800a)) (q (w 0x2b422482991606 0xa840de800b15ba 0x23fc28081850fe6 0x640028065091a) (w 0x299c30782d48017 0x18c49b808d0382 0xb4008852b0a96 0x2c020848d0a02))) (q (q (w 0x42018c00500ca 0x2e246800b00c6 0xb54099860b18c1 0x23427781c1110e) (w 0x2464310800b126e 0x1428080650062 0x4dc19c400b91de 0x10400c800b08f2)) (q (w 0x2e1200bc0170063 0x1c244a782e110fa 0x278c39987290b0e 0x28e4152836b187a) (w 0x28421f82330322 0x2244665802f0fe6 0x45c037892305b2 0x5cc4178551125e)))) (q (q (q (w 0x140400184c900ca 0x192400b803111fe 0x359448c850d0022 0x237401680190016) (w 0x24da001c0050082 0xc447f80030ce2 0x156402484268007 0x139414e82190422)) (q (w 0x2e00281b90056 0xe002800302c9 0x12440014011976a 0xae33c8002802f) (w 0x31c138806506b1 0xbe00288cf00de 0x23cc018c66d0005 0x126424e88e3005e))) (q (q (w 0x225c47388ed0126 0x44015802d002e 0x4600280030002 0x2a00bc38f1305) (w 0x2e0028003001a 0x19c1028025076d 0x61a006c7290daa 0x314c0068c550d7e)) (q (w 0x7541c784d90172 0x17c005801701ba 0x1584008889100a2 0xc4010400b8006) (w 0x2c5f189791b0a 0x2e00180110ac2 0x3102006c49d0005 0x3594014800d0062)))))) (q (q (q (q (q (w 0x4400580030002 0x58a00bc02d0056 0x140403284850566 0x404981850fda) (w 0xc0058017000a 0x5e10e80028017 0xc6b2800d1a25 0x2c0168011002e)) (q (w 0xc000800b000e 0x361401888a8800f 0xac451800d112a 0x1c000889d0022) (w 0xc0038d3b0006 0x1bd42108426800f 0x1c17c82b1097e 0xde2001c0050006))) (q (q (w 0x141684007800a 0x3600280928017 0xb5a008c00505a9 0x142804017800a) (w 0x9600282b08043 0xcf2014c0050565 0x141ed402b800a 0xbe0028418805b)) (q (w 0x132a018c00501dd 0x142514033800a 0xde0028510806b 0x77a01cc0050911) (w 0x1437f403b800a 0xfe00282f8807b 0xc0a020c00500c9 0x140db4045800a)))) (q (q (q (w 0x12600281b0808f 0xfda007c005001d 0x1040054005800a 0xca40ce802c8017) (w 0x12e0208358805b 0x1360148043050a 0x5a027c0450489 0x13a00bc427008e)) (q (w 0x12a023c07b03c6 0x12e022867f053a 0x2a00bc037002d 0x123c017400b8042) (w 0xc0208463099e 0xa40238042806f 0x10400580170092 0x560228021002a))) (q (q (w 0x23fc01886590095 0x5e001801f102a 0x5e00b803711dd 0x44c00b40378922) (w 0x33ac01c4043806e 0x17743cf8779008f 0x16b42c080690876 0xc3c47288e30086)) (q (w 0xc00b80370222 0x24bc00a84a4802f 0x5600b801f08f2 0xde0208a6b00a9) (w 0xec4508095038d 0xa8400d80ad163a 0xdc09981850fe6 0x84020831f0886))))) (q (q (q (q (w 0x6449784a50006 0x5400b801f08f2 0x6e33c8be2802b 0xb2201bc0d50029) (w 0x291c39e817d165e 0x1d243a682a50ef2 0x24b42db81db0016 0x245c54d85091036)) (q (w 0x136423c891f1216 0xb644488117075e 0x433c80030c62 0xdc00d823b001a) (w 0x228a00dc017002a 0x5400d8679007a 0x42508026802b 0x11e432c80128037))) (q (q (w 0x72009c6730bae 0x133c0038a6b063e 0x1fcc01585d70042 0x5449a84a5030a) (w 0x5c00f881508f2 0x1e00a80170026 0x5400385d700c5 0x2c024804c800f)) (q (w 0x58a009c00d0072 0x1fb4020800b0052 0x40098831030a 0x2872006c00d0036) (w 0x401e889d1b0a 0x5400b8007001a 0x23fc01a8900800f 0x1c47f400d800e)))) (q (q (q (w 0x4e00388fd0cf2 0x2af44b0847b05b5 0x268c4b38023059a 0x16b4284800d0c62) (w 0x23d447f800111ee 0x1c1f881170026 0x11a00ac003002e 0x342c080150eee)) (q (w 0x23d447f800111ee 0x560018013000e 0x16b44d18c391579 0x4c47a800111ee) (w 0x226430c803f004a 0xc00388ff002a 0x2bdc0168b9a802f 0x226400b87bd0eee))) (q (q (w 0x23fc00088f7002a 0x23d400680130b02 0xba003c003000e 0x9340e3400d8c22) (w 0x840b980050022 0x132401786110006 0x160018041092e 0x104264800d0015)) (q (w 0x11400384970006 0x24dc003c007000a 0x72401c400b801e 0x2e00780070016) (w 0x360038ad31031 0xc0058d650061 0x1c48188a9123a 0xc01888fe801f))))))) (q (q (w 0x11e400440038016 0x1fcc09b88dd126e 0x23fc0038019030a 0x2601e80190006) (w 0x6409b8d2f0005 0x2c0028009075e 0x298a002c4990007 0xc000800d001e)) (q (w 0xc0e48033000e 0x19b40014001800e 0xc00280008007 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h64 h78 h79 h95 h96 h106 h108 h122 h128 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨Z180,Z4041,Z180,Z180⟩,(R Z1203 u32 32),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨⟨(R u106 Z500 106),Z4139,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1429,(R u128 Z2464 128),Z3574⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u106 Z1756 106),Z2764,Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1053 21),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1228 96),(R u108 (R u106 Z2265 106) 108),Z3384⟩,⟨⟨(R u79 Z543 79),Z4155,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1482 85),(R Z2588 u122 122),Z3644⟩,⟨Z896,Z1799,Z2798,Z3828⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z2031,(R u121 Z3143 121)⟩,⟨⟨Z382,Z4096,Z382,Z382⟩,Z1305,(R (R Z2354 u14 14) u42 42),Z3472⟩,⟨Z599,(R u96 Z1541 96),Z2643,Z3677⟩,⟨Z929,(R u108 Z1858 108),Z2838,Z3875⟩⟩,⟨⟨⟨Z150,Z4021,Z150,Z150⟩,(R u21 Z1142 21),(R u57 Z2083 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1364 u28 28) u59 59),(R Z2406 u15 15),Z3517⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1678 1) 37),Z2686,Z3756⟩,⟨Z967,(R u101 Z1898 101),(R Z2883 u64 64),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z186,Z4046,Z186,Z186⟩,Z1215,(R u108 Z2205 108),Z3322⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4143,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,Z1435,(R u57 Z2490 57),Z3579⟩,⟨(R (R u16 (R (R Z801 u14 14) u15 15) 16) u32 32),Z1770,Z2768,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R u128 (R u108 Z3095 108) 128)⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3412⟩,⟨⟨(R u79 Z551 79),Z4159,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1500,(R Z2593 u122 122),Z3652⟩,⟨Z901,Z1810,Z2804,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2047,Z3158⟩,⟨⟨(R Z403 u80 80),Z4100,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1313 u58 58),(R u106 (R u78 Z2368 78) 106),Z3491⟩,⟨(R Z612 u80 80),(R u78 Z1546 78),Z2674,Z3718⟩,⟨Z933,(R u37 Z1873 37),Z2850,Z3879⟩⟩,⟨⟨⟨Z158,Z4026,Z158,Z158⟩,(R u85 Z1167 85),(R u121 Z2102 121),(R Z3263 u95 95)⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,Z1381,(R u79 Z2421 79),Z3524⟩,⟨(R u78 Z717 78),(R u101 (R u65 Z1704 65) 101),Z2694,Z3761⟩,⟨Z971,(R u37 Z1906 37),(R u128 Z2893 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨Z247,Z4051,Z247,Z247⟩,(R u96 Z1219 96),(R u108 (R u106 Z2252 106) 108),Z3331⟩,⟨⟨Z516,Z4147,Z516,Z516⟩,Z1444,(R (R Z2562 u52 52) u58 58),Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,Z2776,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2017,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z343 79),Z4084,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3436⟩,⟨⟨(R u79 Z557 79),Z4163,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1524 u14 14) u32 32),(R (R Z2616 u52 52) u59 59),Z3658⟩,⟨Z920,Z1822,Z2813,Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2053,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1337 u122 122),Z2382,Z3505⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1577 u15 15) u32 32),Z2678,Z3724⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),Z2855,Z3883⟩⟩,⟨⟨⟨Z164,(R Z4031 u60 60),Z164,Z164⟩,Z1182,(R u108 (R u106 Z2154 106) 108),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u78 Z486 78),Z4131,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1391,(R u79 Z2428 79),Z3546⟩,⟨(R (R u78 Z721 78) u80 80),Z1728,(R u37 (R u21 Z2716 21) 37),Z3765⟩,⟨Z981,(R u37 Z1911 37),(R u57 Z2923 57),Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,Z1041,(R u101 Z1986 101),(R u121 Z3029 121)⟩,⟨⟨(R u78 Z288 78),Z4056,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1224,(R u108 (R u106 Z2261 106) 108),Z3339⟩,⟨⟨Z528,(R Z4151 u60 60),Z528,Z528⟩,(R u21 Z1456 21),Z2574,Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),Z1788,Z2791,Z3824⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u21 Z1079 21),Z2025,(R u57 Z3118 57)⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,(R u121 Z1277 121),Z2329,Z3447⟩,⟨⟨(R u16 Z566 16),Z4167,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u78 Z1536 78),Z2636,Z3665⟩,⟨Z924,(R (R Z1843 u44 44) u52 52),Z2824,Z3866⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R u21 Z1130 21),Z2063,Z3211⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,Z2388,Z3510⟩,⟨(R u79 Z656 79),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2682,Z3745⟩,⟨Z954,(R u101 Z1892 101),Z2863,Z3895⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,Z1194,Z2170,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u106 Z495 106),Z4135,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1424,(R u16 Z2439 16),Z3568⟩,⟨(R u79 Z768 79),(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨Z988,(R u101 Z1934 101),(R u57 Z2927 57),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3926,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨Z181,Z4042,Z181,Z181⟩,(R Z1206 u32 32),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨(R u106 Z501 106),Z4140,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 Z1431 96),(R u128 (R u108 Z2467 108) 128),Z3575⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u106 Z1758 106),Z2765,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u121 Z3040 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4061,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1231,(R u108 Z2269 108),Z3397⟩,⟨⟨(R u79 Z544 79),(R Z4156 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u85 Z1490 85),(R Z2589 u122 122),Z3645⟩,⟨Z897,Z1801,Z2800,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1102,Z2043,(R u121 Z3144 121)⟩,⟨⟨Z391,(R Z4097 u60 60),Z391,Z391⟩,(R (R Z1310 u28 28) u58 58),(R u106 (R u78 Z2362 78) 106),Z3473⟩,⟨(R u108 Z600 108),(R u96 (R u78 Z1542 78) 96),Z2644,Z3680⟩,⟨Z930,(R u108 Z1859 108),Z2839,Z3876⟩⟩,⟨⟨⟨Z155,Z4022,Z155,Z155⟩,(R u21 Z1144 21),(R u121 (R u106 Z2093 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1365 u28 28) u59 59),(R Z2408 u15 15),Z3519⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1692 65) 101),Z2688,Z3758⟩,⟨Z968,(R u101 Z1901 101),(R (R Z2884 u52 52) u64 64),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨Z190,(R Z4047 u60 60),Z190,Z190⟩,(R u96 Z1216 96),Z2222,Z3325⟩,⟨⟨(R u106 Z505 106),Z4144,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u96 Z1437 96),Z2511,Z3591⟩,⟨Z830,Z1771,Z2769,Z3791⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z2009,(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨(R u79 Z334 79),Z4079,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3415⟩,⟨⟨Z554,Z4160,Z554,Z554⟩,Z1507,Z2594,Z3653⟩,⟨Z902,Z1811,Z2806,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2049,Z3178⟩,⟨⟨(R Z404 u80 80),Z4101,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1314 u28 28) u58 58),(R u106 Z2372 106),Z3495⟩,⟨Z618,Z1566,Z2675,Z3719⟩,⟨Z934,(R u37 Z1875 37),Z2851,Z3880⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,(R Z1388 u95 95),(R u79 Z2424 79),Z3525⟩,⟨(R (R u78 Z718 78) u80 80),Z1712,Z2698,Z3762⟩,⟨Z972,(R u37 Z1907 37),(R u128 Z2894 128),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u37 Z1974 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z259,Z4052,Z259,Z259⟩,Z1220,(R u108 (R u106 Z2253 106) 108),Z3333⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,Z1447,(R (R Z2563 u52 52) u58 58),Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),Z1775,Z2777,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2019,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z344 79),Z4085,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3437⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,(R u96 Z1527 96),(R (R Z2618 u52 52) u59 59),Z3660⟩,⟨Z921,(R (R Z1839 u44 44) u52 52),Z2814,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2056,(R Z3183 u58 58)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1338 u122 122),Z2383,Z3506⟩,⟨(R u79 (R u78 Z645 78) 79),(R u128 (R u96 Z1645 96) 128),Z2679,Z3733⟩,⟨Z944,(R u101 Z1889 101),Z2856,Z3884⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,Z1188,(R u108 (R u106 Z2156 106) 108),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,(R Z1392 u95 95),Z2429,Z3563⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1734 u42 42),(R u37 (R u21 Z2719 21) 37),Z3769⟩,⟨Z982,(R u37 Z1913 37),(R u57 Z2924 57),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R u121 Z3036 121)⟩,⟨⟨(R u78 Z290 78),Z4057,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u96 Z1225 96),(R u108 (R u106 Z2262 106) 108),Z3341⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,(R u21 Z1461 21),Z2577,Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),Z1791,Z2792,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z2028,(R u57 Z3124 57)⟩,⟨⟨Z359,Z4089,Z359,Z359⟩,(R u121 Z1280 121),Z2332,Z3449⟩,⟨(R u16 Z570 16),(R u96 (R u78 Z1538 78) 96),Z2639,Z3666⟩,⟨Z925,(R (R Z1844 u44 44) u52 52),Z2829,Z3868⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u21 Z1131 21),Z2064,Z3231⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1352,Z2390,Z3512⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1666 1) 37),Z2683,Z3746⟩,⟨Z956,(R u101 Z1894 101),Z2875,Z3899⟩⟩,⟨⟨⟨Z177,Z4037,Z177,Z177⟩,Z1195,Z2181,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u78 Z496 78),Z4136,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u96 Z1425 96),(R u16 Z2444 16),Z3569⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),Z3778⟩,⟨Z989,(R u101 Z1935 101),(R u57 Z2928 57),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1013 u28 28) u52 52),Z1957,(R u121 Z2938 121)⟩,⟨⟨Z183,Z4043,Z183,Z183⟩,(R u96 Z1213 96),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨(R u78 Z502 78),Z4141,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u96 Z1432 96),(R u128 (R u108 Z2478 108) 128),Z3577⟩,⟨(R u16 Z795 16),Z1761,Z2766,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨⟨(R u79 Z331 79),(R Z4062 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1235,(R u108 Z2274 108),Z3401⟩,⟨⟨Z546,(R Z4157 u60 60),Z546,Z546⟩,(R u85 Z1493 85),(R Z2591 u122 122),Z3649⟩,⟨Z898,Z1808,Z2802,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),Z2044,(R u121 Z3150 121)⟩,⟨⟨(R Z400 u80 80),(R Z4098 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2365 78),Z3475⟩,⟨(R u108 Z601 108),(R u78 Z1543 78),Z2645,Z3684⟩,⟨Z931,(R u108 Z1861 108),Z2842,Z3877⟩⟩,⟨⟨⟨Z156,Z4024,Z156,Z156⟩,(R u85 Z1156 85),(R u121 (R u106 Z2096 106) 121),(R u128 Z3240 128)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R (R Z1366 u28 28) u59 59),(R u79 Z2412 79),Z3521⟩,⟨(R u78 Z714 78),(R u101 (R u65 Z1698 65) 101),Z2689,Z3759⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R (R Z2885 u52 52) u64 64),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1030,(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨Z192,Z4048,Z192,Z192⟩,(R u96 Z1217 96),(R u108 (R u106 Z2250 106) 108),Z3327⟩,⟨⟨Z512,(R Z4145 u60 60),Z512,Z512⟩,(R u96 Z1438 96),(R u121 Z2516 121),Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),Z1772,Z2770,Z3792⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),Z2011,(R u108 Z3098 108)⟩,⟨⟨(R u79 Z335 79),Z4080,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3432⟩,⟨⟨(R u79 Z555 79),Z4161,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1518,Z2613,Z3654⟩,⟨Z903,Z1813,Z2811,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),Z2050,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4102,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1331,(R u106 (R u78 Z2373 78) 106),Z3500⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1571,Z2676,Z3721⟩,⟨Z936,(R u37 Z1876 37),Z2852,Z3881⟩⟩,⟨⟨⟨Z160,Z4028,Z160,Z160⟩,(R u85 Z1171 85),(R u108 (R u106 Z2144 106) 108),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4129,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R Z1389 u95 95),(R u79 Z2426 79),Z3531⟩,⟨(R (R u78 Z719 78) u80 80),Z1724,Z2699,Z3763⟩,⟨Z979,(R u37 Z1908 37),(R u128 Z2902 128),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3937 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1983,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z284 78),Z4053,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u96 Z1222 96),(R u108 Z2255 108),Z3335⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,(R u21 Z1449 21),(R (R Z2565 u52 52) u58 58),Z3611⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2778,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),Z2022,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z346 79),Z4086,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3439⟩,⟨⟨Z562,(R Z4165 u60 60),Z562,Z562⟩,(R u96 (R u78 Z1529 78) 96),(R (R Z2619 u52 52) u59 59),Z3661⟩,⟨Z922,(R Z1840 u44 44),Z2815,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z2058,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z429,Z4107,Z429,Z429⟩,(R Z1339 u122 122),Z2385,Z3508⟩,⟨(R u79 (R u78 Z647 78) 79),(R u128 (R u96 Z1647 96) 128),Z2680,Z3739⟩,⟨Z945,(R u101 Z1890 101),Z2858,Z3885⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,Z1189,(R u108 (R u106 Z2158 106) 108),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u78 Z491 78),Z4133,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1393 u95 95),Z2435,Z3564⟩,⟨(R u79 Z761 79),(R Z1737 u42 42),(R u37 (R u21 Z2720 21) 37),Z3773⟩,⟨Z983,Z1931,(R u57 Z2925 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),(R u101 Z1988 101),(R u121 Z3037 121)⟩,⟨⟨(R u78 Z291 78),Z4058,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u96 Z1226 96),(R u108 (R u106 Z2263 106) 108),Z3351⟩,⟨⟨(R u79 Z539 79),Z4153,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1470,Z2580,Z3639⟩,⟨Z883,Z1797,Z2796,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),Z2029,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z370 16),Z4090,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1282,Z2343,Z3470⟩,⟨(R u16 Z576 16),(R u96 Z1539 96),Z2641,Z3668⟩,⟨Z927,(R u108 Z1846 108),Z2832,Z3873⟩⟩,⟨⟨⟨Z148,Z4018,Z148,Z148⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4111 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,Z2394,Z3514⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1672 1) 37),Z2684,Z3747⟩,⟨Z959,(R u101 Z1895 101),(R (R Z2880 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨Z178,Z4038,Z178,Z178⟩,Z1198,Z2185,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4137,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R u96 Z1426 96),(R u16 Z2450 16),Z3570⟩,⟨(R (R u79 Z772 79) u80 80),Z1754,(R u101 (R u85 Z2746 85) 101),Z3780⟩,⟨Z990,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1014 u28 28) u52 52),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z184,Z4044,Z184,Z184⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4142,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,(R u96 Z1433 96),Z2488,Z3578⟩,⟨(R (R u16 (R (R Z798 u14 14) u15 15) 16) u32 32),Z1765,Z2767,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u101 Z1999 101),Z3050⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,(R u57 Z1239 57),Z2276,Z3403⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1496 u95 95),(R Z2592 u122 122),Z3651⟩,⟨Z900,Z1809,Z2803,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),Z2046,Z3155⟩,⟨⟨(R Z401 u80 80),Z4099,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2366 106),Z3488⟩,⟨(R u108 Z611 108),(R u78 Z1545 78),Z2646,Z3716⟩,⟨Z932,Z1867,Z2849,Z3878⟩⟩,⟨⟨⟨Z157,Z4025,Z157,Z157⟩,(R u85 Z1159 85),(R u121 (R u106 Z2100 106) 121),(R u128 Z3245 128)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,Z1375,(R u79 Z2417 79),Z3522⟩,⟨(R u78 Z715 78),(R u101 (R u65 Z1703 65) 101),Z2692,Z3760⟩,⟨Z970,Z1905,(R u128 Z2887 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1036,(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨⟨Z193,Z4049,Z193,Z193⟩,Z1218,(R u108 (R u106 Z2251 106) 108),Z3328⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,(R u96 Z1439 96),Z2541,Z3602⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,Z2771,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3993,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),Z2016,Z3105⟩,⟨⟨Z336,Z4083,Z336,Z336⟩,(R u57 Z1251 57),Z2299,Z3433⟩,⟨⟨(R u79 Z556 79),(R Z4162 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1521 u14 14) u32 32),(R (R Z2615 u52 52) u59 59),Z3656⟩,⟨Z906,Z1818,Z2812,Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2052,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,(R Z1336 u122 122),(R u106 (R u78 Z2374 78) 106),Z3501⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1574 u15 15) u32 32),Z2677,Z3722⟩,⟨Z941,(R u37 Z1885 37),Z2853,Z3882⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,(R Z1180 u95 95),(R u108 (R u106 Z2147 106) 108),(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4130 u60 60),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R Z1390 u95 95),(R u79 Z2427 79),Z3545⟩,⟨(R (R u78 Z720 78) u80 80),Z1725,(R u37 (R u21 Z2710 21) 37),Z3764⟩,⟨Z980,(R u37 Z1910 37),Z2908,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1040,(R u101 Z1985 101),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z287 78),Z4055,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u96 Z1223 96),(R u108 (R u106 Z2260 106) 108),Z3337⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,(R u21 Z1452 21),(R (R Z2567 u52 52) u58 58),Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2790,Z3823⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,(R u21 Z1078 21),Z2023,(R u57 Z3117 57)⟩,⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),Z2325,Z3443⟩,⟨⟨Z565,(R Z4166 u60 60),Z565,Z565⟩,(R u96 Z1530 96),Z2630,Z3663⟩,⟨Z923,(R (R Z1842 u44 44) u52 52),Z2823,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2062,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1340 u122 122),Z2387,Z3509⟩,⟨(R u79 (R u78 Z648 78) 79),(R u128 (R u96 Z1650 96) 128),Z2681,Z3742⟩,⟨Z946,(R u101 Z1891 101),Z2859,Z3886⟩⟩,⟨⟨⟨Z174,Z4034,Z174,Z174⟩,Z1192,(R (R u106 Z2168 106) u122 122),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4134,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,(R u96 Z1421 96),Z2437,Z3566⟩,⟨(R u79 Z763 79),Z1750,(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨Z985,(R u101 Z1932 101),(R u57 Z2926 57),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),(R u101 Z1995 101),(R u121 Z3038 121)⟩,⟨⟨(R u78 Z293 78),Z4059,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1227,(R u108 (R u106 Z2264 106) 108),Z3353⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,(R u85 Z1478 85),Z2586,Z3641⟩,⟨Z894,Z1798,Z2797,Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),Z2030,(R u121 Z3138 121)⟩,⟨⟨Z376,Z4095,Z376,Z376⟩,Z1288,(R (R Z2351 u14 14) u42 42),Z3471⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 (R u78 Z1540 78) 96),Z2642,Z3670⟩,⟨Z928,(R u108 Z1853 108),Z2837,Z3874⟩⟩,⟨⟨⟨Z149,Z4020,Z149,Z149⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1363 u28 28) u59 59),Z2399,Z3515⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1677 1) 37),Z2685,Z3752⟩,⟨Z962,(R u101 Z1896 101),(R (R Z2881 u52 52) u64 64),Z3901⟩⟩,⟨⟨⟨Z179,Z4040,Z179,Z179⟩,Z1201,Z2188,(R u128 Z3311 128)⟩,⟨⟨Z499,(R Z4138 u60 60),Z499,Z499⟩,(R u96 Z1427 96),(R (R Z2456 u44 44) u64 64),Z3572⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u106 Z1755 106),Z2753,Z3782⟩,⟨Z992,(R u101 Z1938 101),(R u121 Z2935 121),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
