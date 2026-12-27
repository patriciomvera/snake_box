import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2755629 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 6376054863) (lf 3342691)) (node (lf 2951695242168969052172) (lf 8254890043) (lf 909419) (lf 1925155)) (node (lf 51129237020685) (lf 35738221944865) (lf 16980549861) (lf 876630)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 3178773) (lf 10847144907794593103878))) (node (node (lf 4630683653) (lf 12953460911) (lf 55531981545509) (lf 9663963152)) (node (lf 15944596496403) (lf 68723570860085) (lf 16980484301) (lf 139649252048936)) (node (lf 279240770828025870) (lf 565315) (lf 16980598971) (lf 1925240)) (node (lf 97318121824421) (lf 1071978770998018190) (lf 3260711) (lf 97318121824421))) (node (node (lf 10134560903) (lf 1482931) (lf 1892455) (lf 1597464)) (node (lf 99516339626131) (lf 139101174472891) (lf 16040714415) (lf 12885606464)) (node (lf 303139) (lf 56630687948871) (lf 1139548161054703804) (lf 303139)) (node (lf 1417261) (lf 47834259308566) (lf 3178813) (lf 1417261))) (node (node (lf 11342585993) (lf 1098981675319574692) (lf 66527500755045) (lf 10469687324)) (node (lf 17593863946260) (lf 69823350956091) (lf 67076786634802) (lf 1597547)) (node (lf 95119098552453) (lf 1695949) (lf 3162371) (lf 95119098552453)) (node (lf 1433647) (lf 68725718556749) (lf 3342663) (lf 1433647)))) (node (node (node (lf 9518817198302440767492) (lf 35737416622121) (lf 17114587343) (lf 3342701)) (node (lf 792721505079378056) (lf 8254873627) (lf 1958123) (lf 98967321215016)) (node (lf 6936696433977169445004) (lf 292768064666468384) (lf 2089207) (lf 17046683734)) (node (lf 15503532199) (lf 1695823) (lf 3244315) (lf 15503532199))) (node (node (lf 11074084997) (lf 106114751766673) (lf 486445941139456068) (lf 9664380944)) (node (lf 46732801122323) (lf 68723839311925) (lf 139104127590573) (lf 12080283700)) (node (lf 4362346525) (lf 1614019) (lf 2072701) (lf 17047576702)) (node (lf 1044931881915957384) (lf 6107603027) (lf 3195179) (lf 1044931881915957384))) (node (node (lf 13356032135) (lf 1482805) (lf 61029808136231) (lf 15435874328)) (node (lf 1677910035) (lf 106115557138605) (lf 15973843176) (lf 15772155968)) (node (lf 1351717) (lf 15503843527) (lf 1139544861982818492) (lf 1351717)) (node (lf 4094009381) (lf 8255152219) (lf 3244351) (lf 4094009381))) (node (node (lf 918828892453707908) (lf 1098981675319459988) (lf 1621353597059760168) (lf 15771861020)) (node (lf 1946378259) (lf 8523341883) (lf 2007251) (lf 17046683715)) (node (lf 125905424130181) (lf 1925327) (lf 3252619) (lf 125905424130181)) (node (lf 7449485359) (lf 16980353243) (lf 3260747) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 26941055115281) (lf 14899970208) (lf 3309935)) (node (lf 3422740499) (lf 16845873339) (lf 68726792429645) (lf 11274977320)) (node (lf 2214813719) (lf 106115691421857) (lf 8389615707) (lf 15301804132)) (node (lf 1384489) (lf 6375989319) (lf 3178789) (lf 1384489))) (node (node (lf 1105927) (lf 11879653521) (lf 130307766132901) (lf 9664659472)) (node (lf 29138736029701) (lf 68723570810925) (lf 69826438291503) (lf 12080472116)) (node (lf 18143888220177) (lf 55531042086981) (lf 68726792364093) (lf 18143888220177)) (node (lf 483375) (lf 51132995510293) (lf 3326251) (lf 483375))) (node (node (lf 13745036271621) (lf 33538661720085) (lf 495453140528185382) (lf 16912449560)) (node (lf 47830433718279) (lf 139101174472877) (lf 15973810352) (lf 688195)) (node (lf 55528894308389) (lf 127556637982856) (lf 69827176415294) (lf 55528894308389)) (node (lf 11879686309) (lf 4501428942933745877018) (lf 3260741) (lf 11879686309))) (node (node (lf 113811198713999) (lf 135252682358950) (lf 1908967) (lf 11274616867)) (node (lf 10404369013426366930962) (lf 140200686117051) (lf 2023635) (lf 15435874388)) (node (lf 1026919682631073957) (lf 5436448837) (lf 3350935) (lf 1026919682631073957)) (node (lf 7449600047) (lf 14832738461) (lf 3178845) (lf 7449600047)))) (node (node (node (lf 2483101701) (lf 11215908654132681342992) (lf 1053968771944571074) (lf 3219847)) (node (lf 14161191059) (lf 1548349) (lf 13429788191944845393964) (lf 11275165736)) (node (lf 6375858209) (lf 106115624304800) (lf 8255135803) (lf 15772467302)) (node (lf 468400752277372964) (lf 7449731087) (lf 3326245) (lf 468400752277372964))) (node (node (lf 4764852231) (lf 3959857203) (lf 8707908163813707907236) (lf 11274616856)) (node (lf 46732801187861) (lf 95509714830349899919622172) (lf 16040911055) (lf 139650057355316)) (node (lf 10625612834976674545680) (lf 15369609413) (lf 563017030879117372) (lf 10625612834976674545680)) (node (lf 1433773) (lf 50583239688212) (lf 3227955) (lf 1433773))) (node (node (lf 9740061023700435124228) (lf 32988905898004) (lf 9076843046387410583718) (lf 98966515908636)) (node (lf 18143619768341) (lf 139100905971869) (lf 1007667) (lf 15301640259)) (node (lf 88253503491431971867082756) (lf 745551) (lf 1148555360443547838) (lf 88253503491431971867082756)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 3211591) (lf 11611185293))) (node (node (lf 18143082815497) (lf 1107989973884518550) (lf 15638241449) (lf 688163)) (node (lf 51129237069845) (lf 17114325179) (lf 2056371) (lf 16912449620)) (node (lf 25841275035655) (lf 5167947789) (lf 3326217) (lf 25841275035655)) (node (lf 16040468655) (lf 69825364451415) (lf 3318163) (lf 16040468655))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 8523604055) (lf 3211625)) (node (lf 2951695242168969035784) (lf 4228341811) (lf 876643) (lf 983075)) (node (lf 51131384569877) (lf 292768064666468384) (lf 16980549813) (lf 1925206)) (node (lf 11745435815) (lf 15906611405) (lf 3227925) (lf 11745435815))) (node (node (lf 4630814725) (lf 11879702673) (lf 59930430971973) (lf 98965710602256)) (node (lf 29138736029715) (lf 68723570860061) (lf 16980484269) (lf 105565196386356)) (node (lf 423372451980984334) (lf 581699) (lf 17114816731) (lf 16912449643)) (node (lf 792726454291169416) (lf 184723389923404) (lf 3309863) (lf 792726454291169416))) (node (node (lf 10134610055) (lf 12550840499) (lf 61029942616135) (lf 688152)) (node (lf 99516339626117) (lf 103916399665309) (lf 140203773452495) (lf 125357211287616)) (node (lf 319523) (lf 56630687883271) (lf 1139548161054572732) (lf 319523)) (node (lf 3288703013) (lf 51682885550102) (lf 3244349) (lf 3288703013))) (node (node (lf 9887797121271134789636) (lf 1098981675319574676) (lf 57731273498665) (lf 125354795368476)) (node (lf 13745371906056) (lf 4362592303) (lf 2023669) (lf 1597560)) (node (lf 125905692598437) (lf 1679555) (lf 3187075) (lf 125905692598437)) (node (lf 3288719399) (lf 51132995575837) (lf 3162443) (lf 3288719399)))) (node (node (node (lf 1106053) (lf 26941189333009) (lf 139652943790286) (lf 3211631)) (node (lf 792721505079361672) (lf 4501284810151336230938) (lf 1925347) (lf 105564391079976)) (node (lf 8117288054694580748428) (lf 35738289045536) (lf 2023655) (lf 126459138850916)) (node (lf 15503581351) (lf 5436465223) (lf 3326235) (lf 15503581351))) (node (node (lf 11074117765) (lf 12953460909) (lf 486445941139456036) (lf 125353990062096)) (node (lf 15944596496389) (lf 35738221912093) (lf 9298226494919463764140) (lf 12080300084)) (node (lf 2214797329) (lf 1630403) (lf 68727732019293) (lf 16912449656)) (node (lf 1044931881915941000) (lf 5704933395) (lf 3244331) (lf 1044931881915941000))) (node (node (lf 1122313) (lf 33538661834789) (lf 495453140528414790) (lf 876568)) (node (lf 47830433718291) (lf 106115557138589) (lf 130857723297968) (lf 12885884992)) (node (lf 29140078370853) (lf 15503777927) (lf 2089087) (lf 29140078370853)) (node (lf 7315234853) (lf 6241869851) (lf 3350935) (lf 7315234853))) (node (node (lf 3154255887) (lf 12819161239) (lf 15638257893) (lf 10469965852)) (node (lf 3959660571) (lf 8523341871) (lf 2007219) (lf 17047249022)) (node (lf 125906229502117) (lf 1925339) (lf 3260675) (lf 125906229502117)) (node (lf 4228243495) (lf 14832853149) (lf 3293515) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 6913040483) (lf 3342703)) (node (lf 5570224147) (lf 12819325083) (lf 68726792429613) (lf 11274993704)) (node (lf 2214780943) (lf 106115691323553) (lf 8389615675) (lf 138553766936676)) (node (lf 26940786663461) (lf 7449731143) (lf 3227941) (lf 26940786663461))) (node (node (lf 1543577607) (lf 12953460881) (lf 130307497435301) (lf 139647641436176)) (node (lf 46730922074117) (lf 68723570810909) (lf 13503516619794991923246) (lf 15772057652)) (node (lf 35736342732825) (lf 55531042021381) (lf 68727664902236) (lf 35736342732825)) (node (lf 876591) (lf 50583239802948) (lf 3211569) (lf 876591))) (node (node (lf 22541666164741) (lf 32988906012708) (lf 131407277777063) (lf 17046683672)) (node (lf 5838659603) (lf 139101174472861) (lf 15839592624) (lf 1597524)) (node (lf 55528088969221) (lf 647245) (lf 69826371108926) (lf 55528088969221)) (node (lf 12685025453) (lf 14967087323) (lf 3293509) (lf 12685025453))) (node (node (lf 113261375774854) (lf 135252682358934) (lf 15638257833) (lf 12080021539)) (node (lf 120409073885339) (lf 12953575599) (lf 2023603) (lf 876628)) (node (lf 1026915284316102788) (lf 6241787981) (lf 3178761) (lf 1026915284316102788)) (node (lf 4058562945784431820814) (lf 16980353181) (lf 3244381) (lf 4058562945784431820814)))) (node (node (node (lf 4630585349) (lf 106114751783081) (lf 1876069) (lf 3309947)) (node (lf 10403111059) (lf 35738222026805) (lf 16980484325) (lf 15771959336)) (node (lf 1812127759) (lf 869299194305052832) (lf 114248139091603012690067514) (lf 15436021862)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 3162407) (lf 468396903785332744))) (node (node (lf 2617434119) (lf 3557187603) (lf 9003056068993060733092) (lf 12080021528)) (node (lf 46732801122309) (lf 95509714816837451367415836) (lf 16040911023) (lf 12885450816)) (node (lf 10805813393) (lf 13758931077) (lf 68726725247036) (lf 10805813393)) (node (lf 1532077) (lf 52232641372183) (lf 3277107) (lf 1532077))) (node (node (lf 11342520455) (lf 103915996881045) (lf 9076870068535266164902) (lf 105563585773596)) (node (lf 13745439023113) (lf 139100905906333) (lf 811091) (lf 15302418532)) (node (lf 88255274378863047984037892) (lf 876623) (lf 1148555359906676926) (lf 88255274378863047984037892)) (node (lf 15906218149) (lf 1810525) (lf 3227975) (lf 15906218149))) (node (node (lf 26940249612297) (lf 4228358203) (lf 15638241449) (lf 704547)) (node (lf 33537319477269) (lf 17114325167) (lf 1859795) (lf 17046683732)) (node (lf 56628003282983) (lf 7315628109) (lf 3244301) (lf 56628003282983)) (node (lf 12819226791) (lf 6376087639) (lf 3162467) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 8523604047) (lf 3178861)) (node (lf 792713258540826760) (lf 8254906427) (lf 1007723) (lf 16912449571)) (node (lf 2213753419977885646860) (lf 35738289143856) (lf 16443547829) (lf 983126)) (node (lf 127005338443943) (lf 15906480269) (lf 3277077) (lf 127005338443943))) (node (node (lf 9463472261) (lf 106114751766697) (lf 57731139018789) (lf 105562780467216)) (node (lf 46730922074131) (lf 35738221977645) (lf 15906480301) (lf 12080144436)) (node (lf 1318945) (lf 680003) (lf 17114816699) (lf 16913358972)) (node (lf 1044931881915957412) (lf 1728595) (lf 3326247) (lf 1044931881915957412))) (node (node (lf 11208417415) (lf 1532083) (lf 61029808365639) (lf 704536)) (node (lf 85771907383428) (lf 139100906021045) (lf 140203773452463) (lf 126456722931776)) (node (lf 417827) (lf 12027664488512300269574) (lf 1139548160517701820) (lf 417827)) (node (lf 4094042157) (lf 1794139) (lf 3277117) (lf 4094042157))) (node (node (lf 95118293082253) (lf 1098977826827436180) (lf 66527500754985) (lf 126454307012636)) (node (lf 17593863946248) (lf 69823350956079) (lf 2056437) (lf 16912449603)) (node (lf 99517145063557) (lf 1794253) (lf 3195139) (lf 99517145063557)) (node (lf 4228259887) (lf 68725718556701) (lf 3195211) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 35737416622097) (lf 1827037) (lf 3244399)) (node (lf 1543675923) (lf 12819341499) (lf 2056427) (lf 11274838056)) (node (lf 8117414157133615939732) (lf 35738154827808) (lf 2056315) (lf 15301697636)) (node (lf 15503515783) (lf 6376005711) (lf 3244321) (lf 15503515783))) (node (node (lf 11074183301) (lf 11879686289) (lf 468429893160960036) (lf 126453501706256)) (node (lf 29139004497941) (lf 68723839311917) (lf 1957999) (lf 125356405981236)) (node (lf 4362346521) (lf 1859779) (lf 68727732019261) (lf 17046683768)) (node (lf 385069) (lf 6107619411) (lf 3260715) (lf 385069))) (node (node (lf 13745036271623) (lf 33538661834773) (lf 495453140528414758) (lf 1925144)) (node (lf 1677910023) (lf 139101174472885) (lf 130857723297968) (lf 138551351017536)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 69827176546398) (lf 55528357437477)) (node (lf 7315365933) (lf 6376087635) (lf 3178821) (lf 7315365933))) (node (node (lf 3154239495) (lf 16577257623) (lf 15638257893) (lf 138548935098396)) (node (lf 6107144219) (lf 11732696719620923932718) (lf 2056439) (lf 704596)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 3293443) (lf 125906229436549)) (node (lf 3154436111) (lf 139103053766813) (lf 3342667) (lf 3154436111)))) (node (node (node (lf 106662426886276) (lf 35737416572945) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 3025491222364862709779) (lf 16845889723) (lf 13429788191944845590604) (lf 125355600674856)) (node (lf 4228128791) (lf 106115557105825) (lf 8523833435) (lf 139653278580836)) (node (lf 22542605918217) (lf 5302181903) (lf 3260709) (lf 22542605918217))) (node (node (lf 2617319431) (lf 7084346957107568115856) (lf 9003074085041039229124) (lf 10469212184)) (node (lf 46732801155093) (lf 68723570745373) (lf 13503584176538449985582) (lf 12080578612)) (node (lf 35736342732817) (lf 11953868503918561476612) (lf 68727664902204) (lf 35736342732817)) (node (lf 876603) (lf 50583239802900) (lf 3244337) (lf 876603))) (node (node (lf 22541666230281) (lf 32988906012692) (lf 9076870068535266394310) (lf 10469269532)) (node (lf 5838659591) (lf 103915996946589) (lf 1007715) (lf 704579)) (node (lf 55528894341157) (lf 745549) (lf 1148555360443678942) (lf 55528894341157)) (node (lf 15906250925) (lf 14967070931) (lf 3342661) (lf 15906250925))) (node (node (lf 9346855575561) (lf 135251876954262) (lf 15638257833) (lf 12885426211)) (node (lf 1286173) (lf 17114341567) (lf 2056419) (lf 1925204)) (node (lf 1026919682631049348) (lf 6241755205) (lf 3211529) (lf 1026919682631049348)) (node (lf 11879702695) (lf 139103053652125) (lf 3277149) (lf 11879702695)))) (node (node (node (lf 4630618117) (lf 11879702697) (lf 59930162520133) (lf 3342715)) (node (lf 14161207443) (lf 35738222026781) (lf 15906676941) (lf 11275272232)) (node (lf 4228079639) (lf 106115624206496) (lf 17114833147) (lf 138553901154406)) (node (lf 468400752277372936) (lf 16040845519) (lf 3211559) (lf 468400752277372936))) (node (node (lf 4764917767) (lf 3959840787) (lf 9003074083391570215076) (lf 12885426200)) (node (lf 83417800140907063963435012) (lf 106115557187765) (lf 17114718415) (lf 13087801408)) (node (lf 12953329821) (lf 15369543813) (lf 139104127525053) (lf 12953329821)) (node (lf 1925295) (lf 51682885648454) (lf 3309875) (lf 1925295))) (node (node (lf 9731907717) (lf 134702322458773) (lf 9076870067985174806694) (lf 10469531676)) (node (lf 18143619751945) (lf 1564735) (lf 811059) (lf 15436636262)) (node (lf 88255274414894044026257412) (lf 876635) (lf 1148553160883421374) (lf 88255274414894044026257412)) (node (lf 15906349229) (lf 68725718605909) (lf 3260743) (lf 15906349229))) (node (node (lf 2951623176328392572936) (lf 4094124083) (lf 1908905) (lf 15301640227)) (node (lf 51129505521685) (lf 1581121) (lf 1859763) (lf 15301640278)) (node (lf 56627600613383) (lf 6241755149) (lf 3244303) (lf 56627600613383)) (node (lf 11745419407) (lf 8523604059) (lf 3228003) (lf 11745419407))))) (node (node (node (node (lf 548883) (lf 1450033) (lf 17114587355) (lf 3309933)) (node (lf 792721505079378060) (lf 3959840795) (lf 1941739) (lf 17046683683)) (node (lf 103914654638235) (lf 35738289143840) (lf 17114783975) (lf 16912449622)) (node (lf 11342766215) (lf 1062970472097415308) (lf 3293461) (lf 11342766215))) (node (node (lf 10000343173) (lf 11879686313) (lf 59930162274341) (lf 9664364560)) (node (lf 46731190509587) (lf 35738221977629) (lf 139104127590605) (lf 13087703092)) (node (lf 2214830105) (lf 811075) (lf 16846119099) (lf 17046683755)) (node (lf 1044928033423917192) (lf 5839167571) (lf 3162411) (lf 1044928033423917192))) (node (node (lf 13355901063) (lf 1466515) (lf 56631493189671) (lf 15301640216)) (node (lf 1237015) (lf 139100906021021) (lf 9372022478413690945710) (lf 12885778496)) (node (lf 811043) (lf 12027736546106338197510) (lf 9335178535360133824700) (lf 811043)) (node (lf 7315267629) (lf 6376104027) (lf 3326269) (lf 7315267629))) (node (node (lf 112710479126669) (lf 9002857884217955877012) (lf 66527500738601) (lf 10469859356)) (node (lf 17593863929864) (lf 8523358271) (lf 2007267) (lf 16913031292)) (node (lf 125906229469349) (lf 1925325) (lf 3227907) (lf 125906229469349)) (node (lf 3288719375) (lf 12839492372788972978204) (lf 3244363) (lf 3288719375)))) (node (node (node (lf 1597573) (lf 35737416605737) (lf 1826977) (lf 3285391)) (node (lf 3422724115) (lf 12685107355) (lf 1941613) (lf 13087604776)) (node (lf 8117414157133615890572) (lf 106115691421873) (lf 8523849851) (lf 15772450916)) (node (lf 1035923583082487942) (lf 7449747535) (lf 3326241) (lf 1035923583082487942))) (node (node (lf 13221798021) (lf 12953460905) (lf 486445941139210276) (lf 15771762704)) (node (lf 46731190542357) (lf 68723839311901) (lf 69826438291535) (lf 126455917625396)) (node (lf 4362346513) (lf 1613893) (lf 68727731888189) (lf 139654889193596)) (node (lf 876589) (lf 5839151123) (lf 3309867) (lf 876589))) (node (node (lf 22541666164743) (lf 29140480991253) (lf 468430992672604198) (lf 983064)) (node (lf 5838675991) (lf 106115557073053) (lf 15973843120) (lf 139650862661696)) (node (lf 29139809902597) (lf 1908873) (lf 69827176546366) (lf 29139809902597)) (node (lf 3984766962290204639244) (lf 8255168603) (lf 3227973) (lf 3984766962290204639244))) (node (node (lf 9961593105863934074886) (lf 104465551376534) (lf 128108608659625) (lf 139648446742556)) (node (lf 6107389979) (lf 12953575611) (lf 2023651) (lf 15301640276)) (node (lf 810742502202318980) (lf 1679437) (lf 3326211) (lf 810742502202318980)) (node (lf 7449468967) (lf 16980353229) (lf 3342673) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 11215841098488869093392) (lf 15504023779) (lf 3187075)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 13429720636300764741676) (lf 126455112319016)) (node (lf 6375612439) (lf 106115624304816) (lf 8523833403) (lf 15435915366)) (node (lf 26940786647049) (lf 7449862223) (lf 3309861) (lf 26940786647049))) (node (node (lf 4764803079) (lf 1466419) (lf 9003074085041039229092) (lf 286744)) (node (lf 46731190509573) (lf 95507501207548606221221916) (lf 17114718439) (lf 138550545711156)) (node (lf 35736342700049) (lf 11953940561512599404548) (lf 68727664771132) (lf 35736342700049)) (node (lf 10994736881380318609442) (lf 46734747664404) (lf 3162419) (lf 10994736881380318609442))) (node (node (lf 9739988966106397196292) (lf 29140413874196) (lf 9076870068535266394278) (lf 92369446043676)) (node (lf 10134634630) (lf 139100905971885) (lf 1007699) (lf 1597526)) (node (lf 55528894275589) (lf 876621) (lf 1148555360443678910) (lf 55528894275589)) (node (lf 12684992677) (lf 14967070875) (lf 3162439) (lf 12684992677))) (node (node (lf 26939175854089) (lf 135252682260630) (lf 1908965) (lf 1597475)) (node (lf 33537051025429) (lf 140200686117039) (lf 2056403) (lf 983124)) (node (lf 1368103) (lf 7315497029) (lf 3227913) (lf 1368103)) (node (lf 12819243183) (lf 1826911) (lf 3342685) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 106114751783057) (lf 59930162520101) (lf 9663873040)) (node (lf 1220629) (lf 68723839311931) (lf 15906676909) (lf 138549740404776)) (node (lf 4228046863) (lf 106115489988768) (lf 16980599003) (lf 139653412798566)) (node (lf 468400752277356552) (lf 16040714383) (lf 3227943) (lf 468400752277356552))) (node (node (lf 4765048839) (lf 11289668610479358230546) (lf 9003074085041038983332) (lf 548888)) (node (lf 83418980840616371454885892) (lf 106115557187741) (lf 17114718383) (lf 12885590080)) (node (lf 12953329809) (lf 1630279) (lf 1139548161054703836) (lf 12953329809)) (node (lf 128655344124076) (lf 51682885648406) (lf 3326259) (lf 128655344124076))) (node (node (lf 11342520453) (lf 846776247694688404) (lf 1908841) (lf 10469670940)) (node (lf 144128933447761928) (lf 4362592315) (lf 679987) (lf 876611)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 9408965512754617893054) (lf 99517413531813)) (node (lf 15906218125) (lf 51133398294557) (lf 3293511) (lf 15906218125))) (node (node (lf 2951695233922430500872) (lf 4094124059) (lf 893035) (lf 15435874339)) (node (lf 51131384602653) (lf 35738356260913) (lf 9224480056518695862450) (lf 15435874390)) (node (lf 10846892702916925472774) (lf 14832738501) (lf 3293455) (lf 10846892702916925472774)) (node (lf 16040452263) (lf 69825364418639) (lf 3309923) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da28dc4850a35 0x9a2137c26f09e6 0x9ca12fc25f09d6 0x59412f42778482) (w 0x143c2a847318186 0x1cd61d383be8e67 0x1cde29984d70765 0xbc617882f7037d)) (q (w 0x151239cc4d70aa1 0x9522a2c54909ca 0x7fc13c4549816a 0xb6c0df82fb0aae) (w 0x10fa39dc545058e 0x155221cc43909ce 0xefa21fc4f109ee 0xe9c1da44f789be))) (q (q (w 0x1cfe28785368e7b 0x1ab22d0c60f0b41 0x1bba3a0c6b70936 0x112a3a1c6f90936) (w 0x14742a147458826 0x1d261d383bc8e8f 0x1d1a3a5c6190bc9 0x1d3e166874d8a06)) (q (w 0x1d4628e82d70a85 0x1d4e345847b0d85 0xef426bc4d70a99 0x1d5e28e85408eab) (w 0x6fa3acc4f304c5 0x8bc18f475b844a 0x1d7e24d85448ebb 0xd7c2d785f90bd5)))) (q (q (q (w 0x12fc0df4761836e 0xe541cc87548ec7 0x1d5611783168733 0x132a3b2c15f04bd) (w 0xb342a14767897e 0x15c42d847698a06 0x142413945b1836e 0x1db626e842c8ed7)) (q (w 0x1dbe16c85030a85 0x98a3b8c2dd0615 0x7440df47738482 0x1b8e37180148eeb) (w 0xfd43bbc4a10a89 0x1dee12380148ef3 0x98a3bec50b08b5 0x60c137477f85b2))) (q (q (w 0x1e0e17c81be8f03 0xeda3c2c48f0a89 0x126c2644787874e 0x1e2e28482748f13) (w 0x6da3c6c4df076d 0xfcc3b745af8b5e 0xd2c3bd82748f1f 0x14fa3bdc1890a16)) (q (w 0xc7239dc73b09d6 0x89c2694791845e 0xefa3cac4a30f27 0x140c3bf47978e72) (w 0x8bc0d4477f8482 0x1d2c305479988fa 0xb9c185474b86be 0x1e7628e85548f37))))) (q (q (q (q (w 0x16ac3cfc6150acd 0xb5c0df47a18012 0x1e7c2f347a3858a 0x179a3cfc35f0012) (w 0x135421547a58c2a 0x129e25384348f4f 0x6fa3d4c29904c5 0x10b2163c2c705b6)) (q (w 0x15c42b747ab82a2 0xecc26d84288adf 0xecc19784348ae3 0x1ebe0a881988f5b) (w 0x14da3d8c245037d 0xbbc18c47b38552 0x13440ea84c88f6b 0x1ee626484ab0f6f))) (q (q (w 0xc323ddc525037d 0x123c29a47bd8552 0x1f0605786588f7f 0x223e1c48f0a65) (w 0xed22b3c5690ace 0x7d418b456989be 0x15a412b47c583f6 0x1f1e06380e08ad3)) (q (w 0x9ca3e4c3770a65 0x9823e5c18b0f62 0xa5427f47cd8482 0x1f4612086b28f9f) (w 0x6da3e9c185037d 0x16ac0db47a18f42 0x1f5626a84288b57 0x6fa2f3c5e706bd)))) (q (q (q (w 0xb0c0df47d7857a 0x1b2432d82c385aa 0x1f6e02580e68fb3 0x98a3eec02d04c5) (w 0x2d412b47df83ae 0x1f0605a87c08fc3 0x15423f1c4a9086d 0x158400447e589b2)) (q (w 0x2d407345618ac6 0x1f9e06780e08ac7 0xed23ddc48d0f75 0x5143f047e9815e) (w 0x91414b47eb8282 0x1fbe28e85568fdb 0x39a3f8c1250fcd 0xaa43df47f38162))) (q (q (w 0x95426c85368f7f 0x1fde0a882588feb 0x9523fcc1890d15 0x27c1da47fb8172) (w 0x149417c855e8ffb 0x1f5e16487d68fff 0x1542400c1250821 0x2016201880385ce)) (q (w 0x10aa403c3e50a6d 0x1cf2404c25709ba 0x136c225480b87ca 0x87c3eb480d8782) (w 0x202a407c31d0632 0x7441304811815e 0x204e0ea854109f2 0xed240ac2210639)))))) (q (q (q (q (q (w 0x3b43b0481787ca 0x2c06b40eb81d6 0x1f743e6400d801a 0x133c22984d281db) (w 0xafc16781be88a7 0x1f7611581be857f 0x982403c50f100d 0x6ee0dd824302e6)) (q (w 0x126023804904e9 0x206625784b10ec1 0xafa40dc41708ad 0x207618e831f05e6) (w 0x8840df82bf0f69 0x1f5a3dac81d0456 0xcfc22e481f8442 0x100c3974821895a))) (q (q (w 0x8a418f48238e0e 0x203c17b82f10fae 0x13e413142f7827e 0xedc1ed809f0a86) (w 0xbcc3ee480f8766 0x1f7618c831f05de 0x9c2412c2ef037d 0x1152413c50905ea)) (q (w 0x126c2a04829895a 0x20b620187329057 0x90c3bac1f70ee9 0x9a618f826304d2) (w 0x1342417c4b70aa9 0x15bc004483188ee 0xc7417987d68adf 0xbec3c14833863e)))) (q (q (q (w 0x20d60ff82708f07 0x142428e82fb0aae 0x9dc0fd8274906f 0x104c22648398482) (w 0x20f628582769077 0x201a3efc7df04c9 0x1e0c13b483f855e 0x210e209844e9083)) (q (w 0x2102422c50f1009 0x142413b48418a12 0x20dc3d1484785ea 0x1eec2ab48378482) (w 0x6fc17988149093 0x6fa40ac2d10582 0x20a2425c2d10582 0x2e440b4829867e))) (q (q (w 0x213e287854e909b 0x15742ac84bf0f75 0x214e16e855890a3 0xcdc1af87a50b9d) (w 0x20cc40f87dc8f4b 0x14fc27a843c903f 0x13e42438540887b 0xb3418c826304d2)) (q (w 0x156c276855c84d3 0xac0ec81728ab7 0x131e24484c68abb 0x10621a6c32b0699) (w 0x121c2554419865a 0x125623f84948957 0x125a24cc47f0931 0x50c0bf449788fe))))) (q (q (q (q (w 0x6060a1818082ff 0xcda11fc145047d 0xc8c1a243378642 0xd1e1918346868b) (w 0x12d20acc14102b1 0xc8419a44b58902 0x12ce24084b2866b 0x56a20ac4830829)) (q (w 0x5040ae415b8282 0x1d46281875082bb 0x10f23f1c5010fc5 0xb5c409443d8a02) (w 0x1f2e28587ca9027 0xe623bdc32b0ef5 0x120440c439987fe 0x1cee28e873a9033))) (q (q (w 0x22407c503101d 0x1594004456d8ada 0x262b580088acb 0x6da2b5c5a7036d) (w 0x16b40db45a78b52 0x16a62dc823e836f 0x8fa2d6c5bb047d 0x16dc11f45b98b7a)) (q (w 0x8fe2df823e8b6f 0xd7a2ddc5e306bd 0x17a41af45bd8bca 0x178e2f5835e8b7f) (w 0x10521afc5ed06bd 0x180420a45e58bfa 0x17ae2ff84148bd3 0x146a20ac5fb0829)))) (q (q (q (w 0x186c28d45ed8c3a 0x166e30b859a8a37 0x15aa2ebc6170bad 0x185c2db456b8c2e) (w 0x16ee30b85ba8b6f 0x159220ac6170829 0x18642d345658c32 0x16f630c85bc8b4f)) (q (w 0x160a2bbc6150aed 0x18542c945838c2a 0x167e30a859e8b27 0x176a2e7c6150b9d) (w 0x18542d445db8c2a 0x179630a85e48b53 0x17422cac60f0b29 0x183c2ee45d18c1e))) (q (q (w 0x2630780088bbb 0x16fa0dbc60f036d 0x17e42bf45bf8c1e 0x161e2fc85868aff) (w 0x177a2e9c5f90ba5 0x17e42b645df8bf2 0x178e2fc85e28adb 0x162a2ccc5cb0b31)) (q (w 0x172c2d2458b8b96 0x15e62e585788b4b 0x163a2e3c5cb0b8d 0x172c11f458f8b96) (w 0xca61948014847f 0x522e5c6770029 0xcac00a45f98dc2 0xcb619680148657))))))) (q (q (q (q (q (q (w 0x521b1c3630029 0x1b6c00a45fb8d1e 0x17fe36980148bfb 0x52300c6bd0029) (w 0x1bac00a460f8dce 0x185e36b80148c2b 0x5230cc6dd0029 0x1a9c00a461b8c82)) (q (w 0x4e009836c802b 0xdb2007c00f06d9 0x51c2f440118022 0x17a60a385ea86db) (w 0x179220ac1470829 0x140c40945e5828e 0x18763e5826e8bd7 0x2022320c5090e75))) (q (q (w 0x544217467782a2 0x5443b682528d1f 0x8ec11c87a08d4f 0x4400986e28d7b) (w 0x1162369c721001e 0x1b6e0c486d78a16 0x4236ec49d0991 0x1daa370c4070812)) (q (w 0xb9c18346e78f06 0x1cee153830c8dd7 0x1d823b6c2a70dd5 0x10b423f81c706ee) (w 0x12dc26547cb8856 0x10041fd85e29013 0x87c11488249027 0xc72114c31f0632)))) (q (q (q (w 0x212c10f882585e6 0x12b42a7421f8452 0x13d4286845d0453 0x90c01682609067) (w 0x17ac0fb81bf0376 0x6ee134831f0632 0x9a612f855d021d 0x215621584d50a65)) (q (w 0x215e1d583a90f3d 0x1e823c6c78d04a9 0x156242cc17b02fa 0x140c0dd485b8a3a) (w 0x76c0b941bb859a 0x13e41308263005a 0x153a0b9c5450a86 0xfdc2aa485d8f4e))) (q (q (w 0x5040cc485f895a 0xf6c3c248618286 0x29406480e090c7 0x219e20e84e090cb) (w 0x1712434c5210a85 0x16120dbc2bb036e 0x2842b642bb8012 0x44009860090d7)) (q (w 0x4430a486d801e 0xed2437c729001e 0xba42a8487187b6 0x13c06680e490e7) (w 0x51c215867c90eb 0x14d439148778282 0xada43cc47f090a 0x1214299487b8b82))))) (q (q (q (q (w 0x21fe289853690fb 0x7a42a742a38546 0xc841d9488183ca 0x7a42a94883864a) (w 0x904133488583ca 0x2226010842e910f 0x1752445c1c70931 0xc8401083350ade)) (q (w 0x223e241842a911b 0xbd418b82c910a1 0x224e26e844e9123 0x14ea43ec47f10f9) (w 0xcc42b84895838a 0xa7c43f45718922 0x225e20f84e090ff 0x113a05fc2bb017d))) (q (q (w 0x78c41d42bb807a 0x2cc073489983d2 0x104c215489b80a6 0xee41988856913b) (w 0x112a42bc883076a 0xb2c336489f872e 0xb343b948a1859a 0xec15d48a38a06)) (q (w 0x229625b84d08577 0x48a453c4130851 0x54c44448a981e2 0x140c16687cc9113) (w 0xdd41bd842e9157 0x222c2d88608915b 0x12042a648af88fe 0x145c2a848b1890a)))) (q (q (q (w 0x228412f48b385c2 0x22d61bd84289143 0x41245bc4130575 0x11fc44748b9853a) (w 0x124c0e28534911f 0x22f617083069177 0x14d244bc52b112d 0xbc19447d58faa)) (q (w 0x230620984e0917f 0x230e14f82df060d 0x22ea454c1e71151 0x17f23d3c4930f4e) (w 0x17f600780130022 0x67a44ac1c71129 0xc2a45dc15300a6 0x1b2443648c585c6))) (q (q (w 0x11fc241842890db 0x232628b854e918f 0x1d5a465c4bd0f39 0x233628182d70946) (w 0x1e82467c6130965 0x144429b47a1855a 0x22f614f88bc91a3 0x234e104820f0b5d)) (q (w 0x235625d818b08ad 0x21423a6c2d90e99 0x142417a88910456 0x3c00886169123) (w 0x155a46bc7030026 0x1e0c2ac48d98a12 0xc1a46dc51d119a 0x5dc0cd48dd853a)))))) (q (q (q (q (q (w 0xea61d483b291bf 0x2122470c2f110a1 0x2126115822105e2 0x2124471c4711149) (w 0x7fc0df48e5896e 0x13d4290845908aa 0x7fe2a285430946 0x116a473c5210a81)) (q (w 0x226c2b348e98976 0x22fa43ac87510ca 0xd2422d48bf8022 0x4c43748eb8972) (w 0x64c216486f8e52 0x8ac11081be91db 0x23be46682f08443 0x1062317c2330c5d))) (q (q (w 0x143c2a644198916 0x1ee625e87b891e3 0x23121c4c38911ad 0xab4186420d841a) (w 0x23ce21183b2918b 0x181a47ac8990615 0x8424b83370ba6 0x1cda47bc3b5039a)) (q (w 0x20ea39bc4910662 0xbec13848f9896a 0xb8c47a48fb8306 0x23f6109830c91eb) (w 0x56247fc18304e1 0x2cc1dc49018396 0xaa429a43b98666 0x22401280689207)))) (q (q (q (w 0x14243f74025810e 0x21e24d853e80d3 0x20543ee49058a02 0x141c25b8848902b) (w 0x241e24e84d29093 0xcda484c4a30a89 0x22a485c5610b9a 0x5ac21b490d80ca)) (q (w 0x105c21b490f893e 0x20d610188349223 0x63a489c0c10bf5 0xe641cd418f808a) (w 0x156441a87ba8733 0x1dd21cdc7830ab6 0x87a48ac7cd05de 0x30c489421f827e))) (q (q (w 0xab444a830c9227 0xf1c1e683b4912b 0x1e1c06d83c0879b 0x245e19083250646) (w 0xc8419280b5076d 0x203e166880e9233 0xc7c18c82930ee9 0xc7e28784e08527)) (q (w 0x11523bac0ad01c1 0x141c261891b8692 0x247e0b3825e923b 0xf02417c507105d) (w 0x156a490c3250646 0x20aa491c4bd0812 0xb4c2a2482b8a02 0xa4e149825e924b))))) (q (q (q (q (w 0xc2a493c51d0f1d 0x4f42084929842a 0x24b609680e49257 0x1d7a497c23109a1) (w 0xb343ae4931859a 0x239e24d88e69267 0xc7a49ac1f7099d 0x1d7a49bc327064a)) (q (w 0x1184214493985b2 0x10e249dc3270642 0x1474043493d893e 0x62413a40878a02) (w 0x1db6094876c927f 0x9924a0c3db0a8d 0x232a4a1c2410a0a 0x7640b748cb8812))) (q (q (w 0x251606783c083b3 0x18fc19283230daa 0x25260b38942928f 0x1ee24a5c2cb0cb9) (w 0x4c2ff47b986c2 0x253637a8011001e 0x42e1f880670215 0x253e0b3824304c1)) (q (w 0x9c23adc21b0eb5 0xe9c1e049518a16 0x2556283845492a7 0x255e1bd83c706bd) (w 0x256625b850708b5 0x196a017c02f02dd 0x7bc0bf495b85b2 0x1b6a4aec44b089e)))) (q (q (q (w 0x2ec2b7495f882e 0x4c30d49618152 0x258e326800f0022 0x6fa034c78300d1) (w 0x150c29f81dd051a 0x259e093877492cb 0x14da35ec6bd04a9 0x33c1df49698562)) (q (w 0x257a4b6c3a712d7 0x178c28d495f88de 0x100c173879692df 0x19c44a4867c92e3) (w 0x172a4b9c46508c2 0xc1a4bac263012e 0x4a40704977855e 0x113425684ce92f3))) (q (q (w 0x11c443b867f091e 0x50c430820708ee 0x19c24bdc45f028e 0x172a4bdc97b08fa) (w 0x3b44ba497d830e 0x6fc20c87ce92eb 0x1a0412e815f02ce 0x140c41f86848f9f)) (q (w 0xa34343867504c2 0x20fe12082f905de 0x19ea4bfc13312ed 0x19d44238687105a) (w 0xb74281868512fe 0x4cc3ed497f8caa 0x1f5c0e986750356 0x20fc0df897f04c2)))))))) (q (q (q (q (q (q (q (w 0x30433c86550f9e 0x18dc4bd86810132 0x62413b8839013e 0x3b23e7c24104ea) (w 0x20fc0df81d312fe 0x9c33c86550356 0x1f3c2e581650186 0x9d441c8277030e)) (q (w 0x18dc4bd82410d02 0x59401381a681db 0x19d44b886868f9f 0x96c0af89150f06) (w 0x19ec0d381a904ba 0x9ac3e785cb0082 0x25c063897b0d02 0x96e1178674834f))) (q (q (w 0x9c32a81ab12f2 0x1142e581650186 0x31c04b81a704e2 0x18dc4bd824101da) (w 0x25c412d4027813e 0x1f3c2e580410352 0x25ec063809704da 0x9c33d85090d0e)) (q (w 0x12b411784cc81db 0x50c43b844d091e 0x69e33e8461028e 0x19fc4bd868302ce) (w 0x1e0212dc0270a16 0x9843eb825d85e6 0x138c120868104b6 0x25c2076c0ed004e)))) (q (q (q (w 0x3b433a825b819e 0x9c28486870cf6 0xe9c18f40278c6e 0x51428186790d0a) (w 0x2bc33c40ed828e 0x1a04161865501c2 0x9ae31b812d019e 0xa5c0c3809b01ad)) (q (w 0x1e0c0df826d84e2 0x97c272815f1082 0x904340826b04c6 0x96c3438509004e) (w 0x1a1c28488fb0c6e 0x19ec31b824104b6 0x9c404d897c84d7 0x6fc177829704ee))) (q (q (w 0x138c272816502be 0x1a043eb826304be 0x9ac33a80270482 0x25440d3867e852f) (w 0x19d414b82f30306 0x904013894904d6 0x19e2013c97b0d06 0xb2c3428655100e)) (q (w 0x142434381a79146 0x90427182630532 0x19d412d863684d7 0x19ec284868704d6) (w 0xd44219855c84d7 0xcfc3108085099a 0x66c22782150096 0x51c0a0814310c2))))) (q (q (q (q (w 0x69c33a40858ce2 0xa64013897b010a 0x1e5a0d3c68312e6 0xb7417d86870806) (w 0x157c1fb83be852f 0x13360c5881a8867 0x25ec41a80850ce9 0x19c41358861040e)) (q (w 0x2161208265004e 0x1a1a17bc68105ed 0x99404282f7034e 0x81c120883504c6) (w 0x66c02a862110c2 0x18dc01386710282 0x2160fe814304d6 0x19e434383a70865))) (q (q (w 0x7ec04284e501da 0x20e40638241106a 0x9c2042c67b04d6 0x21433f40ed852e) (w 0x31c12080ed0316 0x21633d826b1072 0x119c33f84cd0cf9 0x9ac41a808508ca)) (q (w 0x19c44bd86830482 0x4b43754085804e 0x25d414c863701db 0x11c27386750d0e) (w 0x116c22b82f305f6 0x62c41a883904e2 0x11e4bd82410a16 0x12c197833f06a1)))) (q (q (q (w 0xe9c0cd83b7089e 0x11940a381410286 0x11c33f867b0cf2 0x25ec3418085013e) (w 0x10aa023c0270ce2 0x12b42684085891e 0x50c430844d040e 0xe9c33c4141828e)) (q (w 0x143c0d3c4e10287 0x51c0a284b70d0e 0x51428681a683f7 0x10fc34341a7828e) (w 0x13841de850f07ee 0xcfc0d384ff074a 0x51c0a281fb08aa 0x119433f84170a16))) (q (q (w 0x119c33e85050cf6 0x1a0c4bd80270ce2 0x25041d941a78482 0x19e429083a703fb) (w 0x10d40b5832f037e 0x1a143d1849b086e 0x11c340867b034e 0x19f420b897b0a0a)) (q (w 0x19c4232867f08ce 0xefa0d3c683004e 0x25ec269426b89ae 0x19c40d38861040e) (w 0x1ffc3434297804e 0x13841de850f07ee 0x7ec22a833f0286 0x126c20b81bf0d0a)))))) (q (q (q (q (q (w 0x19fc2858877093e 0x51414b848f0282 0x11c4bd81470d02 0x19ec0138671034e) (w 0x11e02a80e6804f 0x1f8a0a0c4a10ead 0x141c3f7414382d6 0x57c0d24145896e)) (q (w 0x69e24b8534828f 0x253a0fdc18511d1 0x1e4214bc505057a 0x5840d542bd85ea) (w 0xbde122827082c3 0x18dc01387eb0ce5 0xa643c240278cf2 0x10ce2ec8346874b))) (q (q (w 0x134a21fc29910c5 0x1284269445b843a 0x135e19385e8899b 0xdb22e5c3270bc9) (w 0xc9c20a436d864e 0x179648c863e882b 0x22da2f4c4611085 0x245c31f462188c2)) (q (w 0x195628088e68c6f 0x255a085c13b0215 0x138c3ac467188fe 0x7ee23981fa8ce7) (w 0x1cda33ac4611139 0x4bc106467987c2 0x19ee1b487b8841b 0x239233ec50911b5)))) (q (q (q (w 0x140c0b9467f8a0e 0x1a06276883282e7 0xe6a341c1c30f4d 0xd9c33f439b8a12) (w 0x15c61f085708cff 0x1a1623284670e15 0x18ae31584610c59 0x1eaa316c15f1155)) (q (w 0x2ac43546878826 0xfcc49c470b804e 0x1d6600988be8e6f 0x95a3c2c4610d0d) (w 0x13c0cd415782ae 0x9c485479182fa 0x1e9e1f9865a8f2f 0x1dbe28f83ed0edd))) (q (q (w 0xf021c0c3810a89 0x17f23d5c3af0196 0x142427f45fd8e1e 0xb5c2a247b98a3a) (w 0xfbc2fe47cf8946 0x259442847db87d2 0x101c3ce84bf03ba 0x1d1c29f84a10bfa)) (q (w 0x147438788cb0fb6 0x1f8e01a817e8fb7 0xa2a3f5c0cb077d 0x3be28c80ef023e) (w 0x1e7a28cc4670d41 0x1cd41de80cb0682 0x1f241d9479f804e 0x843d047ff87c2))))) (q (q (q (q (w 0x9c1da83b30a6e 0x15842c080bc8f43 0x70c0ae481b804e 0x20e61f884109067) (w 0x209a41fc4090821 0x4dc47e48438312 0x14541fc854c90c3 0x33c201826a90c7)) (q (w 0x33c1fd83be90d7 0x22de2f0834690ef 0x24b22a4c2390a91 0x9c07548bf819e) (w 0x2066013881881d7 0x1f2a42cc02710b1 0x9c2b047cb804e 0x2601380088ac3))) (q (q (w 0x15ba2b2c0270ac9 0x9c2b3456f804e 0x15b6013856c8acf 0x16c22d7c0270b5d) (w 0x9c2d545b1804e 0x15ae013856a8b57 0x215a2d3c0270b4d 0x9c3b04857804e)) (q (w 0x234e01388d28ec3 0x21d20dbc027036d 0x9c05f4875804e 0x2236013888c817f) (w 0x1af2457c027115d 0x9c4b046bd804e 0x236e2b685ae804f 0x48a472c2130ec1)))) (q (q (q (w 0x54434948e780de 0x60c0df48e98dfa 0x13b427c852104ea 0x23f62b0857291f7) (w 0x15b42cb490b80b2 0x1624454491582b6 0x22a62b685670b5e 0x245e2d5859f02fd)) (q (w 0x25ba48cc3ff0aa5 0x24b627088570792 0xd7a49cc4a10991 0xe744b149418ade) (w 0xe0c47087ef07a6 0xb3428187570e9e 0x1424466864d11de 0x1fbe24d84d28e9f))) (q (q (w 0x6921bfc37f0701 0x197a014c1a90052 0x7c48a4381815a 0x1f9a477c25304aa) (w 0x3342b34915825a 0x255e046881a929f 0x1ec24b0c1e90965 0x1b9e13786e70306)) (q (w 0x1ec61f280b90fe9 0x1fea2afc7830abd 0x142c49f47f5854e 0x24fe201896a8ff7) (w 0x15a24b5c22f0d35 0x119c4b5496f82a2 0x121c24484c892e3 0x1234280854092e7))))))) (q (q (q (q (q (q (w 0xbd43944975890e 0x25f6235845692f7 0x25fe2f385db068d 0x121c24685030a81) (w 0xb7441688d69303 0x260e1b3836906d6 0x25d41ed896f0bf9 0xdac1b483670a8a)) (q (w 0x260c4bd496f890e 0x18be02a862e92eb 0x25aa4bac9750e49 0x1bd435980b512de) (w 0xdac4b1830f1302 0xc3e4ba836706d2 0x25ca4b5c12b01c9 0x2d4071496f88ee))) (q (q (w 0x1c3e4b7870e92e7 0x1234244830f11b1 0x25be317819e91b3 0xd9c1b4836b11ad) (w 0x9c40c7827292eb 0x118c103896e92f7 0x1bd24b7c69b0e1e 0xb2c04f86691016)) (q (w 0x9860a4826104ca 0x90413b818f04e1 0x9844558724831f 0x138c4b782410292) (w 0x110418781bd031e 0xda41b5896312ea 0xebc446418f86ce 0x1cd427b83bf04ae)))) (q (q (q (w 0x5f413780c70806 0x19d41bb819902ee 0x118c18782070f0a 0x5444ba88d90e52) (w 0x63c359869b0e1e 0x25420c7c22f0e42 0x67c0bb81510fa2 0x141c2ab41bd833a)) (q (w 0x19a62b788b684c3 0x233a387c50f0a65 0x11c438c47258b62 0x142c38c47d1831e) (w 0x52421b48b7831e 0x1acc11b84eb0fc2 0x254c063827704e6 0xcfc38184870dea))) (q (q (w 0x122e245848908aa 0x17f44b8862f0379 0x81c34d88b70916 0x63c38c87d1061e) (w 0xda41b589630e42 0x10d20c7c22f06ce 0xc120dec437005e 0x4b43cd430f85ce)) (q (w 0xda6069856e86cf 0xc2a1b5c24104e1 0x734215448b825a 0x2d448a462f8392) (w 0x1ace47e80568d37 0x16aa38cc1c90619 0x14ca390c1590b26 0x25b23e8c51107ba))))) (q (q (q (q (w 0x14242aa88b787ee 0x1c0c244848d0dea 0x21640cc448d8c9a 0x233e097830c8deb) (w 0x1c0a46cc531036d 0x19340c786c904b6 0x63c2468728831f 0x123605a83b4831f)) (q (w 0x962326c50f0a69 0x2d43c646c98292 0x1ca60a882528e07 0x23f621689010851) (w 0x3b2480c23904a5 0x11240cd496f8552 0x534107819e92e3 0x18841dd895c92eb))) (q (q (w 0x2d412c49818826 0x32c05280e29307 0x54c199842c930b 0x5f41a185e882a7) (w 0x26261ff835e930f 0x63c2438489099d 0x121e13d884e831f 0x122628883c70a65)) (q (w 0x144606580d10add 0x1e1a299c42704a5 0xb842d7498b865e 0xe9c3ff498d85ca) (w 0x26461c9835e931f 0x1132492c3f31249 0x7c4226499389aa 0x344071499583d6)))) (q (q (q (w 0xfc0ce4997809e 0x266e1a380371333 0x494097890d0c3d 0xc34155898c921b) (w 0x267e01e8956933b 0x18fc1d38735077a 0xc2c07d83049343 0x1cd41c883c09347)) (q (w 0x9ec0e485ae934b 0x6740cf856d03d6 0x36c068830b061a 0x1c640ae49a781b2) (w 0x3760ce819901ba 0x14442b783430781 0x67401989528e33 0xc120bec17d0686))) (q (q (w 0x26a62dc828304fa 0xcc41d986710851 0xf041c883cf0bce 0x2cc1d389a70e6a) (w 0x26a42708485014a 0xe9c38c856d0ace 0x104c0be80a50166 0xc3413d88d882fb)) (q (w 0x3644ba817b0616 0x248431b893b0bd2 0x5f419186df1106 0x22d41d9417d815e) (w 0x16b427046378662 0x1f6a2d6c485036a 0x1c4c38a85030a12 0x17a41c984b48fb7)))))) (q (q (q (q (q (w 0x222c33a81931076 0x22d644c86090c26 0xf6c24782d90a89 0x220c49d865d0dca) (w 0xd7c1fc88b291b3 0x20ec24084af0b5e 0x22d444586750326 0x83c38c856d0c12)) (q (w 0x2bc46c89870412 0x104c31b80a50166 0xe5c41d488b874e 0x10b42f3879f0326) (w 0x16bc43f83b107ba 0x104c104820f074e 0x29405985670ada 0x2cc1d380090b5a))) (q (q (w 0x17a245ac413014a 0x22d4191832111da 0x104c4c386371116 0x2692445c249074e) (w 0xa0c2f3830701b2 0x21fc14f84e107ba 0x15b42b385af0a26 0x36605280b3074e)) (q (w 0x227a46cc4b50899 0x23c244fc79f0682 0x23b61ff83bd0726 0x159c2d6889f0bcd) (w 0xf9a44fc3a70012 0xf9a49dc5bf0bea 0xef428883cd0bee 0xedc1ba83210782)))) (q (q (q (w 0xf9a4d2c3a7076a 0xd641a349ab86b2 0x4cc2f085f707ce 0x38c07380d10a22) (w 0x26b619f83510096 0x222c124817d1229 0x13c4cc417d922a 0x222e288856f0782)) (q (w 0x26661e08391068d 0x26624d7c4830b59 0x15bc2f0896d019e 0x266605280b3074e) (w 0x26644d8c04f117d 0x107c14f85349333 0x3642d5819b09aa 0x242ce89af0302))) (q (q (w 0x36c06885670aca 0x83c05280b3074e 0xf7446840d98412 0x23464a38998883f) (w 0x36400489af134d 0x29405983a701a2 0x5f446840d98ae2 0x21dc1af417d922a)) (q (w 0x18dc06783c10682 0x1a341d384130e32 0x96c35048d18d32 0x124c29a49998e8e) (w 0x26d601b88be9367 0x1cd41e083910cd2 0x2cc1d388d1019e 0x5f448a868d014a))))) (q (q (q (q (w 0x2cc1c8866882fb 0xb344ad48d1814a 0xa0e14185b892b7 0x66c0cf81e30301) (w 0x22ac01680c4936f 0xf6c208402d9146 0x4941d383b5018b 0xf3444f80cb01c2)) (q (w 0x261c4b683f70492 0xe9c209863702a6 0x29443b889e9373 0x261c0a986371372) (w 0x26e612483a70826 0x26942f883910b75 0xedc1ba83cd07ce 0x38a4d2c3a7076a))) (q (q (w 0x26ee288856f009e 0x17641e08005068d 0xd7c2de85111376 0xf3436389bb8802) (w 0xe9c1da83b706ea 0x223c0a488aa937b 0xdd41e689bd1376 0xe9c1db8333076a)) (q (w 0x1c9c16e884e937f 0x17e40c6882712a2 0xb2c12f80c30182 0x524120880b0cce) (w 0x120444787230e2e 0xccc4df89bd1376 0xed41db83cd06ea 0xfc0cd45f9874e)))) (q (q (q (w 0x34402783c11377 0x167406d89b6937b 0x26f446885650782 0x36e05280b3074e) (w 0x221e281895b110d 0x138413e85b710f5 0xecc21384210a72 0x97a2dbc3c7079e)) (q (w 0x130c1d080710586 0x10441f883eb10da 0x1c3c367812b0c4a 0x27c1fb83b1084e) (w 0xcfc057865b0292 0x39409283a70782 0x14d2038c18f032e 0x2324141827b112e))) (q (q (w 0x143c44085af0966 0x3141d943a1829a 0x3940928071018b 0xd7c288888b032e) (w 0x1b1436380b307ee 0x36c0a685b70ae2 0x9242fc80af014a 0x221c3668401074e)) (q (w 0x36c0a480af013e 0x25b44dc817d0bf2 0x182c1d083e680e3 0x16f42f1888b0be2) (w 0xfe41ff835f0b76 0x2bc1d383b1118e 0xe8606d80a50166 0xe841d984270e1d))))))))) (q (q (q (q (q (q (q (q (w 0xe862b880db074e 0xb2c164839b0cdd 0xfdc0c7824104be 0x52445083a10292) (w 0x17e405780db013e 0x25b44dc80710492 0x252c12f407182fa 0x10b404f80af0292)) (q (w 0xc8419386bb076e 0x1c60be83a700e2 0xd7c2bc812b00b1 0x26141e080e10722) (w 0x244c018889f0196 0x924165813d04d2 0xf340be868b0836 0xccc1da837507b6))) (q (q (w 0x25b434c83a7076e 0x36e20980710d1a 0xf020b9c2cd02e5 0x33c2de80310866) (w 0x36c13484011226 0x202c32b82cb027a 0xf6c1ba81730d3e 0xe9c1da83b7079a)) (q (w 0x1a2c34c868d0836 0xc64b6817d00e2 0x157409e82930211 0x63c20d82cb04be) (w 0xc404f80af0cae 0xc6038817d0d16 0x1c609e83f30821 0x1fba06dc5f107cd)))) (q (q (q (w 0x1cdc38a410988ee 0x181428981a682fb 0x9a61ee85bb0ec2 0x602149c5130a69) (w 0x20cc0ae819d035a 0x16944db4433936e 0x11241c9835f0987 0x16de19087968abb)) (q (w 0x17e62dd826901b5 0x1c34305c47706a1 0xe4402580530f4a 0x33c1e080e3067e) (w 0xf34197832106ea 0xc41d383b5076e 0xfcc36646bb92da 0x15bc41989bc8e6f))) (q (q (w 0x26f243dc5991116 0x26bc2ca800902ba 0xb643a34887835e 0x196c36686cf0a0a) (w 0x9fc090489f8d86 0x234c03782df060e 0x146c27048a18412 0x3744d4827b088e)) (q (w 0x165c450830d0616 0x1542be856d0cd2 0x4b445f8875009e 0x221c1af83e1113e) (w 0x248443d83c1015e 0xe9c12480b3014a 0xe441e3840307b6 0x1aec067896d0782))))) (q (q (q (q (w 0x67a28dc3a70062 0x144c15b81c9038a 0x266a443c7ff0a76 0x16541a189bd1066) (w 0x17842e085c50ac2 0x1cdc44f45c590f6 0xddc44347378cb6 0x182a443c3a70766)) (q (w 0x1cdc443860b8096 0x1b0c363835f0b8a 0x248443d83c1067e 0x21dc1d9832f0492) (w 0x5f433745c5874e 0x22542f6417d8e5e 0x9ec223885909c2 0xc3418580dd1352))) (q (q (w 0x15f402a88771142 0xcdc1ab812d10ea 0x165c43d85d50766 0xf0402786690ada) (w 0x248405280b3074e 0x100c2e288bf0492 0x2cc05780310a36 0xf041c886bb014a)) (q (w 0x146e4b683a7019e 0xb2c09e82f50631 0x6722e2c6630e2a 0x19ba39bc19b1066) (w 0xb2c3b948879122 0x17142828887113f 0x2bc04f83f70806 0xc44b686bb0a36)))) (q (q (q (w 0x171600d87968a37 0x38c1c8801b0f49 0x6c07346bb8782 0x1cd41e686ba918f) (w 0xe9c1da83b706ea 0x1a34489c0cf0d77 0x252e28d80310d32 0x1a54197860b117d)) (q (w 0x33c1e0833f0062 0x182e28d868b074e 0x1a341af89b50add 0x1a2c1e083910d32) (w 0xb644cc495b878e 0xf6c4ad83e10d3e 0x1a54282860b0766 0x195c05280b30062))) (q (q (w 0x33c39a894b015e 0xb6628d868b074e 0x27c057889f0cad 0xc434a85051296) (w 0x1c7a018c51b05b2 0xb6613a850b0a12 0x22cc469899d0615 0x182e22485528a37)) (q (w 0x126200ac0130029 0xf9a44fc259039a 0xe4c3b0435d86ba 0x252e19188f11162) (w 0xfdc067880101c1 0x25b41d383b507b6 0xd7c4d8856e92b7 0x21dc35886a5130b)))))) (q (q (q (q (q (w 0x13c40080e49333 0x266431b841311a2 0xfcc06783c10722 0x1f041fb83a70d6e) (w 0x200605a86a5014a 0x34406c88b5134d 0x3662b880a5016a 0x26f445ac56d0b71)) (q (w 0x21fc20e842709c2 0xf1c1e784890766 0xf041c88985074e 0xe9c400857101b2) (w 0x2d435886a5014a 0x20061d3887681b3 0x156c18d84c5057d 0x1abc10386b905ea))) (q (q (w 0xd7c38c888b0742 0x33c1e083911002 0x4f403886b70ae2 0xfdc1d380d90d46) (w 0x1ac435280a50f82 0x14fa06cc18f016a 0x100c35c851d0e82 0x1adc28087c107e6)) (q (w 0xe8605a80d90d5a 0xffc287898f06bd 0x216406e474187f2 0xd1c45088950b2e) (w 0x1541f0857d0ada 0xf041af8875009e 0x21dc09688bf1186 0x21ec2f080cf0802)))) (q (q (q (w 0xe841d380a5016a 0x25b406c86b10d46 0x256c01880b50d4a 0x3c008801481bb) (w 0xc6c0e8816e802b 0x12f414c843b001e 0xcbc1bb853908ee 0xd7c1b783e10766)) (q (w 0x1434291840110ee 0x15642ad84e509ea 0x1ae409e82f50a12 0x1ab403886b70e82) (w 0x36443d83f70f82 0x1a9435883a7014a 0x256c05a80dd12da 0x26da06cc18f0062))) (q (q (w 0x169c1cb859d0896 0x66c0cf81e30ec2 0x226c08b80e281bb 0x25b406c80b300a6) (w 0xa940aa825881b3 0x154c1e4899082ab 0xe862b6898d0aa2 0x2006025847106a1)) (q (w 0x23c439981f11295 0x2d448a868a90f7 0x222e01880d90d12 0x8ec209831f1349) (w 0x1642b783470262 0xf0407180e1006e 0x179c2bc85110bb6 0xed41ba83ff06be))))) (q (q (q (q (w 0x2d41db8333079a 0x24ac32b431f874e 0xbd442d869f1016 0x1a3418f86a10a12) (w 0x2d41da83db0d32 0x36401883a70d12 0x244c445896d07ee 0x1a2405a86990d1a)) (q (w 0xae2018c03101b2 0x201431e431f835a 0x263232bc0310792 0x3fc02b830512ea) (w 0x15e4469851b026a 0x22cc31f835f0bc6 0x1a3615689b281ff 0x142c13b82dd1231))) (q (q (w 0xef41a086c50726 0x34c2b7835f074e 0xf406380310c7e 0x222e19983a7077a) (w 0x18fc2dd80ff01b5 0xe4c173891881b7 0xc444580db81b6 0xe9c1de803d06ea)) (q (w 0xd1a07fc3330e6a 0x15bc2ed80911182 0x143c1c9835f0bce 0x1a8a445c03d11e2) (w 0x195c44580ff01b6 0xed41ba80310c7e 0xccc39a83bd007a 0x194206dc3a7076e)))) (q (q (q (w 0x18ec3298635124e 0xc41ef83dd01ff 0xda61b4835e8caf 0x155a450c03d0c7e) (w 0x25543db84f50f06 0x19242838471096e 0x194c4508341031e 0xcfc1ba87350062)) (q (w 0x36c32b8333077a 0x36e1d383b5076e 0x1b3436787511081 0x63c4204657831e) (w 0x228625089629083 0x106c31d81730ca1 0x211c32941738062 0xf74445863b11a3))) (q (q (w 0xc431f80db02e6 0xf6c1de8735018e 0xedc19983b506ea 0x242d640db874e) (w 0x121424184e10122 0xc431f833301b6 0xe9c1de803d076e 0x111427040db8e6a)) (q (w 0xd641e48863068e 0x10cc09a805682e7 0x1e941f383410a36 0x16642bc85f302e6) (w 0x174c2e7859b0bae 0xcdc04885cd0baa 0xf41ba863f0f2e 0x5ce39a83a7077a))))))) (q (q (q (q (q (q (w 0x422219c47709a5 0x6c011819f040e 0x5ce323865102e6 0x16940cc84490301) (w 0xe4c29a835f0396 0x143c0d6820f055a 0x5cc1ee887b11e2 0xf41ba863f1166)) (q (w 0x5ce39a83a7077a 0x191c1ed80870ca1 0x16660b986530af3 0xf431f80d30f2d) (w 0x16b620389628b37 0x134c41f8411093a 0x85430f813b08ee 0x6c011819f040e))) (q (q (w 0x166440586350b36 0xef439a81730ca6 0xed41db837507b6 0x25fa0b9c647074e) (w 0x1e9400d802312e2 0x19441ee88f10726 0xdd41ed863f1262 0x1cd41d383bd007a)) (q (w 0x18f446886470c76 0x1cd4063863b02e6 0x5ce1d383b5076e 0x1adc35c80870d59) (w 0x111c261836c8b33 0xa7c2fc436d8336 0xa4a261c3dd0ec2 0xc40b9459b853e)))) (q (q (q (w 0x36e018864b01b6 0x1d820b9c56f0741 0x194a1d0c34102f6 0x173e31d86510e9e) (w 0x1162139c2f504e5 0xf8c4a045d7831a 0x67a2f9c0b707be 0x18f22fcc017003e)) (q (w 0xb9c305474f8062 0x83c2d5859f136e 0x7c2fc819b0412 0x1baa305c03d002e) (w 0x182c4ab80fd0206 0x18fc3a788b11166 0xef401e80db0062 0x237a081c735074e))) (q (q (w 0x26843c58017003e 0xf6c32b83e50482 0x182e3678735018e 0x3fa32bc2410f15) (w 0x195c39740ff8a52 0x1c9c0a984c28caf 0xb643c58341088e 0x195c1f081770482)) (q (w 0x824107817701fe 0x5c00f85f90336 0x1cd4063863f1342 0x15a07fc3a7077a) (w 0x604469819d0102 0xd0409182e305be 0x26bc2f9838b072a 0x15b400485750b3a))))) (q (q (q (q (w 0x3f408080f90aca 0x23431f80ff016e 0x1cd41d383bd007a 0x121424184e081ff) (w 0x40c07f860a8203 0x23c2081c0db0062 0x19441f083dd0aba 0x66c01e863f0c96)) (q (w 0x36c4d08017003e 0x1cd41d383bd0492 0x36c04f88a30062 0x203a16cc2490206) (w 0xf9432883a70762 0x36c018810305b2 0x4a428d41038492 0x2342b6864b0c7a))) (q (q (w 0x40c1d9802112ae 0xe9c1de803d0c7e 0xc412480db0e6a 0xad40f885aa85b3) (w 0x201c47887330546 0x146e10585aa856b 0x92406d809f1145 0xad432842d985b2)) (q (w 0xef401e85670c96 0xb6431f8735074e 0xef4010803d12ae 0xe9c39a808d0766) (w 0x92406d80310c7e 0xa9412c41038206 0xbfc3f242b58296 0x8c12b8259033e)))) (q (q (q (w 0x1d7c32342d98036 0x9540a8855d8532 0xb640b9823b04ae 0x18fc1db8375056a) (w 0x1cd41d383bd007a 0x182e1ed863b0c96 0xa940cc81ef0b55 0xb9c182855304a2)) (q (w 0x2a42b3856d11a6 0xed232bc63f0176 0xef401e86570c16 0x18ec3258735074e) (w 0xb640b9460b9166 0x5ce1db82b506ea 0x40c018860b0c79 0x52c0e2825885b3))) (q (q (w 0x195e28b88728c17 0x1d3e30588850b55 0x15441c9851506bd 0x18bc2e248078aa6) (w 0x95c12c819f09ba 0x201c17585ab0296 0xedc1ba86570e9e 0xf42b78567076a)) (q (w 0x18fc39a83a7077a 0x14541c9893a8e9f 0xcda407c5510aa6 0x1fd4407898d0ba6) (w 0x40c018863a8feb 0x54444f86768207 0x17543048337107f 0xef401e863f0ade)))))) (q (q (q (q (q (w 0xedc1ba85290e6a 0x962439c3a7076a 0x21cc0a783330aba 0xf6c1db873501a6) (w 0x26da2aec3a7076a 0x54433a86491002 0x191c0a8842f065e 0x16741f982d30ebe)) (q (w 0x18fc05480bb0aca 0x2e431a8925091e 0xf419f80310aba 0x10be39a83a7077a) (w 0x1a9a2aec18f0fb9 0x10fe1d9868f087e 0x1aca3eec18f1029 0x10bc16c48018102))) (q (q (w 0x1fd436642d98206 0xed41db8375077a 0x21ea217c8b1074e 0x95421783dd0542) (w 0x5440a5874f0476 0xdd41de863f029e 0x22c41d383b5076e 0xf74158887a885f)) (q (w 0x8ec11c81730d9a 0x22c4217825704b2 0x1cd41de803d0c7e 0xe9c1da83b706ea) (w 0x10be069873482e7 0x1fd624088f10e45 0xe8447883df0571 0x167c2e089b70892)))) (q (q (q (w 0x78c30585ab0ad6 0x9640cd819f0472 0xf40a7801b04ae 0xedc1ba8735077a) (w 0x1d3a224c3a7076a 0x5cc17e8449085e 0xf420b9c7f50c7e 0x4741c985e707ba)) (q (w 0x143c39988f10ffe 0x2ec05485670ca2 0xef401e863f02e6 0x40c3fa8735074e) (w 0x18ea081c03105b2 0xe4c2f1411d9146 0x13643f2854d0506 0x167c4db41739162))) (q (q (w 0xa0e0cd85ab0742 0xb6628b827b0aa1 0x11ac25b841712a9 0x53c0a8879687a3) (w 0xf4217c3750c7e 0x834359819e8893 0x159c2b685ab11a6 0x239a28bc03d0c7e)) (q (w 0xa0c2bf83590796 0x234c10a82ff0602 0x6c0cd819f03c6 0x95c12c82390a2e) (w 0xdd431f82b50892 0x14c424c42ff807a 0x18243cb86770c5e 0xed41db83750ade))))) (q (q (q (q (w 0x1cd41d383bd007a 0xc0612b84dd04b2 0x17041ef83dd0571 0x182c0f1856b0506) (w 0xc0400d819b033e 0x10bc12b82590472 0xedc1ba863f05fe 0xe9c1de803d076a)) (q (w 0x174419b42ff8e6a 0xc061ba83e70bea 0x10521acc5e309ad 0xcdc3d285cd0682) (w 0xdd4180852f09c2 0x15c1d180808603 0x34c17f4415833a 0xaa439142ff8e6a))) (q (q (w 0x9cc363808710f2 0x19dc28482370e1a 0xbfc23f87270202 0x1cd406383b507b6) (w 0x40c01883a701b6 0x1acc097830281b7 0x234c2d5819d05c6 0x9ce31f856d0ace)) (q (w 0x111c13982df0515 0xf241e584e109ae 0x18fc054856d074e 0x93c0a581510176) (w 0x216413942ff84a2 0x21c32942738c7e 0xd5c1ae442f8c8e 0x1126284827886bb)))) (q (q (q (w 0x1e0a034c18f00d1 0xf742f3457f831e 0x84428d45c187c2 0x146e1f986628423) (w 0x174624d84770871 0x93446981cf04e5 0x182e31f856d0472 0x31c12982370f15)) (q (w 0x1d3e0cc81770e6a 0x8440f186b30335 0x1e0e31f85670b56 0x6023c5c2a11201) (w 0x1f960d882811182 0x1fd616f82e30b55 0x1ac0f686b30339 0xa7407b85ab0246))) (q (q (w 0x159c3fa81290606 0xe5409143038c7e 0x3e607e80f90be6 0x3f631e88470c75) (w 0x66418282e30301 0xe5611c824d11a6 0x1ffe25a89930515 0x82446981110cd2)) (q (w 0xc1418383530326 0x94417f87f507ce 0x15b42b3814b049e 0xd74309808d0176) (w 0xf431f80270bee 0xd4c4d542ff8172 0x1384126830c902b 0x6643598447025e)))))))) (q (q (q (q (q (q (q (w 0xa2a439c63f033e 0x234c3fa829b0472 0xf241e58873041e 0x21ee31f856d0ace) (w 0xa9414d88d30de9 0xdf41bd860b04a6 0xd742b6887b07ce 0xbfc31f88150cd2)) (q (w 0x9c2fb80b9074e 0x18fc046803d0176 0xc1414988d285ff 0x14a443c87f5092e) (w 0x52c1ca82528527 0x21e41af83410526 0x14a4154841f07c2 0x18242b6856705fe))) (q (q (w 0x2ec2b2859d004e 0xa4e31f808d007a 0x22b415482a50931 0xa4c0a8868f0d4e) (w 0xf401386090762 0x4443ff42938c7e 0xc1418381b10326 0x93c12887f504e6)) (q (w 0x18fc04685670296 0xa9414d851684e7 0x9cc305825305ff 0xd5c1bb83790cd2) (w 0x23405d879706a6 0xf431f80270c26 0xe54469887284e7 0xbfc12984d90472)))) (q (q (q (w 0xecc1398151111e 0x16742b683a70526 0x23401e80bb0aca 0x7b409142738c7e) (w 0x794091429383d6 0xbfe149819903ce 0xbfe17f82ed11cd 0x1ac20a811503e5)) (q (w 0x15942ba819d0d66 0x4e409143578c7e 0x79e10881e703ca 0x18c2c685ab06ae) (w 0xd5e31f85670af6 0x65c1d1807d0431 0x3bc1458115082a 0x111c22283570362))) (q (q (w 0x18c1e483cb09c2 0x159c2da857b07ce 0x205433485650aea 0x202077c63f007a) (w 0x1acc03581f3022a 0x79c035c63f033a 0x16ac07884e1088a 0x16342c485ed10b2)) (q (w 0x79e31f803d0ace 0x46c08888010339 0x18fc270828b088e 0x44c03f41f3807a) (w 0x20c037407f8272 0x11340ca807f0246 0x15f40f984d50512 0xf433485670b1a))))) (q (q (q (q (w 0x672037c1b10c7e 0x20427086b3088e 0x1bc08a811f050a 0x18fc01e8669096a) (w 0x6c446c406f8362 0x454088828a8107 0x47c08d828a8223 0x135410c811100fa)) (q (w 0x1bc0c981970106 0xdcc037c1e70362 0x944077835506fa 0x184c2f7814b049e) (w 0x205433485670b6a 0x23431f803d0bee 0x21643c1819880fb 0x12540e740838c7e))) (q (q (w 0x3ba03cc07901df 0x1acc03c812300ea 0xbfa03ac63f033e 0x1d403cc2110272) (w 0x93404181ad05da 0x16342be85c90472 0x18fc334864b0ace 0x84413d812280eb)) (q (w 0x1acc0cc807b00ee 0x94c270836d088e 0xf9c1e483cb00ea 0x2054334864b0ace) (w 0x1e40e740758c7e 0x8e412680f10106 0x16342c4857d0b92 0x1e6325863f0ace)))) (q (q (q (w 0x71427084470331 0x48a077c2b90bda 0x66403bc07b00ee 0x13841b684470d66) (w 0x1ee140827b04fe 0xdec03c825301de 0x1f403a835506fa 0x18242fb88150cd2)) (q (w 0xf404685670b86 0xa4a03ac64b0c7e 0x1634035819500fe 0x22a2035c63f0ace) (w 0x1ac10881e50272 0x138428980f10b56 0x15ec0a5824f00c6 0x2342b3858d0b12))) (q (q (w 0x256432440638c7e 0x8440cc817708ee 0x191c3258567067e 0x16744db86b30ca6) (w 0xe9c1de803d0aca 0x18c3c5863f0e6a 0xe2c1c9834109ae 0x1d41f083dd0b82)) (q (w 0x2ec2b68567004e 0x192c01e863f011a 0x1cd41d383bd04e6 0x14ec03740638172) (w 0x184c0a5824f04a2 0xf433485670b6a 0x3ba035c08d0c7e 0x159c2e180830562)))))) (q (q (q (q (q (w 0x1e4129807b0c7e 0xddc1bc866900d6 0x1e5c1a9835506e2 0x2ec01380630766) (w 0x192c31f808d007a 0x1cd41d383bd04e6 0x14c440a40638172 0x1a3c34386a70cd2)) (q (w 0x17dc05d80b90762 0xc7c0c0406b804e 0x1acc10881990e9e 0x194c0a885c3136e) (w 0x15942ce82730c96 0x18c05c80bb0ace 0x2341de803d0206 0xc431f80db0e6a))) (q (q (w 0x71c3a7406f874e 0x54433a8083039a 0x18c05d864b0ca6 0x2341de803d0206) (w 0xe9c01880db0e6a 0x93429684e080eb 0x2154108841d0e9e 0x1d44db806f0d66)) (q (w 0x1ac1d9865302a2 0x159c2b2859d0c96 0xf408180630176 0x36c39a808d077a) (w 0x1ae1d380310c7e 0x1ebc0cd80770d65 0x94c3f2827b04fe 0x18c0a8806b0472)))) (q (q (q (w 0x18fc05d85650b3a 0x36c04681030062 0x1cd41d383bd007a 0x1fd446e88d280c7) (w 0x18fc2b685670606 0xaac186406b8252 0x4a44d7806b041e 0x23431f89a10012)) (q (w 0x1cd41d383bd007a 0xecc07f863a8013 0x40c01880090042 0x2603183a701b6) (w 0x1cd432980c701f9 0x2403181030062 0xedc1ba87968013 0xa042f64063876a))) (q (q (w 0xddc29d406b8792 0x1b3404386c280df 0xef4010899e80eb 0x18fc1d387350766) (w 0x1e645186b880ef 0x8ec2b78609107d 0x1e4397407b8666 0xa64364843c80f3)) (q (w 0x191a03ec49b0ebe 0xa343b1407f810e 0x75c27788510f3a 0x140423b85d1086a) (w 0x63c28e882b0936 0xf0401b89ba81b7 0xd7c01380ef81aa 0x3f61d3840107f6))))) (q (q (q (q (w 0x10fc0a8863f0662 0x19440a8888f074e 0x40e201800881ff 0xcbc328807d0c8d) (w 0xe9c1da83b707b6 0x146c06d865280fb 0xcbc05c83f7085e 0x15e41d941118ca2)) (q (w 0x1f432983a70222 0x22b403d407d8806 0x5441da83b704ae 0x1f40a880ef01fe) (w 0xe9c018863f0012 0xae01581d880f7 0x1f628482f510b5 0xccc338823b0add))) (q (q (w 0xed41db867704ae 0x18fc1d3840102a2 0x44625b826081ff 0xd7a089c3f91311) (w 0x15bc32581158802 0xda208dc63f0476 0x95418083c10802 0xf84426811b0202)) (q (w 0x18fc1db83cd076a 0x181c0d3411b874e 0x136412583370ba6 0x135a08fc0ef0296) (w 0xec22883370ba6 0x1e9427083c1072e 0x40412a852f0602 0xf84426811b023e)))) (q (q (q (w 0x18fc1db83cd076a 0xa0c06e411b874e 0x8e415881e30c96 0x9640cd819f09ba) (w 0x40a7801b04ae 0xedc1e683e10236 0x3761d3863f076a 0x14e423f837701f9)) (q (w 0x93c12684d90762 0x18fc07e411b8c7e 0xecc43c811f87c2 0x14a4127824d0236) (w 0x25f208dc0dd074e 0x48e2838417096e 0x53e28482f50ab1 0x2020d3c2510a75))) (q (q (w 0x15c1e081ed022e 0x1e0c4db83470332 0xa8415885af0106 0x15cc2b681a704a6) (w 0x18fc2b2859d0ac2 0xd4c1b8837706f2 0x9c2ea85e1066e 0x40405480bb0c7e)) (q (w 0x3741d883a70236 0x20e05d87a48103 0x174c30384970a75 0x52c1d880bb066e) (w 0x1bc1d380ef04a2 0xec404080ef04a2 0x2403d80dd074e 0x9c08a406f8062))))))) (q (q (q (q (q (w 0x82413440818c7e 0x464186411587c2 0x45608a8117860a 0xe9c080863f0802) (w 0x79409c81208233 0x144c3b080f10416 0xe40ce85cb09c2 0xf0401b803f0686)) (q (w 0xd7c2c7858b01aa 0x18fc2e081010c7e 0xf841e383a70202 0x94404081190802) (w 0xf1c1f0811f0296 0x46c080806f0766 0x2401880dd0152 0xe61d3807b109a))) (q (q (w 0x223c07780fd01fd 0xe9c01c81510ae2 0x1ec00480310c7e 0x1be20085c08073) (w 0x1ee20185cf0c79 0x17d41f381050252 0xa1c13e863f0b7e 0xcdc001801d0b72)) (q (w 0x18fc2f185bb0b9a 0xed41db8375079a 0x240188401074e 0x100c39340818072) (w 0x3760c783f70cfa 0xe400486b10e46 0x34c04a40818102 0x3ac45c409581d2)))) (q (q (q (w 0x67c0bd820f11a6 0x6c00e89b70336 0x4a404a856f0046 0x178c1af893b0b46) (w 0xc431f840106ea 0x241e680810202 0x761d383b5076e 0x1cdc19b85d30b2d)) (q (w 0xe441e080330076 0x25600087a50002 0xdd404a801d00f5 0x4041db83cd076a) (w 0x18fc00480390102 0x166200ec3a70062 0xd0c4cd407b87b6 0x3bc06a88330782))) (q (q (w 0x176405380b70be6 0x178c2de893b0b2e 0x1fc0be4081874e 0xf8c06e808080ff) (w 0xf1c1ed863f00fe 0x5203dc07b0802 0x16641f483ef1196 0x1ae4284818f0d72)) (q (w 0x100401087a4802b 0x36c3ed407f87f6 0xcbc32883f70ca6 0x194403d83b3002a) (w 0x5240774015874e 0x1c3404788b51286 0x27c31f81b50202 0x20627a843480f7))))) (q (q (q (q (w 0x2401884030029 0xbc200ac01d0072 0x63c0df401d831e 0x36e0c78640812b) (w 0xb1a06ec18f0c39 0x63c16140e9831e 0x3c60c787d681d7 0x207207ec18f057d)) (q (w 0x63c40f40ff831e 0x4660c7884a820b 0x20da08dc18f0f45 0x63c007411f831e) (w 0x4e60c781ba801f 0x4a008c18f0021 0x63c3704013831e 0x5f60c7867c8297))) (q (q (w 0x23820cdc18f03fd 0x63c11041a7831e 0x6c60c78848835b 0xe6a0dac18f0f69) (w 0x63c10f41bb831e 0x73e0c78964837f 0x1d620ecc18f0eb5 0x63c2af41e7831e)) (q (w 0x7ce0c787d283db 0x23ea0ffc18f0dcd 0x14a400a418f831e 0x1ec358420b8322) (w 0xec019873680f7 0x3ec090403b8782 0xe4401d40f781ee 0x16042c285bb0b2a)))) (q (q (q (w 0x1400080bd00f6 0x14143d4403b8c7e 0x224432940fb846e 0x36401c863b0c7a) (w 0x4860c8800907ee 0x8460c880090806 0xecc29d837700fd 0x2dc1f282af00f6)) (q (w 0x18fc01c8009074e 0x1ee108819101b2 0x86631f80d512ad 0x99c2ac816b0afd) (w 0x191c12085090a0a 0x18ec04f83f70ca6 0x263c29d850d0532 0xe4004807f06ee))) (q (q (w 0x6441d980d90c7e 0x83c08b407f874e 0x111c26b4115822a 0x234c0ae84e10332) (w 0x45414f82ad0a5e 0xe442e085e30b26 0x206c4ab808f0782 0x36431f8039074e)) (w 0x64400483c70422 0x11587c2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,50779349004306307181355049),(6,1237125),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,415985334364876321050900209705),(14,140200686117036),(18,61661710828967140980301966),(19,15089819494550180372486),(20,1044931881915957381),(21,98967322140813),(22,1139516820744798354),(23,887308094182588581),(24,6198651001501764984857),(28,50779349004302458756177961),(29,9500875809233050509162905273869338672432861585415),(35,184665178586120209),(36,135253286338695),(49,247613700556306142509884555268),(52,140204713033900),(53,15053110685878018875453),(55,980486293957021771605970952258),(56,139103120662685),(58,9408830375071331418176),(59,232760535889618931535023636501),(60,9371815265544851914804),(61,2535600813381726915674932028612629),(62,140204712902849),(63,171523084570021161661996619220924710068245),(64,9261364533069216522436),(65,17614299407965400106087485633599021077),(66,1067410293070250020),(67,140204712960220),(74,12483674284),(95,207993875794555023565875363844),(98,999887083911397444),(108,50779349004302458756079641),(109,9408979018054733373590),(110,127006345101462),(116,139100905914525),(117,103915996954781),(118,69823350931481),(119,3837314625581896466439),(120,106115557138606),(123,2287671000661649170446),(124,144295343889902945677129864974373973278726),(125,1031423830402768947),(126,106115557081245),(127,106114684551325),(128,7181320242),(129,50779570441801882919411753),(130,12953493664),(132,16980418736),(133,923324245609709713),(136,140204511649982),(137,123315119551120691188826178),(138,11419330881029195718060706591116870259337284599812),(140,139101174472878),(141,139100905971886),(142,1139516818529353752),(143,140204712632501),(144,38085627898348852421853225),(145,140203236565158),(156,9335079428127093751968),(160,1148557009576632508),(161,9335097462319832539309),(162,140204712976574),(163,8560104498502420471974),(165,140202699489415),(167,140204511576257),(169,3837377684775725506565),(170,454899300049461268),(171,454892702778163205),(172,10773132750418941878276),(173,10773348923201055662084),(176,8560081978854747472005),(185,2576098779594782961553203148513298),(190,140204712902837),(191,1324083581899038726),(192,1324114368627269638),(199,1139548705978130582),(205,626472017819364788885371011260),(211,1148553159809441964),(214,12953534641),(216,140203236270257),(218,12953321629),(219,307041168527758110209454997532),(221,140202632167596),(222,604186074354943536044875022504),(223,16980123793),(231,9335178535359059845294),(236,106115355779241),(243,981897982156251301),(246,9408965512754617893036),(249,1040433780048076967),(253,1108012515215138985),(254,626473226745202394264494555204),(255,1148522370128224406),(261,76469022671120475678744617),(262,4362461201),(264,4464580488033418608681),(268,26296055164115835592810500),(276,131400163344446),(287,1842004136921817106),(301,69824827367449),(302,106114617516182),(303,103366241058964),(304,1148555359906750654),(309,572017632124526614),(310,619044375591205964699665768599),(311,12752044182),(315,135252682383510),(331,1031430430090764457),(337,68725651234845),(346,292763115857453076),(349,468430992672219143),(350,140200685936800),(364,69825297096763),(379,135252682432678),(391,69823350931504),(404,108311694327940),(405,109411205955716),(406,124804368744580),(410,1459212463857246212),(411,1459221259950268420),(418,1468220762757849094),(419,1468229558850871302),(422,126457663250566),(428,262474119626695511910847709250),(431,15053020595190753755202),(433,112709740839044),(435,69823350833177),(437,135252682383526),(447,139101979844796),(448,702607724915138581),(452,119860458340431),(460,38387453479846891496267846),(464,144296839210555928168030771995941166981159),(466,139102985756733),(468,50583642480708),(476,454914145603756037),(486,52232909922324),(488,140203236565190),(524,15436906723),(527,68725584339004),(537,15839568048),(540,1062977070777794724),(548,1148522370530853014),(553,129757875667111),(557,129757942767785),(579,572025879535263803),(580,68726725271643),(581,35738289045529),(582,414377900465627161),(587,1639370194458083372),(595,76473561146694288360972484),(597,1135037413527748780),(601,1648378493358686254),(609,1393940871248974846132462415720593529950797852),(611,1144045712428351662),(614,139103791849648),(635,51682885394454),(648,15089828501747556081668),(652,9371702663459204046949),(665,4021845109568224796722),(674,139104060407996),(676,382838957635182617),(685,140203706269886),(686,12953551008),(688,1751936540138848260),(689,382835107532316680),(690,1769950938648330244),(691,1787965337157812228),(692,414377898519330836),(693,1751958533056086060),(694,1823994134176776196),(695,1842008532686258180),(696,563007134804648013),(699,3252489),(703,17114325164),(705,3252501),(707,3318037),(713,3252517),(714,3285285),(717,68726725025851),(719,3252519),(720,3285287),(722,3350823),(723,1769972931565568044),(724,1787960941393371154),(725,1783483730447679532),(726,1148540514352070680),(727,1819512527466643500),(728,1842030525603495980),(731,3689691126247949647876),(732,1819486138784964626),(733,14352044320389790793794),(734,14499618272979467206722),(736,119688268305299409180672066),(738,30225949706249592599814150),(739,3350845),(741,218259904036963),(744,139103590449316),(745,3318085),(747,9076843046387410583687),(749,3252551),(750,3285319),(751,3318087),(753,14942340130748496445506),(754,5704802357),(755,14610298737421724516418),(756,544992186539229222),(757,139100369068205),(764,468400752277233669),(765,756685010740740136),(766,1026940575633997924),(767,80273342496852),(768,864771401797632064),(775,1134987379439861884),(778,1143994578694602878),(779,80273342496854),(780,1035908187637710950),(781,80273342496792),(784,544992186538844167),(789,8486529173794392449040),(790,1139516820744937641),(791,468429893160902701),(795,3837377684775725842509),(806,69827377856572),(810,139103590383803),(811,8523595835),(820,30830486412040401280090116),(824,15053034108739421585474),(825,135802303979668),(827,3984965149811403989012),(828,68726255427661),(829,1148556459015700687),(831,140203236368577),(832,9261305965378909757502),(833,563007134804353069),(834,1035953266741813289),(835,3837386693623106936873),(838,563017030409134125),(845,391859901187923993),(851,3837377668281373466665),(861,262473514684107295087332081684),(862,2150098844208105591415719610859524),(873,119860593524856),(875,1044962122311188646),(877,1044962122311188649),(878,130857454837965),(881,80273342496888),(885,69823350931488),(897,382843355748802585),(901,14942159953224739758086),(903,69827377856604),(908,1012666085185398941849200246788),(912,262460819671553603842240454660),(914,33551602663459632861003820),(916,454896551270432809),(920,846776247090651269),(921,69827377741886),(922,51682885672982),(924,69825297276990),(925,292763116058705949),(926,50583374045204),(927,69827377725500),(928,1010197460063806521014512951362),(929,130300450209876),(930,495453140528439366),(931,1148557009576755388),(932,51682885673030),(933,13540387581146570522690),(934,1148557007965823133),(936,1148557007965823149),(937,1049444273005002792),(938,106115624304809),(939,1148557009576886460),(942,106115489931424),(943,139103590645948),(944,262470492037476332793191841836),(946,846776247359185044),(947,1148547662922252463),(948,1139548159443738805),(949,140200484683926),(950,69823350874141),(951,139102919237789),(952,105007722922016),(953,134153036538004),(954,238708374383042582),(955,139102986543292),(956,139101979771037),(957,1040440926672175236),(958,1071984270166769830),(959,139100368904340),(960,104465350074518),(961,144297004714924200850162245816481092780036),(962,4464575992129231691817),(963,47834460618772),(964,139104194724069),(966,382843355748802580),(967,139104999612573),(968,3837386660635610390535),(969,129757942751401),(970,139103791587497),(971,30225949706249592599789572),(972,106114214838408),(973,69823350833184),(974,1148557009711120606),(975,1182079707477549035912689670677829907248103428),(976,1393962650317358500624415881583126218140696582),(978,262473514794756239832709087236),(979,1139532214645030940),(981,47833453633555),(982,604186074354943536038968729682),(983,3837377660034230853670),(984,562996686692458525),(985,563017029805154357),(987,15973810349),(988,9408979022453182972082),(989,140204578291884),(990,562985691106377760),(991,1067421839351357493),(992,810733700538114069),(993,130300517498972),(994,106115489980583),(995,83015275585556),(996,563017029805252677),(997,17282012711237326575327518455906025508),(998,134153036538020),(999,139102986346669),(1000,68726725238869),(1002,4612172464368527114300),(1004,7084401004151520624668),(1005,1026920229299519588),(1006,16980123808),(1007,1098977826827509908),(1008,382835108740366361),(1009,1324083581899038729),(1011,47830903496724),(1012,414377900465430553),(1013,423386199231766547),(1014,1126004373065261210),(1015,139103792046256),(1016,88516524711956),(1017,238708374114467845),(1018,1783483730917580844),(1019,454896551270359060),(1020,1040437078246555688),(1021,127005539770518),(1022,81919790981202),(1025,69827176415297),(1026,69827176357953),(1027,1010197459362776192571587182654),(1028,1148547662922703024),(1029,562997787881611284),(1030,4058752127208035762198),(1031,21104009714348093806178778924079104028),(1032,562997787881611289),(1033,14942340133497879494722),(1034,1567320846287626268),(1035,562996688168656916),(1036,314470321470415540720478142508),(1037,163423802254450952530827460612),(1040,9076838540034976899143),(1041,139654889177183),(1042,106114684674208),(1043,140200686010534),(1044,9076843046387409870919),(1045,139105000005820),(1046,69827377684542),(1047,140204511650014),(1048,15973785776),(1050,135255970693295),(1052,122059549311133),(1053,495453140528439334),(1054,127006345175190),(1056,140199880654998),(1057,1148544911525953705),(1058,69827377684545),(1059,140200686035094),(1062,562996688168853533),(1063,69827377872958),(1064,1148553159809417388),(1065,1148555360443547711),(1067,262473817100029646078455365636),(1069,1148557009710989502),(1070,38387453542906633537437732),(1071,1148555360442638431),(1072,292766964148019217),(1073,69826371084375),(1074,46731391868947),(1075,4501496501875354673202),(1076,1139544860908814523),(1077,69826371051545),(1078,981897982156210240),(1079,1144034165945630846),(1080,121501739794452),(1082,14647097636780345917465),(1083,50033618206745),(1084,16912310332),(1086,8389484636),(1087,68725651284027),(1088,69827176046639),(1089,6174711875),(1091,8191223662971395751964),(1092,3984965149810598518789),(1094,3099395315889445421062),(1095,58830852235300),(1096,140202632290485),(1097,468430990793400358),(1098,563000535318634528),(1099,37782953708079925550268453),(1100,468430992873758767),(1101,382828510462550021),(1102,486445941273698340),(1104,1139541012484046872),(1105,139101174407316),(1106,140203303690416),(1107,486445941273698372),(1109,139101174407332),(1111,37480722140567033904218156),(1112,8523702366),(1113,69825297129531),(1114,19949416080169151068422148),(1115,122601385664537),(1117,3837377657284981891077),(1118,572025876515348512),(1119,47833118089224),(1121,68723839295520),(1122,562985690770808864),(1123,310765968152494085),(1124,69826370846779),(1125,140204713099471),(1126,140204712566957),(1127,35738154827793),(1129,14905446628855839596585),(1130,1108013067185963183),(1131,119860593524822),(1133,262463237744553761983627837444),(1137,17114652848),(1138,17614096554156082120668583234478915601),(1140,1026913079789002789),(1141,1108013067185807526),(1142,572025877991931983),(1143,2028404386586195586886435954900998),(1144,69827377872990),(1145,4021863141561068068946),(1146,3837386693622905561120),(1147,269901155104287026273338302525),(1148,906210193757602915668940144678),(1150,722988418740655753939327975428),(1151,1107989973884592297),(1153,563017030878896181),(1154,139105000005852),(1155,127558718431408),(1156,139102986404013),(1157,19948751844240868136501252),(1158,53199119343633099842134040),(1159,9003056068993060610221),(1160,9003074085041173471396),(1162,47833118089236),(1163,32038674249289998237229062),(1165,9076870068535266394319),(1166,1148545463832297679),(1167,1031427680908943508),(1168,5839020054),(1169,17114456254),(1170,139104060186781),(1172,292768063391268881),(1173,122060556214429),(1174,772470550095933517331647990608296416822087462681416089604),(1175,130857454346385),(1177,1139516820744904864),(1178,130857722962095),(1179,69827377520690),(1180,139104194724045),(1181,307041169708493860410606764060),(1182,1044961020786090148),(1183,69824827506713),(1184,262470492037476332790507159556),(1186,47834259308569),(1187,67),(1188,125906229469332),(1190,119860593524820),(1191,14647012045846229434372),(1192,127006345150630),(1193,47834460635158),(1195,163423802254450953630540414980),(1196,1148545463832068262),(1198,88859885128367218314510342),(1199,127008962560169),(1200,1648378493358686257),(1201,119860593524760),(1203,29139004497942),(1204,563017029805056045),(1205,13745371881480),(1206,51682885672985),(1207,572025876515299353),(1209,382835107062530056),(1211,562985691710226461),(1212,292749920375586836),(1213,9076834016644946051240),(1215,262474119257666047147430658054),(1216,5963328036398969960842355181682711),(1217,382838957232390169),(1219,4464575992130506661895),(1221,108307734503444),(1223,563017029469773901),(1225,554003234286264358),(1226,468430992672546863),(1227,391835709247488007),(1229,98531291680769657035685929),(1233,292768063861006357),(1234,20605184105319087844116563759236022276),(1236,14905261974123822055442),(1238,21193959383124551851232553808641465355273320431620),(1239,1801498680323637266),(1243,88859885123832280323784710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755629,get4 s2755629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82410784010985 0xec08a85f9022f 0xe9c03f83c707c2 0x36431f80390012) (w 0xee03d82110322 0x40438680fb10f1 0xe41d3803b0d62 0x40c04f81910416)) (q (w 0x10043d2403b8322 0xf341db80d90c7e 0xec1da83e10012 0x67a03dc191074e) (w 0x202c011801b022e 0xec1da83e1076e 0x36431f80090422 0x192c03d83a70322))) (q (q (w 0x64400a819101b2 0x67401983c0802b 0xf040f2899a8077 0x1b44c380d501ee) (w 0x179c3b085db0ace 0x3bc45a84e080db 0xf3c2448427083a 0x109c036853a80f7)) (q (w 0x179c2b380ef029a 0xe403d84010546 0x64400480d90c7e 0x542b880b7014e) (w 0x1b615183a70766 0x66203dc62f056d 0xe843b0807f9132 0x1fe1d0807e81ef)))) (q (q (q (w 0xf041c880f712fd 0x109c24980ef12ae 0x107c29b853b0a26 0x36431f80390012) (w 0xecc19985710322 0x1ea07bc015074e 0x25fc20984e10a26 0xf0405e8005011e)) (q (w 0xd7c10c85830b8e 0x206a07dc63f0bce 0x107407784e1011e 0x18fc1e78489084e) (w 0x40c20080fa8207 0x2401c80d901ee 0xccc2b8806d0322 0xed400a83a70766))) (q (q (w 0x104c4bf406d874e 0x2f4002808f09c2 0x179c10c85830782 0x100429583c70c7e) (w 0x26dc40985a281f7 0x5c00f81530826 0xe9c3ea80fb0002 0xf941f080090c7e)) (q (w 0x64406c8039002a 0x25fa07dc06d0762 0x1404683c10722 0x241e3863f074e) (w 0x14c4214841307c2 0x64406c806d0762 0x10042dd4115802a 0x222408a80bd0b02))))) (q (q (q (q (w 0xf1c31f80fb0a62 0x541f283e10012 0x1b40c880d90072 0x7bc0f5884e81f7) (w 0x45628788810332 0x7c0a98413136d 0x7e05e8001002e 0x138411e807f0b5d)) (q (w 0x104c215852b0926 0x45e295886680ff 0xf0429a842700fd 0x138411e809100f6) (w 0x121c2d7407b8826 0x6040cc868312c2 0x138429a8421022a 0x25fc1e08091022e))) (q (q (w 0x1844287800500f6 0x8fa03dc63f0bc6 0x109c270853504fa 0x1ec2b780ef0842) (w 0x143c3a085a50b8e 0xedc199812107fe 0xf1c1f283e101f6 0xe400483a700da)) (q (w 0x540c880d90c7e 0x1b60c880d90c96 0x234c10680570339 0x179c2f187610aee) (w 0xe4402bc97f0742 0x18fc002808d0782 0xe440bc803a80f7 0x161c2dd856b11a6)))) (q (q (q (w 0x18fc05e881b0b02 0xccc156810300f6 0x1cf41d9887f01ee 0xe400480d9074e) (w 0xee0c880150ae2 0x15a03dc83503d9 0x534213859b0c7e 0x34c1e0897f00fe)) (q (w 0x141e3863f0bc6 0x2406c83a70802 0x1b401d81910ae2 0x234a02bc0150666) (w 0xf04213899b0b36 0x159c06a898701de 0x10042f385e30bb6 0x18fc1d3833300ae))) (q (q (w 0xf1c00a857101b2 0x644004806d0076 0x1fc44b842880af 0xe442f1897f0826) (w 0x14046808f0782 0x167c00f407f878e 0xedc03f806f0b06 0x18fc01c83a700ae)) (q (w 0xec00a857101b2 0x7e0c8800900da 0x268c0cc81eb0b55 0x124c07787830ace) (w 0x14ec05380b7084e 0xabc151880b0766 0x18fc1d3801f07ca 0x644036801501b2)))))) (q (q (q (q (q (w 0x560c880d90c96 0x194a00fc4d90a69 0x364328403b82fa 0x46a02bc191002a) (w 0x1f7c13181ed106a 0xfdc12085090a3a 0xe9c1da809f0012 0x36432985030322)) (q (w 0xe431d80570322 0x24201819101b2 0x15fc2ac40578322 0x14743a8850900db) (w 0x18ec329865100df 0xfdc06c803900ff 0x2402b83db002a 0x64400484030322))) (q (q (w 0x56009860e8013 0x3c00980110c31 0x2401886388073 0xb2427287cc8063) (w 0x9040dd814f02be 0x29e31e803100af 0x2de165813d0eb9 0x27c05787d904bd)) (q (w 0x3562398958817b 0x6e40af80bd0769 0x224412083a70376 0x29e01883f7014e) (w 0xe9c05b87e9110d 0xfdc05386cf0ca6 0xfac4b140a78062 0x3662088839097a)))) (q (q (q (w 0x3de351848d0c79 0x3ee35c848d0ca5 0x209c32481771075 0x156c27c84ad1086) (w 0x3dc01882f5029e 0x86c07e4103874e 0xbd418e8319022b 0x4863e08117827a)) (q (w 0x3dc07d8103076a 0xfdc1d38031014e 0xb2427981a6814f 0x59c282891f04ca) (w 0x198a0a6c6470207 0x2dc0a680af0206 0x2de018809f07ee 0x2bc48f82cb0cdd))) (q (q (w 0x2dc04f86530e2a 0xe9c1da8031014e 0x132c24f801c816f 0x36411784790ab6) (w 0x18ec05c8635027a 0x3ec01883f70c8e 0x48405380b7074e 0xe9c05b80fb0062)) (q (w 0x24f205bc3a7076a 0x252206cc47902c6 0x3dc004868b013e 0x29c05b86c3074e) (w 0x2142053c3a7076a 0x3de28480b78afe 0x40e00780130bf5 0xb0408c81d91049))))) (q (q (q (q (w 0x47c3b941218eba 0x914136414d8a06 0x57628481ff012a 0x56a0b1c2bb12b9) (w 0xaa429d4179884e 0x15bc01b83c08303 0x67626c82528333 0x67e32887b30c75)) (q (w 0x2940678199117d 0x4400a4199874e 0x70c1824015801e 0x16ba0f5c25311de) (w 0x134a0f6c29b054a 0x57c113825f03ba 0x904329847d0376 0x82e0cc835e83df))) (q (q (w 0x220c05382118802 0x1cf41d383b30042 0x97c0af81ba8433 0xddc38a853b0532) (w 0x25240f782190662 0x1cf404f83f70062 0xfec12083a70766 0x604154853283df)) (q (w 0x8660cf863b09b2 0x8444183310422 0x7bc053873d0766 0x11bc3244211874e) (w 0xe5c0a4844b0872 0x20c24782530722 0x136426a81810552 0x1cf40cf863b0c8e)))) (q (q (q (w 0x29c1d9832f1106 0x84401881ef074e 0xf0406887968107 0x20c052820b0722) (w 0xe9c1d980211106 0x20e10880a70e7a 0x16ac2b9820d00b1 0xd0c2b38561117e)) (q (w 0x29419f895f0d5e 0x1ab415689450c76 0xddc0c0853b0c76 0x220c00482110106) (w 0xe9c1d9802110fe 0xc40f780a70e7a 0x67429b408387f6 0x10041fd820a833f))) (q (q (w 0xed41d983b90662 0x20c37280a7074e 0x2522053c0830ca2 0xe9c05387130ffa) (w 0x29e00480830d3e 0x1adc1da80b50ca1 0x20e1d38083014e 0x10e2053c1e10235)) (q (w 0x19ba0f0c4790936 0x2bc3bf87df0376 0x90401d83b5013e 0x20c28183f7074e) (w 0x18d405c863a8077 0x2d432341bb8f82 0x3a448441ef8d5a 0x6ec1f9820b8afe))))))) (q (q (q (q (q (q (w 0xe9c42d82fb076a 0x11f426942118a12 0x8862518227043f 0xfdc041803b0421) (w 0xee1d3803b01f6 0xeda041c12701c1 0x11f40d440fb8666 0x2cc0cc42118462)) (q (w 0x1ec0ae4199922a 0x97c272815f0afe 0x1ee28482410ee6 0x1f6411ec57f11fd) (w 0x8fe284824105aa 0x15fc0af82270345 0x9d4125c2710082 0x1ec0608601030e))) (q (q (w 0x1424120823f0e62 0xb5411e80ea847f 0x1ee284824100f6 0xec1f2823f0061) (w 0x92a11ec13d07ee 0x90428480d7030e 0x245430d818704ea 0x27c06080c3047a)) (q (w 0x14241fb803100f6 0x66432d423d8482 0x8fe32e863506be 0x15c11f823d0821) (w 0xf941f084010062 0xfdc01d83db078e 0x15fc0758764847b 0x1bc34f423f85f6)))) (q (q (q (w 0x27c03d424b8012 0x1d3402b86cd122a 0x140c08f874680f7 0x2454366411f8cda) (w 0x47c057806f00ae 0x8f4125807f00f6 0x15e01d83db07ee 0x15bc037c04d01c9)) (q (w 0x24541af80b3014a 0x188c3518401019e 0x1a94092813b027a 0xf1c0cc835e80f7) (w 0x1ec208407f8076 0xf1c1ed83f70c76 0xec1f2865907c2 0x884344407b80ae))) (q (q (w 0x15642bf86b70012 0x142403d86b70a3a 0x16202bc3f700ae 0x38c0958333006e) (w 0x33c07086bb0782 0xe9c1db85c10aee 0x25208fc40100f7 0x259a0ccc21d044e)) (q (w 0xa6c4964221819e 0x104c2b3823b04aa 0x56a11ec3b70666 0x158421381cb0b22) (w 0x96426c80230a6a 0x344065870304aa 0x18f2125c009016a 0x269208bc635022e))))) (q (q (q (q (w 0x248435d807b01f6 0x241d380b5019e 0x1ee20080570076 0xc3430f82e311c9) (w 0x49409d88c3060e 0xf8415484110c7e 0xec1e383db07ee 0x1ec08b86350802)) (q (w 0x82a07dc0570062 0x3ec328885b05f6 0xfdc03d86350a12 0x18f203dc03b07b6) (w 0x20a07dc65100fa 0xd0c3a24083819e 0x20bc3238649047a 0x14743ce84ad010e))) (q (q (w 0x194407d85e70a12 0xf8c20080830c7e 0xe9c03d80b907ca 0xec1e383db07ee) (w 0x1f4345405780ae 0x59c3e6407b8d3e 0x4f408240fb8a0a 0x1ae401d83e50cde)) (q (w 0x1fc329420b80ae 0x1ba410586cf0802 0x82e02b803b07c2 0x1ba401d80b5023d) (w 0x194c00480570416 0x25c016411f80ae 0x1da4499818f027a 0xf6c35c80790c5a)))) (q (q (q (w 0x1d7203cc6cf0e5e 0x19ba105c13d05a6 0x1e405a820b0106 0x24350803b0d9e) (w 0x15c329811f0e5e 0x24ec1ba83b680f3 0x3d43bf8401013e 0x1ba401d83c7074e)) (q (w 0x8f602b811f0e5e 0x1c540bf80a701f5 0x1c7c2ce898108a2 0x32c00d87fb0aca) (w 0xe441cb80c701a2 0x1fc1db80e101ce 0x19bc1f180af0266 0x1a841d38241047a))) (q (q (w 0x1e408f872f0012 0xec02b86e90ca6 0xec34d86b88077 0xee02b865300f2) (w 0xc5c10d822502b9 0x1e7c362405785ea 0xe9c3a984750666 0x1fe2bf81fe80f3)) (q (w 0x36a053c3ed10d9 0x1ac270411f8946 0x133a035c56f0842 0xb1408d8199097e) (w 0x140c28e84a10a82 0x9540ab806a82bb 0x15fa035c3b704ae 0x33c08b41578f6e)))))) (q (q (q (q (q (w 0x7fe067863c822f 0x18ea10dc0c7108e 0xec39a821b019e 0x1cd406780768437) (w 0x53432840778e7a 0x1cf404f8077015e 0x89644c8308829b 0xabc32386490252)) (q (w 0x1dc16e85ab015e 0x252413b87fb0382 0x21fc284824100fe 0x159c04f80310436) (w 0x8404683bd007a 0x220c39e83a70766 0x53401d8735018e 0x33c32840778076))) (q (q (w 0x304061861a829b 0x33c31a823f0c6a 0x90413b8275030e 0x31c01883e50a12) (w 0x1d440a6421b8e6a 0x1cd4063821b00fe 0xec03b83db0062 0x86e4b6863a80ef)) (q (w 0x1dc203bc03b00ee 0x11f4268423d840e 0x92e154824a847f 0x8c29a842700c5) (w 0x9641db84d90476 0x16ba126c3a704aa 0x45a127c8ef0536 0xe9c01d8735109a)))) (q (q (q (w 0x15a08bc0770062 0x18f4328851d05a2 0x45c063807f019e 0x45e018803b0e6a) (w 0x81c30f80611219 0x1fd41838305025e 0x213431a80310382 0x93405d8567074e)) (q (w 0xcda128c5e50552 0xecc10c818106ee 0x6062948249074e 0x11d436d84fd0891) (w 0x17041a086490312 0x1754128857f0302 0x23405d80270ace 0xc4154824b049a))) (q (q (w 0xf419f85e5018e 0x102420388a08303 0x92e1f9811e8433 0x92c2bf821910b5) (w 0x194428483f301b6 0x31c12480b50376 0x1cd41d383bd0302 0x36e03b81170076)) (q (w 0x5dc0c4844d0c91 0x15fc0348279095a 0x47c26e82370a12 0x191c2808746823f) (w 0x179412a806b0532 0x1ae32883b507b6 0xd04324818901a9 0x96401185670bce))))) (q (q (q (q (w 0x47c31a82a707be 0xc432880d300d6 0xf419f85e5018e 0xec39a83bd0302) (w 0xedc1da837507b6 0x1dc08b83a701b6 0x1fd2035c03b12da 0x4bc18683070426)) (q (w 0x132a03bc20d03da 0x35623984b7044e 0x25206dc0110205 0x25b4329410385de) (w 0x19ba01dc06b0076 0xccc4a0406b9022 0x13f423986da822f 0x1dfc337411f8ff6))) (q (q (w 0x1fea0c0c09f015e 0x100c01d42138482 0x18f408e86508433 0x60c0788672823b) (w 0xb7404f826f04ee 0xec39a80c70e66 0x4764b6811c8497 0xc410c824b013e)) (q (w 0x1384222897e8497 0xc8401e80d302e6 0xe9c1de854d0726 0x1cd41f083dd076e) (w 0xec1d3850f0e7a 0x15042098084849b 0x191c109818f0c92 0xb407d8149012e)))) (q (q (q (w 0xb3410588ab0c5a 0x4744b686510a06 0x864125824d0062 0x21608b8646805b) (w 0x864016896d0c79 0x40a016c2190436 0x494375410385e6 0x294059856e822f)) (q (w 0x1c4c3bf8662823b 0x191c0b385d08437 0x842b7835f0662 0x211401d424b865e) (w 0x9461098648849b 0x191c40784130c6d 0x96c17380f90c92 0x31c01889490426))) (q (q (w 0xecc1de803d0646 0xe9c1db808d013e 0x864126803b0e6a 0xec43d040f9805a) (w 0x2440b9424d811a 0xf744bf844509c2 0xb941c9824d0e7a 0x143c39988f1131e)) (q (w 0xef401e83231166 0xec0168735074e 0x14541a0824a8123 0x96c402865104a2) (w 0xc404683230076 0xe9c1de803d018e 0x3e4048802d0e6a 0x2414323408d8432)))))))) (q (q (q (q (q (q (q (w 0x1434403856f0666 0x96c40282e70ca2 0xe9c1de803d0646 0xf6c10c80910e6a) (w 0xb4046873d06ea 0x1cd406980f90076 0x96c31d408d8432 0xb6046803b005a)) (q (w 0x2362a789610609 0x9640e5802302f1 0x1702048c2a90a6a 0xecc05480bb0ace) (w 0x3f42ae40f9876e 0x18f431a8781027a 0x17042c98091019e 0x143c06382dd0762))) (q (q (w 0x23c41c980f9109a 0xe9c2f283bd007a 0x2a405d88da8123 0x1cfc1da896905b2) (w 0x23c401e81f10122 0x1ccc2f28735077a 0xec00483a70a1e 0x93a048c219005a)) (q (w 0x7ac1a382a50962 0x13542a988070c6e 0x205440282e709b2 0x82c2ec85f10c7a) (w 0x15942b0856d0ade 0x2ec0dd803d0ca2 0xef405a80a90172 0xe9c2f28735076e)))) (q (q (q (w 0xb4124803b0012 0x18f207cc0910432 0x2d40dd86510416 0xb9c40741738492) (w 0x5e61ba83210eda 0x11e424d85010101 0x5e401d41eb920a 0x8641d383bd005a)) (q (w 0x82c067863482f3 0x53639a81ff029a 0x18407381310c49 0x18f403c83510096) (w 0xef419f8321065e 0xd040424079874e 0x134c32480d30936 0x1944117811f08fa))) (q (q (w 0xf419f80c70642 0xef401e8079019e 0x5e40a683df074e 0x24410c80090e6a) (w 0x1e607c83750762 0x21601481750349 0xd42069c77b023d 0xcc403081ef08f6)) (q (w 0xb9c03b88070c3e 0xcbc31f824902e6 0x9c2b3856d067e 0x2ec1d983bd007a) (w 0xec39a873d0152 0x123431f80910432 0xc41d3802d00f2 0x9540e4815a804f))))) (q (q (q (q (w 0x1c344af8716805b 0xf04447833f0686 0xee201854c8063 0x1de0138481090a) (w 0x5dc0c4844d0e2d 0xd1a03cc4830902 0x16842ee817f089a 0x2a648a864a8123)) (q (w 0xf0404889af011e 0x209c13a86c7018e 0x12141d384e100f2 0x120c24081b306b6) (w 0x1c9c28480090d32 0x9c358824100ee 0x56406380308123 0x26bc03c859504ea))) (q (q (w 0xe9c04880050002 0x14240048699035e 0x1ac412080770e4e 0x4f40da4001804e) (w 0x199c15486c7000b 0x121423f884d0a6a 0x405a864a8063 0x20c3334077804e)) (q (w 0x192c05486c70416 0x1a64018872300ee 0x9c1d380010012 0x1d7408a80fe8003) (w 0x19ac057864e8013 0xc60248458804f 0x22024c1810ca5 0xdd449d4009827a)))) (q (q (q (w 0x1e6201896c80ef 0x842048c34d06a1 0x12ec22b40a980c2 0x3fe1f586d281f3) (w 0x14f410e84c1099d 0x11e421b41158236 0x12a404a411f8936 0x90c0af80948263)) (q (w 0x10420a6c26304be 0xffc1de41738276 0xfc407f41798682 0x12fc10e883081ff) (w 0x127419c843882ff 0x101c20486d28303 0x6ce256877c835f 0x193a011c0230f19))) (q (q (w 0x159c3fa41b58002 0x7be09b80e08393 0x134a0ffc8450c79 0xd044a0420b893e) (w 0xcfc0d942118686 0x95c152815a8367 0x1dc1da421984aa 0x21c40e74077876e)) (q (w 0x241427a811e839f 0x31c03f42438a02 0x3e607c80948497 0x482126c01904b1) (w 0x40c18b424f8fe2 0x15a128c22f0946 0x2e433740578a3a 0x29e1fa80a684cb)))))) (q (q (q (q (q (w 0x14742ab839d10b5 0x9b604b827484d3 0x25ea139c0af0105 0x19da13bc2710f8a) (w 0x1df213dc259074a 0x128c00e427d8972 0x21b428f8542803b 0x128c2bf40a7814e)) (q (w 0x12e4268427f828a 0x51400e84ca8507 0x10ea00ec1b1096e 0x79a0b6c33d02da) (w 0x20ac265851f0972 0xce401782d10456 0x105c24d8437086a 0x18e423386470a02))) (q (q (w 0x464128402f88be 0x8bc269823f0976 0x924324802f08be 0x134a017c1b50c9e) (w 0x117c26841e7835a 0x79a143c1ad0976 0x79a144c49b0caa 0x1a1424d82890582)) (q (w 0x1c520f3c45f0d2e 0xa2400e828b8a32 0x131422b429388be 0x4640d687668543) (w 0x1a1424d882b0582 0x191a151c51d08be 0x18e414482b788ce 0x119c34442b988be)))) (q (q (q (w 0xae40da42bf8d5a 0x12ec26542b98c9e 0xafc08c849b035a 0x117c15c82c1059a) (w 0xae6017864f036a 0x258c29083e90ed1 0x1e5425c84bb012a 0x18ec11784cd047e)) (q (w 0xae401781b508be 0xa8c34b402f8c92 0x6243cc41b58e3e 0x117c14486468547) (w 0x193c00084610002 0x7643f742b9805e 0x422f86390c8e 0xb0e3f78694857f))) (q (q (w 0x119415c82c1057d 0xbc327800108c2 0xf6c27a87ac805f 0x140424d875f1056) (w 0xafe03c802e8573 0xafc39688b700f9 0x11dc144407d805e 0xc5c31681028513)) (q (w 0x179411d8062857f 0x1e414981b480c7 0x6d600084650322 0x11940c8828703cd) (w 0x6d416081190002 0x1e1c4638796836b 0x79c1f183b483cf 0x7435c41e7874e))))) (q (q (q (q (w 0x2d4127401d8d5e 0x422f8461003a 0x15c1448714803b 0x7611782bf003a) (w 0x38406880cb03cd 0x1a8202bc7870642 0xfdc0da852900f6 0xbc03e807912da)) (q (w 0x1f403c801c80f7 0x1a5a00ec07b005e 0x21203cc461050e 0x1e40ec807b8306) (w 0x1e6000845f0836 0x422f81ad0585 0xcbc43881ea810b 0x1f040f3c3a70f0e))) (q (q (w 0x764000845f00f6 0xb4408c8079010a 0x6d416682d30582 0x76017807d003a) (w 0x40c18b86550359 0x12e4436402f82d6 0xdfc41584cb0a3e 0x6f421a81d703a2)) (q (w 0x140424d8417086e 0x119c23286c30d8a 0x18f203cc45f0322 0xd24053407d803a) (w 0x196c3d387790336 0x1b2c000845f0106 0x1d22042c01d0a16 0x2142738459067e)))) (q (q (q (w 0x1b1428580b508be 0x74365800108c2 0x29e1a4827c810b 0x66e1f483ef10d9) (w 0x1b143fc84030109 0x403c86a308c2 0x21603e801d0d96 0x1a2c04281e70d85)) (q (w 0x2d4365800100f2 0x21600e86a300fa 0xa3c25083d910d9 0x139c27d80950a7e) (w 0xfdc36d81fb09ea 0x33c1e08735067e 0x142c053819b0f2a 0x1184362807d0ff2))) (q (q (w 0x1e4345845f074e 0x7404286cb0002 0x1f405a81e6810b 0x1a2c35180850d86) (w 0x74365800100f2 0x1a425180d4810b 0x118436280d5896e 0x21436780790d16)) (q (w 0x1e600e86cb0002 0x2d403c887100e9 0x1a8c29483a700fa 0x1d600e80850d9e) (w 0x141c04a81f30541 0x1f619c84a680f3 0x13440c281a10179 0x1de443684b9014e))))))) (q (q (q (q (q (q (w 0x216057865b0ede 0x66414184cd10d9 0x1cf2053c51f0a42 0x18f4042854307b6) (w 0x118436280a70a06 0x1d422f84670d16 0x21600e86cb0002 0x46c25d821d047d)) (q (w 0x119c3458075010a 0x1b2c00084610d8a 0x12ec2644085803a 0x126c32a8095014f) (w 0x2f4053811a817b 0x119436284170286 0x46a053c49b08be 0x10dc27a882b08b6))) (q (q (w 0x126c053868b02ce 0x422f80850d86 0x1d4281801d0d96 0x7434d86b4803b) (w 0x12dc25c886e80eb 0x1d603a864e810b 0xf62053c9150039 0x2f627484e501e6)) (q (w 0x1a20a1c4b91235 0x61607482db097e 0x95a0cdc4631139 0x74421b41b58476) (w 0xfb42a341e7837a 0x235404a41eb8a3e 0x24420f9c4f50a42 0x4dc073427d88d6)))) (q (q (q (w 0x1484098428380aa 0xa1e02780e48263 0x3a42a181310a89 0x602147c3f30263) (w 0x118c343418188ee 0x47e280811e8527 0x23520b6c50502d9 0x11c40a142a18a16)) (q (w 0xafe0e388ae8287 0x19a2160c3ad10ed 0xc8c2e242c38646 0x4c62808130858f) (w 0x1e92147c501051d 0xc8c4bf42cb8642 0x846191821085b3 0xb1a16dc4630f5d))) (q (q (w 0xacc3d842c7806e 0x29e053864e85c7 0xf6c19780810a8d 0xbb641485528103) (w 0x394178c04b06a1 0x99613286b885e7 0xbfe32480af0cc9 0x29c04f877f004d)) (q (w 0x53608d814c814f 0x1a5a03ac0a700e9 0x29e342869508c2 0xe9c3c380810769) (w 0x20603a800108be 0x1c7a15bc2b70c71 0x1e1a180c6a108ca 0x1f443781eb04ca))))) (q (q (q (q (w 0x75c21a832f0286 0x1d4000845f037a 0x140424d827d082e 0x147c0a1886e80fb) (w 0x14040fe41eb89da 0x12fc26441fd8936 0x126c28e882b0236 0x17f423380da8607)) (q (w 0x141c49c88cb080e 0x117c28e84b7105e 0xc2603a8001014e 0x119c18cc25b0c8d) (w 0x7400083090516 0x96c31c431d80ea 0x4184828b063a 0x1f2184c075003a))) (q (q (w 0x422f81e71012 0x105c24d850100ea 0x13b40fe407d8612 0xe9c0de807d03ae) (w 0x105c21a832f04fa 0x117c184849b0a02 0x36a03ec0750002 0xfbc25e803908ca)) (q (w 0xc0404384c907d2 0x2120dec49b08be 0x7ac264853f07d2 0x1f421a83390606) (w 0x422f81bd082e 0xc2424d850100ea 0x424103830e80fb 0xc2403e82b90532)))) (q (q (q (w 0x400e845f074e 0xbb41de407d80ea 0x1342042c2e70806 0x2d432941bd8332) (w 0x245432941d78d72 0x25620ebc01d03ae 0xfdc1de833f0312 0xe9c0eb851d105e)) (q (w 0x1f403a800108be 0x1c54230871e83af 0x1ab423086ae83cf 0xfdc12583be83d7) (w 0x14243ca857f10a2 0x79c03e845f074e 0x75e0eb80750002 0x254c1de85110225))) (q (q (w 0xcbc1ba8333135a 0xe9c05a8787076a 0x44e2f2800108be 0xefc27e80c70ff5) (w 0x117c1d38403010a 0x75c03e80010a16 0x19220fec075003a 0x14a423087170226)) (q (w 0xc6403a801d0002 0x40eb81fd03d6 0x15a089c075003a 0x15e32c863b0376) (w 0xcbc12c814903c1 0xe9c04083b70532 0x20624d850100fa 0x4220ebc4430779)))))) (q (q (q (q (q (w 0x18d41f98131043a 0x1f404080b9016a 0x4d402b40818226 0x874311828f0cb2) (w 0x106c04081090462 0x15e03e801d0226 0x1a41ce83d50071 0x206466817d02ba)) (q (w 0x192205cc5030299 0x86a089c64708c2 0x44c17f80af08c2 0x7bc3194131813e) (w 0x62432980c70152 0x1f400e80d50426 0x2043dc40a980ae 0x904281841903ce))) (q (q (w 0x35402480a88103 0x14a43ed84610102 0x1f403a800100ae 0x7ec34081ce8093) (w 0x140c1d38953067e 0xb7410980c70a16 0x15c0c4824112a2 0x7ec05c408180fa)) (q (w 0x254c040833f013e 0x15c109850b018e 0x252024c04900fa 0x206281811b10d2) (w 0x63c100878f0049 0x4dc063862b04de 0x12c07380e3024a 0x60c10e84cd0352)))) (q (q (q (w 0xf6c3e7845f0102 0x1dfc0984025876a 0x1240898025013e 0x15c00083a70a52) (w 0x7603a801d00fa 0x44009800f0659 0xfbc27a882b022a 0x59c121811f07d2)) (q (w 0x7603e8057003a 0x9627a84e70a85 0xafa024c299022d 0x54413d40578536) (w 0x20611b827880fb 0x1afa054c4670ced 0xe4416140b9922a 0x137c11d84f70782))) (q (q (w 0xfa41f7894c81ab 0x11b43a18436822b 0x5443778501082e 0x14c06a82570292) (w 0x1a444cb80cf01c6 0x7422085290d52 0x45e00e864281ab 0x76c0ba40d581aa)) (q (w 0x252014c1a50052 0xfcc32f411f83ee 0x2e600e80b88263 0x4d614e82ab0b5d) (w 0x45c06a824f0171 0x35611c82548173 0xb7422e84fd12a1 0x9ac39c833f095a))))) (q (q (q (q (w 0x53628583bf0786 0xa9412c81c30619 0x7412d86be82bb 0xe140a1894c831f) (w 0x94086810f07ae 0x4c409e892500e2 0x74285865f05a6 0x63c05c80ad013e)) (q (w 0x1c60688286804b 0x94098c01d0d51 0xc1c17088d2804b 0x6143bc418f861a) (w 0x232c203894d039f 0x197c28e8507105e 0x2b4012801d0df6 0x9608b81310172))) (q (q (w 0x1ce42a988210779 0x37608180dc8173 0x45e12c823b1119 0x20ba098c4610e19) (w 0x27c3f341e1880e 0x1ea093c8a3024e 0x1ee0dc822f08fa 0x6e617282090615)) (q (w 0x54439481170d4d 0x14e02987f2822f 0xb620f5c8b10e4d 0x7be1de83bf007a) (w 0x7de19f83bb05e5 0x1b0a0fdc2eb0aa5 0x218a0fec6c508c2 0x15aa100c3ad03ae)))) (q (q (q (w 0x56c2c885610dbe 0x79411c823b01a2 0x954070815d04b2 0xa9c056830d060e) (w 0x8c612680e68437 0x86e15380ad0436 0x1faa09ac70b0269 0x4cc10d4237875e)) (q (w 0x90e17787ec8437 0x92e0c4850b06d5 0x1bea126c8530df5 0x190c376825b00da) (w 0x41c35f85450946 0x147c1f48411027a 0x1bac126830680db 0x150c14c82d30d7e))) (q (q (w 0xfa403683d909d2 0x190c313812b0a3e 0x1bac3dc86fa80db 0x150c14c82d30d7e) (w 0x138c27784f109e6 0x190c313812b00da 0xfa40b9851f07d2 0x1aa400e86aa80db)) (q (w 0x68c2188174820f 0x241403d41758352 0x1da427185430232 0x35a03dc51f07d2) (w 0x34123817500b6 0x4640c1878104e2 0x14fc1688311062a 0x1bb2006c7690a86))))))))) (q (q (q (q (q (q (q (q (w 0x5d6083865f0442 0x58c1a283930899 0x9d42d185d902ee 0x31c064856d0aca) (w 0x39c070803300a2 0x58e27584610826 0xc4418980290a89 0x13ac23a818912a2)) (q (w 0x6ec0b140298a02 0x18a432286fd0dfe 0x190a0b1c6ed0daa 0x91e00e817582ea) (w 0x1bda0b1c50102c6 0x58a03ac70500ea 0x191431481bb008e 0x1f20b1c175003a))) (q (q (w 0x58c014869308ce 0x5d400e81bb0dfa 0x1da4280810700ea 0x4fc092851f07d2) (w 0x1a4c05680468053 0x1aac33086290c8a 0x4fc092876902c7 0x147c1f48029001a)) (q (w 0x147c1f48769048e 0x58c3b48246801b 0xfa43b4800d00f6 0x3609f81250a3e) (w 0x1f72014c407029d 0x2a4349400d801a 0x1bf43228121016a 0x1da4083848f003a)))) (q (q (q (w 0xb4c2a1850100ea 0x249409e851f07d2 0x27c33b407b801a 0x48408680a70d22) (w 0x1bb437783d7004a 0x140403a807b00da 0x4f42a1848f020e 0x1da400682d3124a)) (q (w 0x190a006c51f07d2 0x1f7409e865f024e 0x1b43ba86a880db 0x33c09e865f024a) (w 0xba036c6430fba 0x1bb2017c8ab059a 0x1e0408c406d80da 0x264c2a7407b8622))) (q (q (w 0xfbc1c488568153 0x134128854507b6 0x1c0400680e700a2 0x6fc3148121024a) (w 0x740048661015e 0x3414486fc801b 0x36036801d0c8a 0x2bc00687c700f5)) (q (w 0x240908661024a 0x36036801d0c8a 0x27c05a88a30d55 0x494023404d803a) (w 0xbc0df81390c52 0x1914026800d0d26 0x1fba017c06d003a 0x117c23386fd0466))))) (q (q (q (q (w 0x18a4119810880f7 0x191402680e700aa 0x1b400e800d0d26 0x1341ed8568820f) (w 0x3408388e90c8a 0x1b400e802f0d56 0x1ec08386fd00fa 0x1c1407380550c52)) (q (w 0x1914026800d0d26 0x1b400e802f0d56 0x6fc0958628801b 0x1b400e8645001a) (w 0xbe02a896a801b 0x13647881b30779 0x5e072801701c1 0x16aa036c20f1189))) (q (q (w 0x22a03dc89510fe 0x4fc044407d845a 0xd401b844e820f 0x1b02086c62101ca) (w 0x9140d641198002 0x203442f83c28243 0x4e604b80d6824f 0x53e05682b304b1)) (q (w 0x52426c87bf0871 0x58e154825904aa 0xcd20bac3ab0769 0x123c38741b38baa) (w 0x91e01a80e2837f 0x15b2126c29901f5 0x6f2127c0a50166 0x20bc25b84730a4a)))) (q (q (q (w 0x104c4ca8224837b 0x65c0e18720844b 0xc3418382850f96 0x104c0018007044a) (w 0x5640ca88f8844b 0x15ac28786130b22 0xa0400181b70b62 0x564296842a82b3)) (q (w 0xa0431788f5036e 0x138408083cf044a 0x39407080a3011e 0x85446741018826) (w 0x7340e3830c82b3 0x6de20b86d6832b 0xe440cf86710a69 0x13dc05883c10e32))) (q (q (w 0x96426c84df0476 0x33c017419f84a6 0x58c2128714839b 0x1e1c22f832f04b2) (w 0xaa405a872d0002 0x7140e18258844b 0x95e097892884a3 0x1ca135c4a509a5)) (q (w 0x80c04a4073840a 0xa3426984d103ba 0x48609083168407 0x100c47888290779) (w 0x1ce1cf8072840b 0xb2a0d3c509034d 0x11f449740218042 0x9ee11984ce84f3)))))) (q (q (q (q (q (w 0x236a0e2c1c50615 0x9f62098899021a 0x13442aa85250331 0xa340e9811e8503) (w 0x32406681c8823f 0x326064894e8393 0x74e285834b0bad 0xa16120828d04c5)) (q (w 0x264142809d1079 0x25c41e40998a0a 0x13fc14882950ee6 0x90420b850b0132) (w 0xabc32f40998a0a 0x243c04a409d8d7e 0x26428284170316 0x62c120826c8317))) (q (q (w 0x774133426d8a16 0x3e4282816b086e 0x142c04c818b04da 0x74a04cc241082e) (w 0xca421a40f9882e 0x105c0b680f90936 0x1b3207cc0990a0a 0x5b4195418b84b6)) (q (w 0x142c22b8455031a 0x12dc0e9c099082e 0x142c0c6803083bb 0xea018c241082e) (w 0x185c30a860f0a1e 0x74c25680990062 0x105c0b681dd01f2 0x96c328403188d6)))) (q (q (q (w 0x190c00e86448077 0xae01583868133 0x110c32481890099 0xe9c22f83bd11e2) (w 0xdec3a5404d8002 0x143c39f8535011a 0xe5c2878537078e 0x1e2046c84f0e66)) (q (w 0x14d203cc4f50a4a 0x3e61568305038e 0x5b639981f111e1 0x241a014c5230051) (w 0x47c101418d88ee 0x776240872483a7 0x6d20f8c4ed03e5 0x21f403d41b58146))) (q (q (w 0x436230810c80f7 0x1c4a0f9c46104f9 0x51a101c71d08c2 0x92c177810303b2) (w 0xb1c4a941d98312 0xe9c1da837501c6 0xe44165424b8f0e 0x254c12587350006)) (q (w 0x194405a86b68497 0x2d44c5816284db 0x16f20b1c00108be 0x263c1e2827d87fe) (w 0xd242878963009a 0x744af86510c96 0x106c0c884690c06 0x604000863f0882))))) (q (q (q (q (w 0x6f448e85ac850b 0x105c0c082850ca6 0x9f20dec00108be 0x192c287804d131e) (w 0x18fc00e86510ca6 0x9f41fc804c84fb 0x13600e86510ca6 0x13445281a10245)) (q (w 0x11a4301845f037a 0x110420d80010322 0xcfc0678952809b 0x204270412392be) (w 0x213c4a982dd018e 0x132040c3a70a1e 0xc9c1ac404d8246 0x143c040898f0906))) (q (q (w 0xe9c1de83ff10c6 0xe9c00e83bd1046 0xcfc2a584410836 0x105c22b84ad036e) (w 0x206285800108be 0xae24e802b0301 0x372091c22b0415 0x114c39a822b018e)) (q (w 0x21436640dd8806 0x422f83a701ba 0x7404084170a16 0x7401d86cc8103) (w 0x3f407982428077 0x9cc32840858a4e 0x5401d80850cda 0x142c0a1801d093a)))) (q (q (q (w 0xa84040849f012a 0xee000845f082e 0xecc1da887d0041 0x142c102803a8043) (w 0x105c000845f074e 0x20620181ee8077 0xc04782cb0f0d 0x23e0f581ee8007)) (q (w 0x23dc1d440dd8806 0xd541ee841f0fa2 0xcac1e840f3874e 0x21bc0098011001e) (w 0x6de13283b481fb 0xfc40db84b70991 0xce424e802b07b6 0xc4285814301fa))) (q (q (w 0x105c000845f074e 0x782026c03b009a 0x6b410540fd8a46 0x8943678085012a) (w 0xa8400e872f0ca6 0x1ae4000845f082e 0xc401d804d01fa 0x214171866e810b)) (q (w 0x3f439780310d72 0xee00e803b009a 0xf944c788ed0041 0x7432886350a1e) (w 0x494062404d874e 0x119434540858616 0x10e419780850d8a 0x134c103822703a2))))))) (q (q (q (q (q (q (w 0x156416e857f093e 0x14240148523080e 0x194a062c45f010b 0x3141e2841b009a) (w 0x13600083a70076 0x134329800503fd 0xec32883a7018a 0x372026c001003a)) (q (w 0x316287898f11da 0xf1401d83a70e3e 0x6de0eb88f08287 0x50c1d380010806) (w 0xedc1f0824a8287 0x1ae44a4809f076a 0xfdc49586cf044a 0x19bc1f580cf0e6a))) (q (q (w 0xf1420d83a71022 0xec0008301009a 0x19b20a1c1430e4e 0x74366800904e6) (w 0xdd400d85b6837b 0xedc07380cb01a2 0x2bc0998979076a 0x96c0de40cb874e)) (q (w 0x1cbc38e84650d3e 0xec000801d0286 0x117c1d38085009a 0x2da026c03b0002) (w 0x12f400a833901b2 0xbda042c5090502 0x6640d080b78afe 0xce40c0818d01b2)))) (q (q (q (w 0x14240428409002a 0x2161fc8200802b 0x34604f894904d9 0x214068817900ed) (w 0x1cbc32881bd0196 0x106c22f83a7002a 0x1a7c3728723009a 0x401d871d08ca)) (q (w 0x48c3624015803a 0x60401c407781ee 0x3dc3db816b097a 0x22dc03b81630d5e) (w 0x422f86490e3e 0xe600a804d0076 0x89c0e8818101b5 0x127c3db84d3097a))) (q (q (w 0x119422f80f70077 0xc3412686b880ef 0x18cc3678137044a 0x8fc13c8207045e) (w 0x3ac0354085802a 0x1ae11286b901f6 0x2435c884d0cdd 0x25403586cf052e)) (q (w 0x21ba035c015074e 0x32e10e84c1031a 0x212068c49f0f25 0x344329806b0196) (w 0x1194026845f0d42 0x1daa035c0010072 0x4c04a80d7048a 0x662042c4090296))))) (q (q (q (q (w 0x6040c681a105ee 0x119401d8509010a 0x2160bf807708be 0x15fc042896d0c71) (w 0x1ac01d807707ee 0xe4232804d08be 0x6dc04740398002 0x3cc4c788ed0806)) (q (w 0x401c854b0a1e 0x5600a841b074e 0x80c40880090cc9 0x40538113003a) (w 0x20441014039802a 0x400a8113003a 0xec00486628077 0x4053803908c2))) (q (q (w 0xcbc1784039802a 0x422f878701c6 0x18aa01dc953067e 0x7dc1a8813700c2) (w 0x13619f80a708be 0x474161813106bd 0xf8409680e5006e 0x13419783b307ba)) (q (w 0xe4401d80b3014a 0xe9c4a987350646 0x54101803903fa 0xea201cc001003a) (w 0xf743e880f30846 0x33c01c403b8002 0xe600080150226 0x18f4097877104c1)))) (q (q (q (w 0x81c0d8861f00f2 0x12dc45282790f6e 0x192c2208080809b 0x5432386790076) (w 0xe4026865311da 0x117c1d3801d0ca2 0x23cc387404d8002 0xec06240218042)) (q (w 0x1c4c233869e80c3 0x402682b680d7 0x76435c404d802a 0x1cbc004866f05c6) (w 0x117c00e822f114a 0x21aa03bc0390002 0x1e6117823f095a 0x1840354081809a))) (q (q (w 0xe9c00e80010102 0x152c01c8441002a 0x240c14f85b880c3 0x26a2035c50f0c9a) (w 0x125c0e381cb1306 0x1384001806b0a62 0x16ec2f185cb0c0a 0x84361870d0b82)) (q (w 0xec476850f131e 0x372001c001074e 0xe9c01d88ed0cf2 0x62c2a580390882) (w 0x86030804d003a 0x8438986d90005 0x110400a801d00c2 0x115a001c04d0072)))))) (q (q (q (q (q (w 0x141c27a87bb03ea 0x842bf82608043 0x1c5425b88a50f6e 0xc00a800108be) (w 0x22dc41740618072 0x117c25b88a50042 0x1ae01c804d0002 0x1cd401b840105b1)) (q (w 0x84c06388bf12a6 0x89435c87270882 0x1dc367801d0e5e 0x41458039009a) (w 0x1cbc33c803b002a 0x18400e800300d6 0x18600180768077 0x1b3c11281470d71))) (q (q (w 0x1cbc113818900c2 0x422f801d0516 0xc0268039002a 0x12dc3db40038076) (w 0x117c01c803b0006 0x7437740038002 0xe60e1842a802b 0x1b0201dc10304e1)) (q (w 0x18636586bf0006 0x1ae37f801d0de1 0x1de1c7838d11e1 0x1f2040c05f02c1) (w 0xc395406580ca 0x2160b481aa80fb 0x12aa047c461114d 0x1932053c1df070a)))) (q (q (q (w 0x1fd2062c4930c5e 0x33c1e140cb90ea 0x35e43a85aa81a3 0x1eac05f40d98372) (w 0x1ad400186a881b7 0x5c10840dd8d56 0x17c04240f38786 0x156c08f84ce810b)) (q (w 0xfbc46b8409097a 0x241424d882b07d2 0x3c406e41138a3a 0xfa41f788d681e3) (w 0x48e1ba87c8823b 0x4be203840911ad 0x1fda098c2910129 0x1f437c41378566))) (q (q (w 0x48413b41438e0e 0x3743e083808243 0x15a40a7865e828f 0x9aa0a5c249028e) (w 0xf6c0a5414f8456 0x9240a781710056 0x1bba015c33b0292 0xc32f8691026e)) (q (w 0x198209bc249028e 0x6020a5c6ed05c6 0x52c09b84770056 0x17c15180908057) (w 0xcec1b0800b08fa 0x17c002802a80bf 0x1912015c00d0286 0x189a026c643009a))))) (q (q (q (q (w 0xc0678691005e 0x18a405780468123 0x24437686930cc2 0x14092813f008f) (w 0x13401580dd020a 0x248c007402b80be 0x13202fc2f50052 0x49409e813f008e)) (q (w 0x23a405a8568808f 0x20c405341258dda 0x22c044807304f6 0x2c09f823300ba) (w 0x1c2400186fa80bb 0x1e603c809080e7 0x41402a856301b9 0x4ac37680470d26))) (q (q (w 0x20404284aa80ab 0x34117847d043e 0x1e402a86288103 0x204039800d00ba) (w 0xae015805f009a 0x17633080030cbd 0x51c17180830dd9 0xf940df405f81ba)) (q (w 0x1e411786ed043e 0x17c082813f008e 0x340a1807300ba 0x494247843280bf) (w 0xb3c25540798e1e 0x12b418d827b1062 0x1544478808185ba 0x1e41ed841107ee)))) (q (q (q (w 0x143c02a86290466 0x24006814300e6 0x17c09e810501ba 0x2044354055809a) (w 0x1540488233105a 0x1cc02f813d0012 0x156026800d0286 0x1e646b80031299)) (q (w 0x15417a80291246 0x15608280dc8053 0x20637f80030de1 0x11e023883900bd) (w 0x244349802f0c51 0x21611981068107 0x13404287990105 0x31c02280430082))) (q (q (w 0x2415e805e8083 0x10e09b814a8013 0x42c082818d01ba 0x50c041813f0466) (w 0x19340394045801a 0x103c18b81a70532 0x87c0a7848f0206 0x114117847d0012)) (q (w 0xd8c04d8097009a 0x340a180c70082 0x53c03f84c68013 0x11f4069825d047e) (w 0x10a020c361045e 0x50c42380dd000a 0x11a021c18d001a 0x1161b283610816)))))))) (q (q (q (q (q (q (w 0x1a4c37e817705b5 0x91406781810892 0x8ac0d6808302de 0x20402182070466) (w 0x11442380dd05ea 0x11433f80090082 0xa402680090082 0x72c12c40098056)) (q (w 0x5600a86fc8053 0x63a015c29b0a91 0x1062b681b903da 0x772021c3f30a89) (w 0x14343e140458726 0x155a023c555099e 0x3ca02fc4bf126a 0x2b40ae4073846e))) (q (q (w 0x70c0ce407f8266 0xa940ca830d1206 0x21616a80dc8107 0x372044c15f01b9) (w 0xb2406e409184c6 0x29e13380dc812f 0x372069c25f01b9 0x30406e40c38186)) (q (w 0x3ce28180dc8183 0x372081c50501b9 0x90406e410582ca 0x42e16280dc820f) (w 0x372092c16701b9 0xb5c06e412b82d6 0x4f63e680dc826f 0x372075c0eb01b9)))) (q (q (q (w 0x1f7c06e41478bd6 0x46e08d80dc8297 0x3720a7c84101b9 0x233406e415f82fa) (w 0x58e3c780dc82c3 0x6ea0b2c94901b9 0x3ec06e41678492 0x96124802481f7)) (q (w 0x1f82018c03101b9 0x6c00c83b709be 0x2ec01182588037 0x19c19c83868047) (w 0x37600487048177 0x1f201cc1c70071 0x174335407d803a 0x5ae06e86c082d3))) (q (q (w 0xaa433080430e0d 0x1982021c299054e 0x24360416f8252 0x4863aa812082e3) (w 0x29a0bbc57f0aad 0xfc48b40a78256 0x35614d80d4807f 0x264a095c1c5060d)) (q (w 0x1a720bcc88103c6 0x5f634986910006 0x6ca0bfc3ef0eed 0x14c020418b8ade) (w 0x12bc1ff83988083 0x3ec0be405380ee 0x11e1ed804680ef 0x7637d801d0e11))))) (q (q (q (q (w 0x1c24482850d1005 0x3ee00686c10226 0x3ec0b7c3f302dd 0x3ee1fb800d0d82) (w 0x1b020c7c2070f35 0x44c384800d0dd6 0x3ec20841958532 0x1b040ca816f032a)) (q (w 0x343608049001a 0x133a024c1130e12 0xb9c0c780fb8452 0xfcc28686610252) (w 0x1c24024875f1056 0x3436081130936 0x44e0d5817c8093 0x5f20b7c22f02f9))) (q (q (w 0x13e40484125824a 0x1194000409189ca 0x155c11e84d0831f 0x6661cb81dc832b) (w 0xc1c03f81e50d79 0x39c070830d0066 0x235a03fc0ad054e 0x193a0cec3d30706)) (q (w 0xc32741a7809a 0x6b609681a68357 0x18a431880030c4d 0x1244091808e8363) (w 0x1d5c134819c811f 0x14242bf874702be 0x1e22091c16101e6 0x5940be416188ee)))) (q (q (q (w 0x67623e817c82cb 0x1bca0d9c07d0da1 0x41c01d41b780fa 0x5de28481768077) (w 0x14a0bcc1e902f1 0x2cc00d40538682 0x436209810c8037 0x13940a581310121)) (q (w 0x89c0be409189f2 0x226044817c8263 0x5f20a5c47902f9 0x6840be41bb88e6) (w 0x6f610e817c8343 0x5f202dc05b02f9 0x60c0be4105820a 0x6260c4817c8307))) (q (q (w 0x5f20c3c18702f9 0x68c0be41a5834a 0x5f60d4817c8347 0x4820c8c1910469) (w 0x3ba090c50905ea 0x3be129811709be 0x1b8c2ff80030c2d 0x23d42b3807a8353)) (q (w 0x4ec045407b821a 0x18e26f80628117 0x6fe1db8375066d 0xd6310803512e5) (w 0x2b4153823100fd 0x5d42b6407f8266 0x4c408940ad849e 0x4c40de809482eb)))))) (q (q (q (q (q (w 0x716012806a8387 0x9d416e84fd0171 0x6240a680c704de 0x22ec0c540b98a16) (w 0xf4071414d88ce 0x6ec0be403d806e 0xe441df40e38312 0x224c129417d8782)) (q (w 0x2de28480b68317 0x25c07881830075 0x50402f811a8077 0x17e079851d0942) (w 0x25e0d080b70385 0x1afa05bc0890349 0x4c4269411b801a 0x1b720a0c14b093e))) (q (q (w 0x1edc01041a188d6 0x4400781a88043 0x5bc452400f8026 0x129426740118376) (w 0x7540ed81128027 0x4dc044813c838f 0x46435f413781e6 0x17e02f800e8233)) (q (w 0x142428e80cf024d 0x242c10685aa824f 0x6c43280cd0192 0x2d40ae802b0bca) (w 0x4b405a80e701c2 0x64066805882bb 0x66073825901c2 0x56c3f180370315)))) (q (q (q (w 0x15b406481f301ca 0x167c00c80a30162 0x1fd42d785770b26 0x159a00cc1e505be) (w 0x1fd400c81c900de 0x1c040ae86448033 0x1fd201bc0610006 0x8340f6830710c2)) (q (w 0x28c48585670ada 0x33c48a88bf002e 0x1bcc0938343025a 0x28c00c40598da2) (w 0x20c3de8017060e 0xaa409680cf122a 0x16437c86d10de6 0x1afc32186f10dda))) (q (q (w 0x25c0c04019806e 0x248c2038079031a 0x1660a0857f01ee 0x1bc400c84610dde) (w 0x2240ba4019806e 0x38402580c7029e 0xec447e403781ce 0x1be127807b0b2e)) (q (w 0x1ba03dc51d02c5 0x43405280b30826 0x1640d680370dfa 0x50c0ce80010daa) (w 0x2bc01b406f80f6 0x67403781690266 0x408c86ff0c8a 0x12c089406f8032))))) (q (q (q (w 0x27c18680e7040e 0x49403b81650532 0x118402c86fc80f7 0x16603780030102) (w 0x2fc1d78101046d 0x4340678915002e 0x6b40ce807a80df 0x5c1a080da80f7)) (q (w 0x1b4407a80cf00de 0x1bbc376810d08c2 0xc1c01c87f48107 0x2ac09a8567061a) (w 0x23d4041865f0142 0x11842098037021a 0x190c0d6807b0dde 0x1bcc36886f1033a))) (q (q (w 0x2400c80590d7e 0x4bc09880128033 0x115c27a855502ee 0x6ec25b85070312) (w 0x17a01bc0190006 0x4b40ca40399196 0x62422b864309ea 0x1afc0dd84b70a0e)) (q (w 0x6601b80190022 0xbe42bf81c3016d 0x6ec083818912a2 0x166094873a806f) (w 0x17e0818085014d 0x21d2027c04f0acd 0x1b5432287f5025a 0x1ee00187010032))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,8120885333),(2,1581213),(4,1581177),(6,2072769),(7,14631420108),(8,140203236270120),(9,130855642464429),(10,16980410468),(11,17593863946245),(12,17113751592),(13,382835107062423557),(14,17047724158),(15,68726724984883),(16,9408970011955796172977),(17,46733271146501),(18,139103723774005),(19,85769960726549),(20,490925348289355796),(21,382841706414252057),(22,722987208043732520057752944644),(23,22541666271249),(24,15504023604),(26,299612623073542241224168251399),(27,140203235115048),(28,1148557009710956596),(29,1107991623889223720),(30,39034340671495),(31,32039153918680209994088487),(32,21103644531931258745191346493158735878),(33,1062896795422007349),(34,4095636590562067726380),(35,77078097870495646924275837),(36,16980418646),(38,991256),(39,119988322751631005075972100),(41,572025879065714767),(42,12953321524),(43,307042075775556673538286297134),(44,35737685065757),(45,9195020328),(46,10469974044),(47,8449410521610939695156),(48,1572928),(49,30226281675577079130800132),(50,779210707002597512),(52,140204713033900),(53,16980426854),(54,562985690569449504),(55,11053765911278395350969790935356833112128554762265),(56,391835709717291015),(57,2150190462048247420007042351570966),(58,2072696),(59,125906698272808),(60,119860593524857),(61,9408384459880389926956),(62,8322211925),(63,3911007016939516305433),(64,15436030054),(67,140204712960220),(68,95118829191208),(69,792719855811920008),(70,314474552821518694062750154812),(71,4612235524109293625421),(72,138000387440692),(74,12483674284),(76,2072600),(78,864776898751397949),(84,4685968447862754230310),(86,122407133819733020384477188),(92,1040401339219894312),(93,8707894648065613865105),(94,9039904516195933970589),(95,207993875794555023565875363844),(96,86321663205428),(97,86321663090740),(98,4686036001857030864941),(101,2150145887743429963707073643675673),(104,51682885550105),(105,103365100077108),(106,35738087759892),(107,2150145887743171632728848044654617),(108,21103644578973282912289126157457293337),(110,1581142),(113,127005405282344),(116,139100905914525),(117,103915527053364),(118,69823350931481),(119,2109620688964945342835172097466404),(120,106115557081140),(121,16980549684),(123,17114579116),(124,563017027993190445),(125,1062946277606506558),(126,17114652891),(127,121509860581496),(130,90718635196456),(131,1466420),(132,16980418736),(133,139100906020916),(134,4464575992126815543303),(136,140204511649982),(137,1044931881580167208),(138,139103053660244),(139,257522056647699677509469937670),(141,16979230784),(142,139103053660246),(143,12819341489),(144,140203169161404),(145,1148557005817561140),(146,125905154768936),(149,35738289020960),(151,140202699489366),(152,11879686184),(155,139099831173160),(156,10134659206),(158,134153036398644),(161,2064508),(162,140204712976574),(163,139100100599860),(165,15638241320),(166,164713448797091595328285988739872333119494),(167,140199276494900),(169,3837377684775725506565),(170,454899300049461268),(171,140203706351807),(172,35738154770449),(175,140204712902708),(176,16980492517),(178,125904013918248),(179,85767611654165),(180,1277980),(181,704576),(182,69827377741871),(183,12953460776),(184,8120877120),(185,122060555919505),(188,572014334193311791),(190,47834259382294),(191,16980222140),(193,11745419304),(194,140204712632477),(195,11208286248),(196,15503515688),(198,15369609392),(199,544992185599828009),(200,7084346957107567919145),(204,4095636603756207259692),(205,486445391383175204),(206,1908776),(207,2535556242401123408411066957504534),(208,130857387729101),(209,792724804889280552),(210,1044931881714614312),(211,24),(212,9798992004),(213,5839167512),(214,532513),(215,140202699489400),(216,1179664),(217,8322211907),(218,29139474259987),(219,8322375767),(220,571992889958408224),(221,15638257704),(222,11879702568),(223,97926681156481205154250756),(225,12483698728),(226,139095066730549),(227,1067480666646577192),(228,262463238002884740209696759812),(230,47831507476497),(231,140204712763549),(233,15570821309),(243,9371981942711529709673),(248,1139548710005170348),(253,69826371108911),(268,722987208486467894123423760388),(269,30226355516597670351446041),(272,47832312815641),(283,51682885181459),(291,175654130839355399),(296,29140346839060),(299,35738288988177),(301,69824827367449),(313,47834460299289),(319,140204713025767),(321,292756517445337105),(327,139103590269085),(329,463926291520200745),(346,292763115857453076),(349,468430992672219143),(351,4575283464424686755886),(352,6107619353),(418,1468220762757849094),(435,69823350833177),(488,140203236565190),(537,15839568048),(581,35738289045529),(601,1648378493358686254),(674,139104060407996),(685,140203706269886),(688,1751936540138848260),(691,1787965337157812228),(693,1751958533056086060),(694,1823994134176776196),(695,1842008532686258180),(703,17114325164),(723,1769972931565568044),(724,1787960941393371154),(725,1783483730447679532),(727,1819512527466643500),(745,3318085),(751,3318087),(755,14610298737421724516418),(756,544992186539229222),(764,468400752277233669),(810,139103590383803),(811,8523595835),(829,1148556459015700687),(838,563017030409134125),(878,130857454837965),(901,14942159953224739758086),(916,454896551270432809),(921,69827377741886),(922,51682885672982),(944,262470492037476332793191841836),(962,4464575992129231691817),(968,3837386660635610390535),(973,69823350833184),(990,562985691106377760),(991,1067421839351357493),(1008,382835108740366361),(1014,1126004373065261210),(1018,1783483730917580844),(1035,562996688168656916),(1036,314470321470415540720478142508),(1047,140204511650014),(1058,69827377684545),(1063,69827377872958),(1070,38387453542906633537437732),(1074,46731391868947),(1077,69826371051545),(1082,14647097636780345917465),(1088,69827176046639),(1101,382828510462550021),(1113,69825297129531),(1118,572025876515348512),(1119,47833118089224),(1121,68723839295520),(1124,69826370846779),(1125,140204713099471),(1137,17114652848),(1141,1108013067185807526),(1146,3837386693622905561120),(1162,47833118089236),(1169,17114456254),(1179,69827377520690),(1180,139104194724045),(1183,69824827506713),(1187,67),(1192,127006345150630),(1198,88859885128367218314510342),(1207,572025876515299353),(1211,562985691710226461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x82041c1ad0619 0x12dc08888e308e2 0x21600486cc8043 0x1ec04bc00302d5) (w 0x1194010808080f7 0x59c0aa40218032 0x12401c81cf0dfa 0x4bc203850902d6)) (q (w 0x20a050c1c101ee 0x5ac0508143055a 0x191203dc00300f6 0x5ac000807b0916) (w 0x1194040407b8002 0x55a041c07b0032 0x8422f8083096e 0x230c06b402180f6))) (q (q (w 0x20e24f843280f7 0xc1c01582990245 0x4b443a80cb0b56 0x83c36a81430132) (w 0x1c0400c80210412 0x1ea04bc0970006 0x82404b8645025a 0x1b543808021041e)) (q (w 0xc0b580190006 0x1fd402780e48043 0x17e40e4404f8392 0x25e0a880ee80f7) (w 0x8e402c8209057d 0xa640c287290cbe 0x66c24783770a8a 0x21c377878502a2)))) (q (q (q (w 0x8437c88cb022a 0x1ef202cc5090032 0x22fc096819f032e 0x1b4432182a9019e) (w 0x8437680590032 0x57a02cc0210de2 0xe62848039080e 0x95c141807b005d)) (q (w 0x1b443798643042a 0x1ba03dc0190042 0x159c38583af02fa 0x1bbc47a85ab0b5e) (w 0x245403880170106 0x189c1168643019e 0x1b4437988c300f6 0x1bb400c86f100da))) (q (q (w 0x1be40d680f70042 0xe601080590072 0x190c06782c100e5 0x101c376807906de) (w 0x6b401c83f70812 0xe601086f30de2 0x3c009811f0a89 0x51413f8069022a)) (q (w 0x3f425b85091196 0x14343df84ce8027 0x12dc07b882f045a 0x68404b86ee80b3) (w 0x102400786ed06de 0xaa40ac862700b2 0x1be407e84b70032 0x16601080390026))))) (q (q (q (q (w 0x274103804702e5 0x95c183830b0c4e 0x6417e855b05ba 0x4c37c84b70a12) (w 0x11e01081ad0072 0x5c0278977017d 0x33c48a8071046e 0xfdc376806d0c86)) (q (w 0x1be402c81ad008e 0x1b4437980390026 0x3a009c0190042 0xd2425b80fd0342) (w 0x119c37886ef07a2 0x8400c801308ca 0x5e00486be8027 0x1d82009c0210026))) (q (q (w 0x1c1200cc81903f6 0x1b2a010c64f0442 0x86010866b000a 0x67409881c709a5) (w 0x2454010403981ee 0x2ea010c7050c9e 0x2d437b4047893a 0x55a010c64f0042)) (q (w 0x1c72027c923097a 0x34360405980d6 0x1ae08d86f880d3 0xfe225803f0899) (w 0x1c1a036c18304e1 0x7c12a406980d2 0x1be0248014803f 0x7e1588029003d)))) (q (q (q (w 0xa6070803301cd 0x5fc49c84bb01d1 0x154c1fb80bc80e3 0x128c25684bb012a) (w 0xa6402184d10a86 0xd9c07682e7040e 0x23ac038800f0a3e 0x19841f981890a16)) (q (w 0x1fc02c81bb0e0e 0x4c384400f80d2 0x1c04010800f0087 0x214010400f928e) (w 0x3c0e2814280e3 0x21940148040801f 0x10605a8029825a 0x1b0a039c12d01b1))) (q (q (w 0x940b840798012 0x1bb203dc02100b2 0x1b54007807b0082 0x3e02c80250e02) (w 0x3c01080250085 0x1c02007c14300b2 0x4c00e4025836e 0x18c01687e0803b)) (q (w 0x24c0df402d816a 0x165c2b085d3015a 0xb605a802d0b22 0x2d401e80350bd1) (w 0xc03540358042 0x2a2031c0690083 0x1194258817b05d6 0x18e031802080d3)))))) (q (q (q (q (q (w 0x39c028821706cd 0x2574257834480a3 0x4b4028403f807e 0x1c0406a85a70b66) (w 0xaec123844e80a3 0x137411d856d007a 0x15ac2c880510432 0xf606a87010b5e)) (q (w 0xf601e825106cd 0x16742d785df007d 0x5e41b3403f8b4e 0xd40aa803e80a3) (w 0xf6015803d0826 0x18c01fc25b0dd9 0x2d4028803c80d7 0x940358003007b))) (q (q (w 0x14600780630042 0xb2035c1bd051d 0x384073801b0066 0x42200dc12d016a) (w 0x12410d805d00d6 0x840288461002a 0x1b52016c00f00c6 0x6d42b640338366)) (q (w 0x5442098153006a 0x12612d8048806b 0x532028c063002a 0x66c1bb811700ae) (w 0x5441498791036a 0x1a4019806300a2 0x1ba028c02108ca 0xac15a85af006a)))) (q (q (q (w 0x940288003016a 0x18c016846500d2 0x96010800f0066 0x76012801d0041) (w 0x118400d40258df2 0x1c8c3728071007a 0x1c200dc02100fa 0x9405a801b0052)) (q (w 0x7439186e5001e 0x3c009872e801f 0x1bea007c021003a 0x5c4010401b8026) (w 0x840018016803b 0x25bc0074017803a 0x7241834017802e 0xaa4070801f0046))) (q (q (w 0x1b5400986fb025a 0x840b880210e02 0x7405a801a803b 0x3e0108017001e) (w 0x3c01080030035 0x2431e4003802e 0x5e03e8642801f 0xe001804d0041)) (q (w 0x76001810b0ca9 0x3ca00fc00301a5 0xc08340218006 0x96001813c8047) (w 0x3c2014c00301d5 0xc02a402b8006 0xce0018146805b 0xc201ac0030b51))))) (q (q (q (q (w 0xc06040318006 0x14600180c2807b 0x24202ac0030249 0xc08240578006) (w 0x18e001814e80bb 0x1da034c0030111 0xc0b2406b8006 0x1c6001813680df)) (q (w 0x17a01dc0030075 0xc01b405f8006 0xa7c15681988007 0xde0468733109e) (w 0x42401981f90129 0x6a200ec01d02c2 0x230c039403380a2 0x143c173812d01f2))) (q (q (w 0x1de03a814280a3 0x1c1200dc01b0ded 0x9c40b40438086 0x1c141d3807702d2) (w 0x12c0a5811280ef 0x154186820701ce 0x1bc04f806b0532 0x692037c1a7035a)) (q (w 0x1840b7802b0306 0x1bc03580550296 0x15628680fa8057 0x1e0038035126d) (w 0x8c04f805f004d 0x1c7c0c7872c806b 0xc600d802b0062 0x6a00ec01d0285)))) (q (q (q (w 0x740d58645108a 0x1240a1401d8c8a 0x1c040284049803a 0xfc36a802b003a) (w 0xfe0248845003a 0x20c0c681af01ed 0x12fc0c840498026 0x3dc0d786dd008e)) (q (w 0x11dc02780ff0056 0x2452015c0490026 0x4c03b802b006a 0xfc00d80430062) (w 0x232200ec01d05fa 0x1403b402b85d2 0x184018c0090dee 0x4ac039401d803a))) (q (q (w 0xfe459803585ce 0x64c2f083450bd1 0x104c086842d0ade 0x179c01584b30662) (w 0xd420283fd0c1a 0x226c1b3886510ea 0xf4019402b8372 0xd605c86c48067)) (q (w 0x5600e80150e25 0x5201ec01d0df9 0x7403c803d108a 0x150200ac01d0e22) (w 0x1d8201ec02100aa 0xe5c1fe8037011e 0x1e6c42787331102 0x143c34688bd05ce))))))) (q (q (q (q (q (w 0x123c01e4037802a 0x4b4015803e807b 0x1b9401e84288057 0xa640158321064e) (w 0xb9c1b380ed040e 0x220400385aa8057 0x4b41b388c3006e 0x191400a850f0d1a)) (q (w 0x12b40a4885c800f 0x134c2688025091e 0xd9c07682070532 0x960ce802105ce) (w 0x94380802b0dd9 0x4742a140258e0e 0x7c44a888eb03a6 0x164038850b0312))) (q (q (w 0x9422f846108ce 0x191438380210046 0x1c040034021802a 0x38a003c6c10042) (w 0x394185804b040e 0xb7413a80c7035a 0x8c285818904e2 0x1c1406e80068043)) (q (w 0x1c4228016800f 0x96327800f801e 0x62015c25b000d 0x1c20182c10cae) (w 0xde192893e8033 0x6201ec48110d5 0x104c0478053018a 0x5401e80370a1e)))) (q (q (q (w 0x5b40224019800e 0x100c43580d10cae 0x136c0624037800e 0x1c00c893f006e) (w 0x100c01a4019802a 0x1c00c84610012 0xac020802b002a 0x1b2a015c025000e)) (q (w 0x1cac006803584b6 0x1c012802b108a 0x19ac13986f6801b 0xac00686cb000a) (w 0x1a002c007004a 0x2114003825b002e 0x104003400d800e 0x119c00c400d801a))) (q (q (w 0x14006800f002a 0x4fc0178630801b 0x1c0678035005a 0x16012800d000a) (w 0x142401182fb00d9 0x79c0008708800f 0x14220801b0026 0xa400f400d803a)) (q (w 0x14021400f8066 0x5e006864e802b 0x9d40348187001d 0x1c284802300c6) (w 0x1a40e181a28033 0x16c13882f90afe 0x1cb42848023030e 0x25200fc005001a))))) (q (q (q (q (w 0x26c034857f0fda 0x4e40d4800f00ae 0x1c0148019003e 0x66002800d0e5a) (w 0x37c1fb804b0071 0x33c00c80270e6a 0x1cb400d8017035a 0x660028015001a)) (q (w 0x17400782730cd5 0x5400b80190016 0x3439680070036 0x840404007800a) (w 0x1c6a005c007009a 0x1c005872d0006 0x243964003800a 0x1e00280030d9e))) (q (q (w 0x482004c0050035 0x1b2c28480110076 0xe00180070026 0x1cb423380010085) (w 0x1400480030e2a 0x7340014001803a 0x1941a7867a8007 0x4c0b980f701fe)) (q (w 0xa2003c01d0276 0x27c045810f0446 0x39407080670096 0x4ec00381af081a) (w 0x6b403a80030362 0x4c3278043019e 0x1dc0044003800a 0x400986cb0006)))) (w 0x62 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h81 h91 h92 h100 h108 h112 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u107 := (R u112 (R u108 (R u100 Z2254 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2260 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2266 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2267 100) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755629 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),(R u15 Z2400 15),Z3774⟩,⟨(R Z377 u136 136),(R u21 Z1456 21),(R u37 (R u21 Z2716 21) 37),Z4006⟩,⟨Z689,Z1620,(R u121 Z2977 121),(R Z4127 u107 107)⟩,⟨(R Z962 u27 27),(R u101 Z1937 101),Z3412,(R Z962 u27 27)⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1217 120),Z2551,Z3898⟩,⟨Z460,Z1507,(R u120 Z2793 120),Z4033⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 (R u1 Z1666 1) 37),(R u121 Z3138 121),(R Z4157 u124 124)⟩,⟨Z1016,(R Z2009 u104 104),Z3503,Z1016⟩⟩,⟨⟨(R u65 Z116 65),(R u121 (R u91 Z1265 91) 121),Z2594,(R Z3927 u76 76)⟩,⟨Z491,Z1530,(R u120 Z2842 120),(R Z4069 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R Z3206 u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3598,Z1076⟩⟩,⟨⟨(R u100 Z186 100),(R Z1336 u92 92),Z2649,(R Z3951 u107 107)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1557,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩,⟨Z921,(R u101 Z1889 101),Z3317,Z921⟩,⟨Z1129,Z2346,Z3651,Z1129⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1187,(R u112 Z2416 112),Z3817⟩,⟨(R Z404 u104 104),(R u21 Z1467 21),(R u101 (R u85 Z2742 85) 101),Z4017⟩,⟨Z718,(R (R Z1630 u64 64) u160 160),(R u121 (R u91 Z3038 91) 121),(R Z4132 u107 107)⟩,⟨(R u91 Z971 91),Z1958,Z3445,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z64 65),Z1222,(R (R Z2562 u58 58) u178 178),(R Z3908 u107 107)⟩,⟨Z469,Z1513,Z2797,(R Z4039 u106 106)⟩,⟨(R u15 Z780 15),(R u101 (R u65 Z1692 65) 101),Z3158,Z4161⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),Z3519,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2613,(R Z3933 u76 76)⟩,⟨(R u15 Z513 15),Z1537,(R (R u120 (R Z2906 u104 104) 120) u128 128),Z4074⟩,⟨Z883,(R u100 Z1797 100),(R Z3210 u128 128),Z883⟩,⟨(R u21 Z1081 21),(R u37 Z2284 37),Z3609,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1340 u92 92),(R (R Z2670 u36 36) u56 56),Z3956⟩,⟨(R u15 Z619 15),(R u15 Z1569 15),(R u121 Z2933 121),Z4101⟩,⟨Z925,(R u101 Z1896 101),Z3322,Z925⟩,⟨(R u21 Z1133 21),(R u112 Z2358 112),Z3666,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1194,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3824⟩,⟨(R u1 Z420 1),(R u85 Z1482 85),Z2770,(R Z4023 u106 106)⟩,⟨(R u15 Z725 15),Z1635,(R u57 Z3111 57),(R Z4145 u124 124)⟩,⟨Z989,(R u37 Z1969 37),Z3488,Z989⟩⟩,⟨⟨Z88,(R u120 Z1227 120),Z2580,(R Z3915 u124 124)⟩,⟨Z473,Z1518,Z2824,Z4044⟩,⟨Z788,Z1729,Z3178,Z788⟩,⟨(R u21 Z1050 21),Z2135,Z3525,(R u21 Z1050 21)⟩⟩,⟨⟨Z152,Z1305,(R (R Z2619 u59 59) u179 179),(R Z3938 u76 76)⟩,⟨Z521,Z1541,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z4081 u106 106)⟩,⟨Z898,(R (R u100 Z1867 100) u104 104),(R (R (R Z3234 u59 59) u64 64) u191 191),Z898⟩,⟨(R u85 Z1103 85),(R Z2299 u173 173),Z3637,(R u85 Z1103 85)⟩⟩,⟨⟨Z336,(R (R u91 Z1389 91) u92 92),(R u120 (R u100 Z2679 100) 120),Z3981⟩,⟨(R Z643 u5 5),Z1583,(R u121 Z2937 121),(R Z4117 u106 106)⟩,⟨(R Z931 u81 81),(R u37 Z1906 37),Z3328,(R Z931 u81 81)⟩,⟨(R u21 Z1144 21),(R u112 Z2370 112),Z3742,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1206 u56 56),(R Z2537 u81 81),Z3868⟩,⟨(R u65 Z441 65),Z1500,(R Z2777 u56 56),Z4028⟩,⟨(R u15 Z734 15),(R (R Z1655 u92 92) u128 128),(R u57 Z3124 57),Z4149⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),Z3496,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z101 1),(R u57 Z1242 57),Z2590,(R Z3922 u76 76)⟩,⟨Z478,Z1524,(R u120 Z2838 120),Z4049⟩,⟨(R Z803 u48 48),(R u100 Z1750 100),(R (R Z3183 u58 58) u190 190),(R Z803 u48 48)⟩,⟨(R u85 Z1060 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3557,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2644,Z3944⟩,⟨Z566,Z1545,(R u57 Z2925 57),Z4087⟩,⟨Z904,(R u37 Z1879 37),(R Z3260 u128 128),Z904⟩,⟨(R u85 Z1108 85),Z2325,Z3644,(R u85 Z1108 85)⟩⟩,⟨⟨Z364,(R u91 Z1393 91),(R u120 Z2686 120),(R Z3995 u106 106)⟩,⟨Z678,(R u91 Z1592 91),(R u121 Z2941 121),(R Z4122 u106 106)⟩,⟨Z942,(R u37 Z1912 37),Z3359,Z942⟩,⟨(R u85 Z1159 85),Z2394,Z3756,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),(R u15 Z2401 15),Z3794⟩,⟨(R Z379 u136 136),(R u21 Z1458 21),(R u37 (R u21 Z2719 21) 37),(R Z4011 u124 124)⟩,⟨Z690,(R (R Z1627 u28 28) u160 160),(R u121 Z2979 121),(R Z4128 u107 107)⟩,⟨(R u91 Z967 91),(R u101 Z1939 101),Z3415,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1218 120),Z2553,Z3901⟩,⟨Z462,Z1510,(R u120 Z2794 120),Z4035⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),Z4158⟩,⟨(R Z1036 u92 92),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3505,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1268 121),Z2600,(R (R Z3929 u76 76) u106 106)⟩,⟨Z502,Z1532,Z2849,Z4071⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R Z3207 u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3601,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1337 u92 92),Z2651,Z3953⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u15 Z1561 15),(R u121 Z2930 121),(R Z4098 u124 124)⟩,⟨Z922,(R u101 Z1890 101),Z3318,Z922⟩,⟨(R u21 Z1130 21),Z2347,Z3661,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1188,(R (R Z2434 u79 79) u107 107),Z3820⟩,⟨(R Z405 u104 104),(R Z1470 u157 157),(R u101 (R u85 Z2745 85) 101),Z4019⟩,⟨Z719,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 (R u91 Z3040 91) 121),Z4141⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),Z3449,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1223 120),(R (R Z2563 u58 58) u178 178),Z3910⟩,⟨Z470,Z1514,Z2804,(R Z4040 u107 107)⟩,⟨(R u15 Z782 15),(R u101 (R u65 Z1698 65) 101),Z3166,(R Z4165 u124 124)⟩,⟨(R Z1041 u92 92),(R u57 Z2074 57),Z3521,(R Z1041 u92 92)⟩⟩,⟨⟨Z141,Z1293,(R (R Z2615 u59 59) u179 179),(R Z3934 u76 76)⟩,⟨Z516,Z1538,(R (R u120 Z2907 120) u128 128),(R Z4076 u124 124)⟩,⟨Z894,(R u100 Z1801 100),Z3211,Z894⟩,⟨(R u21 Z1083 21),(R u37 Z2285 37),Z3613,(R u21 Z1083 21)⟩⟩,⟨⟨(R u15 Z308 15),(R u91 Z1384 91),(R u120 Z2674 120),(R Z3958 u124 124)⟩,⟨(R u15 Z621 15),(R u15 Z1573 15),(R u121 Z2934 121),Z4102⟩,⟨Z927,(R u101 Z1901 101),Z3323,Z927⟩,⟨(R u21 Z1140 21),(R u112 Z2359 112),Z3668,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R u57 Z2490 57),Z3825⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),Z2771,(R Z4024 u107 107)⟩,⟨(R u15 Z729 15),Z1640,(R u57 Z3112 57),Z4146⟩,⟨Z990,(R u37 Z1970 37),Z3491,Z990⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1228 120),Z2586,Z3917⟩,⟨Z474,Z1519,(R Z2829 u56 56),Z4045⟩,⟨Z789,Z1732,(R (R (R Z3179 u58 58) u64 64) u190 190),Z789⟩,⟨(R u21 Z1052 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3546,(R u21 Z1052 21)⟩⟩,⟨⟨Z155,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2627,(R Z3939 u76 76)⟩,⟨(R u15 Z525 15),Z1542,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z4082 u106 106)⟩,⟨Z899,(R u37 Z1873 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z899⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3639,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R u91 Z1390 91) u92 92),(R u120 Z2680 120),Z3983⟩,⟨Z654,(R u91 Z1584 91),(R u121 Z2938 121),(R Z4118 u106 106)⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z3351,(R Z932 u81 81)⟩,⟨(R Z1154 u151 151),(R u112 Z2371 112),Z3745,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1213,Z2541,Z3871⟩,⟨(R u65 Z443 65),Z1501,(R u120 Z2790 120),Z4029⟩,⟨(R u15 Z735 15),(R Z1656 u128 128),Z3129,(R Z4151 u124 124)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),Z3498,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),Z2591,(R Z3923 u76 76)⟩,⟨Z479,Z1525,(R u120 Z2839 120),Z4065⟩,⟨(R u112 Z818 112),(R u100 Z1751 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u112 Z818 112)⟩,⟨(R u85 Z1062 85),Z2188,Z3559,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1331,Z2645,Z3946⟩,⟨Z567,Z1546,(R u57 Z2926 57),Z4088⟩,⟨Z906,(R u37 Z1880 37),(R Z3261 u128 128),Z906⟩,⟨(R u85 Z1109 85),Z2329,Z3645,(R u85 Z1109 85)⟩⟩,⟨⟨Z370,(R u21 Z1449 21),(R u100 Z2689 100),(R Z3997 u107 107)⟩,⟨Z683,(R u91 Z1597 91),(R u121 Z2942 121),(R Z4123 u106 106)⟩,⟨Z943,(R u37 Z1913 37),Z3375,Z943⟩,⟨(R u85 Z1166 85),(R u15 Z2395 15),Z3765,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),(R u15 Z2402 15),Z3810⟩,⟨(R Z402 u104 104),(R u21 Z1462 21),(R u37 (R u21 Z2720 21) 37),Z4013⟩,⟨(R Z692 u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2981 121),(R (R Z4130 u107 107) u124 124)⟩,⟨Z969,(R u101 Z1941 101),Z3417,Z969⟩⟩,⟨⟨(R u65 Z62 65),Z1219,Z2557,Z3903⟩,⟨Z463,Z1511,(R u120 Z2795 120),Z4036⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u121 Z3144 121),Z4159⟩,⟨(R Z1037 u92 92),Z2064,Z3506,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 (R u91 Z1274 91) 121),Z2606,(R (R Z3930 u76 76) u107 107)⟩,⟨(R (R Z507 u76 76) u106 106),Z1533,Z2850,Z4072⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1787 u36 36),(R Z3208 u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1078 21),Z2276,Z3602,(R u21 Z1078 21)⟩⟩,⟨⟨Z287,(R Z1338 u92 92),Z2656,Z3954⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1562,(R u121 Z2931 121),Z4099⟩,⟨Z923,(R u101 Z1891 101),Z3319,Z923⟩,⟨(R u21 Z1131 21),Z2348,Z3663,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1190,(R u112 (R u108 Z2462 108) 112),Z3821⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z4020⟩,⟨Z720,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3105,Z4142⟩,⟨(R u91 Z982 91),(R u37 Z1960 37),Z3471,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1224 120),(R (R Z2565 u58 58) u178 178),Z3911⟩,⟨Z471,Z1515,Z2806,Z4042⟩,⟨(R u15 Z783 15),(R u101 (R u65 Z1704 65) 101),Z3167,(R Z4166 u124 124)⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3522,(R u21 Z1044 21)⟩⟩,⟨⟨Z146,Z1294,(R (R Z2616 u59 59) u179 179),(R Z3935 u76 76)⟩,⟨(R u15 Z517 15),Z1539,(R u120 (R Z2908 u104 104) 120),Z4077⟩,⟨Z896,(R Z1817 u107 107),(R (R (R Z3232 u59 59) u64 64) u191 191),Z896⟩,⟨(R u21 Z1085 21),(R u37 Z2287 37),Z3632,(R u21 Z1085 21)⟩⟩,⟨⟨(R u15 Z317 15),(R u91 Z1387 91),(R u100 Z2676 100),Z3959⟩,⟨(R u15 Z622 15),(R Z1575 u27 27),(R u121 Z2935 121),(R (R Z4114 u106 106) u107 107)⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z3325,Z929⟩,⟨(R u21 Z1141 21),Z2365,Z3670,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1199,Z2511,Z3854⟩,⟨(R Z429 u137 137),(R u85 Z1488 85),(R Z2774 u56 56),Z4026⟩,⟨(R u15 Z730 15),Z1646,(R u57 Z3117 57),Z4147⟩,⟨Z992,(R u37 Z1971 37),Z3493,Z992⟩⟩,⟨⟨(R u1 Z91 1),Z1229,Z2588,(R Z3918 u76 76)⟩,⟨Z475,Z1520,(R Z2830 u56 56),(R Z4047 u124 124)⟩,⟨Z791,(R Z1734 u36 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z791⟩,⟨(R u21 Z1057 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3547,(R u21 Z1057 21)⟩⟩,⟨⟨Z158,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2641,Z3941⟩,⟨(R u15 Z530 15),Z1543,(R u57 Z2923 57),(R Z4083 u107 107)⟩,⟨Z901,(R u37 Z1875 37),(R Z3258 u128 128),Z901⟩,⟨(R u85 Z1106 85),(R u101 Z2313 101),Z3641,(R u85 Z1106 85)⟩⟩,⟨⟨Z354,(R (R u91 Z1391 91) u92 92),(R u100 Z2683 100),Z3987⟩,⟨Z671,(R u91 Z1586 91),(R u121 Z2939 121),(R Z4119 u106 106)⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),Z3352,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),Z2375,Z3746,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z1215 120),Z2547,Z3872⟩,⟨(R u65 Z447 65),Z1503,(R u120 Z2791 120),(R Z4031 u124 124)⟩,⟨(R u15 Z736 15),(R (R Z1657 u92 92) u128 128),(R u121 Z3132 121),Z4152⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),Z3500,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1254 57),Z2592,(R Z3925 u76 76)⟩,⟨Z480,Z1527,(R u120 Z2840 120),Z4066⟩,⟨(R u112 Z819 112),(R u100 Z1754 100),Z3204,(R u112 Z819 112)⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3560,(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1334,Z2646,Z3947⟩,⟨Z576,Z1553,(R u57 Z2927 57),Z4090⟩,⟨Z908,(R u37 Z1885 37),(R Z3262 u128 128),Z908⟩,⟨(R u85 Z1111 85),Z2335,Z3647,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z375 u136 136),(R u21 Z1452 21),(R u120 (R u100 Z2692 100) 120),Z4001⟩,⟨Z684,Z1606,(R u121 Z2943 121),(R Z4125 u107 107)⟩,⟨Z946,(R u37 Z1914 37),Z3385,Z946⟩,⟨(R u85 Z1167 85),(R u15 Z2398 15),Z3769,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1182,(R u112 Z2411 112),Z3816⟩,⟨(R Z403 u104 104),(R u21 Z1464 21),(R u101 (R u85 Z2736 85) 101),Z4015⟩,⟨Z700,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3036 121),(R Z4131 u107 107)⟩,⟨(R u91 Z970 91),(R Z1957 u104 104),Z3418,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1221 120),Z2560,(R Z3907 u106 106)⟩,⟨Z466,Z1512,Z2796,Z4037⟩,⟨(R u15 Z778 15),(R u37 (R u1 Z1678 1) 37),(R u121 Z3150 121),Z4160⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),Z3517,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 (R u91 Z1277 91) 121),Z2610,(R Z3932 u76 76)⟩,⟨Z512,Z1536,Z2858,Z4073⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1788 u36 36),Z3209,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1080 21),(R u37 Z2278 37),Z3604,(R u21 Z1080 21)⟩⟩,⟨⟨Z288,Z1339,Z2662,Z3955⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u15 Z1563 15),(R u121 Z2932 121),Z4100⟩,⟨Z924,(R u101 Z1892 101),Z3321,Z924⟩,⟨(R u21 Z1132 21),(R Z2353 u48 48),Z3665,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1193,(R u112 (R u108 Z2468 108) 112),Z3823⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),Z2753,Z4021⟩,⟨Z723,Z1634,(R u57 Z3106 57),Z4143⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),Z3475,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1226 120),(R (R Z2567 u58 58) u178 178),Z3913⟩,⟨Z472,Z1516,Z2823,Z4043⟩,⟨(R u15 Z785 15),Z1712,Z3168,Z4167⟩,⟨(R u21 Z1048 21),(R u57 Z2080 57),Z3524,(R u21 Z1048 21)⟩⟩,⟨⟨Z149,Z1296,(R (R Z2618 u59 59) u179 179),(R (R Z3937 u76 76) u124 124)⟩,⟨(R u15 Z519 15),Z1540,(R (R u120 (R Z2909 u104 104) 120) u128 128),Z4078⟩,⟨Z897,(R u108 (R u100 Z1864 100) 108),(R (R (R Z3233 u59 59) u64 64) u191 191),Z897⟩,⟨(R Z1102 u150 150),(R u37 Z2290 37),Z3635,(R Z1102 u150 150)⟩⟩,⟨⟨(R Z323 u5 5),(R (R u91 Z1388 91) u92 92),Z2677,Z3960⟩,⟨(R u15 Z634 15),(R u91 Z1580 91),(R u121 Z2936 121),(R Z4116 u106 106)⟩,⟨(R Z930 u81 81),Z1905,Z3327,(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R u112 Z2369 112),Z3696,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1205 u56 56),(R u121 Z2516 121),Z3866⟩,⟨(R u65 Z434 65),Z1496,(R Z2776 u56 56),Z4027⟩,⟨(R u15 Z731 15),(R (R Z1654 u92 92) u128 128),(R u57 Z3118 57),Z4148⟩,⟨Z1001,(R u37 Z1972 37),Z3495,Z1001⟩⟩,⟨⟨(R u1 Z92 1),Z1235,Z2589,(R Z3920 u76 76)⟩,⟨Z477,Z1521,(R u120 Z2837 120),Z4048⟩,⟨Z794,(R Z1735 u36 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z794⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3553,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2642,Z3943⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1544,(R u57 Z2924 57),(R Z4084 u107 107)⟩,⟨Z903,(R u37 Z1876 37),(R Z3259 u128 128),Z903⟩,⟨(R u85 Z1107 85),(R u101 Z2317 101),Z3642,(R u85 Z1107 85)⟩⟩,⟨⟨Z359,(R (R u91 Z1392 91) u92 92),(R u120 (R u100 Z2685 100) 120),Z3990⟩,⟨Z677,Z1588,(R u121 Z2940 121),(R (R Z4121 u106 106) u124 124)⟩,⟨Z936,(R u37 Z1911 37),Z3353,Z936⟩,⟨(R u85 Z1157 85),Z2382,Z3749,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1216,Z2548,(R Z3895 u76 76)⟩,⟨Z459,Z1504,(R u120 Z2792 120),Z4032⟩,⟨(R u15 Z741 15),(R (R Z1658 u92 92) u128 128),(R u121 Z3137 121),Z4153⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),Z3501,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1256 u27 27),Z2593,(R Z3926 u76 76)⟩,⟨Z484,Z1529,(R u120 Z2841 120),(R Z4068 u106 106)⟩,⟨(R u112 Z823 112),Z1765,(R Z3205 u128 128),(R u112 Z823 112)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3561,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1335 u92 92),Z2647,(R Z3950 u106 106)⟩,⟨(R (R Z587 u44 44) u140 140),(R u15 Z1556 15),(R u57 Z2928 57),Z4091⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),Z3263,Z920⟩,⟨(R u85 Z1112 85),Z2336,Z3649,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z376 u136 136),(R u21 Z1455 21),(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨Z687,Z1608,(R u121 Z2945 121),(R Z4126 u107 107)⟩,⟨(R Z957 u27 27),(R u101 Z1936 101),Z3388,(R Z957 u27 27)⟩,⟨(R u85 Z1168 85),Z2399,Z3773,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
