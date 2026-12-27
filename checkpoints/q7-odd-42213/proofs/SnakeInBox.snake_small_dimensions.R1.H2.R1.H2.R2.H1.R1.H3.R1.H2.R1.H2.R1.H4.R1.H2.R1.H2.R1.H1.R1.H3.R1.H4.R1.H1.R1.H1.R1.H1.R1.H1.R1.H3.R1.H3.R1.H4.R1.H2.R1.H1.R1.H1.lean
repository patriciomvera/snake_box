import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 12080144436) (lf 286727) (lf 286727)) (lf 11879686309) (lf 1679501) (lf 2056411)) (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (lf 169328347856932) (lf 1540282755446358038) (lf 3522857)) (node (lf 102815008792731) (lf 34638576148511) (lf 1585320401457250336) (lf 3490135)) (node (lf 55528894275589) (lf 98531217785703672605851654) (lf 16980484269) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 14362001462) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 1712209) (lf 8389599329)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16644473000) (lf 136904298930389) (lf 3506485)) (node (lf 52231030431767) (lf 11806208975238779502624) (lf 130307497435301) (lf 3539301)) (node (lf 1368103) (lf 44535120453701) (lf 16040714415) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 12885778496) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 15101206729) (lf 3522821)) (node (lf 810733704834072708) (lf 35738221977629) (lf 15101288605) (lf 3522881)) (node (lf 4362346527) (lf 1728707) (lf 130857387704518) (lf 3539315)) (node (lf 22542605918217) (lf 119311039013001) (lf 2056437) (lf 136350046027806))) (node (node (node (lf 79791760605864921497911300) (lf 1925187) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12953460905) (lf 14698569875) (lf 3277083)) (node (lf 118208171532423) (lf 106115557138589) (lf 1135030266031145116) (lf 3195211)) (node (lf 106113677893777) (lf 125907571875973) (lf 909419) (lf 3211649)) (node (lf 385059) (lf 1794243) (lf 16980549845) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 6376005711) (lf 8389615677)) (node (node (lf 96217938927759) (lf 15772319828) (lf 96217938927759) (lf 96217938927759)) (lf 9002857884217955877012) (lf 118761685926086) (lf 3260715)) (node (lf 1286173) (lf 12953575611) (lf 123709555343520) (lf 3318163)) (node (lf 95119098552453) (lf 113812943986823) (lf 130307497500845) (lf 92369446043676))) (node (node (node (lf 13221601413) (lf 876598) (lf 13221601413) (lf 13221601413)) (lf 91277957943850287122137102) (lf 12396644407632502292496) (lf 211114286383168)) (node (node (lf 10109185075051814371347) (lf 126459138850916) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 8254890043) (lf 1117015867454570708) (lf 3473719)) (node (lf 105014166282391) (lf 12953575585) (lf 1099004218327990436) (lf 3457383)) (node (lf 56628540153895) (lf 57729259970569) (lf 15973843120) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 13422362691) (lf 11208417415) (lf 11208417415)) (lf 11215908654132681342992) (lf 1728595) (lf 3195149)) (node (lf 3691175955) (lf 33538661785629) (lf 15101239501) (lf 3293509)) (node (lf 4362346525) (lf 55530505183301) (lf 1071983720075411622) (lf 3449251)) (node (lf 10920940892388331929636) (lf 972891882211819656) (lf 2056419) (lf 442403))) (node (node (node (lf 110512261111941) (lf 16912449603) (lf 110512261111941) (lf 110512261111941)) (lf 3691421747) (lf 186922681647172) (lf 3490077)) (node (lf 117658348609670) (lf 139101174472861) (lf 53332690034775) (lf 3457357)) (node (lf 864779649745649808) (lf 7822338331541218279556) (lf 1958123) (lf 98965710602256)) (node (lf 1532077) (lf 7315529805) (lf 16443416757) (lf 13087604776)))) (node (node (node (node (lf 106662426886276) (lf 12080472116) (lf 106662426886276) (lf 106662426886276)) (lf 15906349229) (lf 7449862223) (lf 16980549869)) (node (node (lf 927837191354310790) (lf 125358687682646) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396149973036613654) (lf 118211594469526) (lf 3211569)) (node (lf 10537361549) (lf 12819325087) (lf 1053968771944571074) (lf 3440993)) (node (lf 99517413499013) (lf 127008023109831) (lf 1958119) (lf 10469531676))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 15101206735) (lf 3227907)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 12819325107) (lf 6376087635) (lf 3326269)) (node (lf 855771900802187414) (lf 869299194305052832) (lf 57731273482311) (lf 3195245)) (node (lf 88858040197222780681601030) (lf 12101532530700077023240) (lf 15839396016) (lf 13087522846))) (node (node (node (lf 2751537159) (lf 14362001475) (lf 2751537159) (lf 2751537159)) (lf 12953460911) (lf 6107619411) (lf 3391763)) (node (lf 5838725143) (lf 95509714830349899919622172) (lf 15101173917) (lf 3293511)) (node (lf 6509830161) (lf 55531042086981) (lf 66527500755017) (lf 3187075)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 1859763) (lf 14227767331))) (node (node (node (lf 15944059559941) (lf 123158724870216) (lf 15944059559941) (lf 15944059559941)) (lf 3691405331) (lf 22817710148) (lf 3227941)) (node (lf 18790662152) (lf 139100905906333) (lf 53332689936415) (lf 3391829)) (node (lf 811043) (lf 47834058006599) (lf 68726792429645) (lf 13087408144)) (node (lf 1417261) (lf 12249124497688531337228) (lf 2056315) (lf 123156577386536)))) (node (node (node (node (lf 4630814725) (lf 548918) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 16040714439) (lf 16779165886)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711590057) (lf 123709622509769) (lf 3375413)) (node (lf 18144022454295) (lf 35738356260897) (lf 59930162274341) (lf 3391845)) (node (lf 810742502202318980) (lf 8486430125394151096454) (lf 1958063) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 14027432137) (lf 3350935)) (node (node (lf 117110136283283) (lf 16643981419) (lf 117110136283283) (lf 117110136283283)) (lf 35738222026805) (lf 2056411) (lf 3350935)) (node (lf 1318945) (lf 680003) (lf 13208337187768711561254) (lf 3342703)) (node (lf 95668787273862) (lf 114912455614601) (lf 811091) (lf 123155906297886))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 106114751766673) (lf 14698586323) (lf 3473689)) (node (lf 47832446984211) (lf 103916399665309) (lf 16980287645) (lf 3457353)) (node (lf 123705863954589) (lf 97926681115943859833552900) (lf 66527500738601) (lf 3416479)) (node (lf 11342749833) (lf 1925325) (lf 16712114405) (lf 15435874339))) (node (node (node (lf 9887797121271134814221) (lf 15772221512) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1482805) (lf 9002984002601856041108) (lf 3375401)) (node (lf 50031738740763) (lf 1564735) (lf 6510338129) (lf 3539285)) (node (lf 29139809902597) (lf 56629748359175) (lf 16980484325) (lf 123154966773776)) (node (lf 4094009381) (lf 1679557) (lf 13946297033705294348346) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 15906480269) (lf 2056379)) (node (node (lf 918820095555379332) (lf 125358553464916) (lf 918820095555379332) (lf 918820095555379332)) (lf 169328817643556) (lf 1540278906820018198) (lf 3162411)) (node (lf 120407194837147) (lf 34638307647519) (lf 15101272273) (lf 3539287)) (node (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 15906480301) (lf 138548129792016))) (node (node (node (lf 13221568645) (lf 15033172022) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 53331750412361) (lf 8389599297)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16644571304) (lf 136903762026697) (lf 3522869)) (node (lf 52231030431759) (lf 12953575613) (lf 1099008066820260036) (lf 3359079)) (node (lf 30239724216359) (lf 40136939708425) (lf 16040960209) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 15772155968) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 123709085524113) (lf 3547567)) (node (lf 954848892909928580) (lf 68723839311925) (lf 16980336853) (lf 3547567)) (node (lf 6509830175) (lf 1859779) (lf 130857387704486) (lf 3252619)) (node (lf 57727112241189) (lf 972891882211819716) (lf 2007267) (lf 138549069316126))) (node (node (node (lf 110510650499207) (lf 1597547) (lf 110510650499207) (lf 110510650499207)) (lf 11879653521) (lf 8043744303020015894674) (lf 3293467)) (node (lf 86871553228934) (lf 139101174472885) (lf 1135030266031079580) (lf 3244363)) (node (lf 123705863938193) (lf 125908377247941) (lf 876643) (lf 85771570872336)) (node (lf 876591) (lf 1053962173398220994) (lf 16980549813) (lf 11274731560)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 7449747535) (lf 8389500989)) (node (node (lf 113810124972175) (lf 136353669906516) (lf 113810124972175) (lf 113810124972175)) (lf 1396149973036711974) (lf 118761685926038) (lf 3309867)) (node (lf 1279055281669775386) (lf 106115691307167) (lf 1859683) (lf 3342687)) (node (lf 125905692598437) (lf 127008023060679) (lf 9298226494919463764140) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 1925174) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 12396644407632502259728) (lf 3162371)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 8254906427) (lf 1117012018962530504) (lf 3506487)) (node (lf 87421577519247) (lf 12953559217) (lf 9003074083391570215076) (lf 3506535)) (node (lf 56627600613383) (lf 12101532530700077023300) (lf 130857723101360) (lf 10603642910))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 5839167571) (lf 3244301)) (node (lf 5838659603) (lf 68723570810925) (lf 16980386005) (lf 3342661)) (node (lf 6509830173) (lf 55531042054213) (lf 66527500755045) (lf 3473785)) (node (lf 10920940888539839889416) (lf 972891882211803272) (lf 2056403) (lf 12885426211))) (node (node (node (lf 110512261177481) (lf 16913031292) (lf 110512261177481) (lf 110512261177481)) (lf 3959857203) (lf 22817710162) (lf 3522845)) (node (lf 153933775552520) (lf 103915996946589) (lf 53332690034719) (lf 3211601)) (node (lf 303139) (lf 8412634141899923931268) (lf 1925347) (lf 9664118800)) (node (lf 1925293) (lf 7315497029) (lf 2039929) (lf 109962437656616)))) (node (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (lf 15906218125) (lf 14027448519) (lf 16980484285)) (node (node (lf 26939175837705) (lf 126458199326806) (lf 26939175837705) (lf 26939175837705)) (lf 11437260579116744491030) (lf 123709622509781) (lf 3244337)) (node (lf 10537312397) (lf 12819226783) (lf 1876069) (lf 3490145)) (node (lf 125906229502117) (lf 118211393151111) (lf 16040911055) (lf 13087506460))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 123709085573265) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 15435915366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325083) (lf 6376087579) (lf 3211583)) (node (lf 855771900802187406) (lf 1597507) (lf 57731273252903) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 12101532530700077006856) (lf 1007715) (lf 109961766567966))) (node (node (node (lf 4899020807) (lf 14362894422) (lf 4899020807) (lf 4899020807)) (lf 11879702673) (lf 5839151123) (lf 3375385)) (node (lf 3691175943) (lf 106115557187765) (lf 16980385949) (lf 3342663)) (node (lf 6510092321) (lf 55531042021381) (lf 66527500754985) (lf 3219847)) (node (lf 11879653543) (lf 1695949) (lf 1728691) (lf 14362001443))) (node (node (node (lf 24740957921293) (lf 125357748158536) (lf 24740957921293) (lf 24740957921293)) (lf 12550840499) (lf 14564368595) (lf 3309861)) (node (lf 153933775552520) (lf 7084401006900703232156) (lf 52232909938719) (lf 3424597)) (node (lf 1351717) (lf 56630151028807) (lf 68726792429613) (lf 109960827043856)) (node (lf 3288703013) (lf 14027432133) (lf 8389615707) (lf 125355600674856)))) (node (node (node (node (lf 9592613182895642705925) (lf 1597494) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 3288719375) (lf 13893165199) (lf 2048190)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16711688361) (lf 136904298930391) (lf 3391797)) (node (lf 34636831121435) (lf 4362592317) (lf 13134568226422340206660) (lf 3424613)) (node (lf 1026915284316102788) (lf 8486466154191170060422) (lf 16040714415) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 15101206733) (lf 3416479)) (node (node (lf 99516339626117) (lf 16644923512) (lf 99516339626117) (lf 99516339626117)) (lf 33539064504349) (lf 1794203) (lf 3408193)) (node (lf 2214846493) (lf 811075) (lf 13208364209916567142438) (lf 3482023)) (node (lf 126455112851590) (lf 119310502125705) (lf 811059) (lf 125354929586206))) (node (node (node (lf 4899086345) (lf 15302418532) (lf 4899086345) (lf 4899086345)) (lf 12953460909) (lf 14295916691) (lf 3490073)) (node (lf 47832447049751) (lf 139100906021045) (lf 16980222109) (lf 3490121)) (node (lf 106113677910161) (lf 125907840344261) (lf 57731139051561) (lf 3441021)) (node (lf 11879653513) (lf 1695939) (lf 16712114389) (lf 1925155))) (node (node (node (lf 86321394720901) (lf 136352864600136) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 1761367) (lf 3408169)) (node (lf 10404369013426501156891) (lf 35738356244535) (lf 53332689952801) (lf 3359063)) (node (lf 55528894308389) (lf 56630687948871) (lf 15906676941) (lf 125353990062096)) (node (lf 7315234853) (lf 15906480325) (lf 2072827) (lf 138549740404776))))) (node (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 1695823) (lf 16846119099)) (node (node (lf 918828892453707908) (lf 126458065109076) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058213) (lf 1540282755446259734) (lf 3195179)) (node (lf 981871590655615122) (lf 11732417495893935505438) (lf 15101272225) (lf 3211615)) (node (lf 88255274378863047984037892) (lf 118211393167559) (lf 139104127590605) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 15301640246) (lf 10000375941) (lf 10000375941)) (lf 4228243471) (lf 53331750395977) (lf 8389402689)) (node (node (lf 3422740499) (lf 136354475212896) (lf 3422740499) (lf 3422740499)) (lf 1531963) (lf 136904298930377) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 106115691421857) (lf 1099008066820260004) (lf 3408231)) (node (lf 56628003282983) (lf 44535120453641) (lf 16040960177) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 11215908654132681343016) (lf 14027399313) (lf 3383707)) (node (lf 1237015) (lf 68723839311917) (lf 14698586269) (lf 3178821)) (node (lf 53328528793617) (lf 1613893) (lf 127008761233574) (lf 3375481)) (node (lf 57727112241161) (lf 936859236700815496) (lf 2007251) (lf 11274616867))) (node (node (node (lf 110512261111943) (lf 16643981379) (lf 110512261111943) (lf 110512261111943)) (lf 12953460881) (lf 1744981) (lf 3391773)) (node (lf 117658348609682) (lf 106115557073053) (lf 1135026967093543068) (lf 3293515)) (node (lf 123708011454621) (lf 125907840311429) (lf 1007723) (lf 86871082516496)) (node (lf 10994736881380318609442) (lf 1679437) (lf 16443547861) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 6375989319) (lf 1711436586065690684)) (node (node (lf 113811198713999) (lf 138552693194836) (lf 113811198713999) (lf 113811198713999)) (lf 1396149973036711958) (lf 972895731106496662) (lf 3440943)) (node (lf 1279055281468424204) (lf 12953575599) (lf 6913040483) (lf 3375457)) (node (lf 125906229469349) (lf 118210990497927) (lf 1957999) (lf 10469425180))) (node (node (node (lf 13221666949) (lf 16643981366) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 123709085573321) (lf 3187075)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 1117015867454554312) (lf 3522871)) (node (lf 105014031999119) (lf 12953559201) (lf 1099008066820014244) (lf 3539303)) (node (lf 56628540203047) (lf 12101424440460528091144) (lf 130857723101360) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 6107603027) (lf 3457297)) (node (lf 2080563207) (lf 68723570810909) (lf 15101239453) (lf 3211591)) (node (lf 53328528777233) (lf 46734143692805) (lf 57731273498697) (lf 3506553)) (node (lf 10920940892388331929608) (lf 647245) (lf 2056371) (lf 1597475))) (node (node (node (lf 756683911430455428) (lf 116561655005256) (lf 756683911430455428) (lf 756683911430455428)) (lf 3557187603) (lf 186922681647172) (lf 3359007)) (node (lf 153933775552520) (lf 139100905971885) (lf 53332690001999) (lf 3260753)) (node (lf 319523) (lf 8412670172895966150788) (lf 2056427) (lf 105562780467216)) (node (lf 1532079) (lf 5167947789) (lf 25233924200) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 16040730831) (lf 1139548161054703804)) (node (node (lf 82209907429036952849072136) (lf 14362173526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953493673) (lf 119311441764553) (lf 3309873)) (node (lf 6936696433977169445004) (lf 864796144299262110) (lf 55531981545509) (lf 3514795)) (node (lf 125905692565637) (lf 127008023044231) (lf 16040911023) (lf 109961632350236))) (node (node (node (lf 4764803079) (lf 109964048269376) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 14027448465) (lf 3293443)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 9224227824150620029082) (lf 6107586587) (lf 3277119)) (node (lf 855771900802154638) (lf 565315) (lf 13208364209916567371846) (lf 3211631)) (node (lf 127005338443943) (lf 114912455614661) (lf 1007699) (lf 116558836432926))) (node (node (node (lf 2751537157) (lf 15033172035) (lf 2751537157) (lf 2751537157)) (lf 106114751766697) (lf 6107586579) (lf 3408153)) (node (lf 5838659591) (lf 106115557187741) (lf 16980287693) (lf 3375433)) (node (lf 88521357631633) (lf 97926090784102505085681668) (lf 57731273269289) (lf 3342715)) (node (lf 11879653541) (lf 1679555) (lf 1126034062429536434) (lf 15033172003))) (node (node (node (lf 42333143965709) (lf 126457259802696) (lf 42333143965709) (lf 42333143965709)) (lf 12148170899) (lf 14564368581) (lf 3211559)) (node (lf 18790744072) (lf 9298023808194401697948) (lf 12913153249393756454942) (lf 3473749)) (node (lf 29140078370853) (lf 56630687899719) (lf 13429720636300764741676) (lf 116557896908816)) (node (lf 4094042157) (lf 1712333) (lf 8389615675) (lf 126455112319016)))) (node (node (node (node (lf 9463472261) (lf 13422362678) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 16040714383) (lf 1949886)) (node (node (lf 7674638247921714299016) (lf 125359358771296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12886376616) (lf 136903762043081) (lf 3424565)) (node (lf 52231030448159) (lf 4362592289) (lf 13134568226422340206628) (lf 3457381)) (node (lf 1026919682362613892) (lf 8486466157489704943750) (lf 16040911055) (lf 125354795368476))) (node (node (node (lf 9597689991) (lf 125357211287616) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 123709085556881) (lf 3482023)) (node (node (lf 117110136348821) (lf 16912449643) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 15101288661) (lf 3473729)) (node (lf 53328528793629) (lf 1614019) (lf 13208364209366475784230) (lf 3359091)) (node (lf 126455515504774) (lf 119311039013061) (lf 679987) (lf 126454441230366))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 11879686289) (lf 14698602707) (lf 3522841)) (node (lf 47832446984199) (lf 139100906021021) (lf 1135030266031145164) (lf 3539273)) (node (lf 123705863954577) (lf 125908377215173) (lf 66527500509225) (lf 3539325)) (node (lf 792726454291169416) (lf 1794255) (lf 16712114357) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 138551887888456) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 52232641372183) (lf 3457321)) (node (lf 10404369013426501148690) (lf 35738356211759) (lf 6510338081) (lf 3408215)) (node (lf 55528088969221) (lf 56630687883271) (lf 15906676909) (lf 126453501706256)) (node (lf 7315365933) (lf 13758931085) (lf 16980599003) (lf 12080037940))))) (node (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 5436465223) (lf 2072701)) (node (node (lf 87420906365063) (lf 14227955796) (lf 87420906365063) (lf 87420906365063)) (lf 12148056213) (lf 119311441649815) (lf 3244331)) (node (lf 981886983818403986) (lf 106115691405471) (lf 15101206689) (lf 3277151)) (node (lf 88255274414894044026257412) (lf 127007486189767) (lf 139104127590573) (lf 10469269532))) (node (node (node (lf 11074117765) (lf 15435874358) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 53331750363153) (lf 8120967233)) (node (node (lf 5570224147) (lf 138553498501216) (lf 5570224147) (lf 5570224147)) (lf 4228358203) (lf 1008925627905638600) (lf 3408183)) (node (lf 86441664369572614550765582) (lf 12953575601) (lf 1062975421309026468) (lf 3424615)) (node (lf 30239321546759) (lf 57729259986953) (lf 15973843152) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 15101206673) (lf 3178761)) (node (lf 2080563219) (lf 68723839311901) (lf 16980336797) (lf 3227973)) (node (lf 2214830097) (lf 46734412161093) (lf 130857387475110) (lf 3408249)) (node (lf 10920688686960707141640) (lf 972888033719779464) (lf 2007219) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 16644595832) (lf 110510650499205) (lf 110510650499205)) (lf 1466419) (lf 186922681647172) (lf 3440925)) (node (lf 117657878806662) (lf 139101174472877) (lf 1135030265628426396) (lf 3342667)) (node (lf 123708011454609) (lf 125908377182341) (lf 1941739) (lf 92368640737296)) (node (lf 1433773) (lf 5436448837) (lf 16443547829) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 7449731143) (lf 16980599021)) (node (node (lf 783713206245908614) (lf 123159664394326) (lf 783713206245908614) (lf 783713206245908614)) (lf 1396146124410372118) (lf 118761685827734) (lf 3178801)) (node (lf 1279055281669775372) (lf 12953575583) (lf 15504023779) (lf 3408225)) (node (lf 125905424130181) (lf 127007083520135) (lf 1648378493627121710) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 16912449590) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 14027448521) (lf 3195139)) (node (node (lf 12013707411) (lf 136354743648356) (lf 12013707411) (lf 12013707411)) (lf 12685107355) (lf 1794139) (lf 3277117)) (node (lf 720663361889681550) (lf 12953460897) (lf 1892455) (lf 3178861)) (node (lf 56628540137479) (lf 12101532526851584983048) (lf 15973613744) (lf 10603749406))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 5704933395) (lf 3358995)) (node (lf 3691241495) (lf 68723570745373) (lf 16980385997) (lf 3227975)) (node (lf 4362346513) (lf 55530236715013) (lf 57731273498665) (lf 3539321)) (node (lf 10920940892388331913224) (lf 745539) (lf 1859795) (lf 13422362659))) (node (node (node (lf 900812293645844612) (lf 117661166649416) (lf 900812293645844612) (lf 900812293645844612)) (lf 3959873587) (lf 186922681647172) (lf 3178789)) (node (lf 18790744086) (lf 139100905971869) (lf 53332690001951) (lf 3375445)) (node (lf 417827) (lf 1630279) (lf 1941613) (lf 9664225296)) (node (lf 128655344124076) (lf 7315496973) (lf 16712106200) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 12885426230) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 14027448463) (lf 2048238)) (node (node (lf 97317584773257) (lf 15772336214) (lf 97317584773257) (lf 97317584773257)) (lf 16711688373) (lf 136903762043093) (lf 3326257)) (node (lf 1302559) (lf 1581121) (lf 57731139018789) (lf 3539297)) (node (lf 125906229436549) (lf 7896134315035445444742) (lf 1958095) (lf 116558702215196))) (node (node (node (lf 2617434119) (lf 116561118134336) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 123709085556937) (lf 3326211)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 1794259) (lf 3326271)) (node (lf 855771350710796430) (lf 581699) (lf 13208364209916567371814) (lf 3285391)) (node (lf 127004935774343) (lf 119311039013063) (lf 1007667) (lf 117658348077086))) (node (node (node (lf 4899020805) (lf 15033983072) (lf 4899020805) (lf 4899020805)) (lf 11879686313) (lf 14430150867) (lf 3424537)) (node (lf 5838921751) (lf 139101174472891) (lf 14295867549) (lf 3408201)) (node (lf 106113677910173) (lf 97926681079912863791333380) (lf 66527500738633) (lf 3391869)) (node (lf 97318121808009) (lf 1794253) (lf 16980582645) (lf 15301640227))) (node (node (node (lf 9887797121270329483268) (lf 13422649416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102266662445202) (lf 14564368533) (lf 3309863)) (node (lf 1269787) (lf 9298023808193998979228) (lf 1843297) (lf 3490133)) (node (lf 55528357437477) (lf 47833655336967) (lf 13429788191944845393964) (lf 117657408552976)) (node (lf 7315267629) (lf 15906513101) (lf 8255135803) (lf 11275165736)))) (node (node (node (node (lf 10000343173) (lf 14227767350) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 1071971074416623758) (lf 16779165886)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16644571316) (lf 123709622493385) (lf 3473717)) (node (lf 52231030431771) (lf 4362575905) (lf 13134550210374361710628) (lf 3506533)) (node (lf 1026919682631049348) (lf 1646665) (lf 16040911023) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 126456722931776) (lf 10134560903) (lf 10134560903)) (lf 35737416605737) (lf 14027432081) (lf 3514795)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 35738221977645) (lf 16980386011) (lf 3506497)) (node (lf 2214846481) (lf 1630403) (lf 131407143297191) (lf 3391859)) (node (lf 1384489) (lf 114912455598217) (lf 1666398938913718322) (lf 10604077086))) (node (node (node (lf 4899282953) (lf 15436636262) (lf 4899282953) (lf 4899282953)) (lf 106114751733905) (lf 14430134419) (lf 3195163)) (node (lf 118208171532435) (lf 106115557138605) (lf 1008926177527169180) (lf 3162443)) (node (lf 123708011454623) (lf 117111478853765) (lf 893035) (lf 3383707)) (node (lf 368675) (lf 1925327) (lf 16980549861) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 169328817643570) (lf 1540282755446358086) (lf 3506473)) (node (lf 87421711769747) (lf 35738356211743) (lf 6510223393) (lf 3473751)) (node (lf 55528894341157) (lf 98530627489893313900199942) (lf 16980484301) (lf 15771762704)) (node (lf 7315234829) (lf 1941709) (lf 16980598971) (lf 105565196386356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa2fcc5650bf1 0x13b423f48c186ea 0x112c24048c386f6 0xc2418681ee918b) (w 0x23263ac8718918f 0x194c32286fb0909 0x13bc466c0f31197 0x23462778484919f)) (q (w 0x1bea469c26904fd 0x16ec14748d58ebe 0x18fc39486ab0a72 0x121437f87010c7a) (w 0x18f61ba85550352 0x194c46bc75f0d49 0x3bc46dc28d11b3 0x1d643ab48dd84d2))) (q (q (w 0x149c2e1852c8eaf 0x14b606b80ee8a4f 0x194a46fc5cb0c2d 0x238e24088e191aa) (w 0xa32472c5bd0901 0x23a606d88e784d2 0x123a475c44b08d5 0xd7c23c48ed870a)) (q (w 0xb0413f435f817e 0x2342478c5bd11df 0x8c40de48d181a2 0x20542bc880c91e7) (w 0x22342bc888291eb 0x211c0af87c291ef 0xc2c0f748f9914e 0x143429a430b860e)))) (q (q (q (w 0x2014251880691f7 0x128c41b48fd9026 0x199247fc845106a 0x1d7c37746658eb2) (w 0x11a623486fb8df6 0x22943e0815f1089 0x240e3ac86ba9203 0x16fa11dc5990475)) (q (w 0x17ba39ec6450e7a 0x176c2f749058bae 0x242618981ee920f 0x186a34ec7490d39) (w 0x1cec37f490b861e 0x235c34c490d8e52 0x1862488c28b121f 0x16e428f49138b22))) (q (q (w 0x245e3ac86f0922b 0x15e429149198e1e 0x1c4e38a87129237 0x240e19089030d35) (w 0x247631d869b0501 0x199c379c7490de5 0x1402333c10f08de 0x17ec30a49199232)) (q (w 0x24861c6848e923f 0xf22491c54b1139 0x1d4c32f49258882 0x249e25985008cbf) (w 0xa2a494c25503dd 0xa2a110c2250442 0x9a414042258d4a 0x17742eb88149257))))) (q (q (q (q (w 0x171c2e68614925b 0x18fe31f8668925f 0xf4434587090dc9 0x16640f7466983ca) (w 0xb5c17385690dcb 0x2012498c6150b52 0x42499c87b0bba 0x16642d44935871a)) (q (w 0x24aa49cc579126f 0x1d643a349119222 0x9a4488493b8d36 0xf1c1f983c89223) (w 0x24fe10081ee927b 0x424a0c7590d35 0x1c54350486790ce 0xa044a2c6f71287))) (q (q (w 0x2526134894788da 0x252e38e873b0de9 0x11ba4a6c51f08da 0x1c5437b494f8b7a) (w 0x24d619f89348def 0x11b44a8c9170e8d 0x25563af872292a7 0x169a345c68b03c9)) (q (w 0x1c8c29a495787f6 0x95c2d849598c8a 0x18ec353495b8b02 0x9a44aec69b051a) (w 0x1ec4008495f9256 0x1a7634e875a8f63 0x17524b0c7490eb5 0xd7429449638972)))) (q (q (q (w 0x181630285d492cb 0x17ba4b3c5bd04fd 0x17ec30b49698946 0x25b63a1863092d7) (w 0x7ba4b7c0030d0e 0x1b8a4b8c2db05da 0x25b61e8800312da 0x25ce37887590dad)) (q (w 0xa2a2c2c5850a49 0xbc40f7497584d2 0x5ec28f42f185ba 0x18de31c863692ef) (w 0x1c6423385b90a35 0x1c0231cc63b0de2 0x25e635587198e2a 0x16ba4bdc5fd0ba9))) (q (q (w 0xd2c41a497d8842 0x189440b497f907a 0x260e2ec85ee9303 0xcc24c2c57b0a45) (w 0x160c1f14987856e 0xcfc2d785a90826 0x262e0f781d31313 0x180430182310372)) (q (w 0x13430b861d0ada 0x81c2d3498d8a7e 0xa6c18a42078b5e 0x176c24b85ee931f) (w 0x169c103858a9323 0x185c301898e9327 0x263e02682310372 0x6e42b686011315)))))) (q (q (q (q (q (w 0x263c1888617009a 0x14fe29f861d0462 0x7ba4c5c625106d 0x25e4147498f8c06) (w 0x265e20985ae932b 0x1e42467c0d1119d 0x16ba4ccc76f02aa 0x1c5436d499b847a)) (q (w 0x1976321865c8db7 0xd2c233499d81ea 0x1bce379875a933f 0x18c631986310005) (w 0x148a112c6450449 0x25cc1d646338bb2 0x195407a475b88e2 0x268e2de846a9343))) (q (q (w 0x10842d349a58502 0x26a64b983ae934f 0x16a42d783f70b15 0x26b62ad83ae9357) (w 0x3ca4d7c1010261 0x117430249b180b2 0x26b602f89ac9367 0x26d6402834b1019)) (q (w 0x26de412834b1039 0x1ab2340c6430d01 0x6d40f746ad8c86 0x190e32186a29373) (w 0x26ee37c86a39256 0x26f61a9834d10e5 0x7924b7c96f03c9 0x16ec14546878d0e)))) (q (q (q (w 0x270602f83ae937f 0x7ba371c6e307a1 0xb640f742d385a6 0xb0446942d985d6) (w 0x271630086169387 0x19524e3c5790a49 0x1b5a34dc69b0eb2 0xfd42d349c99192)) (q (w 0x253c14049cb8afe 0x273e464867a939b 0x196436cc73b0db1 0x274e03e821493a3) (w 0x11c24eac97308d9 0x1d9a4ebc63b0de2 0x14924ecc05f00b6 0x33c14849db8b0e))) (q (q (w 0x54c0a5878e93bb 0x278646c80f293bf 0x11b44f1c9170ca9 0x18b4315800293cb) (w 0x18b614d87fa8c57 0x1764496817b1161 0x18ec378846a93cf 0x27a60a980ee8c77)) (q (w 0x19f24f5c8d50d31 0x27b632c867d8e76 0x120a4f7c2f90c39 0x112c06b852d11c2) (w 0x26564ca848293e3 0x263a4f9c6430501 0x278c077498f8ada 0x278c23549f588d6))))) (q (q (q (q (w 0x5ac0b7828093ef 0x27ee02c877693f3 0x3ca4fec34508cd 0x50c46749ff81a6) (w 0x195e3a48656919f 0x27d2500c2ff0521 0x17ec30c4a038896 0x281e17c8290940b)) (q (w 0xa02504c0d10f55 0x283607a8a0b8d36 0x3ca507c269051d 0x1a941474a1180be) (w 0x1a9606786458c8a 0x9fa509c07d013d 0x3ca4a1c65b1286 0x17c3d34a1593a2))) (q (q (w 0x17c4374a178f66 0x286e188861e9433 0x4ba50ec75f0cf1 0x115c2454a1f815a) (w 0x288e3018a1a9443 0x120a512c2cd0f1d 0xa4e149897992f2 0xbda169c2df05a5)) (q (w 0x9fa17ac2f503d2 0x236407742f7921e 0x28a634081c8944f 0x1472515c45708f1) (w 0x16a2516c2810b76 0x2772517c5af07ee 0x129a518c0cf13c2 0x732519c391070e)))) (q (q (q (w 0x16e429a4a3580be 0x28251cc483146f 0x143c2a24a3b8112 0x25ce4b983b2947b) (w 0x122238dc9610e35 0x1bec235496188ba 0x1dca520c8c5147f 0x11aa521c05f00b2)) (q (w 0x112c5204a458dde 0x291e2ed88071483 0xb5616a82e503dd 0x11b24fbc9f701d9) (w 0x1d643924a4992fe 0x29362dc85389497 0x66a527c4410795 0x1bec2414a51805e))) (q (q (w 0x112c1ba8a5391d6 0x1c54395853894ab 0x120c14987010b76 0x1bce379860c8527) (w 0x1c6c28e470188de 0x1c6e2b981770c1a 0x1ca24a5c94b0a35 0x292c37847298e76)) (q (w 0x1bc6235850d0a72 0xe7c22589b508d9 0x295e21885089497 0x1c8a167c2cf0e35) (w 0xdbc2a4471b943a 0x28764a2846e8e47 0x151238ec73b0e39 0x120a52cc1a106de))))))) (q (q (q (q (q (q (w 0xdbc29c4a4d949a 0x297608082b494b7 0x21d252fc4931441 0x6e2530c55d0aa6) (w 0x29961188a638092 0x24fa533c5790c29 0x10c2a2493f845a 0x29ae2e4861894d3)) (q (w 0x164430b4a6d8a92 0x29c622085ae94df 0x22d231bc6370005 0x1741d94a738352) (w 0x29de04380a094eb 0x14da53cc58d0c31 0xbe453c4a7b8a1a 0x1b0636186c094fb))) (q (q (w 0x14e253fc4470145 0x2a0e1ba8a818a1a 0x392542c98f0c31 0x1c9a072c0e90016) (w 0xd6c29140e98e92 0xb5c0f747278af6 0x143c2a0474985ce 0x20bc163878c950f)) (q (w 0x186c2cc898e9513 0xb1c3cf4a8b8c3a 0xbe430d4a8d916e 0x16dc2f8828d151f) (w 0x288c4848a8a9523 0x36c41749098b22 0x17242954a938f86 0x7bc188861a952b)))) (q (q (q (w 0xd2c4584a97931e 0xcfc1ce4a9990fa 0xe6619f8398873b 0xe5a288c3430a21) (w 0xd042314397867e 0xdb619e836c88c7 0xdaa1b4c33d06d1 0x1264476436b867a)) (q (w 0xe6e19f839a91db 0x279a2c5c5670b15 0x157c2bb49e78bae 0x15d62af85748aef) (w 0x6ca0d8c16d0361 0xcd41ac41b382da 0xd5e19a835686b3 0xe0a1bfc33706fd))) (q (q (w 0xcdc1c04383866e 0x60e0b581828703 0xd522c7c5610b1d 0x5ac0c24355866a) (w 0x61e0b58186830b 0x1612490c0e11241 0x17944b245858bbe 0x276e2ef89da92cb)) (q (w 0x2802541c54d1505 0x7ac4c44a9b81b6 0x26262ee8a4683d7 0xa31ac6350005) (w 0x190400d40038c5e 0x18be32780a88037 0x792054c6510151 0x1a140f246418d06))))) (q (q (q (q (w 0x79634481e48c9f 0xf42114c68d0451 0x1b841e846518dbe 0xf4637383d08d07) (w 0x16fa1f8c6e907e1 0x1d042df46858e7e 0x17e63aa85f88b7f 0x18ba336c75f0cd9)) (q (w 0x1d64054462f8ebe 0x1a163ac86848153 0xfc2326c73b0c99 0x1c5432d43f18e76) (w 0x19ae361866a8cb7 0x190200dc6c30035 0x1d4432846418ea2 0x19263a986488ca3))) (q (q (w 0xa344c7530e61 0x1d4c32740038ea6 0x1a0e3a986828c9f 0x1b1a338c7430ce1) (w 0x1d0c367468d8e86 0x1b1e39b86ec8d87 0x198a0f2c73703c9 0x1c2436446638e12)) (q (w 0x1b3e38486d08d93 0x1ada31ac7090c69 0x1ae435846b78d72 0x1a5e35c86968d63) (w 0x421edc3db0021 0xcf400843418682 0x1ae63e68010867b 0x42368c8630021)))) (q (q (q (w 0xcfc00843338666 0xd0e1a18010867f 0x421eac3d50021 0x1fa400843e187c2) (w 0x1b8642d80108dbf 0x42373c84b0021 0x20cc00846e9909e 0x1c2643580108ddb)) (q (w 0x4238ac8530021 0x217c00847319036 0x1cee42b80108e6f 0x4239fc8030021) (w 0x1e4c00847418ee2 0x3e00783e28023 0xf8a004c00907c5 0x5ec516400d801a))) (q (q (w 0xb0416187a287c7 0x15742ac88728e87 0x9b4135896e8ea3 0x11041ae83ca8ea7) (w 0x1d66010819a8eab 0x24006800f10cd 0x36c146475f9176 0x1ab4146477185fe)) (q (w 0x15ec21d85a68f27 0x1fa649d827e8f9b 0x19a2401c9530bd9 0x147c2af81f707d6) (w 0xdd4407481b8a3a 0x16442d44833900a 0x186c11b83149097 0x18c2427c5fb12d6)))))) (q (q (q (q (q (w 0x1204242845306ee 0x1ecc17f881c90a7 0x20142ab880c90af 0x22c42ab887c90b7) (w 0x9a417b88e890bf 0x6d44c7486385fe 0x212c30c85430afa 0xd52435c50f0b22)) (q (w 0x11344b6493b8d8a 0x278c2384953889e 0x9fa516c0f512db 0x253e4a08917129e) (w 0x6960d281ab12dd 0x7ba0d5c5fb0c35 0x18c2523c259049e 0x6a453d4a9d8192))) (q (q (w 0x2a861398a5c953f 0x2a8e1988a470bfe 0x722552c26f12dd 0x2ca553c16d02d6) (w 0x3fc13a845f01be 0x9c414640b3816a 0x1eaa555c0c91553 0x31c0774aad861e)) (q (w 0x2ac62de828c955f 0x194c48b88d708d6 0x2ace06780ef0caa 0x21255ac30f0355) (w 0x33c0794ab787fa 0x1db40aa878e9573 0x2af60d485389577 0x1d7a55fc3850911)))) (q (q (q (w 0x2b0648f83ff0986 0x24006800f0dd9 0x17c1a583b29587 0x2b1e0d3828e958b) (w 0x2b2603d80670145 0xcc253bc06314ed 0x3340794acb861e 0x34c54e4acd80a2)) (q (w 0x2b3e067828c953b 0xa9c18281e50d69 0x1ad617c8330854f 0x2b465648a7710cd) (w 0xd7a569c4c50ebd 0x384433435f8bd2 0xcd42334ad581be 0x160448f4ad78672))) (q (q (w 0x160446381aa95b3 0x16044634adb923e 0x2b7e0ab8aca95bb 0x157c328872f0aed) (w 0x924320868e8ca3 0x2b8e1c5848895c3 0x122a2bbc1f70aed 0x25aa572c457092a)) (q (w 0x15407a4ae78b22 0x20ae4158ada95d3 0x2bae19b83351359 0x2bb62b4823312e1) (w 0x2bbe10c82170521 0x2bc60b6816b0395 0x2bce2b883510c71 0x14e257ac15b1595))))) (q (q (q (q (w 0x85c53d4af78072 0x1c743a54217843a 0x14342f6851d15f3 0x11c41a8895295f7) (w 0x14d257ecad708d6 0x2bfe20684118822 0x2c0617182e10f45 0x1d3a57bc03715ed)) (q (w 0x17b2581c5ed133a 0x1d342f64b058e8e 0x19743a74b078cb6 0x2b72584c5ed01e6) (w 0x2b7648f85678ace 0x2c362f18b0b8356 0x146a587c5910b5d 0xb8c5864b118a1a))) (q (q (w 0x2c4e02c80f4961b 0x20aa58ac05f0395 0x20bc40b85e305c6 0x19f43a585ec9057) (w 0x34c0648002962f 0x9241378691051e 0x86c0934b1995c2 0x164430e41278432)) (q (w 0x2a7a58dc8b70437 0xc3c58d861d0b1a 0xe2c2a04b1b8f86 0x17c1d84b1d8b22) (w 0x2c8621183b0963f 0x3d2591c02f0679 0x109c1d94b2580be 0x27fe02889fe964f)))) (q (q (q (w 0x1b82053c0a708d5 0x2ca6004800f001a 0x2b6e2f182e315b5 0x2cae45686211162) (w 0x2cb60be8055039d 0x3ba597c1c1051d 0x2fc3844b318cb6 0x3d44f681ce9667)) (q (w 0x2cde36d874c966b 0x7ba59cc5910a8d 0x210c5614b3b84a2 0x2cf618b882a9587) (w 0xf9e1f383e90c71 0x2cfe3138621108d 0x1daa5a0c90b0f85 0x158c28d4b4384ca))) (q (q (w 0x33c147455f8abe 0x11e41fc84e2968b 0x2d2632e80ee968f 0x33c5a5c5ed0e9e) (w 0x2d3e2cb896a969b 0x1d2a5a8c05f1605 0x2d4e2f6874b8e52 0xbb62f182ed15b1)) (q (w 0xa8a5aac3ff123d 0x2c3458d4b57837e 0x2c362f6874512aa 0x197458680cf01dd) (w 0x188459e85ed0e9e 0x2c344154b1b96ae 0x2c6c0a181530c42 0x44404f482b96ae)))))))) (q (q (q (q (q (q (q (w 0x21c0068435025e 0x10d404f411181c2 0xe4420f4b0d8116 0x2c6e04584350b26) (w 0x20f259ec00f067d 0x2d6e4158b598c4e 0x55c545825b0661 0x160410a4b5d861e)) (q (w 0x1b0c3714b5f80fa 0x2cac5ad43838706 0x10841e446c39056 0x1b0c2ac8b589057) (w 0x1b0e36185591656 0x3c004800d0e29 0x33c5a44b2b912e 0x173c2a04b498e9e))) (q (q (w 0x2d661c585910922 0x2d642a08a6514d5 0x2d6e1c585911672 0x2d861c684570911) (w 0x119a5b1c4570921 0x123c224836f1352 0x222c256834b0916 0x113423349a990f6)) (q (w 0x136c263875e96cb 0xa442a48a7296cf 0x18742e482f914ca 0x22d2532c1bf0c2e) (w 0x163c5328591153e 0xdbc34184910e6a 0x2bbc1d983b10692 0x196446b89550db2)))) (q (q (q (w 0x13ac27880f30ca6 0x156c43288b9019e 0xfd42d84a6580be 0x18043af858314e7) (w 0x187430d8a8b0b2e 0x13e453287c1061e 0x20b443d88af08ae 0x27445624a65847a)) (q (w 0x26a406284f901e6 0x156c27b8a651116 0x274643d805f115e 0xe0a532c8c71515) (w 0xec40d481a70692 0x19f436c81cd0766 0x13ac27880f30cb2 0xe0e02f855b019e))) (q (q (w 0x2a7c275c71b0399 0x16342c888b50352 0x1f0427c83828e37 0x274438d861d061e) (w 0x22bc2ad88651172 0x2264416887b00be 0x18321c1c6c316ae 0x7cc0fa851d0b66)) (q (w 0x7d63ab88c903ee 0x1a4409280f90d05 0x7d457082490602 0x14042138423084a) (w 0x195c3368711024e 0x33c07986550ca6 0x1cac389850081f3 0x56c3c08a9f084e))))) (q (q (q (q (w 0x16342c88331116a 0xc3c532861d05be 0x1f7411e80f90f82 0xc5c43288bb1172) (w 0x21ec02f88af0ab6 0x231c54240f9905a 0x1522092c25b04a2 0x1724300875f0722)) (q (w 0x22ec53286170b06 0x6a421088b50b5a 0x1c440e685010342 0x49432c86570cfa) (w 0x49e45d855b0e36 0x1f040fac30f0c39 0x1c6c09380f3019e 0x17c457855b01f2))) (q (q (w 0x22fa07cc82d10f6 0x22ec1c180f915b6 0x3e65ab86c31132 0x72a093c34f075d) (w 0x14340d4851f139e 0x108e2c085b08707 0x28b2212c1a90395 0x195e44584f98696)) (q (w 0x16b410983290145 0x1ca454f858d0c3a 0x2674396466d8d52 0xa42388ca9f0d23) (w 0x56c198471b93c2 0x103c29c49d184ca 0x6a4286854f153e 0x9c4181896e950b)))) (q (q (q (w 0x33c5a2829104de 0x1e04222866d12df 0x13c02a805100b2 0x7c443288b90fba) (w 0x29940d4854f04b6 0x1974075466d9176 0xbe438d4adb819e 0x2a7c2c6861d15df)) (q (w 0x33c3368adb0e5a 0x2d6c45a81a90a9e 0x164388466d837e 0x2bd430e87810b1a) (w 0x153c33687c1061e 0x299445a82df04b6 0x19b645d81bf16b6 0x1472388c591145d))) (q (q (w 0x25bc0bb81c903ee 0x1c9435686811192 0x494388496f8e5a 0x19b441647118b22) (w 0x2d5c3618899115e 0x115c57140f981f2 0x2acc3e0466d892a 0x2b8e210850095b7)) (q (w 0x1d7a5adc38b0791 0x2b4a5b4c42f0872 0x1ec04f4ad389ae 0x444045843507b6) (w 0x22ec56984d7098a 0x27a5b5c2650166 0x4ac26e8b6d87ea 0x2ec03d81150976)))))) (q (q (q (q (q (w 0x13dc30389a915aa 0x22fa095c2e1115e 0x99458d812b16ce 0x255452d44bb96d6) (w 0xcc45af830a89bb 0xe0c0b9812b117e 0xb8445d84bb116a 0x222c1a5855b04ca)) (q (w 0x17c457887b16d6 0x1114568412b90f6 0x1e0405982650256 0x1e8442287c1105a) (w 0x52c0a9814302a2 0x1b0c44c80f90272 0x11e41fc836a81f3 0x12ee00380b90257))) (q (q (w 0x2a7a361c5ff0c29 0x153c28681a912de 0x25ac2c6859110ea 0x21f442488770f9e) (w 0x1540df8a170c4a 0x22ee02f881d00a2 0x6ac4b58237152d 0x189443e896f85da)) (q (w 0x21e443988bb1353 0x22ee02f883500be 0x223250bc62510f9 0x160430a4a5b8c4a) (w 0x38a568c1ef12e2 0x2c6e24584890096 0x177422b84970976 0x2abc574863096bf)))) (q (q (q (w 0x26dc5164aaf959a 0xd141d74acd903e 0x196405f86d908f2 0x3841b780f3067e) (w 0x12ec2458489018a 0x2dae2ee8457092e 0xdaa591c00d1645 0x26445664b6f8012)) (q (w 0x150a566c8bb01f2 0x2dc62c886170b92 0xa440d081a9110a 0x33c079865311ae) (w 0x17242a04b7385fe 0x164429f8b758c2e 0x1ab43964b7196e2 0x99c53d828b16ef))) (q (q (w 0x2de630b85d50b1a 0xb645bdc3131515 0x25bc52d4b7d85d6 0x26445b987b51112) (w 0x2dac5af4b7381f2 0x20f441a88370ab6 0x2b3445d80f916e6 0xbe40d58a1696bf)) (q (w 0x33c4d487b296d7 0x21d40d48b6b0e36 0x19e243cc87916e2 0x273c28f4225844a) (w 0x26a60b5817115e2 0x1eea43cc4f910f1 0x6ac4b782f91462 0x273e45686251162))))) (q (q (q (q (w 0x273c0d48b711151 0x2b0a43cc0f910f2 0x25fc51649cf898e 0x2b3445d8b5f10f2) (w 0x22ee17f8a3090f3 0x14340d484eb0a71 0x27b407944eb8a9e 0x96c59d49ed839a)) (q (w 0x1a9635286529463 0x21e2566c2ed118d 0x124243cc0f9052e 0x2d7e0628b3b86de) (w 0x8c04584130135 0xdac561848900f6 0x2f423c83f9098a 0x1db42ee8457092e))) (q (q (w 0x4e414b89df0f5a 0x1ee0a8814302a6 0x73454f821d1631 0x1b54356868112aa) (w 0x5dc27f8ac50dba 0x54c1c181a902fa 0x17c1a5855b02a2 0x1f2c5b8883f102e)) (q (w 0x20dc0a988411062 0x1ec0a9883d106a 0x1ee07c8879052e 0xdae1c2838d1679) (w 0xa2236ac45706bd 0xdb41e346dd84e6 0x8cc0dc4879927a 0x1442119c5450a82)))) (q (q (q (w 0x8c1e145118ad6 0xdb41e1456b8792 0x2c6605c8478927b 0x17ba59ec0c50521) (w 0x2dce24e8b6b8bba 0xd0203dc0f900f6 0x2dc44494b7f88be 0x263c50d81ee9703)) (q (w 0x264a50dc25d04a6 0x166430c4b838b2e 0x2a3e5478b78970b 0x1ec5bcc6251135) (w 0x17ec2398a8e970f 0x224c28881a9170e 0x20e42ee882116e2 0x3e4448886f0ab6))) (q (q (w 0x17bc03d84f7094e 0x27a239c0f90bba 0x1862547c2530112 0x20e25c3c5990626) (w 0x20825bcc07b16f2 0x286c2d74b8980f6 0x2e2e5a78b2a9437 0x6aa5c6c4db098e)) (q (w 0x2e1c54b4b8f85f2 0x21fc5c78ab30f6e 0x17bc2fd82ed0946 0x54c44b80f90bba) (w 0x2e24239807b1072 0x33c3db407b96f2 0x3e414b807a88e7 0x225e02d8b2680f7))))))) (q (q (q (q (q (q (w 0x146a208c3730821 0x21321a4c3490ae2 0xbfc146457195ae 0x23cc0ee4b27819e) (w 0xbf40d6828a96f3 0x2a740d7828e9713 0x2e4634586870c6a 0x102e20584070a69)) (q (w 0x27a5c9c7350b1d 0x60a5cac0a1003a 0x33c5004b9783f6 0x2e661a984709403) (w 0x150a5cdc58d0a6d 0xe624c6c541131a 0xf5c2704b9d8832 0x7404244e189ce))) (q (q (w 0x142200ec09f0142 0x44c04244e7885a 0x28410280250802 0x15e40cd40258136) (w 0x1c02089c615041a 0x1832102c5b30b72 0x164409245b38b6a 0x1060208a688e03)) (q (w 0x247a534c57b0b61 0x15443fa4b9f8af2 0x1b141ab4ba18fd6 0x1f405143578c56) (w 0x15f40c985248d8b 0x2e9606d8a409747 0x14fe2a0853f0a85 0x18ca5d3c50f0a49)))) (q (q (q (w 0xd2c2384ba98a1e 0x2eb6287853e9757 0x18da5d7c1fb0ca1 0xf4442980cb01aa) (w 0x243429a4bb18dc6 0x243648685389767 0x28e646a89551471 0x11b25dac4410b61)) (q (w 0x6b4552494b9296 0x2a96148828d1556 0x12645dbc4410a11 0x2eee258846a9773) (w 0x2ef60b6816f0515 0x1dba5dfc0d70905 0x108422383ad00b6 0x1d121d6c335066e))) (q (q (w 0x143c2ea4bc191ae 0x2f1659886a09787 0x52c5164bc784fe 0x2f2e4b680ee9793) (w 0xcdc5df4bcd8296 0x251413f4bcf8672 0x166430e4bd188d6 0x4d25eac30d17a7)) (q (w 0x2aca5ebc61d0472 0xa543f34bd98276 0x2f763a285ec97b7 0x15e442c85570a35) (w 0x2f7e19d83350ade 0x15025f0c4411091 0x21525f1c59d070e 0x188c4344be58c4e))))) (q (q (q (q (w 0x14940e8854297cf 0x177c28785911096 0x21643f3885d03a3 0x17b42ab855d0aa2) (w 0x245c38e874717be 0x18725efcad70dea 0x241994be98b2e 0xfd42188beb801e)) (q (w 0x287413f4bed90c2 0x299e2ef8a66943b 0xb840834bef90b2 0x15741d742af855e) (w 0x2c125f8c335066e 0x8340cc4bf39192 0xcec19b8abc97eb 0x2fe61ae847897ef))) (q (q (w 0x2fee2208701161d 0x1d144aa8bf717b5 0x2ff642c854b0bda 0x1d3436d8aeb17b5) (w 0x2ffe42c85570bda 0x24f2600c8d5177d 0x3145ac493d8ad6 0x17ec173861496b3)) (q (w 0x2f82601c5870bbe 0x1e4c38143ad875a 0x104c1fa80088f27 0x25da5f0c3cb078e) (w 0x1c82602c33b066a 0x11a45e74a299452 0xce42f8873c980f 0x17ec5c34c098676)))) (q (q (q (w 0x3024377846c9817 0x303613483350672 0xa04607c6430e41 0x304e47080ee9823) (w 0x120a60ac4970915 0x126c2454c139826 0x30661348ace982f 0x287260dc6ad11d1)) (q (w 0x11e260ec3350672 0x15545fb4c1f87f2 0x30865b8885c97ef 0x2b5c37788d5179d) (w 0x14d2612c84d1847 0x301c4264c278b1a 0xce424d84a110a2 0x5ec6084c07866a))) (q (q (w 0x17ba602cc051823 0x12c2454c298936 0x115c24b8c2b8912 0x30be16188d2985b) (w 0x176442c854f1809 0x30c624e85ee980b 0x30ce024849d091d 0x143c61ac5910a81)) (q (w 0x30e6024848c986f 0x176c2ec804110f1 0x141c785ef0b86 0x30ee61288508083) (w 0x2eb261ec5911319 0x16c0794c3f8b22 0x17bc2ed8c249883 0xa6c4f488309887)))))) (q (q (q (q (q (w 0x2f3c381865d01ae 0x2fe62f28bf8988b 0x9fa623c3930921 0x16941984c49859a) (w 0x31362ae85ec9897 0x2fc2627c5cb1855 0x2fc62ae85ed166e 0x30ea628c2691891)) (q (w 0x30ee40c8499093e 0x314e31184cb10d1 0x21343118bdf10d1 0x2f7e61d884918a6) (w 0x217462ac261161d 0x17b42ae85510fce 0x1b643a283ad875a 0x21445df86ff11aa))) (q (q (w 0x212419c83370926 0x1b643a383ac98af 0x315c2b886f5122e 0x20c461d88491032) (w 0x1745f843ad97be 0xce44f280ee80bb 0x345f649e5866a 0x2fb62ac85ec97bf)) (q (w 0x1d1c48b8c530ae1 0x19b442e4bf18bda 0x20c45ff884917fa 0x15c45e7885117e2) (w 0x1d1c3a2891711aa 0x21422b8c5130bda 0x21344f889e516b2 0x206409c83370996)))) (q (q (q (w 0x1f9c14a883117ce 0x152c2ac884910ba 0x15c640c85710aae 0x169c1178971123d) (w 0x179c43085790b62 0x2f9c283857110b2 0x16c42be8a64845f 0x8bc418832f10c2)) (q (w 0x8be283857110b2 0x2f6a2b8c00d17d5 0x111c424876f00ba 0x8bc1d685090882) (w 0x19b62bc86c280bb 0x1b0e218886117bd 0x1b0a4f2c4bf17cd 0xeb42844bdf87ea))) (q (q (w 0x20c44f28bdf045e 0x16442d3405d80ba 0x15c64308570845f 0x2fe24f2c22d0b59) (w 0x143c2944be788b6 0x25464a885ec97d7 0x200e19a83391005 0xdb25f7c55717dd)) (q (w 0xe2c03483c3099e 0xcdc5df885116b6 0x1f9c2a5885d0672 0x110453388590ab2) (w 0x17b46048bef1092 0x1bbc48b88d50e8e 0x9a419a833908da 0xeb402e884d1002))))) (q (q (q (q (w 0xadc60e4b5b9032 0x200440c826916b6 0x1cf25adc84d00ba 0x11b460e86ef0c12) (w 0xcd419c8b5b10d2 0x200440c82690676 0x1334304c84d00ba 0x1ebc17b8c1896b7)) (q (w 0x142430e815f05f2 0x188c16688310b2e 0x13245ef88690ae2 0x9a41d684cb097a) (w 0x182402e88011032 0x187202ecb5b0f22 0xe1c1e143ad882a 0x1e441668c1c8c13))) (q (q (w 0x133c268886916b7 0x206413484c9109a 0x2f7c5b5880097bf 0x2d6a5efc05d10ca) (w 0x164c2b88b5b8982 0x2134434899304d2 0x176c2eb85d91002 0x2fc643085ef0bba)) (q (w 0x1645a280cf13c1 0x59c0af876f0f5e 0x4e43f3829d0352 0x278640c880104d2) (w 0x9fc2eb82c310d1 0x1be442886431852 0x241c426846f13e2 0xcdc4f0829b1062)))) (q (q (q (w 0x17443283350672 0x206440082690272 0x2fc442e850916d6 0x206402e886517be) (w 0x12f43ad884c93c3 0x108402f8335066e 0x1174615475b93c2 0x11043ad884897bf)) (q (w 0x1d6e4f086c313c2 0x2134434826916b5 0xa642ed85d71002 0x17443288190bde) (w 0x2784361875b0fce 0x219460389e10876 0x9f202ec81900ba 0x30cc2a246c38586))) (q (q (w 0x21523adc38b0466 0x175c434805d0c4a 0x21724f0c49d0bde 0xa6c3f3875b180a) (w 0x17bc2e189e11062 0x2dcc4008269093a 0x128c61249e19032 0x310c4f088511032)) (q (w 0x278640c89e110a2 0x28a5adc5fb14cd 0x21525b9c43f00fe 0x2fc640c805d188a) (w 0x2bac42e8c3f10b1 0x1ca45f887e717ee 0x20645e786ff0db2 0x3c2575c9e11092))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc6104bf193c6 0x213456b86ef12aa 0x212457588511322 0x21425fbc81913c2) (w 0x20c25fecaeb1322 0x197407a81530536 0x2ff44268ad70df2 0x2fdc3f3805d10aa)) (q (w 0x302c08881bc97ff 0x26642eb8b55098e 0x1ebc3c8886916e2 0x20c450082c10586) (w 0xadc0ee829b0342 0x200449588d302e6 0x16c3b782630532 0x1ab43218bff009e))) (q (q (w 0x2ff44268ad70df2 0x2bac4288bf70fce 0x206443089e11092 0x21745ac8bcc8223) (w 0x2164358854b05a2 0x7e442885f91092 0x2f3c1548bef14ce 0x235439e82b71256)) (q (w 0x307440186270c86 0x2b5c60686f90dde 0xcec19a833904d2 0x20643108869079e) (w 0x444432805d10aa 0x2e7c03d8bda8553 0x20042f18c2305c6 0x206431088690552)))) (q (q (q (w 0x444432805d10aa 0x219402e8be48553 0xaa4418433b8222 0x165c50242a98676) (w 0x16042b888c70677 0x218448f84d50986 0x10bc2d743cf8bc2 0xaa41e7884c8ae3)) (q (w 0x16c420a85a88553 0xaa45ea8748879f 0x1884418886110d2 0x444432805d10aa) (w 0x219402e88550c4e 0xd741e1405d8222 0x16a2088c385085e 0x165c2d342a98b36))) (q (q (w 0x1ac62cb85ae8bf3 0x122a3b7c3990911 0x173c291479188ba 0x14a45fa85228f5f) (w 0x149a401c5c50b9e 0x177c48d48198afa 0x2156111858e909b 0x21662be82571769)) (q (w 0x205a42ec58d1409 0xfec1b6486181ae 0x2e0a1fdc3c30ad6 0xa3a2b5c3d30862) (w 0x3c374499991ca 0x2226444800d0012 0xb644f0c3111541 0x97412981ef131e))))) (q (q (q (q (w 0x122c1ca8b7e9543 0x92c4944395891e 0x1064021839c9253 0xeba56bc3c30796) (w 0x2bae54183750382 0xda25acc4a1120d 0x14940178b7f87f2 0x2e7e2bc85231707)) (q (w 0x17bc2528b590a1e 0xbc0cc4bcf8bae 0x14e411181b097ab 0x57c56541b18a6a) (w 0x287e0558a1e97b7 0x32159c2b3020d 0xa325f2c42d086e 0x235c06b8bef91ca))) (q (q (w 0x4ec0774bf591aa 0x1d4e3a9827e97ef 0x6125fec5890a55 0x18d433880dd158e) (w 0xa3a338c68b0d0e 0x1f4c0a980d7144e 0x2dac252849d0faa 0x5b414b87cb0f92)) (q (w 0x5bc3614a2782de 0x16443ec46c382d6 0x2dae31287d4958f 0x2ffe02f8375119d) (w 0x2c560b5816d1629 0x1f5236ac4950da9 0xd2c28f4c058c42 0x30260b8816b180f)))) (q (q (q (w 0xf2a606c6230fb9 0x2c5c58a4c1d888a 0x30860628b4a962f 0x1f52611c59114e1) (w 0x143c58e4bfb97f6 0x30ce4a8846a984b 0x1f640c68579174d 0x178c2ab85510fae)) (q (w 0x30fe5c78bbc9877 0x14da5eec8d717b9 0xa3a621c6a90e52 0x5b4622c5ed1782) (w 0x3c35c4c5382de 0x1e9235cc009001a 0x52407780cf12de 0x196c3ed84d30f0e))) (q (q (w 0x315e3e48c3f0d56 0x30ee61d855d0f89 0xdbc1c585390fb1 0x25543e98499091e) (w 0x314c3a280c501ae 0x1f240b8816d0bda 0x316e14a87c498b3 0x17b43a78681162a)) (q (w 0x1f2c62c87cf18bb 0x156462d4c5998ae 0x7bc1288bb498bf 0x17242ff85250326) (w 0x178c3ed85790c2a 0x1f3c62b87cb05c6 0x1f5a61dcc591876 0x1f2c62c8c3b18be)))))) (q (q (q (q (q (w 0xa5c3ee4c3b98ae 0x65c1b44c579876 0x2d642928523099e 0x1f643eb850f0af2) (w 0x1f143e785550ab6 0x30ec3ee85e30532 0x316661d87dd144e 0x134c3c3814901e9)) (q (w 0x5b40e5867f0cb6 0xa643e28c5902d6 0x30ec3ee8c570f96 0x315e25285ee8cff) (w 0x1f1433f805f0f9e 0x30ec3ee85e30532 0x30ee06b828e8cff 0x217262cc2970f95))) (q (q (w 0x25545de853705f2 0x17c0e5867911ae 0x1f6451387cf0aaa 0x1f140b8816b02da) (w 0x276a42ec7c90532 0x167c54b8c5f8326 0x1f3c02f88bb0f4a 0x1ec24e850f175a)) (q (w 0x54c3ed816d0fa6 0xa643e282970f96 0x17bc3e4867f0faa 0x1f3a3d2c5e310ba) (w 0x196c079805f144e 0x1e9406b828f0d56 0x5b414b87cb02a6 0x19fc3ea87c902de)))) (q (q (q (w 0x314a3d2c2990f8a 0x12545fc485d81ae 0x1ec3e24a2788ae 0x1f2c171829514ce) (w 0x1f7433f87d50c4e 0x1f5a629c5fb0f4a 0xa5453387c517da 0x17ec31387cb05c6)) (q (w 0x235c3a2867f0faa 0x1f7462980d7051e 0x5bc0b687c90f4a 0x1e962c88a048cff) (w 0x30a25dec2f91779 0x163430e4c538bba 0x1f2c6298b6a98c3 0x314e33f87df052e))) (q (q (w 0x318e30f85cb0921 0x5c40b7844b0d09 0xdd4563861698cb 0x112c6328bbf0be2) (w 0x2d6425287d10f9e 0x1c6435385dd0bde 0x1f4c06b828f0d56 0x5bc0b687c918a6)) (q (w 0x19fc31287de8be3 0x17c662c85f10faa 0x16342e58b3b0a79 0x2b1e5cd861c8a7b) (w 0x5b430e853d0c35 0x17c4606453d82e2 0x316a5cdc67f0fbe 0x1f2c2f887dd0aba))))) (q (q (q (q (w 0xa543e54c539736 0x314c62e4c599736 0x17c43ee8b9b0f96 0x316c58e87ce98b7) (w 0xd1402789a898bb 0x126422083c3124a 0x1f5c07c85590faa 0x31643e28c5d0a1e)) (q (w 0x11ec62d87cf0716 0x1f2207cc5f10fba 0x21762f887dd10ba 0x3e607c87d318a6) (w 0x1f743ed862117f5 0x1f2c33f87df0be2 0x3e607c87cf1736 0x3d233fc5911355))) (q (q (w 0x154c2f649a9828e 0x1f6462c87c517f7 0x314e2f887dd01f2 0xdfc36986970491) (w 0x14dc29c8059081e 0x1a044aa8aa715e2 0x5b4629874f0e8a 0x7840ef81710002)) (q (w 0x1f142a98b9b10ba 0x1f7407c87d918b2 0x1f142a98b170be2 0x1f642f887dd18b2) (w 0x10641cb400181f2 0xa043e340f98a86 0x25040b5816f0002 0x7862cb857083bf)))) (q (q (q (w 0x1f22207c5db12d1 0x1a9c0b7816d1876 0x1bdc235416f83be 0x77c35345718d42) (w 0x17c64a08b0483bf 0x30f234bc5990e91 0xa443e4485d8b86 0x122c30d80c505f2)) (q (w 0x5bc3e9816d0936 0x235c5b585c50b82 0x43e386c30d32 0x3022361c5d70fbe) (w 0xbe429e4aa78ab6 0x3145b887d912ea 0x235c4aa865b01de 0x54c3e486990d42))) (q (q (w 0x5b461487d513f2 0x5bc3e980010f8e 0x26443e8453d8d86 0x14f414d87ca8d87) (w 0xb545de83308fa3 0x1f643c38bad0b2a 0x155409c814b047a 0x2c543eb80f5038e)) (q (w 0x1f543e78aa700be 0x1f6c0b6849b093a 0x1f443e2816f0fa6 0x1c7433e869911ae) (w 0x24ac350865b0d3e 0x14f43e5816b0f92 0xf1a0e3c0010f8e 0x14e41a2804f06de))))))) (q (q (q (q (q (q (w 0x1f642a7851f0396 0x1f5c55387cf0eb6 0x71c2f785c30bb2 0x1a7c4aa867d0e3a) (w 0x5b43e4892b0d32 0x5bc3e9817102d6 0x43e387d10f8a 0x5be0b787d30d86)) (q (w 0xda20b8c7db0d71 0x148c26d81c7805e 0x30fa29ec5df0a4a 0x16c20efc7c903be) (w 0x1f2235cc57f0876 0x1f7a361c2f91222 0x5bc60641df83be 0x5b4361478783be))) (q (q (w 0x600087c702d6 0x5c421d85830b61 0x1804532861d0b2e 0x430d86031462) (w 0x30143c387cb0fb6 0x60ef816f0fba 0x30520b5c5d7123d 0x127c3aa416d88ae)) (q (w 0x5c62a58a8082df 0x2bd20efc54b14f5 0x177c33646c384ca 0x44624a81108cdb) (w 0x12ea3aac54b15f5 0xf7c2b544bb8bd2 0x15ae2ad8ac487bf 0x2d823c3c5e11581)))) (q (q (q (w 0x178c56847c5892a 0xe0e2a783828f8f 0x2a7a3e4c1571545 0x116c25d47cb8a9e) (w 0xf661ec87108977 0x22a2388c2e90f91 0x25da3e4c5530ab2 0x3c59147cf8a1a)) (q (w 0x1f4e5308ba08fa3 0x1f3e2a58bf30f9d 0x1d1a3eac917133d 0x1f662f687d7929e) (w 0x7223edc7e90bd9 0x153c10b8227044a 0x19ea112c7cb0352 0x1f760bd8269123a))) (q (q (w 0xd542f9844f0b7d 0xe8c1f585770c6a 0x147c28e881b002e 0x72401a86a30e42) (w 0x1b2439787dd0396 0x2a1402e868b0c82 0x14340d4854f0a72 0x15840bd8269044a)) (q (w 0x16fa112c0010f96 0x16fa22ac5f708aa 0x1a342fa835512a6 0x41f586e30ca2) (w 0x18ac226893a8be7 0x17cc2fb84550b7e 0xe8c1f581f7044a 0x1a8c390851f0a3a))))) (q (q (q (q (w 0x1f2c2b08a8500ba 0x14e40e580350392 0x428681a90a9e 0xe8e0c08280844b) (w 0xd2c22ac97308cd 0x41ab45bf8896 0x17ce12e85b086af 0x251414145f78b02)) (q (w 0x194630a82b708d6 0x210c277896f0f59 0x1b2606b8a408d1b 0x20ec397c68d102e) (w 0x23fc24e8839094a 0x1e3a3eec5eb073e 0x164c29f47df89a6 0x6a4263883f1586))) (q (q (w 0x136c13385d1051e 0xf1410387588fd3 0x1d662178a330b26 0x20ec26c872f106d) (w 0x1724292472f89a6 0x1ec40dc57914ce 0xbbc2eb82870e5e 0x134c41d82990fca)) (q (w 0x172424e853c8e5f 0x1ec2bc8a670bde 0x1f9417785d71072 0x134c41d84d90532) (w 0x166c1de85a69223 0x7bc2f786330a7a 0x19b453381930b92 0x14f617785d70af2)))) (q (q (q (w 0x1d642c687cb107d 0x175c30785ef0b4e 0x24ee217883d0fca 0x1d644bbc5110ba9) (w 0x1c0108be108c6 0x24ec30a85810336 0x267c2338835068a 0x1fa4144853d107a)) (q (w 0x1bfc35689170e52 0x35c46287030dfa 0x244423d868d0896 0xbbc2eb88430e5e) (w 0x20dc40b82990fca 0x2b0c269883b09b2 0x147a231c4c709b6 0x255436c871d15d6))) (q (q (w 0x112c4cf86ef0dea 0x130c561453d8a1a 0x6842a3859309aa 0x194c46b88d51332) (w 0x2334079883f06de 0x118c4ef805f0c7a 0x35c265883b0d1a 0x18f640b89911072)) (q (w 0x1cbe46b88d51331 0x1cbc3acc65301dd 0x18f447f85ee8fd3 0x11942eb85eb0fca) (w 0x23845df463d8532 0x35c02f837501e2 0x24462258a3e9087 0x13c1a281391459)))))) (q (q (q (q (q (w 0x11041e483c30a12 0x23141b7868d1076 0x20d43ee8911177e 0x112c14c87e51086) (w 0x18f441b881701ae 0x245c5e78a488793 0x20d402f80f10caa 0x20fc2f787dd094e)) (q (w 0x11ec22580d70792 0x18f441b88170bae 0x299a1e4c2990fca 0x18cc29385c9050a) (w 0x15e402f8bc9068a 0x20ec3ee807b106a 0xf2441c8c290bde 0x18f441b82990fca))) (q (q (w 0xf26231878f0bae 0xdd422980cb0905 0xa04607851e88c7 0x3bc47088c48c7b) (w 0x1f7606b8a548d1b 0x86449dc9bf0a6d 0xdd429a421d843a 0x3c24dfc50d1333)) (q (w 0x22b459449f981ae 0x2d3c25f84cf115b 0x17b45e0828c9467 0x1c1427a4a7b819e) (w 0xdd42414a818d06 0x2a8e22e8490953f 0x2a9e06c8271051d 0x1d120c3c1f3030d)))) (q (q (q (w 0x2b0606b8bed0e5e 0x2b163b2814d0f09 0x2b1409e81450ec5 0x240078740828b) (w 0x25823bfc77f001a 0x5740974ac58716 0x344279848095a3 0x2bc6369838095d7)) (q (w 0x34457ac14101e5 0x69600081a495f7 0xa315c0010c55 0x44a940038002) (w 0x18de000863692a7 0x18d2318c0010c61 0x434546358002 0x1a1e00086868d17))) (q (q (w 0x193a320c0010c81 0x40f2464f8002 0x214e000885283cb 0x19a257ec00115f9) (w 0x457046698002 0x2abe0008aae95c3 0x2a72153c001054d 0x45c84a9d8002)) (q (w 0x2a960008aa4960b 0x1d4a58ac0011761 0x433847538002 0x18d433b81b28003) (w 0x20942a588268ce3 0x2c8e2e78964962f 0x2ca6448817b0fdd 0x2d8610682010b55))))) (q (q (q (q (w 0x186030862b0c8d 0x614323c6350ce5 0x2e464b5882e96d7 0x1a325cdc91715f9) (w 0x3439d4ba181ae 0x228e451800f0012 0xcc25d6c63707a1 0x16ec29b4bb182c2)) (q (w 0x1ab45dec955051e 0x2f863a78745179f 0x2fce22085790b61 0x301630a85fd09bd) (w 0x2812604c17b0501 0xe6424746978d2e 0x6542934395872a 0x504068868c981b))) (q (q (w 0x79c0f682f2981f 0x13b427486e2982b 0xd1e1a38bac9877 0xa32391c1a10e45) (w 0x30ca5d6c26901ae 0x245c4d24c338896 0x30fe3a787470c86 0x228a629c1a10a91)) (q (w 0x1342a04c598c42 0x6a44ba4c5b8a86 0x319609f80f498bb 0x3ca4eec1a913b9) (w 0xd142384c67827e 0x31ae32e80f098d3 0x30b661684570edd 0x2b02636c5bb1331)))) (q (q (q (w 0x6a40e64c6f8352 0x28a6514851c98e3 0x1cba639c65b17ed 0x18dc5784c7581ae) (w 0xb6016836895e3 0x2f562928bd50a45 0x2efa63bc0d90901 0x1ab406b8ab19562)) (q (w 0x31e63a288d50e9e 0x147204dc0850135 0x185a0fec1f903fa 0x6922b4c5690ada) (w 0x1b4a2b6c26b04da 0x2932369c37f0c6e 0x73a526c37d01ba 0x13461c4c7b80be))) (q (q (w 0x31f602683989873 0x14f263fc17304f9 0x235454f453d8aaa 0x6c431a86769903) (w 0x320e37b88ea8363 0x27241d54c858d42 0x5ec13e49c98a36 0x32260238398990f)) (q (w 0x2e5e28f8b970a35 0xd62645c26b04f9 0xd2c4a743598d96 0x5dc11f81ce991b) (w 0x323e02f83b2847f 0x324634381a70c61 0x324e06580d50c6d 0x19d60d9864f0ce9)))))))) (q (q (q (q (q (q (q (w 0x13bc06d88e50ee1 0x29360d78a4c8ee3 0x325610f82270a6d 0x2452351c17b0d45) (w 0x67c0ee49158696 0x14406a80f0833f 0x18dc1be8482992f 0x134c45b4c999926)) (q (w 0x119a64dc89f0f3e 0x21c1ce4c9d86a2 0x327e1e280a10836 0x2b0a650c91711d5) (w 0xc12651c4c109a2 0x1e92359c64f0d66 0x5943dc4ca5861e 0x61c0e64ca782ae))) (q (q (w 0x99419841878396 0x32ae31087fa9953 0xb4616881e50d5d 0x2a2a357c00f0e7d) (w 0x1aba5aecb5d05ca 0xf42357c009001a 0x32c649835706e2 0xa0a656c33701aa)) (q (w 0xf0a657c2bf02fe 0x189c3ff4cb18882 0x15942b1873c9967 0x73e0fb81ce996b) (w 0x1e7265bc5870a55 0x1e5265cc89d09a6 0x15e42934cbb89a6 0x1f7e3ef883a997b)))) (q (q (q (w 0x1cf2645c2bd1915 0x1b92155c28b0556 0x824545896b055a 0x15a42fd8a67197a) (w 0x32fe27787c28dcb 0x33063cf84d3113d 0x150a2bac3eb0ae9 0x14ea661c50f0b22)) (q (w 0x2d3c357453b8352 0x15a440584bf099e 0x331620c85a68d5f 0x22da06cc0d91551) (w 0x2aa60d081a91986 0x231a663c50f0a45 0x15a40f748c78ad2 0xc2e2b4830a83df))) (q (q (w 0xbc24d5c5691355 0x15a416c42f18ad2 0xb4e2b482d285b3 0x264a16ac56905a9) (w 0x15a448449938ad2 0x24fe2b4893e9213 0x25c23a4c5690e91 0x15a454b49718ad2)) (q (w 0x262b48008952f 0x291a388c5690e21 0x15a40064a478ad2 0x3e2b4800e801b) (w 0x4924b7c56912dd 0x15a43e341258ad2 0x29962b48a648f8f 0x2dba5bec56916f9))))) (q (q (q (q (w 0x15a45184b6f8ad2 0x286e2b48a1a9463 0x1c02566c5691599 0x15a41b547018ad2) (w 0x24a62b4892886d7 0x2f92550c5691541 0x15a43e84be58ad2 0x19fe2b4867e8fa3)) (q (w 0x1a5a4dcc5691371 0x9bc39e45698ad2 0xaae13782aa8d2f 0x1ea43ff8ca5101d) (w 0x3296187821a8e7b 0x1cfa2fac5f50d2d 0xbf434546978012 0x1cf639e88148e7f))) (q (q (w 0x3326004800f0e61 0x24665c00f0e11 0x10de21b842d17ca 0x1cda5f2c59d12d5) (w 0x3336004800f001a 0x333e25f84cf15ce 0x1d8a668c5c90c2d 0x1d8e55d815b02ae)) (q (w 0xb5237dc6fb153d 0x98430e8adf0b32 0x15f44634abb861e 0x1a5e006869699a7) (w 0x62c40c4cd5801e 0x2400786de99af 0x33665c38a968dbf 0x25c466dc31317a5)))) (q (q (q (w 0x337e286851c99bb 0x264a670c273109d 0x346654ce38b22 0xafc3454ccb8012) (w 0xc440f742b98572 0x339e30e8ce58626 0x5c647d885502e1 0x2f5a42ac50d0a3d)) (q (w 0x134c3c44bd78626 0x33ae26388a299d3 0x7ba676c623102d 0x774677c24d04ae) (w 0x33ce0688bf699e3 0x245c23683531735 0x5640b287ac9737 0x33de0af87aa99eb))) (q (q (w 0x33e6068813b1695 0x185a67dc1510ed9 0x33fe1ce8cfd8832 0x16ba680ccef03c1) (w 0x340084d038b32 0xdb2682c009001e 0x167c5024d0780fe 0x342e35788149a13)) (q (w 0x34362c882570b51 0x332236fc00d0dbd 0xafc5b54cc9801a 0x87c0d942bf8032) (w 0xebe1a683ae8367 0xd1a5b5ccf71045 0x7e40c24347869a 0x33de5188330830b)))))) (q (q (q (q (q (w 0x1bce23582cd0de5 0x199a07cc0f90a89 0x276a333c35100ea 0x16542a149db8316) (w 0x3446260875e9a1f 0x344e28484d10862 0x344268acbf108d9 0x278268bc4d107be)) (q (w 0x344a4f0c1ef131e 0x278c2964d1982c6 0x3476103898e9a37 0x2efa68fc25f0f01) (w 0x5244fa490d921a 0x11ac0a48d1a9a43 0x348e3d08d1b8896 0x934692c59b0b59))) (q (q (w 0x1e82693c9710c26 0x34ae2698d299a42 0x1bee22586fb133d 0x18da696cca10d4d) (w 0x230e46183d1149a 0x26fc1d5858d134d 0x31ac38149a786ea 0xdf40d78292949b)) (q (w 0x1304268800e8527 0x34be48587a898d7 0x187426085970ebd 0x111c3b44d3189a2) (w 0x34d60c783689a67 0x20cc2c68bb3153d 0x142c2878617101e 0x2a5a5d9c39f0b92)))) (q (q (q (w 0x16040b54b7b96f6 0x34e6619882c9a6f 0x32043294d3b8532 0x349e2188d269903) (w 0x34f6377895511f5 0x6841b78b391169 0x1c6c5df8a9f1a7f 0x1f0432982ff11aa)) (q (w 0x53c02d815901e6 0x12ac68c87811a26 0x112c23d846510f6 0x30cc69180d7114a) (w 0x34462688d109a33 0x34c468883111a01 0x16641268a709a03 0x15ec1ad85269a83))) (q (q (w 0x1f040a089f49a87 0x348c68c8d019a02 0xa5442288a50896 0x299a691cc3301ae) (w 0x348c69d4d4592e2 0x351e14a88449a47 0x27d26a4c31119dd 0x112c06b8d4b82a6)) (q (w 0x351c69d8d231a9b 0x27d2691c2991866 0xa6c3ff4d3b828e 0x353e2cc89aa9a8f) (w 0x34ba6a8c2d505ca 0x31ac34b4d2f89de 0x1e2a34bc4d10982 0x1a5c4054d539a42))))) (q (q (q (q (w 0x112c06b8d530c4a 0x2054312880b07be 0xa4c1628aa48d2f 0x2a2c2b782f90c1a) (w 0xd141a68cd70c66 0x1d5c48b880108ce 0x1ab45488bb30dfa 0x12944028a9f0e06)) (q (w 0x202c34b85d90bde 0x112c14d87ff0c4a 0x204c3fe80d7102a 0x348c4078d231866) (w 0xb162878c3c8527 0x1ff43ff86970526 0x30cc69188130536 0x1ca4636828c8527))) (q (q (w 0x2a7c38186ff0d5a 0x35c2698d528d2f 0x112c69182930ffa 0x1bfe06b8a028527) (w 0xa4c40581530ffa 0x348c4098d471a46 0x163434b42939866 0x1a5e0d5896b05f2)) (q (w 0x1ca625f84cf19a9 0x3c2548c05301e1 0x104c1ce4aa5809e 0xf125d9c3c70796) (w 0x32144694c6d86b6 0x351e4a288ee9a47 0x6841474d5388d6 0x145628a846c9aab)))) (q (q (q (w 0xa3c6abc21f054d 0x22fa6adcbad1ab3 0x34644164d5d8c4a 0x1e8268ccc33073e) (w 0x22942258d211a02 0x15bc5da4d0190f6 0x358606b882c9abf 0x21146198d191a02)) (q (w 0x22fc42286251866 0x4fc3c04d019866 0x16443ee88b49a33 0x358e187882d0c3a) (w 0x1e846b2c13b13e9 0x3442258d131acf 0x1e0402d89f69a27 0x344689813902ce))) (q (q (w 0x30cc2258d630f82 0x119423d839f0956 0x358e15b88d29a27 0x35a61308acb105a) (w 0x3b42df8cad0761 0x225c03a8071124e 0x43c085805b084e 0x56c3d08781059a)) (q (w 0x19746b4813902ae 0x1b6437c866b0c86 0x11ac48b870f0dea 0xa4c68988a50896) (w 0xe9428040719866 0x13bc0a188d113ee 0x1c3c03887c101a2 0x11ac377891711aa))))))) (q (q (q (q (q (q (w 0x30cc2258d13114a 0x57c2b88d6880e3 0x34446b340758896 0x27d2076c0d10896) (w 0x3b43e043a58272 0x1d613081e100ea 0x20b2076c4390b61 0x19746b481390a5a)) (q (w 0x112c23586f90c86 0xdbc027882a8b7f 0x50c46889f70a02 0x16fc3e080d109de) (w 0x1bbc48b88d50e1e 0x1d445284a908d6 0x11ec232807110f6 0x340461988bf0896))) (q (q (w 0x47460d40718526 0x11ac52089f50df2 0x30da03ac0d10896 0x343448445bf86de) (w 0x252c2b789a7104e 0x287436b87250b76 0x112c41289b7191a 0x16fc413470f873e)) (q (w 0x28fc2dfca9f0906 0x1c944cc482b8896 0x209c2c6894f0a16 0x34342d483450a4a) (w 0x95c66b818b0afa 0x20ac0628bd7152e 0x348c38785d90e1e 0x2eda387c29300e2)))) (q (q (q (w 0x15c4469482b894a 0x112c161870f103a 0x1c3e038882b0526 0x348c1658d2d1ab5) (w 0x1c3c40b826901ae 0x26da387c293022e 0x194c4a788d50b7e 0x3440a080ef0caa)) (q (w 0x112c1cf8d230f56 0x249e415881c8b7f 0x249c431882b0f65 0x1eb22dfc2c30b7e) (w 0x1c3c2df881700ea 0x1be22dfc0710526 0x1dac235805b133a 0xc82387c44b1a46))) (q (q (w 0x43c30d809305f2 0x197433585c101ea 0x129437c85ef0d82 0x1e343b5881d08d6) (w 0x1a6c46946c18586 0x1b044a5c52d124f 0x1b0622582c30e1e 0x205c387c0d713e9)) (q (w 0x112c0ac815d0d82 0x3444fa46c18272 0x252c22587ab133b 0x1eb24d3c2930586) (w 0x4e436089a7133a 0x1c4149844b0b7e 0x13c1b783c48b7f 0x26766968bac8d83))))) (q (q (q (q (w 0x2eb44d3c63b0d4d 0x27d42258319143b 0x28fe06b844b1a46 0xa4c2df8847105e) (w 0xa3c52c8bbe8b7f 0xbfc46e4bd791aa 0x189444f4c1b8282 0x32b6312889c991b)) (q (w 0x208a680c57d0b61 0x343616186251a46 0x355a689c5bf0526 0x13f45204d5b8596) (w 0x205c41d80d713ea 0x344e2df844b1a26 0x20ba607c4ef181d 0x229c42381530e1e))) (q (q (w 0x16fe22585bf1a26 0xa3c10f81f9054d 0x1c414d85be843f 0x16fe0ac882a80e3) (w 0x1c3e276844b1735 0xa325cdc08b0141 0x269e134844b134e 0xa023c9c7931189)) (q (w 0x1e8215fc27f057e 0x133c3af4d1389a6 0xdf44ca4d67897e 0xbec39f4d69835e) (w 0x167c1898a048e7f 0x269e17f89a68b3f 0x35ae2698d530f41 0xaa26b6c587123d)))) (q (q (q (w 0xaa616e82f119de 0xaa43368cef079d 0x1a6c29642a98af2 0xf3e134814911de) (w 0x9a42258d6b1149 0x34e406b8d4b1ad7 0xa4c61980710896 0x261e17c89869a73)) (q (w 0x1e045d688d304be 0x1be40a386ad0c86 0x134c4fa846b0f42 0x35c452844b02be) (w 0x97c03a87c084bf 0x7e60fc82d084bf 0xa4c038825f1059 0x35be6198d39108a))) (q (q (w 0x1f026b8c14b13e9 0xcc26b9c4ef1576 0x4e40a882f91a3e 0xba46b98ba10f26) (w 0x9a406b8d710f42 0x34e44228d6f105a 0x1c41498c330896 0xdf451c87589a3f)) (q (w 0x2b9c413437d81aa 0x12fc2678cc89a73 0x2e44413859d1adf 0x35ba5c8c6071046) (w 0x1c44118d6f969e 0x13dc25385ee9aeb 0x11ec232839f1aea 0x35d60388d1f0bae)))))) (q (q (q (q (q (w 0x35de4118c571039 0x34e40384d798bae 0x11f439288fa9a73 0x16341be89f50e1e) (w 0x35e40a9844b12d6 0x1c468f8d751a72 0x108448c846a86fb 0x1c3e2fd8cd912b6)) (q (w 0x1eac0a9844b06fa 0x347c6ba8d79181e 0x11f44ac437d80e2 0x142c23589f50dde) (w 0xc4c2c681ef13b6 0x112c0d5896b0622 0x1eac1be88250e1e 0x35e40a98d39181e))) (q (q (w 0x1c468f844b1aea 0x1c962258d4a86fb 0x24660d582f91439 0x1c4149844b06fa) (w 0xdf626d89ce80e3 0xda24acc44b1231 0x161407c89cf800a 0xa3c0b981a117d6)) (q (w 0x246440b40f99256 0xa4e22582930536 0x251a2c2c0dd1ad1 0x4524a3c17b0696) (w 0x231c0d54027804e 0x2fae60188c6943b 0xaaa68fc3230ad1 0x144c47a42ab91ae)))) (q (q (q (w 0x34e61e487fe91eb 0x1a324d8c1511361 0x35a6068868d8286 0x1da26bac25b0b61) (w 0x5445894d7b9362 0x129c22285b09afb 0x16ec4a64d7f8bde 0x133c0e34947928e)) (q (w 0x71e2bc8ba90a4a 0x251e0bd834b128d 0xd1a526ca4d153d 0xa5c4054347866a) (w 0x2fc45254ba998ae 0x1ff440280d700be 0x24aa525c2970a26 0x1c741f14bf18ae2))) (q (q (w 0xf8e37c86f50c86 0x5ec328856f08d6 0x35a26c0c8250bf6 0x25646c04d8389de) (w 0xa9a6c0c5d70896 0x348c49581a302ea 0x34b4642828f051a 0x360e06b82691b06)) (q (w 0x360450ecc031439 0x36164ac87e29b03 0x29026c0c2931b02 0x361e2fd82971a5e) (w 0x1ff26c4c0d71b02 0x36046c48d8b852e 0x11ac1f188249b03 0xf8e225891f0ade))))) (q (q (q (q (w 0x20940bd8c850505 0xf8e2eb83e3056e 0x231c25f833b1991 0x347c2eb8b551046) (w 0x36044ac83e31806 0x20345d48a4a87c7 0x2874525c2970bae 0xa3a1f1c3e31b02)) (q (w 0x35c5d4c2691a5a 0x328665086549b13 0x134c3c4813b1405 0x17ec48587a701a2) (w 0x36041f18d8d8fe2 0x360c3f243e38526 0xf8c40b829307c6 0x142425288349b03))) (q (q (w 0x1db4078843300be 0x1be409c81470cba 0x12fc23589f51586 0x112c41d84cf0fbe) (w 0xf8c6c082930fca 0x2a5a149c3e310c2 0x6ac18989711ada 0xf8c1498d388fbf)) (q (w 0xf8e06b88288527 0x1a9c0788b2f1255 0x32d434286530d32 0xa6c3fb882904d2) (w 0x204422585630aca 0xf8e42083e3052e 0x159c3d242938526 0x20942fd817b0ca2)))) (q (q (q (w 0x112c6c18a1d104e 0x153c41245638bae 0x36146c18a1d0ac6 0x361a2b1c2930536) (w 0x158e2b18d8b01ae 0x245c495851708d9 0x231438186fd0c86 0x205a2b2c44b01ae)) (q (w 0x256669c868592b2 0x2562342c6850ffd 0x129440e45638ac6 0xe9c5df49599046) (w 0x1bbc32e88d501e2 0x1a6c0784b2f8df2 0x5ec0e2892b1adb 0x256406b8a4b1b12))) (q (q (w 0x175c2b185ef0ab6 0x24aa525c5130526 0x70e6c48c850386 0x158c14d8d8d1722) (w 0x28744064b918526 0xa5c6c68a4b1722 0x2562525c5630536 0x36342aa86af0386)) (q (w 0x17bc14b829b1496 0x70e14985d70ac6 0x205c4308b2f1491 0x218641a844b0a26) (w 0x71e28785d7038d 0x11946968c8501f1 0x9a428785d708f6 0x20f423281c681f3)))))))))) (q (q (q (q (q (w 0x17bc41d84a510c2 0x70c2eb82930ac6 0x20fc3ee8816838f 0x20ec2528835038e) (w 0x175c2b185ef0386 0x71e0af87a68387 0x1e920e1c3e30385 0x164c2d7429395ba)) (q (w 0xcc452e8a3087c7 0x143c2ef8b9e8ac7 0x2926115854690c3 0x16443d285670b51) (w 0x65c29445678e02 0x10bc2d84a4b86c2 0x17f4518835b0fa2 0x271a3e8c5250a46))) (q (q (w 0x17243e84b2f8bbe 0x15e42ef8a670cda 0x1d2451889368fa3 0x24de2bc8a6705ae) (w 0x2e463fa85fb0f92 0x21863e988610fe5 0x15e40c78b7f0a45 0x63e2ef850f138e)) (q (w 0x22ba386c70d15c5 0x1fca4e3c54f0fa2 0x1eea571c7eb0fa2 0x30125bfc7b30fa2) (w 0x29ce2ef857914e6 0x97c6b98d710f41 0x1e0438887a084bf 0x70c2b388b48e23)))) (q (q (q (w 0x35ce14a87f8973f 0x1d2417388c71a11 0x3426691882c85cf 0x1e026c0c5df115d) (w 0x6a46c44d838d86 0x70c409882d1b0b 0x3626364882c9b0f 0x27d46b881510e21)) (q (w 0x112c27787c1061e 0x2f3c377471181ae 0x14b25e7c46b0df2 0x1f04355813b0cb6) (w 0x187417c830f0522 0x134c3d08bcf0b1a 0x112c6c48711114a 0x20b40d480d7138e))) (q (q (w 0x204a388c1c31b0e 0x97c36449c7852a 0x271c12fc0d70896 0x70c38887f9105a) (w 0x1b265cf81c310f6 0xb8c40982b71a11 0x2092364c6c90386 0x2272388c81d0fa2)) (q (w 0x2e424e3c8710fa2 0x30cc2a981bf0ace 0x342609c8330973f 0x3c004800d0dcd) (w 0x35c0688b6a9b0f 0x159c2a58b9096d7 0x159c4074ae395c6 0x36262b388269723))))) (q (q (q (w 0x30cc2a58b910aca 0x1e4c09c86b48acb 0x203406b82691742 0x15942fd8a670e22) (w 0x30cc571829504c2 0x24ac0c288d28acb 0x15965cf8564830b 0xa823c9c66f0309)) (q (w 0x13f44fa4d8d8386 0x1ef227ec0d70896 0x9842b3889f17b6 0x159427e8b9100ea) (w 0x1b24619854b1b1a 0x1b24619854b1b12 0x29cc6b8879c89fb 0x11941308b7f1576))) (w 0x159422584ef09ee 0x35c36484fd1b1a 0xacb 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835092882556359134184931999748),(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(13,15975186632399147565061),(14,515044718053547161499015979150),(18,7674566192526900969608),(19,56825601668094157741260933),(22,954875284611965077),(32,1121523315305422983),(46,67),(48,178283314408939000453610389508),(56,6235476935654773530689),(58,391859900516835359),(61,1026920227353051177),(77,4219246329085289787507094672441476),(83,186922681163795),(84,15384953880132746133523),(89,968373436358566035),(108,1396163717401862163),(114,14362591383),(116,3449191),(118,129756131041456),(124,42041886258686790278626575054920917014),(136,1031442526463713481),(137,76473782561643824523026564),(146,15973490865),(147,99135754586070623149162501),(149,604183655912936430039030988932),(162,711654512695975969),(181,139104932954300),(182,136903627808918),(183,1031448024021803144),(184,906280312082334367367880622150),(193,10773132750418941878276),(194,93098061459255695694430212),(195,6004316231099598000573751083728900),(199,9335092958719265800361),(207,564555066070044689668406050948),(210,2150190453584585897409895756611588),(213,2072766),(216,487301631484059930168359232224634370834436),(217,10847144917140509089798),(225,1139547600761561152),(227,8301904120267162320926),(231,89464532510089730620424200),(232,1139540463600836777),(239,13208413752811003355174),(240,13893181616),(242,1806001728584532012),(245,1071976571437711533),(247,12483674284),(250,15973490847),(252,307041168638452088749129244700),(254,13134550210374361653293),(258,4612172461618674303036),(259,15973613741),(267,13208337187768912715823),(269,1892542),(270,886458763716739078921877053478),(271,51509734930558845013025570053433835542),(272,1396146124410445839),(274,59488956659663841706005026728650768388),(276,126941269622481847775969294),(279,15839584464),(281,1040455772025454726),(285,855780697969049742),(287,89464348029149190027550728),(303,5132063706320264502257565793968181),(329,1139544861647052988),(339,32038895686789422668677150),(340,1139536613699035293),(341,15237452002731508555814),(343,8043649714781443809426),(345,981889732597473426),(348,14905446628856040955950),(351,51177306249535301369560533716351205382),(354,1892581),(359,309521885896220999687650746397),(360,307041168638452088749129302044),(361,106115557138606),(362,106115557081245),(364,103915996954781),(371,139103724642493),(374,16980025517),(376,139100905914525),(378,1135012671898681500),(379,170978085085234),(389,106115691282591),(409,80273342496835),(413,16980238526),(414,108311694327940),(415,109411205955716),(416,116008275722372),(417,124804368744580),(419,262470492295739760873408970758),(420,107599010100150317097787465),(426,11953868503918762827780),(427,247610980104290664207699984388),(428,15052993570294320373764),(431,7969952822025367494789),(436,954875284611965060),(437,8043748802220925706372),(438,1026937276964839556),(446,1139523968308584512),(447,12027664488512367419398),(448,12027736546106405347334),(449,31133566403654604560826376),(458,65289927286993155009855620),(459,963883583378350214),(460,1035941177416278150),(461,1035945575462789254),(462,1035945575865442438),(465,1387164214124494853),(466,88516390961174),(470,14027448510),(471,99135754514013029111234565),(484,1139547607808778304),(487,391848905400557597),(488,15053020595190753755202),(490,112709740839044),(492,15503827137),(493,113809252466820),(495,138553767764175),(496,120406322233476),(497,127007553347760),(499,15385052987366054699085),(504,15680218895398507937804),(509,71637267500358471861739718),(517,13208337187768711651407),(519,16711852233),(520,108202698242201286787850313),(529,139102180999341),(530,89464348038150891455676424),(539,9298172442926567202940),(554,31435207625812043975131144),(561,1540287703248609299),(564,188571949088836),(569,963857187447693335),(605,8412688192242479177875),(622,15237906878391454023718),(624,138553499222172),(627,1013428677307343008),(629,31133566412661804285370376),(636,454910296507809800),(638,5131927531405191578710269112156224),(648,15436906723),(650,12544240888116390019109),(659,129757741613220),(662,153937466810400),(669,108202919607636518030991401),(670,31133566489239492303028265),(671,136905171460322),(687,1603340298196131908),(689,619028357324096065914090545309),(690,42040750337271329265220571977107374135),(691,16980435137),(692,139101174481085),(693,12101519022650443767849),(694,2150190453584401461496005454520324),(696,20737335378),(698,1639370194458026028),(699,1639378441399271473),(706,3800421137435417001991),(709,1135037413527748780),(711,201218077605934),(719,139103724495007),(729,1711436585125961788),(735,1121520015763562653),(760,20737630312),(761,129756332138641),(762,15237573608719084118071),(763,139102180974737),(764,15839396047),(770,9003029041896664555698),(772,8523368653936427344068),(789,1751936540138848260),(790,1135044008248049704),(791,15237379927543069720595),(792,1787965337157812228),(793,1121526064957112516),(794,1823994134176776196),(795,1842008532686258180),(796,15385071003414905397316),(797,27985092690),(798,31435797993673398306619428),(799,3514653),(800,1751958533056086060),(801,3547445),(802,1860016886029533206),(803,1319590975911280644),(804,3219725),(806,3481873),(807,1769972931565568044),(808,626473226745202337639444160548),(811,74961222776081747202539528),(813,3514649),(814,3547417),(815,3219739),(817,3318043),(818,3416349),(819,250089580634926464646756147217),(820,262470492037476332793191841836),(821,3547421),(822,139103590383803),(824,252559716987521837668862312452),(826,262474118076930293647676858374),(830,3481897),(831,1135034114992636076),(832,3547433),(833,14499618272979467206722),(834,9334917291387373920320),(835,1783483730447679532),(836,3219821),(837,1819512527466643500),(838,3579091736499086155798),(840,24092344328),(843,626429095750133536894124220438),(845,2531609),(846,3121461),(849,1950114167680049193),(850,1265541735216627743),(854,3547447),(855,139100301295668),(856,13960339632),(857,32038895686787773401235486),(858,869298093987987519),(859,3350847),(860,139103322087600),(864,936859236565573641),(865,106115489849489),(866,62870636653085369849487496),(867,3285329),(868,76471679074317536932200512),(871,3318087),(872,80273342496875),(873,212949263467218831024366600196),(874,968391031363379333),(876,3481929),(877,3514697),(878,9002857887516692086932),(879,981897982156013608),(880,1026900988382969956),(881,14610298737421724516418),(882,16980418756),(883,900800198816596040),(884,954843394345042004),(886,864771401797632064),(888,31435871794169839822094374),(889,37783433354946641343717405),(891,3514709),(893,3800484190580992712726),(895,47834460512288),(896,15503728817),(900,1134987379439861884),(902,1855597951952076832),(903,626448742860782653467831975968),(904,9334921799385920110646),(905,3514721),(906,963850593599782998),(908,3514711),(909,2287643984012358369288),(910,3481957),(913,1071983720074371111),(914,436896998315532310),(915,1099004218328064201),(916,1139534414608760884),(919,15237433991081509568534),(920,80273342496822),(923,1035908187637710950),(925,1008886589873487968),(926,6641386368968620933150),(927,14905446628856175190060),(928,657604719426961424),(929,1134992872366907445),(932,139101174472878),(933,3088743),(936,1026930674324283433),(937,6247244621162532862840330510188548),(938,544994935452770340),(939,3416445),(940,27649114134),(941,9187519004480523280552),(943,1117012568181407864),(945,725166955476254736),(951,69521204589670402503540870),(952,103374594995273491332653087),(959,981897982155816976),(963,9335169511116435325048),(968,120411020517526),(969,117277168147358637894205444),(978,16980435134),(983,1099008066820137156),(984,711649014467035166),(994,118211795820679),(995,1139548157161939118),(996,1035953266741813289),(997,13208364209366676987945),(998,130857253478605),(999,4464575992129231691817),(1000,1139536613296578748),(1001,1035937876733272169),(1002,1878056575655624777),(1003,1697903793326751797),(1004,4464580486932766097461),(1005,544992733543440434),(1006,463918596079820855),(1007,1139544861512736927),(1012,3468379729264097099798),(1025,8449559153044570308740),(1036,125907236135076),(1037,1139544861512794276),(1045,136904298799264),(1049,8486403092793753395252),(1057,3800421137436625002537),(1061,15839584432),(1062,139103590695108),(1063,139101107339422),(1065,983027757818548728225922727940),(1066,13134550211474074664996),(1067,900806791725064255),(1068,1031448023216267433),(1069,8412616116501197168692),(1070,2007271),(1071,9298185943824139755625),(1072,626461740326296295193935904808),(1073,3210026235790281318431),(1075,1116972980930379896),(1077,1040457420756091049),(1084,68916741666347340694356100),(1092,981901280825409620),(1099,12101532540045925842961),(1105,1008926177124515936),(1110,1026940575633997924),(1117,2398324448454615752712),(1120,12618036868861838114889),(1121,267918644895784199447479418080907264428498130846236676),(1122,1540282755446382614),(1123,12953575596),(1124,3416421),(1125,1265563178176659478),(1126,3468379737510031573000),(1127,436896997308620808),(1128,1540284404713701407),(1129,169328817659957),(1130,3383639),(1131,3383607),(1132,2547993),(1133,1265545583842967574),(1134,279253417023766550),(1135,1949907),(1136,2810137),(1137,1265563178176757782),(1138,1540282755446104086),(1139,1396149973036736534),(1140,11437373172956055117855),(1141,22817726549),(1142,1013428127551529110),(1143,1387144422915194909),(1144,1387154319325175837),(1145,126456656355462),(1146,1067479017848799284),(1147,1067469668241670228),(1148,9297884160865784561694),(1149,13208364209916567396422),(1150,8006697641899207491636),(1151,8006751685094735937600),(1152,9150310206077084893214),(1153,11400380605617169367072),(1154,16980582616),(1155,16711876821),(1156,15503556767),(1157,16778797215),(1158,257522661627167870579594682406),(1159,2548021),(1160,23019053141),(1161,16779108542),(1162,107598235323379625314820132),(1163,3416405),(1164,9334444361199361908789),(1165,1139544861513105604),(1166,229251731570724),(1167,139104597409980),(1168,972895730502197383),(1169,8412724170455587283040),(1170,1013428676904665224),(1171,154485410684981),(1172,106115355779241),(1173,169328482099236),(1174,136905640345652),(1175,139104060145843),(1176,9335178535360133603504),(1177,1103491867922202676),(1178,968384434159108228),(1179,139105000005825),(1180,139103590285487),(1181,886458763938104537795170590758),(1182,68916741666351189388239046),(1183,105015844151461),(1184,3416373),(1185,154485410668594),(1186,2793781),(1187,31435797935134301074399273),(1188,3136315825087154921508),(1189,391846156621488160),(1190,31435797993682746101760036),(1191,1878047778421571637),(1192,22885113960),(1193,262468981064678267941168398340),(1194,3383655),(1195,130855844028613),(1196,1121515610669908022),(1197,139102180974761),(1198,1391646373409341462),(1199,279253417023799318),(1200,120411020517574),(1201,1099002568590901426),(1202,1031448573777617060),(1203,169330361204789),(1204,136905573966025),(1205,2072814),(1206,18858287172),(1207,16980025503),(1208,139100905971886),(1209,12581147876616525348872),(1210,1396149973036736550),(1211,9224471041622993944754),(1212,1400667318371532822),(1213,9335151503865624019122),(1214,15973351505),(1215,8412616123095850721344),(1216,105561505669174),(1217,16711983320),(1218,1099004218328064196),(1219,869291495843684413),(1220,9187581982298947878934),(1221,954868682508214356),(1222,15973802210),(1223,16845750444),(1224,16711868629),(1225,1135037963283595468),(1226,26297162157928486757777430),(1227,130855776870576),(1228,108202919607636519910301769),(1229,15973613617),(1230,391859900986613813),(1231,1531279404348096585),(1232,27917549576),(1233,22817710131),(1234,1531393203801333796),(1235,26297272815874931079503894),(1236,153933574184968),(1237,1135037963283333292),(1238,12101519016052702871593),(1239,7010605009111549714582),(1240,1261061224729329681),(1241,9003029041897000100018),(1242,8412616116498780954676),(1243,1026930671908069430),(1244,1040433780048076967),(1245,187470423957540),(1246,1026930671908069381),(1247,108202919607636520111628361),(1248,12101532526851584983081),(1249,1387144423049437213),(1250,1949915),(1251,76472823101268406066479176),(1252,267426484283635819374929559620),(1253,16980492493),(1254,12545173125541533229092),(1255,954875284611965063),(1256,869299194304913553),(1257,71333560125763489279221905),(1258,180875367694404),(1259,27985092676),(1260,92368641007625),(1261,1139536614974136489),(1262,11437445230550092947487),(1263,105563586043937),(1264,6936791018916401111197),(1265,2793753),(1266,1071986467646464175),(1267,1121531005711491109),(1268,153938137980950),(1269,2810165),(1270,31433842382079912250097672),(1271,1949759),(1272,391859901523484704),(1273,238047824592932),(1274,46734747369494),(1275,382851050450894856),(1276,153937466810376),(1277,963849490866184201),(1278,186930197864530),(1279,1261038134985228295),(1280,1396151622304055327),(1281,47834460323862),(1282,16980492478),(1283,1396220891536605206),(1284,86867257507863),(1285,154484940881956),(1286,238718270457511944),(1287,1396146124611698710),(1288,1261048030589878294),(1289,62870636653085369849487502),(1290,180871810433032),(1291,1135017063770292289),(1292,963880277191761929),(1293,130855843651729),(1294,16980418753),(1295,720663361554112654),(1296,118761685950614),(1297,15973441695),(1298,7084252354570109820981),(1299,1031442526463664276),(1300,267426484283635801780595769380),(1301,9002984003701568995476),(1302,46733807845384),(1303,15973589168),(1304,12953534641),(1305,139103523577956),(1306,10920940906132697063462),(1307,13208364209916567248966),(1308,124825649627337670324174870),(1309,62870636662092569238446216),(1310,127008962560166),(1311,391859901187940405),(1312,51682885672982),(1313,109960826789897),(1314,27649548370),(1315,106115355779217),(1316,1071983718196191407),(1317,9003042556543233335429),(1318,3800421137436624732168),(1319,1013428676904648840),(1320,1026929028479910053),(1321,391859902328913942),(1322,463918596079820822),(1323,123709555335328),(1324,127008760193063),(1325,1135023660840157249),(1326,75564874335441879278280861),(1327,123709488275606),(1328,1035937873579024425),(1329,95668787273879),(1330,1581228),(1331,139105000005820),(1332,125908041703600),(1333,15973769406),(1334,1071983718196297894),(1335,2048231),(1336,130856984846512),(1338,99135754491495030840434705),(1339,62871559003799854343397511),(1340,16778772591),(1341,4464580474287509880863),(1342,16778125375),(1343,8301827554674377588872),(1344,262472306053458110236139733022),(1345,13208332683068834390054),(1346,13208332683068297371689),(1347,130857387729094),(1348,1134992872366907446),(1349,1556652),(1350,9298194926832661831741),(1351,7674633752569565028492),(1352,153936527015943),(1353,1134993975838171159),(1354,9261364533069014925476),(1355,11678351519),(1356,9298185943824139460677),(1357,11437373174605322436639),(1358,1787965339640979460),(1359,12618036865013211799574),(1360,815248850004713617),(1361,120410953269398),(1362,18791604246),(1363,1396163716931960851),(1364,9298190405637694103591),(1365,170428463505427),(1366,106115690315806),(1367,14647975838707683164191),(1368,103374594950228149008785430),(1369,382840056878202911),(1370,16980123807),(1371,887303695062114436),(1372,1261038134381240328),(1374,108202698242201285109932073),(1375,972895731106570441),(1376,36573732709031619284246566),(1377,981897982156210240),(1378,1040451924943102153),(1379,13208724497886757011494),(1380,62871559003799854209179781),(1381,869298093987987615),(1382,139101174489269),(1383,1396149973036711967),(1384,8301750990182512992398),(1385,1117009819401953400),(1386,9150553421901131186296),(1387,72241804197143180798927044),(1388,139104597016749),(1389,74959230527712989739933728),(1390,1139544859096899772),(1391,869298093987979421),(1392,32038895664264827462058000),(1393,626455997485931267936326582312),(1394,118211795820694),(1395,2072807),(1396,153934379614213),(1397,1540281106178916383),(1398,1139542110049312935),(1399,7046903955029422686216),(1400,252563344724350999821138575364),(1401,15385147564608570695757),(1402,1261043631872196616),(1403,13208337187768711176199),(1404,3088741),(1405,1261055728781877256),(1406,102762605831897403118108676),(1407,13208337187768711766095),(1408,869298644079050780),(1409,66527433064456),(1410,421967749342159459622661963987299036446724),(1411,18858582120),(1412,544992731664138248),(1413,139104597057724),(1414,7637744768021773295756),(1415,15503851696),(1416,13134568226422474448964),(1417,153934379614225),(1418,56826646987983072070380302455825514500),(1419,1035953266741813302),(1420,73752444949314404689027219),(1421,972895731106168978),(1422,127008761372873),(1423,12101532530700077023273),(1424,99135754568059523376398344),(1425,1031441426817818788),(1426,153936527171616),(1427,1396151622304153631),(1428,8412679160296561352741),(1429,981902380337037398),(1430,10920940921525859852293),(1431,139103590695076),(1432,28789964822),(1433,76170185763930494244798588),(1434,3837138962656105070600),(1435,3088713),(1436,15503769766),(1437,118211594076231),(1438,1396198901773951014),(1439,138551350992993),(1440,1135044558003863582),(1441,106114750791696),(1442,1396146124410372127),(1443,5111771402567281864138860839272596),(1444,207261633085471),(1445,66527433064470),(1446,544992733207724063),(1447,2072783),(1448,544992734415757344),(1449,24093073512),(1450,139104597156028),(1451,16644571177),(1452,16711950549),(1453,16980418748),(1454,106115624067229),(1455,118211593429015),(1456,130855843766437),(1457,118211795796118),(1458,186923084324932),(1459,1139547058992291960),(1460,1117012568382709880),(1461,869283245211705367),(1462,7563957791725995540620),(1463,8412697195593711812805),(1464,2040039),(1465,7563957791726800871560),(1466,15973802182),(1467,2941239),(1468,69520282076803788751044742),(1469,1409183),(1470,103915996831901),(1471,76471679380601345262813214),(1472,136903559790678),(1473,73753182891143744275939525),(1474,16778772655),(1475,16778649759),(1476,11437445232199360462895),(1477,1139530566855131222),(1478,139102583496790),(1479,2072639),(1480,1139516820677247028),(1481,215511728767022),(1482,7674638256168252850309),(1483,7221260807318735326679160785797124),(1484,186923755413509),(1485,62871780364728738858016904),(1486,1076486768202145926),(1487,9334921762551408271401),(1488,423386199433338912),(1489,1099004218327867565),(1490,423386199433338911),(1491,1099008066954502308),(1492,3210116305033915318294),(1493,186923755413577),(1494,1396163717401862197),(1495,37480722203628425615786021),(1496,7121298999746992775313),(1497,69521204585161854402232454),(1498,129757473218736),(1499,123709555286176),(1500,123709488177312),(1501,186923352809557),(1502,1022632168259496368033604354070),(1503,1540278906820018231),(1504,3088695),(1505,9224471042172816867506),(1506,20736901142),(1507,270245118056071190),(1508,436895897662758920),(1509,46733807845398),(1510,436895897662758934),(1511,272378244514505771072511852566),(1512,382851052330197042),(1513,1556655),(1514,73753182891143742128226472),(1515,8377402758956301223785055044124694),(1516,382840056878194717),(1517,1013416031648350367),(1518,20871848040),(1519,120411020517511),(1520,113945317250806005604073494),(1521,127008761307337),(1522,16980435151),(1523,8449581680389965119635),(1524,1695934),(1525,139103590424767),(1526,206716307021865),(1527,103374594981762692249214998),(1528,382851051994652708),(1529,1139536614907257008),(1530,1860038328989499447),(1531,153933708501014),(1532,8449581680390569533588),(1533,206716307038249),(1534,73752924623204367514050724),(1535,3800466176181677662239),(1536,1860034480363323447),(1537,139103590424749),(1538,626471413061271037147977580700),(1539,107598235323386772274618404),(1540,1387164214124494889),(1541,16979976351),(1542,1062975419295572101),(1543,436896998315532319),(1544,1607840595865649193),(1545,391858252255854614),(1546,864795044384989340),(1547,1121520016703504534),(1548,1396149973036736543),(1549,292764215905869846),(1550,972888033585143944),(1551,9002984002601856114836),(1552,83021248921632),(1553,127008694149296),(1554,127008962699465),(1555,13208945174268498165830),(1556,136905574064343),(1557,118761685926023),(1558,75264118746180303827091656),(1559,1387177409069375541),(1560,136905573982409),(1561,66527433515093),(1562,15503999174),(1563,15504023750),(1564,972895731106242695),(1565,119687567288493311217205314),(1566,1892578),(1567,207263646523428),(1568,1261048029985816593),(1569,11474370266987869519910),(1570,4464580470438883541014),(1571,968389382498336903),(1572,1387177408264028189),(1573,8818611126460476784800),(1574,206716306792489),(1575,138003206561927),(1576,1387177408398270493),(1577,1071983720075411495),(1578,127007553233065),(1579,136905574064329),(1580,8265123243004034785401),(1581,130857387704455),(1582,11437445230550093045801),(1583,1139536614974202029),(1584,1556591),(1585,1071974922103275670),(1586,153933708402696),(1587,1261024939570503688),(1588,22818627669),(1589,123708883837075),(1590,8449545647194900054152),(1591,36573806527536961952342057),(1592,89464348038150891925479432),(1593,235847324770326),(1594,1860038328989442086),(1595,12617996332616565317651),(1596,1697904892972613687),(1597,10920940906132697063460),(1598,1035941177416278183),(1599,1387199398966370354),(1600,10367534088020646502422),(1601,28790415445),(1602,20737351765),(1603,11363649245956354228265),(1604,1035941177416278159),(1605,1387177408666705956),(1606,1035951067986968641),(1607,12101532530700077006889),(1608,17613609726801645310645872814238875652),(1609,1842020080779714564),(1610,13208337187768711503919),(1611,153937466695687),(1612,1012738319093439253098075930628),(1613,1035896090862026780),(1614,1531279404348096589),(1615,38219645829515324900525405569062936712),(1616,18858303573),(1617,1013423178742210624),(1618,15503728799),(1619,869283249305419806),(1620,869299194304921745),(1621,1134999473195065384),(1622,1026943868732211265),(1623,1387164214929825837),(1624,1013428676904665284),(1625,864790092622602292),(1626,227056332455986),(1627,76473561133181838197891236),(1628,1139536056761974812),(1629,1139534414205222940),(1630,139103590449316),(1631,9297870650066969813079),(1632,1139537156407820316),(1633,15504023718),(1634,129756332417223),(1635,1099008066954502340),(1636,119860593524790),(1637,1135026966690889852),(1638,1035947774888738918),(1639,139103322095718),(1640,1949923),(1641,130307497402559),(1642,981897982156111924),(1643,125907236135081),(1644,16778625183),(1645,1433759),(1646,139100905971871),(1647,13134568226422474448932),(1648,1139516270989172894),(1649,1135034114992898252),(1650,12819202207),(1651,15973318815),(1652,1139534412057477148),(1653,9335061420876953264224),(1654,105561505865782),(1655,12483698857),(1656,837762450564874376),(1657,153937466613789),(1658,1013398437381013534),(1659,869299194305134752),(1660,544992735355199517),(1661,864770299802419233),(1662,16778911943),(1663,1126026365042745478),(1664,125908041466029),(1665,13960085679),(1666,981897982155915292),(1667,68916594024816563794845828),(1668,869299194305052705),(1669,98964368785460),(1670,8264704342809761030197),(1671,127008761045158),(1672,1117016416471720056),(1673,1139547060267057180),(1674,382851052866813960),(1675,9298276031216628244600),(1676,1116971880478416927),(1677,391859901187940381),(1678,138004682899630),(1679,16980123837),(1680,382851052665544726),(1681,391859900852396085),(1682,1062963875161702575),(1683,9335065925025330012329),(1684,74959156740736696243986454),(1685,626472621580793837967118966806),(1686,20871569493),(1687,75564984979828040922751028),(1688,1117016415397978232),(1689,1013424827203485712),(1690,69218825511269061470003365),(1691,139104932561069),(1692,1139547607807819828),(1693,382851050249568273),(1694,12581174911410442641478),(1695,1116958685131235367),(1696,123708548440233),(1697,125907840344228),(1698,1139548160047620270),(1699,1535763210618421277),(1700,105015240106143),(1701,436895898602577942),(1702,436896998315532343),(1703,1135032462235525292),(1704,9298185939980211585181),(1705,3136315823437753237533),(1706,1396207697397170198),(1707,32038895686789422534418462),(1708,51509734930558845013025570053903597590),(1709,309517048717031858147919454238),(1710,1135043453593067585),(1711,123708548448365),(1712,136347495620631),(1713,169337474703413),(1714,382851050383843350),(1715,1139547060267761784),(1716,436900846740611103),(1717,5132063684254674921035933204013109),(1718,20736819208),(1719,16980385846),(1720,436895898602283030),(1721,1116998822607650856),(1722,129756332302509),(1723,1121530454076882998),(1724,1139547601365434422),(1725,84631448849462253813309462),(1726,153938137784337),(1727,616567892746987996048832987281),(1728,1139547061609234532),(1729,9150454358652784410640),(1730,3800421139084684468265),(1731,981897982156275784),(1732,139101173760054),(1733,136902150111284),(1734,9334863241594775707712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299c5bf80751019 0x9844e385fb17b6 0x15962b284fd1b1a 0x348c495821f1759) (w 0x9a406b8c851a5a 0x271e50e88aa843f 0x1c4210fc21f0e79 0x2b8a27ec4fd0aca)) (q (w 0x2e7c27e8c33052a 0x348c40644fd8d92 0x1c4634d82828acb 0x362239ec54b1721) (w 0x30cc2a5873d1a46 0x35c46a0880a8e7b 0x348c3f088050f16 0xba43a4844b01ae))) (q (q (w 0x2092539c2b705c6 0x29cc3f189291272 0xadc5cf87490e7a 0x1b2427e82e305ae) (w 0x1b262ad894689fb 0x1cf642d818f101d 0x63e412818f104d 0x108427d85091149)) (q (w 0x3cc2b588c50272 0x1f5432a86d70dfa 0x11941cf84ab0896 0x13ee06b805f08f6) (w 0x22ba3eac66d1461 0x112c364885b943a 0x97c41646c99026 0x97e40986c90ff2)))) (q (q (q (w 0x20b46b984fb10b5 0x97e27e81c304be 0x1cf44e38075043d 0x155c2ae88610aa2) (w 0xe7c303825f1866 0x15440c7846509fa 0xe7c2ae855710c2 0x119412f8c3309fa)) (q (w 0x15742ab8861052a 0x13f41cf825f1866 0x164c561407588ca 0xfe453385a90bfa) (w 0x2f5429182090402 0x177c2bc850f0a4a 0x15642a9883d107e 0x98c2d8418f837e))) (q (q (w 0x97e537883e843f 0x211461985fb0a96 0x1a1227dc0750386 0x26e468744fd80ea) (w 0x10bc1f1468583de 0x1b262bf85b087c7 0x2b0c2ca842f0b4d 0x299c33685fd03de)) (q (w 0xed452445fd8af2 0x25c42ca85a70b52 0x317c291835b0bfa 0x154c41a883f0a1e) (w 0x17f62bc85e30aba 0x16c457683bf19e1 0x154412688350b52 0x299c41f897105b6))))) (q (q (q (q (w 0x32f429285c90a1e 0x15e42fe87e5031a 0x211461984fb107a 0x13f42f181c300ea) (w 0x70e1298a3a80eb 0x337a27dc3170539 0x166c2d344fd8a9e 0x13ee27d80748bfb)) (q (w 0xbc2336c1490f35 0x177c2fd891f170e 0x804292473d8af2 0x175c62b420197aa) (w 0x15bc1b789c890b7 0x2e0c31948618842 0x15e42eb8a670b92 0x1640a78b349253))) (q (q (w 0x26e60a98ba0928f 0xbca4e3c05101e5 0x12cc07d42f3855a 0x12ce0ba827c81f7) (w 0x2d524e4c029156d 0x12645624a3b8bae 0x29ce2ec8c569493 0x254a525c5e71495)) (q (w 0x114457549538672 0xd5e19a8356956f 0x30b255dc55318e1 0xcdc5784ac5892e) (w 0x278616c89e095c7 0x872575c0cf1835 0xc3c5ae421d835a 0x8960bd822495db)))) (q (q (q (w 0x14f24dfc54d137d 0xba46a8453d8696 0x2d7602f89f895e3 0x2e0e37c8b7f8cba) (w 0x1d4607896f0f55 0x227a5c8c5d71aee 0x35c03a844b1a96 0x6ac46b8a06973f)) (q (w 0x1d44f48a078ca6 0x16344b54ba181ae 0x35c2258bcf17ab 0x30b62a78c1b8352) (w 0x17ec4b585991a89 0x2e84616889d18bf 0x326a5cfcb9f0352 0x1d422586071a42))) (q (q (w 0x28ca616c4f701ae 0x14b2519cc1b0a9e 0x29cc3ca8149140e 0x134c61681a91466) (w 0x2e4403a80d7173e 0x3641a988c2940f 0xbe43f98467193a 0x245c46b88d512aa)) (q (w 0x195432981ab0fbe 0x13a44f887a70a66 0x54c6078ba113d2 0x1fdc03a844b1372) (w 0x216c3f840d981ae 0x1fac3fa87e301b2 0x2b9c02e85d7140e 0xc443e3485b89f6)))))) (q (q (q (q (q (w 0x1f7c29e88249187 0x17c52680d10f56 0x1f7e41385d70896 0x13dc64d814913ed) (w 0x17c06b8843173e 0x1d43ef844b0c0e 0x1fc40a48ce88fbf 0x1d42eb80d913e2)) (q (w 0x1f7c3fa87e306ea 0x13ec573805d10b6 0x13ee1a28a2c81b3 0x1eac0a9844b0e1d) (w 0xf42387c075181e 0x1dac3c68c930cce 0x27d415b82f10302 0x16040b586511afe))) (q (q (w 0x13b42748a9704ae 0x11ec2328b870e1e 0x17ec02e85d70896 0x303c3d581531052) (w 0x256a1e8c0751046 0x62c2c38527077a 0x20940d58313152e 0x303c3d585ef07a2)) (q (w 0x175c3fe881d1046 0x13dc6bc43d180ea 0x1d21e8c0d907a2 0x202a333c0d70e4a) (w 0x199e22586671232 0xf3c65d470f87a2 0x175c2f784a5100a 0xf461e8870f00ea)))) (q (q (q (w 0x166e217859b0b5d 0xf42387c3690a4d 0x129a1e8c0d90532 0x11ec23285ef1ade) (w 0x199a392c39f0bae 0x157c038466789ee 0x235438e8bbf074e 0x267c68a86ef0dea)) (q (w 0xe9e06b844b0696 0x1d440683cf1971 0x3e452a8cc08fbf 0x1d406b839f079e) (w 0x199c3ef86071a16 0xf443928075074e 0x16c07a40f981b2 0x111c10f43a7829e))) (q (q (w 0x36414c80f8843f 0x255433e822481b3 0x3646a68d6a81f3 0x364409882d00ea) (w 0xf461788ad8844b 0x165c0f08d490c39 0x1c965bb85388ccf 0x20b44b78ba50f81)) (q (w 0x31a23efc0d9044a 0x22bc35386e5122e 0x22d40d4854f1536 0x1d44b787c114de) (w 0x364112882d0bf6 0x17ec66e8a669087 0x216c37888ae90b7 0x112c06d847d0f82))))) (q (q (q (q (w 0x29bc45a8225105a 0x339a378c0d90bf6 0x13bc5e787c10b1a 0x89441682ed0896) (w 0x3642fd8a6f116a 0x216e69588a4844b 0x22d40d486f1044a 0x112c42187df14de)) (q (w 0x36441685fb00ea 0x167c46187a4844b 0x2d9c694459f8bf6 0x21ec6b0844b0cce) (w 0x36403a82250ff2 0x1f04277885a844b 0x112c6b087df044a 0x22d2112c0d900ea))) (q (q (w 0x8946b08a6f14aa 0x3ba06cc5fb01b2 0x191432942258292 0x1bc60bc82808c8b) (w 0x35c48685bb1329 0x3454b87b08fbf 0x165c2cc8009001e 0x216e277884392d6)) (q (w 0xbb42fd8cd90f65 0x24361188cc29187 0x2466287859d1319 0x24124adc2ad0629) (w 0x1d443f5498d894e 0x1fcc2a587f49373 0x154c44f4a078f92 0xc5c1514a338fe2)))) (q (q (q (w 0xa8e06c85eb00ea 0x1d444dc85570fe5 0x26e625f8ccc8ea3 0x293606c862700e9) (w 0x1a1667781eb0d09 0x2956406854b101d 0x189c491c923113d 0x2b9c06c80751866)) (q (w 0x21d43338cce9537 0x36461985570a96 0xc6c1464b918546 0x9a406b85651a5a) (w 0x2b9c52a8b91104a 0x2a6c06c80751866 0x2504477879e8acb 0x9a447486a709a6))) (q (q (w 0x152c41387bd05fe 0x23be06c80751866 0x1eec41280db134d 0x295454d856511de) (w 0x36403a8c3315ce 0x15942bc81d08acb 0x354c3cd41d18546 0x293441182690e7a)) (q (w 0x1cf603a85650896 0x247c42782ad0355 0x177c03a83170e7a 0x202a39ec5650af2) (w 0x36403a873d0c4e 0x3c1a18b2e8e7b 0x2d3c0b98009001a 0x17ec32884bf099e))))))) (q (q (q (q (q (q (w 0x15942bc85df0896 0x165c39446518e7a 0x154440284410b4e 0x74439e8651101e) (w 0x36461985650af2 0x15962cf87aa83a3 0x25c22cfc54b0f39 0x299c16d8cef1272)) (q (w 0x7440c68b2f0b92 0x21d216dc2a31536 0x22a2328c5570a96 0x194632888730aa2) (w 0x326a39ec00f0f61 0x181c2698d210b3e 0x1d416d84f70896 0x30cc5738b1701ae))) (q (q (w 0x241a1407581b2 0x349c06cc00d001e 0x12fc26785c914ce 0xb6c03a818d165e) (w 0x1e0203ac2a303a2 0x2d6443841d180b2 0xb6e26987968547 0x167e02f817b1419)) (q (w 0xa02471c8e301dd 0x23be13680cb178a 0x238e22980cb11c5 0x1d4a465c8cb01dd) (w 0x1d4e65782830302 0x24e626184d50dbd 0x22224d3c08b0269 0x2592506c4bf099e)))) (q (q (q (w 0x13543af4a4d8a1e 0x7ba597c4c31537 0x13546824b91845a 0x132c16d4b9f8986) (w 0xae615c875285b7 0xf2a135c26b04fd 0x136444047538886 0x35c11289e90f36)) (q (w 0xb9c1494ba180ea 0xb9e1f286688527 0x374147803b0909 0x19a667a878e81bb) (w 0xd8c006800f0679 0xddc4664ba586ce 0x3544e3437780a6 0xdde06a8376938f))) (q (q (w 0x60bd81750001 0x17ba5e7c14f1881 0x9a40004c0f8942 0x9a4593400180ba) (w 0x282606b8a08964f 0x306e26184d519a9 0x2e9a616c45318ed 0x9a46434c778bbe)) (q (w 0x326e4a08c08990b 0x15e41ae87af17f1 0x66c14447af8bc2 0x32be0d4872e993b) (w 0x2eb414782c91aad 0x194c4a088d711a6 0x35c13480ef0caa 0x32ee64d86a69973))))) (q (q (q (q (w 0x2d2a660cb4f165d 0x249c0774ccf8a96 0x3741818674924f 0x2fd439782c90576) (w 0x194c49388d711aa 0x1e7c277813d19e6 0x282413488b30f7a 0x299c2a588aa81bb)) (q (w 0x249c65c82b71166 0x19d606b814b1696 0x311211dc0890475 0x311613485530352) (w 0x24e61878be91271 0x17ec53384c31159 0xc3c2b44cb989aa 0x337e13c82a099bb))) (q (q (w 0x250446a88e504fd 0x34407786550ca6 0x32be06d8cae91cb 0x36c5d68c730d55) (w 0x178468f8b0a98e7 0x339e06b8c449617 0x1eb4277814311c9 0x1e9406e48e5856e)) (q (w 0x31cc0c7854b05f2 0x20f43c7881719f2 0x1eb44728a6709b2 0x1e3a06ec5fb04f2) (w 0x29bc40b84d90cea 0x17ec31380dd022e 0x2d2a06eccc11616 0x32bc3ac418f8286)))) (q (q (q (w 0x23965e989708ceb 0x1d1435688d517dd 0x239417c85ed0e9e 0x1eb406d84ef0a96) (w 0xeb42d348e58ffe 0x130c56185790b32 0x8b42d44bef89aa 0x239441e857917de)) (q (w 0x23963ff89710b32 0x1e9411686131095 0x1ffc4b888e5107e 0x20f406d8cce845b) (w 0x8b412f85fb14ce 0x13643c7813d0bf6 0x37458588170f5a 0x31843e5422d8c4e))) (q (q (w 0x1cc45f6874512aa 0x3c00482951272 0x130c0068ccd19aa 0xa4c5f48cdd1972) (w 0x97e18785e109aa 0x26c2309cbe10bd9 0x37412f48e581ae 0xc445f4425f845a)) (q (w 0x130c3e38ac31273 0x1ffc2fd84d519b6 0x374313822d04be 0x1fe433a88b4845b) (w 0x36c2f082950526 0x23543b8425f905a 0x194c5d0467591ae 0x20b43e084f70cea)))))) (q (q (q (q (q (w 0x16c43d4771908a 0x97c3b847c78f02 0x1e843e0813d09de 0x8b406e881309b2) (w 0x2cbc49c81ee84bf 0x8b440982ed19b6 0x231a06ec25f01ba 0x6aa116cd1f1a6e)) (q (w 0x97e26c8c1512b6 0xbe44218c730e61 0x6ac0078009001a 0x160426c84c3173e) (w 0x97e26a825f02d6 0x1dc640b82c10f19 0x2c2c06e8b4f04bd 0x210e5a78cd484bf))) (q (q (w 0x97e12f84d50986 0xc5249cc0850139 0x9da4adc1e703d2 0xd042ea81ab0622) (w 0x1784004800d0686 0x130c5a7800f0bf6 0x302212fc25f09aa 0x304427e43118c86)) (q (w 0x2072585c26902f6 0x3022597c7ab17fe 0x3d25cfc14b178a 0x28541d847118e22) (w 0xb044a189e8942b 0x16e4392494384d2 0x1512392c995051e 0x16f434b45459aaa)))) (q (q (q (w 0xdd40d485550e4a 0x11dc0028c9c8d2f 0x178411889710372 0x2f1606b88ca9743) (w 0x33643d34be186ea 0x17ec34b8be109de 0x35c26c89df05da 0x194c4f44697852e)) (q (w 0x25a434b88c30cea 0x178414b80d70792 0x1a5e5b887f48793 0x99c5b8845912ed) (w 0xbe45fa828d10b6 0x3cc32988d70356 0x13542fd869700be 0x35c26c89df05da))) (q (q (w 0x149a34bc5e1052e 0x299c2f7828508ea 0x11d62fd85e10af2 0x1a5c42dcb7110e9) (w 0x11d41e485e112d2 0x1f8c66c8b2e8793 0x2ce234bc2ed0bf6 0x233c2e8836f1742)) (q (w 0x30f42f787a50aca 0x1f8c413881d00be 0x25a423a83c90d2e 0x1c921e4c5e105da) (w 0x97a23ac7df0b7a 0x1f2a1e4c0dd0792 0x1634148856596ee 0x6a40d5896b05f2))))) (q (q (q (q (w 0xf2414c825e8d2f 0x28c469240dd81ba 0x228a12fc2d70e92 0x37426a84c3169e) (w 0xb5e5ee897481bb 0x3721e4c05f15f5 0x272404e40dd8996 0x5f41a7851e8e4b)) (q (w 0xc3c5f4434f8ab6 0x130c26a88a28fbf 0x25de06b8b4a9187 0x6a423ac0d708e9) (w 0x6a41ba847493d3 0x2bee17c8c6088eb 0x35c3a28c791472 0x2cbe05580c09473))) (q (q (w 0x227a17bc2f71759 0x282c5ae4ba18352 0x2f8639786529417 0x26fa5f7ca390bd9) (w 0x17b43a2895517aa 0x159c4424bd58aae 0x374313883717aa 0x8b40d54bd580ea)) (q (w 0x263260ac88b1823 0x2f544c6c88b08f6 0x37443688831102 0x2d3c5064bd580ea) (w 0x37403a8bd518e7 0x32762c085ac97ab 0x2ac265cc2790539 0x151c46b88d506de)))) (q (q (q (w 0x1c6c07981a10ca6 0x287441b4ccf81ae 0x1d406e8bd50c4e 0x11d62aa847499bb) (w 0x3744408cdd1319 0x17ec498498d80ea 0x189c41b88f704c2 0x24c62ef85130c0e)) (q (w 0x24c6498829b1115 0x23dc50684310bf1 0x144c06e80750c0e 0x18722fcc98d17aa) (w 0x16343518807159a 0x1d3c3a289550f96 0x22143f6888317da 0x207c06e80750ace))) (q (q (w 0x37460a807501ba 0x15a43e848f780ea 0x15a62fc88f717d6 0x220c3f680d70d2d) (w 0x37440f807501ba 0x2dc4442469780ea 0x189c445869711ef 0x1d42b488371102)) (q (w 0x317c14e469781ba 0x1f6a2b4c5690d2e 0xbc43c4697856e 0x3cc02781dd078e) (w 0x68434b83310272 0x2eb4147836f05f2 0x197425480d71472 0x152c2f6874f0d5a)))))))) (q (q (q (q (q (q (q (w 0x201c40f888504d2 0x222c14a82610ace 0x220c2b485f908f6 0x15a414d807501ba) (w 0x37403a88811262 0x1a6463f402f8ad2 0x8c41e0867503ba 0x302c50285af0f6a)) (q (w 0xb741788cef0b32 0x250c3cb8269056e 0x201c40f80d7120a 0x189c44585f90532) (w 0x22042b4802f106e 0x222216ec0dd00ea 0xb7451d84c7169e 0xa6440389430f2e))) (q (q (w 0x15a4445881f01ae 0x220401788370c4e 0x1d463980dd00ea 0x33945f4402f81ba) (w 0x79c129801c81bb 0xb760a5879e83cf 0x83e04f820f0039 0x14b2129c25303dd)) (q (w 0xce423f43c18296 0x8f435a4337866e 0x11fe02a8c928673 0xae20f3c08903cd) (w 0x22ca15cc6351712 0x2e4a254c561137e 0x26fc54186830446 0x11f42a244a98952)))) (q (q (q (w 0xdd451c447d86de 0x158636786768a8b 0x26622b4c35d0789 0xfcc29145f98b1a) (w 0x152c41e467587ee 0x15444024677907e 0xdd44e04683901e 0x71e0e387e48d2f)) (q (w 0x1b3e1e580430785 0x24c621784390011 0x6c2093c057024d 0x3ca0d8c37508c6) (w 0x6a4c6c0d10276 0x25540d8401b82fa 0x126424441b191aa 0x2706007833e9333))) (q (q (w 0x253242ec85d0bdd 0x156c1a5863d0b7a 0x1704614494d82f6 0x14d65a985349507) (w 0x3c25a9c49d1209 0x17146144bd580be 0x115c2498488982b 0x157e1a5855e98ff)) (q (w 0x1222543c593150d 0x4840774c938b8a 0x259c235411d823a 0x259e0d18c908243) (w 0x21f203bc3ef00ed 0x229c44688b102de 0x150402681b887df 0x1a743064c918a86))))) (q (q (q (q (w 0xe6234ec2cd04fe 0xbc43f4cdd9856 0x3cc5af83b099d3 0x1d3c3a6865d0db6) (w 0x33ce0a38b0299e3 0x5043b24cf580b2 0x4fc3b64d15829e 0x202268acd150f5a)) (q (w 0x2c0a690c80700ea 0xd2c5884d258aa6 0x349e20c85ac9623 0x2242694cc3f0bd9) (w 0x126455f4d2b8af2 0x25464a88baa9a6f 0x2c0c4ec8a430fd5 0x319e02c8c6693b3))) (q (q (w 0x72a6a2c4cf0dbd 0x1564448456d8ada 0x22226a4c7ef1132 0x12226a5cb2b00ea) (w 0x341cc4d4d8b9e 0x2f741484d518826 0x355621d8cd49aa7 0x32c26b0c15f1771)) (q (w 0x140714d6b8932 0x35c61ae85269adf 0x1502243c4870735 0x28a6b9c59d0722) (w 0x2bf26bbc44504ba 0x2e6407780f50066 0x30dc0268cc29af3 0x12ce16584b29aff)))) (q (q (q (w 0x12222e9c5d30911 0x207a6c4c33f0682 0x12a26c6c82100ea 0x25541a48a9f0962) (w 0x194c20488c911aa 0x23340798a150caa 0xdd42a6850d0a5e 0xbde13482f68813)) (q (w 0x250446a88f1153d 0x12c611286550ca6 0x23c64a685b9133d 0x254c36682ab0c9d) (w 0x9bc32742ab86fe 0x163c57b8735051e 0x1ab43a28c330556 0x29436942ab8e9e))) (q (q (w 0x2aec148828b006a 0x1ab40d4821d192a 0x31da01ac2ab0d02 0x188c37640a58af2) (w 0x102c1b983aa8557 0x106c20e8c6286ff 0x113c23543ab826a 0x165c1cc84908b1f)) (q (w 0x1b3630d861d0b96 0xd52369c4130731 0x3e434f47358d96 0x2efa07cc2690d32) (w 0x26ec478495393d6 0x57c28449bb82f6 0x122407186d313d7 0x53c5894a158916)))))) (q (q (q (q (q (w 0x318e24d84889627 0x31de24985e508f1 0x38a6c7c14301dd 0x1f408a4d91956a) (w 0x2d744f1899e9b27 0x1a142a049e38896 0x16442e486010c06 0xbc45f468594de)) (q (w 0x365e06789b09b2b 0x3a629b80e90451 0x133426084e71111 0x234a114c4a509a2) (w 0x2f424a9c44b12a6 0x24542334bd1859a 0x6c248ac9171192 0x2a1a0d8c05700a6))) (q (q (w 0x14345144a878722 0x6a45074a298352 0x282e1348a0a9b33 0x2626cdc35d1005) (w 0x2fe220bc0a3082e 0x24c41e54d9b9b36 0x6bc32280f29263 0xc0c3384d9d80a6)) (q (w 0x12f42648d508ce3 0x17c44954d9f8a12 0x368620c848e8be3 0x2c22212c05f0849) (w 0xe442444da380be 0x369e0a58b4a9b4b 0x2c626d4c50d0c79 0xb341414b198bd2)))) (q (q (q (w 0x2c6622d8b188507 0x11141c780630789 0x32c624f8cb09b57 0xa326d6c55d18f5) (w 0x5ec6d44d599ab2 0x29469a8cc69b53 0x16f437940a58bbe 0x16d434e45b78b6e)) (q (w 0xd5a379c5b717a2 0x14402f835787da 0x3d40878471014e 0x18fc37b80ef15d2) (w 0x175c6c043ed8cb6 0xac057833e9a6b 0x27242018526815f 0x160c0764085810a))) (q (q (w 0xf4c1ee84e29393 0xdac1c280089b03 0xe161fa8cd486d7 0x235463a8a590909) (w 0x12f466a4a5981ae 0x8e611c80909b5f 0x2cf26d8c02f1029 0xdbc33c848f11ae)) (q (w 0x30ac1ef8398967b 0x17042e28c9314de 0x26446d888089b67 0x36d602f8bc89b63) (w 0x2de26dbc1bf0539 0x2f241b4804f000a 0x149c287834507f2 0x80c6db87e113b6))))) (q (q (q (q (w 0x4245a9880705e6 0x20546d88d2102d6 0x5ac68f88150356 0x16844b549db902a) (w 0x136c17884c719aa 0x20540b589db0f16 0x276e11b81ee8b43 0x8240d5896b055a)) (q (w 0x205447a816b0b42 0x1684614880a8b43 0x20546d88d21125a 0x23d64968c288b43) (w 0x2de640a8db11a42 0x20540f68c0b109d 0x136c263884283db 0x14342a68c069087))) (q (q (w 0x2dc40f88183101e 0x1c7431a8a970ce6 0xcc06480570f52 0x2f345e48ab30dea) (w 0x7b4421878b1756 0xbe440688010ffa 0x201c4da8805037e 0x34840a98b530b42)) (q (w 0x202c3ff88151b62 0x36d43c5403396f2 0x2d4c4218805136a 0x20546d88d21100e) (w 0x1f845bc880b0b42 0x131c66a40338066 0x2054116803283db 0x168668f8a3a8067)))) (q (q (q (w 0xce40a80330355 0x302364c43f0d91 0x2cbc0954843800a 0x7b626d81ec8257) (w 0xcc411e8c711b15 0x301e52b872896f3 0x2412638c4311aa9 0x17646d94d218936)) (q (w 0xcc3038d559852 0x36de09d8ab89b63 0xca428484130709 0x185c46f860118c6) (w 0xdbc47d43858c3a 0x36ee6158b9c9b73 0x30a42e2885d1926 0x27726dec49b070a))) (q (q (w 0xbe43d4880f0aca 0x170c30d890b0eb6 0xe142c687fd0b82 0xa6c3f0880d0936) (w 0x27743d443859b7a 0x17ba6dec2f9061e 0x126c4c1849b070a 0x36fe24d8982870b)) (q (w 0x24f26e0c44713d5 0x276a49ec3c307f2 0xab42d885af0422 0x36be2648dae93b7) (w 0x14fa5c2c30d1709 0xb54198453f94d6 0x371613789669b87 0x30f46e3c59119a1))))))) (q (q (q (q (q (q (w 0x20ac4028475101e 0x1f846c5880902ca 0x2f826e4c8130536 0x1da430089b11a5e) (w 0x10bc222843919aa 0x16646e14be181ae 0x36f43b4861904ca 0x1c0c32986ad1362)) (q (w 0x35c69788c50e5e 0x103c40381a91016 0x2dc44078475100a 0x1f846c588091b92) (w 0x263a6e5c8130536 0x16bc66a85991392 0x180c3008a3103c2 0x5843298d7a9b9b))) (q (q (w 0x37346978dcb0e5e 0x11d40d4880517c2 0x37244058b71101e 0xa6c6c587e101ae) (w 0x20125f0c8131012 0x14dc2f78555093a 0x2d1440685bb0bb2 0x16342c8880f0f96)) (q (w 0xbe446b89550c32 0x1644d8871b0ca6 0x5843d48769019e 0xe14405813902ae) (w 0x2de26bdc81317c2 0xb542c8880f0aaa 0xbe433e86190b32 0x17c508871b0cb2)))) (q (q (q (w 0x33c1c2880b0286 0x204c5f08aed0f52 0x29e43e54b799af6 0x29e646b89551b7a) (w 0x2b240518d070795 0x1da40278265088a 0x29e432989b101e6 0x17bc40785d9101a)) (q (w 0x201424e899110ba 0x202c0a18d7b16f2 0x2bb43d480cf070a 0x18d2564c81317c2) (w 0x1a2c44b83790032 0x9c40f98ae10a72 0xa3c21281cd0b76 0x235c4aa867d0db2))) (q (q (w 0x194c32c83010606 0x17c50885550e36 0x2b242e08c31100a 0x204440080cf0352) (w 0x50c5b8880f062e 0xe144058aed0f52 0x204c6c5881317c2 0x2b2614d87e09023)) (q (w 0x1912408c8131022 0x16f44ff80d3034e 0x2de64c8881293ff 0x1da41a28c1d1369) (w 0x3d46be8471009e 0x203453c86530dde 0x201c2f785c10bb2 0xa6c3f08d8b16f2))))) (q (q (q (q (w 0x202c408878b0296 0x204c5b8880f070a 0x113c4ff864697c3 0x245c33e846b030e) (w 0xd2c1a686550cb2 0x17c6da855501ea 0x127424b8805100e 0x2dc440781a917c2)) (q (w 0xa6c6c587e10296 0x204c40083851016 0x1ff20c3c8110f16 0x2b240c3880916ba) (w 0x204c47586f90cba 0x201440381871012 0x280c06b8d8a8c8f 0x191c252880b0296))) (q (q (w 0x20443c58813100e 0x14fa323c1871012 0x203c2c88ccf05f2 0x362c3f0805f08ea) (w 0x23f40c388090536 0x1284405814b08ca 0x204c32388110f16 0x170469789888c8f)) (q (w 0x191c6c580d70bde 0x20060c388091026 0x20342358a790ddd 0x17042ec844b0fc2) (w 0x17bc403829b1b16 0x203c400880b16b2 0x61c404881310ba 0x16544d541878c8e)))) (q (q (q (w 0x23aa323c2d505ca 0x188440548019706 0xd247ec8151023 0xd63e58539150a) (w 0xa824c4c40b0a01 0x26ae0c385eb037e 0x29a24ffc25b14c9 0x1d243ea4a798872)) (q (w 0x15ec663425184a2 0xe62542cba50fab 0x123a564c96117be 0x107411c4b5d9aa2) (w 0x107622086828473 0x2e0e310896b1029 0x2f862818507180d 0x202a5c1c4151705))) (q (q (w 0x1ea25c1cb8317c2 0x6ac55a82f91566 0x2f8631387fd0ffe 0x201c405878b0296) (w 0x335460d8729098e 0xe5a5c1c3f51706 0x23f2603cc371afe 0x35c3fe48fd9706)) (q (w 0x1e2c0a3805b13ee 0x1da44028c710982 0x202422588fd088e 0x1da647e8441100e) (w 0x10b62168a4919a9 0x20142ae86850fc1 0x23f420e8769085a 0x12f4638441d87ea)))))) (q (q (q (q (q (w 0x107647e841d085b 0x31c43b4c4b914dd 0x23f65c188151022 0x2e0c40a84411021) (w 0xde41b983469493 0x12dc61586d286f3 0x202c2818c7112c2 0x23f45c188150c42)) (q (w 0x237c24444b79492 0x2054216881091fb 0x202461988071706 0x1ff220ec41d096e) (w 0x11ac37788d5177e 0x141c415442d8896 0x20ca25bc41d1026 0x201c21684b710ba))) (q (q (w 0x204c4058503097a 0x10b64058c71083a 0x105620a841311f9 0x141e1cf885d0da5) (w 0x258428384b71009 0x202420a8cd517be 0xfd44058503085a 0xcc312841d1026)) (q (w 0x10740c387ff1026 0x10b62be8cc6883b 0x83a25bcbeb0675 0x83e127815b0112) (w 0x201a283cab51965 0x204c3578c1b17c2 0x1e2c09e86070066 0x141c3d448118d5e)))) (q (q (q (w 0x204c35781ed1022 0x2ec20f6c6070066 0x2d3c0f6450784ca 0x1abe20e850883db) (w 0x15a603283890ad1 0x34ca3d4c00b1085 0x3102408c3b300b6 0x8d4048484382a2)) (q (w 0x223463988809493 0xda25c1c6230c4e 0x33ba1fec02907fa 0x2ec62d786170c06) (w 0x80e15682031721 0x684209899b0399 0x35fc6618591072e 0x14bc254499b986e))) (q (q (w 0x31c06686308953 0x3362308962818f 0x258e2f3850f1745 0x223a230c4610c09) (w 0x179c5d146058c4a 0x2e8e19f8c349723 0x2ff24bdc45d12f5 0x1fba5efc5e70326)) (q (w 0x32da5f0c7ed00ea 0x2725fec5e70326 0x211a60dc08b0866 0x9f613e8743144a) (w 0x2f42512cba50a45 0x17945124c1d8896 0x222c03a8898944b 0x11e426287a8986b))))) (q (q (q (q (w 0x132436f4c4188b2 0xd742164c71897a 0x15840d9442d8bca 0x271c31841b38702) (w 0x1a143f2438195d2 0x271e29982908ac3 0x267a5e1c5e51785 0x15c337862b089e)) (q (w 0x13243af4c7380a6 0x25e41484cb3897a 0x4ca4bcc44b01ae 0x132c5064cb78202) (w 0x230e26588c2941b 0x121a03bc1ff00ed 0x5744d344878096 0x26162ec8984934f))) (q (q (w 0x1a5a63bc45718ed 0x80c4ed46978aaa 0xee01d81b293b7 0x1092052c5790149) (w 0xd2c48a41b38aaa 0x24562a78da8884b 0x251a19bc33710a5 0x35c3f448538486)) (q (w 0x251e2a78a288fd3 0x6c2514c0d31b39 0xcd415f41b180be 0xcd650a839a857f) (w 0x285643e8551116d 0x33be3de854b0f75 0x341e45b854b1161 0x34be40e8551104d)))) (q (q (q (w 0x23140e2840d0075 0x195437e89f9177e 0x18ec06b844b1866 0x9a4696828f051a) (w 0x120a01dc0d70896 0x195422580f10d82 0x96c68041c58dfa 0xb4c17081e68d83)) (q (w 0x79e13289d114f2 0x30da3eac35b0fa9 0x340048d33867e 0x15ec1174d51801e) (w 0x143c2208be31aa2 0x16de2db8bd0845f 0xcc2117c769045d 0x1e2c69182b7074a))) (q (q (w 0x16c42be88c7052a 0x1104225878904c2 0xfc454043a581ae 0xc1408681e30c16) (w 0x1adc00980fd0856 0x1c2c64c865f0d8e 0x17d41a287050e0e 0xf1427a8291154e)) (q (w 0xdbc20685330a62 0x23544fc8bbf009e 0x4ec356865d0cd6 0x1be437786f5028e) (w 0xe944758a4113ea 0x30cc22584f70aa6 0x188c06b8441073e 0x1ef418781e6821b))))))))) (q (q (q (q (q (q (q (q (w 0x4e40a3813b0efa 0xec40781e393ea 0x112c260810d0f3e 0x12bc1178441073e) (w 0x2120f3c0d700ba 0x28c0c6857d06c2 0x1ffc1b785b1078a 0x31445df826300d6)) (q (w 0x51c32188d50eda 0x27d437c86ef0272 0x35c225878f11d6 0x20fc2a987e50982) (w 0x1104619862303ce 0xc740774085845e 0x9a440a8295108e 0x2efc2998291051e))) (q (q (w 0x1bbc356865d11aa 0x35c2a987fb0df2 0x1d404288b708d6 0x2161178c330896) (w 0xa542b785b70ff9 0x1304130878d0b62 0x11042258623102e 0x154c3f18075105e)) (q (w 0x214619822f104e 0x20fc2a987e4810b 0xbe44e389f083cf 0x98c30e86671a2a) (w 0x35c0f0859704c2 0x348c18d8bac860b 0x6341308815108e 0xc146658d4314f2)))) (q (q (q (w 0x154c3fd882f1a5a 0x8bc6198075116e 0x24ac3ff4305810a 0x2efc38186230c86) (w 0xf141b78ced0896 0x5cc1ad826103ae 0x71218dcd43031a 0x3406b833d0c76)) (q (w 0x784664800f0012 0x110453c80850896 0x199c68a86fe838b 0x2143118ac3102e) (w 0xc1418d826304c2 0x4920e2c1c50882 0x1b7c18dc1e10b2e 0x1f94042810d09a2))) (q (q (w 0xc1411787f50c46 0x35c2258a52821b 0x13c63686de86c3 0x19743d389f90fbe) (w 0x11ac52086f909e6 0x1f94086836106de 0x7143f180d70c46 0xc1404284410896)) (q (w 0xc6c666410d80ba 0x78c3cf41c589a2 0x35c31181e7038a 0x154c413803b101e) (w 0x30cc225810d037e 0x2141178441073e 0x1d41ef403b860a 0x2bc419840858076))))) (q (q (q (q (w 0x203a0e2c165021b 0x7143cf86f3052a 0x1d46838583118e 0x281c13085b10ade) (w 0x7162208c330076 0x1ef42608d650f3d 0x162c1088bdb1412 0x112c04281c5199a)) (q (w 0x98422085b100ea 0x21601d8c33140e 0x341c379829514a9 0x9842d8856f00ea) (w 0x30cc220803b140e 0x34b44c3828c838b 0x203406b82691a46 0x1e740b28295162e))) (q (q (w 0x984042854b038a 0x21601d8c33140e 0x341c04286230ced 0x21601d80751866) (w 0x71645885590ff5 0x2c3a0f1c9571325 0xffc2d341e78e02 0x110403a85911326)) (q (w 0x150a01dc0850076 0x2162e4898f0456 0x361c6a885571159 0x1da410384310876) (w 0x23cc30d42118b22 0x24011860103ba 0x10c421d8369000a 0x15f466b818b0b62)))) (q (q (q (w 0x8443e9865104ae 0x1d44486898e8423 0x16443428a6f0c3a 0x8be218841e8457) (w 0x1d4260857104f9 0x63434182690896 0x2714006427d82e6 0x1a0a182c4310876)) (q (w 0xd860b9818d17e2 0x8ac3e983051761 0x1194619803b0422 0x33342a88d86860b) (w 0x8d4131808e874b 0x23e218841f0b5e 0x34bc328827d0fa5 0x8d6619803b074a))) (q (q (w 0x1f3404789c50749 0x187467283050736 0x8ac32887d308f6 0x30cc01d84650422) (w 0x1e542a8879e811f 0x188c43187c284fb 0x211a182c0750e86 0x30cc13e830517a2)) (q (w 0x9f6134844b00ea 0x168c28481390a59 0x1be432e802d0a4e 0x179c14484ab08d6) (w 0x11ec260827d0d06 0x34bc328844b0bd6 0x231c1158597074a 0x7bc15882ad19ca)))))) (q (q (q (q (q (w 0x1194108808f0b32 0x231c11a8c330076 0x844115808f0b2e 0x2a2c619803b08ca) (w 0xec61984650422 0xfe41b08526811f 0x1944697808f0af6 0x1194108822b0fa6)) (q (w 0xee01d8c330896 0x23e43e855d0ff5 0x8ae44880751105 0x1ba11ac1f30a39) (w 0x1b7213ec0070016 0x17a425e8107055e 0x20dc01d8838855f 0x5343b94305908a))) (q (q (w 0x4d407b80870216 0x2a5453340878262 0xd862ef8579029b 0x2a021cdc47510e1) (w 0x10f46c343a59776 0x1bdc57e43f18866 0x24ac51e86a110e6 0x7041b7840d10ea)) (q (w 0x2efc24081a10352 0x112c46b88d5051e 0x3c402a8c9704d2 0x291406b88771942) (w 0x154078441f8896 0x107c14b88048857 0x20d43f5803b10f6 0x2abc55b86e2887b)))) (q (q (q (w 0x1aac579865b0e32 0x13046c344af8d4e 0x1344279c6170b2e 0x165c218820689eb) (w 0x134427a86011b0e 0x187227accdb152e 0x165c2d78529127e 0xd141a88d8710e6)) (q (w 0x2adc371846707ca 0x196c38c8447155e 0x1aac1bd8a43122e 0x27744bc871b0d4e) (w 0x180461e88750352 0x212443b85c90c06 0x107c49980d70896 0xf9427944678076))) (q (q (w 0x1c645578ab70dc6 0x25e4355837b0cb6 0x212443b81a913ba 0x13cc537887489e7) (w 0x20d442b814108ce 0x13d440287b3052e 0x21ec3f5881d083e 0x89421e441f8076)) (q (w 0x1be432e881d01ae 0x112c20f879508d6 0x107e1fa8508844b 0x332a21ec02f1125) (w 0x119e2e086010faa 0x234a279caeb0f85 0x1a9c63589410e86 0x20ac094828d01c6))))) (q (q (q (q (w 0x30ac69b82f9018a 0x17042e2861b0916 0x13d624d82691852 0x4e428ec2f911b9) (w 0x104c20c85090c3a 0x14ce2688cca8a63 0x30ac298885d0731 0x318c24d848b018a)) (q (w 0x30a2298c4f5182a 0x24ac316854393ce 0x33c5fb86551282 0x2aca2b8c531108e) (w 0x15c43d145f585f2 0x332c20a85088ae3 0x126c26084d102ca 0x15c629888470ae2))) (q (q (w 0x122c09487c3105e 0x126c61485c5125a 0x23d2305ca830c36 0x1e44272462d8a62) (w 0x142231dc49b02da 0x10542b8853111f2 0x126c27b8ccb11ea 0x15c41c24531905e)) (q (w 0x211a1c2c2971682 0x14c430083850c5a 0x182c20f4385905e 0xa021c2c49b070a) (w 0x19644a0867d0ada 0x2a7a075c0eb0caa 0x324a234c44b08d2 0xa6c423453199ba)))) (q (q (q (w 0x2234234889a8adb 0x176454c838510fa 0x20ba2b8c5db111a 0xa6c423860b89ea) (w 0x1e8a316c92d0ff6 0x20bc07283cf0b7e 0x226c14d8847125a 0x3963fd85710c5a)) (q (w 0x239a2b8c00701cd 0x254c38183190d5a 0xdbc4178bbf13e2 0x211c25285d910f2) (w 0x2234225892d0536 0x142b843198bb6 0x20ba18cc89b0632 0x245c23685171256))) (q (q (w 0x13c07886551282 0x226c22580710632 0x22342ec88b1117a 0x24b414d88470bb6) (w 0x24b414d88470c16 0x296423e8bbe8633 0x1bbc356846d91aa 0x20bc4cf82690df2)) (q (w 0x21f41c2889b0896 0x22c449685c30632 0xc662ed888d0bb2 0x22da1c2c44b133d) (w 0x3963fd80e50632 0x39607285c5182d 0x1f0c3d185bf10f9 0x1c457583cf0a9a))))))) (q (q (q (q (q (q (w 0x22f414d8847105e 0x1764458892d0ff6 0x39444d85db111a 0x1aac5eb86ee8633) (w 0x170c43e8c83070a 0x223422585d91162 0x226c49682690bb6 0x139c2608532870b)) (q (w 0x1e8c57587c302b2 0xe14252856d079e 0x226c18c88b7105e 0x39649687fb01ca) (w 0x20bc06b8c171135 0x39607280c50b8a 0x197423483a901e1 0x22342258a9f0e06))) (q (q (w 0x394614415990fa 0x394607888c8633 0x3960728c56870b 0x3940ac8685116d) (w 0x35c1c2846500e2 0x211c41783191136 0x1c645e87fb0536 0x246460340e593c6)) (q (w 0x11ec0388475116e 0x39607288b1073e 0x12f40acc4c91995 0xe162e48c528633) (w 0x27b21d4cc291135 0xe921e7c059029e 0x23142418351081a 0x235437b8aeb1292)))) (q (q (q (w 0x1a64350844b01ae 0x22c427a892b1136 0x22f42ec892d13ce 0x223403884f710d2) (w 0xd4625285ef16b2 0xd4443e80e50751 0x22c2072cb59111a 0x3942ec892d1376)) (q (w 0x2d64446835110fa 0x107c5ae40e580e2 0x1e443e188f913d6 0x211c27b80c5019e) (w 0x19f42a181b286a3 0x9a41a8828f0d52 0x226c24d8297102a 0x394423839f08ea))) (q (q (w 0xd4603881a90a5e 0xa3a1d2c2970065 0xe9413483a99976 0x3944238a731162) (w 0xd4443e80710352 0x1e4421b89ea881b 0x35c067889b0f86 0x21f4252840d018a)) (q (w 0xd46072884706a2 0x226c34c844b1801 0x8cc3ad892b06de 0xe942e189e7111a) (w 0x129462b840f0082 0x3944238071037e 0x2232020c351116e 0xe9445889bb120e))))) (q (q (q (q (w 0x21f407288471306 0x11b2119c0710082 0x22c469686530a1e 0x35c13489bb17aa) (w 0x226c44683a50896 0x21f4119849b0942 0x211c1a888b70082 0x106417807101ca)) (q (w 0x112c54f88e117a9 0x112c4ea869680e3 0x1be42dd89f281cb 0x8ce0bd88f1129a) (w 0x31da1a8c15d1055 0x65c59143a586ce 0xd7458c870906be 0xec0b7888c881b))) (q (q (w 0x239a236c041117e 0x235c206881513de 0x10c4fc8ad70ca6 0x12f421b846d009e) (w 0x127c06b852f06ba 0x10445f803b111a 0x341c5f7440d9136 0x22fc297836f081a)) (q (w 0x2492206c89b0082 0x142409c8b09009e 0xec446849f01ae 0x10445f852f1a0e) (w 0x10dc1e1446d8882 0x1034236835d097a 0x22fc01d888d093e 0x1e0a206c89b0082)))) (q (q (q (w 0x1f46bb443782a2 0x10401d88be88db 0x120e06b882e88fb 0x336c16a44f59406) (w 0x5443c1830f13a2 0x52c3d18153108e 0x229c27a81430f86 0x334c435447d88fa)) (q (w 0x3e227ac2611096 0x23943c1451786a6 0x150e0bb89468a67 0x186a29fc5910a7d) (w 0x100404f456d8c02 0x2f9c1dd8c368ae3 0x19c38481990172 0xd746d5842d149a))) (q (q (w 0x154c45b808f038a 0x9d45e143bb8ff6 0x143c52587090972 0x3394489460b88b2) (w 0x232a316c4ef0f86 0x1e8c0a5862d0906 0x226c66584c50972 0xf1424a836f070e)) (q (w 0x1f541dd83cb07de 0x11942f2835d085a 0x22dc2ac855d038a 0x1fec04784450aa6) (w 0xfbe58e889a8777 0x23c1dd888d08fa 0x1fec2a988b70a1e 0x119c30c43bb838a)))))) (q (q (q (q (q (w 0x5444178ccf05f2 0x110421785a3114e 0x1641ae85e5198e 0x11f444683bb0f06) (w 0x23c3fd8553116e 0x288c13b4483838a 0x6645e187c3000e 0xdbc3058459119e)) (q (w 0x30dc2c884671996 0x29342878be31afe 0x1642f287d5085a 0x11f444683bb0f06) (w 0x23c3fd8553116e 0x182466543bb838a 0xeec45384bd093e 0x17941ae87d50906))) (q (q (w 0x23c0e2847d111a 0xfbc3fd8553116e 0x23c2a988b70a1e 0x1e8a047c7fb038a) (w 0x12f44538da7098a 0x1f544178ccb01ae 0x226c23e888d0bca 0x23c61b838b070e)) (q (w 0x11342278346838b 0x2f7a1a3c47108d6 0x122c66584ad06c6 0x15b42e485cb14ca) (w 0xeee3e18b410fbe 0xd2c1f7c1491459 0x134c3cc442d80be 0x226c14b8839085a)))) (q (q (q (w 0x12ac25382331012 0x11c2216c39f08ca 0xd2c38f84678dee 0xfa418f82048907) (w 0x6a102c34b0692 0x1bac324800300f2 0x208406482050852 0x26b40a48039080e)) (q (w 0x3c4589823f0ad6 0x197434086d901ea 0xd2c2ad86f90dea 0x13dc216848300be) (w 0x2144232839f094e 0xa5c41c40039756 0x8cc40484ab0006 0x1422001c465073e))) (q (q (w 0x2c4c09c8777088e 0x223c02f800301ea 0x144c119880900f6 0x134c44d40038cba) (w 0x2fb44eb87468037 0xe61a582971132 0xd2c00186f908e1 0xc01c88388007)) (q (w 0x3d2001c2331012 0x162a01cc0ef08fe 0x2c8203cc2130806 0x2354558420586e2) (w 0x76c5da421391ae 0x110449283fb03b7 0x14bc41984a514e6 0x203a11fc36f16b2))))) (q (q (q (q (w 0x2efa11fc23f0d0a 0x112c11f83719222 0x8fe3fe8b59100e 0xa72129c25d04a5) (w 0x8fc1f4c5eb030e 0x176420c8992847f 0x100e24d8c291926 0x3352203c5c10c2d)) (q (w 0xcc30384c10806 0x1392201c23f1012 0x181c2f583dd16f2 0x100c11f88090066) (w 0x162c1318bb48853 0x36cc094895b02d2 0xfa461485d90c36 0x18ec2148cd50972))) (q (q (w 0xcc30386af0806 0x202424d85eb030e 0x76c52743e9847e 0x126c0edc3f907fe) (w 0x36c411f880907d2 0x8fe11f88090936 0xa721f4c5c50a61 0x10742f58187047e)) (q (w 0x202c3128032847f 0x17ac0c387ff047e 0x200c01089648067 0x15f42f941878b9e) (w 0x188c3138d0a847f 0x10a61fe82148807 0x29da216c57d0b55 0x201a23fc265088a)))) (q (q (q (w 0x34424245319b5e 0x16ae0688b088ad7 0x16e41478b5f0a71 0x63a29cc5bd0892) (w 0x7b440a45f3819e 0x202c01988130c42 0x204c20187fe83db 0x108440844038066)) (q (w 0x26d4588856f0b5a 0x182640281ed101a 0x14c44068bab1009 0x340430381ed07be) (w 0x14c62018a6504b6 0x165c30e8207118d 0x7b4201841d1b5e 0x20346dc893c8c17))) (q (q (w 0x126453888590b1a 0x204c403803b1012 0x100c13081ed0066 0x14c440a462d883a) (w 0x245c20e85970e52 0x1d144aa862d0e8e 0x2994342880f0bda 0x26ac3f080331026)) (q (w 0x14c630581ed0806 0x18b4298842d0c11 0x1d3446489550db6 0x29942f687470e8a) (w 0x204c342880f04c2 0x201c4d587e10066 0x107620e84030c16 0x2994108885914a9)))))))) (q (q (q (q (q (q (w 0xcc40986850806 0x26ac3f0841d03da 0x29a2019c4030c16 0x34c54841ed8876) (w 0x4fc5844403868e 0x106c644441d80b6 0x13243ef8b2a8837 0x97e12f8614885b)) (q (w 0xbe41878acf0f6d 0x12fc2678d4a8a63 0x182644984cb17ca 0x133c2d385971655) (w 0x21bc2bc8441097e 0x169e2a585511122 0x182e25f84cf1715 0x10c430e82030b59))) (q (q (w 0x12fc2678b2b0b2e 0x18b62fd857914ce 0x29d231dc4cf1655 0x19263f78bfb166e) (w 0xcc2f682cd0fad 0x1e641a58649052a 0x1da4260887f1126 0x2cac3bb8557097a)) (q (w 0x10c41fa844710de 0x1e62324c4210882 0x12aa32fc4cd1892 0x2cac2cb850914e2) (w 0x1e6426884c104c2 0x1d3c321865f18a2 0x20842a582690bda 0x315414a88930066)))) (q (q (q (w 0x197e44d86490bd6 0x1424079849f1431 0x1e643db813b019e 0x192425e84cd085a) (w 0x20845f6874f0cba 0x188c41c865f0fde 0x10b6448860b1136 0x214444a81a90069)) (q (w 0xd63a289550e9e 0x224c3b483d909c9 0x16d42dc82cf006a 0x245c5cc879908d6) (w 0x226c5f6874715e6 0x2caa01ac87f0006 0xd426884c107be 0x1fbc6a48821085a))) (q (q (w 0x20e42f588910cbe 0xd6305889b0c46 0x16f42dc8531158d 0x245c4aa81a908d6) (w 0x1d3c3a387450d5a 0x79c4498bfb0aa6 0xb543cc42cf8882 0x231c2b783310de6)) (q (w 0x350442c8033176a 0xb3c3f7829504c2 0x10b62988330859f 0x1f6c3a782b70d5a) (w 0xcc2a882690bda 0x13d414a82611126 0xc3c4ee87b68a63 0x2f4c169464985f2))))) (q (q (q (q (w 0x8f432483310542 0x1a044cd88931576 0x17c2f6874f0d5a 0x21bc29887ef0aba) (w 0x3242167c5eb059e 0x2082298c5910a1e 0x17ac66f42cf859e 0x9944fd8aba8cbf)) (q (w 0xb4c0194667847a 0x199c32f833105a7 0x2fec410874f0d02 0x197e10d88930fde) (w 0x9840f684bd1655 0x21fc2cc85970cbe 0x2fea0f6c61d059e 0x14c444989dd1782))) (q (q (w 0x1dda167c8210fde 0x21bc2238551083a 0x13d442c88930b62 0x28c42be80cf059e) (w 0xc2446388210f6e 0x7b417c830d061e 0x226c3118839006a 0x152c53d40358c16)) (q (w 0xbe4425889303db 0xc24518830f0f6e 0x231c2c08beb1122 0x2084566803304d2) (w 0xb8c533807a859f 0x22446b18a668613 0x17b43a786430d46 0x154c2fd83090066)))) (q (q (q (w 0x1fbc41087a51126 0x34ac2d44309859e 0x1d242cc87db0a96 0x20841988269056e) (w 0xc2414a82610066 0x226c16787a51126 0x223c31386211072 0x169c3044035806a)) (q (w 0x1edc06781391696 0xb3e410803502be 0x35e42058aff0a01 0x197448b89550e26) (w 0x1d3c3a387450e9a 0x22542a5850d0bda 0x2b9c44980350272 0xb3e167887f111e))) (q (q (w 0x17ec16789371121 0xd409c8b4c859f 0x22442a587df0f6e 0x17ec1d6825f0af2) (w 0x178426a84c31656 0x97e5738893059e 0x178412f832515b9 0x97e4108035059e)) (q (w 0xd2167c44103cd 0xa5401943098652 0x1fbc4a08c51052b 0x2d2c07785530caa) (w 0x33c0b287990272 0x1884447815f0f6e 0xd612f889b006a 0x2082192c0591a49)))))) (q (q (q (q (q (w 0x86c4494035806a 0x226a01ac309006a 0x189c4478623099e 0x9fa184c0351072) (w 0x169e13482c11206 0x223c18484bf1715 0x20e4311889b0c4e 0x12fc31d4309806a)) (q (w 0x17b457c8b108c13 0xb8e17180328c17 0x229a31dc00310fd 0x197e0b3815b197e) (w 0xeea333c0b91665 0x368a341c5eb15ca 0x52c4bb468581ae 0x16458446a3914e))) (q (q (w 0x1ade3c180cf0d5f 0x4e40ab81610f86 0x33c341889a8d8f 0x16458480c501ae) (w 0x2c22341c8a702a2 0x54402c807b01ae 0x1a0e45387830d06 0x147c36583cd06a9)) (q (w 0x7042dc863715c6 0x31bc2408c2d090a 0x14402f80d71582 0x32a4341405180aa) (w 0x23c3d186c71602 0x1e0a0e0c7fb105e 0x365c027887d08da 0x50c58380f31422)))) (q (q (q (w 0x231c18787c3019e 0x229c0e087a30d8e 0x70604787fb105e 0x7021aac9630615) (w 0x184a0e0c7a3099a 0x289c03d43cd8352 0x1034351451f88f6 0x103644d847510fa)) (q (w 0x4ec341cb4d0f85 0x704417808f0f86 0x127c27383188d47 0x1e0c22185088d8f) (w 0x1fec24f8b0900b2 0x21f2365c0d7011e 0x226c06b86cb1b46 0x1b2e3fd882f011e))) (q (q (w 0x22c45f68b7f0e9d 0x1b7644d882f0ff6 0x64c0cb803f0135 0x4cc05882af01ce) (w 0x22c21983d3134e 0x142423b86dd06aa 0x22dc35181090866 0x1fec417808f081a)) (q (w 0x70436581470f06 0xb7c12c83308137 0x26e04d83188163 0x26e04d86c710f9) (w 0x35c04d8da7114d 0x704417808f1136 0x125449086668137 0x106a073c8a70a3e))))) (q (q (q (q (w 0x31409a84910436 0x39c43e830f1b46 0x96622b88a70296 0x38438486670749) (w 0x306a157ca5f01be 0x51c55d8783047a 0x36945848681116e 0xa45b7805f0e9e)) (q (w 0x21f45f684bd0046 0x199c36a8a2b183e 0x31406f80e10e12 0x22c424984570bd2) (w 0x26c12c82af14be 0x20bc04787fb0d46 0x59c35b40298382 0x11ec03d88a711f2))) (q (q (w 0x14204dc139062e 0x232446a87830cbe 0x2c243a3874500b2 0x4e443480d717da) (w 0x26c44d40519162 0x2d2a028c46500a2 0x26e04780290272 0x1f0c0af80e70775)) (q (w 0x17ac04d80c5019e 0x23c01480510652 0x21f204dc7fb105e 0x103445b81c50d0a) (w 0x4e4028809b1136 0x20bc04781c10052 0xa5c45f40298ff6 0x5cc10a40298052)))) (q (q (q (w 0x26e017886e80a3 0x2232073c2711b89 0xca0e0c89b08fa 0x145c48a4259852e) (w 0x207a138c2691812 0x355a157c7ab1ad2 0xa3c2408cb5023a 0x234c06b8bad0596)) (q (w 0x1974356844b04d2 0x1bbc46a86f90c86 0x13bc157411d91d6 0xb541988acb155a) (w 0x15bc2db878d0b32 0x2d0c22285b10b5e 0x4743f18d7d0ed6 0x112c47586f90cba))) (w 0x2af862e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,7895661374394757357609),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(13,1013427574439641174),(14,515044718053547161499015979150),(18,7674566192526900969608),(19,56825601668094157741260933),(20,9298118385985264091260),(22,954875284611965077),(23,2072663),(25,1474612),(26,117660697174102),(28,15090697708023262289952),(29,123703179010133),(32,138555177050236),(40,8707709976289488240677),(46,67),(48,178283314408939000453610389508),(56,3800421139085892329494),(58,16979255381),(59,1207024624592855044),(60,138554371768461),(61,1026920227353051177),(66,1130534363857297580),(67,386594003376134730957940812399844562272285),(71,1134999473396588649),(77,139102583849032),(82,76473081517828225705246889),(83,186922681163795),(84,15384953880132746133523),(87,896314743211597958),(88,7121298995898500776081),(89,968373436358566035),(99,1787965338030366724),(102,1099002568590639251),(108,124809201172684),(110,13892944031),(114,3800421139085892550697),(115,262463237633895815541051154436),(116,2231322579063310801896093310566414),(117,1182081070101911352901770567232782479747252228),(118,129756131041456),(124,93393320049403090404974596),(125,10404391531424638009371),(134,8412584596805055152285),(136,1031442526463713481),(137,76473782561643824523026564),(142,4612077878328508735541),(144,1531393203801391157),(146,15973490865),(147,12101532542244949114885),(149,40546078795684046724134862921820987524),(162,711654512695975969),(166,76473561164708684857049252),(172,9298172442926835679356),(181,139104932954300),(182,136903627808918),(183,1031448024021803144),(184,906280312082334367367880622150),(193,10773132750418941878276),(194,93098061459255695694430212),(195,567040921078029975302104744073),(199,544992736026288150),(207,564555066070044689668406050948),(210,2150190453584585897409895756611588),(213,2072766),(216,8376892688969767052955846305038345),(217,10920936402533539455012),(224,138552828133500),(225,7674633752569565028488),(226,76170850062918518681075833),(227,8301791526421677801502),(231,89464532510089730620424200),(232,1116971880478482441),(237,1013428677173125289),(239,13208413752811003355174),(240,13893181616),(241,1135037963283595461),(242,1806001728584532012),(243,15503851713),(245,1071976571437711533),(246,36573806527519367618773023),(247,12483674284),(250,15973490847),(252,307041168638452088749129244700),(254,13134550210374361653293),(256,73753182891143742128267432),(257,12819341489),(258,99135754568063921825587208),(259,15973613741),(263,515044718680813029445344657553),(264,8301989706253074374761),(265,15237402456538739040278),(267,13208337187768912715823),(269,1892542),(270,108210298305266000844955695),(271,129757472956561),(272,1396146124410445839),(274,8301935645459588227144),(276,9187491969135172362324),(277,1139536064413335652),(278,139104932602047),(279,1071980420265459854),(281,454910296507981865),(282,107598382910851810972803117),(284,131402243891334),(285,7010555477762455625873),(287,125908041441425),(296,139103590424753),(297,12483698833),(300,16711688244),(303,1139528366421909590),(309,169328817692725),(312,3800484189479467655209),(318,109962438271113),(321,1387177408263913501),(329,139104597369025),(330,12953395252),(337,1121513418626170952),(339,32038895686789422668677150),(340,1139536613699035293),(341,7084207323526202368121),(343,35228619130526240569807807903968174133),(345,981889732597473426),(348,28320028682343657189770627135904773739536898375684),(351,6247229766788940270430939452162054),(354,1892581),(359,127008694149313),(360,307041168638452088749129302044),(361,106115557081140),(362,106115557081245),(363,4464580474287509905446),(364,103915996954781),(365,139103321096220),(366,1035913683048079393),(369,139101174472756),(371,507587455961990950708201242668),(374,16980025517),(376,139100905914525),(377,7084410015749225414812),(378,1135012671898681500),(379,391847256468676661),(386,9150598488138068787264),(388,14362288214),(389,106115691282591),(392,1950114167545806889),(397,13893181633),(402,544992182512386065),(409,80273342496835),(410,4665511347147305411161845681766534),(411,119998505593084561550655492),(412,869298092913451057),(413,16980238526),(414,108311694327940),(415,109411205955716),(416,116008275722372),(417,124804368744580),(419,12544263398417475641350),(420,107599010100150317097787465),(423,13134536697924534214661),(424,1121520015763562641),(427,30225802132270614308765700),(428,15052993570294320373764),(431,7969952822025367494789),(432,1139536612960993444),(436,954875284611965060),(437,981902929958609095),(438,1026937276964839556),(440,391859902328913975),(443,423386198627844103),(444,262474421489152474352848510994),(446,1139523968308584512),(447,886464203882927368394676707396),(448,119996218165282677155168274),(449,31133566403654604560826376),(450,1130534363857469479),(458,65289927286993155009855620),(459,963883583378350214),(460,1035941177416278150),(461,67707225059972261620408361),(462,1035945575865442438),(465,1387164214124494853),(467,153936527368209),(468,30527406325835765505114134),(469,7933032301282316247190),(470,14027448510),(471,99135754514013029111234565),(480,1261061227816607773),(484,10330568534581466963999),(486,36574064795469738422902806),(487,31434469602905265436540945),(488,1139544857821683869),(490,112709740839044),(492,15503827137),(493,113809252466820),(495,138553767764175),(496,120406322233476),(497,127007486189744),(499,15385052987366054699085),(500,9039940542793661399240),(502,129660983885322677324611613),(503,382843356084150280),(504,8302016732800453058632),(509,71637267500358471861739718),(510,116561655931021),(513,102769025321353052179472439),(515,2007278),(516,2535556246633138598867306583080968),(517,13208337187768711651407),(519,16711852233),(520,108202698242201286787850313),(522,118761685917903),(523,7637744768020833730696),(525,126457260597391),(526,4464580480333212991505),(527,123709555318944),(529,139102180999341),(530,15385052987366054633508),(532,584371778990724007074964283556),(533,153934379532293),(534,6288076873806439539080378314055730),(539,1134986279256858657),(542,139103657705574),(554,31435207625812043975131144),(560,9003029041895120978067),(561,1540287703248609299),(563,28790399044),(564,3800421139085892550678),(566,7416370328338242347144),(569,963857187447693335),(570,463918595274367017),(574,138546787311701),(575,7416460400330923974791),(577,196269604249673),(579,1035947224730230935),(596,7261357684284088551168453196193858),(599,3467936037169352932579636176921313463501062175),(600,31133049917344037193621526),(601,11363757328498919055401),(603,139103590539457),(605,8412688192242479177875),(622,15237906878391454023718),(624,138553499222172),(627,1013428677307343008),(629,31133566412661804285370376),(633,9297870650064822001717),(634,127008962519209),(636,454910296507809800),(637,108307599851528),(638,13134568225872583925796),(643,869299194304897169),(648,15436906723),(650,12544240888116390019109),(654,860217768954560534),(659,129757741613220),(662,153937466810400),(664,127008962363560),(665,693322589639669468495813730345),(666,4464607518978239905862),(668,886458767811920793275585716262),(669,108202919607636518030991401),(670,3800484190580992712745),(671,16711999678),(673,32644797613767974040477737),(674,13909313462568936349751),(687,13134563722822712729673),(688,127006478434344),(689,619028357324096065914090545309),(690,11474370266437979136041),(691,16980435137),(692,69218862422775455957721223),(693,1540282755446259743),(694,1794238),(696,7674768869354546274446),(698,1639370194458026028),(699,1639378441399271473),(706,3800421137435417001991),(709,1135037413527748780),(711,22817710099),(717,113812943798447),(719,3726571094802541387808),(720,139104932700353),(723,19647332212729983858376733),(725,4464580488029861568520),(729,1711436585125961788),(731,4612172453921891459101),(735,1121520015763562653),(745,118761685827763),(760,544992733207896100),(761,544992736026484767),(762,860234261763194911),(763,139102180974737),(764,108207678867607536974618697),(766,129756332417199),(770,1008923972664475713),(772,1139534415145844822),(773,36573991008493446672064585),(777,36574064795469738422878230),(789,1751936540138848260),(790,1139536614907363414),(791,15237379927543069720595),(792,1787965337157812228),(793,1121526064957112516),(794,1823994134176776196),(795,1842008532686258180),(796,15385071003414905397316),(797,7896161282199799799849),(798,31435797993673398306619428),(799,3514653),(800,1751958533056086060),(801,3547445),(802,1265541735216627734),(803,76170850058410522416906397),(804,767587509009588609709639131177),(806,3481873),(807,1769972931565568044),(808,1035953272043544681),(811,74961222776081747202539528),(813,3514649),(814,3547417),(817,3318043),(818,3416349),(819,9298118379386046562428),(820,8301899612812734611484),(821,3547421),(822,1008892084880941089),(824,16948995741288587545664319651470950404),(826,1099004218328096973),(827,8486529200182671515712),(830,3481897),(831,1135034114992636076),(832,3547433),(833,76168156365361811451994144),(835,1783483730447679532),(836,3219821),(837,1819512527466643500),(838,3579091736499086155798),(840,24092344328),(843,12101528030948740333609),(845,2531609),(846,4612235516959112183837),(850,1265541735216627743),(854,3547447),(855,4464580462741094055953),(856,13960339632),(857,32038895686787773401235486),(858,869298093987987519),(860,139103322087600),(864,125908041605293),(865,106115489849489),(866,62870636653085369849487496),(868,139101979672721),(870,8486470657790193090694),(871,972891882211803271),(872,80273342496875),(873,1035942826683719814),(874,968391031363379333),(876,3481929),(877,3514697),(879,981897982156013608),(880,1026900988382969956),(882,16980418756),(883,900800198816596040),(884,954843394345042004),(886,864771401797632064),(888,1387137825644027909),(891,3514709),(893,3800484190580992712726),(895,47834460512288),(896,15503728817),(900,1134987379439861884),(902,1855597951952076832),(903,71335072920924164893999236),(904,270245117116547080),(905,3514721),(906,963850593599782998),(908,3514711),(909,2287643984012358369288),(910,3481957),(913,1071983720074371111),(914,515042602433362833698198765704),(915,1099004218328064201),(919,15237433991081509568534),(920,80273342496822),(922,15052921508301967499268),(923,1035908187637710950),(925,1008886589873487968),(926,65894058146376852752597022),(927,14905446628856175190060),(928,657604719426961424),(933,3088743),(936,1026930677478531177),(937,8302007721202883371144),(938,544994935452770340),(939,3416445),(940,27649114134),(941,9187519004480523280552),(943,1117012568181407864),(945,725166955476254736),(948,1892571),(951,69521204589670402503540870),(952,864776894456184885),(959,981897982155816976),(963,9335169511116435325048),(968,120411020517526),(969,117277168147358637894205444),(980,98966516703367),(983,9335083944373252595860),(984,711649014467035166),(994,118211795820679),(995,1117002668415320073),(996,1035953266741813289),(997,13208364209366676987945),(998,130857253478605),(999,4464575992129231691817),(1000,1139536613296578748),(1001,1035937876733272169),(1002,1099005318041018569),(1004,4464580486932766097461),(1005,544992733543440434),(1006,463918596079820855),(1007,13893116063),(1012,423386197419933728),(1024,391859901724811305),(1025,8449559153044570308740),(1036,125907236135076),(1037,1139544861512794276),(1045,136904298799264),(1057,1261061226876813329),(1061,15839584432),(1062,139103590695108),(1063,139101107339422),(1065,468410098126192657),(1066,13134550211474074664996),(1067,900806791725064255),(1069,136902620266568),(1070,16711999704),(1071,9298185943824139755625),(1072,586846752337617685906125824068),(1075,1116972980930379896),(1092,981901280825409620),(1099,12101532540045925842961),(1105,1008926177124515936),(1110,1026940575633997924),(1117,2398324448454615752712),(1120,12618036868861838114889),(1121,139102516789344),(1123,12953575596),(1124,3416421),(1125,423386198426517526),(1126,3468379737510031573000),(1127,436896997308620808),(1128,1540284404713701407),(1129,169328817659957),(1130,3383639),(1131,3383607),(1132,2547993),(1133,1265545583842967574),(1134,279253417023766550),(1135,1949907),(1137,51682885238803),(1138,10330613578273650974737),(1139,1396149973036736534),(1140,11437373172956055117855),(1141,22817726549),(1142,1013428127551529110),(1143,391842307055550483),(1145,126456656355462),(1147,136903425572948),(1148,9297884160865784561694),(1149,13208364209916567396422),(1150,130856380981446),(1151,8006751685094735937600),(1152,9150310206077084893214),(1154,16980582616),(1155,16711876821),(1156,15503556767),(1157,16778797215),(1159,2548021),(1161,16779108542),(1163,3416405),(1165,1139544861513105604),(1166,229251731570724),(1167,139104597409980),(1168,972895730502197383),(1169,8486529217774857560160),(1171,270246217769025558),(1172,9335174023512558469308),(1173,169328482099236),(1175,139104060145843),(1176,8043753304170949574789),(1178,968384434159108228),(1180,4219246330294658328979492876386436),(1181,886458763938104537795170590758),(1182,8412688191693260398790),(1184,3416373),(1185,3578961114515558866966),(1186,2793781),(1188,3136315825087154921508),(1189,391846156621488160),(1191,1878047778421571637),(1192,544992736295166025),(1193,3210116313280722427957),(1194,3383655),(1196,1121515610669908022),(1197,105565935476894),(1198,1391646373409341462),(1199,279253417023799318),(1200,120411020517574),(1201,127008962420909),(1202,1031448573777617060),(1203,2150098843603716459575852614696964),(1204,136905573966025),(1205,2072814),(1206,18858287172),(1207,16980025503),(1208,139100905971886),(1209,12581147876616525348872),(1210,1396149973036736550),(1213,9335151503865624060082),(1214,15973351505),(1215,8412616123095850721344),(1216,105561505669174),(1217,16711983320),(1218,1121522216464916676),(1219,869291495843684413),(1220,7261974179330826700152283758977056),(1221,954868682508214356),(1222,1261055726500159496),(1223,16845750444),(1224,16711868629),(1225,1135037963283595468),(1226,26297162157928486757777430),(1227,130855776870576),(1228,1013428127752855750),(1230,391859900986613813),(1232,27917549576),(1233,22817710131),(1234,1531393203801333796),(1235,8301967182756440096913),(1236,153933574184968),(1239,7010605009111549714582),(1240,1261061224729329681),(1241,9003029041897000100018),(1243,1026930671908069430),(1244,9335088452920212553830),(1246,1026930671908069381),(1247,13208364209366677250121),(1248,8043708269824144621700),(1249,1387144423049437213),(1250,1949915),(1252,112713432170669),(1253,16980492493),(1254,12545173125541533229092),(1255,954875284611965063),(1256,869299194304913553),(1257,71333560125763489279221905),(1259,27985092676),(1260,7379454313394177114144),(1261,13960208573),(1262,11437445230550092947487),(1263,105563586043937),(1264,815247201609703581),(1265,3726634162791054237737),(1266,1071986467646464175),(1268,3837386685926659776553),(1269,1013428677374386335),(1270,31433842382079912250097672),(1272,391859901523484704),(1274,46734747369494),(1275,382851050450894856),(1278,186930197864530),(1279,1581233),(1280,1396151622304055327),(1281,47834460323862),(1282,16980492478),(1283,1035953269896061033),(1284,10603913239),(1285,3210062261838386896932),(1286,139103322095700),(1287,1396146124611698710),(1288,1261048030589878294),(1289,62870636653085369849487502),(1290,9298194951023394496617),(1291,1135017063770292289),(1293,130855843651729),(1294,16980418753),(1295,720663361554112654),(1296,118761685950614),(1297,15973441695),(1298,8707894651365021622478),(1299,1031442526463664276),(1300,3800358072196891148295),(1301,9002984003701568995476),(1302,46733807845384),(1303,15973589168),(1304,12953534641),(1305,8486511172590022500448),(1306,10920940906132697063462),(1307,13208364209916567248966),(1308,13909313462568936325175),(1309,139104932700348),(1311,391859901187940405),(1313,109960826789897),(1315,106115355779217),(1316,927846537203146886),(1317,1031448572972146821),(1318,1040457422299799716),(1319,1013428676904648840),(1320,1026929028479910053),(1323,123709555335328),(1325,1135023660840157249),(1326,75564874335441879278280861),(1327,123709488275606),(1328,1035937873579024425),(1329,95668787273879),(1330,1581228),(1331,139105000005820),(1332,125908041703600),(1333,15973769406),(1334,1071983718196297894),(1335,2048231),(1336,130856984846512),(1337,136904567431369),(1340,125907840344240),(1342,16778125375),(1343,8301827554674377588872),(1346,73752998423698609201070285),(1347,127008962699471),(1348,1134992872366907446),(1349,1556652),(1350,9298194926832661831741),(1351,7674633752569565028492),(1353,1134993975838171159),(1354,9261364533069014925476),(1355,11678351519),(1356,9298185943824139460677),(1357,9335169513865684303992),(1358,1787965339640979460),(1359,12618036865013211799574),(1360,815248850004713617),(1361,120410953269398),(1362,18791604246),(1364,9298190405637694103591),(1365,170428463505427),(1366,106115690315806),(1369,382840056878202911),(1370,16980123807),(1372,1261038134381240328),(1373,89464975227449398050234376),(1374,108202698242201285109932073),(1375,972895731106570441),(1377,981897982156210240),(1378,9187514494833447780552),(1380,8486488680986473775304),(1381,869298093987987615),(1382,139101174489269),(1383,1396149973036711967),(1384,8301750990182512992398),(1385,1117009819401953400),(1386,9150553421901131186296),(1387,72241804197143180798927044),(1388,139104597016749),(1389,74959230527712989739933728),(1391,869298093987979421),(1392,32038895664264827462058000),(1394,118211795820694),(1395,2072807),(1396,153934379614213),(1397,35737819324447),(1398,12953313437),(1399,7046903955029422686216),(1400,1026926830597570717),(1402,1261043631872196616),(1403,13208337187768711176199),(1405,909375),(1406,102762605831897403118108676),(1409,66527433064456),(1410,421967749342159459622661963987299036446724),(1411,18858582120),(1412,544992731664138248),(1413,3984960646211910934569),(1414,7637744768021773295756),(1415,15503851696),(1416,107598382910852910686052425),(1417,153935990300689),(1418,56826646987983072070380302455825514500),(1419,1035953266741813302),(1420,972894630655205523),(1421,972895731106168978),(1422,127008761372873),(1423,12101532530700077023273),(1426,153936527171616),(1427,1396151622304178207),(1428,8412679160296561352741),(1429,981902380337037398),(1430,10920940921525859852293),(1431,810733704968315012),(1432,28789964822),(1434,3837138962656105070600),(1436,15503769766),(1437,118211594076231),(1438,89770712068139015456874534),(1439,138551350992993),(1440,1135044558003863582),(1442,1396146124410372127),(1443,5111771402567281864138860839272596),(1444,207261633085471),(1445,66527433064470),(1446,544992733207724063),(1447,2072783),(1448,544992734415757344),(1449,139104932782281),(1450,139104597156028),(1451,16644571177),(1452,16711950549),(1453,16980418748),(1455,118211593429015),(1456,130855843766437),(1457,118211795796118),(1458,186923084324932),(1459,1139547058992291960),(1460,1117012568382709880),(1461,869283245211705367),(1462,7563957791725995540620),(1464,2040039),(1465,7563957791726800871560),(1466,15973802182),(1467,2941239),(1469,1409183),(1470,103915996831901),(1472,136903559790678),(1473,116556353404993),(1474,16778797231),(1475,16778649759),(1476,11437445232199360462895),(1477,1139530566855131222),(1478,139102583496790),(1479,2072639),(1480,125909249466541),(1481,215511728767022),(1482,7674638256168252850309),(1483,7221260807318735326679160785797124),(1484,186923755413509),(1485,62871780364728738858016904),(1486,1076486768202145926),(1487,30528955852337957107376150),(1488,8486511133003174191143),(1489,1040455768535515268),(1490,1031444175731146949),(1491,1099008066954502308),(1492,3210116305033915318294),(1493,186923755413577),(1494,1396163717401862197),(1495,37480722203628425615786021),(1496,15973613737),(1497,69521204585161854402232454),(1498,129757473218736),(1499,123709555286176),(1500,123709488177312),(1502,1022632168259496368033604354070),(1503,1540278906820018231),(1505,9224412494277075681458),(1506,423386198426705952),(1507,270245118056071190),(1508,436895897662758920),(1509,46733807845398),(1510,436895897662758934),(1511,1261048032200409105),(1512,4612068869479248314397),(1513,1556655),(1514,153936527171606),(1516,382840056878194717),(1517,1013416031648350367),(1518,20871848040),(1519,8449626711987857039533),(1520,1139528367697362984),(1521,127008761307337),(1524,1695934),(1526,206716307021865),(1527,4464580496829645897783),(1529,1139536614907257008),(1530,1860038328989499447),(1531,153933708501014),(1532,8449581680390569533588),(1533,206716307038249),(1534,9335083949869669720237),(1535,3800466176181677662239),(1537,139103590424749),(1538,626471413061271037147977580700),(1539,1040457422366949576),(1540,1387164214124494889),(1541,16979976351),(1542,1062975419295572101),(1543,136905574064341),(1544,16980582593),(1545,391858252255854614),(1548,1396149973036736543),(1550,4612077878327770497053),(1552,83021248921632),(1553,127008694149296),(1554,127008962699465),(1555,13208945174268498165830),(1556,136905574064343),(1557,118761685926023),(1559,1387177409069375541),(1560,136905573982409),(1561,66527433515093),(1562,1139547059529613432),(1563,15504023750),(1564,972895731106242695),(1565,119687567288493311217205314),(1566,1892578),(1567,207263646523428),(1568,73752555643291295095881863),(1569,11474370266987869519910),(1570,4464575966839457521686),(1571,968389382498336903),(1572,1387177408264028189),(1573,8818611126460476784800),(1574,206716306792489),(1575,138003206561927),(1576,1387177408398270493),(1578,127007553233065),(1579,136905574064329),(1580,8265123243004034785401),(1581,130857387704455),(1582,11437445230550093045801),(1583,16980418741),(1584,1556591),(1585,1121520016703504582),(1586,153933708402696),(1587,1261030437732663313),(1588,22818627669),(1589,123708883837075),(1592,1013427027972522024),(1593,102769504914180970155360265),(1594,1860038328989442086),(1596,1697904892972613687),(1597,10920940906132697063460),(1598,1035941177416278183),(1599,123709488275654),(1600,10367534088020646502422),(1601,28790415445),(1602,11363649245956488470569),(1603,11363649245956354228265),(1605,1387177408666705956),(1606,1035951067986968641),(1607,12101532530700077006889),(1609,134704671678662),(1610,13208337187768711503919),(1612,1012738319093439253098075930628),(1613,1878056573507878953),(1614,1139541561568526509),(1615,38219645829515324900525405569062936712),(1616,18858303573),(1617,1013423178742210624),(1618,15503728799),(1619,869283249305419806),(1621,1134999473195065384),(1622,1026943868732211265),(1623,124825391327875843876003871),(1624,1013427027637223620),(1625,1117016416941883512),(1627,7010605009111549714574),(1628,12886278197),(1629,1400675013006606377),(1630,139103590449316),(1632,139104865656952),(1633,15504023718),(1634,129756332417223),(1635,1099008066954502340),(1636,119860593524790),(1637,1135026966690889852),(1638,1035947774888738918),(1639,71939609054679745840807944),(1640,1949923),(1641,130307497402559),(1643,125907236135081),(1644,16778625183),(1645,1433759),(1647,16644374581),(1648,1139516270989172894),(1649,1135034114992898252),(1650,12819202207),(1651,4464575984431777882153),(1652,139102583947348),(1653,9335061420876953264224),(1655,8486529181490973843486),(1656,933471777132081942896702652424),(1657,544992731462770696),(1658,544992732268175377),(1659,869299194305134752),(1660,544992735355199517),(1661,864770299802419233),(1662,16778911943),(1663,1126026365042745478),(1665,13960085679),(1666,981897982155915292),(1667,9298194966416557285481),(1668,869299194305052705),(1670,8264704342809761030197),(1671,127008761045158),(1672,1117016416471720056),(1673,1139547060267057180),(1675,9298276031216628244600),(1676,1116971880478416927),(1677,391859901187940381),(1678,138004682899630),(1679,16980123837),(1680,139104932864215),(1683,1062963875161890992),(1684,544992735221162020),(1686,20871569493),(1688,1117016415397978232),(1689,1040457417802956932),(1690,139104663568484),(1691,1013428127752904905),(1692,1139547607807819828),(1693,382851050249568273),(1694,12581174911410442641478),(1695,1116958685131235367),(1697,125907840344228),(1698,9335065931073784709160),(1699,1535763210618421277),(1701,9335034403677772824780),(1702,124809067028678),(1703,1135032462235525292),(1705,4464580474287509782550),(1706,9298280533166384668872),(1708,6287809439765410196378456122703894),(1709,309517048717031858147919454238),(1710,1135043453593067585),(1711,123708548448365),(1712,1013428127148810399),(1714,382851050383843350),(1715,1139547060267761784),(1717,1013428127148851396),(1718,20736819208),(1719,86871553228933),(1720,1062975420436652196),(1721,127008761372879),(1722,129756332302509),(1724,102769025321361848742297632),(1726,153938137784337),(1727,15504023687),(1728,138553499181212),(1729,9150454358652784410640),(1730,3800421139084684468265),(1731,981897982156275784),(1732,972895726811005060),(1734,139102583947318),(1735,153938137702422),(1736,1139516818731450502),(1737,56825896815999337094086801),(1738,136347764326487),(1739,10330613560680525324305),(1740,11437445226701668032534),(1741,567041827846181653771925487748),(1743,69521536635568977767620768),(1744,1076479072627450006),(1746,1040450275608510671),(1750,10921017467326362361892),(1754,3579051196404717658141),(1755,1261038134314115080),(1757,72241804197143730688950471),(1759,136904567431383),(1760,1013428676367474833),(1761,7121298993149788815517),(1763,1892579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11141988cd30b61 0x312c30c431984ca 0x14a42be85c9118e 0x16451683450a4e) (w 0x1fbc18c877702a2 0x11c218cc5d90536 0xc6459443558aea 0x234c49582b702e6)) (q (w 0xadc21643198536 0x11142d8856f0c1a 0x11ac3bb85b504ca 0x196c37b875d1afa) (w 0x1a64350864311ae 0x1fbc41082690632 0x5aa157c29b055e 0x8b468f8a051896))) (q (q (w 0x8b615781c102d7 0x2392157c1a90751 0x6a43ba828f11b2 0x14fc198888504ca) (w 0x50c598431981ae 0xc3c5d687b50d56 0xa6c3f6831905f2 0x340a18cc0d704d2)) (q (w 0x1e5c3ba82d5088a 0x250432d8c491362 0x6a414786a70d56 0xcac191853f110a) (w 0x35c0b581c10632 0x21fc3f6881f04d2 0x964207829b045a 0x171c2e08562845b)))) (q (q (q (w 0xc8e3528d968633 0x12742f785c10c35 0x9a465d8c5c874b 0x28b41a980ea8753) (w 0x207c3b5815100b2 0x1740bd854f0752 0x1dec0a888dc8777 0x20a41dd440d904a)) (q (w 0x29940f8840d0752 0x16c4222848b018a 0x26441d282f9064e 0x12742f785c51306) (w 0x190c37b89a48777 0x2c2c390871f103e 0x122a206c17b09fa 0x1206147842d818a))) (q (q (w 0xfec05180430471 0x1114361809f0b5e 0x35f415b877b04ca 0x1aac4a0865b11a6) (w 0x9a40d484810d4e 0x15bc03c840d104a 0x260c4c88b530776 0xeee24e85ef0b8a)) (q (w 0x1e7c15b8adf0471 0xe3434e860d013e 0x16c41fd856f00f2 0x16d413284450b5e) (w 0x1d746be846b0efa 0x1a84321865b0dee 0x22a445b82691812 0x2d4c1dd8885104e))))) (q (q (q (q (w 0x170c3ad89831322 0xeee14d849d0bde 0x235c46982cb1609 0xd4c32a86531282) (w 0x3bc1818301089e 0x33c55989f51796 0x1e9a1fdc2690286 0x1fd43fd83fb1216)) (q (w 0x1fdc3f187ed0fe6 0x17042e1875b0776 0x2d4c4c885ef1306 0xa6c02e822d093a) (w 0x30f443a422d84b2 0xa6c3f5881d04e2 0x176c2ec886d10e6 0xcac32343bb8b86))) (q (q (w 0x21b44c8886e8657 0x8062d28200881b 0x18641d686011b0d 0x16bc517857d118e) (w 0x1032240c1250b52 0x1a8432d83ed0782 0xb543ca814b1892 0x26a2206c269056e)) (q (w 0x1eca28bcc490d36 0x145c3ca8a5d0646 0x1dcc521898f0ba2 0x99412d8a310402) (w 0x1fac13482790662 0x33c46e42018b32 0x1ecc28fc1430647 0x103410082f9061e)))) (q (q (q (w 0x21d40d484810b32 0xeec40e8873058a 0x1ad41d442018fd6 0x16442cc887505aa) (w 0xbe41d4885a8777 0x321c07c88748753 0xcc42e482b7187a 0x9a402a83a90c32)) (q (w 0x43207cc2650776 0x50c55c410d8a26 0x3e4086830f0f66 0x2bb43d940f984ca) (w 0x3e43b9410d9b2e 0x250449540f9821a 0x5ec07c810d8caa 0x21c5b886cc81f3))) (q (q (w 0x18fc43787b3061e 0x1a8406280d7019e 0x1e541668c49173e 0x9a43f5820101f2) (w 0xa6c12c822d103a 0x1a840a583ec810f 0xadc17488d30f2a 0x21b43f585131252)) (q (w 0x3e6017886f1322 0x8b4043816b10f9 0x1fb44c887ee810f 0x227c138889c8403) (w 0x22043f8885d1306 0x1de2116c29b1056 0x1ee409f804f08da 0x2bb4532852d01e2)))))) (q (q (q (q (q (w 0x229c5e88ca10f36 0x223c0b580d70896 0x8b4252849d1102 0xa6c112416b84d2) (w 0x1faa112c49b10de 0x21d443982710536 0x21c4112885d1306 0xa8c0b5c16b10da)) (q (w 0x5ac2078259010e 0x208a0b5c259010e 0x21c0b5881d1056 0x72c05381a4810f) (w 0x245c33e80eb1916 0x195432c82411282 0x28b46be8b35137a 0x1dcc521899110da))) (q (q (w 0x57c0ad886f10e2 0x2d1414787b301ae 0x4e42a781a91976 0x5ec13488771092) (w 0x14fc43a40a790e6 0x29e14d87eb014e 0xb1443a81a91689 0x33c077865311ae)) (q (w 0x145a075c2690272 0x56c3ca87731486 0x29c07587b302ae 0x1fac194881d04d2) (w 0x21ca053c0870536 0x3e4075c6551936 0x56c43887731afa 0x21f413487eb02be)))) (q (q (q (w 0x5ae043829b014e 0x21c407c80eb01dd 0x21bc13487eb1852 0x1ecc06785d7005e) (w 0x21c14d813902d6 0x27d2053c0a710fa 0x29c40e40eb8b7a 0x9c41498892814f)) (q (w 0x1d46c68be11122 0x3e62eb8b5308ca 0x2d4c07c840f19d1 0x3e419687d081f3) (w 0x1f8c08e87ec81f3 0x56c3b5416b8fde 0x27d432e8a091afa 0x474475844b0df2))) (q (q (w 0x22220d2c139062e 0xca40d281e10ada 0x896207832f14f2 0x89444086ff1045) (w 0x896539840f0272 0x259c0ab8b450f6d 0xaf40bc8799089e 0x24ac62484b308d6)) (q (w 0x250448b88d711a6 0x9a444a86550ca6 0x1ddc0ad87b6845b 0x8b40778d7d019e) (w 0x894410887f111e 0x17bc24e81c102d6 0x4e418b840f14e6 0x29c07c805d0bb2))))) (q (q (q (q (w 0xca45354225810e 0x9c44498c3d0b22 0x8b6410889110fe 0x1dd2120c53f1109) (w 0x5940b0888111ca 0x194c34c8c490f2e 0x6a412042c584d2 0x235c5d6828f05f2)) (q (w 0x9a406b86ff058a 0x3e40e0822d0272 0x9060438225014e 0x112c0d28b6b13e9) (w 0x7041168241103e 0x21c05380f90272 0xca41d241a5844a 0x21c05381a5044b))) (q (q (w 0x89418b816a834b 0x29c07c81a50ff6 0x16f448e4087810e 0x3e607789f50caa) (w 0xa6c053840f010d 0x9a4157408784b2 0x5ae1c483c2814f 0x7bc463898f0569)) (q (w 0x8961ff858a834b 0x22116c3ff0b59 0x96c4e4424189a2 0x1e6401d8796855f) (w 0x2cac01d8888858b 0xe2624c8d8885d3 0x22121d2c4990915 0x12421d4c8930076)))) (q (q (q (w 0xbc12f43bb86d6 0xfb6017888e84bf 0x16c2025c04b0269 0x1184007413587e6) (w 0x103602088a687ff 0x1186277890b0f55 0xca236c6430505 0x50c508407b80f6)) (q (w 0x902240c87d0f86 0x8cc3d942418982 0x189447f45178f76 0x131c26d88888a7f) (w 0x26e04d887c8ac7 0x4722bac9fd0785 0x1d423e811d8c4a 0x170e14c80328b4b))) (q (q (w 0x21a233c4670d41 0x2e414445c7873e 0x190c624464784ea 0x1a164ef8a028cbf) (w 0x2eb41478d5b04fd 0x9a406b86ab0d42 0x25ec15881aa84ff 0x39c148469d8bae)) (q (w 0x1872073c05d051a 0xd2c3f6459d8b3a 0xc4c09946a38fd6 0xb646c941338112) (w 0x2d407f813313c2 0x45403e89e081ff 0x31ac19f41158266 0x10ac07342418482))))))) (q (q (q (q (q (q (w 0xc4e06b847281cf 0x1e62215c0090681 0x2242239c839058e 0x33c57a463b8c76) (w 0x20dc03a88388d4b 0x164e2c98a0c8d6b 0x1ade41d849b1071 0x1202363c1410e35)) (q (w 0x18943fd46cb819e 0x10ae006842a8dbb 0x125c04d43ff87fe 0x125c437409b8946) (w 0xbfc55946e38946 0x21b424e887e8dd7 0x13545c546e38dc6 0x1a6c1d146f38986))) (q (q (w 0x3c234dc05701ea 0x1e6a382c6ab0cb6 0x23645ea470799d6 0x259c54e870b851e) (w 0x1c7e134805d0d0e 0x1c863f689530fdd 0x1c7a394c0871069 0xc04181844f02ea)) (q (w 0x50c55989f501f2 0xa6c3f6471f819e 0x18bc08f80fa8e87 0x5e4000833708a6) (w 0x1a1c34586631416 0xa3c0d18bad11aa 0x613480d711ae 0x249a07dcd6d1891)))) (q (q (q (w 0x1ed408fc2cd0276 0x12cc00041a38f2e 0x20da000c2691892 0xbe417b43378e86) (w 0x1042e082c30c36 0x20dc25289050bde 0xa640198b5910da 0xf7c6514453810e)) (q (w 0x20d43c7862f94e6 0x11f42258bd1147e 0x9a4043845300ea 0x24e2229c2990066) (w 0x244003806b04c6 0x4a4071816912b6 0x186c615848b1946 0x17141ef81db0b32))) (q (q (w 0x11045dc8bb10b82 0x20d435b8c291b7e 0x198e04384f71072 0x11bc3c8834515ad) (w 0x18344ad85b50252 0x8f45da856f044a 0x76c17c832109ca 0x20ac30d86170272)) (q (w 0xb0c3038b5916e2 0x110453982990066 0x11be25285ef0b82 0x76c260800d0481) (w 0x11041ef846f127a 0x181c5ac84a514e6 0x21bc24d8d5488df 0x1bdc35d875d08de))))) (q (q (q (q (w 0x234c35089410c86 0x21c30386630586 0x11be14c803308a6 0x241461484a510dd) (w 0x257446947438bae 0x186c24582f9018a 0x1b8c61485c10b8a 0x198c23782c310fe)) (q (w 0x9a422987430082 0x114e14c803316b2 0x1c0358263033d 0x38c479816912b6) (w 0x122c30d82410252 0x17046498bb9071a 0x1467f419f8b8a 0x2b5c49e81db06da))) (q (q (w 0x17040cf84411762 0x29cc48285ef07be 0x2dc4229881d12b2 0x21c14c8b5909ee) (w 0x324c67e83e8833f 0x37c24541db8b82 0x197c3c4424188be 0xb8617080328533)) (q (w 0x1e9c37c8aed0531 0x1fdc3f383fb1756 0x4d44c2429984d2 0x299436f8a310afa) (w 0xc3c2b685c90c06 0x1a2a09ac90b0fbe 0xc0422786350596 0x249c5e580190606)))) (q (q (q (w 0x3e446e89f51452 0x4d43d380cf0286 0x1fdc3f382990fe6 0x9a40438b710fea) (w 0x11ec10082970066 0x76e0ed8c28826b 0x1f8a100cb710936 0x1fc460887fb026a)) (q (w 0x4d6043839f0402 0xd3435086410f25 0x11a464181ad0d46 0x11f415e82cb132a) (w 0x1fb45f087210896 0x35c134839f0fee 0x1e9a14cc7ef06ea 0x29921f4c8d115da))) (q (q (w 0xbe428382e585ca 0x210c3b38259175a 0xfa438186ad0cba 0x21c5b887f506ea) (w 0xfa63f887ef01ae 0xbe40d5827f0ff5 0x232c46e865b09de 0x52c14b80330a5a)) (q (w 0x1fdc3f883e90f12 0x2dc43fa8375062e 0xa5e3f780d7010e 0x2dc43fa8b590531) (w 0x1f8c12c8297010e 0x295c36f4135826a 0xc5c0e384bd0992 0xa662258d3a852f)))))) (q (q (q (q (q (w 0x61631a86730309 0xd4e1a981810c79 0x32aa1f4c567140d 0x114e09a87f9156a) (w 0x114c3d3813d1691 0x1fec60183e888a7 0x299422985ed0c42 0x1b7a1f4c1350ff2)) (q (w 0x32ac26d84c7169e 0xfa409a87f90f12 0x17042e5847887d3 0xfa61f487e288a7) (w 0x31c2237c0d10839 0x1fbc23787a70fbe 0x4d43fc87f10926 0x86a23cc3e90ece))) (q (q (w 0x1d4466185310462 0x111c0f3452d8fa6 0x1fc429687eb08f2 0x79e09a87f907d2) (w 0x1fd41ba8a390fc5 0x1fbc29685ed03ce 0x1fc409a87f90926 0x14220f3c7eb07d2)) (q (w 0xfa43f8844702ce 0x159e067841c88f3 0xa5c3b487e30fa6 0x1fc40f384790ece) (w 0x4d43fc87eb07d2 0x1fbc296846e8c7b 0x79c23c8767052e 0x1fe43f583e90fe2)))) (q (q (q (w 0x16440f5446f826a 0x31412d841d0fa6 0x297c22b848914ca 0x11e43b3863d08de) (w 0x4d43fc81e7052e 0x79e3f583e90fe2 0x1fac02d813f1605 0x4d43fc8a650422)) (q (w 0xa5e1f487f103ce 0x2b3a058c0b10541 0x2c420ec2f91346 0x1d3c3a386ad122e) (w 0x1d9c0b387e30bda 0x1fb45328211052e 0x1fc40f381350ff2 0xb7c15040b187d2))) (q (q (w 0x96c05887a717b6 0xfa43f8813514ca 0x79e01d87ec8163 0x1fba14bc49f0a11) (w 0xa5c3f6803b1772 0x1b0450342978882 0x11041678b4d14ca 0xc5c0e381390fc6)) (q (w 0x4d43fc80b1052e 0x2fa2058c3e90fe2 0x145414041c78652 0x1d3c32185bb0b72) (w 0x1ba14bc747122e 0x1b4a037c0a1172a 0x1f450980990086 0x79c3fc40998836))))) (q (q (q (q (w 0xca0f3c4a5093e 0x177414e40bd817a 0x126c150c1350bde 0x1fd41ba837087d3) (w 0x1fbc3f6844b16e2 0x79c25087eb0fc6 0x79e1f487ef0542 0xa8625f8b4f1a89)) (q (w 0x188c058c0b10fc9 0xdc415087fa86e3 0x2c20f3c1e70ff2 0x2c60f387f10c4e) (w 0xa862cc89e50c31 0x1fe451d83f513b5 0xa721b8c1ab0162 0x25ac0d5823712e2))) (q (q (w 0xa7605887f9026a 0x2b64288869d03dd 0x2b1411b829d1252 0x2dc436f81ab12d6) (w 0x1fe45a98b4f0bae 0xdc401787ef0162 0x1fe409a87e50dba 0x2c60f387f10162)) (q (w 0xca09ac3dd1591 0x170454a41e784ea 0x9d62f28a84846f 0xca14ec2eb0065) (w 0x9e413b41918322 0xb7e16f803284ef 0x302144c2890065 0x2ec01940c184f2)))) (q (q (q (w 0x2d605a80328177 0xca05cc0b90065 0xa1c01940bf817e 0xbae2ee8032850f) (w 0xca1b8c5e30065 0x179c01943e98bd2 0x9ce139803288df 0xca0c6c18d0065)) (q (w 0x65c01941938326 0xa7e13c829e832f 0x6720ccc2790331 0x9e417a419d84f2) (w 0xa16142803285eb 0xca177c2ef0065 0x25c401942d985b2 0x2ce059803288f3))) (q (q (w 0xca176c2ed0065 0x12ec019451592de 0xd7e1af80328977 0xca296cb7d0065) (w 0x9e440145dd959a 0x179e36a80328bc7 0xca2f4caa10065 0x2784019463d99c2)) (q (w 0x198e52580328cbf 0xbca339cc5f0065 0x9e459742f384f2 0x1a8e58c80328d3b) (w 0xca095c2790255 0x2e4401946d597be 0x1b7e13c8c408dbb 0xca371c2790f51)))))))) (q (q (q (q (q (q (q (w 0x9e40c3472197fa 0x191e3238032830f 0x366a333c6670065 0xa4019427984f2) (w 0x1d0e4b180328053 0xca07fc0ff0065 0x544e64033822a 0xc2444c4015802e)) (q (w 0x45647b888a802f 0xa223a4c12d1491 0xacc04f820b03ce 0x22c56883270616) (w 0x6cc043420b934e 0x15e42e486328567 0x19f4159475b94ce 0x168459542b38d3e))) (q (q (w 0x2084324833b0ada 0x2dc4449829b0fde 0x32ec50e88908677 0x208412c82690676) (w 0x1fba19dc29b0fde 0x2dc4449829b0566 0xfcc29342b39042 0x15ec11e83f38b62)) (q (w 0x155402f8b2b039a 0x2ca42b6808717d2 0x25d417c82b302e6 0x1a6434f88d70cfa) (w 0x1fbc41081a904b2 0xace5b888930536 0x1e621f9c57b07e5 0x226c1598c4915da)))) (q (q (q (w 0xc4c12c82690676 0x9a438542b39042 0x224c41082b30352 0x1fbc043825916e2) (w 0x1c1414742b38536 0x34004873c8677 0x45403a88928b43 0x180c13985d48c93)) (q (w 0x83e10782d28e0b 0xb62385cb2510f5 0x2afa019c0330266 0x3572099c457092a) (w 0x4cc00742d9805e 0x34da39ec4c9097a 0xcfc4cc476788ae 0x1cf43b3800d0012))) (q (q (w 0x1cf622b84bd0992 0x255414585bb1579 0x1d9e3a787450d5a 0x237a3bdc2eb1851) (w 0x123c245836f184e 0x7dc11a47898932 0x33c053825883ef 0x284211acb71110a)) (q (w 0x9a40a1828f11b2 0x36fc12c8881019e 0x1fb40d482351106 0x2dc444280870536) (w 0x17340168288846b 0x299c3e8836107f2 0x11f23c5c46f05c6 0x12f4561447d80ea))))) (q (q (q (q (w 0x6a43b347938992 0xbe4630853a8ecf 0x14ee3a2876712aa 0x184c3b3ca7d0521) (w 0x123c4cc80c50b96 0x1d3c35681a90932 0x11aa3d2c5530bda 0x1e941b78abd0b72)) (q (w 0x1d1c3a2891712aa 0x154c39e88370bda 0xb1616287a08f4b 0x4864a089170241) (w 0x46608c811b0519 0x11aa08dc175039d 0x190c37b875d0b66 0xacc41c41758d42))) (q (q (w 0xb0c00d8798839f 0xacc44c401b8582 0x16ce38e88548567 0x80e50282030b51) (w 0x88e111822705ad 0x20e4113c3090565 0x1e34166882e8567 0x1e9e1fa84e28ebb)) (q (w 0x138c06c85791449 0x1ea62d1861681b3 0x1b43d481d91ae1 0x116425c8bf9003e) (w 0x1104222842f01b2 0xd741e383c307ea 0x2fe40578bc28fa3 0x138c057c4590972)))) (q (q (q (w 0x36041ce8a4d0faa 0x179423d802f0fa7 0x3623ebc4f70fa2 0x44608884d50986) (w 0xabc01582610331 0x30323f0cd4314f2 0x1e44532869d0afa 0x44459f87e109c6)) (q (w 0xc2427b835d144e 0x132c1f647d78fae 0x1f442f287d28fc3 0x27023e9c7d70fc2) (w 0x143c5268be30042 0x1f862208bb08faf 0x25e28480970b5d 0x110456b87e100da))) (q (q (w 0x12f426487d706ba 0x1f5e3e887d302de 0x1a400f818717f1 0x5bc3eb818786ba) (w 0x1a7451047d38fa6 0x1f5e3e98a27030e 0x1f8651380ab1441 0x168e29385a31389)) (q (w 0x1e9c3f083e10056 0x1cf408887d70796 0x4461ae87d3144e 0xac49885a30795) (w 0xae513835d003e 0x289c015869d0915 0x1f541ce402b88ae 0x75c53845a387a6)))))) (q (q (q (q (q (w 0x360420c8b610332 0x2ecc1ce83b9030e 0x75e01587d106ba 0xe1c65980af01b1) (w 0x17943e885a303ae 0x2264017802b0222 0x1b2057c02b0222 0x360420c80971762)) (q (w 0x2ecc1ce83b9030e 0xd740578a4d197a 0xae207802b0fa2 0x194393816f09c5) (w 0x2fe43d782790b9e 0xac00286e30dbe 0x15a2015c35d0bca 0x10ac2f18341085e))) (q (q (w 0x5aa057c35d08b6 0x1b2088c00d085e 0xf0c4b2844503b2 0x2dc19f8343078e) (w 0x131408880af17f2 0x2be1ae802b09ae 0x131405781871261 0xf6a015c35d0056)) (q (w 0x173c21581110cc6 0x2f426b8bf9098a 0x2be1ae802b0d46 0xf6c1e1844101b1) (w 0xac351833f07aa 0x1b3a057c0af06ba 0xd7a05bc1110872 0x2ba06cc6630b9e)))) (q (q (q (w 0xac06c835d016e 0x2de310882e815f 0xac5fc82870a4d 0x1ea4057845906ba) (w 0x3641f086cf0972 0x2bc1ae802b0d46 0x282418988208057 0x1fc45198cf4815f)) (q (w 0x2cfa06cc79b0ef2 0x15b2014c6210052 0x1642d58ce7155a 0x332c3c1808f116e) (w 0x2c43108b3f0052 0x18843c1408f8612 0x10bc24a808f02a2 0x23e01584450872))) (q (q (w 0x23c088c02f0611 0xedc61b802b092a 0x2994423408f8056 0x335c1848627005e) (w 0x1254310835d011e 0x1164215408f8056 0x13143cd416b88b6 0x188c532883a82df)) (q (w 0xfb4453835d19ae 0x127c0478187892a 0x131406c41d78056 0x111445183b7186e) (w 0x127c21c842f011e 0x20ea047c1d70056 0x165c31181e1024a 0x12541f688a701b3))))) (q (q (q (q (w 0x29e20ebc02b093e 0x127c0c3427984c2 0x339c41141878056 0xf141c38287913e) (w 0xd742be81990042 0x223c0c387f1011e 0xd7e015849f092a 0xd740108cc50789)) (q (w 0x846ba81988043 0x188c41d808f06be 0x12541f688a7030e 0x1d3a010c02b093e) (w 0x135c5fd879b08da 0x229c2f287d5113e 0x61c3f8849507da 0x5ba047c02b093e))) (q (q (w 0x2fec3a786430506 0x229c0c387f1113e 0x23c451849507da 0x84015849f02e6) (w 0x8404788a30ed2 0x86015849f02e6 0x223c0108a4d050d 0x127c0c387f1092a)) (q (w 0x1c9c45140218056 0x1d9a047c5c90c02 0x6a43a786130d5a 0x1fc444f8a3317f6) (w 0x79c2ea416f81ae 0x30dc331816b067e 0x5bc28787d51afe 0x179441181d7011e)))) (q (q (q (w 0xac24f8495111e 0x149a010c021030e 0x22da047c57d0326 0x188401481c519ce) (w 0xa6010802f0162 0xc220b5c35d0dc9 0xa601584950052 0x5be01584950611)) (q (w 0x335c0108a65167d 0xa40b7802f06ba 0xd740478a648053 0xa40b580b682df) (w 0x5bc29f40218042 0x127c4528465073e 0xa601584a30042 0x6840d48cc31169))) (q (q (w 0x5be2fe8478816f 0x8444c80291b29 0xa601584950946 0x21120c3c02f1131) (w 0x149c2be862514ca 0x22fc24f88a506ba 0xac251802102d6 0x52c166894a838b)) (q (w 0x13143d0882d03af 0x7443884287917e 0x9e453c87f904ca 0x1e84271814b059a) (w 0x1d7a0e8c8bf114a 0xa1c0e884d70636 0x125444c849f114a 0x128c010816b0052))))))) (q (q (q (q (q (q (w 0x14fc0e281730056 0x11941cf816b117e 0x128c010849f114a 0x2242b840218056) (w 0x56c169820f049e 0x22c00f80248053 0xa740c88288803f 0xae0c98288804b)) (q (w 0x2dc41ee849b1591 0x25d401b88e682d7 0xdac2cb88fc806f 0x302c1e88b7a8323) (w 0x26cc26783fe838b 0x164442785110e0a 0x25ac28a83710c7a 0x17c40e41d1969e))) (q (q (w 0x83e09d8b03169a 0xdc42c381930299 0x100a0a6c2e30616 0x26dc45588ad080a) (w 0x274426784bf029a 0xb8c1a5839f068a 0x9440a68330849f 0x51c3b9414d85c6)) (q (w 0x246c4425193b2 0x2d3c267800f001a 0x30d213cc499097e 0xd2143c5c70996) (w 0x97c143403580ea 0x1c6b7425f84f2 0x89e017822684f3 0x2c2143c47510d9)))) (q (q (q (w 0xd76119831b8536 0x361a1afc34b13ad 0x337c13086b9097e 0x2d3c03a886f1a42) (w 0xdae12f84cb10da 0x97c05284bf1159 0x98435c8557169e 0x26e41b5855d0162)) (q (w 0x15445a782610d72 0x132c1b5855d0162 0x1d7c5b88ccc814b 0x22ba1dcc4bf070f) (w 0xee21e1cd351852 0xee60588555099e 0xdac0528d670536 0x2d3c6b340a5969e))) (q (q (w 0x22241ae88ac86d7 0x36fc26584cf169e 0x89c1b58087097e 0xdae25f8888844f) (w 0xf1643b855f1155 0xd141a583610dc1 0x361c004800f001a 0xadc0b984bf08e2)) (q (w 0x2d3c12f88d31256 0x1d1c48b874f0c86 0xdac11380a50bda 0x2962658b4f099e) (w 0x1574113c2950161 0x2c21b5c86d06c3 0x2c1c14a886d17aa 0x29412c888b06d6))))) (q (q (q (q (w 0x65c1b443c784be 0x17b20a6c78b029a 0x327418543d186d6 0x8f444283310b26) (w 0x2c41b58c7b0366 0xf443a78681052a 0x2224218825f10da 0x12fc171815f099e)) (q (w 0x222c1e380cf0f6a 0x108a1ffc0a504b2 0x732211c30b064e 0x33dc11e82a512ce) (w 0x5f40bb84230662 0x10c40a6888307fe 0x3241b5888700ba 0x2c402f84bf1112))) (q (q (w 0xf443a78681052a 0x1ed40af82e3099e 0x222c43683c7019e 0x53612f80a504b2) (w 0x287c0978307020d 0x532097c9a70416 0x13e443d414d8996 0x38c1ca4177915e)) (q (w 0x5f60068009001e 0x1222152cda10b5d 0xcbc089860f1a4e 0xdc41718289052a) (w 0xa921b5c1e708be 0xdac05582a5865e 0x5f452b8431014a 0x2ae12f84bf099e)))) (q (q (q (w 0x174c14482950225 0x30c1ed8c4f0726 0x2941b882e30156 0x5f4269814d08ca) (w 0x2ae12f84bf099e 0x295c05582790549 0x12fc12f817d0862 0x157467940ab899e)) (q (w 0x34146c3877f1486 0x295c22380b11ace 0x2ac0af89eb052a 0x12fc12f80a504b2) (w 0xa52055c4cf09a6 0x51c6894113814a 0x96443d805f02ee 0x12dc6b3417d8162))) (q (q (w 0x44c12c878102fa 0x5f612f80a5029a 0xf0c45a8a870771 0x21ec05885550ab6) (w 0x7404681ee852b 0x10a4390401d87a6 0x17fc523801d0326 0xdc417186150b92)) (q (w 0xc2c5ec87c0803b 0x7c082408d85f2 0x7e1ee80ad0186 0x4ec3e08ad50415) (w 0xa240b98197166a 0x291c13982b5003e 0x161c0468331047a 0x134c3d0801d0c1e)))))) (q (q (q (q (q (w 0x119417183dd0866 0x2c443d805f029a 0x44c14a817d02ce 0x97c052837104b2) (w 0x7605282591ace 0x3c404580c5025d 0x1be409d865d0f82 0x140c6b384710f42)) (q (w 0xd2c0bb84d3097e 0x5f40b3801d115e 0xdc4171887b00be 0x97c0a680a504b2) (w 0x7608980b10156 0x9f401f810715a1 0x22c52380a100de 0x1974201401f860e))) (q (q (w 0x17b43a389170e9e 0x1bc128879480df 0x140c28284bf003e 0xf1426984050156) (w 0x1d442f687471192 0x97c0a6801d0226 0xa2c0d38346803f 0x1be202846b0b7a)) (q (w 0x1bc3d9820f0f29 0x134c05882f9003e 0xf1448b874f0d5a 0x1d442f687471192) (w 0x97c0a6801d0226 0x11c200fc4b70356 0x197448b877f049e 0x1d3c3a381470b42)))) (q (q (q (w 0x15742f68b03041e 0x7c6c38d0500be 0x29426984cf097e 0x7408980b104be) (w 0x96461a401d829a 0x534232801d006a 0xbc00b401d814a 0x132c35a401f8b86)) (q (w 0x11c46a38798806b 0xbc43f834b09a6 0x7401a84cb0456 0x192200fc01f04d2) (w 0x30d431d8b7108ea 0xd600f80b10996 0x18dc39a406f8222 0x2ae18088e8811b))) (q (q (w 0xd2c2a685b30de9 0x153458840ad9756 0x324069862a8187 0x44e68d879a8223) (w 0x208c40f803b1041 0x6fc18b8cb8825f 0x1824218816e829b 0x5be2eb85791036)) (q (w 0x5bc01a8c5710dd 0x5be2f585d7029a 0x11042fb8a51149d 0x21bc3bb84a517e6) (w 0x6cc11e8243009e 0x2dc444981c90396 0x19e20bbc173037e 0x5bc0bb893d09ba))))) (q (q (q (q (w 0x14340d4801d1072 0x2dc444988910a9e 0xd44378441094a 0xd631684cb0bd6) (w 0x196c1d3821f0eed 0x170c00d88d30d42 0x2c40cf801f0af2 0x208400e8839006a)) (q (w 0x7e02a87108037 0x1ea01ac1bf1971 0x53400d888f0ce6 0x5be142892880ab) (w 0x1e620bbc5c30161 0x2c42e182c1171a 0x754534417d80aa 0x65e1fc83f5197a))) (q (q (w 0x43c238801306ad 0xe7c31f86f701ea 0x1a8432a80d30192 0x234c0908943094e) (w 0x223c0a985c30bde 0x2caa0cfc51310fe 0x67c3cc82a9098e 0x208400d85d7032e)) (q (w 0x5f437980550162 0x195437b8d78832f 0x170c46981210d42 0x136c2638b2b080a) (w 0x2c44108153112a 0x223c379887f00aa 0x65c448817d0036 0x1cc39f8320833f)))) (q (q (q (w 0x2e6431a80610126 0x18fc37b80f5021e 0x195406980c9073e 0x250c25386a10d76) (w 0x170c48288d30242 0x214444a819f0f32 0x154058882102a6 0x22440be801b111e)) (q (w 0x73c379887f032e 0x234c1a284668037 0x186090874680ab 0x2d52039c01b002d) (w 0x2c20bec37105c6 0x634058419784c2 0x67e5bb8abc831b 0x70c2f486c50cbd))) (q (q (w 0x70e1b086e6834f 0x320e4c6210e75 0x265a0e5c4d50986 0x30dc2c88c070e02) (w 0x83e6e38d728417 0x212c62a83f71146 0x87e2c889c50e02 0x17242488a630a91)) (q (w 0x86c53788df061a 0x228a115c5910722 0x271410f822b07b2 0xe14148421f8b22) (w 0x31e4356836f14de 0x16442ab85ed0e9e 0x36c17c8b71114a 0x87c447830f0f72))))))))) (q (q (q (q (q (q (q (q (w 0x1da4451421f9046 0x21c41ec870107c6 0x13d4298421f843e 0x87e186821f113a) (w 0x28bc58783ad1145 0x87c30c86010e02 0x36c397421f8b22 0x2c741c58d4c81b7)) (q (w 0xa042dd81fc8457 0x8520fec1f905a2 0x231c198424f84b6 0x97e46f849084a3) (w 0x1ee2001c00310dd 0x19b2130c1530282 0xec3ba427d82a6 0xfc2142c7770f02))) (q (q (w 0x54c3bc428b8886 0xa960a087c0852b 0x3062154c1490f41 0x13343c642b597ba) (w 0x131c66442d199f2 0x13642b1430789b6 0x1ec0bd85f0865f 0x7439843578ab2)) (q (w 0x1b842cf80b086d7 0x1d6c12c829b04ce 0xd0c0438d1f0baa 0x52c2fd8341067a) (w 0xa6e384836b0e76 0x1b842a58b4d0e61 0x2ad43d88d1f16b6 0x440a5829b10ce)))) (q (q (q (w 0x178414984d90e6e 0xa4e384836b0e76 0x1c2214dc62710cd 0x264414d4385805e) (w 0xa4c37684cb0e76 0xa4e1c287150e12 0x2ad43d885f30e61 0x266439d86270dda)) (q (w 0x1b842a5833f0682 0x2c7439b833d109a 0x361c5a988670686 0xf6c1ea83e11a96) (w 0x123214dc2930e12 0x189c3768ab501c6 0xf846a58341067e 0x12b41ed83d50e12))) (q (q (w 0x13dc14d839f0526 0x213437043858bd6 0xe2e19e83430aae 0x2d2c0a484d30021) (w 0xd0419f8491018a 0xf6c1ea83e11a96 0x1bb414d838b0526 0x1c241c2873b06d6)) (q (w 0x54c1a58bca86d7 0xe2c06284908717 0xd0419f8c290e76 0x352c1b5875f0bae) (w 0xf6c1ea870907c2 0xe4e14986e90536 0x1b841c9835d0dd9 0xa6c1b5875f109a))))) (q (q (q (q (w 0xa4c374833d0686 0xf6c1ea870907c2 0x1ec631873a8537 0xd0419f85c30162) (w 0xf5438483e11a96 0xa4c374847d07b6 0x1143a4435d8536 0xe4e017801a86d7)) (q (w 0xa521cac3e90c8d 0x2dc45624295829e 0xee60ad847e875b 0xa213ac3d304e9) (w 0x152c0b8402985c2 0xc660ab831882e3 0x25a019c1550065 0x9540584097888e))) (q (q (w 0x95e12b80b084ab 0x2c20c4c1890161 0x98c058424b8496 0x93612680b084c7) (w 0x2c20e9c1d30161 0x194058406b80d6 0x6d60da80b080cb 0x2c20dbc1b70161)) (q (w 0x1a4058418b8316 0x7560ea80b080d3 0x2c20ecc1d90161 0x6fc0dd40b183ba) (w 0x6e60df81b88377 0x6620cdc1bf0335 0x6fc0ce4199837e 0x1b60df806c833b)))) (q (q (q (w 0x219a0dfc1bf19bd 0x7420eec35d070a 0xa6c0ee873b003a 0xf541ed83e11a96) (w 0x246c39882930e12 0xa6c1b8833d0686 0x77631081d18e12 0x188c0e842939146)) (q (w 0x2b821aec8670537 0x159c5008b4504de 0xe162f6874f0d5a 0x30bc46982a705ad) (w 0x7cc10e852908de 0x6a40d98abb02e6 0x17c19e83430da2 0x1d3c32186810d5a))) (q (q (w 0x7442f6874512aa 0x35ac62c42a78e62 0x34cc39b82a70dce 0xf841ea833f067a) (w 0x14a2153c1d107b6 0xc621e1c46f031a 0x14a4293857d0616 0xb0c0b980110dda)) (q (w 0x1f6c2f882b7059a 0xa9c1e1873104d2 0x1ec40e8833d0686 0x154461b8736854f) (w 0xcf439d8d6b0dce 0x189437643c5867e 0xa9c31083c4878f 0x12744c142a783a2)))))) (q (q (q (q (q (w 0x74418d83c6878b 0xf846df88a307a3 0xa9c43383d507b6 0x66412c83c687a7) (w 0x14a4451820d07a6 0x219c2ec8dbf0c66 0x74419e8343054e 0xa9e1ed83e107aa)) (q (w 0x6621e9c0e30921 0x18cc2948199841a 0xcfc1e943dd8bb2 0xa9e15381170682) (w 0x66629481990a45 0xa4a1a0c18b1031 0xf541ed83e11ad6 0xa4e19e833f0dce))) (q (q (w 0x6e21e9c1dd0e75 0xa9c38a41b98462 0xf6e138873087ab 0xf6c1f0c2a70dc1) (w 0x8cc58e86e687b7 0xf841ed87370686 0x1b842ab829287b7 0xfde15385ed07e3)) (q (w 0x11c21ffc3431745 0x1d1c48b8c3f0a32 0x146c1a582928807 0x1d1c14b88c90806) (w 0xa9c37083f107ee 0x1cec24d8d88852f 0xa5c43383db07a2 0xa5c4c886e8852f)))) (q (q (q (w 0xa9c0ee8866854f 0xd76153835c83bb 0x29bc266869d08a5 0x124c22b833d0916) (w 0x77439d82970dd2 0x115c19a8c7e87a3 0x1bb41e884930e7a 0x1ba40ee873b06ba)) (q (w 0xa2c3a041dd852e 0x4e40a385510a12 0x1cc4134894b0fb6 0x12f44338a6f0e6e) (w 0x442298907059a 0xcf40e884cd0182 0x1b82060c1dd0e2a 0x15442ab87370416))) (q (q (w 0xa2e0ee86e70bda 0x1d3c3218c510e61 0x4431186ed0516 0x127c2508867099a) (w 0xf4c060c1d10182 0xa5e23a87308517 0x2dc404387370636 0x1c54376828b10ce)) (q (w 0x1cec0e8862503ba 0xd4437340c18182 0x1ec40a783750e82 0x1cdc575894b12a6) (w 0xb0c0ee871516e2 0x30437486250e76 0xc6c376873103a2 0xcd601d81c88517))))) (q (q (q (q (w 0x1ba40ee871503a2 0x2b5c04b43518182 0x1d0422084a50796 0x1bb431288530e76) (w 0x5ec2a786e7010e 0x1cdc1ee86e10466 0xd444338b710516 0x7440ee80c10dd2)) (q (w 0x1b2060c343067a 0x5dc1e58ad7012e 0x30419e8441094a 0xa5c373406d96e2) (w 0x2dc439b847b00da 0x1cc406b86fa812f 0x1b9c04b83c30dc2 0x3041a1833d00da))) (q (q (w 0x1b623d8b710e6e 0xa5c04bc0c102ed 0xf1a0eecb710e6e 0x1b439d81dd010e) (w 0x25a4373406d83a2 0x304175809708ea 0x1b43748b710e6e 0x219a036c8670e62)) (q (w 0x1b41ea4097812e 0x1ec3bd873a83bb 0x1b438a81dd012e 0x70a036c0c110ce) (w 0x2c2431186ed0712 0x25e03681d10182 0x16442e583a50d99 0x25c062861d0c36)))) (q (q (q (w 0xa6c036409785f2 0xc3c10d86cc8387 0x70c3768d6103bb 0x1c6c06280cf0f62) (w 0x15445814097812e 0xcfc2a441c380da 0xd0c0e187370b22 0x1b414980970342)) (q (w 0xe2437340978e62 0x70c02f82268387 0x74404b86230dda 0xf8204bc06d0182) (w 0x1b4060836112a2 0x70c5dc86e68387 0x1b415580970272 0x37043a041c383a2))) (q (q (w 0x4ec0a386ed0f62 0x124c26680110292 0x4604b81c30dd2 0x25e0e8806d0392) (w 0x1c540e8833500d9 0xffc39b41c3812e 0x12a2145c06d0a96 0x2efc24284510822)) (q (w 0x25541ba88d501ae 0x326439c42938a1a 0x2554254817108a2 0x5c646a846306ea) (w 0xa4c0d883b10816 0xccc1ba8349024e 0x1b6c4aa87471192 0xffc39b850d0e9a))))))) (q (q (q (q (q (q (w 0x74414585ed0e8a 0x49e03680970e2a 0xcf41b78cb10391 0x49c37381c30dd2) (w 0x1cdc51c806d03a2 0x1c5414585ed07fe 0x1b84398806d012e 0x72657d8290824f)) (q (w 0x74606b81a90f96 0x1cc423a8d330e6d 0x49c01083c30dce 0x25c38a81c30dd2) (w 0x25e19e83430182 0x49e131816314fd 0x22c42f6874b03bd 0x341c068818e82c7))) (q (q (w 0x70443e80210a5e 0x62c058418f88f6 0x541d741c384ae 0x1d1c48b874f0c86) (w 0xa2200ac74d0db6 0x2ec01241df87d2 0x18d2012c5cd0b82 0x2a74349428b8b1e)) (q (w 0x24c5c48013048e 0x169c1348c5d01ea 0x7c445a86a70caa 0x29bc090882d05f2) (w 0x14542fd81ab19b2 0x4e3e08865108a 0x24e5b8831b107d 0x210207ec4b501f9)))) (q (q (q (w 0x20d2123c8b9010e 0x21c423883916a6 0xe8c4a28b988527 0x9340f7429784d2) (w 0xdd42b5429b84ae 0x792155c87b1132 0x3f4306866103fe 0x42c08785b5089e)) (q (w 0x145445f82c708d6 0xbf417f82fb0f82 0x199445c80eb051a 0x270c32988d70eae) (w 0x3bc32a89171282 0x1b207ec7a10552 0x5ac007800d0012 0x17ac20f8a571772))) (q (q (w 0xd8c293406d8936 0x65c2d8416b8af6 0x7fe21d857b03cb 0xf6051803d013d) (w 0x15646d68b2d0119 0x27e1368280811b 0x28e3dc80cf014d 0x9b6311821f1075)) (q (w 0x151a163c9071149 0x6f2199c38f036e 0x113c58243359872 0xcfe1b38a2a867b) (w 0x7ba1a1c02110e1 0xaf4135424b8496 0x248c2a8834284d7 0x2b9c4534343913e))))) (q (q (q (q (w 0xef4244434984da 0x1b944ed8351876a 0x2d3c451845d0356 0xd6c372435d96b6) (w 0xd442d8435d86ba 0x29940c5857d0a4e 0x65c53c88a308ba 0x229c31180d91076)) (q (w 0x21c42a9892306ba 0x3661a4889f0aa2 0x2c411381a11751 0x25240c6435181ae) (w 0xd141df835102e6 0xd0453243518896 0xd060cb882306a2 0xd462d8857d14c9))) (q (q (w 0x65c44788810682 0x229c13689230686 0xc22136c47b005e 0x9b641d826d01b2) (w 0x188c45380d907d9 0xd2444f40d984da 0x36606c855304db 0x364438855104d9)) (q (w 0xc0c0fe87da81b3 0x9a44738bf70602 0x190c32e86ad019e 0x17b43a388c90e9e) (w 0x7f42ee81aa83fb 0x1ee468f8a67113a 0x36445085fb156a 0x230a0fec607062e)))) (q (q (q (w 0x1842f6426d969e 0x7f60fe88228683 0x1e6c3dc813b1699 0x208c16f82e116f6) (w 0x3144172879a8687 0x17b43a786430686 0x329a1a1c8a71046 0x65c1988139169a)) (q (w 0x1ab44738c4505f2 0x1d3c3218c490f36 0x1ee21a4c2690bda 0x1e6c1a480cf15da) (w 0x9a410f889f1892 0xd762f6874f0c86 0x494198813901dd 0xf34148858d05f2))) (q (q (w 0x17b43a7865d0d5a 0x172c59d43618352 0x1ee4187861b0a76 0x89c1b080c5019e) (w 0x87c44f835d0bda 0xd0e45383431046 0xf340e4c6ad0391 0x17b4113874f0352)) (q (w 0x227c41180d70692 0x353c1694349843e 0x2bc43cd8c5105be 0x8444e81d1032e) (w 0x190c4aa837510e2 0x1d3c3a28a390d5a 0x220410f889f0bda 0x208c45383491866)))))) (q (q (q (q (q (w 0x3640fe8343111e 0x11e41fa82a083fb 0xdc42fd857f16aa 0x2d3c26d8706843f) (w 0x482150c8a70f36 0x9b444082a10582 0x20ec45385ed0e8e 0xab45ad851084db)) (q (w 0x6ac31e884f0baa 0xdc410f88a308ba 0x2d3c573826d0a2a 0x188c45383ed0bf6) (w 0x36606c81fd1076 0x11e456185991389 0x7f668f8b4f043e 0x9b629383450fb1))) (q (q (w 0x9b2030c06117f5 0x6ac41b82f30412 0xdf415b85790986 0x2d6c0fe8d1f169e) (w 0x9b40ea85b08413 0x20dc663883f00c2 0x2b0c26a83f907ea 0xadc2ef85790412)) (q (w 0x2d6c0fe8d1f169e 0xef44b08ac280c3 0x1b944ed835b076a 0x20fc2a888350356) (w 0x347c03082030b22 0x1865ad8579169e 0x37c40b8b4d0f59 0x4d20eac45f0916)))) (q (q (q (w 0xdbc29a4209895a 0x16344ef8c211546 0x205a136c37d138a 0x2dec3d68145169a) (w 0x152c2d8825704c6 0x2b0c2bf83f5107a 0x20f42a5850d04da 0xa865a7837d00c2)) (q (w 0x16444e289cb1585 0xa865a782a1107e 0x29bc41f850d04d9 0x20f42ac8b4f0bf6) (w 0x1564694426d80c2 0x87c41b82ad82f6 0xa841368ac309aa 0x9b60308b4f107a))) (q (q (w 0x7940ce824f14c9 0x15fc0be83f50802 0x5f61368d1f00c2 0x67644283cd103d) (w 0x2a8a150c5eb037d 0x2d2a1a1c791076e 0xd0c062895f162e 0x20c0a2824f02e6)) (q (w 0x130c10485b1088a 0x177412d8581098e 0x6ac5378a6505f2 0x2ad468f817d001e) (w 0x17ec2f5809704da 0x19da041c061169e 0x235c3a285ed1b22 0x1c0d582f911ce))))) (q (q (q (q (w 0x7920a2c627018a 0x2c20bec57f07ea 0x1a453281898312 0x194433b81e5832e) (w 0x79414f42098f92 0x12b4247426d8bd6 0x22a21a1c39916c6 0x17b40d4874f0622)) (q (w 0x8241a1826d05ae 0x17ac0d582f911e6 0x8261348061169e 0x30c42a837f175d) (w 0x514104426d8a1a 0xbc184808300c2 0x207a0a2c0d90c4e 0x13540be8209855a))) (q (q (w 0xe646c88aa282fb 0x130c10481e4855b 0x6f40be8009055a 0x51440b8825170a) (w 0x1c0308b4f0bf6 0x189c01783090106 0xe64551400781b2 0x25ec532863c828b)) (q (w 0xdc4176821f0012 0x2d3c28880070a2a 0xbc184808300c2 0x272a003c0d90c4e) (w 0x2714004817d8b22 0x2d3c04180070b22 0x364313802f0612 0x27140be800c800f)))) (q (q (q (w 0x692041cb4f0b22 0x24bc08283f51aea 0x2ad41eb857f09b6 0x41668f85fb170a) (w 0x220c3da826903d9 0x21d20bec81f110a 0xdbc49a88fb1756 0x255414680c51546)) (q (w 0x1d1c3a286ad122e 0x69613485ed0e9e 0x33bc2a582dd1565 0x13c44c441a5834a) (w 0x2554389818115fa 0x1d143a68c3f122e 0x4f428685ed0e8e 0x2c5c4138aad0f1a))) (q (q (w 0x1400581a51052 0x163455a80830062 0x6ac2ee82f9138a 0x4f45594181898e) (w 0x6043dd88250f3a 0xbe455a808302fa 0x130c26381ab0bba 0x2c5a78105001a)) (q (w 0xbc1848061000e 0x213a082c0d90c4e 0x4f64bd81ab0562 0x15fc3088b7b001a) (w 0x3a20becb4f0b02 0x88c10b81ad192a 0xaec31886870442 0x245c09089550b1e)))))))) (q (q (q (q (q (q (w 0x1d1c3a2817f0d5a 0x17b42f883530e9e 0x1e3c40b850d04d2 0x2104418803106fa) (w 0x20f4041883f0cee 0x72a074cb4f00c2 0x5f448f417f969e 0x20dc074837103fa)) (q (w 0x20c288810502fe 0xbc1848061000e 0xd82003c0d90c4e 0x35fc030c8b70aa6) (w 0x20bc067822700f6 0x2bb43e1847d05c2 0x50c5a6882e8107 0x7e408640e98f86))) (q (q (w 0x2f1c07783010606 0x9a40a180cf1566 0x1f0c08488bd105e 0x28bc006410595da) (w 0x414041410d938a 0x1c59f846509c2 0x20e06c86270c42 0x41605881731255)) (q (w 0x6840b1858d0219 0x17b43a78643020a 0x152c0cb81e100ca 0xcca032c82f1162) (w 0x194113410d8b22 0x196010810d116e 0x136024804d16c5 0x17c206dc4ef01b5)))) (q (q (q (w 0xfc5b1410d8aa2 0x4340b980b10086 0x20bc2a28309009a 0x15440cb82270bda) (w 0x2cfc446806510fa 0x11c09b403f8c42 0x3843018b63020e 0x2d041878aed0ada)) (q (w 0x2c2023c00b0f86 0x16a459c820d0086 0x16446bf81b70cfe 0x18840cb803f116e) (w 0x371c62d403f967e 0x25540e840438b22 0x2fb43a787450d5a 0x2ba41ac404d905e))) (q (q (w 0x2c7c34b84ff0072 0xe632e86db06ea 0xdd4417853b0bd9 0x134458802110fa) (w 0x2cfc31380470566 0xfc2a98621111a 0x1965ff82b2808f 0x21f42a9814316a1)) (q (w 0x22dc44688b10042 0x1ccc2bb410d8086 0x2ba404f8637011a 0x1974340864307d6) (w 0x2fec0bd874f0eaa 0x11ec03d81430f9e 0xc6289803110d2 0xc41598065031d))))) (q (q (q (q (w 0x10c45b8047021a 0x18843138083007e 0x1202018c0d9000e 0x197410d830f1526) (w 0xe7c2ae85ed0e9e 0xd3c1028170807f 0x1d143a688c90db6 0x22c42f6850d0e8e)) (q (w 0x10e02f855d10d2 0x31343a780390e99 0x332c1f280430a26 0x1f0c55687df0ada) (w 0xfc45b847517fe 0x189c15988690aba 0x3643108007167e 0x8402688b08073))) (q (q (w 0x20ba01fc88d10fa 0xf644c984450a66 0x197401f88b70b22 0x22c42ac85ed0e9e) (w 0xacc01c887d0042 0x1c4468b3f0c4e 0x20ba01cc0d90c42 0x84458847b06ae)) (q (w 0x1f0a01fc88d10fa 0xe14062804383ba 0x6a41cf88bd188a 0x2aec10e81b303e6) (w 0x1d144aa805f0d02 0x11e3a786ad0aba 0x77a026c1170d95 0x2d045bd85cd05be)))) (q (q (q (w 0x11c333804d0f86 0x197434081b302e6 0x2fec45b839f0e9e 0x2c22023c82f116e) (w 0x32943e1404d8286 0x157402f804c80cb 0x20bc032804d819e 0xe4446803f008e)) (q (w 0x3640038b3f0c42 0xabc1dd40398062 0x10c5bd856d0b96 0x31406787c31682) (w 0x22dc2a981a90c26 0x70430e858d0b22 0x3094030403f88ca 0x21f446e807b05a6))) (q (q (w 0x1f0c0268143019e 0xfc17c830f061a 0x20bc23281c108fa 0x1c59f86210072) (w 0x105201cc03101b2 0x28bc66581e1095a 0x65c2c88b0f138a 0x10542d7403f8382)) (q (w 0x182c45840478b2e 0x13643e856f0af6 0x1e0c21b805b1605 0x332c02685b1087e) (w 0x28542568135008e 0x22dc0e0819710fa 0x1362f58465007e 0x27246838b7b01d1)))))) (q (q (q (q (w 0x147a030c19714f2 0x186c5a0882f05f2 0x18466540658c02 0x89c0cb81e100ca) (w 0x17ac232803f009a 0x341c0108a14807f 0xc245728042809b 0x188406280d7019e)) (q (w 0x14744174043967e 0x13c321810480c3 0x1342f68b090e9e 0x65c2cc8591037a) (w 0x15142f6404d905e 0x184026861c80cb 0xb542cc8a2e809b 0x1f7c26286c31996))) (q (q (w 0x10dc0a187a30f86 0x20bc021804d0296 0xe401f888d032e 0x18840038b3f0062) (w 0x2cfc01c822701b2 0x343a003c0d9000e 0x6a449d4031836a 0x1d144aa874f0d5a)) (q (w 0x3400780108073 0x2d3c26784bf0012 0xbc18480070023 0x16a443085ae807f) (w 0xc412685470a16 0x2bda021c1b50b2a 0x3c423583470b72 0x1d1432e891712aa)))) (q (q (w 0x17c5fd874f0e8e 0x95c2d8404d8aa2 0x53c67840618afa 0x332c3c1845d00b6) (w 0x10c4210843b088e 0x2d4402982be8107 0xc7c13d834b1606 0xd0461f84710b1e)) (w 0x1d1c48b874f0c86 0x538bda 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,68627642574071256218776735126068305961),(1,7896107239004271452201),(3,1835129),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,16980386007),(9,344406965286378832619431753635063962722317),(10,113945095804292236501753861),(11,16644751446),(13,139104932773974),(14,139103321989175),(15,2213848002167801380869),(16,15369674953),(18,1130498624762978356),(19,56825601668094157741260933),(20,7674714833305776300084),(21,73752924452052736723288116),(22,954875284611965077),(23,2072663),(24,127008761045032),(25,5866771765253463220276),(26,12885336105),(27,1396149973036736519),(28,113945317250806006073974825),(29,123703179010133),(30,7674638256168252833927),(31,2072697),(32,138555177050236),(33,69821922911600524665585704),(35,118761685901488),(37,7342659913237203632263),(38,36573917217003655058235433),(40,8707709976289488240677),(41,4464580486933101682741),(42,887255859863150645),(46,67),(48,125908041441320),(50,4464580496829645922359),(52,110510113595432),(53,110510650499112),(54,136904298913952),(55,9335079445721493610551),(56,3800421139085892329494),(57,16980295766),(58,16979255381),(59,1207024624592855044),(60,138554371768461),(61,1026874047126208553),(65,7647092410366489976081747899129921),(66,1130534363857297580),(67,16711688264),(71,125907236134964),(73,136896043286568),(75,9798992004),(76,569512871704852527901645709457),(77,1121515618522071112),(81,554644893970209336533990154281),(82,1139534413735321653),(83,3800484172986658922518),(84,15384953880132746133523),(85,11437373171306787676191),(86,463926292661215268),(87,14362591255),(88,792724804889280552),(89,968361341596360756),(90,86321663205428),(91,9150616450848994435111),(92,117107988783156),(93,86321663090740),(94,117108525670452),(95,117107988668468),(96,80273342496821),(97,13134568225872584286281),(99,1787965338030366724),(102,1099002568590639251),(109,15237447501880391680031),(110,13892944031),(114,3800421139085892550697),(115,767607453075297791522531254294),(117,46732666994710),(118,129756131041456),(124,382835107800809494),(125,4611924736697375571976),(126,74959156740736695103053846),(127,5903674262249337397300),(136,1751936542622015492),(137,67705601714963629851811895),(138,116556286443604),(140,11437229051169432920091),(141,89464532510094128935411720),(142,4612122915425703354421),(143,4611933745546032029718),(144,229253879136309),(146,15973490865),(147,8301741978034784763944),(149,40546078795684046724134849727345754165),(151,963886876610789430),(153,118211795869897),(154,1035948325315731656),(158,76473561119667192300306590),(162,69521315270132645334532230),(166,4362510377),(172,9298172442926835679356),(181,125908377247908),(182,136903627808918),(183,76473745600614878980382772),(186,1391681011582672956),(187,16710533160),(193,10773132750418941878276),(194,6247229765881876970832994345467908),(195,139104865665144),(196,6494033127949890265128),(197,125905692565544),(198,125905154768936),(200,8043753311868269723849),(201,125905692565556),(203,12953460776),(204,73752924623199415415775273),(205,1026915284114505769),(206,569516495604322020776820940822),(207,93997819861729392307134505),(209,524934334982823161543610769430),(211,62870046294222966287826996),(213,2072766),(216,8376892688969767052955846305038345),(217,10920936402533539455012),(220,105014568730665),(221,126455045472297),(223,16643432489),(224,138552828133500),(225,1031419433564831784),(226,139104596779165),(227,13893116065),(228,1950119665238065174),(231,136903559659584),(233,11879637032),(234,534855083818300385051686731808),(235,4612122915423690072093),(236,11074084904),(237,9187514500331207319752),(239,7859159749997756579892),(240,13893181616),(241,1135037963283595461),(243,12013690932),(245,1071976571437711533),(247,12483674284),(250,15973490847),(251,13134550210374361554989),(255,1031448023484866600),(256,136904298913992),(257,139104194756797),(258,99135754568063921825587208),(259,15973613741),(261,1040457422366900417),(263,15503909071),(264,8301989706253074374761),(265,15237402456538739040278),(269,1892542),(271,16980222004),(274,138554371768492),(275,12952436776),(276,9187491969135172362324),(277,127008090284233),(278,130855844028592),(279,1071980420265459854),(281,454910296507981865),(282,75263565325831590744875039),(283,1130533264211607716),(284,131402243891334),(285,7010555477762455625873),(287,125908041441425),(288,118761685508243),(291,65977878904896),(293,869296994543566888),(295,8707732500884695056524),(296,869298093988085920),(297,12483698833),(298,106114751766568),(299,11879686184),(300,16711688244),(303,130856313733270),(304,123155906043937),(305,11879456808),(309,169333179768885),(310,32705069114395361789558216706421112410616195743810),(312,3800484189479467655209),(313,12550823988),(314,1040457422635442381),(315,102266595065909),(316,10604437637),(318,123155771826209),(319,1059714456471250064457429590046),(321,1387177408263913501),(322,9150598488138068394000),(323,64080447601123426092638249),(324,9002857882567748780084),(325,14943393970311716192260),(329,1121464482708127808),(330,123154966519841),(331,454910295300022277),(332,391859898771750929),(333,12483698728),(334,103915459944500),(335,16644571189),(336,8120606761),(337,1121513418626170952),(338,1116979577060073505),(339,9187446902900583858229),(340,1116978477548445729),(341,846825948168123464490605592607),(343,112713432309933),(345,14362001472),(346,4464580474287509905439),(348,28320028682343657189770627135904773739536898375684),(354,9150598488138068492316),(355,1008925078081962080),(359,127008694149313),(360,68009936211291026701598751),(361,106115557081140),(362,106115557081245),(363,4464580474287509905446),(364,1116958684795822145),(365,139103321096220),(367,106115557072948),(368,106115556941876),(369,139101174472756),(370,12953559197),(371,507587455961990950708201242668),(372,68010121097625910757654649),(373,16712114228),(374,16979959860),(375,139100905775156),(376,139100905914525),(377,7084410015748688412725),(378,1135012671898484789),(379,391847256468676661),(386,9150598488138068787264),(387,139102046625846),(388,14362288214),(389,106115691282591),(393,117658347823127),(396,9039773895311985205405),(397,16711688232),(401,279253417023766559),(402,544992182512386065),(405,9298199470020815724701),(407,139102046625876),(410,8486475169637500043431),(411,1121512861085466664),(412,869298092913451057),(413,247725469846388744),(414,3456759802611355720911642996183403555946070020),(415,73752924578173869939130501),(419,12544263398417475641350),(424,125908041605296),(426,13430760969463954841644),(431,229254953082953),(436,954875284611965060),(437,113262516691087),(438,1026937276964839556),(440,16980549684),(443,423386198627844103),(444,262474421489152474352848510994),(446,1139523968308584512),(448,119996218165282677155168274),(449,31133566403654604560826376),(451,981897982155620454),(453,3726679198787328024598),(457,16980582614),(458,959370085729984564),(459,963883583378350214),(460,1035941177416278150),(461,67707225059972261620408361),(462,1035945575865442438),(467,153936527368209),(468,8486515701484524347494),(469,7933032301282316247190),(470,1121514519011115208),(476,905329638645047431),(480,1261061227816607773),(481,1031448572635545640),(482,136904567349449),(484,10330568534581466963999),(486,36574064795469738422902806),(487,31434469602905265436540945),(495,138553767764175),(497,127007486189744),(499,15385052987366054699085),(500,16443416628),(503,382843356084150280),(505,125907840139428),(509,20771337624603474639971722296952266783),(510,116561655931021),(515,2007278),(516,2535556246633138598867306583080968),(517,13208337187768711651407),(518,138555176222816),(519,16711852233),(523,7637744768020833730696),(525,126457260597391),(526,12545182191016045109279),(527,123709555318944),(530,15385052987366054633508),(532,584371778990724007074964283556),(534,118761685925911),(542,139103657705574),(554,31435207625812043975131144),(560,9224241284915548315702),(564,3800421139085892550678),(567,16443547700),(569,7896071240446439505981),(570,463918595274367017),(574,8322211925),(577,196269604249673),(579,1035947224730230935),(599,3467936037169352932579636176921313463501062175),(600,31133049917344037193621526),(601,11363757328498919055401),(605,8412688192242478899252),(627,1013428677307343008),(629,31133566412661804285370376),(633,9297870650064822001717),(637,108307599851528),(638,13134568225872583925796),(643,869299194304897169),(648,15436906723),(650,16979845172),(651,68916151127278820704722974),(659,129757741613220),(662,103914520420404),(668,886458767811920793275585716262),(669,13909313462567795351593),(670,3800484190580992712745),(673,32644797613767974040477737),(688,127006478434344),(690,11474370266437979136041),(691,4464580480334823677969),(693,1540282755446259743),(694,1794238),(698,102766664597542559076229202),(706,3800421137435417001991),(709,1135037413527748780),(717,113812943798447),(718,15503843518),(722,436896998315450421),(731,4612172453921891459101),(735,1121520015763562653),(755,968391031362986036),(756,797224555756265524),(760,544992733207896100),(762,860234261763194911),(764,108207678867607536974618697),(770,1008923972664475713),(777,36574064795469738422878230),(791,76171514127690775326335040),(792,1787965337157812228),(796,15385071003414905397316),(799,3514653),(800,1751958533056086060),(801,3547445),(802,1265541735216627734),(806,3481873),(807,1769972931565568044),(808,1035953272043544681),(811,74961222776081747202539528),(813,3514649),(814,3547417),(815,783720903834050612),(820,8301899612812734611484),(821,3547421),(824,16948995741288587545664319651470950404),(825,16980418612),(826,1099004218328096973),(827,8486529200182671515712),(830,3481897),(832,3547433),(833,76168156365361811451994144),(834,7084252339178490732566),(836,3219821),(837,1819512527466643500),(838,3579091736499086155798),(840,24092344328),(845,3726571094802541314053),(850,1261043633482883080),(854,3547447),(855,4464580462741094055953),(856,13960339632),(857,32038895686787773401235486),(859,9187455935386055524416),(864,125908041605293),(865,106115489849489),(867,19647332212721736380235784),(868,139101979672721),(873,1035942826683719814),(874,8449626711987856973876),(876,3481929),(877,3514697),(878,125909249400884),(885,382841706145644575),(888,1387137825644027909),(891,3514709),(893,3800484190580992712726),(895,47834460512288),(896,15503728817),(901,10331293683944152965152),(902,1855597951952076832),(903,71335072920924164893999236),(904,270245117116547080),(908,3514711),(909,2287643984012358369288),(910,3481957),(911,2150175604047065567884489938690052),(913,1071983720074371111),(914,515042602433362833698198765704),(915,1099004218328064201),(916,136902620020800),(926,123709488275657),(929,127008962355252),(937,8302007721202883371144),(940,27649114134),(942,1134992872098414645),(943,1117012568181407864),(945,725166955476254736),(948,1892571),(951,69521204589670402503540870),(952,864776894456184885),(963,9335169511116435325048),(964,886433078138690857409411080290),(968,120411020517526),(969,1013427027972718656),(978,4564074535794125089257942715654185),(994,118211795820679),(995,1117002668415320073),(996,1035953266741813289),(997,13208364209366676987945),(998,130857253478605),(1005,544992733543440434),(1006,463918596079820855),(1007,13893116063),(1012,423386197419933728),(1024,391859901724811305),(1057,1261061226876813329),(1067,900806791725064255),(1071,9298185943824139755625),(1075,1116972980930379896),(1099,12101532540045925842961),(1117,2398324448454615752712),(1120,12618036868861838114889),(1123,12953575596),(1124,3416421),(1125,423386198426517526),(1126,3468379737510031573000),(1127,436896997308620808),(1128,1540284404713701407),(1129,169328817659957),(1130,3383639),(1131,3383607),(1133,1265545583842967574),(1134,279253417023766550),(1135,1949907),(1137,51682885238803),(1138,10330613578273650974737),(1141,22817726549),(1142,1013428127551529110),(1143,391842307055550483),(1145,126456656355462),(1148,9297884160865784561694),(1152,9150310206077084893214),(1154,16980582616),(1156,15503556767),(1157,16778797215),(1159,2548021),(1161,16779108542),(1163,3416405),(1168,972895730502197383),(1171,270246217769025558),(1172,9335174023512558469308),(1178,968384434159108228),(1182,8412688191693260398790),(1184,3416373),(1185,3578961114515558866966),(1189,391846156621488160),(1191,1878047778421571637),(1192,544992736295166025),(1194,3383655),(1196,1121515610669908022),(1197,105565935476894),(1204,136905573966025),(1205,2072814),(1206,18858287172),(1209,12581147876616525348872),(1213,9335151503865624060082),(1214,15973351505),(1215,8412616123095850721344),(1216,105561505669174),(1217,16711983320),(1218,1121522216464916676),(1219,869291495843684413),(1221,954868682508214356),(1222,1261055726500159496),(1223,16845750444),(1224,16711868629),(1230,391859900986613813),(1232,27917549576),(1239,7010605009111549714582),(1241,9003029041897000100018),(1243,1026930671908069430),(1247,13208364209366677250121),(1249,1387144423049437213),(1250,1949915),(1252,112713432170669),(1255,954875284611965063),(1256,869299194304913553),(1257,71333560125763489279221905),(1259,27985092676),(1261,13960208573),(1262,11437445230550092947487),(1263,105563586043937),(1265,3726634162791054237737),(1268,3837386685926659776553),(1270,31433842382079912250097672),(1272,391859901523484704),(1274,46734747369494),(1275,382851050450894856),(1279,1581233),(1280,1396151622304055327),(1284,10603913239),(1287,1396146124611698710),(1288,1261048030589878294),(1289,62870636653085369849487502),(1290,9298194951023394496617),(1291,1135017063770292289),(1293,130855843651729),(1297,15973441695),(1300,3800358072196891148295),(1302,46733807845384),(1303,15973589168),(1304,12953534641),(1306,10920940906132697063462),(1307,13208364209916567248966),(1311,391859901187940405),(1319,1013428676904648840),(1323,123709555335328),(1325,1135023660840157249),(1327,123709488275606),(1328,1035937873579024425),(1330,1581228),(1331,139105000005820),(1334,1071983718196297894),(1335,2048231),(1337,136904567431369),(1347,127008962699471),(1348,1134992872366907446),(1349,1556652),(1350,9298194926832661831741),(1351,7674633752569565028492),(1355,11678351519),(1356,9298185943824139460677),(1357,9335169513865684303992),(1359,12618036865013211799574),(1361,120410953269398),(1362,18791604246),(1364,9298190405637694103591),(1365,170428463505427),(1366,106115690315806),(1370,16980123807),(1374,108202698242201285109932073),(1375,972895731106570441),(1381,869298093987987615),(1383,1396149973036711967),(1385,1117009819401953400),(1386,9150553421901131186296),(1387,72241804197143180798927044),(1389,74959230527712989739933728),(1391,869298093987979421),(1397,35737819324447),(1398,12953313437),(1399,7046903955029422686216),(1400,1026926830597570717),(1405,909375),(1410,421967749342159459622661963987299036446724),(1411,18858582120),(1412,544992731664138248),(1414,7637744768021773295756),(1415,15503851696),(1417,153935990300689),(1418,56826646987983072070380302455825514500),(1421,972895731106168978),(1423,12101532530700077023273),(1427,1396151622304178207),(1438,89770712068139015456874534),(1442,1396146124410372127),(1443,5111771402567281864138860839272596),(1445,66527433064470),(1446,544992733207724063),(1447,2072783),(1448,544992734415757344),(1449,139104932782281),(1451,16644571177),(1452,16711950549),(1455,118211593429015),(1458,186923084324932),(1459,1139547058992291960),(1460,1117012568382709880),(1461,869283245211705367),(1462,7563957791725995540620),(1464,2040039),(1465,7563957791726800871560),(1466,15973802182),(1469,1409183),(1472,136903559790678),(1473,116556353404993),(1475,16778649759),(1479,2072639),(1481,215511728767022),(1483,7221260807318735326679160785797124),(1484,186923755413509),(1485,62871780364728738858016904),(1486,1076486768202145926),(1488,8486511133003174191143),(1490,1031444175731146949),(1491,1099008066954502308),(1493,186923755413577),(1494,1396163717401862197),(1498,129757473218736),(1499,123709555286176),(1500,123709488177312),(1502,1022632168259496368033604354070),(1506,423386198426705952),(1507,270245118056071190),(1508,436895897662758920),(1509,46733807845398),(1510,436895897662758934),(1511,1261048032200409105),(1513,1556655),(1517,1013416031648350367),(1524,1695934),(1527,4464580496829645897783),(1530,1860038328989499447),(1531,153933708501014),(1533,206716307038249),(1535,3800466176181677662239),(1538,626471413061271037147977580700),(1539,1040457422366949576),(1543,136905574064341),(1544,16980582593),(1545,391858252255854614),(1550,4612077878327770497053),(1552,83021248921632),(1553,127008694149296),(1556,136905574064343),(1557,118761685926023),(1559,1387177409069375541),(1560,136905573982409),(1562,1139547059529613432),(1563,15504023750),(1565,119687567288493311217205314),(1569,11474370266987869519910),(1571,968389382498336903),(1572,1387177408264028189),(1575,138003206561927),(1576,1387177408398270493),(1579,136905574064329),(1582,11437445230550093045801),(1584,1556591),(1586,153933708402696),(1587,1261030437732663313),(1588,22818627669),(1593,102769504914180970155360265),(1594,1860038328989442086),(1598,1035941177416278183),(1599,123709488275654),(1600,10367534088020646502422),(1601,28790415445),(1602,11363649245956488470569),(1605,1387177408666705956),(1606,1035951067986968641),(1607,12101532530700077006889),(1610,13208337187768711503919),(1615,38219645829515324900525405569062936712),(1617,1013423178742210624),(1618,15503728799),(1619,869283249305419806),(1622,1026943868732211265),(1623,124825391327875843876003871),(1625,1117016416941883512),(1627,7010605009111549714574),(1632,139104865656952),(1633,15504023718),(1636,119860593524790),(1637,1135026966690889852),(1638,1035947774888738918),(1639,71939609054679745840807944),(1640,1949923),(1644,16778625183),(1645,1433759),(1649,1135034114992898252),(1650,12819202207),(1651,4464575984431777882153),(1661,864770299802419233),(1667,9298194966416557285481),(1668,869299194305052705),(1670,8264704342809761030197),(1672,1117016416471720056),(1675,9298276031216628244600),(1676,1116971880478416927),(1677,391859901187940381),(1678,138004682899630),(1679,16980123837),(1686,20871569493),(1688,1117016415397978232),(1692,1139547607807819828),(1694,12581174911410442641478),(1695,1116958685131235367),(1697,125907840344228),(1705,4464580474287509782550),(1708,6287809439765410196378456122703894),(1710,1135043453593067585),(1711,123708548448365),(1712,1013428127148810399),(1714,382851050383843350),(1721,127008761372879),(1726,153938137784337),(1727,15504023687),(1728,138553499181212),(1729,9150454358652784410640),(1730,3800421139084684468265),(1734,139102583947318),(1735,153938137702422),(1738,136347764326487),(1740,11437445226701668032534),(1743,69521536635568977767620768),(1746,1040450275608510671),(1754,3579051196404717658141),(1755,1261038134314115080),(1757,72241804197143730688950471),(1759,136904567431383),(1761,7121298993149788815517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c3c182630161 0x280435285670342 0x1845bd882f0f86 0x236311803f031a) (w 0x1ab40d4853908d5 0x25543a389170e9e 0x23441785ed0e8a 0x1974356803f0c46)) (q (w 0x60a046c5ed0e9e 0xf9c64783b318e6 0x2e645b281fb04da 0x22c454c84250c72) (w 0x232448b887d10d2 0x27c041808c813f 0x1d344aa86db00a6 0x28542f687470e8a))) (q (q (w 0x188c5c188b710fa 0x1dba029c03f000e 0x10743d640839856 0x1845bd8a8b102e) (w 0x102c1b98b1e811b 0x234235804d0b72 0x245c3a786ad1082 0x1b6c3a289550e8e)) (q (w 0x1362a885ed0e9a 0x27e48b897f08e1 0x10ec09a8ca309c9 0x27c02685030862) (w 0x20fc2a885ed0e8e 0x1c0298837106a 0x1a0c417404d807e 0x4e4220806116f6)))) (q (q (q (w 0x14e01f80071772 0x14ec29c836f0ae9 0x245c3a786ad0352 0x20bc3a289550e8e) (w 0xfc220849900a6 0x1e22029c5ed000e 0x22c406289550a1a 0x17b40298b4b0e8a)) (q (w 0xfc0038bb90272 0x20bc2fa87c280a7 0x341c0308b7b1516 0x2e0c45b80530aa6) (w 0x2ee409c84410c46 0x14e003803f009a 0x2a2c40b85f50f59 0x154c33b806116f6))) (q (q (w 0x2343d28816813f 0x1d3c3a386ad122e 0x23600384410bda 0x78c238858d1a79) (w 0x25c0348a4f068a 0x24f41b7838d03aa 0x2ee409c84410932 0x20f441b803f000e)) (q (w 0x2554610878881b3 0x143406c8bfb0e8a 0x2ee409c808d107a 0x20fc04f8837000e) (w 0x2ee409c8053106e 0x136003804d0882 0x1340e086230609 0x13601f80070bd6))))) (q (q (q (q (w 0x104c0b482530b5d 0x295c52f8be90252 0x106430b8603099a 0x124c22b808318fe) (w 0x14e003804d0e7a 0x22dc02980650611 0xfc417803f0c46 0x188c43e8a150c46)) (q (w 0x19440b408d807e 0xc2441a883f0aa2 0x332a029c08d00a6 0x132431184bd07be) (w 0xfc029804d0042 0xf7c3c94065800e 0x14c026802100ca 0x332a026c007007e))) (q (q (w 0x263a029ca870f9a 0x10c14d854103d6 0x10e30185c90b22 0x17c26883ef0f45) (w 0x2a64458885f0086 0x704537859100a6 0x1da4311887d111a 0x10e01f804d000e)) (q (w 0x1244118812d0629 0x332c1c88549045e 0x18742e486030086 0x1da40e08a6f11be) (w 0xfc0268591000e 0x8c468e40438c46 0x330c02983970826 0x29bc3b48d7f186e)))) (q (q (q (w 0x562029c5910c3a 0x13431180430ed2 0x14c1ef803f000e 0xfc003804d0c46) (w 0x81c04286168087 0x1c02184411846 0x212021c04d0b22 0x14e2c88b0f040e)) (q (w 0x1342f58b570ac1 0x2d3447c40438086 0x1f6c15b83310272 0x1c27b882f04d2) (w 0x1360218317007e 0x1961e68b5f0a75 0x21641782b50f85 0x8da046c0cf01cd))) (q (q (w 0x27e2c4819506ca 0x36645b8475105d 0x124c63f8dbb0c39 0xc3c04240e788ae) (w 0xfc50a804d05f2 0x302026c043032e 0x216004800f001a 0x30640f89511049)) (q (w 0x13443cb835f0f39 0x1d3c3a3864318a2 0x2140ff80c10bda 0x134021861b0c02) (w 0x2992074c00717d2 0x10c00380e90422 0x854040879481d3 0x160c0b982b7059a)))))) (q (q (q (q (q (w 0x84404285f10fb6 0x9a430d8a650c02 0x1c5f480e9103a 0x2060268043032e) (w 0xff44a782b7049d 0x17b42938747068a 0x207c060818b0afa 0xdcc00a8b048183)) (q (w 0x1ef41a381ad04d6 0x2b3c55587bf0f6a 0x1ab43218917006e 0xb5c2f6874f0e8e) (w 0x13402e80c104d2 0x8440f8830f05f2 0x1c0218081118e 0x207415a87b2802b))) (q (q (w 0x231c1878211002a 0x10c003808105f2 0x186c3008084802b 0xa8400a403797d2) (w 0x186c2e58064802b 0xbe4026c61d0b1a 0x54113804280cb 0x33240268bfa8103)) (q (w 0x2fa430d8601199a 0x3a621886b08183 0x1e34082c13b16a1 0x20745568cc90982) (w 0x304463825b01d2 0x1c040804314c2 0x1634062825e821b 0x14ec01c829106de)))) (q (q (q (w 0xe63a786ad0352 0xe4459808d0f79 0x17b43a786ad0cba 0xbe4463830f03e2) (w 0x298402180c1021a 0x2ab4198408d8102 0x96c16f81390276 0x20743c68a6516a2)) (q (w 0x13440408a61002a 0x3060038043011a 0x28c41698d0916a1 0x186c026860310ea) (w 0x298402185ed17a6 0x21d4082879e809b 0xbe418780390f7a 0x134406085ed009a))) (q (q (w 0x1c0408a61011a 0x2fba00ac043002a 0xec43683750aa2 0x5418483a9025e) (w 0x367a00ac00709ee 0x124c63f80e70652 0x13600a8043000e 0x370a040c4bd0109)) (q (w 0x2fa4040408582ca 0x1c00a84c9000e 0x2eb41688aac811b 0x1c2f6874f0d5a) (w 0xbe40268309002a 0x10c404040c18086 0x30432881ff00c2 0x10c00a808d118e))))) (q (q (q (q (w 0x2060218227000e 0x3322046c0ab0001 0x1c00a84bd0992 0x35c63083cc8157) (w 0x30425e8ccc8183 0x13240038be914c2 0x1c00a8be90156 0x30602683090102)) (q (w 0x3332073c1a91aa5 0x263425e879f09a2 0x39c43a87bd00be 0x3a405580d7160e) (w 0xbe4463830f04b6 0xc240408a610182 0x10c0038015009a 0x340048096802b))) (q (q (w 0x362188009801e 0x1da40cb8b0f145e 0x160c2d6400f8b22 0x206004804d8876) (w 0x24518843b0459 0x1da4489859d0c06 0x10c00380150b22 0x142410784aa8157)) (q (w 0x96c04084310652 0x10c2f580ab118e 0x542c880070ed2 0x2ae26480088103) (w 0x3a060c7690b3a 0x17ac0038015037e 0x11dc28440e78086 0x8342e681df0652)))) (q (q (q (w 0x10c416f85ad14de 0x96c026800901ce 0x164404080c1118e 0x10c00380150ed2) (w 0x12f452b8008802b 0x124c0af804d883e 0x2ae25e80aa8103 0x2c52060c4930099)) (q (w 0x23042de84510de2 0x2c40d08a0e81cf 0x3ec34c804f11ae 0x2eda082c26918a2) (w 0x1304174410d893e 0x10c16a8251055e 0x11042d7859903c2 0x4b600a80071772))) (q (q (w 0x8941428521193d 0x252c0ec820d028e 0xb140d182cd020a 0x2ed409780d7025a) (w 0x223422082cf032e 0x10c01f84f70bd6 0x1c5dc83090076 0x339c097403f802a)) (q (w 0x43401f82cf0752 0x1c27b8bb90612 0xda01fc0150086 0xde53282af0652) (w 0x89c021803f002a 0xc94413403f8086 0x19401c41058ed6 0x1ef201cc55317f6))))))) (q (q (q (q (q (q (w 0x4146b08039169a 0x8ac5dc813902ce 0xfc00380150932 0x1b0453240398086) (w 0x8ac22080390f92 0xfc00380150932 0x7243a740398086 0x154c5fd819d00cb)) (q (w 0x35c16788850352 0xe4184812f0076 0x5400384f7007e 0x2dac35740398086) (w 0x1cf418484f70ed6 0x1c0b38139007e 0xee00a80390086 0x35c2f680650c25))) (q (q (w 0xec0d4873d0612 0x1c00a8039021a 0x2c2402c877d007e 0xc243e4803b01ae) (w 0x59c09c803f0e7a 0x1c08680210086 0x1c16780150072 0x1492003c0150086)) (q (w 0x562ef85870316 0x172c6278b9d0911 0x2dea01cc61b0c3a 0x15b4004403b811e) (w 0x22021cbe9007f 0x3a400440658116 0x3a60c683f30117 0x92a082c30f0071)))) (q (q (q (w 0x186c198860304aa 0x4be2be870e825b 0x134426081910011 0x33c6c741358932) (w 0x15b44e4800882b3 0x58e0f0830f16f6 0x208a01bc0371771 0x10ec00441718c4a)) (q (w 0x29bc2e480531ae6 0x83c004417d8ed2 0x28bc0bfc591138a 0x3a20c0c1970b22) (w 0x60e3b48cc303a6 0x24245ba829b03d5 0x63e3b485911446 0xae237829d0055))) (q (q (w 0xca0c8c2731365 0x9bc35940338206 0x6e2081c291051e 0x12ca0caccc31afe) (w 0xadc4e9419d84d2 0x6962be8bb48347 0x97426084d10115 0x1da43e680088117)) (q (w 0x81407341ad8b22 0x38462340e780be 0x6de2618008836b 0x12663e80490921) (w 0x12e20d804b0731 0xe6409b800b020d 0x4aa083c41b090e 0xa6c023412b84f2))))) (q (q (q (q (w 0x20c2cb86170c06 0x5f4249873d08ae 0x4de2f2833e808f 0x5545b980650141) (w 0x19421a800880cb 0x554131806596e6 0x1dac0dcc04f0143 0x220e0c3a701ea)) (q (w 0x10a429341c98cea 0x72e12b857d0316 0x74654382750ebd 0xeac2e5804b0921) (w 0x1ee4653890b061e 0x17c19d80c5019e 0x9c444e83c510e2 0x227c41182690352))) (q (q (w 0x1c04517404b96e2 0x20b20bfc59102fe 0x11341bc401d803a 0x15c5e441d3889e) (w 0xcf44fa41d5869a 0xc0c18082c911ae 0x23745e38653052e 0x33c5fb88af1116)) (q (w 0x2d3c3e08a670f0e 0x22e455a85fb1a3e 0x9a43d0814b10ca 0x56c07687c683b3) (w 0x3dc3af81310b06 0xc3c3ef8b7b0ada 0x18fc3e080f50216 0x1a8406280cf0cb6)))) (q (q (q (w 0x22fc1668c49178e 0x1e840a5819703b2 0x229445a882d04d2 0x2e3c46e40ed8302) (w 0x2ad43e080cf0286 0x2207bc82d114a 0x3b2085c4d7098a 0x1a40c4413195da)) (q (w 0x254091850080d3 0x50c43d87c7084e 0x4cc08540958f02 0x28b400c828a8247) (w 0x2c4091804f1116 0x6840d78245012a 0xa045a2868f02e6 0x1c5c283868b0c82))) (q (q (w 0x250448b88d70c9a 0x196432e82f90606 0xaf416586550ca6 0x249c07788dd056e) (w 0x65c18b88651172 0x22d4067814304d2 0x229409887c10302 0x20b407b88bf01da)) (q (w 0x2c637587c0812b 0x21143128cc1117d 0x18fc009810e81db 0x270c45f80cf0d42) (w 0x3b4445862501fa 0x1e8442282c102a6 0x4e4528095105a 0x189445f8b4f16cd)))))) (q (q (q (q (q (w 0x25442288a50026 0x2563c880088027 0x3192009c1bf0025 0x236a076c7810f8e) (w 0x4b40c282f901a6 0xadc227834b069a 0x245c090846b08e2 0x3de13486551282)) (q (w 0x25624c88ed0129 0x1f4078804f024d 0x3b63e080ed019e 0x222c5d5835502e9) (w 0x2994023868903e2 0x1a8437b86290ec2 0x22fc27b82cd1892 0x9a40098845003a))) (q (q (w 0x3dc0768a64808f 0x594060888b15da 0x211443280470f42 0xdc416887b0026) (w 0x4e0df8013108a 0x33c628890f1b31 0x4c18b829e806f 0x11e4b984708027)) (q (w 0x245c4aa8a3708d5 0x3d41d086550ca6 0x74c58f40ed945a 0x196448b86d908d6) (w 0x11e02f80470caa 0x25041a5844f0309 0x33c32a8bcb13ea 0x3b402340f782b2)))) (q (q (q (w 0x3f6067833a81db 0x2202082cb710209 0x4844d041239756 0x3d2093c2c10292) (w 0x1d4a076c05f01da 0x10d41be412d80d6 0x98c36485b1180a 0x30c15b876d0ade)) (q (w 0x1b6438e88d3112e 0x2eac37c86f50c86 0x125c2a6883712fe 0x24142eb8293107a) (w 0x13dc23d86070636 0x15bc0d1878e8263 0x149c37b8c6882b3 0x2dec469818b0d42))) (q (q (w 0x24a42bc87ad056e 0x28a409881d501ee 0x205c3c789df04d2 0x211c41b8b4f06fa) (w 0xa4c049831b1062 0x3da049c99108f6 0x28a407c8bcb0032 0x1ed200cc143019e)) (q (w 0x15429340f7846a 0x72c2be818b056e 0x66134801880ab 0x234c06181590ed9) (w 0x190c38e889718a2 0x1be437a81730dae 0x15345d580ad06be 0x95c02a883d12fe))))) (q (q (q (q (w 0x20d400c87ad16f6 0x20fc40b88371062 0x26445b880930636 0x1adc0ed883a8033) (w 0x2dc423d80190636 0x8cc44240198026 0x207a049cb711152 0x1a52056c8250466)) (q (w 0x86412481790516 0x6cc0e686f70236 0x1a840ba8c5d1afa 0x234c35386550cf6) (w 0x34c2aa805d0242 0x6a4134805f0676 0x594095816c81a7 0x125c22b80810182))) (q (q (w 0x8cc44040818bb6 0x264400940f9913a 0x4ae68f89288237 0x172430081c90b61) (w 0x1f7c485825b0afa 0x28b2098c5d916f6 0x1ef40a1871f069a 0x17c4598827110a)) (q (w 0x2aa413480fc82b3 0x25f207ec82f0f86 0x3d42c68047024a 0x11e2aa805f01da) (w 0x1aa40b9867d0365 0x1f42be8c5d049e 0x994283825105f2 0x11c09c81510eca)))) (q (q (q (w 0xb3406787bf0f0a 0x3dc069833b056e 0x21c02f82690352 0x50c02340d38262) (w 0x34c414881f0f56 0x4ac098815901fa 0x11e043805f16e2 0x172c30081070921)) (q (w 0x414485830f03d2 0x2dc45768b7b0fbe 0x34c28b80f681a7 0x6a419d80c5019e) (w 0x2b4043805f04d2 0x46c04380470126 0x1e6a023c0130032 0x1ee407b80370096))) (q (q (w 0x4c424b889f1046 0x10345b889831b7e 0x28c44e40379822 0x4140408823113e) (w 0x12e01b8b71092e 0x126c03683290071 0x12c07c408196e2 0x21c02380370102)) (q (w 0x6401a80190026 0xde32a81c08033 0xe62023c171105d 0xda40628aa3000a) (w 0xfcc29388dd09be 0x6ac12b818b05f2 0x12e2bc8b4f16f6 0x12c3da82ff0645)))))))) (q (q (q (q (q (q (q (w 0x124479404b903e 0x6ac00a81c30b9e 0xbca00acb4f16f6 0x13c00a81ab12b6) (w 0x12c090865501ea 0xadc101859905e2 0xc5c5b889290af2 0x564c8815309ee)) (q (w 0x296a024c625116d 0x1894279404b80aa 0x11c0258b7b0103 0x564c884f7002a) (w 0x1ef44e181c50f3d 0x2f2c37c80cf0c86 0x209c442834b1756 0x12e0a988751152))) (q (q (w 0x9dc00580df0289 0x16c41fa84df12f6 0x7140f482570b02 0x250a005cb4f16f6) (w 0x1ed41978797019e 0x190c15c4093903e 0x28e37c80c90d5a 0x28a45d5869b0716)) (q (w 0x2bac3d987bb0f7e 0x43a064c15304d2 0x19ac03bc64b00ee 0x1be402d80c3018e) (w 0x49c0ea8483179a 0x1e344db87711756 0x209440e87ab060e 0x12c00580930192)))) (q (q (q (w 0xc5c2eb8b4f00ba 0x2dc4288815309ee 0x1a6c0518bca8097 0x22c445e8a991756) (w 0x54c1348a290c4a 0x13dc02e804714b6 0x540258049142e 0x640a6899116e2)) (q (w 0x2dec3dc40158026 0x22044118aeb00aa 0x264418b80351b7e 0x208c57587b88093) (w 0x175c008800b0097 0x30bc411400b96e2 0x21c409186f90c86 0x2c2068201113a))) (q (q (w 0x2dc402485111322 0x80407c88708017 0x264400a80490016 0x1a2005c0130032) (w 0xcd401a82a704ae 0x2dec4908b870482 0x17041cf808716e2 0x4624e85ef0b8a)) (q (w 0x20f43d683fb102d 0xa4c418883f106e 0x21c5b8847b048e 0x12744c18991073e) (w 0x56009800b0022 0x13dc00a8081008d 0x4c005801116a6 0x98c392812c802b))))) (q (q (q (q (w 0xd41b5895b00d6 0x2ee4245861b02d2 0xe7c04381350882 0x17bc2e28abf0b82) (w 0x20ea00cc011093a 0xe7c04380150096 0x4c00580190022 0x263c04f81988017)) (q (w 0x365444c40118b82 0x1f7c54d40138016 0x1e8200ac8450986 0x32cc4524019899a) (w 0x2264166894b0296 0x2b4c3d040478016 0x22fc41687df008e 0x2b7a00ac845002a))) (q (q (w 0x65c4c3404795e2 0x24044008bad11a6 0x320c08e86ab0d42 0x226423e8845105a) (w 0x45c00a888b0016 0x1f7c085401590f6 0x20b40eb8d948093 0x1e82025c00b1132)) (q (w 0x54010804b008e 0x22ba023c845032e 0x222c0108047014e 0x20b406b80150b4a) (w 0x11e45a800b1132 0x65c042859b1a21 0x222c1348c1d0f42 0x22fc0058899021a)))) (q (q (q (w 0xbe44ce404b803a 0x2264086888b0096 0x24040df800b105a 0x45c4228047114a) (w 0xcac5654047802a 0x222c010819702ae 0x20b40eb87a10b4a 0x2c44c802f117e)) (q (w 0xabc185404b837e 0xf8c2ca875f010a 0x13040df81970b5e 0x4344458c1d0f42) (w 0x12c45289010882 0x9a4023802f117e 0x21140058899105a 0x1da00ac015022e))) (q (q (w 0x18fc02c84fd0702 0x1c4400f871d0cb6 0xa0c166869f0d42 0x11e0bd814b11de) (w 0x1f040a180d101dd 0x19740058899002a 0x13bc45a82ab0e06 0x2c44c80150f82)) (q (w 0x1fa447186708097 0x13bc0a180d111ba 0xddc10588af0d36 0x50c432882d04d2) (w 0x21ec00a87c109de 0x211400588990a5e 0x235c046404b8096 0x194c4a0882d00ab)))))) (q (q (q (q (q (w 0x22fc0258a110caa 0x34445c887b005e 0x226400a87c10286 0x784085404b8016) (w 0x16940eb888b0f42 0x21140cb804b105a 0x2c44c802f117e 0x47c00c404b837e)) (q (w 0x1f04005889901a2 0x211400e88bf002a 0x222a00cc04b114a 0x21ec1ba801913e2) (w 0x142203bc00b1132 0x1e0422380190956 0x1e840b28077027e 0x543e080d1023e))) (q (q (w 0x12c452801d117e 0x20b40058899108a 0x12c452800f116a 0x3442007c1bf108a) (w 0x2294422819703c2 0x13344458d850096 0x1f04068811f0f42 0x22fc0058899002a)) (q (w 0x211402588a5003a 0xb3c45a882d001e 0x211402588a5001e 0x564a5882c801f) (w 0xb0c00588990552 0x226200cc00f0026 0x4c161800b002a 0x136461a4013801e)))) (q (q (q (w 0xc7417b4015917e 0x541618899105a 0x4c00c800f0016 0x4e26688a4801f) (w 0x562778aed0f81 0x15f40de89cf0a4d 0x4ba00cc1c30316 0xc9c4d7401d87e6)) (q (w 0xf4048404b9462 0x209a01ec07d1426 0x22da03bcb7101ae 0x12c4423408183ae) (w 0x7a042c1d701ae 0x6c44d401f82f2 0x21b423a8d8c811b 0x11f44468b71087a))) (q (q (w 0x2c0e74091811a 0x2343128093801e 0x223a04fc00b001e 0x3c43f809f16b2) (w 0x15bc0ba409f8016 0x1ddc12b84470b62 0x196c1d38cdb152e 0x30bc57586a10f6e)) (q (w 0x23404986050586 0x2084007800b013e 0x141ce40a38016 0x272456b893d06da) (w 0x2e1c54b840704ae 0x260c3db85c107be 0x1a6446b8b270bde 0x12942208821185e))))) (q (q (q (q (w 0x24c30280a310de 0x3c046801b16e2 0xd404f84650016 0x22da002c093062e) (w 0x3c5b8800b087a 0x2c1c9882e8037 0xe4c4234093801e 0x3c18d800f0016)) (q (w 0x28e06b88dc813f 0x1db2053c31b001d 0x196c42180f10372 0x210408b84c504fe) (w 0x50c5e240c381ae 0x1e3c06187ad09de 0x20fc40b8375010a 0x2dc419b80a71076))) (q (q (w 0x27c303800f000a 0x20d42078836810b 0x2160078085010e 0x2140538b59106d) (w 0x169440b4085801e 0x21405380051076 0x12942738ca2813f 0x20fc33487dd106a)) (q (w 0x30743c7800f16e2 0x1423e881704d2 0x46405481848187 0x1bf435586a1069a) (w 0x320c37d846913e2 0x161406b8375153e 0x20d2054c44b04d2 0x1e3c06180a90c5e)))) (q (q (q (w 0x1d440b8269183a 0x20fc418800508fa 0x214053800f16e2 0xb9c0044085813e) (w 0x165c0f888bd0c02 0x187454581ab0c36 0xbec17e84e909da 0x54c05188cb05f2)) (q (w 0x27e00280d700ba 0x2c04f83930819 0x214002801b06ea 0x26c2f7401b801e) (w 0x223204dc00f0bb6 0x2c00d809b0726 0x2a94050401b801e 0x98414a865b098a))) (q (q (w 0x30bc4a586a104fa 0x21400282c301ae 0x26c52d88808137 0x6e042801b0c0e) (w 0x13544b58597036d 0x189400d80928137 0x6e042801b1046 0x2c21e84b105b5)) (q (w 0x35c042800f16e2 0x2d640074093800a 0x286161894a813f 0x16bc051c5970011) (w 0x134422382630982 0x1e5c050814f0eea 0x103404f88850962 0x3c5b880850126))))))) (q (q (q (q (q (q (w 0x1406b801b09ee 0x2c1c980408127 0x12050c01b001e 0x28404282c31296) (w 0x52411487968143 0x27c43680a10272 0x6c00780850126 0x24c04f881e8127)) (q (w 0x343423e401b8036 0x2092049c005010a 0x1bbc0e581b10a9a 0x23ac17a81270b76) (w 0x119418b8109183a 0xe7c02e847d00ea 0x13040908036813f 0x336c54b809f0f1a))) (q (q (w 0x304c057847d0586 0x24c225800b06ea 0x6c5b88a3f104e 0xde0078005010a) (w 0x1e3412b8d5f0b6d 0x27e00785bf19b2 0x170404f8a0913e9 0xdc40e89590bde)) (q (w 0x24c23e86250896 0x21400d800f147e 0x13440514037800a 0x27e22384c11436) (w 0x53c3c687ab0ed6 0x28fc01b81490282 0x6c04280050126 0x20fc05288268037)))) (q (q (q (w 0xde0078b71113e 0x11d441184cb1b19 0x6c002800b006e 0x2214266879e806f) (w 0x1dc134880101f6 0x36402f889f104e 0x12840264037806e 0xd2049c139010b)) (q (w 0x5ac0044035810e 0x1f7c2b681731152 0x1ef464582f9190a 0x1540008bad1ab2) (w 0x194c4a088d7033a 0x20fc459801b0caa 0x209c134800500ee 0x2db2000c00f16e2))) (q (q (w 0xb54004808900fe 0x2b7c3ef830f0ada 0x4e40a182650f7a 0x44728a110efa) (w 0x26c06c80810f3e 0x209c03b85a5110a 0x6c0078b71107e 0x13540484001800a)) (q (w 0x1561cf8b7101b2 0x2e9466d85c90021 0x1024466882508c2 0x1541ba805f00ba) (w 0x1f7c556856d0012 0x6c23a8bff0f56 0x46005800f000a 0x2bb4318875d003d))))) (q (q (q (q (w 0x7e414805d1876 0x2094023810b0f19 0x15b4004805500ba 0x2ffc3d587df155a) (w 0x3c002801b08ea 0x1c6407340478016 0x1cb439586430db6 0x17e430c40778aaa)) (q (w 0x2612040c5c90a16 0x2040238009174a 0x32c06a801f00ee 0x20a42aa805d0022) (w 0x2402a860707ca 0x1eac3ef8aad0ada 0x1400d847517fe 0xb52008c00b001e))) (q (q (w 0x1b0c03f843f151e 0x5440a5876b0f1a 0x260c056401f8272 0x2400f8011094e) (w 0x1eac55687df0ada 0x423a8bff102e 0x14007800b09ee 0xdc000c39f0036)) (q (w 0x6c0078b71000a 0x7e5ac88228023 0x242c02185c91309 0x3440578345155a) (w 0x207c056807101ca 0x4423a8817003e 0x14007800b0002 0x189406c40018036)))) (q (q (q (w 0x6c0a68000800b 0x600d800f006a 0x2005c0210545 0x1cc44d4001800e) (w 0x3621d800c801f 0x1672008c4d5036d 0x2aa00dcc07032a 0x2200fc02107be)) (q (w 0x135c0b440359a86 0xf7c004810d04c6 0x1da40c782cf1846 0x14c53740378042) (w 0x42a023c1ad0862 0x14e03e825d082e 0x7bc02ac0010321 0x2a1c01883c3174a))) (q (q (w 0x4237850f0e86 0x1ce000822680e3 0x22fa03bc00102ed 0x19ca03fc0071322) (w 0x2fc09b40818002 0x1fe040807e8113 0x20600388bf030e 0x202048c4751169)) (q (w 0x36443e409b80ee 0x2040468b710042 0xe4a04dc09b00fe 0x1fe04d808100fe) (w 0x206133817303bd 0x26e10987230521 0x22200dc01b1169 0x189403f40898002)))))) (q (q (q (q (q (w 0x28411388448143 0x28e0008007114a 0x219c36989db0729 0x1c40218c2b18fe) (w 0x115c010818d02d6 0x226405184930112 0x2292038c001000e 0x1cc42240a58142)) (q (w 0xbe45f48cb2814f 0x16bc2cb8cb28153 0x2f3c3c08263088e 0x21ec1ba82130ca6) (w 0x2a4010807101ae 0x22d2038c0070146 0x1c0388047808e 0x1c600380a70146))) (q (q (w 0x28e00384cd0149 0x19f414780810365 0x6a4329865911ae 0x33c0a180f30002) (w 0x2f402f8aed0f82 0x1e8417084cd114a 0x5fc45a40818002 0x1c405188450102)) (q (w 0x1c01087a110f6 0x2e942e486d48103 0x242c5bd856d0012 0x28e000830f0fbe) (w 0x14dc32783731725 0x6cc2dd81f3157a 0x235c4aa867d051e 0x194c32c83030602)))) (q (q (q (w 0x33c6db871b13da 0x189442280a30f82 0x52c02f88b900fe 0x21ec2aa81a90102) (w 0x20603880070042 0x16440ca86010c3d 0x1c404088b503a2 0x2d5a040c0071132)) (q (w 0x6cc0b98395065a 0xbe414886a90cfa 0x40d4804d17d2 0x20c0628ad501c6) (w 0x1c42978a5f1856 0x22422b802110f6 0x226404088a50926 0x3694659404d800e))) (q (q (w 0x2294249804d116a 0x1c44c84570102 0x11ec1058b56809b 0x1c40268475116a) (w 0x20b4003802110f6 0x125c4c1404d800e 0x260c0264071809a 0x1284050888e8103)) (q (w 0x206038804d0102 0x1c604080710565 0x20600082591075 0x22600081770099) (w 0x1fc23a86250015 0x323402680710112 0x1345b8807f16b2 0x28646b8bbc8017))))) (q (q (q (q (w 0x2c03f8b5902e1 0x96441f400b809a 0x84394808908ea 0x1c4000804d16e2) (w 0x96440b40218016 0x4026800b0042 0x1b742e8802a8017 0x5540d340218002)) (q (w 0x19cc45f402b8002 0x2114038c625009b 0x1c203fc00100e6 0x1f02038c001000e) (w 0x5440a187810d86 0x164577861a8113 0x11145b487810c02 0x1f0406789ff06a2))) (q (q (w 0xb8404480b715da 0x86c01c40a38002 0x1f04067871b05f2 0x17c170808915da) (w 0x242052c00110f6 0x12b405288990416 0x211405b80a310f6 0x2c27b807f00e2)) (q (w 0x132038c007105a 0x58a026c6250002 0x1fe3e08b7b04b6 0x24607780eb0c89) (w 0x222c04880cf00fd 0x52c03980b70016 0x1c43d0804d108a 0xcea03fc007105a)))) (q (q (q (w 0x11ac2de8449085a 0x200432a8899122e 0x1cc385805f016e 0x211403f887b095a) (w 0x1c43d0814b009a 0x20b4005888b09ee 0x37401f404d800e 0x11bc39386dd19ca)) (q (w 0x15f44e9403f8002 0x2dec2f4852d0326 0x2c339888c80e3 0xf14046407f8002) (w 0x1fe026807f08fa 0x28e000867310f9 0x185c2c686910a6d 0x2dec36e85c90a16))) (q (q (w 0x2aa42aa88bb0f86 0x28c02f8673116e 0x45b8815300ee 0x28c69c88468147) (w 0x13ea051c00104b2 0x5dc29389df00be 0x15e40b782ef05c6 0x207c40e882f1252)) (q (w 0x134005807f0146 0x165c30b407f8002 0x296005898a8147 0xef411f8cfb0121) (w 0x2e1a054c001011e 0x401f865f0b92 0x1eb40a18090807f 0x1a144c180a9007e))))))))) (q (q (q (q (q (q (q (w 0x6a41e2883901ae 0x294312883f00ee 0x26041cf808716e2 0x1fc026839f010e) (w 0x2a60008258814b 0x2ae00081770099 0x277c3b680710f59 0x1c600081510286)) (q (w 0x2b60d480cf0121 0x1eb45bd84fb011d 0x2ac02f8071015a 0x18943948837107e) (w 0x294054807f16e2 0x2604000800b009a 0x136026807f0152 0x25a038c47d0119))) (q (q (w 0x222a031c06300ce 0x414e4067800e 0x23600082de80ff 0x2e2052c0010511) (w 0x405f40ab8002 0x2e600081e6815b 0xdc205ec00105d5 0x41f440bf8002)) (q (w 0x31e000846e8187 0x64a064c00104e5 0x416940cb8002 0x2ce00080b281a7) (w 0x145206ac00105d9 0x425d40d98002 0x38e000852c81bf 0x179a03dc00100f5)))) (q (q (q (w 0x42f440e58002 0x3ae000865e81cf 0x1b72076c001172d 0x43a140ef8002) (w 0x2d600080b481e3 0x2ea07ac00101fd 0x401440bb8002 0x23e000808e8053)) (q (w 0x87a07bc0010319 0x407440f98002 0xee000803a81d3 0xca012c0010049) (w 0x40c140338002 0x3ee00388a48003 0x3f65bd8cd101dd 0x3fe3dc82611175))) (q (q (w 0x1a0410a823d1469 0x14dc3cd872d00fe 0xd141fe850b07de 0x15f404780ef0b1a) (w 0x3fc5bd80fd0196 0x30c4438805f0aaa 0x2a441d80770352 0x227c0058881018e)) (q (w 0x13400388a516e2 0x15b4065803480ff 0xbfc3dc803f17d2 0x34b4148403585f2) (w 0x11d44388035007f 0x346c3cd80770352 0x220406b8b71113e 0x223c040800b009a))))) (q (q (q (q (w 0x13400388a500fe 0x2dec07181ca806b 0xa94375407f8016 0x222c09a807f0f82) (w 0x2b6a03fcdbf0016 0x254021812905f2 0x2c4458d431772 0x8c00c40959b7e)) (q (w 0x336c12b801d07e6 0x3dc0058b7b0076 0x1fc15480950162 0x2c29780071116) (w 0x6607b80351b7e 0x7bc2bd8055070d 0x3c45438031174e 0x3dc06388b50a1e))) (q (q (w 0xd46df8019000e 0x7605d80968033 0xd46df8b570031 0xa1c43f4019862e) (w 0xc666d80ea8047 0xb1401882a50dfd 0x222c44c8d1b00c2 0xee005844100ee)) (q (w 0x1e0413184c101d1 0x2a7c381865d179e 0x468d88b5058a 0x226443d80d70896) (w 0x2c01d80771116 0xfc17c8d308003 0x35c05b8d1b058a 0x4005888b1132)))) (q (q (q (w 0x6a01dc0c718ae 0x6e44c887b08ea 0xfe18986c70f6d 0xc4047802d0041) (w 0xfba010c00b09a2 0x1e64016c08f068a 0x21fc66d8021152e 0xbfc01f40558016)) (q (w 0x17c0d480550f6e 0xfe5b8886f1126 0x1ecc42b8d2d13b9 0x11d468d87950042) (w 0x21d202ac00b0046 0xfc02a81151002 0x401d801b16e2 0xd40058019000e))) (q (q (w 0x6600380a68003 0xee01a8dbf0002 0xa6223802913a1 0xbe42c68c4313b9) (w 0x1554285861b0c2e 0x21ec3e0852b046e 0x22d40d28bdb07fa 0x96c2be808d049e)) (q (w 0x2dc53280cb01e2 0x36fc01d8007108a 0x401a800b018e 0x226423a887a8077) (w 0x20fc5b88304807f 0xb1414c828480ab 0x29cc39440618052 0x2c182807708ea)))))) (q (q (q (q (q (w 0x96c0d2407f8566 0xb1409d8090811b 0x23e44580d71a22 0x23c3e0803100c1) (w 0x21ec04688c717d2 0x6a423a80871116 0xd4003807f00e6 0xec00082b301ae)) (q (w 0x21c02340618016 0x2a400d4047873e 0x18402a804700e6 0x2c000803b000e) (w 0x32041e44001806a 0x6e41087ab015e 0x8454b802d0f19 0x112c02f801b19b6))) (q (q (w 0x20845398959102e 0x1dc4c188270152 0x1c4168b711b7e 0x2c000881f1046) (w 0x2a44454001809a 0x2e0444c400b906e 0x86089888e8037 0x22642258d650589)) (q (w 0x2ac0568096805b 0x7605a801c806b 0x9601281b5012d 0x1ea01dcd810759) (w 0x67c14840478002 0x122c24480c506de 0x9c0cd404d8352 0x15600388ae804f)))) (q (q (q (w 0x2c6a030cb3d09d5 0x1ce000845701be 0x1dd412180611469 0x1b40d4805f02ba) (w 0x222c08a886d0936 0x17c4b680f280c3 0x9c052406d8696 0x11465b40278002)) (q (w 0x404013801d0096 0xcc4518825b0192 0x9e172815f0632 0x2dc423a80a9107d) (w 0x12e0008054808b 0x2d3c07c813d0011 0x14bc2888317017e 0x35406e801080ab))) (q (q (w 0x226402a88be8023 0x1c45f80d90002 0x15600388bf005e 0x2e4066407f8c4a) (w 0x30c01a8097168e 0x115c099810b0f8a 0x181c39e849501ca 0x4d407d40359132)) (q (w 0x236003889900fe 0x16c411c80790139 0x1ac096826303c6 0x1ae000844102d2) (w 0x24d412b81bd00d1 0x1ac1208b7b19b6 0x110449e8bb9071a 0x189407d80010932))))) (q (q (q (q (w 0x144418b8035011a 0x226402a86070a5e 0xf7a01ac001000e 0x115c24980830002) (w 0xd402a86070a5e 0x1c44c807f01f6 0xd2c4b68bce80d3 0x162c2d6406b819e)) (q (w 0x3444021859712b6 0x1e04223826309a2 0x12c18b811700d6 0x21ec02a882d0c0e) (w 0x1c0348067006a 0x1ae000807f01f6 0x165c05188df0049 0x130426880310012))) (q (q (w 0x3ec03587c10166 0x96003889900fe 0x2f2c07681110cdd 0xaa432b848300ae) (w 0x1a4033834b004a 0x20b401a887b0a9a 0x12c286805d000e 0x2294303801e804b)) (q (w 0x7e00380550c4a 0x1fc45280011a2d 0x7c0338d1b0f42 0x1c41680550c0e) (w 0x84c3ac401f804a 0xdd406b814105fe 0x20b400f887b004a 0x16c2044031800e)))) (q (q (q (w 0x4c1544035829e 0x13c5cd401382a6 0x98c204815d1966 0x4c16c88a5088e) (w 0xc43e080350f02 0x7c43d86fb00ce 0x94003882d01ae 0x4e02e804b00aa)) (q (w 0x1da40068a2f19c5 0x3572006c0010b22 0x5f42c880fb12d6 0x1c44c8013116a) (w 0x9600382d9003f 0xa943e382ff199d 0x16440c782630f82 0x20b40178037001a))) (q (q (w 0x229400f8013116a 0x1e82006c007004a 0x45461a8d1b1a2e 0x11ec01288a5001a) (w 0x4c003882d003e 0x1dc00c80770002 0xa4464a8102801b 0xaa009c00d0352)) (q (w 0xf3a00cc44500c6 0x3200fc00d0486 0x103c16c4025808e 0x14c128402b804a) (w 0x1e04027816104ca 0x22406b88e501e6 0x15aa018c00d05ca 0x235463a8caf1a7e))))))) (q (q (q (q (q (q (w 0x543e080310ca6 0x56006840f0092 0x211400a83c10f41 0x34fc4684015881e) (w 0x235427780db195e 0x15cc2a14031801a 0x153c286801303ee 0xc43e08ca5116a)) (q (w 0x235c4aa802f117e 0x5432a86531192 0x9406b802b108a 0x3420788af1172) (w 0x1c207882d0002 0x4c4b488a48027 0x1ea009c0c3000e 0x56000800d005e))) (q (q (w 0xae0aa80e700c9 0x21c43948015142d 0x4e009800710f6 0x3418b840f16ad) (w 0x103c0e38cb2805f 0x103c0038845021a 0x21ea017c013005e 0xbc009800716b2)) (q (w 0x19c1c98a5a8027 0x30c441b84a51102 0x21b405e80870bde 0x1ea009c01300ce) (w 0xbe000800d05b2 0xbc002cb710009 0x4009802f80f6 0x2dc45d04035801a)))) (q (q (q (w 0xde41188a501fe 0x34009805f006a 0x11e5ab800c806b 0x136418b807b000a) (w 0xb1a002c001001a 0x227c23a888f092e 0x1441188a516e2 0x160068013000e)) (q (w 0x17c01a8015006d 0x560068013000e 0xbe0068001005d 0xec44f8475111d) (w 0xbc41188a516e2 0x1c00280150022 0x160068013073e 0x2fd40d082f914d9))) (q (q (w 0x3cc1b7865301b6 0x50c27788cf0b22 0x20b401f87c1116a 0x46006847b015e) (w 0x209a00ac0450019 0x2dc400a87ab17fe 0xe7c02f8011001a 0x329445a4015801a)) (q (w 0x11ec416803f108a 0x20fa017c00d004a 0xd6006881708ea 0x540178b710152) (w 0x56003839f004a 0x1c00a80811149 0x1ea002c0050026 0x454000800d08ea))))) (q (q (q (q (w 0x11ec03d4015800e 0x220400a881e804b 0x26a002c013000a 0x29bc30e85c905f2) (w 0x4a402140158b22 0x124c06080730992 0x50445d402f94be 0xde00681a900be)) (q (w 0x1f2c01dcafb0641 0x19e433e89550d7a 0x5743bb8243146a 0x133404284730272) (w 0x15340d480370f6e 0x208400d8891001e 0xe7c01783171132 0x52007c001001a))) (q (q (w 0x3cc00ac65311ae 0x17c45a82a50037 0x303c006847501ae 0xaa400d40378186) (w 0x10a00dc0d7116a 0x1afc19082f90992 0x3cc3be865b0486 0x214546813902ba)) (q (w 0xdc266801b16e2 0x17c06b847500de 0x3200dc001001a 0xec4df40379626) (w 0x194c32d89550d7e 0x5743b58243006e 0x2bc26680851512 0x10404988270812)))) (q (q (q (w 0x20944168b710996 0x1c017800f0036 0x3402e805f073e 0x16342b2400f8002) (w 0x1343da88df1402 0x126c01c82f900c2 0x2dc42a6850d0352 0x454441881f0046)) (q (w 0xe7c0078067000e 0x400680050026 0x20b401f88b4801f 0x341cf80350152) (w 0x1e8400a898c8037 0x7d406b84cd0f82 0x2dc42c8882d108a 0xbc15980070036))) (q (q (w 0x56006805f073e 0x4c00a80070015 0x3ea002c00f000a 0x2e006800100f6) (w 0x62007c4650009 0x344016401381ea 0x560078005002e 0x27a44ee837b095d)) (q (w 0x5e00680050a9e 0x4006807b10e1 0x160c02883828033 0x2c340158009009e) (w 0x340aa80e700fa 0x2a8c070801c8013 0x39c04c80090066 0x265bd80e302aa)))))) (q (q (q (q (q (w 0x90c51a89d70cf5 0x3fc3cd80090ef2 0xd2c2ad81a907de 0x17c44e889f1046) (w 0x30c400c8b7100f6 0x34002847b017a 0x132004c0470002 0x3430e88df05f2)) (q (w 0x24012883a8033 0x2f4614800d0002 0x32b40384009808e 0x400280470012) (w 0x1ee417f80168037 0x4a00ec8a104c2 0x7c3bc801d02aa 0x1c4312888f01ae))) (q (q (w 0x17400d854f0012 0x1400681a9008e 0x140048020803b 0x240388625003a) (w 0x2dc46468005008e 0x14023800900e2 0x11c004807102e2 0x18941cd401d800a)) (q (w 0x24038801b0006 0x14006801d008e 0x240388b71191a 0x207200dc005008e) (w 0x2441288210a7a 0x34002801b003a 0x1c45b88c8d0002 0x6e00280470012)))) (q (q (q (w 0x1406b84ef0d19 0x1640a889f6803b 0x1400680d70896 0x1db43b180128043) (w 0x42400e87ad0042 0x20ec40b80d70d0a 0x20fc41e853d106a 0x2441c804716e2)) (q (w 0x400680050036 0x224462b80028027 0x4c0238009017a 0xe0008005001a) (w 0x22a423a8c5710e5 0x4c02380bd16e2 0x6e00680010006 0x4c02380bd18ad))) (q (q (w 0x3429e80048047 0x215c0a08016804b 0x1e543b9809f0f66 0x21dc06b8d1b003e) (w 0x6a402e80130046 0xc00d80250a9e 0x14023800900e2 0x278c00d4013801a)) (q (w 0x5e002800d0006 0x4c00b802310e9 0x2094009c04716e2 0x34001853d0002) (w 0x4c011881d000a 0x11c5b88013104e 0x9401188348007 0x11c5b8883f107a))))) (q (q (q (q (w 0x400480031072 0x2843298c668007 0x59c067858d0f02 0x35845dc87c10032) (w 0x6a444c800b0932 0x1c025850d0a9e 0xc006839f010e 0x6ec11d80d28013)) (q (w 0xee418786c304ca 0x7401087c10f02 0x21c00480070a5e 0x4e0068003073e) (w 0x94418683df0079 0x59422082650a0e 0x6001800105ca 0x4fc4f683390e35))) (q (q (w 0x1f04000828500b2 0x11ec025854f0352 0x59400480d700ea 0x1c00988a505ca) (w 0x34001839f010e 0x9a000c005001e 0x4c4528001061e 0xc1cf8087000e)) (q (w 0xa41424001801a 0x543e08299061e 0x4c4528001058a 0x1c004847b01ae) (w 0x3c001839f010e 0xc43864001800a 0x2c2d784ef0286 0x1c042c887c1114a)))) (q (q (q (w 0x1c45a8ca5059e 0xc1cf80870002 0x2605480028003 0xb942138d830021) (w 0x36d422587a108aa 0x2c1a5855b00be 0x4025887b114a 0x340028003000e)) (q (w 0x3462005c0030152 0x1f04067806d0116 0x1c43d8aed14ca 0x34005804b0002) (w 0xa2002c003000a 0x4ec3c087c1061e 0x143d08657028e 0x1c43d805f0016))) (w 0x3c001804b0002 0x20b2000c009001a 0x48001000e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h91 h92 h110 h111 h116 h120 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4036,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1103 85),(R u110 (R u101 Z1940 101) 110),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z293,Z4115,Z293,Z293⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3515⟩,⟨Z647,Z1565,(R (R Z2457 u44 44) u46 46),Z3722⟩,⟨Z903,Z1788,(R u120 Z2794 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4055 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),Z2011,(R u64 Z3276 64)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2261,Z3569⟩,⟨Z743,(R Z1627 u28 28),Z2586,Z3783⟩,⟨Z936,Z1819,(R u127 Z2852 127),Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R u120 Z2054 120),Z3338⟩,⟨(R Z506 u76 76),Z1512,(R u110 Z2359 110),Z3619⟩,⟨(R u12 Z783 12),(R u101 (R u65 Z1703 65) 101),(R (R Z2641 u116 116) u123 123),Z3841⟩,⟨Z992,Z1862,(R u121 Z2931 121),Z3978⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,(R u120 Z1226 120),(R u121 Z2109 121),Z3446⟩,⟨Z556,Z1538,(R u110 Z2378 110),Z3663⟩,⟨Z817,Z1754,(R u37 (R u21 Z2716 21) 37),Z3888⟩,⟨(R u21 Z1049 21),(R u101 Z1898 101),(R u121 Z2978 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u64 Z3162 64)⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,Z1339,(R (R Z2217 u111 111) u123 123),Z3522⟩,⟨Z671,(R u127 Z1583 127),(R (R Z2486 u111 111) u128 128),Z3756⟩,⟨Z921,Z1798,Z2798,Z3943⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1154,(R Z2035 u56 56),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩,⟨⟨(R Z429 u10 10),Z4141,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u21 Z1456 21),(R Z2272 u76 76),Z3577⟩,⟨Z756,(R u92 Z1638 92),(R Z2591 u116 116),Z3789⟩,⟨Z945,Z1834,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u56 56),Z2064,Z3373⟩,⟨(R u12 Z515 12),Z1517,(R u110 Z2366 110),Z3639⟩,⟨(R u12 Z789 12),Z1724,(R Z2646 u123 123),Z3861⟩,⟨(R Z1011 u28 28),(R Z1869 u116 116),(R u121 Z2939 121),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z183,Z4099,Z183,Z183⟩,(R u57 Z1239 57),(R (R (R Z2139 u10 10) u44 44) u46 46),Z3456⟩,⟨(R (R Z563 u76 76) u91 91),Z1542,Z2383,Z3675⟩,⟨(R Z824 u76 76),Z1760,(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),(R u121 Z2982 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4044,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u110 Z3201 110)⟩,⟨⟨(R Z352 u69 69),Z4125,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨(R u110 Z706 110),(R u127 Z1595 127),(R Z2537 u81 81),Z3760⟩,⟨Z926,Z1808,(R u127 (R u120 Z2837 120) 127),Z3947⟩⟩,⟨⟨⟨Z88,Z4065,Z88,Z88⟩,(R u85 Z1166 85),(R u120 Z2045 120),Z3321⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1484 85),(R u37 Z2287 37),Z3604⟩,⟨(R Z773 u111 111),(R Z1656 u128 128),Z2597,Z3811⟩,⟨Z957,(R Z1843 u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3968⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4083,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1217 120),(R u57 Z2076 57),Z3403⟩,⟨(R u12 Z519 12),Z1524,(R u110 Z2370 110),Z3649⟩,⟨(R u12 Z795 12),Z1729,Z2655,Z3866⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3995⟩⟩,⟨⟨⟨Z258,Z4105,Z258,Z258⟩,(R u57 Z1251 57),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3491⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1546,Z2391,Z3708⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,Z2770,Z3905⟩,⟨Z1076,(R Z1931 u46 46),Z3105,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4051 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R u92 Z1435 92),Z2254,Z3563⟩,⟨Z725,Z1609,Z2560,Z3776⟩,⟨(R Z930 u81 81),Z1814,(R u127 (R u120 Z2841 120) 127),Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u120 Z2049 120),Z3328⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,Z1501,(R u110 (R u101 Z2310 101) 110),Z3613⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3825⟩,⟨(R (R Z983 u81 81) u91 91),Z1851,(R u57 Z2926 57),Z3972⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4087,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1222,(R u121 Z2096 121),Z3436⟩,⟨Z528,Z1532,(R u110 Z2374 110),Z3656⟩,⟨Z807,Z1737,Z2662,Z3875⟩,⟨(R u92 Z1029 92),(R u101 Z1892 101),(R u121 Z2974 121),Z4003⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4109,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1288,Z2167,Z3508⟩,⟨Z634,Z1553,(R u64 Z2443 64),Z3715⟩,⟨Z897,Z1775,(R u120 Z2790 120),Z3909⟩,⟨(R u21 Z1081 21),(R u110 (R u101 Z1936 101) 110),(R Z3129 u63 63),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z295 u69 69),Z4116,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨Z648,Z1570,(R u110 Z2472 110),Z3724⟩,⟨Z904,Z1791,(R u120 Z2795 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4056 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2016,(R u64 Z3277 64)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2263,Z3570⟩,⟨Z744,(R u92 Z1633 92),(R Z2588 u116 116),Z3784⟩,⟨Z941,Z1822,(R u120 Z2888 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4074,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,Z2055,Z3339⟩,⟨(R Z507 u76 76),Z1513,(R u110 Z2361 110),Z3620⟩,⟨(R u12 Z784 12),(R u101 (R u65 Z1704 65) 101),(R (R Z2642 u116 116) u123 123),Z3854⟩,⟨Z993,(R Z1865 u116 116),(R u121 Z2932 121),Z3979⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,(R u120 Z1227 120),Z2112,Z3447⟩,⟨(R (R Z559 u76 76) u91 91),Z1539,(R u110 Z2379 110),Z3665⟩,⟨Z818,Z1755,(R u37 (R u21 Z2719 21) 37),Z3896⟩,⟨(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121),(R Z4018 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u64 Z3173 64)⟩,⟨⟨Z335,Z4121,Z335,Z335⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨(R (R Z694 u10 10) u46 46),Z1587,Z2488,Z3757⟩,⟨Z922,Z1799,Z2804,Z3944⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R Z2036 u56 56),Z3317⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1462 21),(R Z2273 u76 76),Z3578⟩,⟨Z761,(R u92 Z1643 92),Z2592,Z3791⟩,⟨Z946,(R Z1839 u44 44),(R u120 (R Z2908 u116 116) 120),(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u57 Z2067 57),Z3375⟩,⟨(R u12 Z516 12),Z1518,(R u110 Z2367 110),Z3641⟩,⟨(R u12 Z790 12),Z1726,Z2649,Z3862⟩,⟨(R Z1013 u28 28),(R Z1870 u116 116),(R u121 Z2940 121),Z3987⟩⟩,⟨⟨⟨Z186,Z4100,Z186,Z186⟩,(R u57 Z1242 57),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3458⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z1543,Z2386,Z3690⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,(R u101 (R u85 Z2745 85) 101),(R Z3902 u91 91)⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),Z3052,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4047,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u110 Z3204 110)⟩,⟨⟨Z365,Z4126,Z365,Z365⟩,(R Z1367 u59 59),Z2250,Z3547⟩,⟨(R u110 Z715 110),(R u127 Z1599 127),Z2541,Z3762⟩,⟨Z927,Z1809,(R u120 Z2838 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),Z2046,Z3322⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R u85 Z1487 85),(R u37 Z2291 37),Z3608⟩,⟨(R Z774 u111 111),Z1659,Z2604,Z3817⟩,⟨Z959,(R Z1844 u44 44),(R u57 Z2923 57),Z3969⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4084,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1218 120),(R u57 Z2080 57),Z3432⟩,⟨(R u12 Z520 12),Z1527,(R u110 Z2371 110),Z3651⟩,⟨(R u12 Z796 12),Z1732,Z2656,Z3868⟩,⟨(R u92 Z1020 92),(R u101 Z1889 101),(R u121 Z2944 121),Z3997⟩⟩,⟨⟨⟨Z261,Z4106,Z261,Z261⟩,(R u121 Z1268 121),(R u110 Z2144 110),Z3495⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1547,Z2395,Z3710⟩,⟨Z883,Z1771,Z2771,Z3906⟩,⟨(R u21 Z1077 21),(R u101 Z1932 101),(R u57 Z3111 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4052 u91 91),(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R u92 Z1438 92),Z2255,Z3564⟩,⟨Z727,(R u64 Z1610 64),(R Z2562 u58 58),Z3778⟩,⟨(R Z932 u81 81),Z1815,(R u120 Z2842 120),Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u120 Z2051 120),Z3331⟩,⟨⟨Z502,Z4157,Z502,Z502⟩,Z1506,(R u110 (R u101 Z2311 101) 110),Z3615⟩,⟨(R u12 Z778 12),(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3830⟩,⟨(R (R Z986 u81 81) u91 91),Z1853,(R u57 Z2927 57),Z3973⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4088,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1223 120),(R u121 Z2100 121),Z3437⟩,⟨Z531,Z1533,(R u110 Z2375 110),Z3658⟩,⟨Z811,Z1750,Z2663,Z3876⟩,⟨(R u92 Z1032 92),(R u101 Z1894 101),(R u121 Z2975 121),Z4006⟩⟩,⟨⟨⟨Z284,Z4111,Z284,Z284⟩,Z1293,Z2170,Z3509⟩,⟨(R Z642 u5 5),Z1554,Z2444,Z3716⟩,⟨Z898,Z1782,(R u120 Z2791 120),Z3910⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),(R u127 (R u121 Z3132 121) 127),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),Z1958,(R u121 Z3150 121)⟩,⟨⟨(R Z298 u69 69),Z4117,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1325 92),(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨(R Z666 u69 69),(R Z1577 u63 63),(R u110 Z2474 110),Z3752⟩,⟨Z906,Z1796,Z2796,Z3940⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4057 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1143 21),Z2022,(R u64 Z3280 64)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1447,Z2266,Z3572⟩,⟨Z747,Z1635,(R Z2589 u116 116),Z3786⟩,⟨Z943,Z1825,(R u120 Z2889 120),Z3961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1204 u56 56),(R u120 Z2056 120),Z3341⟩,⟨Z512,Z1515,(R u110 Z2362 110),Z3632⟩,⟨Z786,Z1712,(R (R Z2644 u116 116) u123 123),Z3858⟩,⟨Z999,(R Z1867 u116 116),(R u121 Z2933 121),Z3981⟩⟩,⟨⟨⟨Z177,Z4097,Z177,Z177⟩,(R u120 Z1228 120),Z2117,Z3452⟩,⟨(R (R Z561 u76 76) u91 91),Z1540,(R u110 Z2380 110),Z3668⟩,⟨Z819,Z1757,(R u37 (R u21 Z2720 21) 37),Z3897⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,(R u121 Z2980 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R (R Z1364 u28 28) u59 59),(R Z2220 u123 123),Z3539⟩,⟨(R (R Z696 u10 10) u46 46),(R u127 Z1588 127),(R u57 Z2490 57),Z3758⟩,⟨Z924,Z1800,Z2806,(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),Z2042,Z3318⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),(R Z2275 u76 76),Z3579⟩,⟨Z767,(R u92 Z1644 92),(R Z2593 u116 116),Z3792⟩,⟨Z954,(R Z1840 u44 44),(R (R u120 Z2909 120) u128 128),Z3966⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R u57 Z2070 57),Z3395⟩,⟨(R u12 Z517 12),Z1519,(R u110 Z2368 110),Z3644⟩,⟨Z792,Z1727,Z2650,Z3863⟩,⟨(R Z1014 u28 28),(R u37 Z1873 37),(R u121 Z2941 121),Z3990⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4103,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1245 57),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3460⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z1544,Z2387,Z3692⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,(R u101 (R u85 Z2746 85) 101),Z3903⟩,⟨(R u85 Z1066 85),(R u37 Z1912 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u101 Z1987 101),(R Z3206 u128 128)⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,(R u92 Z1431 92),Z2251,Z3550⟩,⟨Z718,(R Z1600 u91 91),Z2551,Z3763⟩,⟨Z928,Z1811,(R u120 Z2839 120),Z3949⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4067,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),(R u120 Z2047 120),Z3325⟩,⟨⟨Z491,Z4151,Z491,Z491⟩,Z1496,(R u37 Z2294 37),Z3610⟩,⟨(R Z775 u111 111),(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3820⟩,⟨Z969,Z1845,(R u57 Z2924 57),Z3970⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4085,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1219,(R u57 Z2083 57),Z3433⟩,⟨(R u12 Z521 12),Z1529,(R u110 Z2372 110),Z3652⟩,⟨Z805,Z1734,Z2657,Z3872⟩,⟨(R u92 Z1026 92),(R u101 Z1890 101),(R (R u121 Z2945 121) u123 123),Z3999⟩⟩,⟨⟨⟨Z262,Z4107,Z262,Z262⟩,(R u121 Z1271 121),(R u110 Z2154 110),Z3500⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1549,(R Z2406 u63 63),Z3712⟩,⟨Z894,Z1773,(R Z2776 u56 56),Z3907⟩,⟨(R u21 Z1078 21),(R u110 (R u101 Z1933 101) 110),(R u57 Z3112 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4053 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2257,Z3566⟩,⟨Z734,(R u64 Z1616 64),(R Z2563 u58 58),Z3780⟩,⟨(R Z933 u81 81),Z1817,(R u127 Z2849 127),Z3953⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2052,Z3335⟩,⟨⟨Z504,Z4158,Z504,Z504⟩,Z1507,(R u110 Z2356 110),Z3617⟩,⟨Z781,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3833⟩,⟨(R (R Z988 u81 81) u91 91),Z1855,(R u57 Z2928 57),Z3974⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,(R u120 Z1224 120),(R u121 Z2102 121),Z3439⟩,⟨Z532,Z1536,(R u110 Z2376 110),Z3660⟩,⟨Z812,Z1752,Z2667,Z3879⟩,⟨(R Z1038 u116 116),(R u101 Z1895 101),(R u121 Z2976 121),Z4011⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,(R (R Z1310 u28 28) u58 58),Z2188,Z3512⟩,⟨(R Z644 u5 5),Z1558,(R u64 Z2445 64),Z3718⟩,⟨Z899,Z1785,(R u120 Z2792 120),Z3911⟩,⟨(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z3137 121),(R Z4034 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u37 Z1959 37),Z3158⟩,⟨⟨Z331,Z4118,Z331,Z331⟩,(R u92 Z1328 92),Z2205,Z3521⟩,⟨(R Z669 u69 69),Z1582,(R u110 Z2476 110),Z3754⟩,⟨Z908,Z1797,Z2797,Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4058 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2029,(R u64 Z3283 64)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1449 21),(R Z2271 u76 76),Z3574⟩,⟨Z749,(R u92 Z1637 92),(R Z2590 u116 116),Z3787⟩,⟨Z944,Z1828,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u56 56),(R u120 Z2057 120),Z3351⟩,⟨(R u12 Z513 12),Z1516,(R u110 Z2365 110),Z3635⟩,⟨(R u12 Z788 12),Z1723,(R (R Z2645 u116 116) u123 123),Z3859⟩,⟨(R Z1010 u28 28),(R Z1868 u116 116),(R u121 Z2934 121),Z3983⟩⟩,⟨⟨⟨Z180,Z4098,Z180,Z180⟩,Z1235,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3454⟩,⟨(R (R Z562 u76 76) u91 91),Z1541,(R u110 Z2381 110),Z3670⟩,⟨Z823,Z1758,(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),(R u121 Z2981 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u110 Z3192 110)⟩,⟨⟨(R Z347 u69 69),Z4124,(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2221 u111 111) u123 123),Z3545⟩,⟨(R (R Z697 u10 10) u46 46),(R u127 Z1589 127),(R u121 Z2516 121),Z3759⟩,⟨Z925,Z1801,(R (R Z2830 u56 56) u63 63),Z3946⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4063 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u120 Z2043 120),Z3319⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1481 85),Z2276,Z3602⟩,⟨(R Z772 u111 111),(R u92 Z1649 92),Z2594,Z3810⟩,⟨Z956,(R Z1842 u44 44),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3967⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,Z1216,(R u57 Z2074 57),Z3401⟩,⟨(R u12 Z518 12),Z1520,(R u110 Z2369 110),Z3645⟩,⟨(R u12 Z794 12),Z1728,Z2651,Z3864⟩,⟨(R Z1015 u28 28),(R u37 Z1882 37),(R u121 Z2942 121),Z3993⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4104,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u57 Z1248 57),(R (R (R Z2142 u10 10) u46 46) u58 58),Z3488⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1545,Z2389,Z3707⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2753,Z3904⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1915 37),(R (R (R Z3099 u116 116) u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4050 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z396,Z4128,Z396,Z396⟩,(R u92 Z1433 92),Z2252,Z3551⟩,⟨Z724,Z1606,Z2557,Z3764⟩,⟨Z929,Z1813,(R u127 (R u120 Z2840 120) 127),Z3950⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2048,Z3327⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,Z1500,(R u110 (R u101 Z2307 101) 110),Z3612⟩,⟨(R Z776 u111 111),(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3823⟩,⟨Z972,Z1849,(R u57 Z2925 57),Z3971⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4086,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1221 120),(R u121 Z2093 121),Z3434⟩,⟨(R u12 Z522 12),Z1530,(R u110 Z2373 110),Z3653⟩,⟨Z806,Z1735,Z2661,Z3874⟩,⟨Z1027,(R u101 Z1891 101),(R u121 Z2973 121),Z4001⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4108,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1282 u81 81) u91 91),(R u110 Z2156 110),Z3505⟩,⟨Z618,Z1552,Z2435,Z3713⟩,⟨Z896,Z1774,(R Z2777 u56 56),Z3908⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),(R u57 Z3124 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4054 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R Z2009 u111 111),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2260,Z3568⟩,⟨Z740,(R u64 Z1622 64),(R Z2565 u58 58),Z3782⟩,⟨(R Z934 u81 81),Z1818,(R u127 Z2850 127),Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1193,(R u120 Z2053 120),Z3337⟩,⟨⟨Z505,Z4165,Z505,Z505⟩,Z1511,(R u110 Z2358 110),Z3618⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1698 65) 101),Z2639,Z3835⟩,⟨Z989,Z1857,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3975⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4090,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1225,(R u121 Z2106 121),Z3443⟩,⟨Z551,Z1537,(R u110 Z2377 110),Z3661⟩,⟨Z813,Z1753,(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨(R u21 Z1045 21),(R u101 Z1896 101),(R u121 Z2977 121),Z4013⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3514⟩,⟨Z645,Z1559,(R u64 Z2455 64),Z3721⟩,⟨Z901,Z1787,(R u120 Z2793 120),Z3913⟩,⟨(R u21 Z1086 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z3138 121),Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
