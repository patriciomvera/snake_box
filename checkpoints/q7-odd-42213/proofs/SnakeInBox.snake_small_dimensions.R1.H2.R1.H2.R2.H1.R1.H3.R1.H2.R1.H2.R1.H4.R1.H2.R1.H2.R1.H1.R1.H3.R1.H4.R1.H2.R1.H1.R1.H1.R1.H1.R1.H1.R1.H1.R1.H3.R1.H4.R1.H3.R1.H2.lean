import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607917) (lf 6510338139) (lf 3211601)) (node (lf 2951695233922430500872) (lf 139101174472891) (lf 16175145129) (lf 123156577386536)) (node (lf 12550627475) (lf 1044953874766004360) (lf 1876149) (lf 12550627475)) (node (lf 26391030824968) (lf 990910679573102740) (lf 3162391) (lf 26391030824968))) (node (node (lf 11074084997) (lf 32988905898004) (lf 53332622934096) (lf 3342691)) (node (lf 29138736029701) (lf 105565935583406) (lf 132507057823949) (lf 131954281152576)) (node (lf 1297089473536073744) (lf 15906480325) (lf 68727664902204) (lf 1297089473536073744)) (node (lf 3288703013) (lf 16711885015) (lf 3326245) (lf 3288703013))) (node (node (lf 11208302727) (lf 16711622825) (lf 59930162274341) (lf 105562780467216)) (node (lf 12147925125) (lf 9445602263833815416992) (lf 132507191861423) (lf 125359358771296)) (node (lf 55528894341157) (lf 16040714439) (lf 141304224686273) (lf 55528894341157)) (node (lf 4228243495) (lf 8255152219) (lf 3195187) (lf 4228243495))) (node (node (lf 84122371432581) (lf 4501284810151336230938) (lf 130857454854310) (lf 138548666662936)) (node (lf 18143619768341) (lf 1468229558850871302) (lf 9445818463007429755056) (lf 18143619768341)) (node (lf 56627600613383) (lf 16175079633) (lf 3318163) (lf 56627600613383)) (node (lf 35737416605737) (lf 12839366271999406669900) (lf 3195205) (lf 35737416605737)))) (node (node (node (lf 1106053) (lf 8855301943827497320616) (lf 6376087639) (lf 3178845)) (node (lf 3422724115) (lf 139101174472885) (lf 68727060930661) (lf 138549740404776)) (node (lf 12684894363) (lf 181425459019852) (lf 16711884985) (lf 12684894363)) (node (lf 8560118005452542083208) (lf 51682885648406) (lf 3293463) (lf 8560118005452542083208))) (node (node (lf 13221798021) (lf 12752191654) (lf 9445746397716005191888) (lf 3342701)) (node (lf 10182836929063844724740) (lf 35738356162593) (lf 1080994217999302828) (lf 123159530176596)) (node (lf 12953329809) (lf 1695823) (lf 68726725247036) (lf 12953329809)) (node (lf 7315234853) (lf 136904298930389) (lf 3309863) (lf 7315234853))) (node (node (lf 13355901063) (lf 101716973658265) (lf 59380406452260) (lf 126453501706256)) (node (lf 47830433718279) (lf 1459212463857246212) (lf 1974385) (lf 126459138850916)) (node (lf 10773348927599370608644) (lf 62128917192781) (lf 141303956119745) (lf 10773348927599370608644)) (node (lf 12819243183) (lf 14967087323) (lf 3178813) (lf 12819243183))) (node (node (lf 92919001391241) (lf 35738222026805) (lf 15638257893) (lf 1736788)) (node (lf 17593863946260) (lf 14430036103) (lf 811091) (lf 17593863946260)) (node (lf 11342766215) (lf 6107603027) (lf 3211529) (lf 11342766215)) (node (lf 35737416572945) (lf 15101305051) (lf 3342661) (lf 35737416572945)))) (node (node (node (lf 2483101701) (lf 1378133375302656018) (lf 123710025162959) (lf 3342685)) (node (lf 3025491222364862709779) (lf 12685058221) (lf 68727060930605) (lf 123157382692916)) (node (lf 990895282853200012) (lf 14631420108) (lf 8389615675) (lf 990895282853200012)) (node (lf 483373) (lf 999917878962077846) (lf 3178785) (lf 483373))) (node (node (lf 2617319431) (lf 12953526453) (lf 9445746397715736690848) (lf 3285391)) (node (lf 117108257235091) (lf 292768064666468384) (lf 62129856897071) (lf 136353669906516)) (node (lf 123708011454617) (lf 6375989319) (lf 8255168575) (lf 123708011454617)) (node (lf 15906250925) (lf 16711950553) (lf 3244331) (lf 15906250925))) (node (node (lf 13745036271621) (lf 136901614182553) (lf 61029808365607) (lf 98966247473176)) (node (lf 118207768879251) (lf 13758931077) (lf 508967238280806448) (lf 138553901154406)) (node (lf 125906229469349) (lf 12396716465226540220432) (lf 1157563658807279808) (lf 125906229469349)) (node (lf 12819226767) (lf 1810525) (lf 3326269) (lf 12819226767))) (node (node (lf 6198790635083801870468) (lf 68723839311925) (lf 132506789404841) (lf 1884262)) (node (lf 6789122479188201341064) (lf 14027382921) (lf 2072825) (lf 6789122479188201341064)) (node (lf 1035923583082487942) (lf 12470404365078758055954) (lf 3178765) (lf 1035923583082487942)) (node (lf 91880723694654925561987088) (lf 139103322218701) (lf 3293511) (lf 91880723694654925561987088)))) (node (node (node (lf 2483200005) (lf 33538661720085) (lf 53332690051153) (lf 3318163)) (node (lf 1220629) (lf 4362592303) (lf 13429734148748914294828) (lf 117660629778496)) (node (lf 53328528744465) (lf 6241755205) (lf 68727732019293) (lf 53328528744465)) (node (lf 1532077) (lf 14564384981) (lf 3195173) (lf 1532077))) (node (node (lf 4764917767) (lf 12953526441) (lf 1876069) (lf 3187075)) (node (lf 12147957909) (lf 9445602264933595545776) (lf 7449927727) (lf 126458199326806)) (node (lf 29139809902597) (lf 7449731087) (lf 8188051518) (lf 29139809902597)) (node (lf 1433647) (lf 9150593986187843240088) (lf 3211569) (lf 1433647))) (node (node (lf 9740061023700435124228) (lf 8254890043) (lf 60480052543526) (lf 123155503644696)) (node (lf 14429642899) (lf 1630279) (lf 9445818464107210014896) (lf 14429642899)) (node (lf 1026919682631049348) (lf 15101206733) (lf 3227907) (lf 1026919682631049348)) (node (lf 26941189333009) (lf 53332555767885) (lf 3309887) (lf 26941189333009))) (node (node (lf 13758472325) (lf 11658900736126696767532) (lf 16175145189) (lf 98967321215016)) (node (lf 7969822190145161576584) (lf 972891882010476680) (lf 2072805) (lf 7969822190145161576584)) (node (lf 26940786647049) (lf 50583239802948) (lf 3227925) (lf 26940786647049)) (node (lf 132504104607919) (lf 16980353237) (lf 3244363) (lf 132504104607919))))) (node (node (node (node (lf 155653) (lf 106114751733905) (lf 53332690001999) (lf 3244369)) (node (lf 6493974569610265067656) (lf 12685107381) (lf 16712016041) (lf 125355600674856)) (node (lf 14698111123) (lf 647245) (lf 1745077) (lf 14698111123)) (node (lf 92919941079177) (lf 1761367) (lf 3211543) (lf 92919941079177))) (node (node (lf 13221568645) (lf 846777897163456660) (lf 53332622934048) (lf 3178861)) (node (lf 46730922074117) (lf 1581121) (lf 139104396091597) (lf 136352327729216)) (node (lf 10805780625) (lf 14832738445) (lf 68727664771132) (lf 10805780625)) (node (lf 4094042157) (lf 14564384921) (lf 3211559) (lf 4094042157))) (node (node (lf 13355786375) (lf 16711622809) (lf 59380406698052) (lf 116557896908816)) (node (lf 14295408773) (lf 1613893) (lf 131957436235982) (lf 126458870415456)) (node (lf 55528894275589) (lf 1712209) (lf 141304224555201) (lf 55528894275589)) (node (lf 7449468967) (lf 6376087635) (lf 3227955) (lf 7449468967))) (node (node (lf 92919001325701) (lf 12819325083) (lf 127558852591782) (lf 1376296)) (node (lf 13745439023113) (lf 14430101703) (lf 1007715) (lf 13745439023113)) (node (lf 1324083581899038726) (lf 15101206673) (lf 3326211) (lf 1324083581899038726)) (node (lf 26941055115281) (lf 12839492374438441861196) (lf 3227973) (lf 26941055115281)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 6376054863) (lf 3195229)) (node (lf 5570207763) (lf 12953559213) (lf 62129722662989) (lf 105565196386356)) (node (lf 14832378011) (lf 1695949) (lf 1153058409375531192) (lf 14832378011)) (node (lf 8560118009301034123400) (lf 47834259308566) (lf 3326231) (lf 8560118009301034123400))) (node (node (lf 7231862348606289805445) (lf 12752191638) (lf 8302034753247350751392) (lf 3162479)) (node (lf 10182981059645083369476) (lf 35738221944865) (lf 1957999) (lf 125358553464916)) (node (lf 15100813457) (lf 5436465223) (lf 1153060608667254972) (lf 15100813457)) (node (lf 7315365933) (lf 123709622493337) (lf 3326247) (lf 7315365933))) (node (node (lf 13356032135) (lf 106115288604825) (lf 1062977070777794724) (lf 131951059927056)) (node (lf 1252013892092182534) (lf 1459221259950268420) (lf 62129856946225) (lf 131956697071716)) (node (lf 99517413531813) (lf 53331750395921) (lf 141303419248833) (lf 99517413531813)) (node (lf 12819226791) (lf 14832853147) (lf 3244349) (lf 12819226791))) (node (node (lf 10268844169) (lf 68723839311931) (lf 128108608659625) (lf 1753174)) (node (lf 13745371906056) (lf 15503777927) (lf 811059) (lf 13745371906056)) (node (lf 15503532199) (lf 5704933395) (lf 3227913) (lf 15503532199)) (node (lf 62126769446953) (lf 14832853205) (lf 3162439) (lf 62126769446953)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 123160269373646) (lf 3211615)) (node (lf 10134659219) (lf 16980091061) (lf 68726792429645) (lf 131953475846196)) (node (lf 990895282853150860) (lf 5436448837) (lf 1007707) (lf 990895282853150860)) (node (lf 483375) (lf 122060287959190) (lf 3244321) (lf 483375))) (node (node (lf 4764803079) (lf 12416622761) (lf 9445746396616225063072) (lf 3309935)) (node (lf 12147925139) (lf 35738289045536) (lf 7584211023) (lf 138552693194836)) (node (lf 1351717) (lf 7449731143) (lf 7449862207) (lf 1351717)) (node (lf 11611185293) (lf 15101272217) (lf 3309867) (lf 11611185293))) (node (node (lf 22541666164741) (lf 9150449853405299277976) (lf 56631493189671) (lf 105563317338136)) (node (lf 10268893319) (lf 15369674949) (lf 62129789599792) (lf 138554572243056)) (node (lf 99517413499013) (lf 15101206735) (lf 3162371) (lf 99517413499013)) (node (lf 16040583343) (lf 53332555817045) (lf 3211583) (lf 16040583343))) (node (node (lf 1207006484530044932) (lf 68723839311917) (lf 16712016103) (lf 1966192)) (node (lf 7969714099905612644488) (lf 14564253833) (lf 2040037) (lf 7969714099905612644488)) (node (lf 1384489) (lf 1744981) (lf 3260685) (lf 1384489)) (node (lf 91882494649641645491191824) (lf 15101305037) (lf 3342663) (lf 91882494649641645491191824)))) (node (node (node (lf 4630683653) (lf 32988906012708) (lf 53332690051105) (lf 3342687)) (node (lf 29138736029715) (lf 1432179870104240174) (lf 13429788193594314162220) (lf 123158187999296)) (node (lf 53330676293657) (lf 7315497029) (lf 68727732019261) (lf 53330676293657)) (node (lf 1532079) (lf 15101272279) (lf 3227941) (lf 1532079))) (node (node (lf 4765048839) (lf 12953526425) (lf 59930162520133) (lf 3219847)) (node (lf 14295441557) (lf 9445602264933595545760) (lf 13503521126143398363182) (lf 131955757547606)) (node (lf 55528894308389) (lf 4058707078566841466894) (lf 7382745150) (lf 55528894308389)) (node (lf 3288719399) (lf 1794139) (lf 3260721) (lf 3288719399))) (node (node (lf 92919001325703) (lf 4228341811) (lf 56631426072614) (lf 125354526933016)) (node (lf 14429642887) (lf 56630687948871) (lf 8892402629997261095088) (lf 14429642887)) (node (lf 1368103) (lf 16174948557) (lf 3252619) (lf 1368103)) (node (lf 62125695688745) (lf 68725987057749) (lf 3326271) (lf 62125695688745))) (node (node (lf 918828891648401540) (lf 11658900734477227950124) (lf 15638241449) (lf 105564391079976)) (node (lf 7969822190145161560200) (lf 1044949476048404616) (lf 2072789) (lf 7969822190145161560200)) (node (lf 26391030841380) (lf 50583239802900) (lf 3277077) (lf 26391030841380)) (node (lf 132503030849681) (lf 16980353229) (lf 3260747) (lf 132503030849681))))) (node (node (node (node (lf 155655) (lf 132504104607913) (lf 6510338135) (lf 3293521)) (node (lf 7674638256168252850316) (lf 106115557138605) (lf 9150666052579048063144) (lf 126455112319016)) (node (lf 119859250946194) (lf 745549) (lf 1135043460841767092) (lf 119859250946194)) (node (lf 101716168319113) (lf 52232641372183) (lf 3227927) (lf 101716168319113))) (node (node (lf 11074117765) (lf 12416508055) (lf 53332622835744) (lf 3195245)) (node (lf 46732801155093) (lf 35738356260913) (lf 139104396091565) (lf 138551351017536)) (node (lf 12953329817) (lf 15906480269) (lf 563017030879117372) (lf 12953329817)) (node (lf 7315267629) (lf 136903762043033) (lf 3227943) (lf 7315267629))) (node (node (lf 11208351879) (lf 106115288703145) (lf 59380406698020) (lf 117657408552976)) (node (lf 1237015) (lf 55531042086981) (lf 131957436039342) (lf 131956428636256)) (node (lf 10773132750418941878276) (lf 62128917192783) (lf 141303956250849) (lf 10773132750418941878276)) (node (lf 4228243471) (lf 8255168603) (lf 3309875) (lf 4228243471))) (node (node (lf 10268778629) (lf 104466222637210) (lf 1071984270166769830) (lf 1474612)) (node (lf 18143619768329) (lf 15503843527) (lf 1007699) (lf 18143619768329)) (node (lf 1324114368627269638) (lf 132506252353681) (lf 3350935) (lf 1324114368627269638)) (node (lf 62125695672361) (lf 12839492372788973043788) (lf 3260741) (lf 62125695672361)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 12913153249393756520526) (lf 3277149)) (node (lf 3422740499) (lf 139101174472877) (lf 62129722662957) (lf 116560312827956)) (node (lf 846764701211852940) (lf 1794253) (lf 1024123) (lf 846764701211852940)) (node (lf 8560118009301034107016) (lf 51682885550102) (lf 3195163) (lf 8560118009301034107016))) (node (node (lf 1105927) (lf 12349390998) (lf 9445746397716005191840) (lf 3211631)) (node (lf 10268876947) (lf 35738289143856) (lf 7584211047) (lf 126458065109076)) (node (lf 15101075617) (lf 6376005711) (lf 8255299679) (lf 15101075617)) (node (lf 3984766962290204639244) (lf 16711885013) (lf 3162411) (lf 3984766962290204639244))) (node (node (lf 1122313) (lf 136902151184553) (lf 1892455) (lf 1245208)) (node (lf 1252047976952643590) (lf 14295867589) (lf 62129789829200) (lf 138553766936676)) (node (lf 95119098552453) (lf 62128917192721) (lf 1157563659344281824) (lf 95119098552453)) (node (lf 11745419407) (lf 14967070875) (lf 3277117) (lf 11745419407))) (node (node (lf 11342585993) (lf 68723570860085) (lf 136905372803303) (lf 1835104)) (node (lf 17593863946248) (lf 127008023044231) (lf 679987) (lf 17593863946248)) (node (lf 15503581351) (lf 6107619411) (lf 3293449) (lf 15503581351)) (node (lf 62125695639569) (lf 16980353243) (lf 3211591) (lf 62125695639569)))) (node (node (node (lf 2483134469) (lf 33538661834773) (lf 122610177982670) (lf 3244383)) (node (lf 10403111059) (lf 1564735) (lf 68726792429613) (lf 138550545711156)) (node (lf 1318945) (lf 6241787981) (lf 1007675) (lf 1318945)) (node (lf 163831125229612) (lf 118761685827734) (lf 3326241) (lf 163831125229612))) (node (node (lf 1543626759) (lf 12416622745) (lf 6913040483) (lf 3342703)) (node (lf 14295408787) (lf 35738154827808) (lf 7584210991) (lf 123159664394326)) (node (lf 29140078370853) (lf 5302181903) (lf 8188182622) (lf 29140078370853)) (node (lf 15906218149) (lf 136904298930329) (lf 3326251) (lf 15906218149))) (node (node (lf 22541666230281) (lf 4228358203) (lf 61029808136231) (lf 116558433779736)) (node (lf 118207768879239) (lf 14295801989) (lf 62129655382064) (lf 118207768879239)) (node (lf 810742502202318980) (lf 16174948559) (lf 3187075) (lf 810742502202318980)) (node (lf 1450033) (lf 68725987057755) (lf 3244351) (lf 1450033))) (node (node (lf 9731940485) (lf 68723570810925) (lf 136904835915945) (lf 2031736)) (node (lf 7969822190145161576596) (lf 14027366537) (lf 2040021) (lf 7969822190145161576596)) (node (lf 26940786663461) (lf 51132995624981) (lf 3178773) (lf 26940786663461)) (node (lf 106114751783081) (lf 16980386013) (lf 3162443) (lf 106114751783081)))) (node (node (node (lf 4630814725) (lf 32988906012692) (lf 53332689952801) (lf 3228003)) (node (lf 46730922074131) (lf 12953575611) (lf 13429788191944442740780) (lf 125357211287616)) (node (lf 53330676293649) (lf 7315628109) (lf 68726792364093) (lf 53330676293649)) (node (lf 12483674284) (lf 136904298930391) (lf 3260709) (lf 12483674284))) (node (node (lf 2582715319200744800263) (lf 16711688377) (lf 59930162520101) (lf 1179664)) (node (lf 99516071190661) (lf 9445602264933595480224) (lf 132507192058063) (lf 136353804124246)) (node (lf 55528088969221) (lf 16040730831) (lf 141304224751857) (lf 55528088969221)) (node (lf 4228259887) (lf 6376104027) (lf 3326257) (lf 4228259887))) (node (node (lf 10268778631) (lf 4228341787) (lf 60480052314150) (lf 126454038577176)) (node (lf 963853893275631750) (lf 56630687883271) (lf 9445818464107209818288) (lf 963853893275631750)) (node (lf 25841275035655) (lf 132506252353741) (lf 3260675) (lf 25841275035655)) (node (lf 62126769446959) (lf 68725987057741) (lf 3350935) (lf 62126769446959))) (node (node (lf 26940249612297) (lf 106115557187765) (lf 16712081641) (lf 116559507521576)) (node (lf 155037179535378) (lf 1044953874094915720) (lf 2072757) (lf 155037179535378)) (node (lf 22542538801160) (lf 46734747664404) (lf 3293461) (lf 22542538801160)) (node (lf 106114751766697) (lf 1826911) (lf 3293515) (lf 106114751766697))))) (node (node (node (node (lf 141838207991812) (lf 132504104607889) (lf 6510338127) (lf 3162451)) (node (lf 1543675923) (lf 12953559221) (lf 1941613) (lf 131952670539816)) (node (lf 10805797013) (lf 745551) (lf 2039929) (lf 10805797013)) (node (lf 8560118009301034123428) (lf 51682885648454) (lf 3277079) (lf 8560118009301034123428))) (node (node (lf 11074183301) (lf 104465954029718) (lf 53332488618016) (lf 3309933)) (node (lf 46732801122309) (lf 35738356260897) (lf 132507057627309) (lf 117661971955796)) (node (lf 15100813465) (lf 8707854109071898083468) (lf 563017030879117372) (lf 15100813465)) (node (lf 4094009381) (lf 15101272277) (lf 3260711) (lf 4094009381))) (node (node (lf 11208417415) (lf 106115288703129) (lf 55531914428452) (lf 125353990062096)) (node (lf 47830433718291) (lf 55531042021381) (lf 131407076245678) (lf 138553498501216)) (node (lf 10773348923201055662084) (lf 53331750412305) (lf 141303956250817) (lf 10773348923201055662084)) (node (lf 7449600047) (lf 4501428942933745877018) (lf 3326259) (lf 7449600047))) (node (node (lf 11342520453) (lf 1548349) (lf 130857387475110) (lf 1572928)) (node (lf 18143619751945) (lf 15503909063) (lf 1007667) (lf 18143619751945)) (node (lf 11745435815) (lf 5839167571) (lf 3178761) (lf 11745435815)) (node (lf 35737416605713) (lf 139103322218715) (lf 3293509) (lf 35737416605713)))) (node (node (node (lf 1409359877) (lf 3959840787) (lf 123710025195735) (lf 3293533)) (node (lf 5570224147) (lf 16980123837) (lf 68727060930637) (lf 117659824472116)) (node (lf 990895282853200020) (lf 1794255) (lf 8389615707) (lf 990895282853200020)) (node (lf 385069) (lf 122060287959238) (lf 3326235) (lf 385069))) (node (node (lf 1543577607) (lf 12752044182) (lf 9445746397716005126304) (lf 3244399)) (node (lf 99516071190675) (lf 35738289143840) (lf 62129856897103) (lf 131955623329876)) (node (lf 123705863905425) (lf 7449747535) (lf 8255299647) (lf 123705863905425)) (node (lf 11879686309) (lf 14564368537) (lf 3195179) (lf 11879686309))) (node (node (lf 22541666164743) (lf 136902151184537) (lf 61029808365639) (lf 92369177608216)) (node (lf 10268893331) (lf 15369609413) (lf 62129789829168) (lf 131956831289446)) (node (lf 99517145063557) (lf 12396644407632502292496) (lf 1157563659344281792) (lf 99517145063557)) (node (lf 16040452263) (lf 122060556427418) (lf 3309885) (lf 16040452263))) (node (node (lf 11342651529) (lf 35738221977645) (lf 16175145191) (lf 1867876)) (node (lf 17593863929864) (lf 14027382981) (lf 67076786634802) (lf 17593863929864)) (node (lf 15503515783) (lf 5839151123) (lf 3326217) (lf 15503515783)) (node (lf 62126769446929) (lf 15101305045) (lf 3227975) (lf 62126769446929)))) (node (node (node (lf 4630618117) (lf 29140480991253) (lf 1843297) (lf 3293535)) (node (lf 84672462880915) (lf 4362592315) (lf 13429788193594314358860) (lf 116561118134336)) (node (lf 35736342700049) (lf 7315529805) (lf 2072701) (lf 35736342700049)) (node (lf 1433773) (lf 122060220711062) (lf 3178789) (lf 1433773))) (node (node (lf 2617434119) (lf 16711622837) (lf 194620404039779) (lf 3252619)) (node (lf 10268876933) (lf 7121298999747529801888) (lf 7449927759) (lf 125358687682646)) (node (lf 55528357437477) (lf 7449862223) (lf 8188182590) (lf 55528357437477)) (node (lf 15906218125) (lf 16711884953) (lf 3178801) (lf 15906218125))) (node (node (lf 9739988966106397196292) (lf 4094124083) (lf 60480052543558) (lf 117657945423896)) (node (lf 14429659287) (lf 1026937276964839556) (lf 132507192107185) (lf 14429659287)) (node (lf 1026915284316102788) (lf 132506252353743) (lf 3195139) (lf 1026915284316102788)) (node (lf 35737416622121) (lf 68725718605909) (lf 3277119) (lf 35737416622121))) (node (node (lf 13758505101) (lf 11658630518499585720364) (lf 15638257833) (lf 2064508)) (node (lf 7969822186296669536392) (lf 1044953874766020804) (lf 2039989) (lf 7969822186296669536392)) (node (lf 22542605918217) (lf 51132995510293) (lf 3195157) (lf 22542605918217)) (node (lf 132503030849705) (lf 14832804045) (lf 3195211) (lf 132503030849705)))) (node (node (node (lf 10000343173) (lf 29140413874196) (lf 53332555735073) (lf 3309923)) (node (lf 46732801122323) (lf 12953575599) (lf 139104396091621) (lf 126456722931776)) (node (lf 1297089471455625232) (lf 6241755149) (lf 68727664902236) (lf 1297089471455625232)) (node (lf 1417261) (lf 123709622509721) (lf 3309861) (lf 1417261))) (node (node (lf 10134560903) (lf 12416524441) (lf 55531981545509) (lf 98965710602256)) (node (lf 117108257235077) (lf 9445602264933327044768) (lf 132507192058031) (lf 138552827412566)) (node (lf 29140078338053) (lf 14966972615) (lf 141304224686305) (lf 29140078338053)) (node (lf 7449485359) (lf 6241869907) (lf 3162419) (lf 7449485359))) (node (node (lf 11342520455) (lf 3959840795) (lf 130857454854342) (lf 131951596797976)) (node (lf 1253401) (lf 1468220762757849094) (lf 9445818464106941382832) (lf 1253401)) (node (lf 56628003282983) (lf 123709085556881) (lf 3293443) (lf 56628003282983)) (node (lf 62125695688721) (lf 68725718556749) (lf 3178821) (lf 62125695688721))) (node (node (lf 2951623176328392572936) (lf 12953559227) (lf 136905372803241) (lf 117659019165736)) (node (lf 155037179789339) (lf 1044953874766020744) (lf 1876181) (lf 155037179789339)) (node (lf 26391030841352) (lf 50583239688212) (lf 3326229) (lf 26391030841352)) (node (lf 132503030833321) (lf 53332690034775) (lf 3342667) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5616d8403070d 0x3040a982910445 0x3040a782228daf 0x1b6e28685388db3) (w 0xde236ec3670711 0x14e236fc51f09ca 0x29410e46e189ca 0x1b961ee84228dc7)) (q (w 0xe22373c4ad0a6d 0xd9c1bd46e989da 0x104417183908dd7 0x169e31885a68ddb) (w 0x1abc359849f0d55 0x924123867a8ddf 0x1bce21a84568de3 0x19b237ac63b0bed))) (q (q (w 0x120c28546f78262 0x19ec23d869c8df3 0x8ec11f867a88f7 0x1bf617384628df7) (w 0x14d237fc2e70729 0x139429a47018a1a 0x19b2382c3870e07 0x143429b47078766)) (q (w 0x163631d858c8e13 0x1992385c47d0a15 0x7f40ce470d8172 0xb3616683808e1f) (w 0x14aa388c3610865 0x15842c44713893e 0x14ac27d86ee8ac3 0x1a2c12586788b13)))) (q (q (q (w 0x18642fe424b8de2 0x19e60ca83090b66 0x1c12377c1690459 0xae219ac3350672) (w 0xba400646f1840a 0x6542b285b48e0b 0x1c560b482268b6b 0x161238bc4eb088d)) (q (w 0x12b429d45858c6e 0xfac1fb83108e33 0x162e2b2858a87d7 0x6bc0ce471b8196) (w 0xfec251852a8e3b 0x1c7e0b382268947 0x1c8634881310d15 0x14aa391c1270cd9))) (q (q (w 0x144c29c4725890e 0x1ca627385388e4f 0xc42395c0ad0019 0x13b41be43ed87da) (w 0x16ce2d981948e5b 0x1cbe0fe814b0319 0x1cc609280b901f5 0x1cce092828f0581)) (q (w 0xb3239ac13b0441 0x2dc395473787ee 0x1cee03580f28e73 0x148239ec50d0a45) (w 0x4ec10d473f8a1a 0x1d0e05b80fa8e83 0x8723a2c405070d 0x1bd4316474789da))))) (q (q (q (q (w 0x1d2e25d87498612 0x16c43a6c6370ab1 0x4ec0bd474f800e 0x1c3a685f88ea3) (w 0x18dc2fc474d8612 0x1d5627184448ea7 0x111a1fdc3fb07d9 0x15942b147578276)) (q (w 0x15c431c85f48ac7 0x110a2b2c0730612 0x322b8c37909d2 0xd9c3a247598166) (w 0x1d76286851e8eb7 0x1d7e1b382d90e89 0xaea3b0c13b0891 0x9c415a4763853a))) (q (q (w 0x1d9e24885208ecb 0xdea3b2c1eb0ec9 0x1564003476989ca 0x8f428545598ab6) (w 0x1dae276837a8ab7 0x87a3b6c3db06f5 0x1014335476b8ed6 0x1dc613885228edf)) (q (w 0x147a3b9c5b50c69 0xa5429b47758636 0x1d3e3a781948eef 0x8723bcc0a50ed5) (w 0x1dc413880a509ce 0x16c62d881948ef7 0x1df61bd84e50a3d 0xc223bfc4e30885)))) (q (q (q (w 0x9f40ce45f98bf2 0xa44141819c84fb 0x1e06052821e8523 0x154e2aa8553000d) (w 0x15561ed80a50dd5 0x14343c1c4890a3d 0x1e1e2e9829a8f0b 0x1e2618485f70c76)) (q (w 0x1d7e173875f0cd5 0x1a623c5c4050845 0xa5c3b9478d847a 0x14d429c81c70976) (w 0x1e3e1a184248ee7 0x3ba3afc75f0cd1 0x13d43af47918142 0x1e4e27385228ebf))) (q (q (w 0x14342924795843a 0x124413a85208a4b 0xc2437a86128f2f 0x1bd603780fa8c27) (w 0x9f23ccc1e90569 0xa2c0ce427d850a 0xb0c1c0427f84fe 0xa2e2758444850b)) (q (w 0x13a422b479b843e 0x14d23cfc38b0f3b 0x66415047a1895a 0xa7c0ce47a3832e) (w 0x103c1c747a5853a 0x1ea606c83948f4f 0x147a3d5c0d90019 0x1ebe22187ad89c6)))))) (q (q (q (q (q (w 0x11623d8c4ad08b9 0x18ec2f047b3886a 0x124025822c8bc3 0xd061a084c48f6b) (w 0x1ede25b84b90cf1 0x3e23dcc1cb02e1 0x1ed43dc47bb8082 0x35c1ca822d0456)) (q (w 0x1ef625687b28f73 0x9fa3dfc4ad08ad 0x1f0615f82c1053e 0x7e40ce827f0ec5) (w 0x133a3b1c7c10402 0x138c22b47c1895a 0xfc41ac84328f87 0xd5c208843087e3))) (q (q (w 0x1f1e1f984328f8b 0x1f2620783e90859 0x14823a1c0650e85 0xa5436d47cb8912) (w 0x1f3e062822c8f9b 0x1f4607c801f01e9 0x1f4e2a2846d0a15 0xa7414f82010339)) (q (w 0x8a23eac2bb0582 0x8411147d782da 0x12b4356401f803e 0x72438e46af8d5e) (w 0x1f6602184628e3b 0x9f22b1c563000d 0xa7c13e47db83f2 0x8a23eec2c1057e)))) (q (q (q (w 0x72c11647df839e 0xbac17f47e18456 0x56c14a82268fc7 0x192a3f3c53b0fcb) (w 0x116a3f4c1eb03d2 0x11404147eb886a 0xa040ce40458082 0xec4385428d851a)) (q (w 0xc243a985e28fdb 0x1f6c3ea47538596 0x6cc0ab47db8fba 0xe6c37641b3804a) (w 0x1f762a287ec8ddb 0x1cba398c2470e61 0x145c2c4472f848a 0xcd620583348b13))) (q (q (w 0x1a2afc55f000d 0x157400345578aae 0x15762d68194800f 0x8420cac5af0329) (w 0x170410845ad8b86 0x17062e282108b5f 0x8422dfc5bf0421 0x17d418442118b8e)) (q (w 0x17162fb83088b87 0xc222e3c5fb0611 0x17fc18445f58bfa 0xdc630383708613) (w 0x10da2fbc61d086d 0x187c21b45fb8c42 0x160631c8580886f 0x18aa2f5c6390bd5))))) (q (q (q (q (w 0x18e42ae45fd8c72 0x16fe31c85be8abb 0xdc22e1c6390b85 0x18ec2bb43718c72) (w 0x166631d85988aef 0x18922ffc63b0c15 0x18ec2ab46078c76 0x65631d81948aaf)) (q (w 0x17122d7c63b0b5d 0x18dc2b545c58c76 0x15e631b85788ad7 0x16922cdc6370b35) (w 0x18dc2f145a58c6e 0x17be31b85ee8bc7 0x17da2d6c6370b59 0x18c42ce45f78c6e))) (q (q (w 0x179631885e48b3b 0x16ea2b9c6310ae5 0x18c400345bb8c62 0x171e31885c6800f) (w 0x15f22b6c6190ad9 0x18642f3457d8c32 0x17c630c85f08bcf 0x183a302c6190c09)) (q (w 0x186430b460b8c32 0x157e30c855e8c1f 0x176a2fac6190be9 0x17742d045db8bba) (w 0x163e2ee858e8b43 0x15ba2d5c5dd0b55 0x17742bf456f8bba 0x17462ee85d08aff)))) (q (q (q (w 0x16f22cac5dd0b29 0x177410845bd8bba 0x177609d879a8423 0x185e06980cf0019) (w 0x186609d87170435 0x1876106820b0e9d 0x187e110821d0272 0x118a0abc02102ad)) (q (w 0x1f9c3d9462182d6 0xc6c33c4625895a 0x111422381a50c57 0x18de14f82be8c63) (w 0x18e63e584e70e81 0x170c09e85df0591 0xad231dc4450886 0x6cc089471783d6))) (q (q (w 0x1eb4222479b8446 0xdac1b4874c8f5b 0x1fb61a484268fcf 0x13a41118133088d) (w 0x1fbe1bf83790132 0x1d3a3f8c72d0439 0x1c9a3f9c15f02c2 0xd2418447278802)) (q (w 0x172413d47f5868a 0x1fe609b87f78aba 0x1fee06680070b0d 0x12723fec231056d) (w 0x13ba3ffc5f50c4e 0xf4c1bc48018876 0xf4c20084229007 0x10fc0b2817a900b))))))) (q (q (q (q (q (q (w 0x202608d8666900f 0x15ea3f6c3d90fd9 0x4f4164480b800e 0x1efa406c443088a) (w 0x121c26647bf886a 0x176c28a829a901f 0x204e118822a9023 0x1d7240ac1290c79)) (q (w 0x2054160481787b6 0x15340f681d50462 0x109a40ac4170992 0x14343e5481987b6) (w 0x205614388149037 0x1a7434b8489102d 0x20560f588150d4a 0x157440bc5c904ed))) (q (q (w 0x1fd240fc259103b 0x109c28782590b6a 0x1eb2410c5290a3e 0x2052411c48907b6) (w 0x170c40b481589fa 0xd141a4850f04b2 0x4dc26a85290a3e 0x9661ed88230912)) (q (w 0xcdc21248258cde 0x209e3fa830909a6 0x13f410988250ced 0x18ea412c2a3102a) (w 0x1b6a31dc4e30a1e 0x4dc13b882984aa 0xb9c233815b02f6 0x177c40684350d5a)))) (q (q (q (w 0x10643fa85c30ba2 0x18ec3e5851f07aa 0x133c1a283490956 0x1acc355848909aa) (w 0x13f410982a3104a 0x96434e4825902a 0x71c410482b8236 0x96409b84cf0566)) (q (w 0x20b61ed88230912 0x84c33b882b0cde 0x20841ea88269057 0x9cc1a481c70b6a) (w 0xacc26a84cf04d6 0x1a5c244811b056a 0x209441586b30d56 0x147a40ac4fd102a))) (q (q (w 0x14da40fc529103e 0x20862fa85b304aa 0xb2240ac5031029 0x20960c0844900a6) (w 0x9da414c8290b69 0x20a40c981c70566 0x17442ef8825026e 0x107c20c88270b86)) (q (w 0x18ec3e5851f07aa 0x135426783450692 0x1444291441f8912 0xf6c28186a68c77) (w 0x7ac0ed81e5103e 0x207e35b84890426 0x107c416811b04b1 0x205435b86bf103e))))) (q (q (q (q (w 0x1eaa12cc4fd0426 0x6fc29b441f81b6 0x8c43f747ab837a 0x6f40df853a8fdf) (w 0x18062e28600902b 0x13c076803702f9 0x209627e8676903f 0x7cc24d86070b71)) (q (w 0x20a60d28317104f 0x20ae2e186230935 0x12ec29a482d834a 0x18c42718435105f) (w 0x18b40f981910342 0x16da418c5c50b72 0xd42419c1f30aba 0x69424d48358c02))) (q (q (w 0xb242b185e8906f 0x6c07748398036 0x3342c583089077 0x16b42d8483d903e) (w 0x12ec29b483f84b6 0x7cc2de83089083 0x147c3d581a30926 0x143439e8401080e)) (q (w 0x211612b84ee9087 0x210e08d81191085 0x1004213832d1069 0x211e286851f0926) (w 0x208421e845b0975 0x33440f80370072 0x15407780ed013a 0x1cf40d187ab108e)))) (q (q (q (w 0x17d431985c70b0e 0x143428f84930802 0x2aa410c427065a 0x15d42c380cd0002) (w 0x3b404385c30b8e 0x84c423805501de 0x124c2008427065a 0x964410850d0a3e)) (q (w 0x211e0d185289043 0xb142b84849892a 0x9ac31d484b8926 0x124c18987ae909b) (w 0x202e40580aa8f5f 0x209412c88431041 0x205412a88329043 0x46c08c873d0db6))) (q (q (w 0x209442488210846 0xe422d482184b2 0x6fc0dd87b29087 0x14c05180ee9093) (w 0x214621a8444909f 0xdec1bf82c50fcd 0x8c413e822290a7 0x215e19b845690ab)) (q (w 0x14c41d48598662 0x210e01b88429077 0x1a9242dc3130591 0x26442a885d89fa) (w 0xf64055485581de 0x7cc2dc85770b8a 0x3b407781b9010e 0x6840bc813d10aa)))))) (q (q (q (q (q (w 0x20aa2bbc2130266 0x18c42228191063a 0xc6418e84489057 0x64414d853690bf) (w 0x18cc3d581f30976 0x17d427185d70b7a 0x214422285c70612 0x106c2bb885f105a)) (q (w 0x15922bbc407077a 0x1fec01a807f063e 0x20f218fc087027a 0x3bc043831f10be) (w 0x15dc02a81e301da 0x106c20c83bd080e 0xefc0458370863f 0x2742a9408b86ea))) (q (q (w 0xce419983e5007a 0x10d425d8303060e 0x17f4075808b09de 0xce61188666807b) (w 0x96c01e80c50456 0x17fc29c8535052a 0x20cc2dc85b70a2a 0x5e40ba813d03e6)) (q (w 0x209a01ec8150342 0xce41144375834a 0x97404885568673 0x9760f988330b72) (w 0xb2404883d301fd 0x174c2c685e10aae 0x39412e81910536 0x5f4029804f01ce)))) (q (q (q (w 0x14e414a833902b6 0x112427584e309d2 0xf442f8375088a 0xf640a82590232) (w 0xcbc27784350975 0x22c29c8535107e 0x16dc28a80870bfa 0x7cc41980ed01de)) (q (w 0x205410981a102f2 0xf4c2f0885a8123 0xcbc25d88310c5a 0x1124271883b0a6a) (w 0x20a40488851088a 0x2462128315102a 0x21543f0823110b9 0x3fe02a80ed018a))) (q (q (w 0x1c9c29c84e31055 0x5f40ad822f052a 0x3b406280ff0266 0x10940488055068e) (w 0x208418f8815007a 0xddc221403d84b2 0xc744164091901a 0xa5c316884081ff)) (q (w 0x214427186790b8a 0x18a212ec85f088a 0x14d218fc8370b6a 0xa5c393433989c6) (w 0x1dca1bac31f01fe 0xdd4222885109c6 0x138c18f844486eb 0xcbc29d8535052e))))) (q (q (q (q (w 0x2421bac31506ea 0x145429b84bb086a 0x19e431685e3052e 0x1aca048c5c50bf2) (w 0x2441ec84498a06 0x3fc12e817901de 0x75c08d83bd080e 0x145429c409183c2)) (q (w 0xcbc19c4565852e 0x159418f86790886 0x140c359880506ee 0xc541ba817901de) (w 0x96427e8091084a 0x7840eb811b1042 0x140c34b403d807a 0x8c414382228123))) (q (q (w 0xce618e8442863f 0x210a1bac2e708bd 0x23c0754577886a 0x10f427783710116) (w 0x20cc12d82550a42 0x106c0f986db0b6e 0x1eac1ea83db0232 0x20ba045c1a10a1a)) (q (w 0x7cc03f8419068e 0x17f42b985bb00e6 0xd42bb85750af6 0x3bc043880b0156) (w 0x5e409e808b01da 0x1eac1ee83db0342 0xa1c3fe40358a1a 0x106c36d82950122)))) (q (q (q (w 0x1ce1ed81d5022a 0x5942d485610199 0x202c41d8447086a 0x5f407680ef010e) (w 0x1fe40f850d0f56 0x101c212832f0a69 0x12540d185208117 0x7cc02a807e8123)) (q (w 0x1cc04585c30b6e 0xf741ed8213006a 0x143404887ab07aa 0x2ac2e18574806b) (w 0x4f407680ef010e 0xa5c157407382f2 0x97433c851d00ff 0xd408d808b00e6))) (q (q (w 0xf541ee83db0426 0xd628680910f56 0x1ce28c843d09dd 0x32055c77f0a41) (w 0x140c33440298052 0x97621a84ee83e7 0x24624a87550121 0x96441080350079)) (q (w 0x23c1bd40358cde 0x694423403d813a 0x15ce045867886e3 0x163609e80530301) (w 0xaca2dcc3990dfd 0x13f422445bb8532 0xc7c09981808893 0x6722dec0ef0132)))))))) (q (q (q (q (q (q (q (w 0xa5429c45d783f2 0x7cc1ed88248bc3 0x2742ac86028bc7 0x13c02a885306a2) (w 0xc4c18b85708bfb 0xf14220851e8ae3 0x15643f385f906f2 0x6040bf803d006e)) (q (w 0xcb442785fd01da 0x9540e087f8807b 0xad4159818102fe 0xcb401e86a50bfa) (w 0x213c21384230ae2 0xd412c821309fa 0xc7a01ec1f30bc6 0x16f218fc1330132))) (q (q (w 0x108c2b8832d0bfa 0xd412c884f084e 0xf601e81f30bc6 0x95412cc4070a71) (w 0x15640d585cb04ee 0x13941b5851f0a46 0x13c073885306f6 0x16362c6811b0426)) (q (w 0x143428f84410fdd 0x20942c68181050e 0xd401e81f31012 0x145429b40358bc6) (w 0x16362558776807b 0x1b7a01ac0350cdd 0x12622dec313062e 0x12ea2e5c5f50c4e)))) (q (q (q (w 0x9cc3a745e38c6a 0x1fe135807e8bfb 0x180e0eb81e10b65 0x5b625f816d08c1) (w 0x1b7e17480db0729 0xde23aac5650cf1 0xd6c188477386d2 0x10042fa477786aa)) (q (w 0x10042fc477f880e 0xda440147e7880e 0x1fe61ed84228fdf 0x175a1a5c34b084d) (w 0x4a416045d78402 0x200e17183108ffb 0x147a042c1fb0109 0x8c17b41fb8a1e))) (q (q (w 0xb5c17b402385fe 0x1b9e28686e685ff 0xe42404c7a90019 0xd2405c2e901b6) (w 0x12243e0403589ee 0x207e42c8424901b 0x189a410c03b05bd 0x1264413c2cb0bce)) (q (w 0xcbc19584569053 0x51240fc81f1057 0x28c1bf482f8352 0x9c42904831858e) (w 0x157431184989077 0x1c2c380ca907b 0x211e2a3850a9083 0x10c21d6c3ad0e15))))) (q (q (q (q (w 0x12b4380470b86a6 0x215624484ce90a7 0x2bc42cc05d0019 0x216242dc0f501f2) (w 0x185c07a80f9015a 0x2f407d48598e86 0x175c31b486180ca 0x218e3ea8281051a)) (q (w 0x1f62432c0d701e9 0x35c1c940418082 0x218e2a088628fb3 0xe52030c06101f5) (w 0xfc07d486781ae 0x177c165403f81ea 0x1d7c22f48698aa6 0x1f7e0e987de90d7))) (q (q (w 0x14d2436c0a506f5 0xcd419d486f8966 0xcee0608758866b 0x1d661ea83ff0845) (w 0xdc613983710569 0xdea438c3610861 0x1c721e1c3bd0786 0x21ce16082bb04c6)) (q (w 0x13ba43ac2710c71 0xe6c21448778a1a 0xb541c0487986c2 0xd9421740c38186) (w 0xb9422f487b8a7e 0x10441a9842a90fb 0x220603280f290ff 0x3da441c28f0a55)))) (q (q (q (w 0x21cc111488580de 0x544122822290e7 0xbfe01182fe82a3 0xe52443c59b028d) (w 0x3e219fc393067e 0xd64215488980ba 0x22361b0842e9117 0xf3a169c2d30701)) (q (w 0xb9c232488f881e 0x1d9e13987669123 0x432449c1eb09a5 0x2e4087489580ea) (w 0xf6c1bc4897824a 0x226e1b083009133 0x3d244ec0d31111 0x14fc389489f824e))) (q (q (w 0x228611d88628e27 0x8b2451c2711035 0x10c43348a582d6 0x229e03780f88087) (w 0x49c07848a98766 0x40e08180969157 0xb5a456c271055d 0xbde17b80230642)) (q (w 0xc8605780bd0019 0xe2a0fac1f50e1d 0xef4184470f86ce 0x70c0b148af863a) (w 0x1be2458c45708b6 0x39421248b38482 0x22de08e863c916b 0x14aa45cc11b0c99)))))) (q (q (q (q (q (w 0x158a45dc28f0a82 0x223a45ec09f014e 0xd64188488f87ce 0x187410e48bf86a6) (w 0x230613a85228c3b 0x2102035c06b01e1 0x874110820d003a 0x11ac31048c386ee)) (q (w 0x1cc0d4883c918b 0x231e2918521063a 0x9d410d81a90a51 0x232e19582e09193) (w 0xe22377c0db0ddd 0x181431947038e06 0x14d404584bb06a2 0x46c2128423062a))) (q (q (w 0x15407748cd880a 0x10e02180f8919f 0x1e82468c3b70a15 0x14d2469c50d080a) (w 0x148246ac50d080a 0xf6c37548d78932 0x236e070838c91b3 0x49c388c3b30e21)) (q (w 0x1c96133872491bb 0x237e19281b70951 0x8fc37ac3b30de9 0x238e03780f091c3) (w 0x9e416585e50b99 0xa1604c82848b9b 0xf922f2c51309dd 0x46c21143e5862a)))) (q (q (q (w 0x13943a248e5880a 0x1352473c08b0656 0x142a474c31d062a 0x34437f48eb8742) (w 0x138419e84c691db 0x75439944d989b2 0x23b61d188ec91df 0x225a43fc39b10fd)) (q (w 0xf7c4254897850e 0x1f6e11887da9097 0x15c2048c1a10121 0xc543d74571862a) (w 0x16f61ef85bc8f5f 0x23c61e983d90611 0x44a3abc4350ead 0x23ce29588df91be))) (q (q (w 0x5f247ac143043d 0x10ca47bc161009e 0x12d42d948f986c6 0x83410585350abe) (w 0x1234220821f09ce 0x3b4043883891f7 0x31c1c448fd81de 0xfbc096843291ff)) (q (w 0x24062a58361074e 0x31c481c2db0e99 0x110a482c6dd070e 0xf5c1bc448b8916) (w 0x241e2b188690612 0x24261ef877506f1 0xde4291801b0bf9 0x15d405445fd86f6))))) (q (q (q (q (w 0x924471490b8aa6 0x243e0d08148921b 0x3d2030c0bd00c1 0x108a057c0d1015e) (w 0xfcc21740d18ede 0x70c269491186ba 0x139443749138376 0x245605285dc90df)) (q (w 0x12e023804b0721 0x14d21c8c2e70f4d 0xb823d3c5130812 0x102c33c49178be6) (w 0x82c37149198812 0x109418a84228dc7 0x2476138873c9237 0x247e02d81690315))) (q (q (w 0x19e2490c46906e9 0x109448d883503ce 0x1adc09d867e83cf 0x6d40d784da9247) (w 0x136e2a98566835f 0x157c2cf492580b2 0x16940b14927828e 0x102c29d49298b62)) (q (w 0x24b6202853a9257 0xe4a094c1290579 0x4ec10f492f81b2 0x24ce11a87e09263) (w 0x24d62e1860907c1 0x86c10e8019124d 0x21861238860924f 0x12cc29a832d0999)))) (q (q (q (w 0x1cee1d1873a926f 0x17e249cc0871215 0x12ea49dc40307fe 0xebc1c0493d837e) (w 0x142a05fc2d5017e 0x101436d493f88e6 0x17e42f782e09283 0x251609d876a9287)) (q (w 0xd3a4a3c0a501d5 0x124433c46018c02 0x252604d88388923 0x245a2adc4730ab5) (w 0xdbc27749178ac6 0x11e02387ba9297 0xe2a3ddc23b10c9 0x6ac22248659082))) (q (q (w 0x9bc2da494d834e 0xf6c3bd494f84d2 0x9ac139867892a3 0x136e26d805692a7) (w 0x16c24aac11b0565 0xf5c28f49578b36 0x27c42049598a1e 0x25761ed891c92b7)) (q (w 0x2142258c4b10cf1 0x157c2d4495f8912 0x258e1ea87b692c3 0x25224b2c13b10a1) (w 0x23c2774949814a 0x25a6105821a92cf 0x25ae20384b70a69 0x5f23b9c3d70ee5))))))) (q (q (q (q (q (q (w 0xe14458496d88aa 0x3aa4b7c4350aee 0x111a4b8c0c7013a 0x1faa09ec13d058e) (w 0xc224b9c16105ba 0x2943f849758816 0x25e614b803c92ef 0x25ee195886f070d)) (q (w 0x25f618485950241 0x6024bfc2550e11 0x6543c3498181ce 0xcb425984d28f0f) (w 0x26161b1842a9307 0x5fa4c0c4411301 0xef428f49878382 0xf543fa49898a1e))) (q (q (w 0x158a4c5c423084a 0x15624c6c0c70192 0x9b4290498f80a6 0x264e33c89918a22) (w 0x22b24cac1a30cf1 0x18341f148ad8236 0x183620585c78b8e 0x171a4cbc3a70855)) (q (w 0xd8c21749998632 0x147c18a84cc9337 0xa5c2d9499d891e 0xd9c484499f8532) (w 0x26861d980f49213 0x220a4d1c3330611 0x2432441c54307ea 0x138c22c49a58172)))) (q (q (q (w 0x26a625687a1134f 0x26ae2ae85c904f1 0x11621a5c3dd0695 0x22124d6c1c1038e) (w 0xd0c17c48858746 0x229e1d188a6935f 0xb844d8c33309a5 0x3242ab85ed1196)) (q (w 0xd9c36e8387018e 0x13c06480ea9367 0x26de01d817e936b 0xe2c4dcc2e10066) (w 0x171418485ed131a 0x26f61e189831377 0xe1c4dfc0391271 0x26ca4e0c3670dba))) (q (q (w 0xdec1be8319137a 0x12d440349b386ce 0x23428987a709de 0x17cc2ab85c50b56) (w 0x201e01c89b90bda 0xe1c403897b1361 0x26c64a1838a92f7 0x26f636e83310715)) (q (w 0x70412a81a70b65 0xad40bf81810abe 0x38407180c90566 0x5240d382b49387) (w 0x27160bf817b01ce 0x26342b182dd0715 0x5fc017870e938f 0x24aa387c16105ba))))) (q (q (q (q (w 0xb2c3a985e7133e 0x96c12b82ac9393 0x22bc22149cb8b82 0xf142fc82c506f2) (w 0x270c36e838b0662 0x13bc04e80a306ce 0x271c2af85591396 0x1c3c04e80a306ce)) (q (w 0x146c42849cd886a 0x272c13d814509de 0x9544a6859f0b9e 0x15dc15982b50abe) (w 0xf1a0a2c43501c2 0xce41bc425f84be 0x10242b24339858a 0x1ecc25b85b30612))) (q (q (w 0x18a441b885102ea 0x75c0f089c70abe 0x3844de417592e6 0xf5c12d85f9055e) (w 0x1444426826b09de 0xd9c2af85590b66 0x13ba1e3c09d0146 0x272c1f1851b8782)) (q (w 0x20de4e3855f0c22 0xe2c1e183310b8d 0x84c41b80c70dba 0xdf4163837b0632) (w 0x20de4b9843506ce 0xc2448282db10ad 0x214242bc367138e 0x57c0bb8679092a)))) (q (q (q (w 0x5ec09b87b682ef 0x13bc10781770f66 0xe2c19884350a1a 0x215c06389710dba) (w 0x25cc21a836707ae 0xdec18c883702ef 0x20de1b3837d058e 0xe1c4dec3330e01)) (q (w 0xf5c4dd89cf8816 0x274e08b805893a3 0xf0c198882d10a1 0x25c436e838b02f2) (w 0xdec18c8175018e 0x20b61b3837d058e 0x18c428c820f09dd 0xe2c0bc833110a2))) (q (q (w 0x215c06389710dba 0x10d44b9882d07ae 0xdf4163837b0632 0x19c2318c1d706ce) (w 0x18c4338482d906e 0xf8a416c82d03d6 0xe1c4c683c30c22 0xdec1be83190716)) (q (w 0xd841dc483786ce 0xf8a4eac2fd05f6 0x18444dc89d7860e 0xcc44dd49d98be6) (w 0x27644c686dd0786 0xdec1be8319106e 0xcc44de49d986ce 0x2776205838693b7)))))) (q (q (q (q (q (w 0xdec18c89d113b1 0x11341b3837d058e 0xf8c18382e093a3 0x3244c685f30c22) (w 0xb644ea804d01d6 0x141c41b80df0706 0xdec18c82c306e6 0x11341b3837d058e)) (q (w 0x110429049d988de 0x16cc0b2851102fa 0xaac2ab855f0b46 0x25c407580ef0192) (w 0x277e0eb81e1058e 0xabc21d825b09dd 0x16cc288826b0a42 0xe2c06380e50abe))) (q (q (w 0x13402789d505b2 0x141c23789d913be 0xb0c06f838306e6 0x11341b3837d058e) (w 0x7ac33981d703c2 0x2332416c82d13a2 0x63c4a684e3086a 0x255415a825504f6)) (q (w 0x232c1c3427b8236 0x9ec318893b084a 0x1541bd83db0632 0x26342f9855901de) (w 0x324063855f0b9e 0xdf4163811b01d2 0x1b54478427b86ce 0x263413d81eb1366)))) (q (q (q (w 0xb1c1bd811b01d2 0x170a13dc36706fa 0x5dc4dd48cd8662 0xc64466860907c6) (w 0xd9c1be82c706f6 0x5de19883c304f6 0x13240bb86311285 0xd9c1be837b0632)) (q (w 0x18c602783310786 0x9ee109827b1059 0x198a416c98d12e9 0xf1c0ba427b84f6) (w 0x27340f581e103ae 0xd9c21a89730672 0x9ec04e80a30426 0xe2c02789b682eb))) (q (q (w 0x26e24d9c98d0ac6 0xd9c36e838b0662 0xd9c4d985f31386 0x16c24ddc09d0146) (w 0x24f401e49cd8aca 0x16c44cf840b13a3 0x15642af8635139a 0x132404e80a30ac6)) (q (w 0x16c24e6c1d703c2 0x14da4e8c62f13a2 0xc2449e833909c6 0xce42e249d98c6a) (w 0x12ec130862d09d6 0x16d407e803d0a2a 0x102407ec9d90b1e 0x3b419882a90556))))) (q (q (q (q (w 0x32402786dd0716 0x132404e8367139a 0x9864dd81d703c2 0x138c21e826b0a41) (w 0x5941e385b102fa 0x3242ac85570b46 0x78404e80a301c6 0xf5c42643c783ae)) (q (w 0x148a21ec5f90b62 0x27361eb858f8a1e 0x157c4e185650c05 0x28c36e89d98192) (w 0x13f436949df813a 0x5d413089bb03d6 0xf1c4e1426184f6 0xf1e425809d0146))) (q (q (w 0xaa415589cd01f9 0x10f42ac804f01da 0x26ec0f581e103ae 0x212c1e3838b0662) (w 0x274051836704c2 0x3f613d817513be 0x108c19583d30bf1 0xd9c21283871236)) (q (w 0x23c42b8842682eb 0x15640ba84031276 0x98608d80c9131a 0x148207ec0fd0cc5) (w 0xcc448b427b892a 0xbea1e3c09d0146 0x97c2e0443d890a 0xf5c28784ef09ce)))) (q (q (q (w 0x157c42b84fd0cee 0xd9c21a813d0672 0x1b7406480c70426 0x39440a898684bf) (w 0x14ec21285150536 0x39628b83e30a6a 0x392242c25b0b81 0x18441bd831901fa)) (q (w 0xc1c2ab85d3131a 0xb1c48b83330656 0x1b7406380c906fa 0x143e1b3838704be) (w 0x143c2b8c7010ced 0xdf416389170666 0x3240638367070e 0x592287c25f0dba))) (q (q (w 0x26ee0be81810376 0xc42072c33301c9 0x277e1f489c387e6 0x13f433b89bd122d) (w 0x32412f850f0146 0xd9c36e8387018e 0x10bc2a5843c84bf 0x106c4be443d86c6)) (q (w 0xe2c07480550662 0xf0c42b80c712e2 0x25cc12f80fd06f6 0xd9c21a8339027a) (w 0x27420488568a1f 0x25cc09e83390a1e 0xce612f8367086a 0xf8c41b88cd0c11))))))))) (q (q (q (q (q (q (q (q (w 0xdec1be83190786 0x13c075450f86ce 0xb8241bc98d0ac6 0x20dc2f6838b000a) (w 0x215e18485c5131a 0xdf418c83c30816 0xdf4163836706f6 0xa5438448cd86ce)) (q (w 0x25f601d817c92e3 0x2786064804f0716 0xe2c2d180e31375 0xd9c4f083c70aae) (w 0x205a1e3c09d0146 0x149c27782570b7e 0xf141bc8441087e 0x11043ae4817877a))) (q (q (w 0x1cc29049e386ee 0x12ec01e848504aa 0x4843d581ed0b66 0x278c1bc81370a1a) (w 0x26cc316817901da 0x17142fa8595131a 0x205c42580a30612 0x233404e83c7026e)) (q (w 0x101420583670426 0xce407e84fd0d4a 0xc7c1e340fd84be 0x97c19c80fd119a) (w 0x223447940fd8cc6 0x97e096854307ea 0x171a18fc60907c5 0x14ea19cc5170f4e)))) (q (q (q (w 0xf1e47885351022 0x5f40af84550672 0xb6c4348013003a 0xc641c380c9018e) (w 0x1b741b3837b06fa 0x182606388688673 0x205e18c862d8192 0x5f4234815b08c5)) (q (w 0x1a7c40b8013003a 0x1a741b3838705b2 0xdec1be8339111b 0x1a9219cc6dd06ce) (w 0x5f422a83390e02 0x22344348013003a 0xe1c36e80c9018e 0xd9c1bd837d0632))) (q (q (w 0x1154154853a8673 0x74427817d0302 0x16c2446c8690026 0x6040dd85a503c2) (w 0x4c00e817d1376 0x23360648565102e 0x188c46bc51111ad 0x23ce1eb85c30cf2)) (q (w 0x1482446c3191119 0xc1c1f189e38a22 0x17c424c82e1032a 0x7ac0f085ff0c0e) (w 0xaac0dd85a30b52 0x5f44dd81810236 0x205c009801d109e 0xdf418c8339111a))))) (q (q (q (q (w 0x31c1b3838706f6 0x1d7219cc6dd0192 0x22361ef83790636 0x63c0b24907920e) (w 0x26ec487814902fe 0x276606389d893cb 0x3f419c80a30cce 0x150c33643398dba)) (q (w 0xa2411882c113cf 0x75415183c70513 0x60408a815f08aa 0x4c00e884f02fa) (w 0x32406382db10d2 0xdf418c83870dba 0x3921e3c36706f6 0x175417088cb060e))) (q (q (w 0x16a42d285ff0be2 0x4c00e89bb0b46 0x1b7406483c7102e 0xdf418c82a3070e) (w 0x26ea072c36706f6 0x115419983090b56 0x5f433b83d70ae2 0x39440b8013003a)) (q (w 0x3241bd837d0632 0x3961b383870dba 0xb6c27e89070ced 0x157c2d1859f13ca) (w 0x39405180e30aae 0xe1c06380c90672 0x3f410983670dba 0x106c28b860c81c7)))) (q (q (q (w 0xce622884ee81cb 0x246412a8257007a 0x4840f681e311e6 0x102c28683090b2a) (w 0x6ec20d83670d4a 0x23cc18f40e581ca 0x784205831f8b86 0x106c07282ab03d6)) (q (w 0x740c0817d0376 0xc64304884f0026 0x3f41be83c3136a 0x396071836706f6) (w 0x26ec2d1840b0b89 0x1824009801d01ca 0xf0c4da837b0632 0xd9c1be80fd01c6))) (q (q (w 0x95c19c870881cb 0x143433c831f04aa 0x26ec09081ed03c6 0xd9c18485ab0b2a) (w 0x6040be81bb0836 0x45414486770816 0xa8c0c081d50836 0x4c00e884f01ca)) (q (w 0x38c1e180fd0c12 0xdec1be8319136a 0x14c3a940e586ce 0x3941c580eb0662) (w 0xdec1be83c30632 0x39607180fd06ce 0x19b2144c26b11ad 0xef44ba4339825a)))))) (q (q (q (q (q (w 0xf1c3048378878f 0x20921e3c0c906ce 0x158c1e38367111a 0x27405180e301fa) (w 0x27821e3c0e50192 0x16844d98563121e 0x145422a853688a3 0x243c30182a902fa)) (q (w 0x14c415645718b3e 0x114c0a484ef034e 0x15c40bf81811396 0xcc42af89170b3e) (w 0x7ac2cd89d08ae3 0x6840eb890f0552 0x15c416e89e11372 0x17cc1c5833101da))) (q (q (w 0x113c422457188a2 0x267c28a803d055e 0x13ba2ffc1e10c06 0x27144e5853108a6) (w 0x245c2cf85ff0566 0x15c402780e70abe 0x3f4051809d0cce 0xf1c1c583310426)) (q (w 0x15c607280e306ce 0x1404360825f0d99 0xc241ef825f850e 0xd9c109845107fa) (w 0xd9c1c58331077a 0x17fe051809d0132 0xb2c18d875d04bd 0x84c22885e907fa)))) (q (q (q (w 0x2642ff836706f2 0x5fa12fc0a3013a 0x97a228c17d121e 0x3941e38571080a) (w 0x21a2071c0fd01c6 0x38c33140e58632 0x3f6009886881c7 0x3ac19880130ea5)) (q (w 0x4c077425f8716 0x1b741e1825e878f 0xd9c1bd837d0632 0x17fe20487528ae3) (w 0x884105894d04f1 0x1d42306c68b0276 0x180c2e087a708aa 0x10d4277860d0aca))) (q (q (w 0xf8c18383c1122e 0x882306c55f0b9e 0x245409d888d8a3a 0x235e4de83089197) (w 0x32430688f387ae 0x18441bd837d0632 0x31c1b38387106e 0xdf436e88170dba)) (q (w 0x26aa306c36706f6 0x1e04110820b0346 0x14ea4d9c68b120f 0xe1c15488cd08aa) (w 0xdf41bd86dd1366 0x1782466c1bb06ce 0x1a2c3c0822709ce 0x178415486da8bc3))))) (q (q (q (q (w 0x5f40c0815b119a 0xb1c009801d109e 0x3141b3837d0c1a 0x7ac34945e18dba) (w 0x28c4ec868a8c1b 0x1b7412985e1014a 0x94e28380df01c6 0x8840d5820b04f1)) (q (w 0x199448a813b0f02 0x31c2af85cf0546 0x1b7440b86dd0192 0x17861b3837b06fa) (w 0x17841eb831911ad 0x1b744c6837b06fa 0xa6a2f0c367070e 0x1c0436d8255038e))) (q (q (w 0x29433248178e7a 0x19922f0c5e1119b 0x26ea46bc2a3120e 0x23cc2d5870108aa) (w 0x5f41b3838711e7 0x1c041998678920f 0x6ec48388d69367 0xc6400e817d0302)) (q (w 0x28c029837b06fa 0x1b7406482530bc2 0x25d2129c0e306ce 0x4ec3c0820d106e) (w 0x26d4304825e8bc3 0x5dc318860c8c13 0x1a2c416838b01d6 0xdf418c83c31196)))) (q (q (q (w 0x94c287836706f6 0xf0c304417781c6 0xd9c1bd837d0632 0x4544cd863e8c13) (w 0x20b407580e900aa 0xff434886950a86 0xdf418c83d10786 0xf0c2f0836706f6)) (q (w 0xd9c1bd837d0632 0x113421e45e18c12 0x13402a88570c7e 0xe2c07582d90662) (w 0x232c348812d105a 0x182421c81770bc2 0xf0c1e882c30632 0x38c1b3837b06fa))) (q (q (w 0x5de12983fd0a0e 0xc2221cc55f0b81 0x1024205850d1212 0x5dc07188cc887b) (w 0x1786071866482ef 0xcdc2d184571375 0x6040dd8679032a 0x68c48c460982fa)) (q (w 0x17843c082210416 0x740be81810376 0x14c1bd837d0632 0xd9c12981770146) (w 0xcac45a89ba82ef 0x155c47885a3120a 0x31c163813b131a 0xdf41c386dd0192))))))) (q (q (q (q (q (q (w 0x2941bd83d907a6 0x6ec4d5425386ce 0x5f40c0820b0346 0x18b400e87810442) (w 0x94c07e80ef0236 0xdec1be83d907b6 0x31c0648665014a 0x5dc20283670dba)) (q (w 0x50411040e381c6 0xf044d1417784de 0x157c4cf85390a76 0xb1c0bb898d04a7) (w 0x3240638319014a 0x1b6c0e389b28aaf 0xf5c13a85e18e02 0x18b607186628c1b))) (q (q (w 0x3ac074803313a5 0x18c62b7898d0716 0x83421a88770a1d 0x3ac019856305c2) (w 0x17e44c685ef0716 0xdec18c840b0612 0x2941be82c70786 0x176c14d450f86ce)) (q (w 0xccc0e38788905b 0x180c4bd84ba8f13 0x10d417085f10c66 0xa64420808d09de) (w 0xe42b285390f4e 0x1a2a41bc307070e 0xf041eb883710ba 0xc6436e862d06ce)))) (q (q (q (w 0x13f43304837858e 0x9ee139827a90af 0x159442b850d0bc2 0xc641c386510ca6) (w 0x21761b3837b06fa 0x1c4243bc2350455 0xa5443b47118a7e 0x3142e383331256)) (q (w 0x1b741b383870632 0x23412e82e090ef 0xc242fc85630bde 0xe4380850d0666) (w 0x97443b866484bb 0xc64316883710ba 0xb1c36e838706f6 0x194241bc36706fa))) (q (q (w 0x218442d485d90ae 0x216e12381310766 0x31442d84fd0d8d 0x12b4403485b8dba) (w 0xe1c36e84d30666 0x18fc0f682c706ce 0x1a4c219834306c6 0x1c841d987110a86)) (q (w 0x217442d86910d2a 0x1e6a31fc2a30c5a 0x1a4e12380b9050e 0x18fc12ec3d704b9) (w 0xf441c386dd106e 0xdf4163837b0632 0x113c277463f86ce 0xc1c1e087a705c2))))) (q (q (q (q (w 0x8b234ac3e30783 0x314345815b046a 0x19e4135831e8e43 0x9ac4f1431f87ae) (w 0x181c14481948f37 0xb6c4dd85a30513 0x6ec0f081eb063e 0x4c00e818102fa)) (q (w 0x209433246078632 0x744b682e0900f 0xccc2fc87530bde 0xd9c1c380390e02) (w 0x201c1eb83190dba 0x4c4de8752906f 0xc6440383d7106e 0xd9c1c3837b06fa))) (q (q (w 0x158c129463f8c7e 0x20de1ed885684a7 0x216e16d815f0cf1 0x1d4c2c580030195) (w 0x21761e9831911e2 0x201a349c1250d25 0xd9c1bd863f07b6 0x26a43f287188c7f)) (q (w 0x21860b784628fcb 0x5f243bc7a50455 0x1b7400780190e42 0xd9c1c380391272) (w 0x18b431f86530dba 0x3c00c81808e43 0x180c2b080ca916b 0x24e401c8087116a)))) (q (q (q (w 0x18fc31687210aca 0x1b741b383870072 0x19841ef88f28e43 0x1a4a465c17d0072) (w 0x23ce1e888d78a02 0x270400780191196 0xd9c1c382130c7e 0x1c8427e862d0dba)) (q (w 0xccc26648cb8426 0x7642d844cd8656 0xe1c00d89be83b3 0x18b41b386dd06f2) (w 0x232e46582130c7e 0x241e09a826f0441 0x8840c082a50e51 0xa96009801d043e))) (q (q (w 0x94a495c0a712b5 0xdf44838319054a 0x4d40d1822084a7 0x25b62898308854b) (w 0x25d629d85390666 0x21024bdc1a50301 0x1b741b383870072 0x268e27c869c9337)) (q (w 0x14ec28983330b8d 0x179c16549b38a72 0x268c4dec9b3133e 0x83410f813b026a) (w 0xc6428b83871336 0x268e1b3837b06fa 0x1a842d287a11375 0x68c0dd87130b62)))))) (q (q (q (q (q (w 0x1a74273820b04ce 0x8840c0817d0d36 0xb1c0098253043e 0xf444d180030272) (w 0xe1c01c837b06fa 0x256a389c6dd06ce 0x1b741b383870072 0x24ac389495b814e)) (q (w 0xe1c01c862d0e42 0x22d2389c6dd06ce 0x194411d89c111de 0x1c4c31f86910a86) (w 0x1932477c62d1196 0x8ec3ea49a38c5a 0x150c09884f90d96 0x1f5627c866e8d97))) (q (q (w 0x83410f89bf8276 0x1e840b249c59336 0x6ec0ca86cb0b46 0x139c10582670346) (w 0x87c110818102fa 0x271409c82c70026 0xdf436e83870072 0x12d429d46cb86ce)) (q (w 0x268c4ad86ca938b 0x1b2e47787130c5a 0xb1c10f820d1335 0x1c4e1b3837d0276) (w 0x2682365c6cb0cd9 0x1c8409880990476 0x18b431f86510d22 0x1c8636e80c51196)))) (q (q (q (w 0xc641c389bd0d49 0x232e1b3837b06fa 0x17861eb826d0bc1 0x266c106821d1196) (w 0xe1c09c813b026a 0xd9c1bd837d0632 0x94c30686a49197 0x87c110820d0416)) (q (w 0x1b741c380391196 0xd9c1bd837d0632 0x8742f086768c1b 0xdf418c8387041a) (w 0x9e22f0c36706f6 0x17244dd84550e02 0xa942d8855d0b4a 0x5f40c0820b0376))) (q (q (w 0x4e4009821f0442 0xdf436e83870072 0x4d42f042a586ce 0xa944cd820d043e) (w 0xe4495860d0546 0x1c8436e8367070e 0x17d222ac62d0d96 0x1ca429a84850666)) (q (w 0x1b544dd448589ce 0x160c2c385c50b4e 0x216c2d289ba8b4f 0x32a2e4c17d0b62) (w 0xde43f783d90b4e 0x2704007801b0032 0x21c1b383870072 0x1154316863f0dba))))) (q (q (q (q (w 0x178636a87528b4f 0x183628a82550a71 0x18fe1ec83d31285 0x18fc19989c90b99) (w 0x83410e85e10c1a 0xe409c81351336 0xf4c1be86dd070e 0xdec1ed871307b2)) (q (w 0xa944cd45cd86ce 0x173410f820d04a6 0xd9c1c3803906f6 0xe1c01c892b0dba) (w 0x18b42d386dd06ce 0xcac212425388aa 0x11562fa8436854b 0x17e22d3c23b01e9))) (q (q (w 0x7622e6c3df07ae 0x136c0be41d983c6 0x15642d881d90376 0x78e136896883b3) (w 0x5ea26dc30313ad 0xdf20ecc7f303b2 0x19da072c37b01ca 0x91c11145e187ea)) (q (w 0x1b2e1d988708c7f 0x25f236ac3f511b9 0xbc0be47138066 0x1c4e389838b006e) (w 0xdec390c99906f9 0xabc0f4811e8fe7 0x4d410c899f055a 0x49c29f86ca823f)))) (q (q (q (w 0x10141fe864d0cda 0x19dc339862d04a6 0x21c627c865a8d97 0x1ffc26a84190b8d) (w 0xdf41e189070632 0x232e0f5898306f6 0x171a46ec31b09a9 0x23a64c183bd11d2)) (q (w 0x23763fa88dd0611 0x107426a831b0ffd 0x1c4c09a8219056a 0x7ac4c188dd117a) (w 0x23761ff83671196 0x22f415a82190e25 0x23741bc88f10836 0xd9c46581eb1306))) (q (q (w 0x1ffc13782ac91bb 0x224c26a85330636 0x1c4a449c1eb1306 0x17d42ca88bd023e) (w 0x102444983130612 0x232c46e88e906f2 0x18b41b381eb1306 0x1fca08fc6cb04a6)) (q (w 0x1014204840b06ce 0x102c2ff459584a6 0x8ec39945ff814e 0x232e0ea89e71127) (w 0x17fc189831b09aa 0x232c47445ff880a 0x199c43885ff06f2 0x47c31683670b2a)))))))) (q (q (q (q (q (q (q (w 0x19dc3658253080a 0x22bc1068562823f 0xdf42ee821f058e 0x21922cac13b06f6) (w 0xb1c10685ff8662 0xd9c1be821f0b2a 0x82c0ec45958276 0xf14277848d03b3)) (q (w 0x245c184843510a2 0xb14420838b0662 0x165445e809f014e 0x12361b3813b0e26) (w 0x217c1de893b07c5 0x1564308848d06f2 0x1654053809f117a 0x1b2c08f813b0e26))) (q (q (w 0x47e129862d06ce 0xf7c1f1c40b0ea5 0xd9c1be83c306f6 0x6ec2e48608891b) (w 0x604275820b04ea 0x4c10f822102fa 0xf7c24680010272 0xd9c1bd837d0786)) (q (w 0x149c18d8868891b 0x1c4c10a84e706ee 0x27c0538367042e 0x15642ff85cc8a4f) (w 0x27c05383670e26 0x85c29383790b93 0x10f2293c48d06ce 0x1cf22ffc48d117a)))) (q (q (q (w 0xddc2ff87130432 0x94c08f848d06ce 0xcc4065838a8bff 0x1c18485870c13) (w 0x27c0538367117a 0x58416e87b0800f 0x13bc29085f70932 0x17342fa86270a1a)) (q (w 0x102c1ef83bd06ce 0x172409a8219000e 0x17fc1bc83bd07be 0x94c316848d0a4e) (w 0x7620b0c367023e 0x10d442884ef092a 0xc1c1e2838b122e 0x29c04f80071082))) (q (q (w 0x4ec42587130b2a 0x94c316836702c2 0x179c2cf4007823e 0xdc22882cb023f) (w 0x4198838b005e 0x1d4a0b0c0010ea6 0x13f433241d98036 0x123600388068433)) (q (w 0x1142293c0871081 0xcc41c58037005e 0x15d42bd85c30b3a 0xde00280010152) (w 0x149c1c583311285 0x17142b086088b0f 0x644dd85a30b52 0xdc2c38003001e))))) (q (q (q (q (w 0x1c3c2ce890e8b0f 0x2a4485857b0e26 0x5cc071800706ce 0x16562a587da8af7) (w 0x235c2cec5010cb5 0xde41e886650cce 0x102c286890903b2 0x1c07183670812)) (q (w 0x5cc246817304a6 0x17260ea82b68b53 0x19940b988f30c99 0x16a400380e30dd6) (w 0x26e22d4c1730cce 0x6542f585f782be 0x15c1c585690ace 0x1c4c0bd81810a4e))) (q (q (w 0xe2c2fb817e8acf 0x2a4002808700ae 0x17ac2ae856d0afa 0x159c0a485970b3e) (w 0x14a408e82730556 0x764189831b084e 0xffc201800701c6 0x5cc1ed884d04a6)) (q (w 0xd9c44c801b0b52 0x32c14485828293 0x1d9c463817a8513 0xa5c4cf81e904e6) (w 0x114438480570532 0xe2c2778453089e 0xdc2bd89390112 0x24242c3840b0bea)))) (q (q (q (w 0xd9c00384090a1a 0x38c21e856f0b42 0xde0b985a904a6 0x75c0f081eb063d) (w 0x7641bc8037116a 0x102c204814906ce 0x16a4286890904a6 0x7ac144403782e6)) (q (w 0x6041c581d703c2 0xc00e80130c0e 0xf7c1be816111b2 0x16a401b83c306f6) (w 0x5cc0718253000e 0xf0c1be83e306ce 0xdc1bd83df04a6 0x5cc246817306ce))) (q (q (w 0x5fc017838a806f 0x1d7410888008293 0x7664a6827682c3 0x7a642d884902f5) (w 0xe2c19889430cf2 0x110424a87131272 0x273429185290a22 0x5cc071800704a6)) (q (w 0xd9c1bc82c71096 0x2244854289806e 0x110421d871309de 0x13ba189c3c51312) (w 0x15fc21d80a90112 0xb1c286843d0eba 0x1c129836706f2 0x1bac01b817301c6)))))) (q (q (q (q (q (w 0x70c0e08708863f 0x14343d5817b078b 0x13bc21a894287c7 0x1404380890716) (w 0x10d44dd44518a1a 0x40078019027a 0x15fc228800f8152 0xd9c205843d0b56)) (q (w 0xdc1ef8253077a 0xc7c0b980e3000e 0x83c0f485b288a3 0x111428c849509de) (w 0x146440041e9886a 0x148422081e888a7 0x83c04681d90716 0x16ca246c43509de))) (q (q (w 0x7b4048893d12fe 0x26ec0b2805702f6 0x13bc290843f07c6 0x250c1c5808d08a6) (w 0x18cc2868005091a 0x95c10840578bea 0x10fc22084ef0a42 0x174402b85630e26)) (q (w 0x143421e85ab0ade 0x11441be82c70816 0xd9c18f83bd07be 0x5cc071800704a6) (w 0x5740a44057806e 0x170c2ae86030662 0x2a448585750afa 0x1434400875c8153)))) (q (q (q (w 0x9cc18980a90112 0xde44268289058e 0x94c07183670dd6 0x5cc01b884b000e) (w 0x7a403984428153 0x16940074073886a 0x7a44a1400f8af2 0x14820a4c0050bea)) (q (w 0xe2c046845312a6 0x52628683e30292 0x83c04687b71361 0x10fc4cf84ef0a6e) (w 0x14341b38149026e 0xdc425840b0bea 0x140b98253077a 0xe2c0398942826f))) (q (q (w 0x4dc1be80870112 0x102c2fa8367000a 0x2a41de80371096 0x160b9805704a6) (w 0x13bc290826b0b59 0x1564389843f0882 0x14007837d058e 0xef4205850d0bf2)) (q (w 0x1c12983670152 0x15c01b884b01c6 0x1c332882502e6 0x271c184400582e6) (w 0xdec1bc809d058a 0x7d2003c3671062 0x3e16082bb053a 0xa0414681f50c6d))))) (q (q (q (q (w 0x2334326400f801e 0x15e2208146806f 0x3b42b180330715 0xd9c08d809d131a) (w 0x8d411989a280e7 0x19843b886508153 0x9a413785b281c7 0x5260e0845c826f)) (q (w 0x3ea0aec1230c79 0x28c039406980d2 0x7a603788aa80e7 0x199a107c0d30e29) (w 0x4b43334211824a 0x6a42cb814684a7 0x7429085530882 0x25dc10e822109ce))) (q (q (w 0x1405280c9018e 0xa2621a88b08503 0xc4e11c812d001d 0xc7e05482390d15) (w 0x1cc4c683c706f9 0x1344d7407386ce 0x1a7a1e3c0ef084a 0x11ec23b82c7120a)) (q (w 0x8444d243e386ce 0x11ee01c892a88a3 0x1404360448d870e 0x1ce447145118d22) (w 0x148422080e48a33 0xdf4273820d003a 0x159e1b3821d0442 0x159c05380df0a4d)))) (q (q (q (w 0x23c22b3c03904e2 0x1ce08d842300e6 0xc222b4c0050cc5 0x201448d898d0656) (w 0x101407080a3084a 0x1d1420286dd0c9a 0x2364412456f86ce 0x9da2b7c6650ade)) (q (w 0xb2c24a843b108a 0x14341bc875d0e7a 0x21dc04a800c84ef 0x1b6408782230296) (w 0xb413b83d1050e 0x17e42e785df0ab2 0x10241b385f50b86 0x27404c89090816))) (q (q (w 0x143432683390146 0x10f213bc56f0ad2 0x9dc3334575931a 0x19cc4af894284ef) (w 0x19bc0068595005a 0x52c43b80950cda 0x88c36c810f0266 0x102c204828702a2)) (q (w 0x762087c50d1212 0x54621a86e704aa 0xe2c0a580c510ed 0x15a4143810f0446) (w 0xce41b3837b07a2 0x5442ba89b0821f 0xb1c01686730f96 0x19b4337800d0b2a))))))) (q (q (q (q (q (w 0xd9c05980c10a02 0x242420585f50b9e 0x43c19c84090a1a 0x15bc1b3837d0c9a) (w 0xc7c332866704ee 0xb633288250ad2 0x15642ea85cd102d 0xe4043864d0146)) (q (w 0x143429a83330dba 0xb44128367070e 0x13bc2278436821f 0x18344f1825b08a6) (w 0x14d20a8c50d0a6a 0x5441b383870f12 0xe1c29a83330bea 0x1bac1ef83d706fa))) (q (q (w 0x20941b3850d0db6 0xc4a016c02d021e 0xb4332410f8a86 0x76637a866c805b) (w 0x15a405c84050dee 0x199c002802d0496 0x314228424b8cca 0x92c01685690dba)) (q (w 0xecc44e402d8cca 0xddc16386308497 0x158a12dc00506ce 0x97a13bc09d0146) (w 0x10f420486eb04b6 0x96e286890906ce 0xddc3a9884d02c1 0x102412d809d0146)))) (q (q (q (w 0x24241b3843d0816 0x17020b0c50d005a 0x1d7421d84ef0112 0x6c1bb8753109a) (w 0x20ba044c5f50a1a 0x10d422384430032 0x119200cc65b0cba 0x5ac23b82290b1a)) (q (w 0xdf413b82dd0ce2 0x10f428682d902c2 0x193405483670716 0x13f436841618ad2) (w 0x1b3212fc8a504b7 0x584412431389fa 0x2242d0801882c3 0x10240028367087a))) (q (q (w 0x143401689090816 0x6405185748033 0x58406288a50a02 0xa2200cc5690152) (w 0x22632d865d0aee 0x15d416385010cdd 0xdf421e85ab0112 0xe1400283670032)) (q (w 0x58406288a50a02 0x16ba00cc5690152 0x14b427782af04ae 0x1bcc21a85a30a66) (w 0x384189825b12de 0x31c1c2800506ce 0x22439086ea8113 0x1404452801910ae))))) (q (q (q (q (w 0xd9c0b080c50152 0x10242028569005a 0x12d429b40198816 0x1c8c12481d88113) (w 0x58600c8569080a 0x5820ecc5010d91 0x243200cc0190172 0x17f20b0c0c50e46)) (q (w 0x32c14c85850b9a 0xe42b2850d0db6 0x95e36e8367070e 0x14420b0c1610db9) (w 0x15a20f4c24903d2 0x32a0b0c01902c2 0x238c08a81750b0a 0xe4062808702c2))) (q (q (w 0x6436e8367070e 0x5862b4824901be 0x7a4163825d1049 0xc641b38387018a) (w 0x79c4a682b083d3 0x10d429d84b90f6e 0x14bc0b187b283cf 0x1c640f341638532)) (q (w 0x23421a84ef02c6 0xf4c18c80cb10ba 0xcac2c285a51286 0x238c08a842502ea) (w 0xdf418c81e907a6 0x159400281610dd6 0xd9c1c38039018a 0x37c01680190dba)))) (w 0x32e05c85690492 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66526292647977),(3,255046176864339887379362463769),(7,9445872482560236658848),(12,6678266342470411001908),(15,846777897163235461),(17,1044953874766020741),(20,108312969494662),(22,544983389372416052),(26,8412530502476195242009),(27,98966247743509),(30,7382483003),(31,7969822190145161560199),(32,127558852092039),(33,65289927187891973176606855),(34,6494006103054195196039),(35,7969822193993922060423),(37,999917878961823879),(43,88255606532848564664836100),(48,65288783476248604302254213),(52,65288783422205408773832849),(53,6789122479188201341073),(57,240188780588241034795139932183),(63,68723839295520),(66,72845455265533976401526924),(68,67077793103919),(69,67076719501344),(72,68726255132717),(84,833265444986740821),(85,563009333827764284),(87,65289927187903518518485139),(95,120960574496901),(97,120960776315013),(101,6678410471952138018868),(104,117654254485536),(113,76168968148202393189228568),(114,30226281806164425760096260),(126,3689691126247949672454),(127,37480832969669508069965873),(129,120406590783635),(135,139103321989289),(143,2662693),(148,9445602264933595480209),(155,1819489987679658030),(158,454917444138770437),(162,1148625865426468593108226421591424663969480708),(164,495452588557721647),(168,8194402993298284421019116620996667),(171,1026915284316102793),(174,10805780496),(182,132506722295983),(187,454899300049461268),(202,216057927548972),(215,8892402627796626940069),(217,125355601207437),(236,126455984734308),(241,68723436593188),(249,1482836),(250,106115355779241),(253,68726725247067),(263,855785095612801159),(264,10805780544),(268,2072628),(293,1013411081966788743),(297,15100813376),(299,309513422788222330189490880530),(300,67076719501374),(301,126455984914534),(303,6789217063576468947046),(304,2048763556633712892450439201701892),(315,1842018978516606982),(317,563017030409134125),(318,106115557138606),(319,12953559214),(320,309521583037504719040010199063),(322,990910679572062229),(325,59380406312996),(326,139101174472878),(328,12685058222),(338,436900846203625504),(358,990910679573176468),(361,1031445275444158612),(379,71637415128356456358346950),(383,70126110225840185393381574),(388,224306412503116),(393,125356473286756),(400,99516071190662),(410,4058707082415199346758),(412,12953329760),(413,12147925126),(415,118761685901462),(416,131957435981998),(421,563003284902903825),(440,563000535318634528),(442,130857454854359),(456,1040455223679320279),(470,1153058409979486392),(480,807165016497073259030002417670),(481,52232909922324),(482,8388993063),(483,534849946030915780637762986004),(497,21285258695216832979299913456096777089997919690758),(498,12839492372788973043793),(501,14832804046),(502,139103053660364),(504,9445872500154570481824),(509,16980353230),(527,14429642884),(539,222108194734179),(540,2140056527769685770244),(542,1837537373819953237),(548,12147720276),(554,3763586205431351590988),(573,3136266277242836017173),(578,28413077517189661157908498),(581,508962289807368260),(582,232759024658543926704322306069),(584,309519165997544756920166334510),(593,1153060609002676412),(600,279808000370424894123485380652),(614,62129655373895),(620,77380144848956866029813934),(621,1567320846489067599),(647,30528919148021337955934233),(652,6789163015433339715718),(653,441403896880578610),(658,68726725247036),(659,108099036849946628),(681,213856219611140),(682,4612122915425703338009),(683,137489696551489132399444381983768160968727),(684,218254266122244),(685,1153058409308422337),(686,213858904293420),(687,222652312633348),(688,3318039),(689,224851335888900),(690,6308765755),(691,378847434163305635111655350295),(692,92367097618517),(693,3252489),(694,3318025),(696,3689740674640413638676),(697,302086689357514680561196957728),(699,56631627014151),(704,3186967),(706,3252503),(708,77380587498732843845845076),(709,3350807),(711,68725651497020),(716,3219749),(717,3252517),(718,99516003680280),(720,3350821),(722,3252519),(723,7969862722541807911060),(728,217707194990636),(729,222105241501740),(730,224854020571180),(732,127008023158934),(733,35737349513248),(734,68725181653069),(735,1751932144374407186),(738,216060075294796),(739,4575224926977527496780),(740,7121298999747529670705),(741,33853944789827131569438764),(742,1783494178157273166),(744,3350845),(747,132504104681649),(749,3350847),(750,486444288650321940),(752,15101304956),(753,15053047628335000698926),(754,53882177339442),(755,3318085),(759,3252551),(760,3318087),(762,222657145061452),(764,217709342736460),(765,224307217989731),(766,20771662115917615945649282286008549382),(768,3542180230654153293840),(769,1819489987478298665),(770,3318097),(773,3318109),(774,6308732987),(775,3318111),(777,192970331111500),(779,10268893316),(780,454900949786730537),(782,18135842856281024290144260),(783,18135842856281025699545094),(784,127558852591785),(786,6789077421198540578910),(789,32946549349750620708782124),(790,756671263690891289),(796,4612194980714644938793),(797,68725651243067),(799,7121289988698641997972),(828,3320765255823988736044),(841,8412706195644597207193),(842,473727223310031079913923618110876990980102),(855,1080990368634101844),(874,1153060609002840217),(875,101167217877125),(876,846777897163497605),(877,8389378110),(878,51682885672982),(879,14497276039),(880,6308913214),(881,382838957635182617),(882,563003286044123168),(883,68727060881470),(884,51682885394454),(885,50583374045204),(886,123709488226454),(887,118209849401479),(888,77380144655278989490192553),(889,60480052568134),(891,106113677860960),(892,1153058408301527209),(893,101715093749800),(894,127558852731046),(895,127008090284182),(896,8389509214),(897,60479448473622),(898,118210855846020),(899,14563876960),(900,8389509182),(901,9445746397715736682656),(902,10268876852),(904,9335137992517052792985),(907,508942496047636512),(908,62129319952446),(909,1841985443277717510),(910,105015844151461),(911,855785096015585430),(913,10805780576),(914,1153060607592603709),(915,6510305342),(916,6308741171),(917,84122639843460),(918,46733808001044),(919,8560158544446727987336),(920,972883634532065416),(921,9445872482560236716185),(922,454896551270359060),(923,118761551667348),(924,10268876934),(925,7932820611758193541265),(926,8389361724),(927,8389492796),(928,454896551270432809),(929,972878685320454277),(930,53332153090118),(931,45633759518740),(932,201766424133708),(933,33854018585810625662386222),(934,3320765255821304053764),(935,2140029502323630850052),(936,454892702644117542),(937,3689754181594427990020),(938,28413077526199610064093228),(939,463926291520200745),(940,563003285842878496),(941,53332153114694),(942,8389492828),(943,136904701436001),(944,486444289657053225),(945,1153054008711512224),(946,4612194960922965778464),(947,563017031214440493),(948,67626139820052),(949,414377898519330836),(950,563003285440184340),(951,14362091615),(953,68725584339012),(954,563017029805252677),(955,16175022289),(956,414377898519330841),(957,4612100396326712680473),(958,563009333223923732),(959,222657614962764),(960,382835108740366361),(961,563017031214735452),(962,68727060865116),(963,288265014660677676),(965,53332488675360),(966,1121513967375269952),(967,114905475432480),(968,238708374114467845),(969,68725651243059),(970,563000534983155732),(971,563017031214342189),(972,292766963879641105),(973,68726725025851),(974,60480052420678),(975,495452589698629654),(976,67077793439838),(977,12886466733),(978,12953575596),(979,7382720599),(980,118761685827731),(981,8187682863),(982,563009333827960868),(983,68726255394893),(985,60480052568102),(986,13356171399),(987,4095641104608263618604),(988,8486475169635755163801),(989,7969961819876021706900),(990,62129320009766),(991,62129320009798),(992,62129655570480),(993,67627347927110),(994,77380144799408473029337248),(995,9445746394416664912032),(996,9445746396066469306528),(997,563017031214735420),(998,12818817118),(999,12349390871),(1000,7969822190145161576581),(1001,9187564043226247266488),(1002,2072676),(1003,127006345199791),(1004,122060287959193),(1006,136905372737720),(1007,16040525999),(1008,12349464726),(1009,8560329700476370092167),(1010,828744802392399966),(1011,217709812637772),(1012,1080943079768596521),(1013,56631627399206),(1014,508960089911697440),(1015,53332421550148),(1016,382843355748802580),(1017,37480242588286357860892692),(1018,1837530776884428881),(1019,4575067281746565644332),(1020,563003286044188704),(1021,387322213545590788),(1022,9445602263833815416977),(1023,37480722248671019093557292),(1025,119861197504711),(1026,53332421550112),(1027,1015860),(1028,972895730300665988),(1029,122060287959175),(1030,563012082741321776),(1031,130299712094288),(1032,1842039871855124526),(1033,106115624247446),(1034,6308634671),(1036,563003285440167968),(1037,68727060865084),(1038,2361457992901419450412),(1039,463924644199129120),(1040,1468220762757849127),(1041,4612194980717128228900),(1043,1643868844672458756),(1044,33853944789819434383802372),(1045,56631426162767),(1046,1842007436194955310),(1049,33852284393686771224117264),(1050,4132476041012858945552),(1051,6678405955158773768216),(1052,3099395315889445421062),(1053,563017030878896181),(1054,33853944789819433645621292),(1055,2324523968508660645906),(1056,108099036648620036),(1057,56631425687559),(1059,9187564043775398912184),(1061,68726255427661),(1062,68725651284027),(1063,382828510462550021),(1064,59380540940324),(1065,68727060881502),(1066,563012083211083824),(1067,99516003876888),(1068,118759605141657),(1071,55531578957860),(1072,127558852591751),(1073,1139543209829400736),(1075,118761685827737),(1077,1121527164670107745),(1078,414377900465627161),(1079,62128715882575),(1081,633883637721715640168799756436),(1082,4612194980714980483113),(1083,106115221520534),(1084,9445818456959444811991),(1085,76473450434700800018350225),(1086,130857454854351),(1087,1013430876867518624),(1088,7969714099905612644485),(1089,139104060448961),(1090,7932928706945544798356),(1091,14647165178680061501444),(1092,7969822190145161576583),(1093,8302034753247350726816),(1094,4612176961917619044372),(1095,1139534415481462938),(1096,1071984270166909094),(1097,1153060605781213337),(1098,6936696432327499325573),(1099,990898033041555609),(1101,8892375602351109079176),(1102,972878685320454279),(1103,8302007711854148894868),(1104,1139543209829204121),(1105,563012082606809141),(1106,127005942423702),(1107,7932928706946014584982),(1108,8301863588420205617302),(1110,4612122903329531928601),(1112,10847149439983603220486),(1113,140754200232105),(1115,79171347292193),(1116,83569393803297),(1117,1139543212715376833),(1119,15101280465),(1120,563017029805056045),(1121,230282539526668469289428901894),(1122,127008962560169),(1124,563000534513369133),(1127,184665178586120209),(1128,1153058409375269017),(1129,563012082741289047),(1130,68726859505751),(1132,563003285574426644),(1133,3468379737510098706453),(1135,72544293960510362747142292),(1136,1013402835629580436),(1137,6789163015433339715732),(1138,436899747228819481),(1139,436896998047211552),(1141,1153058409375523000),(1142,127008022667411),(1144,1837521980522930254),(1146,454892702778163205),(1147,463893304023654407),(1148,9445746396616224669841),(1149,2292182186670048214738724150362116),(1150,25390246427772384673071110),(1151,423386199231766547),(1152,132506252386497),(1153,255042852133805447216663412740),(1154,17115717215089039464917264092310323204),(1155,292763115857453076),(1156,563017029469773901),(1160,9445818456959444689056),(1161,62127776063527),(1162,3984951630216428855321),(1163,3763487110841554223108),(1164,3505273228957730586668),(1165,53332622811168),(1166,68725651284021),(1167,8560118009301034016903),(1168,130857387729111),(1169,8412679160296561352741),(1170,1475820599486753849348),(1171,247606143699950350403966746630),(1172,2140029502325107515398),(1173,3136185196506557620230),(1174,60479649800254),(1175,122060287959187),(1176,454892702778335252),(1177,99517547618454),(1178,3542193746401240399948),(1179,67077793480783),(1182,13503521126143398363185),(1183,1153058409308422328),(1184,68725987008574),(1185,3763541157889266212870),(1186,3726656680787848798228),(1187,382835107062530056),(1188,2804215876716876439558),(1189,549493036447842323),(1190,55531914371117),(1191,1842007985816510510),(1192,4612122914324849532953),(1194,436884902143983641),(1195,161082346160172),(1196,68726725238869),(1198,563003285440045109),(1199,563012082741321764),(1200,162179173105668),(1201,309518561313305554164793163820),(1202,486445391383273513),(1203,549493033964593171),(1205,67077122302031),(1206,224308627095628),(1208,12818817134),(1209,463926292795170823),(1210,1837520330114523198),(1211,382843355748802585),(1212,7382507579),(1213,490917101146767368),(1216,269901456487025046810905485333),(1217,62128782958640),(1218,8302034753247350358161),(1219,283753167957860360),(1220,68726725271643),(1221,15053106176229332729888),(1222,1842020078028251140),(1223,14646899455855209553926),(1224,68726724976693),(1225,309517654139239919536151314476),(1226,27203708975711765798461486),(1227,8302034753247149424800),(1228,4575224926977527496773),(1230,563017031214809165),(1231,222105711403052),(1233,756688308402839637),(1235,67627347927078),(1236,62129319952422),(1237,4575080794195117850668),(1238,56631426015279),(1241,37480242606305154014175294),(1242,391835709247488007),(1243,319781964573900807),(1245,10847144905045612494854),(1247,139091778019365),(1249,123709890969806),(1250,62128715710511),(1254,68725584339004),(1255,68725315878991),(1258,5030634338930143517415445326135432),(1261,8389255239),(1262,47834259382342),(1263,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c18480a31319 0xde4286890904ae 0x1b741b3837d010e 0xd9c1c387010666) (w 0xf0407f844282c3 0xb6c0a28625086a 0x96c21c83130be6 0x215c45280a304ee)) (q (w 0x3142b280050a02 0x21c1bc83870072 0x2a436e836706fa 0x640b080cb0ad2) (w 0xddc2fe40ff805a 0x2342424145810e 0xf5c4a1844f09de 0xa6419981450dd6))) (q (q (w 0x143436d87011212 0xd9c1c380390aca 0x1a046c02d0dba 0xc4c16d84350bca) (w 0x149c1b3850104be 0xddc0548039018a 0x1b741b383870036 0x15a4043801b0872)) (q (w 0xd9c1c380390aca 0x3fc046802d0dba 0x22940ec40078032 0x21e163859c8037) (w 0x20fc31184970359 0x1e8422784ef0b7e 0xa9c15485130f4e 0x3bc4d985c70532)))) (q (q (q (w 0x5c00d82db010e 0xd9c00982c7003a 0x1a5200bc3190aca 0x158c21c85f30c22) (w 0xd9c1c380390aca 0xe1c00b85688037 0x6c06580c506ce 0x23400386eb0632)) (q (w 0x3fc01680190dba 0x1e8428985c6802f 0x2a400b401b85b6 0x5c0638856802f) (w 0x6404680cb0dba 0x984420401781fe 0x3ba043c36701ca 0x21c00988370236))) (q (q (w 0x1bac00b8837018e 0xe406580ff000e 0x6436e8367070e 0xa92003c665005a) (w 0xd9c1c380730236 0x1b1437b8862802f 0x1c8c47040198d8e 0x10141b3837d0132)) (q (w 0xab2016c4050cda 0x1e5c4cf85370996 0x1ce28682710a42 0x21e29b893d0559) (w 0x84c1b3803706f9 0x10ba016c02d000e 0x198a046c53f06ae 0x1d8a016c005005a))))) (q (q (q (q (w 0xa5410740a98a96 0x152c29f86a48197 0x516452867081ff 0x92c3a180930019) (w 0x1c8c38388e11152 0xab20b0c23f080a 0x10244cc41638f56 0x19b20bac4050816)) (q (w 0x15a0b0c40502c2 0x148411081a9003a 0x12d4267405784e2 0x12b40a48918835b) (w 0x1e5c0a2826d0dce 0x19cc06283850502 0x143c12980a90ae2 0x584202864d0cce))) (q (q (w 0x16841bb80571212 0x1c016850d087a 0x2a6202866d000a 0x2a40a2c86d0c99) (w 0x2a61b3800702c2 0x1c00280570ccd 0xb4286843d0b42 0x194a0a4c0a90472)) (q (w 0x524052837701c6 0x145c28680a90472 0x58401680070426 0x2a40ba802c8153) (w 0xb41b38144805b 0x14331800702c2 0x29c2ac85cc805b 0x2a61be8379013e)))) (q (q (q (w 0x174c0a880570535 0x17342e285f50b36 0x1434484837707ae 0x1c0419980a9038e) (w 0x15e1b383870072 0x183404f80a70e9d 0x15c39e837b1182 0xe1c3808039038e)) (q (w 0xd9c28686db0dba 0x15e0168007000a 0x5ac34f810f0da1 0xe1c052847a813f) (w 0x1c1b386dd06fa 0x1c8c45440a9805a 0x1b74062823f082e 0xa9c11040e3805a))) (q (q (w 0x3f407280ef003a 0xddc1b38557018e 0x193407ec0390632 0x51620b83191366) (w 0x1a0a4c4db05c1 0x1b741b38387028a 0x3fc3b14145805a 0x8e408786d304a6)) (q (w 0x133448b40ff8cce 0x231434e82c711f6 0x1c32980c70d3e 0xd9c1c3803905b2) (w 0x67c2da41518dba 0x25d40ce84b50a2a 0xa7414f853b0a72 0x54411c8227052a)))))) (q (q (q (q (q (w 0xddc07f801b013e 0x1b7406284170632 0x204204fc367070e 0x26a43d083090382) (w 0xddc0a8871905b6 0xd9c1c380a90632 0x51404f40ff805a 0x38c0548057005a)) (q (w 0x38e0a3821e813f 0x4540a2c4250d85 0x14ea0a8c863114a 0x230a0b0c99f0f6e) (w 0xc642fa816104de 0x1c8c107851882c3 0x8fc1e989b3052a 0xe416d816082eb))) (q (q (w 0xa9c0b5814482c3 0x139c14a821d044e 0xcac19985350a76 0x15940ba81611286) (w 0x8fc06f831906ee 0x218a0a2c039018a 0x1a7c36886cf024a 0x1caa0bac23f114a)) (q (w 0x109408a88e3004e 0x63448f82fb0686 0x1bc11f82050902 0x62013c5c70ce6) (w 0xb6c333802707a6 0x8fc18c82c302ea 0x3200cc0c505b2 0x2dc056853b0196)))) (q (q (q (w 0x4944a188e30666 0x229434f86c307a6 0x51400c87e5047e 0x1b7406283870072) (w 0x15c016800706ce 0x8fc04f80a90632 0x196407e89b28033 0xa9c46140278632)) (q (w 0xcac19984250a76 0x5c065c1611286 0xc642b2802707a6 0x1b741b383870072) (w 0x1b3c1958150802f 0x9e4a1869f0da2 0x275408c806d0c81 0x194c35083e3078e))) (q (q (w 0xb0c283838306e6 0xd9c1c3803905b2 0x4543c7406d8dba 0x1204431849f05ee) (w 0x3f6330865f1176 0x82c39489ad0535 0x241400e878109d6 0xb6c47885db01fa)) (q (w 0x3141e888a5004e 0x19b41e9806d0072 0x1b741b3838705b2 0xe0c1dc8057002e) (w 0x6404f83730a0e 0xb405483770632 0x1b411c8005000e 0xee418c8377000a))))) (q (q (q (q (w 0xf4c1b985070706 0x1c05480170cda 0xb402b809f0032 0xadc146854c804f) (w 0xa540ea871f057e 0x109429d84d3022a 0x1f944a1832b0666 0x9c26480ff0472)) (q (w 0x141c00b866d07a6 0xe4062831900ae 0x1c36e8367070e 0xb4054809f0032) (w 0xc642b280ca802f 0x1b7200cc03907a6 0xdec436802d091a 0x5e003801706ce))) (q (q (w 0x522013c92b06f9 0x267c00d85f10c16 0x230c388826f0d0e 0x9c18c89b3024e) (w 0x18b400385670d12 0xd9c1c380391346 0xf4420b802d0dba 0x1caa00dc017000a)) (q (w 0x92c07a80278fa2 0x6c33d86fb0262 0x1b7406289a30766 0x6e0168005002e) (w 0x6c02bc92b06f5 0xe1c01c862d000e 0xb400b86dd06ce 0x8740d381468037)))) (q (q (q (w 0x134c14a85c880db 0x250c19583330a76 0xa3c43186870fca 0x6433d86fb024a) (w 0xf641e980a90d12 0x3144d1862d07b6 0xb436e83870072 0x1c1b3801b0d02)) (q (w 0x1c02b8005002e 0xd9c1c380390c5a 0x1601680170dba 0x3d2003c3b10df1) (w 0x19d200bc127076a 0x74c1a04019800a 0xd6416882f88037 0x71c0d5881c805b))) (q (q (w 0x27e1ed878a80af 0x1f0a054c3e90621 0x151428540cb895a 0xa4411140fd88fe) (w 0x12ac23040b98172 0x5163d581ac81ff 0x133a0a4c48f0921 0x27720a8c4d5065e)) (q (w 0xed407e416185b6 0x1284167844a81fb 0x67e10b844682eb 0x3e20b1c29902c5) (w 0x7740d641d38c2e 0x79e13887ca83b3 0xd420f4c01d0fe1 0x99c290420f823a))))))) (q (q (q (q (q (q (w 0xf7c1eb8678842f 0x92621f837c844f 0x3f2129c35b09c1 0xb7448140fd84a2) (w 0x87c137814684af 0x255c0a3425b843a 0x69e0d389aa84bb 0x1e9415c425f84aa)) (q (w 0x98611c8205094a 0x1e7a13bc4f10031 0x1f92140c0c905ba 0x233a144c389018a) (w 0x1c942ee42a58232 0xedc32742a98442 0xade25e84de8563 0x3920fac1f50315))) (q (q (w 0xd5415b40e5841a 0xafe25e887c856f 0x87a17bc4f10ce9 0xa5c3db42fb841a) (w 0x1092189c5390a6a 0x45c077431f868e 0x13c076432b80aa 0xd460d584ce8667)) (q (w 0x12c21acc20b0cf1 0x4d410d4379895e 0xe2e1cd83908437 0x1b520bac47902e9) (w 0x11bc15f43918a7e 0x3e11c800e857f 0x87a130c54104c1 0x4ec15443b98272)))) (q (q (q (w 0xf0606380e88553 0x5921e3c0c90711 0xf660c081658062 0x19a21f1c4bf09bd) (w 0x10e613b842f89f6 0x26ea21dc8e70849 0xe9c47c443d8272 0x110e27f866e887f)) (q (w 0x986102826109c1 0x119a225c20b0439 0xe3438182d90956 0x8840d082b4889f) (w 0xe9c169445184de 0x114e095887a85a7 0x180a199c0c90665 0x119615a82af052e))) (q (q (w 0x10241c4c36d0711 0x1864142822088cf 0x16d42f142858276 0x121609288a088f7) (w 0x1236110820d1071 0x20ca00ac015028d 0x259436144918376 0x127e1618760892f)) (q (w 0xada0ebc1d70565 0xa640eb42b788de 0x6040b2817a83af 0x1e84272828882cb) (w 0x12860b782288513 0x4ec3a0848d0c31 0x12c6029898c891b 0x108225fc0530f21))))) (q (q (q (q (w 0x10ea107c423041e 0x71c25d443b880a 0x12b43d344bb8a6a 0x136e30b80f6899b) (w 0x1386050809b0ac5 0x7d60fa829d0451 0xe321e0c09b0781 0x23fa16ec0c905ba)) (q (w 0x4ac4c2436f86de 0x99614e826489cb 0xdea287c11d0f31 0x11cc22f45118e8e) (w 0x146611e88468a2b 0xc2c1ad84c7035d 0x41c0154197832e 0xbc400681b7036a))) (q (q (w 0xe3c40584a905de 0x254084852b09f2 0x1aec0f784d48057 0xae0158392820f) (w 0x4242958487020e 0x9dc1a1830d079e 0xf9c216842906c2 0x10b40968698820f)) (q (w 0x223a0d7c27707ce 0xc3408381af0056 0xf9c2148361085a 0x424407852a8057) (w 0x19242568343085a 0x10a41b083630c96 0xac322888f0716 0x9dc1f3842906c6)))) (q (q (q (w 0x41e27d86968057 0x18f2015c02b085d 0xe6c0154109822e 0x1a3a015c40f0a86) (w 0x1e920d7c68d04ee 0x8ec39982bb0362 0x177433f41b1851e 0x1adc32b800f014a)) (q (w 0x13f40d7848704ee 0x4b427d84f90362 0x10bc2a1802b1106 0xae28b8448801f) (w 0x2320d7c2e3071d 0x237c19283110822 0xa3c441812d0226 0x1aac2a182a90132))) (q (q (w 0x1a9c33e868d07ea 0x3c21c802b09f6 0x14da015c10f09f2 0x9dc335408d934e) (w 0xe6c0d7402b8056 0x8c006410f8822 0xb8c405892f035f 0x6c6208839b06a6)) (q (w 0xc441cd84110e15 0x3c2a1812d07e2 0x14ea007c02b0736 0x86a015c4070966) (w 0xf5418441b584ea 0xc4019845a836f 0x25a0f7c57701da 0x1434c421b81b2)))))) (q (q (q (q (q (w 0x16d4314849c85df 0xd0e1da87d2864b 0x72c0b88127008d 0xed407e822b045a) (w 0x45c3cc40478486 0xd4e27d86a88397 0x11f4468436384ee 0xf3e18e8934871f)) (q (w 0x222a1f3c6130819 0xcc433c43f187e6 0x12a61b5837a8893 0x131e47885d104f1) (w 0x149e1278547071d 0x14b622c882108ad 0x1df20fdc3d503f5 0xa2c47a452f87b6))) (q (q (w 0x934003428b8286 0x10241e340078a92 0x26c1f0855f06da 0xf1e30580a1014a) (w 0x157a299c03101d5 0x131204ec09d0146 0x150e231845f039e 0x14b22abc04f131d)) (q (w 0xb022b3c5f90bde 0x177215dc2bb0e3a 0x103c40545698912 0x260c25987008adf) (w 0x11cc17282fe8ae3 0xbfe3c9874085cb 0x1f2a2bac3dd084d 0x69415a457989ce)))) (q (q (q (w 0x254086457b8356 0x8ec02140938126 0xe4e20783928087 0x15f61ab85450851) (w 0x8822bfc3ef132d 0x109a0d0c1a30342 0x94a2c3c3db0b7a 0xcf41724253894e)) (q (w 0xb9628a85430616 0x20340ea82170581 0x22020eac50d0912 0x15240ea4217816e) (w 0x129e25982268583 0x5a023c343008d 0x144c3d04017815a 0x17b42f785c50fce))) (q (q (w 0x1fb440f85668687 0x150e20289a88a2b 0xd5e1ab835d0621 0x10b21aec12b0865) (w 0x2a63e289110152 0x10b4219840f06ad 0xd5c20789c286af 0x2a609687c50152)) (q (w 0xf9a087c10f0621 0xe6c05443578662 0xaf613f82bc8153 0x10b62a483b10ab5) (w 0x156e2a483b1127d 0x118a2b3c3a30fb1 0x13141738469039e 0x201428a41cf8986))))) (q (q (q (q (w 0xb4403c83268987 0x4a6103812880f3 0x1c02103c4bb0a71 0x1cf412a851f00ae) (w 0xe5202bc50d0db6 0x46c02b42d185da 0x12ee06c822c864f 0x108a28ac9ad0a6d)) (q (w 0x9cc14d4327864e 0x1c040e3860d0cf2 0x17d42ec850d0a72 0xb5420f85b88537) (w 0x133c0ad80fe8b1b 0x4c16440ff82fe 0x4ac1f7843e8b2b 0xbae1758860887f))) (q (q (w 0x1aa200cc0190cd1 0xbb4430459d800a 0x1686255897085db 0x16a632a82770cad) (w 0x132c19b83bd0e95 0xab429c8537037e 0x1cf4286883b063a 0xd6c18042ad84e2)) (q (w 0x6f418b867886b7 0x213415a82af0a52 0xc743a4437186e2 0x143439e8521010e) (w 0xcdc2868523077a 0x1c02043c7090db6 0x114a1dec6db038e 0x34c021445387ea)))) (q (q (q (w 0xbee04d82fa8087 0xb32130c54104c1 0x115427740b5816a 0xc242048206859b) (w 0x44a22ac96d0c6a 0x8a2291c3f50526 0x1a5a294c2310f4a 0x14e635182ef85de)) (q (w 0x11a05ec0bd0c7d 0x8f43b140478486 0x2161b280848b57 0x9dc2d6c4fb0d59) (w 0x16f61e183e68b5f 0xcb6197832d0e01 0x822197c5d10611 0x19f20cdc1990336))) (q (q (w 0x1172104c68909f6 0x1a20e3c1c1038e 0xfbc0614069825e 0x11762a385aa825f) (w 0x22222b1c1390ac5 0x7d206ac0d50746 0x12c407741f582d6 0x9cc15a44b181d2)) (q (w 0x1fd42ba45ab83c2 0x262c20183ff0612 0x16fe05d80fa8aeb 0x1cfa054c54b0151) (w 0xef22e0c495129a 0x46c40c45c3880a 0x12c42f485948b8b 0x171e199883911fa)))))))) (q (q (q (q (q (q (q (w 0x4ba2bdc57b0e7d 0xdc421345c9874e 0x108418b851e86e3 0xc643ba442187ba) (w 0x111418d85c6884f 0x143554445888e 0x163417e444789f6 0xb46168800c85fb)) (q (w 0x1992065c0cb0f41 0x9c2d3458d850e 0xedc1278125113a 0x171e3a1800c804f) (w 0x49444e8027019e 0x19da013c3b7049e 0x93e052827711b2 0xce222ec45d0ce5))) (q (q (w 0x3422e6c0a511b2 0x4542e686b507b6 0x1f741d086770cd2 0x13c423e823d0a32) (w 0x8f41d640d188ba 0x9c32680d10a8e 0xeb627b866481a3 0x117633980d181a2)) (q (w 0xe0223ec31b1051 0x127e1e8851d093e 0x1f4400688ed0f71 0x199206ac0d5114e) (w 0x8344a545198462 0x341cd812e8b9b 0x174e118822c825f 0x175623782e70045)))) (q (q (q (w 0x94a2ecc0050cd1 0xf2421942018402 0x248c3bc42538862 0x176433543c98d4e) (w 0x19cc05485c90863 0x19cc48084308b93 0x176e1c983108bb3 0x3643d483931005)) (q (w 0x1bb418845df8736 0x15be1cd80db0ade 0x15be2b785df0019 0x17622f1c40f10f1) (w 0x1f1a2b7c5c90ade 0xd842a5839b025a 0x105409689108b93 0x1724186830b0a96))) (q (q (w 0x1992185c6730ade 0x8e437845038a06 0x1cfc0d482208adf 0x1b6400645c984ea) (w 0x8c4377881301b2 0x198c28080348bb3 0xbcc1cb45e5880a 0x1e9449780d90e5e)) (q (w 0xa1c36c85d9001a 0xff4118876f0dde 0xc9c33985e50902 0xf6c0f942878cca) (w 0x7ce33b8665050e 0x3444288ed02e1 0x54c05e42878642 0xa1c1748394817b))))) (q (q (q (q (w 0x35c11689330746 0x24cc43b827d017a 0x204a05ec23101ae 0x193405e876f0f9a) (w 0x53c30b41538cca 0x814240806f031a 0xf4402b42318462 0x1dbc11885010d26)) (q (w 0x19dc32680bd02a6 0x199433982a303e6 0x199427e830b0cda 0x2f62a0889280af) (w 0x1dac331813b0cdd 0x19a43268153814a 0xa742eb84f9017a 0x13ec02b83d10ce6))) (q (q (w 0x15043d284a50a56 0xbc423140bd8ce6 0x98426c81f502d6 0x129405e82390902) (w 0x19cc2a087a50bae 0xa7c146829f053a 0x7ce09d8662817b 0x121c33781f590a2)) (q (w 0x196a118c3d10a56 0x8c2130c64f12ca 0x10ba118c6730a82 0x15c118864d02a6) (w 0x13e42a080bd0ade 0x1ae2118c6710ce6 0xd8c35a427d8b5e 0xa9418d8948850f)))) (q (q (q (w 0x19143ab88f710a2 0x19fc35b89230cae 0x46417d8444851b 0x195432184350276) (w 0x13ec13b84470412 0x145c13e8287051a 0x28406680ea8233 0x179c16485950006)) (q (w 0x126c31186270b02 0x214418d848d129a 0x10d409d875711ee 0xaa41e887788413) (w 0x29415286470276 0x19cc242823084fb 0x14ac26b845e8463 0x128406e810b05ce))) (q (q (w 0x175c1158265012a 0x11bc2a088630572 0x1adc48a86a68217 0x104a146c5a90cfe) (w 0x118c1128397079a 0x121c15f828d05ce 0x15042b7852b09f6 0x42c21c846f09f2)) (q (w 0x104c1cb428d890a 0xb9c15f8463044a 0xf2c242810b08de 0x195c1fc83c88217) (w 0x99414683d10216 0x10e42a0856f09f2 0xfb4295410b890a 0x67415b84a50402)))))) (q (q (q (q (q (w 0x11bc2a0810b0bae 0x2f402b830b0462 0x11bc0b6410b8ce6 0x19bc104867082db) (w 0x19720a9c1530cc6 0x2f4094420184c2 0x54a104c6730a82 0x137424382010a2e)) (q (w 0x15041fd83550982 0xe0c1e8867303f2 0x15c18582090232 0x7e40b682b90476) (w 0x150405e856f0216 0x16b208cc67309f2 0x54e0fa868504fa 0x54e0a984970d01))) (q (q (w 0x1b04341827d0b11 0x121c100812902a6 0x8ec0b681190a56 0x13e408581f90572) (w 0x150402b830b0ade 0x2f614780bd0ce6 0x1b8a085c3dd12c5 0x4dc232411984d2)) (q (w 0x26c493412983ae 0x8941ca4153843a 0x7d6273883a82db 0x8a4310801b08c1) (w 0x6e0b5824108ea 0x1eb42ee8099093d 0xd7c21941f98276 0x90c11e86528403)))) (q (q (q (w 0x6c43a86628413 0x98613985b48463 0x5a118c2310759 0x5e3a1800d0c2e) (w 0x99623982eb024e 0x8c4132855b0ca5 0x992118c2310412 0x13cc118865b0486)) (q (w 0x7d410e42318762 0x996451866e83eb 0x9f6132842d0d39 0x99448a842d0cf5) (w 0x13cc00d827d0912 0x7e431c42318462 0xea413e828d8912 0x13cc13282310d2e))) (q (q (w 0x13d433e4265885a 0x6c118826504fb 0x13c433b4231875a 0xbfa118c23104cb) (w 0x19ca142c28507a2 0xa7c3eb42318462 0xa7620f82d0851f 0x198214fc41f0dfd)) (q (w 0x82432b88750872 0x254413e42a98cb6 0x19ec33f84390d12 0x8f4121801b0c9e) (w 0x19da13ec2370cca 0x199443a82b78872 0xae427886be8573 0xae611b866510ea))))) (q (q (q (q (w 0x1adc21c87650d99 0x8dc332811b0572 0xae613e867309e6 0x10e433985690d49) (w 0x1994279869d0f1a 0xae411e827d046e 0x29427a8696857f 0x199411e82b9057e)) (q (w 0x13cc13e82a9046e 0x8dc33282430ce6 0xe8417382e484fb 0x9f427982a988e6) (w 0x13d4154427d89ea 0xd433242a989e6 0x196c1db82e4806b 0x1b343ad82d90aaa))) (q (q (w 0x11cc35b86ab04ee 0x208c33442b989ea 0xae427a82b70276 0xafe27986730552) (w 0x1a9c27888230ced 0xae409d84f5057e 0xae627986730552 0xb9215fc4390cfd)) (q (w 0x21ac3ef84730682 0x19f423985550562 0x19fc15f868909ea 0x9f400d84f30572) (w 0x19b200dc3ad0552 0x1f7400dc01b0462 0x72e0e5863c8463 0xd841d885d501b9)))) (q (q (q (w 0x90c00d80090016 0x277c21440098462 0x1c2005c3610a8a 0x94c16b83010256) (w 0xd840058415061a 0x12412082430a8a 0x118c23084bd05ce 0x2427a84f30a12)) (q (w 0x1f74112801b08da 0x19b2004c66d0036 0x19a2005c01b0fba 0x1c63328049814a) (w 0x9c403881f30441 0x19dc27a86670cca 0x13dc279866f09e2 0x1c60058241047a))) (q (q (w 0x19dc13880370441 0x19a4104813b09e2 0x13cc038864f0cb6 0x199427a8009008e) (w 0x90400d866d09ee 0x235435340098016 0x29446c86988017 0x11e005803792a2)) (q (w 0x11c038c8d50cad 0x13dc33284c908ba 0x19dc004886b0956 0x6c23684f109ea) (w 0x6c236850b076e 0xdc1218070808f 0x19dc023800b047a 0x13c427a84f70cca))))))) (q (q (q (q (q (q (w 0x11b4004886b0956 0x11b4475400b8036 0x5b201bc00b0036 0x142437e80090ebe) (w 0x2c00d846d006e 0xde05280ee8017 0x6c00585470ccd 0x19a427b866512ba)) (q (w 0x14f433b800909ea 0xd72004c01b0016 0xffc1c4400b87ea 0x11e3cb89928037) (w 0x8a020c0410fc5 0x4ac1004023917e 0x37628983e680e3 0x1992095c33707cd))) (q (q (w 0x12cc0a4416d8522 0x80610187fc83e7 0x2ac10e83770a49 0x135418a83788157) (w 0x15144594203899e 0x19940f3865a844b 0x19dc28684f709e6 0x1d0c0e941e789e2)) (q (w 0x9441d8812703a7 0x24338423180de 0x79e11881e6847b 0x1e0f380070ccd) (w 0x197a07ec0fd0ce5 0xec400380fd044a 0x12242bc80aa800f 0x3f611387848157)))) (q (q (q (w 0x342038c3f300e1 0xe6405a40d18992 0x11bc44840b587ee 0x896220837e83cf) (w 0x8a05ac0b50bbd 0x9243c040238716 0x8c605284eb09d2 0x15f2124c57b133d)) (q (w 0x9c43ca42538822 0x11441ac821c84fb 0x6f615782b5037a 0x134a148c3d50845) (w 0x54a154c4b50f56 0x1e5c136820b1036 0x91c33241538a1a 0x6a60d487c0848f))) (q (q (w 0x19920a5c14b0cc9 0x8dc33242b18dae 0x88e1118664846f 0x199215cc6d90cc9) (w 0x2cc33240c18182 0xafe10985048167 0x1992164c5010cc9 0x53c3324245848a)) (q (w 0x8ce1198664829f 0x199211ac2350cc9 0x84c0aa42838506 0x566109815882ab) (w 0x1992109c2930cc9 0x7c33242938e62 0xb464398664803f 0x199216bc8970cc9))))) (q (q (q (q (w 0x18433240af815e 0xb96499866480c3 0x1992175c33b0cc9 0x18fc33240b98172) (w 0xbce294866485e3 0x199217fc5230cc9 0x1cb447a43018ba6 0x13b43c042c7858e)) (q (w 0xc36009801106fa 0x24dc4ac8145008d 0xc56425850d0912 0x143429b812b0db5) (w 0x29c0f482208257 0xc6e05083b883d3 0x2652190c2a30f19 0x133c4c482550f56))) (q (q (w 0x1c04384873f126e 0x2aa193c50d133a 0x9ac13040ab84e2 0x5060a0895e84c3) (w 0x4ba19dc2350455 0x2d605a839b0dbe 0x3842ac891b0bf1 0x3c333412f8142)) (q (w 0xd5633b83418cda 0xd521acc2770ced 0x4d44bd43558532 0x9e42e8862886bb) (w 0x9c4142435f8936 0xdde18e849886c7 0x5ea1bcc04f0301 0x4ec1bb417b8556)))) (q (q (q (w 0x6460c881e31322 0x7d21bbc4210535 0xccc27041f584e2 0xe1a1c4c5750962) (w 0x100c25782db0f3a 0x101425687028743 0x92612482ae8753 0x15ca1dcc82d08a9)) (q (w 0xf741ea81a500fe 0x20ec08d8163056a 0x69628682710e7a 0x67a1e4c4010521) (w 0x102c3d0419f89d6 0xee01d89288797 0x163a134c2690895 0x27121f6c679044e))) (q (q (w 0x30408943f58532 0x22343bc411380ea 0x244c4d343f7814a 0x14b21fcc4ad0552) (w 0x14dc0ca84e30bda 0x6ec4d343fb807a 0x12e438441bb8f56 0x6c60d889de87ff)) (q (w 0x3f220ac4ad0985 0x1d9c3cd81d9126e 0xb1a07ec4890a1a 0xc2c35e40a7814e) (w 0x9140a78222858f 0x12fc2af8128848b 0x25e414c89188853 0x12b43738853133a)))))) (q (q (q (q (q (w 0xcd2216c50d0ece 0xcd619684b70816 0xdd2222c27b133d 0xe6c272437588de) (w 0x115647b8428888f 0x117e066800300b1 0x92413087ab0b75 0xd2c1e485f50612)) (q (w 0xbe208ec50d023a 0x63433142498eee 0x3409280ae831b 0x19402e83a3048e) (w 0xe8c14940af8cd6 0xb92057c0af0cd6 0x80403d426181ae 0x43401281b30646))) (q (q (w 0xaec168819905ae 0x49417882470592 0x941d6854c804b 0x1ea086c0af0872) (w 0x25404982d707e6 0xfc07a8069001a 0xbc40a58131048e 0x640574069848a)) (q (w 0x152403480198756 0x62034c10d004a 0x6ca00cc0250a92 0x8400680930592) (w 0x64149803f01ea 0x4c4178824700d2 0x15c33a4019821a 0x163400c85270992)))) (q (q (q (w 0x16c33140198e1a 0x1c31c8662804b 0x16e0c48662800f 0x253201ec2550079) (w 0x69c4d5821f09d6 0xa5c0f085b480d3 0x75c4a782af056a 0x24e19b847a80f7)) (q (w 0x37204ac3550111 0xf643a840af862e 0xf7c09540dd8276 0x19dc002873d07ae) (w 0x4c645c866c821b 0x2e43d1818302ad 0xb94115822d0592 0x10c205cc2a3046a))) (q (q (w 0xeb433a81578a06 0x10c205cc0b901ae 0x3ec1d580f101ae 0x8d438681150172) (w 0x2e407d83b50cea 0x2e611a81150e1a 0x19b2078c3b70ce9 0x140c33440fb916e)) (q (w 0x1840ab80f08307 0x34c067800d01f6 0x2e411a811501ae 0x3ec11a806a80c3) (w 0x18405c81150e1a 0x1b6c1fe839680c3 0x36c3da822b052a 0x3f41ba867280d7))))) (q (q (q (q (w 0x19ac0b882c90cde 0x2cc04b40b9800a 0x8b405c82b9001a 0x30444a40b9900e) (w 0x98c05c80d9001a 0x42408a82a30542 0x43413380050cd6 0x1c242558517082e)) (q (w 0x1843268807052a 0x1d400f80828173 0x7440e480d9001a 0x43413380b90fc2) (w 0x42420b8115052a 0x14335806b0a2e 0x20e030864d100e 0x73404280fd0ce5))) (q (q (w 0x5ec39e40858cde 0x88c33183d10266 0x2140b682b90226 0x3406082c900ea) (w 0x8ac11480d902b6 0x14335806b0106 0x19344038109022a 0x4c2035c18300c2)) (q (w 0x19d2035c06b00c2 0x1932035c06b075a 0xff4223407580c2 0x20e002866b0db6) (w 0x79c0b782e71011 0xc44255867100f2 0xff420785350626 0x121c194839b088e)))) (q (q (q (w 0xa5c39f89cd07da 0xd940418299054e 0x9ec002866b0212 0x1dca03cc84b0a1a) (w 0x1b6c09585bd1302 0xc4415382ab0652 0xfa41f9873d0eba 0x14425807907a2)) (q (w 0x20e1e1840c80f3 0x1e4042c2c90cdd 0x19d445c82330cc6 0x4c4339806b046e) (w 0x1e60c1807500c2 0x1d4084843f0261 0x1e4264854f00c2 0xa8c28b806b046e))) (q (q (w 0x19a407e80848173 0xc4203cc0790172 0x14fc20784110946 0x103c223408588a6) (w 0x11411740b98bc2 0xbac08282630336 0x84c17f81110166 0x1dc43f8310808b)) (q (w 0x21420f80b9008a 0x84c21c81130cd6 0x42403c86770bc2 0x1ac119813100ea) (w 0x116151811500c2 0x18604583c90ea9 0xd62035c4810cc5 0x1fe41ac4075813e))))))))) (q (q (q (q (q (q (q (q (w 0x1e60df81ba80ef 0xd7a042c4b503e5 0x14340b1409f8356 0x2e616d83348167) (w 0x7ba051c0a30619 0x7e414240c1886a 0x142c128866281a7 0x3ee23f866281e3)) (q (w 0x198a07ec1fd0cc5 0x534331410583fe 0x4460a58662821b 0x198a089c2050cc5) (w 0x11ac331412b8906 0x52e23886628267 0x198a0a6c4770cc5 0x93433141578482))) (q (q (w 0x5b611c866282c7 0x198a0b7c1f70cc5 0x18c331406f80de 0x17e02f866280c7) (w 0x198a0a7c14f0cc5 0x8cc331417b847e 0x59e0b386628307 0x198a0b5c16b0cc5)) (q (w 0x614331406780ce 0x5a60b48662830b 0x198a0c3c1870cc5 0x5cc0b841898316) (w 0x5560b9815482e3 0x5ce13a835d0e7d 0x118a0c5c1130311 0x12e428a419982d6)))) (q (q (q (w 0x69e0ab850a8337 0x6040be80910921 0x5f62e487868123 0x2840758011043d) (w 0x61425d800c8023 0x5b40c540218042 0x39627680e4830b 0x62e1be83190595)) (q (w 0x16c114810d0f49 0xc44a3410d82da 0x12a42af41b38aee 0xaa433c409d813a) (w 0x14341ee84070832 0x1974013869e8377 0x5bc0ce41bf8012 0xba44334105820a))) (q (q (w 0xe8c06b80f70e72 0x94a07bc17b00de 0x2c42d3416f873a 0x1f3c22740b1819e) (w 0x10c395419d82d6 0x8ec09287bb0fa2 0x1040d7404381ae 0x248423481cf067a)) (q (w 0xe4075404185ce 0xfac06141af8066 0x25e08080968187 0x1aa2025c04b02e1) (w 0xbf2080c0a509fe 0x5520b8c14d05ce 0x4340ac4155832e 0x5ac0c4805b01fa))))) (q (q (q (q (w 0x11e41ad405b829a 0x70c3a840fd859e 0x112a086c1db10aa 0x158c184415984da) (w 0x5260a4848f03c6 0x11220c4c29907fd 0x14dc3798701135a 0x65e28684350f6e)) (q (w 0x6120e1c40505b9 0x17e02f806b02d2 0xaf20e4c00f0d2d 0x18c00641cd825a) (w 0x36c1164025804a 0x146a031c18302d2 0x47c0a340db877e 0x20f40fa411f8596))) (q (q (w 0x5ec0e9416982b2 0x73e1d9812700de 0x10d406082df1161 0x74e162848a83a3) (w 0xd3a0f0c0a50a5d 0x209c3f7415182a2 0xd140d587ff093a 0xdf20f3c4d3099e)) (q (w 0x35c19d41ef8596 0xf6c112852e83e7 0x7e6136863a83ef 0x7f649a88c90cf1) (w 0x20f201ec03d1355 0x87a0dac1b50e82 0x19320ffc21d04be 0x743a9420181ae)))) (q (q (q (w 0x8163f8822102ee 0xf6c109c4f50cd1 0x89617b86770cea 0x1cea114c2130ce9) (w 0x90c06a41238246 0x8f433a40d5874a 0x35606b80d4845f 0x178a119c0b50cd9)) (q (w 0x214c33842378a8a 0x19b211cc3fd0ce6 0x72c3264225844a 0x8dc188807104e2) (w 0xe741e8816f0a8a 0x5be004823880e3 0x13943f481090569 0x5bc1ce82710c9a))) (q (q (w 0x13c433b83d100e2 0x49c06a4071844a 0x69a038c22500e2 0x3561ce80fb0a8a) (w 0x19cc27980ab0cdd 0x19dc112807101aa 0x1c633a821309e2 0x2ae264845d0ccd)) (q (w 0x134a06ac1630a15 0x40c401410983be 0x58e25a84a68207 0x4b421987c9117d) (w 0xf4433a839d0a92 0x1c60388667044a 0x5be13682750b61 0xb5418782e30491)))))) (q (q (q (q (q (w 0x11f2061c0c300ce 0xdfc28f84ed0636 0x2943b480a506f6 0xe6c37685da834f) (w 0x634014889a8397 0xa6035800d00ce 0x552011c2e70045 0x11e407e817500ca)) (q (w 0x3d4056802481fb 0x1e40bf40f581f2 0x247433b40f982be 0x196a0bac4f102ab) (w 0x19ba003c00709e6 0x19cc28684f30f06 0x4b4160418d84ca 0x19d4038818c83bf))) (q (q (w 0x84e47b855e831b 0x89635689510da1 0x2ae33a80ab0319 0x2aa0c6c77b0d51) (w 0x19d4278807102aa 0x2ae1e3843680e3 0x1c02023c50d008d 0x80a0aac4b30816)) (q (w 0x11c0c9818f03b6 0x83409c8558808f 0x11c28e821d0442 0xf5c2fc80a5136a) (w 0x8144cf404787be 0x17d405282710dce 0x8160b682888407 0x102436d83bd0f0d)))) (q (q (q (w 0x5ac0998460846f 0x152c1f181cc8267 0x1cf41e78520839b 0x4c1be42398a1a) (w 0x29401b80e9131a 0x1dec1ef830906ce 0xde028855e8027 0x67211ec2570719)) (q (w 0x33c012423f82f6 0x1a72012c0f50b7e 0x3c2013c65b004e 0x33e2a883b70256) (w 0xec42a4812b01a9 0x3c627a867481ab 0x19aa07ac4fb0ced 0x1152095c071056e))) (q (q (w 0xf540fc424185f6 0x101442981be848b 0xa5c01d42478cd6 0x1efc37387bd0532) (w 0x93c35641418282 0x89611286c28493 0x922126c0710cd5 0x3c433a88d30012)) (q (w 0x1e82124c24d0256 0x93e28683df1232 0x14341e5804706f5 0x924336404786ce) (w 0x4ac03882468493 0x91e124866d0cea 0xf7c28683cb0405 0x33a101c77b07ae))))) (q (q (q (q (w 0x1b22067c2a30a2e 0x33c43a825189e6 0x19d446980090cba 0x1c4336866b048e) (w 0x33e339812b0492 0x33c33a80d50ccd 0x13cc0ea86b681ab 0x1a6409683210a92)) (q (w 0x19d400480710d72 0x1b22096c0cf0256 0x75600484f30ad2 0x2940ea80a5008d) (w 0x19d406a82290256 0x77c0df4047825a 0x92c00b40d58412 0x9c06a8653024e))) (q (q (w 0xec4023820909e6 0x5e067812b0cea 0xf5c3df835710a5 0x13cc0ba86b707be) (w 0x2403886b90d4e 0x33c20b80f10cea 0x1aaa013c12b002e 0x2435684f30282)) (q (w 0x1b2424481f4808f 0x294101800909e6 0x73c0034047808e 0x19d4013804704e2) (w 0x4ac00b80cf01e2 0x21d40048250800f 0x14343b3824e804f 0x1cf437382970532)))) (q (q (q (w 0x19ac1388669004e 0x19d40388017000e 0x1e33980f10256 0x5e333867501a2) (w 0x3a4050809b0479 0x1b9414a822b018a 0x9e20288ad0522 0x1ab41d886a90236)) (q (w 0x142c27884f50d66 0x3ec126800902ae 0x11e00b8675000e 0x2411281610025) (w 0x19d41b3827706e6 0xd6400b877b07ae 0x55c3ee824d008e 0x4c2023c675000e))) (q (q (w 0x1c0ab80df0fba 0x11e00b80470cea 0x1c023853d0ced 0x13d411240cf8cea) (w 0x55c01340098012 0x151400480cf049a 0x5c00380470a7a 0x2e400940278cea)) (q (w 0x13d4354818d07ae 0x14f400b8009004e 0x1c33a80470a8a 0x37c09880cf049a) (w 0x1c0238545002e 0x2cc30f40098cea 0xccc1e084288027 0x4e411040278236))))))) (q (q (q (q (q (q (w 0x1d4c1be404784e2 0x1e541eb83df06ce 0x11c1ac80a504e2 0x9c41b381610e6a) (w 0x8bc0048359014a 0x261268229002e 0x82442c40178c9a 0x8a403a8115076e)) (q (w 0x5c038866b0cda 0x19b44ae86750012 0x1c4335822906b2 0x1514121838e8013) (w 0x1c33a80170012 0xf5449b85f4800f 0x1e1424485b307ba 0xd42004c50d04da))) (q (q (w 0x101c29a40178346 0x261c04440478966 0x3c34c407183b6 0x6840d48220819f) (w 0x3560e486b281a3 0x3c6371825d0441 0xee22b803b08b1 0xf410e84eb0416)) (q (w 0x33e06786be81f7 0x187a00bc01701a1 0x12b400b40d1807a 0x169421e8558802f) (w 0x17240e387868257 0x54a096c1590dce 0x1e5c23382370192 0x24c38441318a1a)))) (q (q (q (w 0x189a0a0c7870db6 0x26440c8831d078e 0x267c18e83c682af 0xab439e81730e7e) (w 0xbb4010416184e2 0x44c0b68185030e 0x1cfa010c16b0296 0x81a0b5c275092a)) (q (w 0x5fa0b9c62f0fce 0x5d628687ab078a 0x152c26f85a10399 0x17240ac814082ff) (w 0x26441e781f8830b 0x6360d2866c830f 0x1b6c30784b70105 0x20e3c385b30e12))) (q (q (w 0x64603c829912a9 0x1d420d0c0d910ed 0x6a628687ab078a 0x1352099c1330cdd) (w 0x1b320a8c32502a2 0x420dfc6c1001e 0xbc07741c9819a 0x33c35a41cd81d2)) (q (w 0x77e06a86a883ab 0x332084c34d0211 0x9e410e42038006 0x1c9c2fa84e70b9e) (w 0xae0c9802b0112 0x15ac07781cd00b1 0x117a02cc7e7083a 0x64e07480ef039a))))) (q (q (q (q (w 0x722103c4ff0d6d 0x255405741c98006 0xa6426989830112 0x7740ec84b507ea) (w 0x77605e8666815f 0xc7a010c0210d35 0x4de09b86790efe 0x7fa104c0bd0d2d)) (q (w 0x1ea402041ff89ce 0x3ac02681708083 0x1362dc80c50732 0x19c4173814d0331) (w 0x53621c866a818b 0x131a062c677018a 0x884273820b008e 0x9e4023832e8333))) (q (q (w 0x884273820b07a6 0x8c4498894503a6 0x19a427c866f0276 0x199c00380bd0092) (w 0xf920e9c4fb0682 0x109448d842303de 0x255427785130a62 0x23c49881790bf6)) (q (w 0xbc214820d05f6 0x1ec25f80e901de 0x46c094860b0bce 0x3140e984fb0092) (w 0x156415381cc80f7 0x13b41b586e1043a 0xc0c182840d0fe6 0x3740b281510272)))) (q (q (q (w 0x16c4302860f0b4a 0xcac0f580af0b66 0x14fc00540af84d2 0x19cc1cd838b117e) (w 0x19a4057866d0c7a 0x12427d83830656 0x19c40e984fb00f6 0x14c4b0400b818a)) (q (w 0x7940c0816506f2 0x1a7203dc135031e 0x6ac2ee80af817a 0x82405284f90442) (w 0x1c17d84fb00f6 0x13ec024407b826a 0x2c062807b120e 0x1de2005c14d0cee))) (q (q (w 0x1ee052821f0332 0x3ea005c00b0ced 0xb7a062c4ad002e 0xac1a181c7035e) (w 0x3141fc8349068a 0xae0058049002e 0x2be00384f9015d 0x1c27d802b03b9)) (q (w 0x101410282088057 0xac1ac84fb020e 0x872015c0070016 0x3bc275817903ce) (w 0x29425684150fda 0x79a06ec1390276 0xf40ed83f90692 0x106c3d040fb895a)))))) (q (q (q (q (q (w 0x3ec10e851109ce 0x1ec09d813901ba 0x10bc03dc0a5002e 0x376005802b0706) (w 0x884162820b013d 0x4ec3ab89310bba 0x37410480a5015e 0x2c01584fb000e)) (q (w 0x1ee03d86a6813f 0x4bc3d0815f03fd 0xe84266892d06de 0x10140e185430752) (w 0xbbc05e84ad00f6 0x1c01584fb013e 0x207c0e8402b8016 0x144106825b086a))) (q (q (w 0x166c2d28193019a 0x16c42b685610be2 0x3a407781cd0b66 0x12408d826908a2) (w 0xac27d83830322 0x902028c14d0016 0xac005811b137e 0x1b43c0402b80a2)) (q (w 0x62a028c0a501ca 0x154c2f3809d011e 0x29402885970b3e 0x20ac18b85bc80a3) (w 0xfe40d6853b09c6 0x31403c8355012a 0xe0c00381dd095a 0x6bc0d987ea80db)))) (q (q (q (w 0x2940364079814a 0x352036c23303be 0xa1c0ea800509f6 0x1b6003806d00f7) (w 0x179c1fd83030595 0x25204fc5b30f0e 0x34204ac15f134e 0x12b4000805301f2)) (q (w 0x27c4bb40af802e 0x12b404a409f807a 0xf4371809e812b 0x12b400b80af012a) (w 0x8cc0ef80a503ba 0x1c03d838300da 0x57c1aa808c802f 0x82c034403d8972))) (q (q (w 0x5c09d89310442 0x1ec11981df014a 0x5e003806d007a 0xec45884b705bd) (w 0x33400884eb0077 0x17c42b080030002 0x9a40ca85a30b66 0x210c299845a80d3)) (q (w 0x8342af806d835e 0x165c034825b09d6 0x1a613485b30aba 0x1b43fd892501d5) (w 0x884275820d027e 0x11441378117043a 0x17c401d406980d2 0xee0ca85a30b66))))) (q (q (q (q (w 0x1faa036c1010d81 0x15dc0d780eb0062 0x17bc30a40318076 0x115c198852d081a) (w 0x14dc29d84e30a26 0xea03dc4b90532 0x1a421a807902ee 0x31c01b403b8232)) (q (w 0xde07480ef039a 0x14052807b0075 0xac00b8007085e 0xbc028403b8016) (w 0x29407480ef0146 0x1a605a866880a3 0xbec2af407b86a6 0x4ec21a813d00f2))) (q (q (w 0x46448385b30faa 0x5c01e807b014a 0x10bc002866a802f 0x2c015803b002e) (w 0x19aa005c677000e 0x1d7200bc671009a 0x1b6c39380850376 0x1614101402b8e12)) (q (w 0x1f9c02c81cd01d2 0x26743808109083a 0xac3c384b50552 0xee2e481590a1a) (w 0x1d4c23e840710dd 0xdfc0fb8427003a 0xf6c0f083f706d2 0x172400b86690eda)))) (q (q (q (w 0x107a00ec00b0a1a 0xe642dc817100ce 0x19a401ec6710cd6 0x5f200ec01d014a) (w 0x221c0f1404d82b2 0xa6c3c385f91036 0x10843cb80470262 0x1b6c02680a10a1a)) (q (w 0x10ea02cc5c3080a 0x19e20289db11b6 0x19c3a582450771 0x1b6c210804d00b2) (w 0x7420285c311aa 0x2c0d2800b0a1a 0x10d40cd8030803b 0x17240ac84ff0cde))) (q (q (w 0xc6005801d0a1a 0x107401c803301d9 0x78c3c383f9038e 0x12242cf8559028e) (w 0x2674193877f0fce 0x12b437387a10f2e 0x36408140338a1a 0x30c39b800d0f52)) (q (w 0x199c02f866b0732 0x28404d80330ce6 0x2c00e80310132 0xda421385ca8063) (w 0x7841fb81f706fe 0xec334876d07b6 0x14344b580490b92 0x69400e80310016)))))))) (q (q (q (q (q (q (q (w 0xf5439e40318016 0x13842ac830902de 0x1b6c210804d0142 0x170c20281a506de) (w 0xce28681c312d6 0xc201dc3dd036d 0x76005801d0066 0x259a018c2270cd1)) (q (w 0x28c11887fb041a 0xbc00b866900a2 0x2c28680e901de 0x20400a83f6802f) (w 0xf0c206832d09a2 0x2240908701038a 0x186c2c987ab096a 0x162c2c28599032a))) (q (q (w 0x28c07580cd0b06 0x14340018001014e 0x4ca000c1590b92 0x13419481b9098a) (w 0xf7c384870107ce 0x5642e483d702c6 0xe2648671062a 0x1de41bf848f023d)) (q (w 0x418a80030eba 0x2c2e4803d0cd2 0x1a62000c017003a 0x5fa001c6b5058e) (w 0x841b086670226 0x19cc33880030296 0x7400585070002 0x1a43354001800e)))) (q (q (q (w 0x19b200bc66d002b 0xbe001802180d2 0x4052801d002d 0x162c0e481468003) (w 0x17b42f9821f0b32 0x6bc4d682df09d6 0x1724096804d13b6 0x12b419384890dce)) (q (w 0xe6c0d8842a802f 0x454336806b06c2 0x7041fe87b300a2 0x20c25c87090e02) (w 0xc2e481590042 0x5c33980070a0e 0x19ac05a806c8007 0x12b419384890092))) (q (q (w 0x4005801d0006 0x400180a5005e 0x7400580070a0e 0x32406385588003) (w 0x7c401b807d01d6 0x15743d785b709aa 0x51449a85b30b62 0x12243c2828b126e)) (q (w 0xe28681590b92 0x8dc00184430cd1 0x1c00285c902b2 0x5e18586668007) (w 0xc00380218cda 0xff417a857e8007 0x13fc0ce805b0702 0xce4338816d07de))))) (q (q (q (q (w 0x19b43348667074e 0x400180a50132 0x38a001c00b003a 0x26b41c284eb0022) (w 0x166c27085b5025a 0x12242fc830902a6 0x1e5c193899d0502 0x1b9c26684ad10a6)) (q (w 0x1a5a008c0b90a1a 0x44010402f8616 0x2c0008003000e 0x3241704001803a) (w 0x10241b68467070e 0x7a40784003860e 0x182c00183e1014a 0x1cc3cb848f0be2))) (q (q (w 0x2cc39e881b0e7e 0x4621682710a1a 0x19bc15683c70889 0x1cf439f831d0a1a) (w 0x1cf41e882d304e2 0x19a4010c09904e2 0xf8201bc007000a 0x16d42f986110006)) (q (w 0x1401b82690b92 0x1cf439f831d0166 0x40c6800704e2 0x36a01bc00b003a) (w 0x19bc11c8435033e 0xb4c1c082c304e2 0xf604c83d1074e 0x9c439e80b90cd2)))) (q (q (q (w 0x1872028c007000a 0x50c33c840905ba 0x9a42e48221107a 0x1cfc18e80b90312) (w 0x19b202cc2710e7a 0xdc008805900a2 0x460058001003a 0x5201bc0b50cd5)) (q (w 0x743368011014a 0x110405980f080a3 0x17240fa87f10442 0x4400a827103d2) (w 0x19b4005800100a2 0x7ac2b84001803a 0x2cc09d8169044e 0xf7c2e482690442))) (q (q (w 0x19a413880a504fa 0x5617380408023 0x260a00bc017000d 0x20c4ce85bd03b6) (w 0x172428684ad10a6 0x54338401d82b2 0x74264839b0cde 0x19ac20b8017062a)) (q (w 0xdc33480a50022 0x5ba008c00b0002 0xa1417d80910aae 0xa94337813b0352) (w 0x13fc33583990cda 0xb3200ac159031a 0xb7c106808f025a 0x10742f7855901d2)))))) (q (q (q (q (q (w 0x1c044ce84010fce 0x12d41548053009e 0x1724015878702ea 0x1434023856902b2) (w 0x63400a866d002f 0x16cc1098140802b 0x4ec0d4816b03c6 0x9642fa401d8d6e)) (q (w 0x1e1c2d984930e4e 0x4ec0d480d303c6 0xde1cc850d0cde 0x19b401b816b0cdd) (w 0x2840c684ff003a 0x2200ac0150136 0x14343cb8639021a 0x763c3802a8013))) (q (q (w 0x2635a8009040d 0x2427f80370cd9 0x63428680150f2e 0x2144393862a8013) (w 0x5043c3896b0eae 0x4ec0d4816b03c6 0x17240d340158a1a 0x5433480a507b6)) (q (w 0x12400b4015834a 0x2433681a5002a 0x26008800b0002 0x50411b8493032d) (w 0x6a40b580d303c6 0x4a008c13b06c6 0xc2c34e401384e2 0x17240b4401589fe)))) (q (q (q (w 0x8405c803c802f 0x20ec059831d002e 0x4400a82710e7a 0x1c00284170a1a) (w 0x14c0954011874e 0x1b9c2fd85cd0abe 0x1342d985b50b62 0x1e5c4da801302b2)) (q (w 0x267430040158a1a 0x12d4154840b00aa 0x8dc00a83bd00e2 0x1e5c4da81590026) (w 0xa3422140158a1a 0x4a008c3a70022 0x8e2009c9b50b92 0x3842768467139e))) (q (q (w 0x55c00bc129036a 0x2cc18e8013078e 0xbc138873d1076 0x1c00284170a1a) (w 0x562b480148043 0x217c49b823703f9 0x12243c2826d042a 0x21d431c813b021a)) (q (w 0x1c3cb8005082e 0x39c0b0402b8a1a 0xbe138842d0e2e 0x11a409081ed01fd) (w 0x1abc042804f0666 0x16c438485910ab2 0x105c11b87870aba 0x36a01bc4c9000a))))) (q (q (q (q (w 0x61c24784cd0156 0x105c10581f91322 0xf60038155000a 0x12d4027899d0e99) (w 0xf411b803700e2 0x26c01586ab005e 0x1420b80150142 0x840aa850d0f2e)) (q (w 0x5a008c0070022 0x2cc0ab831d078e 0x1434138873d1076 0x40088008802b) (w 0x65c0a040118016 0x17240d485dd0926 0x13fc2ce401782b2 0x612010c0070d82))) (q (q (w 0x5c01085c30066 0x17240ac8013046e 0x16c44b985588027 0x6a40b581e30282) (w 0x1aa427f86c10276 0x26c05080a5002a 0x1d2c2f78002802b 0xcc033842102e6)) (q (w 0x14342e188d5080a 0x26da001c013002a 0x6c1c681490996 0xdbc07080e71322) (w 0x9c4a0804d003a 0xe242e188d5080a 0x55428687970cda 0x2c00480110006)))) (q (q (q (w 0x19b2000c64d0002 0x940004003839e 0x6f404c84da8013 0xdc41e883dd017e) (w 0x2e1388001075e 0x100c212834702b9 0x45403787590016 0x40bd83af0012)) (q (w 0x5ec1d780090422 0x3d400080030002 0x1c00286690cd6 0x3dc00040038cd6) (w 0x59c15040038006 0x2625d80970456 0x143c48d826f026d 0x48c00181d70c7a))) (q (q (w 0x3403280f3022a 0x15941dd83cd0436 0x1f6419f83fd0826 0x2e36f800101ae) (w 0x2b405b87050729 0x406b800b0002 0x41d1866d0cce 0x153c07e82be8017)) (q (w 0xc00385070002 0x19c406586728023 0x23b416c80110722 0x3421983fd0f52) (w 0x85c45f83f107e6 0x3cc1c981cb00ba 0x35c05a8127073e 0x1b7a008c00b0002))))))) (q (q (q (q (w 0x2c000800d073e 0x400880ad016e 0x2c1d180428017 0x1c6c01d400b8002) (w 0x1ba43a289cf0072 0x2140da84ed041a 0x1cfc210829707aa 0x250446a84050e7a)) (q (w 0x406f85c30a1a 0x19aa008c2710006 0x44336400b8016 0x110a008c0f50016) (w 0xc00083ab06c6 0x171a001c01101ea 0x2ec1d780b1007e 0x433381250476))) (q (q (w 0x2c00286690006 0xe10c8001800e 0x1a62003c0010a05 0x2e00086570032) (w 0xac2008c0010b19 0x428c40138002 0x5e0008222802b 0xb2200dc0010759)) (q (w 0x4141401d8002 0x7e000801e8043 0xd2012c0010fed 0x417540278002) (w 0xbe00082f28057 0xc02019c00100ad 0x411a40358002 0xe6000870c806f)))) (q (q (q (w 0x201a00cc0010031 0x40a7403b8002 0xfe0008044807b 0x442020c0010305) (w 0x413040438002 0x11e0008062808b 0x24a000c00103e5 0x1b6c384826b04e6)) (q (w 0x1c3344049810e 0x20540d18024809b 0xacc15785650db6 0xfc100822b052a) (w 0x9401b864c804b 0x13e00e866e804b 0x941fe85670c99 0xfc3fc803a804b))) (q (q (w 0x4743c2883480a3 0x19bc1ed85c50b0e 0x201402884070076 0x134012801d007e) (w 0x9633586670cda 0x10c01e81a10019 0x5a021c04702da 0x4402380430056)) (q (w 0x1932008c02502da 0x19b400e8019004e 0x4633580250022 0x267c0858605041d) (w 0xa5c25b85c10842 0x101421a86db0e02 0x1c35540198a1a 0x6600e8019000a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429962393),(1,253),(2,8120885333),(3,213),(4,64986847182755427349848104),(5,117653516058648),(7,16980385985),(8,1835094),(9,12349448325),(10,1581241),(11,103366442385556),(12,37783396479482789045657665),(13,249),(14,229),(15,103366442164357),(16,1548475),(17,8560329705424709935237),(20,596755108982728814333239803944),(21,1220742),(22,8302007723402040770693),(23,12953419942),(24,64077680544471423838961708),(25,12953002096),(26,12953370774),(27,1515673),(28,1253525),(29,124),(30,11074052136),(31,532513),(32,1515560),(34,14429839513),(35,14429511720),(36,4612190477665109000238),(37,69521425955105633276846121),(38,84),(39,100),(48,2535603287145963891630405574819872),(52,15101255764),(58,53332153114656),(59,436900846740611104),(63,68723839295520),(69,67076719501344),(78,14942277077601376845828),(84,132506252402881),(96,463926289104052231),(103,1013427572224737344),(123,14429659176),(130,132503634845736),(135,123709689618636),(142,563003284970283025),(203,37782732347149391365619756),(223,1026926826234871904),(235,35737282355232),(236,62129655259183),(253,68726725288027),(287,1040415632871055400),(317,563017030409134125),(319,12953559214),(327,127006546526383),(334,1040450275607986308),(335,127008090284164),(347,1015895),(375,963886881375723584),(403,68727060938860),(443,37783433305411993782042685),(453,127008694296791),(527,14429642884),(528,563017030140936269),(558,16711688304),(668,1117010369560707136),(725,562985690569449504),(729,222105241501740),(737,68725987008559),(877,8389378110),(927,8389492796),(947,563017031214440493),(962,68727060865116),(980,118761685827731),(990,62129320009766),(1020,563003286044188704),(1037,68727060865084),(1050,4132476041012858945552),(1061,68726255427661),(1063,382828510462550021),(1103,8302007711854148894868),(1138,436899747228819481),(1179,67077793480783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x8fc20280770d59 0x19340038405007e 0x1c17740198032 0x6600c8383004b) (w 0xfc00380750d61 0x4401d80190d46 0x4741ea88348033 0x108404588e5084a)) (q (w 0x143400884050236 0x4400c8383004a 0x1fe435840258076 0x94351811b000e) (w 0x4420280190076 0x16ac03040198036 0x101428684210b86 0x1c29c8011007e))) (q (q (w 0x6400883830076 0xcc33a40198036 0x6600c845d0032 0xdda012c2b70021) (w 0x101449b881b03f6 0x4402784890a1a 0x4633680250032 0x12a00cc0f70cd5)) (q (w 0x1b6c02483fd089a 0x4022822d052a 0xfc06b803703ae 0x6401d8011073e) (w 0x227a000c64d0cd6 0xe7c06b80370072 0x1934000800b0022 0x2e03480108003)))) (q (q (q (w 0x41401e8021002d 0x360158029001a 0xac00680d90011 0x11c02080110736) (w 0xf5c04e40098546 0x3642580c1032e 0xe6c2378023053d 0x5c0068670802f)) (q (w 0x1fc0eb884f0b66 0x9ec008800b007e 0x13c00080090a1a 0xc35240018076) (w 0x600086668007 0x19ac00080a90021 0x1402640018ce6 0x6c33a8001000b))) (q (q (w 0x24dc0ec80308003 0x1d9c02784890f0a 0xfc000800700fe 0x1a72003c03b0a1a) (w 0x2600e8417037e 0xa005c7bd0001 0x4c20f4003800e 0xc01a8015005e)) (q (w 0x24067800b02b6 0x43a001c011000e 0x1ea414e801f005a 0x441cd838b05ce) (w 0x1b44147827f0013 0xc333800f002a 0xe0038011019e 0x199c00a80090ce1))))) (q (w 0x1cfc1938267095a 0xc003804f0912 0x19d4002866b0002 0x36) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h63 h64 h78 h79 h91 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1223,(R u63 Z2385 63),Z3690⟩,⟨(R Z376 u136 136),Z1530,(R u100 Z2692 100),Z4025⟩,⟨(R u78 Z650 78),(R u100 Z1870 100),(R u122 (R u121 Z2981 121) 122),(R u78 Z650 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2165 u105 105),Z3422,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z473,(R (R Z1603 u79 79) u127 127),Z2791,Z4075⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1937 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1077 21),(R u100 Z2257 100),Z3496,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1429 91),Z2560,Z3903⟩,⟨(R u78 Z502 78),Z1658,Z2842,Z4133⟩,⟨Z901,(R u101 Z1996 101),Z3305,Z901⟩,⟨(R u21 Z1140 21),(R u37 Z2284 37),Z3555,(R u21 Z1140 21)⟩⟩,⟨⟨Z178,(R Z1470 u157 157),(R (R Z2642 u113 113) u123 123),Z3938⟩,⟨Z566,(R (R Z1788 u33 33) u36 36),Z2911,Z566⟩,⟨Z946,(R u100 Z2054 100),Z3326,Z946⟩,⟨Z1193,(R Z2351 u14 14),Z3633,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1230,(R u63 Z2394 63),Z3742⟩,⟨(R u1 Z414 1),Z1539,Z2764,Z4032⟩,⟨(R u78 Z700 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u122 Z3094 122),(R u78 Z700 78)⟩,⟨Z1039,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428,Z1039⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2482,Z3817⟩,⟨(R Z480 u14 14),Z1614,(R Z2802 u117 117),Z4115⟩,⟨(R u78 Z817 78),Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z817 78)⟩,⟨(R u21 Z1083 21),Z2261,Z3505,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1434,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3911⟩,⟨Z521,(R (R Z1734 u33 33) u36 36),Z2859,Z4141⟩,⟨(R Z908 u17 17),Z2025,Z3309,(R Z908 u17 17)⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3598,(R u85 Z1157 85)⟩⟩,⟨⟨Z184,Z1501,(R u100 Z2676 100),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z1800 100),(R u57 Z2926 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R u57 Z2070 57),Z3352,(R u91 Z970 91)⟩,⟨Z1199,(R u78 Z2359 78),Z3641,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1256 u17 17) u27 27),Z2413,Z3749⟩,⟨(R Z429 u137 137),(R u78 Z1543 78),Z2768,Z4041⟩,⟨(R u78 Z721 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3112 57),(R u78 Z721 78)⟩,⟨(R u21 Z1046 21),(R Z2218 u105 105),Z3469,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1421 91),Z2486,Z3823⟩,⟨Z489,(R (R Z1630 u64 64) u160 160),Z2813,Z4121⟩,⟨Z822,(R u37 Z1969 37),(R u63 Z3227 63),Z822⟩,⟨(R u85 Z1106 85),(R u100 Z2266 100),Z3521,(R u85 Z1106 85)⟩⟩,⟨⟨Z152,Z1440,Z2607,Z3923⟩,⟨Z542,(R u100 Z1751 100),(R (R Z2883 u64 64) u184 184),Z4152⟩,⟨Z924,(R Z2034 u36 36),(R Z3314 u127 127),Z924⟩,⟨(R u85 Z1169 85),Z2329,Z3604,(R u85 Z1169 85)⟩⟩,⟨⟨Z188,Z1513,Z2680,(R (R Z3974 u15 15) u79 79)⟩,⟨Z612,(R u100 Z1851 100),(R u122 (R u121 Z2973 121) 122),Z612⟩,⟨(R Z985 u81 81),(R Z2086 u33 33),Z3372,(R Z985 u81 81)⟩,⟨Z1203,Z2369,Z3649,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1305,Z2437,Z3756⟩,⟨Z459,(R u63 Z1562 63),(R Z2776 u53 53),Z4069⟩,⟨Z795,(R u37 Z1910 37),Z3166,Z795⟩,⟨(R u85 Z1062 85),(R u100 Z2251 100),Z3489,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1425 91),Z2541,Z3866⟩,⟨(R u78 Z497 78),Z1654,(R u63 Z2824 63),Z4126⟩,⟨Z897,(R u37 Z1974 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z897⟩,⟨Z1129,Z2272,Z3546,Z1129⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1456 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3931⟩,⟨(R u91 Z554 91),Z1765,Z2907,(R u91 Z554 91)⟩,⟨(R Z934 u81 81),(R u100 Z2048 100),Z3321,(R Z934 u81 81)⟩,⟨Z1188,Z2340,Z3611,Z1188⟩⟩,⟨⟨(R u78 Z291 78),(R Z1524 u14 14),(R u100 Z2685 100),Z4017⟩,⟨Z616,(R u100 Z1866 100),(R u122 (R u121 Z2977 121) 122),Z616⟩,⟨Z1001,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415,Z1001⟩,⟨Z1217,(R u78 Z2374 78),Z3665,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1225,Z2387,Z3691⟩,⟨Z400,(R u78 Z1532 78),(R u100 Z2693 100),Z4026⟩,⟨(R u78 Z651 78),(R u37 Z1873 37),(R u122 (R u121 Z2982 121) 122),(R u78 Z651 78)⟩,⟨Z1018,Z2170,Z3424,Z1018⟩⟩,⟨⟨(R u65 Z65 65),(R Z1335 u89 89),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z474,Z1606,Z2793,Z4076⟩,⟨(R u78 Z814 78),(R u101 Z1940 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z814 78)⟩,⟨(R u21 Z1078 21),(R u100 Z2258 100),Z3500,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1430 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3907⟩,⟨(R u78 Z503 78),Z1712,(R (R Z2853 u117 117) u127 127),Z4134⟩,⟨Z903,Z2011,Z3306,Z903⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3557,(R u21 Z1142 21)⟩⟩,⟨⟨Z181,(R u85 Z1487 85),(R (R Z2644 u113 113) u123 123),(R (R Z3963 u15 15) u79 79)⟩,⟨Z567,(R u100 Z1796 100),(R u57 Z2923 57),Z567⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z2055 100),Z3327,(R (R Z957 u17 17) u27 27)⟩,⟨Z1194,(R Z2353 u14 14),Z3635,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R u63 Z2399 63),Z3743⟩,⟨(R u1 Z415 1),(R u78 Z1540 78),Z2765,Z4035⟩,⟨(R u78 Z701 78),(R u101 Z1889 101),(R Z3103 u123 123),(R u78 Z701 78)⟩,⟨Z1040,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430,Z1040⟩⟩,⟨⟨Z87,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2483,Z3818⟩,⟨(R Z484 u14 14),Z1620,Z2806,Z4116⟩,⟨(R u78 Z818 78),(R u37 Z1959 37),(R Z3208 u125 125),(R u78 Z818 78)⟩,⟨(R u21 Z1085 21),Z2262,Z3506,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1437,(R Z2590 u113 113),Z3914⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1735 u33 33) u36 36),Z2863,Z4144⟩,⟨Z920,Z2026,Z3310,Z920⟩,⟨(R u85 Z1166 85),(R u101 Z2311 101),Z3601,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1504,Z2677,(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1801 100),(R u57 Z2927 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),(R u57 Z2074 57),Z3353,(R u91 Z971 91)⟩,⟨Z1200,(R u78 Z2362 78),Z3642,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R (R Z2432 u79 79) u127 127),Z3752⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),Z2770,Z4046⟩,⟨(R u78 Z723 78),(R u37 Z1906 37),(R u63 (R u57 Z3117 57) 63),(R u78 Z723 78)⟩,⟨(R u21 Z1050 21),(R (R Z2219 u105 105) u123 123),Z3471,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1422 91),Z2487,Z3824⟩,⟨(R u78 Z491 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u63 Z2814 63),Z4122⟩,⟨Z883,(R u37 Z1970 37),(R u63 Z3231 63),Z883⟩,⟨(R u85 Z1108 85),(R u100 Z2267 100),Z3524,(R u85 Z1108 85)⟩⟩,⟨⟨Z155,Z1446,Z2610,Z3925⟩,⟨(R u91 Z546 91),(R u100 Z1752 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4163⟩,⟨Z926,(R u100 Z2042 100),Z3317,Z926⟩,⟨(R u85 Z1170 85),Z2330,Z3608,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1515,(R u100 Z2681 100),(R (R Z3977 u15 15) u79 79)⟩,⟨Z613,(R u100 Z1853 100),(R u122 (R u121 Z2974 121) 122),Z613⟩,⟨Z989,Z2117,Z3376,Z989⟩,⟨Z1206,(R u78 Z2370 78),Z3651,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,Z3757⟩,⟨Z462,(R (R Z1574 u15 15) u27 27),(R Z2777 u53 53),Z4070⟩,⟨Z796,(R u37 Z1911 37),Z3167,Z796⟩,⟨(R u85 Z1066 85),(R u100 Z2254 100),Z3491,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1426 91),Z2547,Z3868⟩,⟨(R u78 Z498 78),Z1655,(R Z2829 u53 53),Z4129⟩,⟨Z898,(R Z1983 u167 167),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z898⟩,⟨(R u21 Z1130 21),Z2276,Z3548,(R u21 Z1130 21)⟩⟩,⟨⟨Z175,(R u21 Z1458 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3932⟩,⟨(R u91 Z558 91),Z1782,Z2908,(R u91 Z558 91)⟩,⟨Z936,(R u100 Z2049 100),Z3322,Z936⟩,⟨Z1189,Z2341,Z3612,Z1189⟩⟩,⟨⟨(R Z296 u69 69),(R Z1525 u14 14),(R u100 Z2689 100),Z4019⟩,⟨Z617,(R u100 Z1867 100),(R u122 (R u121 Z2978 121) 122),Z617⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1218,(R u78 Z2375 78),Z3666,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1226,(R u63 Z2388 63),Z3694⟩,⟨Z403,Z1537,Z2695,Z4027⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1875 37),(R u122 Z2998 122),(R (R Z670 u69 69) u79 79)⟩,⟨Z1029,Z2188,Z3425,Z1029⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1375 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3811⟩,⟨Z475,Z1608,Z2794,Z4077⟩,⟨(R u78 Z815 78),(R u101 Z1941 101),(R (R Z3182 u64 64) u190 190),(R u78 Z815 78)⟩,⟨(R u21 Z1080 21),Z2259,Z3501,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1431,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3908⟩,⟨Z512,Z1729,(R (R Z2856 u117 117) u127 127),Z4137⟩,⟨(R Z904 u17 17),Z2019,Z3307,(R Z904 u17 17)⟩,⟨(R u21 Z1143 21),(R u37 Z2290 37),Z3560,(R u21 Z1143 21)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1496 u89 89) u125 125),(R Z2645 u123 123),(R (R Z3964 u15 15) u79 79)⟩,⟨Z570,(R u100 Z1797 100),(R u57 Z2924 57),Z570⟩,⟨(R (R Z962 u17 17) u27 27),Z2057,Z3328,(R (R Z962 u17 17) u27 27)⟩,⟨Z1195,(R Z2354 u14 14),Z3637,Z1195⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),(R Z2404 u15 15),Z3746⟩,⟨(R u1 Z420 1),Z1541,Z2766,Z4039⟩,⟨(R u78 Z718 78),(R u101 Z1891 101),(R u63 (R u57 Z3106 57) 63),(R u78 Z718 78)⟩,⟨Z1041,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3443,Z1041⟩⟩,⟨⟨Z88,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2484,Z3820⟩,⟨(R u78 Z486 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u63 Z2811 63),Z4117⟩,⟨(R u78 Z819 78),(R u37 Z1960 37),(R u63 Z3225 63),(R u78 Z819 78)⟩,⟨(R Z1102 u150 150),(R u100 Z2263 100),Z3517,(R Z1102 u150 150)⟩⟩,⟨⟨Z141,Z1438,Z2594,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1749 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4146⟩,⟨Z921,Z2031,(R Z3311 u127 127),Z921⟩,⟨(R u85 Z1167 85),(R u101 Z2317 101),Z3602,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1507,Z2678,(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1811,(R u57 Z2928 57),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),(R u57 Z2076 57),Z3357,(R u91 Z980 91)⟩,⟨Z1201,(R u78 Z2365 78),Z3644,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1294,(R (R Z2434 u79 79) u127 127),Z3753⟩,⟨(R u65 Z443 65),Z1553,Z2771,Z4048⟩,⟨Z777,(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2220 u105 105) u123 123),Z3475,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1423 91),(R u57 Z2490 57),Z3825⟩,⟨(R u78 Z492 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u63 Z2815 63),Z4124⟩,⟨Z894,(R u37 Z1971 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z894⟩,⟨(R u85 Z1109 85),Z2268,Z3525,(R u85 Z1109 85)⟩⟩,⟨⟨Z158,(R u21 Z1449 21),Z2613,Z3929⟩,⟨Z547,(R u100 Z1753 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z547⟩,⟨(R Z930 u81 81),(R u100 Z2043 100),Z3318,(R Z930 u81 81)⟩,⟨Z1182,Z2332,Z3609,Z1182⟩⟩,⟨⟨(R u78 Z284 78),Z1518,Z2682,(R (R Z3978 u15 15) u79 79)⟩,⟨Z614,(R u100 Z1857 100),(R u122 (R u121 Z2975 121) 122),Z614⟩,⟨Z990,Z2124,Z3412,Z990⟩,⟨Z1213,(R u78 Z2371 78),Z3661,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,Z3769⟩,⟨Z463,(R u91 Z1580 91),(R Z2778 u53 53),Z4071⟩,⟨Z797,(R u37 Z1913 37),Z3178,Z797⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2255,Z3493,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z113 u131 131),(R u91 Z1427 91),Z2548,(R (R Z3897 u15 15) u79 79)⟩,⟨Z499,Z1656,Z2838,Z4130⟩,⟨Z899,(R u101 Z1987 101),Z3301,Z899⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3551,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1461 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3933⟩,⟨(R Z560 u79 79),Z1785,Z2909,(R Z560 u79 79)⟩,⟨Z942,Z2051,Z3323,Z942⟩,⟨Z1191,Z2343,Z3613,Z1191⟩⟩,⟨⟨Z370,Z1527,(R u100 Z2690 100),Z4023⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1868 100),(R u122 (R u121 Z2979 121) 122),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3418,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1219,Z2382,Z3668,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1228,(R u63 Z2390 63),Z3697⟩,⟨(R u1 Z408 1),(R u78 Z1538 78),Z2753,Z4030⟩,⟨(R u78 Z698 78),(R u37 Z1879 37),Z3052,(R u78 Z698 78)⟩,⟨Z1037,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427,Z1037⟩⟩,⟨⟨(R u65 Z69 65),(R u91 (R Z1388 u89 89) 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩,⟨Z479,Z1609,Z2795,Z4114⟩,⟨(R u78 Z816 78),Z1957,(R (R Z3183 u58 58) u190 190),(R u78 Z816 78)⟩,⟨(R u21 Z1081 21),(R u100 Z2260 100),Z3503,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1432,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3910⟩,⟨Z516,Z1732,(R (R Z2858 u117 117) u127 127),Z4139⟩,⟨(R Z906 u17 17),Z2020,Z3308,(R Z906 u17 17)⟩,⟨(R u21 Z1144 21),(R Z2299 u173 173),Z3561,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1500,(R (R Z2646 u113 113) u123 123),(R (R Z3966 u15 15) u79 79)⟩,⟨Z576,(R u100 Z1799 100),(R u57 Z2925 57),Z576⟩,⟨(R u91 Z967 91),(R u57 Z2067 57),Z3351,(R u91 Z967 91)⟩,⟨Z1196,Z2358,Z3639,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1254 57),Z2409,Z3747⟩,⟨(R u1 Z421 1),(R u78 Z1542 78),Z2767,Z4040⟩,⟨(R u78 Z720 78),(R u101 Z1895 101),(R u57 Z3111 57),(R u78 Z720 78)⟩,⟨(R u21 Z1044 21),(R (R Z2217 u105 105) u123 123),Z3449,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2485,Z3821⟩,⟨Z488,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2812,Z4120⟩,⟨Z821,(R u37 Z1961 37),(R u63 Z3226 63),Z821⟩,⟨(R u85 Z1103 85),(R u100 Z2264 100),Z3519,(R u85 Z1103 85)⟩⟩,⟨⟨Z149,Z1439,Z2606,Z3922⟩,⟨(R u91 Z541 91),(R u100 Z1750 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4150⟩,⟨Z923,(R Z2033 u36 36),(R Z3312 u127 127),Z923⟩,⟨(R u85 Z1168 85),(R (R Z2325 u105 105) u125 125),Z3603,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1511,(R u100 Z2679 100),(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z1845 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),(R u57 Z2080 57),Z3359,(R u91 Z982 91)⟩,⟨Z1202,(R u78 Z2368 78),Z3645,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1296,Z2435,Z3755⟩,⟨(R (R Z455 u89 89) u105 105),(R u63 Z1557 63),(R Z2774 u53 53),Z4068⟩,⟨Z794,(R u37 Z1908 37),Z3158,Z794⟩,⟨(R u85 Z1060 85),(R (R Z2222 u105 105) u123 123),Z3488,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1424 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3854⟩,⟨(R u78 Z496 78),Z1653,(R u63 Z2823 63),Z4125⟩,⟨Z896,(R u37 Z1972 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z896⟩,⟨(R u85 Z1112 85),(R u100 Z2269 100),Z3545,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1452 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3930⟩,⟨(R u91 Z548 91),(R Z1763 u97 97),Z2889,(R u91 Z548 91)⟩,⟨(R Z932 u81 81),Z2045,Z3319,(R Z932 u81 81)⟩,⟨Z1187,Z2335,Z3610,Z1187⟩⟩,⟨⟨(R u78 Z288 78),(R Z1521 u14 14),(R u100 Z2683 100),(R (R Z3979 u15 15) u79 79)⟩,⟨Z615,(R u100 Z1865 100),(R u122 (R u121 Z2976 121) 122),Z615⟩,⟨Z992,Z2135,Z3413,Z992⟩,⟨Z1215,(R u78 Z2373 78),Z3663,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z3773⟩,⟨Z469,(R u91 Z1584 91),Z2790,Z4072⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1914 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z799 u14 14) u15 15)⟩,⟨Z1076,Z2256,Z3495,Z1076⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1428 91),Z2551,Z3901⟩,⟨Z500,Z1657,Z2839,Z4131⟩,⟨Z900,(R u101 Z1995 101),Z3304,Z900⟩,⟨(R u21 Z1133 21),(R u37 Z2281 37),Z3553,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1464 21),(R (R Z2641 u113 113) u123 123),Z3936⟩,⟨Z565,(R (R Z1787 u33 33) u36 36),Z2910,Z565⟩,⟨Z943,Z2052,Z3325,Z943⟩,⟨Z1192,Z2346,Z3632,Z1192⟩⟩,⟨⟨(R Z375 u136 136),(R u78 Z1529 78),Z2691,Z4024⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1869 100),(R u122 (R u121 Z2980 121) 122),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3420,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1221,Z2383,Z3670,Z1221⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
