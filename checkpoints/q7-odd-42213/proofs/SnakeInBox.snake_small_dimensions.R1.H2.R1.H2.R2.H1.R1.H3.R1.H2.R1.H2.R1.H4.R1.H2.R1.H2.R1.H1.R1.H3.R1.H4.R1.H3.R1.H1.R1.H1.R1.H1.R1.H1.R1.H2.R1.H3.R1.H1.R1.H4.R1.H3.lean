import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2510930 : Store4 := (node (node (node (node (node (lf 57349) (lf 4161241136) (lf 68726725247036) (lf 15301697636)) (node (lf 29139004465157) (lf 7315497029) (lf 3195197) (lf 29139004465157)) (node (lf 1368103) (lf 68725718556749) (lf 116557896908816) (lf 1368103)) (node (lf 797232803100295312) (lf 909419) (lf 98967321215016) (lf 797232803100295312))) (node (node (lf 2483101701) (lf 97926681079912863791333380) (lf 3195139) (lf 16912466044)) (node (lf 47830836371475) (lf 14966972615) (lf 3260743) (lf 47830836371475)) (node (lf 97318121824421) (lf 1826911) (lf 10469818396) (lf 97318121824421)) (node (lf 103915996881045) (lf 139104396091621) (lf 116560312827956) (lf 103915996881045))) (node (node (lf 4765048839) (lf 113812943986823) (lf 3326229) (lf 4765048839)) (node (lf 990895282651824268) (lf 5839167571) (lf 3293533) (lf 990895282651824268)) (node (lf 1925307) (lf 106993846205060452603936802) (lf 876574) (lf 1925307)) (node (lf 1548349) (lf 62129856716849) (lf 1597542) (lf 1548349))) (node (node (lf 13490069641) (lf 647245) (lf 3162407) (lf 13490069641)) (node (lf 811043) (lf 51682885648454) (lf 3211631) (lf 811043)) (node (lf 7449600047) (lf 56631493189671) (lf 14228414548) (lf 7449600047)) (node (lf 139100905971885) (lf 67076786634802) (lf 14227783764) (lf 139100905971885)))) (node (node (node (lf 286727) (lf 811075) (lf 139104060407996) (lf 876646)) (node (lf 10182836931262867980292) (lf 14832738501) (lf 3309887) (lf 10182836931262867980292)) (node (lf 10846892702916925472774) (lf 12839492372788973043788) (lf 15771762704) (lf 10846892702916925472774)) (node (lf 3557187603) (lf 1958123) (lf 116559507521576) (lf 3557187603))) (node (node (lf 4630814725) (lf 117111478853765) (lf 3293443) (lf 4630814725)) (node (lf 1237127) (lf 62127843418185) (lf 3195211) (lf 1237127)) (node (lf 8560081976655523119240) (lf 69825364418639) (lf 138548935098396) (lf 8560081976655523119240)) (node (lf 103366241058964) (lf 62129856897103) (lf 12080472116) (lf 103366241058964))) (node (node (lf 40134925950983) (lf 40136939708425) (lf 3277079) (lf 40134925950983)) (node (lf 6375596055) (lf 5839151123) (lf 3293535) (lf 6375596055)) (node (lf 7315267629) (lf 55531981545509) (lf 1032222) (lf 7315267629)) (node (lf 68723570860085) (lf 62129655382064) (lf 16913031292) (lf 68723570860085))) (node (node (lf 1187857) (lf 876635) (lf 3309863) (lf 1187857)) (node (lf 29140078370853) (lf 1794139) (lf 3252619) (lf 29140078370853)) (node (lf 1450033) (lf 56631426072614) (lf 15302156388) (lf 1450033)) (node (lf 4228341791) (lf 8523833435) (lf 15772319828) (lf 4228341791)))) (node (node (node (lf 1597573) (lf 46734412161093) (lf 69826438225983) (lf 1032294)) (node (lf 117108525670547) (lf 6375989319) (lf 3195205) (lf 117108525670547)) (node (lf 26940786663461) (lf 16980353243) (lf 10940022812) (lf 26940786663461)) (node (lf 33538661834789) (lf 62129722662957) (lf 11275165736) (lf 33538661834789))) (node (node (lf 13221666949) (lf 47834058006599) (lf 3178761) (lf 13221666949)) (node (lf 101165137297544) (lf 14027448521) (lf 3342667) (lf 101165137297544)) (node (lf 483373) (lf 12913288357382577569822) (lf 12080021534) (lf 483373)) (node (lf 1515701) (lf 69826438291503) (lf 12080627764) (lf 1515701))) (node (node (lf 9740205138888510980100) (lf 40136872591368) (lf 3293473) (lf 9740205138888510980100)) (node (lf 253981) (lf 50583239802900) (lf 3228003) (lf 253981)) (node (lf 7315234829) (lf 55531914428452) (lf 12080930868) (lf 7315234829)) (node (lf 8389107765) (lf 8892402629997261095088) (lf 13422477384) (lf 8389107765))) (node (node (lf 3422724115) (lf 1695939) (lf 3244331) (lf 3422724115)) (node (lf 55528088969221) (lf 6376087635) (lf 3309947) (lf 55528088969221)) (node (lf 3288703017) (lf 128108474212521) (lf 1335403) (lf 3288703017)) (node (lf 8523341855) (lf 2072701) (lf 15301640278) (lf 8523341855)))) (node (node (node (lf 1597587) (lf 55530236715013) (lf 69826371108926) (lf 16913358972)) (node (lf 12147925125) (lf 7449731087) (lf 3342661) (lf 12147925125)) (node (lf 26391030841380) (lf 14832803997) (lf 109961632350236) (lf 26391030841380)) (node (lf 32988906012708) (lf 68726792429613) (lf 11275321384) (lf 32988906012708))) (node (node (lf 2617319431) (lf 56629748359175) (lf 3178773) (lf 2617319431)) (node (lf 4093878293) (lf 16174948553) (lf 3178845) (lf 4093878293)) (node (lf 10994736881380318609442) (lf 140752388325584) (lf 14227767326) (lf 10994736881380318609442)) (node (lf 4094124083) (lf 110621361574202983892762670) (lf 704579) (lf 4094124083))) (node (node (lf 9731907717) (lf 936859236700815496) (lf 3227941) (lf 9731907717)) (node (lf 1335331) (lf 14765695124) (lf 3195245) (lf 1335331)) (node (lf 4228259887) (lf 129757943210148) (lf 1597603) (lf 4228259887)) (node (lf 68723570810925) (lf 1007667) (lf 15772221512) (lf 68723570810925))) (node (node (lf 1220629) (lf 5436448837) (lf 3309873) (lf 1220629)) (node (lf 88255274414894044026257412) (lf 1810525) (lf 9663963152) (lf 88255274414894044026257412)) (node (lf 7583703081) (lf 128108407095464) (lf 16912449571) (lf 7583703081)) (node (lf 4228358193) (lf 68727664902236) (lf 16107044950) (lf 4228358193))))) (node (node (node (node (lf 155653) (lf 565315) (lf 141304224653501) (lf 15772450916)) (node (lf 46731190509573) (lf 5167947789) (lf 3162431) (lf 46731190509573)) (node (lf 25841275035655) (lf 51132995575837) (lf 9664380944) (lf 25841275035655)) (node (lf 1080961229026328744) (lf 876643) (lf 11274838056) (lf 1080961229026328744))) (node (node (lf 4630585349) (lf 97926681115943859833552900) (lf 3227907) (lf 4630585349)) (node (lf 47830836371463) (lf 16040714439) (lf 3293511) (lf 47830836371463)) (node (lf 128104984289447) (lf 69825364451415) (lf 10469859356) (lf 128104984289447)) (node (lf 103366442524836) (lf 9298240007368015970476) (lf 12080300084) (lf 103366442524836))) (node (node (lf 10134560903) (lf 113263053914246) (lf 3162391) (lf 10134560903)) (node (lf 2080595991) (lf 6107603027) (lf 3342685) (lf 2080595991)) (node (lf 1053944579064430754) (lf 1876069) (lf 1925150) (lf 1053944579064430754)) (node (lf 4094124085) (lf 62129789829200) (lf 1925187) (lf 4094124085))) (node (node (lf 13490266249) (lf 745549) (lf 3211559) (lf 13490266249)) (node (lf 1351843) (lf 51682885648406) (lf 3285391) (lf 1351843)) (node (lf 4058562945784431820814) (lf 61029808136231) (lf 704547) (lf 4058562945784431820814)) (node (lf 139100905971869) (lf 8523849851) (lf 125358553464916) (lf 139100905971869)))) (node (node (node (lf 286739) (lf 1614019) (lf 1153060608667254972) (lf 1925222)) (node (lf 10537312403) (lf 5436465223) (lf 3326271) (lf 10537312403)) (node (lf 10847144907794593103878) (lf 12839352759550854397980) (lf 131951059927056) (lf 10847144907794593103878)) (node (lf 3959840787) (lf 1941613) (lf 11274993704) (lf 3959840787))) (node (node (lf 10000343173) (lf 125908377247941) (lf 3318163) (lf 10000343173)) (node (lf 101165137297544) (lf 62127843385361) (lf 3244363) (lf 101165137297544)) (node (lf 8560118005452542083208) (lf 52232641437727) (lf 10470015004) (lf 8560118005452542083208)) (node (lf 846777897163456660) (lf 69826572574799) (lf 15772057652) (lf 846777897163456660))) (node (node (lf 40134925950981) (lf 44535120453641) (lf 3293463) (lf 40134925950981)) (node (lf 6375596047) (lf 1744981) (lf 3318163) (lf 6375596047)) (node (lf 4094009381) (lf 59930162274341) (lf 11274616867) (lf 4094009381)) (node (lf 68723570860061) (lf 141303419314353) (lf 1032259) (lf 68723570860061))) (node (node (lf 5435957257) (lf 12175328519692063703106) (lf 3326247) (lf 5435957257)) (node (lf 55528357437477) (lf 6376104027) (lf 3162491) (lf 55528357437477)) (node (lf 3288719401) (lf 60480052314150) (lf 835619) (lf 3288719401)) (node (lf 8523341883) (lf 8523833403) (lf 131955623329876) (lf 8523341883)))) (node (node (node (lf 1335431) (lf 55530505183301) (lf 69827176546398) (lf 16107044971)) (node (lf 10537312389) (lf 7449731143) (lf 3227973) (lf 10537312389)) (node (lf 22542605918217) (lf 139103053766869) (lf 92369446043676) (lf 22542605918217)) (node (lf 33538661834773) (lf 68727060930637) (lf 15771959336) (lf 33538661834773))) (node (node (lf 13221798021) (lf 56630151028807) (lf 3211529) (lf 13221798021)) (node (lf 12349259912) (lf 14027432137) (lf 3178833) (lf 12349259912)) (node (lf 483375) (lf 140752388325584) (lf 548894) (lf 483375)) (node (lf 1515689) (lf 110621361578709332567834702) (lf 13422362691) (lf 1515689))) (node (node (lf 9731907719) (lf 43985364631560) (lf 3326241) (lf 9731907719)) (node (lf 253969) (lf 46734747664404) (lf 3309923) (lf 253969)) (node (lf 3984766962290204639244) (lf 59380406452260) (lf 548899) (lf 3984766962290204639244)) (node (lf 8389107757) (lf 9445818464107209818288) (lf 125357748158536) (lf 8389107757))) (node (node (lf 1812127763) (lf 1794243) (lf 3260715) (lf 1812127763)) (node (lf 55528894341157) (lf 8255168603) (lf 3342715) (lf 55528894341157)) (node (lf 26941055115281) (lf 132506789159081) (lf 1925283) (lf 26941055115281)) (node (lf 69823216705567) (lf 68727732019293) (lf 835670) (lf 69823216705567)))) (node (node (node (lf 873787397950718084) (lf 55531042086981) (lf 17249050865) (lf 1032299)) (node (lf 14295408773) (lf 4058707078566841466894) (lf 3162439) (lf 14295408773)) (node (lf 22542538801160) (lf 16980353181) (lf 116558702215196) (lf 22542538801160)) (node (lf 32988906012692) (lf 110016382146554406048989228) (lf 12080144436) (lf 32988906012692))) (node (node (lf 4764803079) (lf 56630687948871) (lf 3227925) (lf 4764803079)) (node (lf 6241361941) (lf 14027399313) (lf 3195229) (lf 6241361941)) (node (lf 1417379) (lf 17181688016) (lf 704542) (lf 1417379)) (node (lf 4228341811) (lf 1974385) (lf 1597526) (lf 4228341811))) (node (node (lf 11342520453) (lf 1044945627757707400) (lf 3260709) (lf 11342520453)) (node (lf 303139) (lf 14295793812) (lf 3244397) (lf 303139)) (node (lf 7449485359) (lf 127558718357668) (lf 13422362659) (lf 7449485359)) (node (lf 68723570810909) (lf 811091) (lf 131954818023496) (lf 68723570810909))) (node (node (lf 29139004465171) (lf 6241787981) (lf 3227955) (lf 29139004465171)) (node (lf 99517145063557) (lf 68725718605909) (lf 92368640737296) (lf 99517145063557)) (node (lf 7583703057) (lf 131957033337000) (lf 16912769148) (lf 7583703057)) (node (lf 516157) (lf 68727664902204) (lf 16912449622) (lf 516157))))) (node (node (node (node (lf 286725) (lf 581699) (lf 140754468831452) (lf 131956697071716)) (node (lf 46732801187861) (lf 7315628109) (lf 3211583) (lf 46732801187861)) (node (lf 56628003282983) (lf 68725718556701) (lf 125353990062096) (lf 56628003282983)) (node (lf 1080961229026328720) (lf 1007723) (lf 13087604776) (lf 1080961229026328720))) (node (node (lf 2483200005) (lf 117111747322053) (lf 3252619) (lf 2483200005)) (node (lf 1252017190627065862) (lf 1712209) (lf 3342663) (lf 1252017190627065862)) (node (lf 128105521225897) (lf 52232909938719) (lf 15771861020) (lf 128105521225897)) (node (lf 103366442524820) (lf 1957999) (lf 125356405981236) (lf 103366442524820))) (node (node (lf 7305658333200028598407) (lf 1646665) (lf 3211543) (lf 7305658333200028598407)) (node (lf 6375596059) (lf 5704933395) (lf 3211615) (lf 6375596059)) (node (lf 3288703013) (lf 59930162520133) (lf 16107044894) (lf 3288703013)) (node (lf 4094124061) (lf 62129789829168) (lf 1925315) (lf 4094124061))) (node (node (lf 86321394720901) (lf 876621) (lf 3227943) (lf 86321394720901)) (node (lf 1368227) (lf 47834259308566) (lf 3309935) (lf 1368227)) (node (lf 12819243183) (lf 60480052543558) (lf 1335382) (lf 12819243183)) (node (lf 851282596235411612) (lf 8389615707) (lf 14227914836) (lf 851282596235411612)))) (node (node (node (lf 9518817198302440767492) (lf 1630403) (lf 69827243663455) (lf 16107044966)) (node (lf 12147925139) (lf 6376005711) (lf 3350935) (lf 12147925139)) (node (lf 11342766215) (lf 12839492372788972978204) (lf 10469228572) (lf 11342766215)) (node (lf 11289668610479358230546) (lf 68727060930661) (lf 125355600674856) (lf 11289668610479358230546))) (node (node (lf 11074084997) (lf 8412634141899923931268) (lf 3326211) (lf 11074084997)) (node (lf 10067542152) (lf 12396576851988690042896) (lf 3260747) (lf 10067542152)) (node (lf 385069) (lf 69825364418591) (lf 1335326) (lf 385069)) (node (lf 104465954029718) (lf 69826572574767) (lf 131953475846196) (lf 104465954029718))) (node (node (lf 40134926016521) (lf 44535120437257) (lf 3326231) (lf 40134926016521)) (node (lf 6375858207) (lf 51132995510293) (lf 3342687) (lf 6375858207)) (node (lf 7315234853) (lf 59380406698052) (lf 11275624488) (lf 7315234853)) (node (lf 4094074925) (lf 9445818464107210014928) (lf 1597566) (lf 4094074925))) (node (node (lf 1543675923) (lf 1679555) (lf 3162411) (lf 1543675923)) (node (lf 29139809902597) (lf 8255152219) (lf 3187075) (lf 29139809902597)) (node (lf 26941189333009) (lf 132506789388489) (lf 1335398) (lf 26941189333009)) (node (lf 4228243487) (lf 8255135803) (lf 138552693194836) (lf 4228243487)))) (node (node (node (lf 1597575) (lf 55531042054213) (lf 69827176546366) (lf 16108052592)) (node (lf 12147990677) (lf 5302181903) (lf 3260741) (lf 12147990677)) (node (lf 26940786663433) (lf 14832804045) (lf 98966515908636) (lf 26940786663433)) (node (lf 29140480991253) (lf 68727060930605) (lf 131952670539816) (lf 29140480991253))) (node (node (lf 1105927) (lf 56630687899719) (lf 3227913) (lf 1105927)) (node (lf 12349243528) (lf 16174948557) (lf 3211601) (lf 12349243528)) (node (lf 483363) (lf 14899970256) (lf 1597470) (lf 483363)) (node (lf 12416622761) (lf 110620845065368920025317422) (lf 13423370312) (lf 12416622761))) (node (node (lf 11342520455) (lf 43985364615176) (lf 3178789) (lf 11342520455)) (node (lf 237585) (lf 50583239688212) (lf 3342691) (lf 237585)) (node (lf 12684992677) (lf 128108474179749) (lf 1597475) (lf 12684992677)) (node (lf 8389107741) (lf 1007715) (lf 13422608456) (lf 8389107741))) (node (node (lf 3422740499) (lf 1053962173398220994) (lf 3309867) (lf 3422740499)) (node (lf 55528894275589) (lf 4501428942933745877018) (lf 85771570872336) (lf 55528894275589)) (node (lf 7583703085) (lf 131957033566408) (lf 16107044899) (lf 7583703085)) (node (lf 69823216607263) (lf 68727731888189) (lf 876630) (lf 69823216607263)))) (node (node (node (lf 1089541) (lf 55531042021381) (lf 3162371) (lf 1925246)) (node (lf 14295670933) (lf 14027448519) (lf 3211591) (lf 14295670933)) (node (lf 26391030841352) (lf 139103053717709) (lf 10469687324) (lf 26391030841352)) (node (lf 29140413874196) (lf 110016824881924623630434348) (lf 13087703092) (lf 29140413874196))) (node (node (lf 2617434119) (lf 56630687883271) (lf 3277077) (lf 2617434119)) (node (lf 6241624093) (lf 132505178546321) (lf 3244381) (lf 6241624093)) (node (lf 1925293) (lf 17181671632) (lf 15301640222) (lf 1925293)) (node (lf 8254906427) (lf 62129856946257) (lf 15302418532) (lf 8254906427))) (node (node (lf 13490004101) (lf 1044949476249747592) (lf 3309861) (lf 13490004101)) (node (lf 319523) (lf 120960574849172) (lf 3309933) (lf 319523)) (node (lf 4228243495) (lf 129757741613220) (lf 13423108168) (lf 4228243495)) (node (lf 95509714816837451367415836) (lf 811059) (lf 138551887888456) (lf 95509714816837451367415836))) (node (node (lf 46731190509587) (lf 7315529805) (lf 3277107) (lf 46731190509587)) (node (lf 125906229469349) (lf 51133398294557) (lf 98965710602256) (lf 125906229469349)) (node (lf 91882494582086001678942224) (lf 1925227) (lf 1032227) (lf 91882494582086001678942224)) (node (lf 516145) (lf 68727664771132) (lf 1032278) (lf 516145))))) (node (node (node (node (lf 155655) (lf 680003) (lf 140754468831420) (lf 15301853284)) (node (lf 46732801122309) (lf 6241755149) (lf 3277119) (lf 46732801122309)) (node (lf 56627600613383) (lf 68725718491165) (lf 9664512016) (lf 56627600613383)) (node (lf 3959857203) (lf 1941739) (lf 109962437656616) (lf 3959857203))) (node (node (lf 4630683653) (lf 125908377215173) (lf 3260675) (lf 4630683653)) (node (lf 1237139) (lf 62127843434569) (lf 3162443) (lf 1237139)) (node (lf 6789194545579406164104) (lf 69825364451359) (lf 131951865233436) (lf 6789194545579406164104)) (node (lf 101167217803412) (lf 69826572574823) (lf 12080431156) (lf 101167217803412))) (node (node (lf 1122313) (lf 44535120453701) (lf 3227927) (lf 1122313)) (node (lf 4228112407) (lf 6107619411) (lf 3277151) (lf 4228112407)) (node (lf 4094042157) (lf 59930162520101) (lf 16912449566) (lf 4094042157)) (node (lf 8389107771) (lf 62129789599792) (lf 16107724912) (lf 8389107771))) (node (node (lf 113261375783055) (lf 745551) (lf 3260711) (lf 113261375783055)) (node (lf 1351717) (lf 51682885550102) (lf 3342703) (lf 1351717)) (node (lf 12819226767) (lf 60480052543526) (lf 15301640227) (lf 12819226767)) (node (lf 1564735) (lf 8389615675) (lf 14227955796) (lf 1564735)))) (node (node (node (lf 1335429) (lf 1613893) (lf 69827243532351) (lf 16912449638)) (node (lf 14295408787) (lf 7449747535) (lf 3178821) (lf 14295408787)) (node (lf 1384489) (lf 14832853205) (lf 10469269532) (lf 1384489)) (node (lf 1482805) (lf 62129722662989) (lf 11275124776) (lf 1482805))) (node (node (lf 13221568645) (lf 1630279) (lf 3350935) (lf 13221568645)) (node (lf 12349259924) (lf 12396716465226540220432) (lf 3293515) (lf 12349259924)) (node (lf 368675) (lf 69825364353055) (lf 11274616862) (lf 368675)) (node (lf 12416622761) (lf 69826438291535) (lf 138550545711156) (lf 12416622761))) (node (node (lf 9740061023700435124228) (lf 43985364631620) (lf 3244321) (lf 9740061023700435124228)) (node (lf 34636696870935) (lf 50583239802948) (lf 3162467) (lf 34636696870935)) (node (lf 7315365933) (lf 59380406698020) (lf 12080021539) (lf 7315365933)) (node (lf 4094074909) (lf 9445818464107210014896) (lf 116561655005256) (lf 4094074909))) (node (node (lf 1812111379) (lf 1794253) (lf 3195179) (lf 1812111379)) (node (lf 55528894308389) (lf 6241869851) (lf 3219847) (lf 55528894308389)) (node (lf 7583703087) (lf 132506789388457) (lf 876579) (lf 7583703087)) (node (lf 8523341871) (lf 114248139091603012690067514) (lf 14228111444) (lf 8523341871)))) (node (node (node (lf 1335443) (lf 46734143692805) (lf 69827176415294) (lf 16912449643)) (node (lf 14295474325) (lf 7449862223) (lf 3293509) (lf 14295474325)) (node (lf 26940786647049) (lf 16980353237) (lf 13087506460) (lf 26940786647049)) (node (lf 33538661720085) (lf 68726792429645) (lf 138549740404776) (lf 33538661720085))) (node (node (lf 1543577607) (lf 47833655336967) (lf 3326217) (lf 1543577607)) (node (lf 1286173) (lf 14027432081) (lf 3293521) (lf 1286173)) (node (lf 876603) (lf 17181688028) (lf 13422362654) (lf 876603)) (node (lf 4228358203) (lf 110621361578709332567638062) (lf 14228676692) (lf 4228358203))) (node (node (lf 13490004103) (lf 1044949476249747652) (lf 3195173) (lf 13490004103)) (node (lf 158331687895056) (lf 14765695172) (lf 3178861) (lf 158331687895056)) (node (lf 3288719399) (lf 129757943210180) (lf 1335363) (lf 3288719399)) (node (lf 33538661785629) (lf 1007699) (lf 13422649416) (lf 33538661785629))) (node (node (lf 10134659219) (lf 1679437) (lf 3326251) (lf 10134659219)) (node (lf 88255274378863047984037892) (lf 14967087323) (lf 9663922192) (lf 88255274378863047984037892)) (node (lf 3288670225) (lf 131957033566376) (lf 16107462768) (lf 3288670225)) (node (lf 11732696719070832476190) (lf 68726792364093) (lf 1925206) (lf 11732696719070832476190)))) (node (node (node (lf 1409359877) (lf 97926090784102505085681668) (lf 3187075) (lf 16107159664)) (node (lf 1237015) (lf 14966989007) (lf 3227975) (lf 1237015)) (node (lf 26391030824968) (lf 139103053717661) (lf 125354795368476) (lf 26391030824968)) (node (lf 32988905898004) (lf 110016824868412175078228012) (lf 109963242962996) (lf 32988905898004))) (node (node (lf 4764917767) (lf 98531217785703672605851654) (lf 3293461) (lf 4764917767)) (node (lf 3394471141484863324172) (lf 16174948497) (lf 3277149) (lf 3394471141484863324172)) (node (lf 1925295) (lf 6913040483) (lf 835614) (lf 1925295)) (node (lf 4501284810151336230938) (lf 62129856946225) (lf 835651) (lf 4501284810151336230938))) (node (node (lf 11342585993) (lf 1044949476249731208) (lf 3326245) (lf 11342585993)) (node (lf 417827) (lf 52232641372183) (lf 3342701) (lf 417827)) (node (lf 7449468967) (lf 61029808365639) (lf 14227767331) (lf 7449468967)) (node (lf 139100906021045) (lf 679987) (lf 13422805064) (lf 139100906021045))) (node (node (lf 46732801122323) (lf 6241755205) (lf 3309875) (lf 46732801122323)) (node (lf 8412490009117514285188) (lf 68725718605853) (lf 109960827043856) (lf 8412490009117514285188)) (node (lf 132503030800529) (lf 893035) (lf 1335422) (lf 132503030800529)) (node (lf 499761) (lf 563017030879117372) (lf 15301656676) (lf 499761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb821f7c38507dd 0xf8c20b4623846a 0x189e16082e28c4b 0xb9a314c3d7082d) (w 0xe9c20a462b846a 0xe84018822c8c5b 0xc620282d705b2 0xff2116c2c105a1)) (q (w 0x138c233462f87c6 0x18c619f836488cf 0xcca319c09d05b1 0xf5c20943338572) (w 0xb5a31bc2e10c6b 0x11140524225844a 0x145404e851a8c73 0x18ee15c833c8a2b))) (q (q (w 0x112a31ec3a10815 0x132c257442b8856 0x112e09c826b08ea 0xa5614a82990c6d) (w 0xa6609c842f08ed 0xd4223bc10d0359 0x13a4223463787ba 0x25404b85a0888f)) (q (w 0xc7c16c45158a2a 0x6c40d98580863f 0x1136217844c8c7f 0x4aa320c1e30349) (w 0x102a321c0e301ca 0xfa420b440b8716 0x191e1ef82d28c8b 0xcf223ac4750271)))) (q (q (q (w 0xa2413a46498636 0xcec19e82a105ee 0x14b429a801a8513 0x2a4053801a8543) (w 0x34429d42f78b9a 0x2b2325c51d0a6b 0x11c05a464d80c2 0x19460e8862e8c9f)) (q (w 0x2c2329c0ef0331 0x24c05a465580f2 0x1966113835a8caf 0x11c432dc4e90845) (w 0x7840a1465d801a 0x196c255414383be 0x12aa0efc26b001a 0x3bc1a841e189d2))) (q (q (w 0x10b6217842c8cb7 0x10be16783db0699 0xfe232fc0ef0231 0xe541fd466187c6) (w 0x199610a82ce8cc7 0x108e21284230019 0x4e2212c28107f1 0x11c409c465d8cba)) (q (w 0x199e1ea834c88e3 0x197a255c4ab04d5 0x5540d2466982f2 0x19ae03280c082ab) (w 0x32336c3d9082d 0x14ea20ec41f083a 0x7441fd441f83e2 0x19c61ec83fc8cdf))))) (q (q (q (q (w 0x1e405746738336 0x19de042819a8ceb 0x2aa33cc1f1082d 0x18c05a467b808e) (w 0x19fe10782dc8cfb 0xd3a33cc32d0cf1 0x8b2340c19d07ba 0xf6c1b24683860a)) (q (w 0xe9c209468585ca 0x1a2618282d08d0f 0xd9a345c2b906ed 0x13bc248468d867e) (w 0xebc1d8844a8923 0x1a461d383668d1f 0xb3a349c3d506c9 0xf8c2094695848e))) (q (q (w 0x1a6602e86568d2f 0x151a34dc38d07f5 0x17ec34ec621065a 0x2cc01580ae8d3f) (w 0x1a8617c82dc8057 0x17920d5c0950355 0xb92351c5eb074e 0x1a2428646a5846a)) (q (w 0x1a9e1608625065a 0x189a354c09d05b5 0x10b400646ab865a 0x1ab60268254885b) (w 0x27c2a186ab0bed 0xaac1d383c68d57 0x5560aa81a68d5f 0x106408081e70359)))) (q (q (q (w 0x1ace1d383c48d63 0x8d435ac33f06d1 0x1ae61f186788d6f 0x1a2235dc31705b1) (w 0xbc16d4689810a 0x1afe1f184148d7b 0x88413581e10925 0x1b0618b863283c3)) (q (w 0x90a361c3870809 0xe1c1d14243841a 0x3fe07180fe8747 0xe721cfc37f073d) (w 0xdfc1cd439d86fe 0x42606e81088737 0x632085c0dd0215 0x80c111418d81be))) (q (q (w 0x88610182208447 0xeda11fc205047d 0x80c10f43b78702 0xee61c083b8843f) (w 0xed21d9c3810765 0xe0c1a043b58702 0x3de06d80f68683 0xbda07cc0db01f1)) (q (w 0x82c14442f78afe 0xc613980308513 0x1a3a14ac3290529 0x10a4006468f8702) (w 0x1086210800c8853 0x4e2006c4270019 0x11bc09c442788da 0x4e6239813888db)))))) (q (q (q (q (q (w 0x632237c47b0319 0x11fc0c6447388fa 0x11ee253826a831b 0x9aa23ec4a904d5) (w 0x12bc135447f895a 0x9ae258826a894f 0xd02254c4d10681 0x134c1a044ad89aa)) (q (w 0xd062678340895f 0xfba258c4f307dd 0x13ac1f744cf89e2 0x120e276848287df) (w 0x1182221c4ed0885 0x13b424d446189da 0x109e27684268937 0xd0223dc4ed08f5))) (q (q (w 0x13b41f7434189da 0x115e277845687df 0x12ea240c4ef0901 0x13bc26c44bb89de) (w 0x1086277842089a3 0x11f2236c4ef08d9 0x13a421a447d89de 0x10ee274843a886b)) (q (w 0x119222cc4e908b1 0x13a4249446589d2 0x127e274849e8927 0x12a2237c4e908dd) (w 0x138c22d44a989d2 0x1256271849488b7 0x32250c4e30941 0x138c09c400d89c6)))) (q (q (q (w 0x11fe271847e8273 0x114221fc4cb087d 0x132c24b44518996 0x128e26584a2892f) (w 0x130225bc4cb096d 0x132c26444c18996 0x10a626584288993 0x122a253c4cb094d)) (q (w 0x123422f448b891a 0x11ae246846a88bf 0x110221bc48d086d 0x12342294441891a) (w 0x12362e2801a88a7 0x6a138c2710035 0x155400d420b8416 0x836106801a8997))) (q (q (w 0x6a136c26d0035 0x161400d427384e6 0x13562de801a89a7 0x6a26cc5b50035) (w 0x172400d44e38b6e 0x13ae2e6801a89d3 0x6a276c5c70035 0x170400d44ef8b76)) (q (w 0x13ce2ce801a89e3 0x9d200dc5170035 0x156413a40198032 0x4600882748a2f) (w 0x145a00ac01504e9 0x15cc24642758ae6 0x36606c84ca891b 0x12ba256c0e10959))))) (q (q (q (q (w 0x3841a044af81c2 0x12a607084a88683 0x1352265c54d09a5 0x157426c44d38ad2) (w 0x13662b084e289ab 0x13aa271c57b09d1 0x15dc27644e98afe 0x13b62b284ee89d7)) (q (w 0x13ca277c56d09e1 0x144400d44f18aa2 0xc613780308037 0xd4a137c0ef0d01) (w 0x18dc0cc44f381de 0x744294451181de 0x61c32e4517839e 0x66c07685558312))) (q (q (w 0xb407f4559833e 0x82a016c1a702aa 0x1a322b2c0a9014e 0xb4a2b9c3a70d62) (w 0xdcc12e457f810a 0x8d42d345858572 0x108a2dac59f0b3b 0xb8c17382c9046e)) (q (w 0xcac19284a68b6f 0x16b41d385a68b77 0x181c10a85de8b7b 0x3ee07d81a68b83) (w 0x171605480a70995 0x77e16282c303bd 0x1972162c6470335 0xf122e3c105020e)))) (q (q (q (w 0x4622e4c37f0702 0xe7a2e6c0dd01b6 0x4621cfc4a709ba 0x102a31bc3490216) (w 0xd141f0440b85f2 0x90612082588d03 0xd92112c31d0449 0x13a218ec33f074e)) (q (w 0x1ac630e8011002a 0x105a362c38b0785 0xd3c2b346c783e6 0x185a364c0db01c2) (w 0x1b2e1bf838507f6 0xff2366c38507f1 0x72e0e586cf87ce 0x1b460ac815b0829))) (q (q (w 0x1b4e1038203059d 0x5660ac815b0831 0xdfc23d84d70739 0x12ca36bc1490dab) (w 0x5241ce44b388f6 0x87c21684988db3 0xd3a10fc203004e 0xdfc36646db8706)) (q (w 0x1b7619f83e08d9b 0x1b7e1cb821b085d 0xda2370c1c70d9d 0x55c34646e3807e) (w 0xcfc1a746e582b6 0xb5410d81de8dcf 0x1b8a369c6d305a2 0xcfc1a646e3807a))))))) (q (q (q (q (q (q (w 0x9fc14283528dd3 0xe141c084128dd7 0x7ac1f584168ddb 0x1bc6142834c8ddf) (w 0xf8236dc37f0db5 0xfea1a3c3f3068e 0x5426946678cce 0x10ba379c0110032)) (q (w 0xd32217c27904fa 0x105237ac37f0706 0x74c32e46f787d6 0x5ac0b884748cbb) (w 0x4400a84ec8df3 0x7da37dc5f70032 0x1bbc2254487890e 0x1bfe16182ce8dfb))) (q (q (w 0x1ac2380c1030239 0x972358c61d0032 0xe5c1a642bd857a 0xa2c1b243978426) (w 0x13841db4703851e 0x1c1e1d283668e0b 0x1c2621384d70735 0x292385c22701fd)) (q (w 0x6b2386c00d0892 0x1c46080870f813e 0x1a5a389c0950349 0x26405a4715874e) (w 0x106c202405d80ba 0x1c6618b82dc8e2f 0x199a38dc3a10809 0xd9238ec1d1071a)))) (q (q (q (w 0x1062119c3a90466 0x10c05a471f874e 0x8a43854043815e 0x107424782208e17) (w 0x3fe0aa80fe8e43 0xa4c1d683eb0895 0x1c8e1708419082e 0xb4c12a80790cf5)) (q (w 0x1c961d584128cf7 0x8c414ac2950535 0x83c16b429b8756 0x1ca610a83508e4f) (w 0xcea395c22705ad 0xbc4168433b8572 0x16c32b42f185d6 0x106c15f83388caf))) (q (q (w 0x1cbe1f183e08e5b 0x2c2398c22705b5 0x17c055473380c6 0x1cde02a80b28e6b) (w 0xc7a39cc1cf0335 0x106c38d473b812e 0x1cfe11382dc8e7b 0xf1a331c1d30cc5)) (q (w 0xf1a3a0c17b0556 0x7440cc474382f2 0x1d1e031802c8e8b 0xde231ec1e30c79) (w 0x3242994749821e 0x81c10282e505c2 0xae412f45338b72 0x1d3604787308e97))))) (q (q (q (q (w 0x1d3e05480570165 0x2ba3a8c67505a5 0xe2c1e44753813e 0x6541f047558812) (w 0x1d660bb811e8eaf 0x69a3adc31705ad 0xc8419a475d813a 0x1d8617c84088ebf)) (q (w 0x2c23b1c0630165 0x119408547478e8e 0xabc25b84688ecb 0x6bc07e81a6896f) (w 0x4400c84d88ecf 0x13623b4c5e9002a 0xb923b5c08d0132 0xbac135476d8582))) (q (q (w 0x57c084476f850a 0x10b23b8c36506d2 0x523b9c07f010e 0x66a159c2b10566) (w 0x7641fe45558aaa 0x624014870c8eeb 0x1c36166819b033e 0xa141a3814d0e11)) (q (w 0x1002384c3fd07f6 0x1dde0ec8199029a 0x1d123bcc23506d1 0x133a3a2c0db01be) (w 0x5e42e644cf894e 0x1df605380d88ef7 0x1de607080dd0ef1 0x157a348c6910ad5)))) (q (q (q (w 0x1dfe10782150d52 0x3741b686910ae9 0xb042b1478181c2 0x83c35487838abe) (w 0x36c3c0856706a2 0x37c07083e307c2 0x36c3bf83508f03 0xd54354477f81c2)) (q (w 0x1dfc2b387830eba 0x37c1f087810ab6 0x15f40d883e301c2 0x1dfe3bd857486ab) (w 0x1ca607080db0e51 0x156c2b587790ac5 0x1344219478186e6 0x1ca41408051073a))) (q (q (w 0x1e0e2b386c906a2 0x1c1e2b5870707a5 0x36c00480050f05 0x1c1a002c12f01c2) (w 0x1b042af80050742 0x5a40bb84f9057e 0xeec20d85cd0236 0x15e407080db01ba)) (q (w 0x1a42002c77f06aa 0x15f42ba80e101ba 0x3ee04c80fa825f 0x1e040974355835e) (w 0x1df2002c0050a96 0xe2c364412f8152 0x8b42bc82f90812 0x79c0d080fd0d4e)))))) (q (q (q (q (q (w 0x43402a81ad0256 0x25404c855f01b2 0x1403c809d011a 0x3662b1857d035e) (w 0x6bc3bc87330ab5 0x36606c856b0ac6 0x6bc06c80fb025d 0x5dc15e84f881b3)) (q (w 0x156c11783a70aea 0x15ac3bc836906ce 0x14070857d0ac6 0x37408d80470b9a) (w 0x1606c854b01b6 0x93a06cc63505c5 0xe6c1fd40dd8502 0x143a2854e81f7))) (q (q (w 0x159c394855a825f 0x68620d871b0c76 0xc6c16880850a1d 0x6b6002854f05f2) (w 0x37c06d80850339 0x29215ec0050a9e 0xca420c80d903e2 0x110c1f7847b0756)) (q (w 0xbb413f830d0972 0x2c00482d105a6 0x15d42b78553026a 0x37c1f081ad0342) (w 0x4bc2bc82c101c2 0x1de42b54009857a 0x152c0d9867d0ab6 0x15d400480790ef6)))) (q (q (q (w 0x4bc2bc81ad0342 0x1e433f40098582 0x2b603180ac8017 0x143a070c29f0679) (w 0x153c35d8097039e 0x36c06f8199000a 0x242af812f0af2 0xf82002c0050a9e)) (q (w 0x704205400987d2 0x16002856281b7 0x37e1d2838b0799 0x12a2097c209095d) (w 0x82425641358412 0x6b610483408343 0x1dba104c09d0ed5 0xc4c018429f86fe))) (q (q (w 0xaf618086de8063 0xa6a171c37f073d 0x9ec217429b8652 0xa6e153829a8683) (w 0x18f21cfc33f0cb5 0x1d5c16943ef8636 0xe436a81df07d2 0x94413e814d0042)) (q (w 0xd4418e86b5049e 0x86002833f069a 0x1c820efc6e50231 0xa94129440b800a) (w 0x110e11a8364885f 0x180c37944a9867e 0x12be01c8108895b 0xcc227cc1b50e25))))) (q (q (q (q (w 0x186c287c47d098a 0xbec167454b8b96 0x14216840b04d6 0xc0421282ce8a9f) (w 0xff4013865c884b 0x154e00282d1059e 0x2221dcc15f0771 0x156e002841d0872)) (q (w 0x1d722afc14501f1 0xcda07fc09d01fe 0xc6c20440e181c2 0x55c0af83c68ac7) (w 0x15ae1eb87248acf 0xf0c1e3814905c5 0x15d60e983fc8adf 0xd3c14083910895))) (q (q (w 0x104a2bcc00506a2 0x8fa2bec3e90646 0xca422545cd894a 0x1a3a31ac0050646) (w 0x142ac463d800a 0x171e00285c68ab3 0x3220ec0050839 0x14210400d800a)) (q (w 0x10b6002842c8843 0x10a2211c0050845 0x1423a4429800a 0xa66002829888eb) (w 0x109a238c00508e1 0x142364427800a 0x4e6002813888db 0x1b4a2dbc0050b6d)))) (q (q (q (w 0x1437e465b800a 0x112e002844a8cbb 0x87a33fc0050df1 0x14391421f800a) (w 0x1a46002870c8d1f 0x1c222aac0050aa9 0x143b946a7800a 0xeac1d7860c800b)) (q (w 0x1b2621484748d83 0x1b8c21484690211 0x3bc2c546d380da 0x107421846df8be2) (w 0x11c423281088de7 0x1bf619484188df3 0xf8432d82ed099d 0x196e216826a899f))) (q (q (w 0xc2a383c0ef0339 0xf0a185c47b0972 0xf0e1d58413051a 0x1c26194823105c1) (w 0x8d411b80050341 0x18e621086388e1b 0x156a0d1c1af0345 0x56c1da41af80da)) (q (w 0xc14042867282b7 0x19de0e786768e27 0xb72390c2110cb5 0x101a391c2290136) (w 0x127c11f4407870e 0x101c30c47258956 0x2cc03b80b4880f 0x29c054848c8e53)))))))) (q (q (q (q (q (q (q (w 0x9f425982ac8e8b 0x3641e3857d0652 0x170c1be83a70d66 0xe561ca844a81b3) (w 0x17323abc09b0169 0x7c42a145cd885a 0x150a3b7c2010ed7 0x6c40d347738d72)) (q (w 0x1dee06885428ef3 0x101a07fc1b101fd 0x1492203c1c103a2 0x1dec292477d8ac6) (w 0x18640e885aa8ef7 0x354292856309f2 0x36227cc1c1070e 0xf54221836505be))) (q (q (w 0x18541d3862d0832 0x182c0b4850902fe 0x5fc27c820082ff 0x36227cc5f702d2) (w 0xe9c0b48685046a 0x1dac27c40d98c16 0x53c1a744f98c3a 0x18a4311477f8296)) (q (w 0x61c0c485c68f03 0x17dc33c85428f07 0x71c0e9844a8a87 0x18641f185428f0b) (w 0xe2415f83cd0836 0x4f40c18181070e 0x60630e84f9027e 0x8b227cc6f300a1)))) (q (q (q (w 0x27429285e9017a 0x7040d28079012a 0x1dac2fb81690402 0x171c08c45258c3a) (w 0x14960d885248a87 0x5a41e584070edd 0x18740c085250b56 0x3640f3870e8797)) (q (w 0x60c034812502fe 0x4f41e58615030a 0x17dc30e8181027e 0x48c090835880d3) (w 0x1a343018069070e 0xf2c30a8183074e 0x1a4080813f027a 0x662034c61d0c16))) (q (q (w 0xf8c1fd40d981ce 0x4861d384a88203 0x802091c20f0d41 0x854169412582f2) (w 0xb1c19182e0827f 0x109c26b417f846a 0x60e1b1811a8303 0x6160758171023d)) (q (w 0xd421e5c4b3055d 0x1ad2203c0f1043a 0x1bda259c107047a 0x11bc1f0452583d6) (w 0xa2c2b582e08d43 0xe1c0f185628ad7 0x158e178844a83c7 0xf22379c2bb0669))))) (q (q (q (q (w 0xbac1fc470f82f2 0xc5c36143f987ca 0x1dbe0ba82008d87 0x11d23c3c27b0791) (w 0x18b23c4c1ef03d6 0x78c3bd46938d26 0x78e2fb87730c32 0x1d82212c2c10849)) (q (w 0x1e4045822d03ca 0x22e1c38141027a 0x13412982350c15 0xae415f85d90a12) (w 0xe2420d83d3054a 0x1df209ec069070e 0x1dac10081c1039e 0x164c09e861502f2))) (q (q (w 0x78c2d583870366 0x22c2f441418c32 0xac057848d011e 0xd8c010402b83c6) (w 0x1c2410a84430d6e 0x1764160860b067e 0xdbc15c85e90c06 0xf3c1e986c30b26)) (q (w 0xdf41c4841b027a 0x16ac03485c3070e 0x182a010c61903c6 0x14242c981770d5e) (w 0x2cc2ec805300aa 0x2d2015c02b0e9e 0xc5c04d82dd005e 0xac35587450bd2)))) (q (q (q (w 0x8430a86190282 0x3a43c440218bee 0x5dc0268201023e 0x17dc3b980208057) (w 0xbe149826a8043 0xd9a010c0210c39 0xa4c1e3406987aa 0xec020811c8117)) (q (w 0xa341e3413d847e 0xfc0d74141852e 0x14cc160862705c2 0xd041c8863483c7) (w 0x7bc20883c7078a 0x18da0f2c5c903d6 0xfa42be83e1075a 0x108423e846b00ea))) (q (q (w 0x80c09e849d094a 0x15ac0454341807e 0x22e17085c90682 0x8021a0c72505c9) (w 0xa4417243678172 0x88417586fe86fb 0x1db21c3c49904d6 0x41c11e811d006e)) (q (w 0x6ec0dc82008713 0x1bc416743cf831a 0x11cc1f043d38436 0xeda246c385026e) (w 0x44434686b50526 0x137c27386d90dce 0x12fc18645098dca 0x99c186459388fe)))))) (q (q (q (q (q (w 0xca40ad86f68b57 0xf941fe415b8f12 0x86c16745c385f6 0x6ee0dd818c8bb3) (w 0x46c08f81570215 0x17de020811a8bd3 0x632301c4b90619 0xfba305c0f90262)) (q (w 0xfbe303861f0836 0x135c07dc3e701f5 0x185617d847b0896 0x42a30cc3e707f5) (w 0x157c07c811d025a 0x1854301461d8bd2 0x71c07d463788f6 0xfac1b1841481f7))) (q (q (w 0x19fc0fe811b0d57 0x802357c45d0abe 0x3e41f0814b081e 0x47408f83cf06c2) (w 0x10a42e6845d0d5e 0x117430e414b8522 0x103e210842908c6 0xfbe31083ef0a55)) (q (w 0x1abe08d855f0239 0x1ad601182490815 0x67a0bdc17b0791 0x1062361c0ef039e) (w 0x9a418646d986c6 0x1bb4149844a84d3 0x112a372c2050d2e 0x10a40c646f18476)))) (q (q (q (w 0xf8c212826a8dff 0x67a3a2c3230652 0xba3b0c1cd01e6 0x1e2420b841905da) (w 0x584372402f8852 0xed2372c6970c4a 0x128c272867f0116 0x1d41f0833f047e)) (q (w 0x15f433c81ef0c72 0xfc29986ef082e 0xb04176826705c2 0x85410e827f0c4e) (w 0x8040c287888117 0x19fc06a80bd00a2 0x14cc13584a7086e 0x14cc23d86030dde))) (q (q (w 0x180e20d863a876b 0x8ec37e81f10a7d 0xfc13f83b50526 0x87431382c105c2) (w 0x1b7411f43b5842a 0x10b424f80750dbb 0xf8c149826b0956 0x22c1da803f0d2e)) (q (w 0xb84168827f0a66 0xb4c10a821d0c4e 0x5e4284408b8582 0x1d4214842d079e) (w 0x8021dac33f07c2 0x4cc096815d03ba 0x1440bb81190216 0x11ac21b83490bd2))))) (q (q (q (q (w 0x127425283e10902 0xed42e6823f00ea 0x9fc170803f0a66 0x99c17682fd05f6) (w 0x85410e86270582 0x1b9c088868c83bb 0x8040bc86d7076e 0x133c09981c5037a)) (q (w 0x8fc186833f07c2 0x127c25c84e100ea 0x12ac23d847d085a 0xb4413f853304d6) (w 0xb4c10a821d007e 0x2842a441bd8582 0x6f411d8610838b 0x22c16882d303ba))) (q (q (w 0x6f616082e10c4e 0x7dc08281610d19 0xf9c1fa867f0402 0x10b403a80a107c2) (w 0x8ec13584a70916 0xb04308803f067e 0xb8410e827f0a66 0x6f40ee86270582)) (q (w 0xb0416982d10116 0x1d4006848c8117 0x22c1c2838307c2 0xfc1698533043a) (w 0x22e31382c105c2 0x15f411f835f07c1 0x1420dec26705da 0xc3411d861d01aa)))) (q (q (q (w 0x10dc25e81bd03c2 0x124c230849b08be 0x88403a848f0932 0xfc13f85330816) (w 0x119430e41dd85c2 0xed623d84ab08aa 0xed21e7c46b0c39 0x11861188249046a)) (q (w 0x78412482350c39 0x1206135846b08be 0x8c01481830e49 0x1a5c1498481042e) (w 0x6c4320418385f6 0x11541e74481812a 0xf841e7c1ad0342 0x77403a8249046a))) (q (q (w 0xfc29986790c72 0x11840ee448b85c2 0x9fc299848b05da 0xb0431382e1007e) (w 0x42c0de86f083bb 0x11b4231847108de 0x1bbc0b8867f0946 0xa408f811b02ae)) (q (w 0x77400182170046 0xb8401f827f0a66 0x14cc0c186270582 0xb04170803f04fe) (w 0x71420541838c4e 0x71613f8533007e 0xf3c1f082ed0769 0x92411a840f00ea))))))) (q (q (q (q (q (q (w 0xb040e281dd8462 0x71601f827f0a66 0x2921dac2fd07dd 0x111c230c30d01a2) (w 0x14cc23d84ab0972 0x12ec2158460888f 0x8ec2f4846308d2 0x5e401f83b5088e)) (q (w 0x128c09743b5823e 0x99c176823f07c2 0xa41da85b0888f 0x189c0e280030046) (w 0x60c16082e104fe 0x57407c8118838b 0x19fc10081f7025a 0x117c1f083e707ea))) (q (q (w 0x126424b8483035a 0x8ec03a80a1091e 0x9fc0f0840b0442 0x71c31b43b5807e) (w 0x1862230c2fb0896 0x3ec2364483838e 0x17a423180fb89a2 0x5c40bc84610476)) (q (w 0xa408f811b02ae 0xed2245c27f0046 0x9fc160848b03ba 0x196a0eec2fb007e) (w 0x7721dac2170462 0x14cc0c181c50d06 0xb0417082d105a6 0x1722045c08b0c4e)))) (q (q (q (w 0x6c40d2418382f2 0x2540e2c1c1034b 0x22c376861a83bb 0xbe216802e8117) (w 0x123611d81050895 0x14aa24dc76508e1 0x120428644a58902 0xbf4181865a8977)) (q (w 0x9408f44bd8106 0x7c436c44cf803e 0x10ac23280a50bd2 0x5ac0b8867f08e2) (w 0x7c01284cf0236 0x6ba268c03f00da 0x1bb437784d10176 0xb8401f808b0a66))) (q (q (w 0x1182270c6270582 0x8ec1b0861b080e 0x952284c3010c22 0x188231bc2310796) (w 0x5e40b884a50a12 0x94267811b02d6 0xb8429981e3003e 0xf82284c0bb0582)) (q (w 0x14221c1c3850706 0x13860c7808b09c2 0xfc320c0d10c71 0x6bc036853305c2) (w 0x14cc27082cf004e 0x189c16082e1007e 0x11c20c7c18f0116 0x7340cf416d82da))))) (q (q (q (q (w 0x7e433644e181d2 0xa40ce819f023e 0x57c23846d98046 0x10640cb81cd0232) (w 0x18e433f81f10402 0x21c03f84230852 0x1b6401746f18a66 0xbe16984e104fe)) (q (w 0x14cc2688641035d 0x16a4377806d007e 0xb04170818f0116 0x51c0cf418f8c4e) (w 0xfac363414781d2 0x51c0ac847089a3 0xa4c1f4826a828f 0x1ad20acc419082e))) (q (q (w 0x67c08f83dd0efe 0x7d423880e9033a 0x51e268814702b2 0x5ac0fc829902b1) (w 0xfa4149859283eb 0x47235ac4170832 0x88412482350216 0x1e24238849708ca)) (q (w 0x7d60fa86b503de 0x3bc0fa46c78cee 0x6240ce819b0cee 0x14cc37784e1005e) (w 0xfc431382e1007e 0xb44169827f0dda 0xc01741f58582 0xfc29982d103ea)))) (q (q (q (w 0x1bb431382c105c2 0x1b6637786f083eb 0x8441da870d0011 0x2603f82c1042a) (w 0x63c37686d903e9 0x189c16082e1007e 0x9c10a840e83eb 0xae41b68256881f)) (q (w 0xb4c13f81468db3 0xfc216842305a2 0x18e431382c105c2 0xb04170803f0a66) (w 0x36c28841478c4e 0x106206dc2cf09e6 0x8d42f446fd875a 0x1bbc36347658492))) (q (q (w 0x9fc31382e1007e 0x1bb416082d105a6 0x72437246c78336 0x6240cd86c705f6) (w 0x3b407780e9028e 0xb4c13f82e10a66 0x51e37682c105a2 0x51c0ce8189005d)) (q (w 0xb8401f85330dda 0xbe16082d10c4e 0x51e1c086970c2d 0x18e40a384d10de1) (w 0x14cc01f808700fe 0x189c16082e1005e 0x129a017c18f03ea 0x19b420981bb0526)))))) (q (q (q (q (q (w 0x105a0a3c6ed07b2 0x8020c7c3eb036e 0x644238867f03da 0x4bc17683e1030e) (w 0x10a42058235076a 0x3b407786390846 0xfc13f85330582 0x1d9427c811e8323)) (q (w 0x10a4231867f01a6 0xfc29986390842 0x8c0ff811e836f 0x6740cf8187036e) (w 0xb4416984e10322 0x64631382c105c2 0x7d612383c90c3d 0x111c1af83c50c3d))) (q (q (w 0xd741c583a103ea 0xbb41f0820f0a7a 0x3bc07385470582 0x8820fac16b03a2) (w 0x12fc23d84950462 0x91e13f830d0972 0x4d424982350441 0xbb40fa83e108e2)) (q (w 0x19dc0e181d1048e 0x3bc13f85330582 0x129c09741f581d2 0x6b21f5c231046a) (w 0x8840f0848f0476 0x91c1fa83e107d6 0x4bc1f0444784fe 0x6740fa819a8973)))) (q (q (q (w 0x64400181890142 0xb8401f82d105a6 0x185a0c8c6270582 0x6420fac6cb03a2) (w 0x22e017808b0c36 0x4740c8c0d309f1 0x1b1e29984290cfe 0xd8436381e9037d)) (q (w 0xbbc1f0870d025e 0x1fc21482c105da 0x65407780870a66 0x171c36346e5832e) (w 0xaec19e46c78a66 0x12c215dc50b0bb6 0x6641f081c305da 0x9a613282688963))) (q (q (w 0x142e18082fb0955 0x14620b6c17302d9 0x54c36341738636 0x10a40c381930cfe) (w 0x13e408d41538a66 0x108c238816d02ae 0x7b423841578a66 0x924207416d83d2)) (q (w 0x45c12a440f846a 0x5b4186820104f6 0x21407481970dca 0xb3429980050986) (w 0x8040f6810a89f3 0x61c0c9867f0232 0xb0427c84b10a33 0x1c3411a8533000a))))) (q (q (q (q (w 0x14cc00284c304d2 0x1a40df44b1810a 0x30c2e684f9876e 0x984088816b0cfe) (w 0x1b940b6830d0402 0x108c0748195032e 0x139c03680870852 0x14cc00284c304d2)) (q (w 0x16aa372c085007e 0x64408f45ab84c2 0x61c0df41918a66 0x5c433f816d0386) (w 0x108c17682ef0322 0x150a176c5330852 0x6640e681c30cfe 0xc34143828502a6))) (q (q (w 0x1734134842905da 0x492143c5330b56 0x3a40cb86e502da 0x21413484b1050e) (w 0x130c21484230c72 0x21c2108463000a 0x9a6299806d007e 0xe6c10086190cfd)) (q (w 0xbb61f886cb02da 0xbb407485190331 0xa2c149823b0e86 0x170c18086cb04d6) (w 0x18e413483f103a2 0x1426f84290846 0xfc043842108c6 0x19a2134c53300da)))) (q (q (q (w 0xe74238824b0ace 0x7440e681c3050e 0xe7c28886eb0bd2 0x9a407786f509e6) (w 0x108c31c8085059a 0x118c00284df0986 0x1b401f80870842 0x19fc10042698a66)) (q (w 0xf841da816d07da 0x3a40ca81970706 0xb0438682110eca 0x108423184290846) (w 0x30c27c4287810e 0x804099811102f2 0x6540cb816d0d8e 0x14cc036842301d2))) (q (q (w 0x4460e181b68187 0x173406181530332 0x98413282810506 0x21c31c82870816) (w 0x14cc00284e700da 0x19fc0c840c3807e 0x1b6c0888199030e 0xb3c06180ef0cca)) (q (w 0x10a431c82c104d2 0x14cc036803f010e 0x171c0ab81188187 0xbc06141118a66) (w 0x189c16082e10116 0x5e413d84b68187 0x133c12a85e902ee 0x12f40f1801f004a))))))))) (q (q (q (q (q (q (q (q (w 0x103c16785090b52 0x14cc1608231046a 0x14cc32081e28267 0xb04170803f00da) (w 0x193427e41538c4e 0xb3c0bb85090b3e 0x4cc0a98027099e 0x1b404f8079005e)) (q (w 0xb04170803f0116 0x42a017c0c30c4e 0x8c411a826b08d6 0xb4c13f840a8117) (w 0xc6c28640c385a2 0x61c33f410b8a8e 0x1a440e084088267 0x8820a9c2f90a66))) (q (q (w 0x54c000803704a6 0x187a0a9c27f05be 0x188430381918e7a 0x6de16082d105f2) (w 0x78e10882370769 0xb0419280c905ca 0xc6c38b426580fe 0x181c30f852b0742)) (q (w 0x6de0db80850c42 0x73c26e84c10b55 0x67c375839d0daa 0xb4413782f109c2) (w 0x18ea134c0ef0582 0xec2fb42838636 0x1405182e5050f 0xb04195832504d6)))) (q (q (q (w 0xb7e01b811a8517 0x106c06d82830b81 0xf416f40db8686 0x14aa143c28705ca) (w 0x214310861f01b6 0x14cc16081b704d2 0x4cc10040db805e 0x12fc18681cf0cee)) (q (w 0x4ce253847f0f12 0x1804309873d0c2d 0x138417c827f0266 0xaba0dbc2d105a6) (w 0xa1c12981970056 0x1425a81e30092 0x9ac253847d03c2 0xae03f80870582))) (q (q (w 0x80416fc17701ad 0xbb607481970f12 0xcec2e981730e35 0xac10881738836) (w 0x1412015c0850a66 0xbbe20d872d0e36 0xc8417786ad02e5 0xb0416782f9005e)) (q (w 0xac167859304f6 0x21419683210a82 0xbc1918329036e 0x1514160853301b6) (w 0x1a7c06d802f065a 0x1bac2ec402b805e 0x21c03f842d04d6 0x3bc13486db050e))))) (q (q (q (q (w 0x36c19183290056 0xae01785330582 0xcc406dc0cd0401 0x13142c98133039e) (w 0xbc4270827f08fa 0x5040c182d105a6 0xa041e4413382f2 0x6de0f0817384f2)) (q (w 0xc94043814104ca 0x164c142878684d3 0xc9413482cf0677 0x9a604281410582) (w 0xcee0a082eb0675 0x5e429982690a91 0xed60e68200873b 0xf24208828105c6))) (q (q (w 0xfb60bc81410e86 0x114c00282ed050d 0xfb413c826b094e 0xcec1ce82cf0646) (w 0x504099808504d2 0x14cc16081790306 0x94a099c02b005e 0x75c0cf42698092)) (q (w 0x62421641d781d2 0x67410e829f05db 0x3bc16882d304de 0xcac31c82e484df) (w 0x9bc10e81890522 0x14cc16082d3033a 0x61c088419d81de 0xbcc1f083910223)))) (q (q (q (w 0x1734135833f0dce 0xa2c31c82e50522 0x21c36d82150436 0x14cc0ce800500fe) (w 0x9be16080ef050e 0xb3c37582eb0619 0x21400284c304de 0x4cc0778287033a)) (q (w 0xbc29982c10056 0x9ac0a0839a8057 0x10b40b584d70267 0x3b42708559083a) (w 0x9be0cd8189033e 0x112c024867f0e01 0x109a14fc1e1094e 0xe6c08e84d702d6))) (q (q (w 0xb943a18037007a 0xa7c148828d052e 0x61c1fd826f053f 0x66c36580ed07b2) (w 0xfc40e884e1033e 0xcc431e836a84df 0x4d426280a1020a 0x12ac23e844b085a)) (q (w 0x44c0b1439d84d6 0xc041374117822e 0x14cc16882d305e2 0x1d9417241638582) (w 0xa04145840b0c72 0xf6416683ff06fe 0xa1c21084630326 0x1fc04382c1032a)))))) (q (q (q (q (q (w 0x18e41be426f8a66 0xa1c211828b0a16 0x14cc03f80870582 0xb3c36583ed8602) (w 0xfc40ca819304de 0x4ca0c9c1630582 0x170c3bb84010502 0xe0c0e886e10cfe)) (q (w 0x1421484df0582 0x64c03f80870a66 0xa7a099c163059a 0x1b842e184010502) (w 0xa1c07481970582 0x64c1c182cd0266 0xac0b180870582 0xb92099c533005e))) (q (q (w 0xa441958195814a 0x14006826b0892 0x1fc04385330582 0x8dc0248250801b) (w 0x5ac0bc861484df 0x334198429f8602 0x131414f82010f12 0xc0417584a708fa)) (q (w 0x11d422880d6853f 0xe6c09a84da87ff 0xf9c30c83e10853 0xdac0bb816b07fe) (w 0x1d0c01b803d023a 0xa3414b832b05ca 0xe0c299829f0522 0xfea258c3010582)))) (q (q (q (w 0x32214c3e10852 0xfb407481970962 0x4cc16782eb0602 0xbc0b181930706) (w 0x4ce160802b0d12 0x1b9c1f083990221 0xbcc17285cd067e 0x3431c866504ce)) (q (w 0x21c03f828b07da 0xaf436d8287033a 0x14cc160813301de 0x1872015c02b005e) (w 0x44617286a50492 0x4ce110842d00ea 0x29419886ab05c9 0x1b642d6416381a2))) (q (q (w 0x11140b1830c8327 0x11fc25f847d098a 0x14cc25384690bd2 0x8c0c681bb0236) (w 0x123c09980030052 0x11ec135845d08d2 0x9fc1788533094e 0x58e16082d105a6)) (q (w 0x8c0cec4670bd1 0x29431c84490052 0xcac172836500ea 0x14cc0b18291052e) (w 0x58e16082d307ba 0x9a20ddc45d0c15 0x129c1108291051a 0x414381bb092e))))) (q (q (q (q (w 0xbc413f8163000e 0x14cc16082d105a6 0x15020b1c02b005e 0x99e30d81bb865a) (w 0xba134c1830c25 0xcc20b1c16304ce 0x11f42c984c501a2 0x1d0c0c8428b84fe)) (q (w 0xa5c19585470a7a 0xbe4299828b051a 0xbe438d85448323 0x106c2a2428b8a7a) (w 0xd8c3c486f6861b 0x46c17281710cfe 0x8c05285e9023e 0x46e23480030052))) (q (q (w 0xbc196830d0515 0x10341d384b88517 0xb8c0a6811e86c7 0xd8c3a183c5049a) (w 0xd8e1c184a702f2 0x7841b1828b0a8d 0x129c23e84450236 0x14cc0c8832d0652)) (q (w 0xbc17881630706 0xb0416882d304fe 0x88424b845c8237 0xdc01e82530d5e) (w 0x4148828d05ca 0x1abc01e82e48323 0x78422e82370092 0xa2e0008191094e)))) (q (q (q (w 0xb4c178827f0236 0x14cc160838305a2 0x46e0b1802b005e 0x157c172823d0279) (w 0x12f4143826f0146 0x117424e807d0106 0xb04253847d0b26 0xc0c1338163859a)) (q (w 0xcac175853307de 0x58c181833a84df 0xcac137818302f2 0x152429985b105d6) (w 0xcac145865a82c7 0x106c199426f864a 0x9bc108861f0bbe 0x14cc16083ef00fa))) (q (q (w 0xc84310861b004e 0x117423481108667 0xa2c0f0811180da 0xcac013826f0b76) (w 0xa8c1e64363864a 0xdb415c86d90d62 0x177c18883a10836 0x9dc10886070c3e)) (q (w 0xb0430d833306c6 0x9de10786210a66 0x60c0bc817306c5 0xb3c29985b104ee) (w 0xb920b1c2c102c6 0x14cc1608639081e 0x9de2058173804e 0x5ca0b1c1630a91))))))) (q (q (q (q (q (q (w 0x84414584a70222 0x44629982c1004e 0x6de2678533036e 0x6dc16780bb0675) (w 0xcb429841b782f2 0x782188c1630547 0xcce01385330222 0x69c1e6c0e7050d)) (q (w 0x6c403886ff07db 0x1e429981370706 0x35417782ba826f 0x52a15dc4810a1a) (w 0x10c406a82e500a2 0x39c143841d0c72 0x6c428681a700fa 0x4dc19680790a66))) (q (q (w 0xc8415d831b0582 0xb0401381370222 0xc3419683230652 0x1f425e4111865a) (w 0x39c143850d0297 0xb040d88481034e 0xb04167853300f2 0xca4196811104ce)) (q (w 0x6da088c31102c6 0x14cc16081110306 0x58c1948323065a 0xbc0b1832d0a8e) (w 0x1432088c11b0056 0x84144411b80fa 0x50e010814282c7 0x52008c0210021)))) (q (q (q (w 0x8400c40158042 0x8601082b28033 0x3e20c1c3f10221 0x6e423941b7829a) (w 0x115422d81ad07c2 0xbcc1fc85c3036e 0xb3408886cd0666 0x6441438007004e)) (q (w 0x6e6160802f0056 0xb941f08249079d 0xb040b9806d00e2 0xf820b9c0270056) (w 0x884038848f035a 0xccc17981730a9e 0x14cc015802f0582 0x5ce0dc80270222))) (q (q (w 0x6b6299806d0c71 0xdf209bc1370b51 0xbc0dc8173035a 0xb040158027026e) (w 0xf401b86ae82e7 0x157c09e81b985ca 0x8fc1724249850e 0x115c2508249035a)) (q (w 0x198419884c5098e 0x98413182110502 0xac01782c102e6 0x5ce01382cd0222) (w 0x11ec22d82910371 0x22409b8439087a 0x6e629980070002 0x1c941f5872f0a1d))))) (q (q (q (q (w 0x156c17280710522 0x652124c533035a 0x11a423e842b0522 0x7c01285e908c6) (w 0x6e429982490006 0xe2422d855e832b 0x2242ad843d050e 0x926299802b0582)) (q (w 0xa440c881ad05c9 0x1094225419184c2 0x9da130c6e10aea 0x100414083630516) (w 0x75409b82cf0b86 0xb0403e8083060a 0x99e299802b005e 0x11b407c81050231))) (q (q (w 0x115c33f840103a6 0x143c26284c90502 0xac01781730662 0xb3c01386e10a66) (w 0x28c0d742778582 0x1e40d242898a66 0x16d40c985a4834b 0xb94117870f034a)) (q (w 0xa0420081c10512 0xac017836304f2 0x9c10782670a66 0x4620c9c2c1059e) (w 0x117c14c81b702d6 0x1a941f0838706c2 0x1b4038857505ca 0x92413182f307f2)))) (q (q (q (w 0xbc0c9817304ee 0x1b8413385330056 0x5ce16082cf004e 0x9c0b9832b0321) (w 0xac01782c1059e 0xa7c0b880da82e7 0x4641b0812e81b7 0xfd433f80f907c2)) (q (w 0x116406d81c703a6 0xa44285850f094e 0x156c0d7807105ca 0xbac299802b0582) (w 0x11120c8c301005e 0xb9407dc0a501f6 0x5e423082910656 0xc267816b02e2))) (q (q (w 0xbac18081b90322 0xac01782c102e6 0x1b2a0b9c2670a66 0xac0b985a9038a) (w 0xf820b9c0790306 0x46209ac471026a 0x5dc0e986630d4e 0x1440f781eb0f12)) (q (w 0xd841af86af0d7e 0x1c417286a507c2 0x129c0dc8249035e 0x109419681950652) (w 0xac191826707c6 0x1d1421b845f0582 0x646017853302e6 0x5ac0b8817908c1)))))) (q (q (q (q (q (w 0xccc1678191099e 0xcb4299802b0582 0x109401783290646 0x646133817307c6) (w 0x1b2c35f81f9099d 0xb040c88381026e 0x4de0b981830056 0x8840b9c04d01ad)) (q (w 0x4bc2298191892e 0xfd41f083cf0342 0x8840b98252825f 0x12640cac4510327) (w 0xdac082829908ea 0xb9431c8075025e 0x143c148828d052e 0x74c0e385330516))) (q (q (w 0x4cc22382e4825f 0x117423480a10926 0x16ec13784ab04d6 0x14cc145812f0656) (w 0x5ac0bb83fe825f 0x1174228819082ef 0x3e608c811d01f2 0x80407c815d0935)) (q (w 0x3e621483e702ee 0x137422984970325 0xf541fd839b09be 0x65207cc0f906ca) (w 0x7dc24284890922 0x4c409681710402 0x1d0c31c807501f2 0xa44146829705ca)))) (q (q (q (w 0x3e6299828b0a1e 0x4bc07c832b01b5 0xbc416985330056 0xb441808683005e) (w 0x3ea06dc2c1026e 0x5c40bc84610656 0x122c08f82e502d6 0x1a0c00180290046)) (q (w 0xb4418082d30516 0xbc015813705e2 0xe72001c2c10a66 0x47a07cc1c703a6) (w 0xfec0b8814d02e6 0xfac17280f9053e 0x114c249813307c2 0x12ac0f0845f08d6))) (q (q (w 0xcb419483e30e8a 0xac145800301b6 0xbc17882d30a66 0x4dc16883010d06) (w 0x77429140038582 0xac00185a90d96 0x44409b86830306 0x47401b82e48007)) (q (w 0x3e624681de81b7 0xb9414887250896 0xd2c1cc8287035e 0x170c1fe840107ce) (w 0xaf4299802b005e 0xb04167821d0cca 0x1c42ad40fb8006 0xd2c1a2828707c2))))) (q (q (q (q (w 0x44629982f307f2 0x4640af815d0d7d 0xf22096c3e30da2 0x17a2097c11d0496) (w 0x7c0128407067e 0x11d2098c0890002 0xe641f0818b01f2 0x3e619f834f07e6)) (q (w 0x472099c3f30d01 0x19fc028c0d300a2 0x12ac253850f086a 0xb941488725091a) (w 0x4de299800700da 0x19fc148810301b5 0x10e421f847b084e 0x36e29980890ab6))) (q (q (w 0x4dc1f186810cc1 0x74c08880db00e2 0xb3c37080fb043a 0xbc160822d0cca) (w 0x36e00182bd0056 0x129c33f848d00a1 0x14cc39284ab086a 0x3e4075834b0906)) (q (w 0x143c05082e50e4a 0x1c1758533094e 0xcac318853e80a3 0xb040288291052e) (w 0x87406d82bd005e 0x19fa028c003042a 0xb941a5813d0906 0x108c05184b3050e)))) (q (q (q (w 0x12ac253850f093e 0x40e30c817681f7 0x71c1fa86a108e1 0xd241a5816b0206) (w 0xdc1438185023a 0xcac1728639007a 0x85402880fb0522 0x14cc01582c1043a)) (q (w 0x36c1758003057a 0xd1c1a64051805e 0x22a07dc33f01f2 0x22e08c820102ba) (w 0x22c33f80cd037d 0x129c1a983f307ee 0x40e17582910e4a 0x44c08b812f0765))) (q (q (w 0x18dc1dc83c48223 0x34c0658111023a 0x71c225867f03da 0x40c07583470cce) (w 0x143c27280fb0e4a 0x1bc1728291094e 0xbac003806d00e2 0x10ec232813080df)) (q (w 0x7c0ce84488197 0x14cc143855b014a 0xdc16f811c8207 0x40c012855b007a) (w 0xa5c19582e50c62 0x32c227850b0522 0xb0402882d300de 0xc15e85330056)))))))) (q (q (q (q (q (q (q (w 0x1c92028c02f01b6 0x1be00384a701f2 0x1d4099878507f5 0xf8c096806f05ca) (w 0x1d431e834080df 0x1e241f084150316 0x85403780eb0692 0xca425383e30582)) (q (w 0xbc1758003057a 0x22a037c0070a66 0xe341fb863502b6 0x13941a9812d0732) (w 0xbac1948725094e 0x57c0b9811c8117 0x10540e3844b0cfe 0x3ac1a387890cce))) (q (q (w 0xb9407d87250116 0x1bc169806d00e2 0xf8c19682c1000e 0xc15e8329094e) (w 0x1d1422980db05d6 0x1be017853300a2 0xf841fd81c708dd 0x108c14383490696)) (q (w 0x1bc06582d3043a 0x14419483e30956 0xbc16080db05d6 0xc15e85330056) (w 0x4640ae847080a3 0xa1c0ab842306ce 0x1f4041834b0732 0x1a0c33282cf0802)))) (q (q (q (w 0x14418281d50396 0x14600185330582 0xc140e081ab0a45 0x1b3436581b101ce) (w 0xac02885a90db6 0xb4a028c3f10006 0x144310406f8296 0x69c1e684228107)) (q (w 0x12ac25281b100fa 0x14cc2a4832b064a 0x8741688079005e 0xc16082cf0436) (w 0x22e01585b10106 0x39c143811b0845 0x87424081b1034e 0x86c19484ab065a))) (q (q (w 0x1a7c2998323059e 0xb0416880790116 0x14c401780510006 0xac017808b065a) (w 0x964345825a8117 0x18c430840cb845e 0x143a06dc291052e 0xbac29984bb0606)) (q (w 0x1e41f6814a81f3 0xb9207dc5330582 0xb404f80cb8196 0x32a016c10f0e8e) (w 0xd402b84230142 0xb4046809909d2 0x854255810f0bbe 0x3ec169820f043a))))) (q (q (q (q (w 0x36c07c84a50606 0x14cc16080830362 0x22c17580030686 0xb601585b1005e) (w 0x20e01780510d39 0x5e40f280bd0401 0xb4c03c87788197 0x164c375821b01ce)) (q (w 0x14cc065802e81b7 0x180c27f40cb8006 0xb4c10a85450e5a 0x35406581b101f6) (w 0xc8429982c101b6 0xbac17c80510006 0xbc194832d0116 0xcb42988083005a))) (q (q (w 0xe017802b005a 0xbc00181bb0c36 0xa44146824e8007 0x18c1b9874a8057) (w 0xbe3718770805b 0x13fa028c34b01ed 0xc2cc408380be 0x32e33e85d28117)) (q (w 0x161206dc0790459 0x8dc17240e780c6 0x3ee33e853681f3 0x14ba081c33f06a1) (w 0x1702088c51301a2 0xb043b382cf0e8e 0xd5417b80db0362 0x86c29e408b8116)))) (q (q (q (w 0x177c132854881b7 0xb4416780790cfa 0x16642e585b10366 0x22e00182c10116) (w 0x165c2ee81b50cf9 0x3f41b8812a8227 0x1742e280ae822f 0x46e054847680bb)) (q (w 0x9fc266800505a5 0x4ae175850f0662 0x4aa096c45501ed 0xac12a824f0076) (w 0x3e605180f88257 0xb4c0cd821705d9 0x9ac16080f9001a 0x68a006c5330656))) (q (q (w 0xcac2a4412f81fa 0x8d419f87708263 0x177c30380f90c22 0x119404a867d0ece) (w 0x6c4098854b0a16 0x166417582c10b62 0x14ac18085cb0006 0x2ca099c08b060a)) (q (w 0x177c32b806305ee 0x2843528610826f 0x3e42e582170846 0xdc348413d8582) (w 0xa3401582e504a6 0x4dc006850f0522 0xb0409981d10366 0x172c001859905d6)))))) (q (q (q (q (q (w 0x22c182852b0602 0x1ccc07c85de801b 0x172c16080790296 0xac40b380668057) (w 0x181a022c259008a 0x8bc3b8833f022e 0xd4086811b008a 0x18c399808d09d2)) (q (w 0xb4c107813d0bbe 0x6cc17b86110582 0xd62a480030b32 0x1bcc169813d0bbd) (w 0xac23282c1006a 0xbe419084ab0a1e 0x129418185cb05d6 0x18841aa82f70116))) (q (q (w 0xc2cc81b3001a 0x34c027402b8262 0x95403f841d0862 0x9ec13f80f905a6) (w 0xbac2958593026e 0xbdc00e81b30b96 0x3401585b10a92 0xb0404580030b32)) (q (w 0x4da00ec54901a2 0x9ec13f852b0256 0x172c175854b0606 0x9fc33d40358366) (w 0x14ac2c9813704f6 0xd406881b30b96 0x16c417582c1003a 0xc2cc800d0056)))) (q (q (q (w 0x1b1430f401d8116 0x170410a873d02a6 0x12fc122812b092a 0xbe429585ab026e) (w 0xa5c14681b30b96 0x7414882e50656 0x34310802b0b62 0xb0404580030b32)) (q (w 0xf743718610801b 0x73c2bf86770d22 0xa4419582e5001a 0xb0401585b1003a) (w 0x6b2006c5cb0116 0x19d4116401d810e 0x1ba015c627013e 0xbf4160823103c6))) (q (q (w 0xfec1a580c2806b 0xf640c4802903c6 0xb040cd819f05a6 0x142c16740458b86) (w 0x19e160823103c6 0x1be2c3864d09f5 0x2b427f81b30e69 0x27c0d680d300de)) (q (w 0x21c211806700f2 0x7442e1804500fe 0x11601f85330006 0x1842033c7630bbd) (w 0x6cc033408b846a 0x189c04f80030b32 0x34170808b001a 0x85c390400d8582))))) (q (q (q (q (w 0x34196852e80cf 0x1742c3408b8006 0x17631f858f046a 0xb8402e80950221) (w 0x17600182c10116 0xd141f080710319 0xb340f086e10cc2 0x22e25383e3004e)) (q (w 0x1052056c7670a79 0x8543c4839b075a 0x22c2ba82610cc2 0x129c26e82c1059a) (w 0x1b72045c3e3084a 0x8fa003c00700e2 0x22400080250206 0x6d43b380cb000e))) (q (q (w 0x96352853e800f 0x12741f182e5000e 0xc8c299832908fa 0x40444007865a) (w 0xc14003806d014a 0x174160808b059e 0x10941948323065a 0x1d14226844107c6)) (q (w 0x2b2003c00d0a66 0x6d407d8071842a 0xb04003808985a6 0x1e02e800d065a) (w 0x22e0da864f04a9 0x9ec04584bb0225 0x22e29980030b26 0x8dc172803704a1)))) (q (q (q (w 0x30e11e853e815b 0xb9404f87330a6d 0x2b4061c1b50186 0xb04166808b0296) (w 0x341948323065a 0x22e003853300ba 0x3419684bb0d3d 0xcb40384007800e)) (q (w 0x3404582cf00ba 0x36c13540718582 0xb043b380c3085a 0x1c03e80710a66) (w 0xb0404582cf004e 0x341948323065a 0xcb4160808900ba 0x1432003c05d001a))) (q (q (w 0x59409340278d06 0x15408d810d0286 0x14f415080fd025e 0x2340da85470a5a) (w 0xb4c10a80718132 0xa8203ec2c100f2 0x6d429b80898e9e 0x264013807d0117)) (q (w 0x1c03c8095011a 0x1e02e800d065a 0x189a03ec27b04a9 0x1740da80070ea6) (w 0x28401a86b48187 0x1c201ac6b903e2 0xb4c10a8095004e 0x81401a82c100f2))))))) (q (q (q (q (w 0x9fc31382e1007e 0x1e411682c105a6 0x17400380c3001a 0x7c406886b4804f) (w 0xb84102808b0d72 0xb4c13f800d0582 0x1e40468099045a 0x1c02e80270186)) (q (w 0xb342a940078582 0x1d40a3402780da 0xbec392835f07c2 0x7bc1498027045a) (w 0xf8c3128697084a 0xb8401f82050dde 0x9e00686270582 0x8ec34383e90b25))) (q (q (w 0x1c151800c806b 0xb84003859c80bb 0x167a038c05d0582 0x160431f80710e66) (w 0xb4c03c809f0006 0x1c02e82c10c4e 0xae166802a80e3 0x15cc2be82a50add)) (q (w 0x39c2d685bd04b2 0x9fc2d380630b36 0x169c11d802b045a 0x189c117809f0c7e) (w 0x16d41228027041e 0x160400682c105c2 0x17403880070006 0xb4c00e8024800f)))) (q (q (w 0xcb400382c1015a 0x6cc07d4027801a 0xb0416980790057 0x14bc0068027065a) (w 0x9e006832d0006 0x67c1fd814d01ed 0xf14157405d83a2 0xdc06a841104a6)) (q (w 0x5340a282e50402 0x62407b806703c6 0xb040e78677033e 0x12d416680070006) (w 0x9fc135845f08fa 0x80c00683290646 0xde2c98215042e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(2,15089819494550180372486),(3,58279955439668),(4,1416241614287347687134003805873288013120970758),(5,120960573808661),(6,69276346802261),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,3136185199805092503558),(16,119860794826887),(18,391858252457164822),(19,477433793142759492),(21,92918665248798),(22,132504641634473),(23,10847149439983603220503),(24,9445872508950864896200),(26,1416266118938182985889381006985203326348967964),(27,1382790497818942049578242944062768172583395394),(33,12349243527),(34,37782842964560689725087767),(40,88255606532848564664836100),(46,722994766375980980790408413188),(51,2150158272886700121074969509773318),(52,67627347927078),(55,6198781630079207538704),(62,418877101442629640),(65,900812843401150480),(68,905324689970200606),(108,90713736257586),(110,490936345016475718),(111,9445818460806795092077),(112,17181671631),(115,132504641650857),(127,1026937825176912004),(128,69827377856572),(132,1324083581899038726),(133,121504356614172),(144,4685981958111746515017),(145,117107921231941),(146,62126568210473),(150,14315123785353289572356),(154,2474716445765130410654687773966380),(156,1806001728584532012),(159,454910297112125460),(160,62128782958640),(170,101167217877140),(172,1010197459362776192571587182654),(177,140751448629445),(182,1783483730783207455),(189,62129655382033),(191,572013783632502857),(192,1643872141999194156),(199,69825297096763),(214,135120634614169604),(221,69826169790551),(222,54168616924539339162553746534389137414),(235,238715522013962260),(240,2150183033198643116711202311913476),(241,2150158273491421285300415744196626),(250,16912310325),(260,99515802632276),(261,887298196832829572),(262,896305396087570564),(271,25390246441303524251942918),(273,11953940565911115702276),(274,139102516781257),(278,50583374045204),(281,508963389319012425),(287,12027736546106405347334),(288,7674777890300112208007),(289,13826056326),(291,168797668292200872429664898447055129903108),(308,16107003945),(309,15053020595190753755202),(310,923326993851793540),(312,932334193106534532),(313,986377388634980484),(314,119860593524899),(321,1153060609002643613),(330,38387453479846891496267846),(332,1842030525603495980),(333,572019280922140745),(336,80273342496798),(354,382843355748802580),(369,307042076661112988414421516332),(376,52232909922324),(389,262471399174598936929398964252),(390,141304223629342),(398,572019281996062790),(399,139102516387988),(413,307043285808316058171913666588),(458,20771479616327491572077834781940203566),(459,563005485335814217),(461,13429734148748914294828),(463,463926291520200745),(465,1135039063399170220),(474,34088417624109),(475,13503584177088541343790),(481,572024230469533775),(485,277330608654923736974124138512),(489,454917444139106381),(527,8523530303),(528,1769950938648330244),(529,1787965337157812228),(531,1751958533056086060),(533,3318039),(534,1842008532686258180),(535,114903864623112),(545,495452590436966473),(549,262470492037476332793191841836),(550,3350807),(553,3350817),(556,3252517),(559,3350821),(562,3252519),(573,14352044320389790793794),(574,14499618272979467206722),(575,14794766178158820032578),(576,16980025501),(579,14757962747159198941214),(582,144296839210555928168030771995941166981159),(593,3318087),(595,14942340130748496445506),(596,495452590638293065),(597,14610298737421724516418),(598,1026940575633997924),(599,1324083581899038729),(601,463926292795170823),(608,3318109),(613,756685010740740136),(615,26391030702085),(616,69825297080351),(617,1026900988382969956),(618,900800198816596040),(620,954843394345042004),(625,1134987379439861884),(628,80273342496894),(629,1080944183911415920),(630,80273342496854),(631,80273342496870),(632,810728206269186100),(645,119688268305299409180672066),(647,311992929939422357805041467422),(648,454900949786730537),(650,81919253839900),(651,138548934582325),(658,8523726907),(665,67),(666,704541),(682,2150098844208105591415719610859524),(689,17614197983535865760865219207527497748),(690,108312768209028),(691,62127776063527),(693,4685981953163004616783),(700,18777495625973433720823837405930176548),(702,69826371084375),(713,307041169708493860410606764060),(725,1567320846287626268),(731,119989355976491107170304004),(734,1080962875139153972),(740,7584178224),(756,10847144905045612494854),(769,139104395952329),(780,68726724984891),(785,463922444504809545),(786,69827377741886),(787,51682885672982),(788,69825297276990),(789,463922444504735766),(790,572024230469492798),(791,69827377725500),(792,60480052568134),(793,14765695157),(794,2576128491667288936085707345477676),(796,2435105338364073656324),(797,140753663393993),(798,314470321470415540720478142508),(801,1044936279962443912),(802,69825297342526),(803,46733808001044),(804,140754468602013),(805,1278038),(808,69827377725493),(809,454896551270432809),(810,101165137199125),(811,101166412439685),(812,1044961021927170212),(813,262470492037476332790507159556),(814,2576128491365168170659189658861612),(815,454892702644117542),(816,69827377856604),(817,68727664943149),(820,508962286787174438),(821,8117414155483744444549),(822,69825297104947),(823,68727664902197),(824,68725651243059),(825,563000534983155732),(827,46732801359901),(828,69827176357919),(830,110513268007060),(834,495452589698629654),(835,572024230469492830),(838,60480052568102),(839,172882219891445379294602827415091591757868),(840,1886474563802689492889026859032582),(841,4685981961960171290686),(842,3394583760616297144391),(843,69827377872990),(844,110513267908741),(845,563017031214735420),(849,1080980467325198420),(850,463918595878494230),(852,14295793845),(857,572019282331623472),(858,21104009714348093806178778924079104028),(859,463926292795432998),(860,69827377684511),(861,16980287636),(862,117107921592453),(863,69827377872958),(864,131949919068239),(865,454892702174257172),(868,262463237744553761983627837444),(869,16912310332),(871,68725651243067),(872,69827176046639),(873,2089330845372795292462036887445508),(874,307042983687519092713074475052),(875,307042983687519092713074475057),(877,7181475876),(879,1026913079789002789),(881,56631425687559),(883,59380540940324),(884,59380540940356),(887,8523595835),(889,122060556279953),(892,32038674249289998237229062),(893,119860593524822),(894,572019281391763503),(897,56631426162767),(898,14462814868921438027822),(899,454892702778335252),(900,572004986935435337),(901,7859218307238809895077),(903,62129655382057),(904,104465952989207),(905,562996686692458525),(906,572025879736934494),(908,139102516707476),(910,563012082606833717),(911,572019281996005438),(913,120960574890117),(915,14765695045),(916,12349235336),(917,125908847075529),(920,125908377215124),(921,905324691513852052),(923,101166412382343),(924,29140413816852),(925,16980287645),(926,139104396026076),(927,1031445275242733716),(928,62129789542417),(929,62129789599785),(932,128108407095337),(933,1085495067035598984),(934,125908377215123),(935,13490389127),(936,828744800513179716),(938,9335043396576731594800),(939,117110337503365),(940,22542404427784),(941,16980287684),(942,117110337872036),(943,14765654111),(944,55528894341140),(945,110513268007062),(948,981901280825409620),(951,62126568210477),(954,563017029805056045),(959,55531914371117),(960,4685936917166730846270),(961,2150190453584401461496005454520324),(964,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2510930,get4 s2510930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2510930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc10b821500b9 0x17600683e3000e 0x1d3c34c80770541 0x17429b802b0ec6) (w 0x6cc19683050a1a 0x9fc135845f059a 0x80c00683290646 0x9fc19480368057)) (q (w 0x3401582030646 0x1763688200806f 0x7843b087890c6a 0x67c1ec81870052) (w 0x164c01b81cf0cee 0xb3413f84a70056 0x341948323000e 0x32015c0270406))) (q (q (w 0x9201bc0070ca2 0xc3419c4025813e 0x94c27b82a50556 0x78c085804700be) (w 0x8b403f80850caa 0x942a38203000e 0x8b403c867d0a6e 0xc84160802b006e)) (q (w 0x9c0068323065a 0xa402840258366 0x7441fd819f029a 0xae1d683c4804f) (w 0xc19680250a5d 0x108c2854025801a 0xb4c167807f010e 0x142c22c8026806f)))) (q (q (q (w 0xa4c01b83e3059a 0x14cc170803f0d2e 0x21c36440278582 0xb443ba818f00fe) (w 0xfc0b080270c5e 0x14cc31382e10d2e 0xc16083e30c4a 0x9e0128007001a)) (q (w 0xb04313809f0ea1 0x1f201bc1b3004a 0x4d2027c159009e 0x1a4431c81cd0312) (w 0x91c0f881ef07d2 0x9fc10182c10d6a 0x85410b86ef007e 0x73c3484051846a))) (q (q (w 0x6f2038c20301a2 0x128c25380a50312 0x17543c4823b0856 0x7c43488763039a) (w 0x80c03886b500a2 0xfc04f81b304fe 0x3431382c105c2 0xdc0138025000e)) (q (w 0x14401f8070804f 0x189c16082e1001a 0x8fa01bc007004a 0x33c17a40518b56) (w 0x24033815907b2 0x1fc16782110e12 0xb44170803f000a 0x34c04140098582))))) (q (q (q (q (w 0xfc00e80090156 0x189c04f873305c2 0x6cc2998025001a 0x9c16082d100f2) (w 0x10cc0274027800e 0x7421081f101a6 0xb4c03f8087000a 0x1c0068045006e)) (q (w 0xb04170803f0b06 0x9400180270c4e 0x13e069806e806f 0x27c1698079003a) (w 0x128c260805080cf 0x7342ca8789006a 0x1ad40f886910c06 0x165c033827f00e2))) (q (q (w 0x160c003800d008a 0x189c16082e1007e 0xdc2c382f9004a 0x13a01ac0270006) (w 0xb4403c801d0012 0x160c003800d006a 0xb04170803f013e 0x9400180270c4e)) (q (w 0x1e13d824e8007 0xe041c281bb0825 0xe001861b0006 0x1512004c6b90a61) (w 0x3629b8235063a 0x15e200ec3930729 0xa3c1e2402587aa 0x7bc02e40278792)))) (q (q (q (w 0xae0b7802a806b 0x96c12f829d0485 0xa601482c4806f 0xb201fc1810735) (w 0xb615c80e702c6 0x2cc39480a909a5 0x13e079844a808b 0x14619183e90d0d)) (q (w 0x164a02ec1f10e3d 0xeac01240678552 0x134420c8417075a 0x15740318642804b) (w 0x104c0f5863c80df 0x9f41714071882e 0x3a40cc40758e86 0x1f6049866a80ef))) (q (q (w 0xa0a024c0490239 0xdfc00e40838836 0x22e102848c803b 0xcea049c28d0ad5) (w 0x1b6c2bc409f8b92 0x30e0ed8712815b 0x172065c04b0cb5 0x1a431640cf865a)) (q (w 0x39e03185da81b7 0x1d840cf80f50aa9 0x246048831e81e7 0x121a07ac0ed0bd1) (w 0x7fc3aa40f78272 0x61c0cd40f98382 0x81410382e081f7 0x108c05185b681fb)))))) (q (q (q (q (q (w 0x2a40d987368147 0x18a41f4868e8207 0x3e40fd82a9082e 0x43606882a08217) (w 0x7c410081cd0215 0x82c3ad410b865a 0x54008801904ea 0xcf40708031056a)) (q (w 0xc620d83170c76 0x3bc288800b033d 0x67c0c4821e8017 0x44e18982d68223) (w 0x3fc38c80330eb9 0xd42019c09d0362 0x1b52078c0f10432 0x194c37382130efe))) (q (q (w 0xebc19f80ef073e 0x188c25483df058e 0x46e0268758822f 0x1a1c093c3d70c45) (w 0x4be0b080f68257 0x1ec04081070859 0xb8c07481d70232 0x15f41e3827d04d6)) (q (w 0x2b203dc3a70d66 0xe9c19f81050afa 0x16dc05080a28103 0x2f405d819e8143) (w 0x194c08885108147 0x8ec31840ad81de 0x25c16e40bd8752 0x8d4393825081d3)))) (q (q (q (w 0x174c3918044820b 0xb742b280b0808b 0x6cc39180970163 0x15dc07385db0a4e) (w 0x18c1b8825e81cf 0x12a43044111844e 0x57c38241198702 0x12a435b813188fa)) (q (w 0x8c11141198232 0x52099c253049e 0x96c14e8243044a 0x89c03181110226) (w 0x19e419681268223 0x1aa40aa870a824f 0x4d60d8809d0eba 0x80406380cd0c55))) (q (q (w 0x4de0938544818f 0x16542c6831d0b31 0x1b5c1da86d48273 0x84c36083230822) (w 0xe7c25481170dce 0x16b4302861f01de 0x1e0c03c8706822f 0x1b9c10783910e32)) (q (w 0xcfc077839f01e2 0x14cc30385b10cd2 0x49c090853c81e3 0xfc4299811701e2) (w 0xc411a813904d2 0x2041d3852481e3 0x5e432f80ef017a 0x176c2cf85d30bbe))))) (q (q (q (q (w 0xc407885870b66 0x149404540818066 0xf1c13e847c8117 0x4240ba84630d66) (w 0x18b40f581ef0df2 0xdac2be83d5007a 0xa6c1d384430d0a 0x160c2c885950b32)) (q (w 0x1d7c311403d846a 0x110c3a183db054a 0xe2c1078356817b 0x32a078c70f049e) (w 0xf6c16382c90dc6 0xc84311862b020a 0x3c415282a9066a 0x8d418b80bd0752))) (q (q (w 0x2f629982690c3e 0x35a065c03d026e 0xc240368073017e 0x12fc0a78151014a) (w 0x11fc171844d08a6 0x1d0c13e810704d6 0x1d04342836b0afa 0x5e414d83a70d66)) (q (w 0x14cc05e81270196 0xfc411a803d04d2 0x47a01ec3430006 0x12d40a682ad00d6) (w 0x9f4049847d05c6 0x5e42be86b30e86 0x176c2eb85df074e 0xd0c01e85870b66)))) (q (q (q (w 0xc41bd83f10102 0x169c085853e807b 0x5e430485bf062e 0x163c30685d50c22) (w 0xc5c319803d0062 0x1664067852e807b 0x2b2036c0310b2a 0xe7c0e786e70502)) (q (w 0xf54343407381de 0x1ec1e383290e06 0x3a4293407b874e 0x16b41cf8073041e) (w 0xc30284b30066 0x90a019c317048a 0x97c12d82b10042 0x47c10780470226))) (q (q (w 0x22a039c0ef073e 0x1a342be8391071e 0x16c42de86b3063a 0x1cc09a826902f2) (w 0x1b40bc8031007a 0x20604b82d880e7 0x18040bc807b0a3e 0x1ec31985a480f7)) (q (w 0x14cc01980730c0e 0xf418b806d07e2 0xf2019c03106ee 0xce01983170e56) (w 0x1484361809d0b4d 0x17fc35d8079012e 0x14fa036c0330b1e 0x3a4290807381a2))))))) (q (q (q (q (q (q (w 0xcc0368317044e 0x195c2744033807a 0x34429581030122 0xf601985490366) (w 0x33c09380d101cd 0x2c4047808880db 0x3403187230a5a 0x3618b806d0366)) (q (w 0x6cc2e980630089 0x4ac196853c808b 0xc5c0068605008a 0x360198031007a) (w 0x442022c3170e79 0x1c441b5407b86e2 0x6cc2a283a70d0a 0x22629b81e7046a))) (q (q (w 0xa94127820f0eb5 0x8d43c08321066a 0x1b40448537062e 0x11401e807b062e) (w 0x13ba006c033001a 0x148408180910cae 0x3401980730366 0xce0f78200801b)) (q (w 0x18ba012c6450049 0xf6c170403d8176 0x14e2022c703051a 0xc2d1406d81a2) (w 0xc26c40738b42 0x854374407b801a 0x1de0ec80768113 0xbe408a842f0669)))) (q (q (q (w 0x14e2045c3fd0402 0x74410040918d72 0xff417c872a8127 0x168c0068072814b) (w 0x154428a81a880e7 0x38c0e081d103aa 0xb1c17582e0815b 0x1e13f80068163)) (q (w 0xc2a05ec1e90a59 0xdcc27540bf850a 0x134c077869b0a9a 0x66c0cf83d9014a) (w 0x5c03c809d09e2 0x1542052c013001e 0xdcc26580ef01fe 0xcfc34d835109d6))) (q (q (w 0x1cfc16e84d3041e 0x3c00b83fd05f2 0x6c43ae40cb8026 0x100206bc0e3019f) (w 0x15dc1c6871d0246 0x134c329854d06e6 0xf6406b84f10e62 0x136405680a50196)) (q (w 0x1ec2bd856d0006 0x296009800f002e 0xf6406b865309e1 0x18c17c84cb07fa) (w 0xb2c056803705ba 0x15ec071865909a6 0x3c00b801300f6 0x15340d9806e806f))))) (q (q (q (q (w 0x33c2a8406f81de 0xdc107835100de 0x38c32c84d3067e 0x4c00780170ada) (w 0x158201bc0a5048a 0x67a01bc0370006 0x196427884d300de 0xc26c80ad0412)) (q (w 0x38c052803700f2 0x3c00b807b0af6 0xd6201bc2450026 0x22c0be406f81c6) (w 0x11e4185820101aa 0x197425383210822 0x1adc1cc83b1075e 0x1bc26984a90242))) (q (q (w 0xfec05882850716 0x15c42ab83e30c5e 0x15ec00180ad046a 0x3c00b801300f6) (w 0x454094854c8117 0xf441528253008e 0x11e07280e302d2 0x31c10080bd01ed)) (q (w 0xe341cc84eb008e 0x2b411a85710716 0x57c1d2808b0006 0x1ec2bd84a90d6e) (w 0x11e00780170026 0x112c23480eb005d 0x1a941708297094e 0x18641a783d707ca)))) (q (q (q (w 0xe5c0af804707f6 0x155c19f84a90d6e 0xc05682350ae2 0x5c009807b0af6) (w 0x4c41b4402f801e 0x1c38183bb0886 0x93c1d183d507ca 0x83c11583fb0802)) (q (w 0x15a4037835b0716 0x38c09d808b005e 0x136411a85710aae 0x1ec2bd8003015a) (w 0xbe00780170026 0x4cc1e080c70a1d 0x11ec272848f076e 0xb840af8297094e))) (q (q (w 0xf94003844306d2 0x10041ea83d707c6 0x8d42b8855707f6 0x4c03d857b0006) (w 0x14b2023c00f002e 0xdbc2658115018e 0x93c01783bd09d6 0xe2c1ae820f04a2)) (q (w 0x15a407180ad008e 0x15ec2b682350006 0x3c01b84d500f6 0x1d7a037c0170026) (w 0xf6c1fe82e105f2 0x93c152836507aa 0x11c1c5835d041e 0xc2b480e3015a)))))) (q (q (q (q (q (w 0x5c009807b0af6 0xf2a045c235001e 0x132c1fe804d0162 0x13ac1b4836f07aa) (w 0x11404583bd00de 0x83c127825104fa 0x15a4023838b06ba 0x8d42b8855701c6)) (q (w 0x1ec2bd8003015a 0x15b401b84d5005e 0x11e009800f002e 0x2b41fe82f90669) (w 0x1ec2bd82a50006 0xc8400780170026 0xf8c1f28118809b 0xe6432e811880df))) (q (q (w 0xff41fd804d0162 0x15c42ab804500de 0xe5c00180ad046a 0x12a435b815f067e) (w 0x5c009807b0af6 0x6d43ae4045801e 0xb24210404d81c6 0x12bc369846305ca)) (q (w 0xe402684f101e6 0x114129824f0046 0xdd40af810f0776 0xcfc25486b706f2) (w 0x2b401780470686 0x135411a800309b2 0x155c03d857b006e 0x4c00780170ae2)))) (q (q (q (w 0x5c00784ed0ada 0x76c00d400f8026 0x5e18c82dc8027 0x6a011c2b70679) (w 0xe9c221402f821a 0xc16b84d8806f 0x9cc13682710df6 0xff201cc00f0416)) (q (w 0xe417c83190026 0x136410586a909e2 0x1bec03d84e30006 0x3c139826d04e2) (w 0x12b406c835c8027 0x82c200838b071a 0x1ec271801307b2 0x9cc13682710df6))) (q (q (w 0x1ec27181d1001e 0x9cc13682710df6 0x1aa42784013801e 0xc26c820b0026) (w 0x9cc13682710df6 0xbe416b4013801e 0x1bec00184d90026 0x9cc105827104da)) (q (w 0xeac34b4013801e 0x26c16d40398282 0x29c05484ec808b 0x19dc0428646808f) (w 0x1be3388652809b 0x11203dc1790125 0x25c00b40458452 0x22e1d38692802f))))) (q (q (q (q (w 0x136204bc09b0d79 0x1da04dc0a9014e 0x13aa03bc66307b2 0x1ae42cc40138026) (w 0x5241fd40a58a5e 0x372056c1d30402 0x1e003866104fa 0x92050c0fd0141)) (q (w 0x4400940258db6 0xc00685e48023 0x141c069853e8163 0xf605c803c817b) (w 0x2e6147828d0d2d 0x31e2cb800d0b11 0x32e0ae816106d5 0x1caa067c1630e95))) (q (q (w 0xc041e540d7861e 0x242d740d985f6 0x262d885a300e6 0x17ba039c1db0201) (w 0x38e2fe80dd8006 0x39628e80030a35 0x39e37d80030ed1 0x3a62f980030bc9)) (q (w 0x404075c14d033d 0x2c42f940f183b2 0x66c1ec866e8163 0x2c17c806e81e7) (w 0x1be15c80ce8017 0x42067c0030a75 0x31a008c019002a 0x25400440158006)))) (q (q (q (w 0xeb436883c68033 0x27604e8008812b 0x22046c08d0011 0x6c400440998132) (w 0x262408008818f 0x2ae0d980470155 0x18a401283d3009d 0xeb41d5841707aa)) (q (w 0xa40cf404f8832 0x33c29c4029810e 0x33e007820a810f 0x4207ec019015d) (w 0x35c18a80210482 0x4c02b872b044e 0x832009c0450e9a 0xae412f825700ae))) (q (q (w 0xdb4007874d008a 0x52009c2270026 0x10b200ac58b014a 0x5341e240218076) (w 0xee0e681750332 0x3ea020c0410df1 0x7bc37e40458386 0x2542b3806880af)) (q (w 0xcbc1354069874e 0x3440434095864e 0xebc1948294814b 0xe9c06d40b98172) (w 0x93c00f802081af 0xc281401f84aa 0x13c09640218a02 0x19b421380290332)))))))) (q (q (q (q (q (q (w 0x7f40ba81ff0a76 0x15c38783c905d2 0xa9400885fd0dde 0x192407080230642) (w 0xeec2dc85f5066e 0xaac0bd40118716 0x8c00885028047 0x2c2008c64b0716)) (q (w 0xe842f880298112 0x461c580110bf2 0x2aa027c41b0bf1 0x1acc058405780be) (w 0x2ae0bc85fd0113 0x2ac02bc0570029 0x140c03c80c100ca 0x14741c584030046))) (q (q (w 0x196008804f009a 0x3e4161802700cd 0xb1416a82d303fe 0x17d41f8804d00ca) (w 0x44027838b0b72 0xfa41788416809b 0x70c0e680270896 0x9e01581ff03f6)) (q (w 0x7f40ba85630cd9 0xf640c383c30112 0x17f401580270336 0x13c10885b90bea) (w 0x9e026838b0022 0x492015c07900ad 0x47c0cb85fd083e 0xac0bc870f049a)))) (q (q (q (w 0x9c042851d00fa 0x13c0118503009a 0x461c580110806 0x8e39e831b0c95) (w 0x1b7c016813f0ba1 0x73c33b819f07be 0xc42f080850be2 0x192a013c0230836)) (q (w 0xc6c20240098012 0xac1c580288057 0x106c00480270a3a 0x17c42e880310bc2) (w 0x20c32540098046 0x15400a40098012 0x35406884f68047 0x159400b809a804f))) (q (q (w 0xa605380a90036 0xba015c0c701f9 0x13da016c099011a 0x143415080d500b2) (w 0x6c02c84f48063 0x29c01880d101a6 0x6e0578043016a 0x2cc029802701c9)) (q (w 0x6c04e802d0152 0x9e015801b818e 0xa602380030051 0x25c01080d3010d) (w 0x3c013802900b2 0x6405a801b016e 0x39200cc0c70036 0xfa00dc51d001a))))) (q (q (q (q (w 0x744079402786fe 0xae1f180348053 0x52016c23b0171 0x18c00a403180be) (w 0xfe02d8014806b 0xba00ac1b30029 0x9b407380cf002e 0x3e007827104e6)) (q (w 0x3a00bc2ff0039 0xbe39480b30152 0x284000804b01e9 0x342e7400188ca) (w 0x11e0e6876e8087 0x3ea025c757005d 0x324311404d8392 0xfc007404f8d4a))) (q (q (w 0xb3400f400f8046 0x8cc00e401f80fe 0xf5c1ed82c70cde 0x8d4065804f03d2) (w 0x19bc1df8442803b 0x741eb83db0126 0x34c29c401d809e 0x13401380288047)) (q (w 0x5434c802e804f 0x3440724029806a 0x392017c53b0052 0x1b3a01ac02900da) (w 0x4bc03d403f8392 0x2fc1fd404f8e86 0x12a029c3e30c5e 0x29c0574055802a)))) (q (q (q (w 0x5402a800f011e 0x14403a86b2801f 0x12a028c179074e 0x4c29e40318062) (w 0x12e037825c8027 0x6fa02ac0b10c1d 0x61c26881f3018a 0x1afa02bc3e30392)) (q (w 0x3c431e844b0196 0x8d4016817f000e 0xb1c2874007809a 0x92c0d682e505ce) (w 0xaa40ae811d0092 0x14cc02780f7054e 0x5e4267807b00ee 0x334000816c809b))) (q (q (w 0x16600685388003 0x16e0ec80eb01e5 0x5fc003803d00a5 0x1e0e88003005a) (w 0xb62e880030b9d 0x9a01ec0430ba1 0x242fd402780b6 0x5401880bc8013)) (q (w 0x3c06e401581d2 0x14cc00385ce8063 0x5400180350bce 0x21a003c031001e) (w 0xc42e78015824e 0x3c003800300aa 0xa405280e4800f 0xa62003c00f000e)))))) (q (q (q (q (q (w 0x7c404a8057015a 0x14ec018c3e30a66 0xac1fe83010bea 0x17f41f185e103a2) (w 0x94201ac007001e 0x7c11c80d900d6 0x3c41358005059a 0x1a5c38a8071075e)) (q (w 0x147401485d1006a 0xff4061830105f6 0x7442f985f50a66 0x3c2fe83e30bc2) (w 0x27c34a4005800e 0x1041eb816f00d2 0x35c04580470c5a 0x21c06881f100ba))) (q (q (w 0x14942fa85e10a66 0x1400485f9074e 0x3c00385fd0be6 0x14017802c800b) (w 0x1892002c00f000e 0xff414281f10062 0x1e1f1866f03a2 0x3e28d80830bd5)) (q (w 0x7e002816b0065 0x7c06880070a51 0x342a3401f8a2e 0x4c29b40298a76) (w 0x2600485f88027 0xbe2f0873b0bf5 0x1474014c0d10051 0x2c2017c5e1005e)))) (q (q (q (w 0x38c379832100ba 0x4420440318636 0x840e08031005a 0x38c0f880d3024a) (w 0x39418d8009000a 0x21c2fd802f0596 0xb2c052802f0596 0xc640404009805e)) (q (w 0x14ea016c51d0023 0x240e8802b000e 0x14d401680e30bea 0x14ac00f850c800f) (w 0x1c00681f50022 0x14cc00e80008013 0x1c002807b00ee 0x4601480088003))) (q (q (w 0xac18380bb004d 0x4a00ec1db0c5e 0x440ed800b01a2 0x5a009c0050012) (w 0x18bc015803903d6 0x1ec0ed853300e6 0x2200bc00502f2 0x2c00e854901a2)) (q (w 0x24008800503b6 0x19cc01f804c8017 0x140ed86cb0002 0x5c0098007001a) (w 0x76004800b0022 0x57425580490845 0x13c07b8189054e 0x2ec07680450e72))))) (q (q (q (q (w 0x7417f83070146 0x403d8179002e 0x2c03b80130a66 0x2400881db0d96) (w 0x6003800d000a 0x35401080610095 0xf4007836d0572 0xc00085eb0836)) (q (w 0x540744009800e 0x42f685ef0012 0x3a004c0070006 0xc000803d014a) (w 0xafc06f400b800e 0x1d2401084a90dce 0x2c122811b01d2 0x106c00485e301de))) (q (q (w 0x42f680050bd6 0x8a004c0070006 0x2e00380030002 0x2c010803100b1) (w 0x17b401e80090036 0x29400380030002 0xf7401d400b8002 0x3a4351803700a2)) (q (w 0x14cc1a1800b0536 0xc00085ef000a 0x2e00483bb000e 0x14cc19681f10049) (w 0x178c07780090bde 0x400380030016 0x2440008087000a 0x1c00180010bde)))) (w 0x32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h112 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510930 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4142⟩,⟨Z476,(R u37 Z1911 37),Z3599,Z476⟩,⟨Z936,Z2346,Z3907,Z936⟩,⟨(R Z1229 u96 96),(R u37 (R u21 Z2716 21) 37),Z4017,(R Z1229 u96 96)⟩⟩,⟨⟨(R u1 Z38 1),Z1735,Z3319,(R Z4167 u127 127)⟩,⟨Z525,(R u101 Z1995 101),Z3647,Z525⟩,⟨Z1016,Z2382,(R Z3954 u115 115),Z1016⟩,⟨Z1331,Z2790,Z4039,Z1331⟩⟩,⟨⟨(R u1 Z104 1),Z1798,Z3420,(R u1 Z104 1)⟩,⟨(R Z723 u80 80),(R u57 Z2067 57),Z3747,(R Z723 u80 80)⟩,⟨(R u85 Z1073 85),Z2511,(R Z3975 u79 79),(R u85 Z1073 85)⟩,⟨Z1500,Z2869,(R Z4090 u115 115),Z1500⟩⟩,⟨⟨(R u76 Z185 76),(R u37 Z1873 37),Z3498,(R u76 Z185 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3820,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),Z2610,Z3996,(R u21 Z1144 21)⟩,⟨Z1544,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4114 u107 107),Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u37 (R u1 Z1678 1) 37),(R (R Z3209 u122 122) u125 125),(R Z4148 u115 115)⟩,⟨(R Z480 u12 12),(R u101 Z1936 101),Z3611,(R Z480 u12 12)⟩,⟨(R Z957 u27 27),(R Z2350 u48 48),Z3913,(R Z957 u27 27)⟩,⟨(R u57 Z1245 57),(R u101 (R u85 Z2742 85) 101),Z4023,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z45 1),Z1753,Z3325,(R u1 Z45 1)⟩,⟨(R u91 (R u76 Z546 76) 91),Z2023,Z3663,(R u91 (R u76 Z546 76) 91)⟩,⟨Z1038,Z2399,Z3959,Z1038⟩,⟨(R (R Z1339 u89 89) u122 122),Z2812,Z4044,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z151,Z1822,Z3427,Z151⟩,⟨(R u16 Z731 16),(R u57 Z2080 57),Z3755,(R u16 Z731 16)⟩,⟨(R u21 Z1080 21),Z2551,(R (R Z3980 u79 79) u127 127),(R u21 Z1080 21)⟩,⟨Z1507,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4100,Z1507⟩⟩,⟨⟨Z353,(R u37 Z1885 37),Z3505,Z353⟩,⟨Z894,Z2276,Z3854,Z894⟩,⟨Z1182,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4002,Z1182⟩,⟨(R u32 Z1556 32),(R u57 Z3117 57),Z4119,(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1723,Z3231,(R (R Z4153 u115 115) u127 127)⟩,⟨Z492,(R u37 Z1969 37),Z3633,Z492⟩,⟨Z990,(R u112 Z2358 112),Z3942,Z990⟩,⟨Z1293,Z2766,Z4028,Z1293⟩⟩,⟨⟨(R u65 Z70 65),Z1770,Z3351,(R u65 Z70 65)⟩,⟨(R (R u76 Z615 76) u108 108),(R u112 Z2042 112),Z3670,(R (R u76 Z615 76) u108 108)⟩,⟨(R u21 Z1046 21),(R Z2406 u48 48),(R Z3964 u79 79),(R u21 Z1046 21)⟩,⟨(R u91 (R u76 Z1423 76) 91),Z2824,(R Z4049 u127 127),(R u91 (R u76 Z1423 76) 91)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3473,(R Z163 u12 12)⟩,⟨(R u32 (R u16 Z780 16) 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3769,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u21 Z1086 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3984,(R u21 Z1086 21)⟩,⟨(R u32 Z1513 32),Z2908,(R Z4104 u107 107),(R u32 Z1513 32)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1894 101),Z3521,(R u1 Z414 1)⟩,⟨Z899,(R u37 Z2287 37),Z3871,Z899⟩,⟨(R u32 Z1193 32),Z2689,Z4007,(R u32 Z1193 32)⟩,⟨(R u32 Z1563 32),Z3158,(R Z4125 u107 107),(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1728,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4159⟩,⟨(R u76 Z499 76),(R u37 Z1974 37),Z3641,(R u76 Z499 76)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u112 Z2368 112),Z3949,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2771,(R Z4033 u127 127),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z91 1),Z1775,Z3412,(R u1 Z91 1)⟩,⟨(R u16 Z683 16),(R u112 Z2054 112),Z3742,(R u16 Z683 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 (R Z2485 u80 80) 112),(R Z3970 u79 79),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1452 21),Z2832,(R Z4083 u107 107),(R u21 Z1452 21)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1866 u108 108),Z3491,(R u76 Z178 76)⟩,⟨Z830,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3811,Z830⟩,⟨(R u21 Z1131 21),(R (R Z2589 u113 113) u122 122),Z3992,(R u21 Z1131 21)⟩,⟨Z1518,(R u57 Z2925 57),Z4109,Z1518⟩⟩,⟨⟨Z459,(R u37 Z1906 37),Z3550,Z459⟩,⟨Z908,Z2329,Z3898,Z908⟩,⟨(R u32 Z1200 32),(R (R Z2697 u115 115) u124 124),Z4013,(R u32 Z1200 32)⟩,⟨(R u32 Z1608 32),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4129 u107 107),(R u32 Z1608 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 (R u1 Z1666 1) 37),Z3199,Z4143⟩,⟨Z477,(R u37 Z1912 37),Z3606,Z477⟩,⟨Z942,Z2347,(R Z3908 u107 107),Z942⟩,⟨(R Z1230 u96 96),(R u37 (R u21 Z2719 21) 37),Z4020,(R Z1230 u96 96)⟩⟩,⟨⟨(R u1 Z39 1),Z1737,Z3321,(R u1 Z39 1)⟩,⟨Z530,(R u101 Z1996 101),Z3649,Z530⟩,⟨Z1022,Z2394,Z3955,Z1022⟩,⟨(R (R Z1336 u89 89) u122 122),Z2803,(R Z4040 u107 107),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1817 u107 107) u115 115),Z3422,(R u65 Z116 65)⟩,⟨(R u16 Z725 16),(R u57 Z2070 57),Z3749,(R u16 Z725 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2541,(R Z3976 u79 79),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1501 32),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4092,(R u32 Z1501 32)⟩⟩,⟨⟨(R u76 Z187 76),(R u37 Z1875 37),Z3500,(R u76 Z187 76)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3823,(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1154 u151 151),Z2613,(R Z3997 u107 107),(R Z1154 u151 151)⟩,⟨Z1545,(R u57 Z3106 57),Z4116,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u101 (R u65 Z1692 65) 101),(R Z3210 u122 122),(R Z4149 u115 115)⟩,⟨(R u76 Z486 76),(R u37 Z1959 37),Z3612,(R u76 Z486 76)⟩,⟨(R Z962 u27 27),(R Z2351 u48 48),Z3914,(R Z962 u27 27)⟩,⟨(R u57 Z1254 57),Z2753,(R Z4024 u107 107),(R u57 Z1254 57)⟩⟩,⟨⟨(R u65 Z63 65),Z1755,Z3326,(R u65 Z63 65)⟩,⟨(R (R u76 Z612 76) u80 80),Z2030,Z3665,(R (R u76 Z612 76) u80 80)⟩,⟨Z1039,Z2400,(R Z3960 u127 127),Z1039⟩,⟨(R Z1340 u122 122),Z2814,Z4045,(R Z1340 u122 122)⟩⟩,⟨⟨Z157,Z1825,Z3428,Z157⟩,⟨(R u16 Z733 16),Z2117,Z3756,(R u16 Z733 16)⟩,⟨(R u21 Z1081 21),Z2560,Z3981,(R u21 Z1081 21)⟩,⟨Z1510,Z2903,(R Z4101 u127 127),Z1510⟩⟩,⟨⟨(R u16 Z371 16),(R u37 (R Z1888 u5 5) 37),Z3506,(R u16 Z371 16)⟩,⟨Z896,(R u37 Z2278 37),Z3865,Z896⟩,⟨(R u32 Z1187 32),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4003 u115 115),(R u32 Z1187 32)⟩,⟨(R u32 Z1557 32),(R u57 Z3118 57),Z4120,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1724,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4154⟩,⟨(R u76 Z496 76),(R u37 Z1970 37),Z3635,(R u76 Z496 76)⟩,⟨Z992,Z2361,Z3943,Z992⟩,⟨Z1294,Z2767,Z4029,Z1294⟩⟩,⟨⟨(R u65 Z71 65),Z1771,Z3352,(R u65 Z71 65)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u112 Z2048 112),Z3689,(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u21 Z1050 21),(R u112 (R Z2482 u108 108) 112),(R Z3967 u79 79),(R u21 Z1050 21)⟩,⟨(R u91 (R u76 Z1428 76) 91),Z2827,Z4079,(R u91 (R u76 Z1428 76) 91)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3475,(R u76 Z172 76)⟩,⟨(R u32 (R u16 Z785 16) 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3773,(R u32 (R u16 Z785 16) 32)⟩,⟨(R Z1102 u150 150),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3989,(R Z1102 u150 150)⟩,⟨(R u32 Z1515 32),Z2909,Z4106,(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z1898 101),Z3522,(R u1 Z417 1)⟩,⟨Z901,(R u37 Z2290 37),Z3872,Z901⟩,⟨Z1194,Z2692,Z4008,Z1194⟩,⟨Z1569,Z3166,(R (R Z4126 u107 107) u115 115),Z1569⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1729,(R u112 Z3304 112),(R Z4160 u127 127)⟩,⟨(R u76 Z500 76),(R Z1983 u167 167),Z3642,(R u76 Z500 76)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u112 Z2371 112),Z3950,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2776,Z4036,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z92 1),Z1782,Z3415,(R u1 Z92 1)⟩,⟨(R u16 Z684 16),(R u112 Z2055 112),Z3743,(R u16 Z684 16)⟩,⟨(R u85 Z1061 85),(R u112 (R (R Z2486 u80 80) u108 108) 112),(R (R Z3971 u79 79) u107 107),(R u85 Z1061 85)⟩,⟨(R u21 Z1458 21),Z2859,(R Z4084 u107 107),(R u21 Z1458 21)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1868 u108 108),Z3493,(R u76 Z181 76)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3813,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1133 21),(R (R Z2591 u113 113) u122 122),Z3993,(R u21 Z1133 21)⟩,⟨Z1519,(R u57 Z2926 57),Z4110,Z1519⟩⟩,⟨⟨Z465,(R u37 Z1907 37),Z3557,Z465⟩,⟨Z923,Z2335,Z3900,Z923⟩,⟨(R u32 Z1202 32),(R (R Z2698 u115 115) u124 124),Z4014,(R u32 Z1202 32)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4131 u107 107),(R u32 (R u16 Z1609 16) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u37 (R u1 Z1672 1) 37),(R (R Z3205 u122 122) u125 125),Z4144⟩,⟨Z478,(R u37 Z1913 37),Z3608,Z478⟩,⟨Z943,Z2348,Z3910,Z943⟩,⟨(R Z1232 u96 96),(R u37 (R u21 Z2720 21) 37),Z4021,(R Z1232 u96 96)⟩⟩,⟨⟨(R u1 Z43 1),Z1749,Z3322,(R u1 Z43 1)⟩,⟨(R (R Z533 u12 12) u27 27),Z2011,Z3651,(R (R Z533 u12 12) u27 27)⟩,⟨Z1033,Z2395,Z3956,Z1033⟩,⟨(R (R Z1337 u89 89) u122 122),Z2806,Z4042,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z139,Z1818,Z3424,Z139⟩,⟨(R u16 Z728 16),(R u57 Z2074 57),Z3752,(R u16 Z728 16)⟩,⟨(R u21 Z1077 21),Z2547,(R Z3977 u79 79),(R u21 Z1077 21)⟩,⟨(R u32 Z1503 32),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094,(R u32 Z1503 32)⟩⟩,⟨⟨Z284,(R u37 Z1876 37),Z3501,Z284⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3824,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3998 u107 107),(R u85 Z1157 85)⟩,⟨(R Z1547 u96 96),(R u57 Z3111 57),(R Z4117 u115 115),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1698 65) 101),Z3225,(R Z4150 u115 115)⟩,⟨(R u76 Z488 76),(R u37 Z1960 37),Z3613,(R u76 Z488 76)⟩,⟨(R u91 Z970 91),(R Z2353 u48 48),(R Z3940 u79 79),(R u91 Z970 91)⟩,⟨(R Z1256 u27 27),Z2764,Z4026,(R Z1256 u27 27)⟩⟩,⟨⟨(R u65 Z64 65),Z1761,Z3327,(R u65 Z64 65)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z2033 u48 48),Z3666,(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u21 Z1044 21),Z2401,(R Z3962 u79 79),(R u21 Z1044 21)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2815,Z4046,(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z160,Z1831,Z3430,Z160⟩,⟨(R u16 Z734 16),Z2135,Z3757,(R u16 Z734 16)⟩,⟨(R u21 Z1083 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3982,(R u21 Z1083 21)⟩,⟨(R u32 Z1511 32),Z2906,(R Z4102 u127 127),(R u32 Z1511 32)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1890 101),Z3517,(R u1 Z408 1)⟩,⟨Z897,(R u37 Z2284 37),Z3866,Z897⟩,⟨Z1188,Z2685,(R Z4004 u115 115),Z1188⟩,⟨(R u32 Z1561 32),(R u57 Z3124 57),Z4122,(R u32 Z1561 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1726,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4155⟩,⟨(R u76 Z497 76),(R u37 Z1971 37),Z3637,(R u76 Z497 76)⟩,⟨Z995,(R u112 Z2366 112),Z3944,Z995⟩,⟨Z1296,Z2768,Z4030,Z1296⟩⟩,⟨⟨Z88,Z1773,Z3353,Z88⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u112 Z2051 112),Z3690,(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u21 Z1053 21),(R u112 (R (R Z2483 u80 80) u108 108) 112),(R Z3968 u79 79),(R u21 Z1053 21)⟩,⟨(R u76 Z1434 76),Z2829,Z4080,(R u76 Z1434 76)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3488,(R u76 Z175 76)⟩,⟨(R u32 (R u16 Z791 16) 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3774,(R u32 (R u16 Z791 16) 32)⟩,⟨(R u85 Z1107 85),Z2583,Z3990,(R u85 Z1107 85)⟩,⟨(R u32 Z1516 32),(R u57 Z2923 57),(R Z4107 u115 115),(R u32 Z1516 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 (R Z1904 u69 69) 101),Z3524,(R u1 Z420 1)⟩,⟨Z903,(R Z2299 u173 173),Z3896,Z903⟩,⟨(R u32 Z1197 32),(R (R Z2694 u115 115) u124 124),Z4009,(R u32 Z1197 32)⟩,⟨Z1573,Z3168,(R Z4127 u107 107),Z1573⟩⟩⟩,⟨⟨⟨Z35,Z1732,Z3317,(R Z4161 u127 127)⟩,⟨(R u76 Z501 76),(R u101 Z1985 101),Z3644,(R u76 Z501 76)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2372,(R Z3951 u107 107),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2777,Z4037,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z102 1),Z1785,Z3417,(R u1 Z102 1)⟩,⟨(R u16 Z687 16),Z2056,Z3745,(R u16 Z687 16)⟩,⟨(R u85 Z1064 85),(R u112 (R (R Z2487 u80 80) u108 108) 112),(R Z3973 u79 79),(R u85 Z1064 85)⟩,⟨(R u21 Z1462 21),Z2862,Z4088,(R u21 Z1462 21)⟩⟩,⟨⟨(R u76 Z182 76),(R Z1869 u108 108),Z3495,(R u76 Z182 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2169 u108 108) u122 122),Z3816,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),(R (R Z2592 u113 113) u122 122),Z3994,(R u21 Z1140 21)⟩,⟨Z1525,(R u57 Z2927 57),Z4112,Z1525⟩⟩,⟨⟨Z466,(R u37 Z1908 37),Z3559,Z466⟩,⟨Z924,Z2336,Z3901,Z924⟩,⟨Z1205,Z2700,(R Z4015 u127 127),Z1205⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z4132 u107 107) u127 127),(R u32 (R u16 Z1614 16) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 (R u1 Z1677 1) 37),(R (R Z3206 u122 122) u125 125),(R Z4147 u127 127)⟩,⟨Z479,(R u37 Z1914 37),Z3610,Z479⟩,⟨Z946,Z2349,(R Z3911 u115 115),Z946⟩,⟨(R u57 Z1242 57),(R u101 (R u85 Z2736 85) 101),Z4022,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z44 1),Z1752,Z3323,(R u1 Z44 1)⟩,⟨(R u91 (R u76 Z541 76) 91),Z2017,Z3661,(R u91 (R u76 Z541 76) 91)⟩,⟨Z1036,Z2398,Z3957,Z1036⟩,⟨(R (R Z1338 u89 89) u122 122),Z2811,(R Z4043 u115 115),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z141,Z1819,Z3425,Z141⟩,⟨(R u16 Z730 16),(R u57 Z2076 57),Z3754,(R u16 Z730 16)⟩,⟨(R u21 Z1078 21),Z2548,(R Z3979 u79 79),(R u21 Z1078 21)⟩,⟨(R u32 Z1504 32),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096,(R u32 Z1504 32)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u37 Z1879 37),Z3503,(R (R Z350 u69 69) u79 79)⟩,⟨Z883,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3825,Z883⟩,⟨(R u85 Z1169 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4001,(R u85 Z1169 85)⟩,⟨Z1553,(R u57 Z3112 57),Z4118,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1712,Z3227,(R Z4152 u115 115)⟩,⟨(R u76 Z489 76),(R u37 Z1961 37),Z3632,(R u76 Z489 76)⟩,⟨Z989,(R u112 Z2356 112),Z3941,Z989⟩,⟨Z1288,Z2765,(R Z4027 u115 115),Z1288⟩⟩,⟨⟨(R u65 Z65 65),Z1765,Z3328,(R u65 Z65 65)⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z2035 u48 48),Z3668,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u21 Z1045 21),Z2402,(R Z3963 u79 79),(R u21 Z1045 21)⟩,⟨(R u91 Z1422 91),Z2823,Z4048,(R u91 Z1422 91)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3471,(R Z162 u12 12)⟩,⟨Z736,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3765,Z736⟩,⟨(R u21 Z1085 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3983,(R u21 Z1085 21)⟩,⟨(R u32 Z1512 32),Z2907,Z4103,(R u32 Z1512 32)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1891 101),Z3519,(R u1 Z411 1)⟩,⟨Z898,(R u37 Z2285 37),Z3868,Z898⟩,⟨(R u32 Z1191 32),Z2686,Z4005,(R u32 Z1191 32)⟩,⟨(R u32 Z1562 32),Z3129,(R Z4123 u127 127),(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1727,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4158⟩,⟨(R u76 Z498 76),(R u37 Z1972 37),Z3639,(R u76 Z498 76)⟩,⟨Z1001,(R u112 Z2367 112),Z3948,Z1001⟩,⟨Z1305,Z2770,Z4032,Z1305⟩⟩,⟨⟨(R u1 Z90 1),Z1774,Z3359,(R u1 Z90 1)⟩,⟨Z671,(R u112 Z2052 112),Z3694,Z671⟩,⟨(R u21 Z1057 21),(R u112 (R (R Z2484 u80 80) u108 108) 112),(R Z3969 u79 79),(R u21 Z1057 21)⟩,⟨(R u21 Z1449 21),Z2830,Z4082,(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1865 u108 108),Z3489,(R u76 Z176 76)⟩,⟨(R (R u16 (R Z799 u12 12) 16) u48 48),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3810,(R (R u16 (R Z799 u12 12) 16) u48 48)⟩,⟨(R u21 Z1130 21),(R (R Z2588 u113 113) u122 122),Z3991,(R u21 Z1130 21)⟩,⟨Z1517,(R u57 Z2924 57),Z4108,Z1517⟩⟩,⟨⟨(R u65 Z434 65),Z1905,Z3525,(R u65 Z434 65)⟩,⟨Z906,(R u101 Z2304 101),(R Z3897 u79 79),Z906⟩,⟨(R u32 Z1199 32),(R (R Z2695 u115 115) u124 124),Z4010,(R u32 Z1199 32)⟩,⟨(R Z1579 u27 27),Z3178,(R Z4128 u107 107),(R Z1579 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1734,Z3318,(R Z4164 u127 127)⟩,⟨Z512,(R u101 Z1986 101),Z3645,Z512⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2374,Z3953,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2778,Z4038,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z103 1),Z1788,Z3418,(R u1 Z103 1)⟩,⟨(R Z696 u142 142),(R u112 Z2057 112),Z3746,(R Z696 u142 142)⟩,⟨(R u85 Z1068 85),(R u57 Z2490 57),(R (R Z3974 u79 79) u115 115),(R u85 Z1068 85)⟩,⟨(R Z1470 u157 157),Z2863,(R Z4089 u115 115),(R Z1470 u157 157)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1870 u108 108),Z3496,(R u76 Z184 76)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2188,Z3817,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),Z2606,Z3995,(R u21 Z1142 21)⟩,⟨Z1533,(R u57 Z2928 57),(R Z4113 u127 127),Z1533⟩⟩,⟨⟨Z469,(R u37 Z1910 37),Z3560,Z469⟩,⟨Z932,Z2339,Z3906,Z932⟩,⟨Z1227,(R u37 (R u21 Z2710 21) 37),(R Z4016 u127 127),Z1227⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z3183 u58 58) u190 190),(R Z4141 u115 115),(R u32 (R u16 Z1620 16) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
