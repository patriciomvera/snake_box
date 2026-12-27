import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2752569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 125905692598437) (lf 811075) (lf 16980484269)) (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 876591) (lf 5436465223) (lf 16846119099)) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (lf 11879686289) (lf 2040023) (lf 3178773)) (node (node (lf 981886983818403986) (lf 16912449643) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358203) (lf 1585320401457250336) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3309947) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 8412670172895966150788) (lf 17114718383)) (node (node (lf 1216014783430647814) (lf 12214255651) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7315234853) (lf 1513262256791076940) (lf 1720444884831944766)) (node (node (lf 117110136283269) (lf 15301640259) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 1007707) (lf 3293467)) (node (lf 14966595739) (lf 8389107771) (lf 13134568226422340206628) (lf 3195211))) (node (node (node (lf 4764803079) (lf 9663963152) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 1712327) (lf 1153052362329948336)) (node (node (lf 97317584773261) (lf 2031779) (lf 97317584773261) (lf 97317584773261)) (lf 1433647) (lf 1712273) (lf 141304224751841)) (node (node (lf 100615582834835) (lf 14227955796) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 8389402653) (lf 3195179)) (node (lf 2214797329) (lf 139100905971869) (lf 13208364209916567371846) (lf 3490135))) (node (node (node (lf 22541666164743) (lf 10201096216) (lf 22541666164743) (lf 22541666164743)) (lf 97318121824421) (lf 1925339) (lf 137454121795762)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 5704818709) (lf 3514795)) (node (node (lf 10330320810210796666888) (lf 15772418144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107974313) (lf 140202833862875) (lf 3506485)) (node (lf 1466531) (lf 17114325179) (lf 909419) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 1859779) (lf 139104127393965)) (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 7449731143) (lf 8389500989)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 16711950549) (lf 3293463)) (node (node (lf 4093878285) (lf 16913465468) (lf 4093878285) (lf 4093878285)) (lf 94905178124558541550665754) (lf 6913040483) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 56630687883271) (lf 131407143362735)) (node (node (lf 11745239183) (lf 14227767331) (lf 11745239183) (lf 11745239183)) (lf 90673421238059478307602444) (lf 14027448465) (lf 1153061709118554334)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 1126021967331868826) (lf 3227941)) (node (lf 14966513807) (lf 8389107765) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 1712265) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 17046986878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243495) (lf 6107603027) (lf 3162371)) (node (node (lf 118209782161559) (lf 139652204838996) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 8389238813) (lf 3326251)) (node (lf 10805813401) (lf 1135011022429847708) (lf 127008828350631) (lf 3342685))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 101716168335497) (lf 663629) (lf 8523849851)) (node (node (lf 15944596496403) (lf 116560312827956) (lf 15944596496403) (lf 15944596496403)) (lf 26941189333009) (lf 1761367) (lf 3227913)) (node (node (lf 1261025489527668744) (lf 126459138850916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297257) (lf 17114603743) (lf 3424567)) (node (lf 55528357437477) (lf 17114325167) (lf 1958123) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 8412526040113757855906) (lf 11953868503918561476612) (lf 69826438291503)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 1532067) (lf 16040714439) (lf 1153060609606910140)) (node (node (lf 117110136283283) (lf 138550679928886) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 2040033) (lf 3424537)) (node (lf 6936696433977169445004) (lf 12819325083) (lf 1876069) (lf 3342661))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 15503843527) (lf 17248936113)) (node (node (lf 13892968591) (lf 15033172003) (lf 13892968591) (lf 13892968591)) (lf 15906250925) (lf 15101206733) (lf 1148555359906676926)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 103916265447589) (lf 8389353557) (lf 3326247)) (node (lf 999903581619568782) (lf 68723570810925) (lf 1062975421309026468) (lf 3391829))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 57727112241161) (lf 647235) (lf 679987)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122137102) (lf 6107586579) (lf 3252619)) (node (node (lf 14429642887) (lf 14362173526) (lf 14429642887) (lf 14429642887)) (lf 105015777091751) (lf 53332690034775) (lf 3211569)) (node (lf 123705863938193) (lf 4228309039) (lf 127008761233574) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 15771828248) (lf 92919001325703) (lf 92919001325703)) (lf 828759099802173604) (lf 7315496973) (lf 8523833403)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 3288702993) (lf 1540278906820018198) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 140202699579599) (lf 3391803)) (node (lf 55528894341157) (lf 175926021685296) (lf 68726792429645) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 13758931077) (lf 17114718439)) (node (node (lf 112711552966797) (lf 11274616867) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 8781650092566125265038) (lf 2089087)) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 1117015867253227672) (lf 3162395)) (node (lf 846763051944411276) (lf 9224227824150620029082) (lf 59930430971941) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 15503777927) (lf 17248690353)) (node (node (lf 82208726765350394861289480) (lf 1925155) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992653) (lf 123709085556881) (lf 17249067257)) (node (node (lf 10256632912558071889926) (lf 117661971955796) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 846777897163571348) (lf 8389402709) (lf 3457321)) (node (lf 2214830105) (lf 139100906021045) (lf 61029942616103) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331929636) (lf 1679555) (lf 2056371)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 14430134419) (lf 3326211)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 855785096552530070) (lf 69825498701903) (lf 3375413)) (node (lf 417827) (lf 69823216672815) (lf 197919140266024) (lf 3514795))) (node (node (node (lf 9731907717) (lf 10469269532) (lf 9731907717) (lf 9731907717)) (lf 828759099802157192) (lf 13758931085) (lf 16980599003)) (node (node (lf 29138736029701) (lf 138550545711156) (lf 29138736029701) (lf 29138736029701)) (lf 11879702697) (lf 1761493) (lf 3490065)) (node (node (lf 10537361555) (lf 138553901154406) (lf 10537361555) (lf 10537361555)) (lf 1116994424628740248) (lf 9371954918371161194702) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 175925887369248) (lf 16980484325) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 1614019) (lf 15906480301)) (node (node (lf 10268844169) (lf 10469531676) (lf 10268844169) (lf 10268844169)) (lf 876603) (lf 6376005711) (lf 9372081034554964132026)) (node (node (lf 46732801122309) (lf 117659958689846) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 1761433) (lf 3277077)) (node (node (lf 1286173) (lf 16913358972) (lf 1286173) (lf 1286173)) (lf 4094124059) (lf 17248821471) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3342715) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 1630279) (lf 16040714415)) (node (node (lf 9731956871) (lf 12215148598) (lf 9731956871) (lf 9731956871)) (lf 4094009357) (lf 1513254010252525584) (lf 1720444884026638398)) (node (node (lf 7822122132367603810436) (lf 15302418532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834789) (lf 14967070931) (lf 3326235)) (node (lf 14966595727) (lf 68723570860085) (lf 13134550210374361710628) (lf 3244363))) (node (node (node (lf 1543626759) (lf 10939924496) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 1630345) (lf 140753461969072)) (node (node (lf 6493974569610265067656) (lf 16912449571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719399) (lf 15101206673) (lf 17249050849)) (node (node (lf 10268893319) (lf 15772319828) (lf 10268893319) (lf 10268893319)) (lf 34638307680295) (lf 8389304397) (lf 3244331)) (node (lf 53328528744465) (lf 139100905906333) (lf 13208364209916567371814) (lf 3539287))) (node (node (node (lf 13745036271621) (lf 13087473688) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335525) (lf 1053962173398220994) (lf 17249018041)) (node (node (lf 14161240211) (lf 139649252048936) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 1531270608053633044) (lf 3547567)) (node (node (lf 1261025489527685140) (lf 16644833376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107974297) (lf 15101321435) (lf 3522869)) (node (lf 1859747) (lf 12819292335) (lf 876643) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 1613893) (lf 9298226494919463764140)) (node (node (lf 9887797112474236461060) (lf 123155772080156) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1925293) (lf 7449862223) (lf 1711436586065690684)) (node (node (lf 99516071190675) (lf 12214689846) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 2040021) (lf 3326231)) (node (node (lf 85835946946058649289785356) (lf 17047683198) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819341499) (lf 106993846205060452603936802) (lf 3227973))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (lf 88858040197222780681601030) (lf 12027664488512300269574) (lf 9372022478413690945710)) (node (node (lf 13892722831) (lf 14228414548) (lf 13892722831) (lf 13892722831)) (lf 11879686309) (lf 15101206735) (lf 1153061709118554302)) (node (node (lf 30238247673875) (lf 1925315) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136125460) (lf 6510305365) (lf 3309861)) (node (lf 855771900466610318) (lf 4094009373) (lf 129757741859012) (lf 3178833))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (lf 26940786663461) (lf 114362498449544) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 5704933395) (lf 3187075)) (node (node (lf 12282159251) (lf 123159664394326) (lf 12282159251) (lf 12282159251)) (lf 1396149973036613654) (lf 12839492374438240419868) (lf 3457325)) (node (lf 10805813393) (lf 1564735) (lf 131407143297191) (lf 3211615))) (node (node (node (lf 9740061023700435124228) (lf 125354526933016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716705222821) (lf 630853) (lf 8389615707)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 3288719377) (lf 52232641372183) (lf 3326217)) (node (node (lf 10268893333) (lf 15301697636) (lf 10268893333) (lf 10268893333)) (lf 136901614297241) (lf 140202699612375) (lf 3473719)) (node (lf 29139809902597) (lf 1144019321196298414) (lf 1925347) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 69826438094895)) (node (node (lf 95118293082253) (lf 16644276252) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 13893165199) (lf 140754468946108)) (node (node (lf 86321931657349) (lf 139650191573046) (lf 86321931657349) (lf 86321931657349)) (lf 92484965266054652776169490) (lf 1843353) (lf 3473689)) (node (lf 720662262378037388) (lf 16845889723) (lf 59930162520101) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 13893165191) (lf 17248919761)) (node (node (lf 927837190414786694) (lf 15033720928) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992677) (lf 1712333) (lf 141304359002361)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 101716973625493) (lf 6107602973) (lf 3375401)) (node (lf 999903581619536014) (lf 68723570810909) (lf 129757741613220) (lf 3473749))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (lf 26940786647049) (lf 745551) (lf 1666398938913718322)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 14698586323) (lf 3260675)) (node (node (lf 14429905047) (lf 15772336214) (lf 14429905047) (lf 14429905047)) (lf 101717107859607) (lf 69825498701915) (lf 3309873)) (node (lf 1335331) (lf 8523341879) (lf 130857387475110) (lf 3408225))) (node (node (node (lf 10268778631) (lf 16644243480) (lf 10268778631) (lf 10268778631)) (lf 792726454291169416) (lf 14027432133) (lf 8255135803)) (node (node (lf 15944596496389) (lf 12080472116) (lf 15944596496389) (lf 15944596496389)) (lf 3288670225) (lf 1540282755446259734) (lf 3326223)) (node (node (lf 1270064574820999186) (lf 139653278580836) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136901614182553) (lf 14967038159) (lf 3277117)) (node (lf 55528357404677) (lf 175926021685280) (lf 68726792429613) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 15369674949) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 11275624488) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315267629) (lf 1712209) (lf 69827243532351)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 1794139) (lf 3195163)) (node (lf 846764701413179532) (lf 1548349) (lf 57731139018789) (lf 3293511))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 127008023109831) (lf 140753462198480)) (node (node (lf 82209907429036952849072140) (lf 1335403) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 14027432081) (lf 141304358969569)) (node (node (lf 10256777027746147745798) (lf 123159530176596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 828761849185206420) (lf 6510256157) (lf 3506473)) (node (lf 53328528777241) (lf 139100906021021) (lf 57731273252903) (lf 3408215))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 1695939) (lf 1859795)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 14698569875) (lf 3350935)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 828762948696850582) (lf 69825364451415) (lf 3391797)) (node (lf 811043) (lf 11732696719070832541742) (lf 197919140249640) (lf 3539297))) (node (node (node (lf 92919001325701) (lf 10940022812) (lf 92919001325701) (lf 92919001325701)) (lf 385069) (lf 15906480269) (lf 16980598971)) (node (node (lf 46730922074117) (lf 139650057355316) (lf 46730922074117) (lf 46730922074117)) (lf 11879702673) (lf 16711868629) (lf 3358995)) (node (node (lf 12550643867) (lf 139653412798566) (lf 12550643867) (lf 12550643867)) (lf 1116994424628641944) (lf 1843297) (lf 3375425)) (node (lf 88255274414894044026257412) (lf 565315) (lf 15906676941) (lf 3309929))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (lf 125906229469349) (lf 1630403) (lf 139104127590605)) (node (node (lf 11342585993) (lf 13087506460) (lf 11342585993) (lf 11342585993)) (lf 10994736881380318609442) (lf 7449747535) (lf 2072701)) (node (node (lf 83417800140907063963435012) (lf 123157516910646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 797232803100295312) (lf 16711868569) (lf 3211543)) (node (node (lf 2214830101) (lf 17046683755) (lf 2214830101) (lf 2214830101)) (lf 8254890043) (lf 1153045214564843680) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 30239724199943) (lf 56630687948871) (lf 140203773452495)) (node (node (lf 96216999387271) (lf 1335363) (lf 96216999387271) (lf 96216999387271)) (lf 7315365933) (lf 15101206735) (lf 14093884496544365527102)) (node (node (lf 7822230220957885309074) (lf 15435874371) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 29140480991253) (lf 16846151899) (lf 3391773)) (node (lf 10403111055) (lf 4094074925) (lf 13134568224772871192612) (lf 3260747))) (node (node (node (lf 2617434119) (lf 13087408144) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 1712325) (lf 140753327751344)) (node (node (lf 7674566190327676371080) (lf 16912769148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 1728595) (lf 17249018081)) (node (node (lf 12282175639) (lf 16644735060) (lf 12282175639) (lf 12282175639)) (lf 1396149973036711974) (lf 5704884253) (lf 3260715)) (node (lf 6509830169) (lf 851282596235411612) (lf 13208337187768711561254) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 116558433779736) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 1679437) (lf 17181909176)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 14295802005) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 138553498501216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297269) (lf 140202833862863) (lf 3359031)) (node (lf 1351717) (lf 140200551833775) (lf 1007723) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 55531042086981) (lf 1957999)) (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 14027448519) (lf 141304224768189)) (node (node (lf 99516339626131) (lf 15772074038) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 1745049) (lf 3375385)) (node (node (lf 103914386186381) (lf 139654889193596) (lf 103914386186381) (lf 103914386186381)) (lf 12685107355) (lf 15504023779) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 12027736546106338197510) (lf 17248936173)) (node (node (lf 11745222791) (lf 14362001443) (lf 11745222791) (lf 11745222791)) (lf 12685025453) (lf 123709085573265) (lf 1153061709118423230)) (node (node (lf 47830433718291) (lf 2031683) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 8389402715) (lf 3211559)) (node (lf 999887088542466190) (lf 8389107757) (lf 129757741858980) (lf 3211601))) (node (node (node (lf 11208302727) (lf 15771762704) (lf 11208302727) (lf 11208302727)) (lf 22542605918217) (lf 647245) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 6107619411) (lf 3195139)) (node (node (lf 14429642899) (lf 125358687682646) (lf 14429642899) (lf 14429642899)) (lf 11437260579116744491030) (lf 12839492371139302883356) (lf 3359023)) (node (lf 15100813469) (lf 4228341815) (lf 130857387704518) (lf 3277151))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 101716705222793) (lf 7315497029) (lf 8389615675)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 1540282755446358086) (lf 3178765)) (node (node (lf 12416393367) (lf 15772450916) (lf 12416393367) (lf 12416393367)) (lf 101716973658265) (lf 14967070935) (lf 3506487)) (node (lf 55528894308389) (lf 4228358177) (lf 2056427) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 8412526037914533249156) (lf 14295867589) (lf 13503516619794991923246)) (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 16040845519) (lf 139105000063164)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 16711950489) (lf 3490073)) (node (lf 846764701413228692) (lf 12550824091) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 15503909063) (lf 17248919729)) (node (node (lf 44532435656713) (lf 15302156388) (lf 44532435656713) (lf 44532435656713)) (lf 11611185293) (lf 14027432081) (lf 17249067261)) (node (node (lf 47832446984211) (lf 17046683715) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 8389353501) (lf 3408169)) (node (lf 999903581216882830) (lf 95509714816837451367415836) (lf 1892455) (lf 3490133))) (node (node (node (lf 13355901063) (lf 85772107743256) (lf 13355901063) (lf 13355901063)) (lf 57727649128457) (lf 12175328519692063703106) (lf 2056419)) (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 14295916691) (lf 3293443)) (node (node (lf 118209782145159) (lf 16644751446) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 53332690001999) (lf 3326257)) (node (lf 303139) (lf 8523341871) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 11342520455) (lf 138548666662936) (lf 11342520455) (lf 11342520455)) (lf 828755251310133384) (lf 15906513101) (lf 114248139091603012690067514)) (node (node (lf 29139004497941) (lf 15772057652) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 14967038151) (lf 3440913)) (node (node (lf 1270064576834273307) (lf 15772467302) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 833265998702641304) (lf 17114587351) (lf 3211583)) (node (lf 55528894275589) (lf 1441185969645944864) (lf 13429720636300764741676) (lf 3178857)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 14295801989) (lf 16040911023)) (node (node (lf 918828892453707908) (lf 12080021539) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009381) (lf 53331750412305) (lf 1720444884832075870)) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 778331) (lf 3244315)) (node (lf 10805797007) (lf 4094124085) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 8486466157489704943750) (lf 140753462198448)) (node (node (lf 82209907429036952849072136) (lf 1925283) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 1843409) (lf 17249067233)) (node (node (lf 10256777044238822162438) (lf 125358553464916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 846776247694688404) (lf 8389402701) (lf 3522857)) (node (lf 2214830097) (lf 103915996946589) (lf 56631493189671) (lf 3424599))) (node (node (node (lf 13745036271623) (lf 98966247473176) (lf 13745036271623) (lf 13745036271623)) (lf 10920940892388331929608) (lf 1794255) (lf 1859763)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 8043744303020015894674) (lf 3416479)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 69825364418639) (lf 3424565)) (node (lf 1351843) (lf 12819325111) (lf 1925227) (lf 3309923))) (node (node (node (lf 10268778629) (lf 92369446043676) (lf 10268778629) (lf 10268778629)) (lf 483373) (lf 1062963875027648652) (lf 17114816731)) (node (node (lf 46732801155093) (lf 12214362166) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 14430150809) (lf 3391763)) (node (node (lf 14698127515) (lf 2031723) (lf 14698127515) (lf 14698127515)) (lf 1116994424494424216) (lf 6510338129) (lf 3408193)) (node (lf 99517413531813) (lf 581699) (lf 15906676909) (lf 3342697))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 1728707) (lf 139104127590573)) (node (node (lf 11342651529) (lf 116558702215196) (lf 11342651529) (lf 11342651529)) (lf 1433773) (lf 6375989319) (lf 8389615725)) (node (node (lf 83418980840616371454885892) (lf 125356540198966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466419) (lf 1843413) (lf 3277079)) (node (node (lf 4093878293) (lf 17047576702) (lf 4093878293) (lf 4093878293)) (lf 8254906427) (lf 1859683) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 47834057990151) (lf 140203773452463)) (node (node (lf 113809185431687) (lf 1597603) (lf 113809185431687) (lf 113809185431687)) (lf 7315234829) (lf 1712335) (lf 141304358887615)) (node (node (lf 7822230220957885309060) (lf 15436636262) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33538661720085) (lf 14698569883) (lf 3178789)) (node (lf 12819062927) (lf 4094074909) (lf 13134568226422339960868) (lf 3293515))) (node (node (node (lf 4764917767) (lf 116557896908816) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 1613961) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 17046683683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 5839167571) (lf 1157564759124410592)) (node (node (lf 100615582834823) (lf 138552693194836) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036711958) (lf 8389304349) (lf 3309867)) (node (lf 6509830161) (lf 1135011022429913260) (lf 13208364209916567142438) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 5436448837) (lf 2056315)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 117112082825364) (lf 3178761)) (node (node (lf 1261025489527685128) (lf 139653010145376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107875993) (lf 15101321423) (lf 3408183)) (node (lf 29140078370853) (lf 17114325175) (lf 1941739) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 55531042021381) (lf 69826438291535)) (node (node (lf 9887797121271134789636) (lf 126454307012636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925295) (lf 16040730831) (lf 140754468946156)) (node (node (lf 117108525670547) (lf 16644489270) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 16711852185) (lf 3408153)) (node (lf 88521223348365) (lf 16845873339) (lf 8634112179769926238370) (lf 3293509))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 14430101703) (lf 16040960209)) (node (node (lf 13892706439) (lf 14362632278) (lf 13892706439) (lf 13892706439)) (lf 11879686285) (lf 14027448465) (lf 1153061708313116862)) (node (node (lf 30238247673863) (lf 2031811) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136010772) (lf 6510305309) (lf 3309863)) (node (lf 999903581619568790) (lf 8389107741) (lf 125909249589412) (lf 3375445))) (node (node (node (lf 11208351879) (lf 16644177936) (lf 11208351879) (lf 11208351879)) (lf 26940786663433) (lf 745549) (lf 811059)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 5839151123) (lf 3227907)) (node (node (lf 12282159239) (lf 126458199326806) (lf 12282159239) (lf 12282159239)) (lf 101717107957927) (lf 1826911) (lf 3178801)) (node (lf 15100813457) (lf 8523341883) (lf 130857387704486) (lf 3318163))) (node (node (node (lf 9731907719) (lf 10201423896) (lf 9731907719) (lf 9731907719)) (lf 6789194545579406164104) (lf 893005) (lf 8523833435)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 26941055115281) (lf 1540282755446358038) (lf 3293453)) (node (node (lf 12416393365) (lf 16644866148) (lf 12416393365) (lf 12416393365)) (lf 136901614280873) (lf 17114587355) (lf 3522871)) (node (lf 55528088969221) (lf 1441185969645944864) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 8412526040113556504708) (lf 15369609413) (lf 13503584176538449985582)) (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 3288703013) (lf 16040714383) (lf 140754468831420)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 2039961) (lf 3522841)) (node (lf 846764701413228684) (lf 16845856923) (lf 59930430971973) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (lf 100616656707719) (lf 14430036103) (lf 15906513073)) (node (node (lf 44533509398537) (lf 15436374118) (lf 44533509398537) (lf 44533509398537)) (lf 15906218149) (lf 15101206733) (lf 141304359002337)) (node (node (lf 47832446984199) (lf 17047249022) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163571364) (lf 6510256205) (lf 3424553)) (node (lf 1318945) (lf 103916399665309) (lf 61029942616135) (lf 3539285))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 1695949) (lf 2056403)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14698602707) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855785096552530086) (lf 69825498701911) (lf 3277107)) (node (lf 319523) (lf 69823216705591) (lf 197919140266084) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 828759099802173576) (lf 15906480325) (lf 17114833147)) (node (node (lf 46731190542357) (lf 16644472884) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 999917328870719638) (lf 3457297)) (node (node (lf 1270064576834265106) (lf 16644882534) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1116994424628740264) (lf 17114587343) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 175926021586976) (lf 13429788191944845393964) (lf 3211625)))) (node (node (node (node (lf 1409359877) (lf 3277179) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 15369543813) (lf 17114718415)) (node (node (lf 1216014781417381894) (lf 12080930868) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3020201997) (lf 53331750395921) (lf 1720444884832075838)) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 745555) (lf 3277083)) (node (lf 12819112091) (lf 4094124061) (lf 13134568226422340206660) (lf 3162443))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 1630405) (lf 130857723101360)) (node (node (lf 82209907429036952849055752) (lf 2031651) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488437388) (lf 15101206673) (lf 17249050873)) (node (node (lf 10268893331) (lf 126458065109076) (lf 10268893331) (lf 10268893331)) (lf 846777897163456660) (lf 6510190621) (lf 3162411)) (node (lf 6509830173) (lf 139100905971885) (lf 61029808136231) (lf 3473751))) (node (node (node (lf 22541129293831) (lf 100065759117336) (lf 22541129293831) (lf 22541129293831)) (lf 10920940892388331913224) (lf 1794243) (lf 1728691)) (node (node (lf 14161207443) (lf 16644374568) (lf 14161207443) (lf 14161207443)) (lf 12819226767) (lf 1744981) (lf 3449251)) (node (node (lf 18143619768329) (lf 15033262176) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 12913288357932669026382) (lf 3473717)) (node (lf 1368227) (lf 140200551866551) (lf 893035) (lf 3375461))) (node (node (node (lf 11342520453) (lf 98966515908636) (lf 11342520453) (lf 11342520453)) (lf 483375) (lf 1695823) (lf 17114816699)) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 1843415) (lf 3522835)) (node (node (lf 120407060603027) (lf 2031851) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 6510338081) (lf 3440961)) (node (lf 95119098552453) (lf 680003) (lf 16980484301) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13b233ac5e50ce9 0x1a524c7c4250aaa 0x20643ea49918736 0xef419f49938e22) (w 0xd62104c11b0412 0x80c19f4995862a 0x19a435049978236 0x266e26384ee9333)) (q (w 0x267615982b50321 0x1f824cfc6490d41 0x1ee427947e19052 0x59c4d0c70d0dca) (w 0x269607e832a9347 0x20cc3dc49a78612 0x26ae41987649353 0x58c1a389ad8e1a))) (q (q (w 0x26c607e89af8612 0x1a4d9c829104d 0x2ca4dac06100ca 0x19742e749b785c6) (w 0x26ee09981629373 0x118c04e80a7018d 0x29e4d4870c813b 0x192c1a349bd89de)) (q (w 0x20dc3b689bf8d42 0x1ef43e086df0dc2 0x270e32884ee9383 0x1a3a4e2c309068d) (w 0x20cc41849c78cee 0x6424e5c8251393 0xcaa4e6c179021a 0x19441d389cf81ea)))) (q (q (q (w 0x274e35989c693a3 0x275647b850b11d1 0x275e28b850d1289 0x21cc4ecc50b10c9) (w 0x258a4eec9d713b7 0x278628b89df8a26 0x278e439851110d1 0x20a439249e593c2)) (q (w 0x1ee441987ae8e4b 0x27a6414877c93cf 0x1bc44f5c81d0f41 0x1400080a108aa) (w 0x1bc633b8692800b 0x20c44f6c8330fa1 0x204432949ef8b02 0xdc446f48118dca))) (q (q (w 0xfa414949f186da 0x1d7640c875c93e7 0x27d628985031295 0x1efa4fbc43700b1) (w 0x1d624fcc7ef101e 0xf9c1ae49fb9356 0x27fe1f3835893fb 0x16aa500c8290f61)) (q (w 0x1ee2501c41b0bf2 0x1f643eb49ed93da 0x28164f4875a8faf 0x20e2503c6490d39) (w 0xdcc47b4a098dc2 0x1a42505c9f11196 0xf4c3504a0d8cee 0x2846419877a941f))))) (q (q (q (q (w 0x1c6a509c6b70de1 0x1c1409c471b903a 0x1c164d5877a8273 0xcba50ac1c90355) (w 0xfbc50bc77f0eba 0x286e0fe82929433 0xd1250ec51711ed 0xc241964a1f8eca)) (q (w 0x288e2fc86969443 0x1e9a36bc6d70e11 0xa1422a87470f9e 0x289618c83388e13) (w 0x10dc00d4a278222 0x28ae1cd86929453 0x1d2614286db0e91 0xd72516c99f09d9))) (q (q (w 0x193c2d14a2f846e 0x28ce1e086929463 0x1c2a51ac67b0525 0xaac149470b8db6) (w 0x28e6414875a946f 0x24be460892f0035 0x28ee1b38373121d 0x1d8251ec5ff0d2d)) (q (w 0x29063da8a3f8fb2 0xc24521c4e3065a 0x140c28b8954948b 0x1f8c40787b2948f) (w 0x292e2d184e31493 0xd72526c3c10671 0xf7c1494a4f8462 0x2946508883087bf)))) (q (q (q (w 0x1ed2529ca0507f1 0x1acc33247b58fb2 0x295e1b7866494ab 0x9d2514c4051451) (w 0x1a5a52cc1dd03be 0x20cc3f44a5b8bde 0x297e33786a094bb 0xa12530c65109c5)) (q (w 0x8ec13b47478e8e 0x2996248862a94c7 0x299e26d817f0a51 0x1912534c2ff04f1) (w 0x13ba535c60105fe 0xc545264a6d933e 0x29be1e9834a949b 0x20aa538c70507e5))) (q (q (w 0x20ae195875d8eba 0x1a2a539c5ad1279 0xd9442f49cb9396 0xdc44724a7590ba) (w 0xd1253aca7506d6 0x29c41a24a7787a6 0x27a44134a7987a6 0x1d6c414873493d3)) (q (w 0x1ae44a44a7b84b2 0x1cdc40c877e94fb 0x2a0620d85ae94ff 0x2012541c6810cc1) (w 0x201630a845513d6 0x1f0451649eb87aa 0x1db436f86e1106e 0xf4c2ab83450ed2)))))) (q (q (q (q (q (w 0x2a1640c87bc945b 0x283c543c4ed106e 0x155c516864b0ca2 0x2a2633b86a8945b) (w 0x1da641b88190ed1 0x1b3a545c6a1068a 0x1c3a18a8d902e 0x2a461df8292951f)) (q (w 0x2a4239bc8190e6d 0x2a343d14a918772 0xcea546c455000e 0xc241944a1b9436) (w 0x209e413868a9527 0xcea54ac8170f45 0x155c2764a97862a 0x287e3728a1e9533))) (q (q (w 0x16aa294c17d0a51 0xf4c1fb4a9b8c0a 0x2a7e1848344953b 0x2a861dd83c30525) (w 0xfaa551c1ed0b45 0xe460d981ad0722 0x39236cc6db0db1 0x18d413c46db8632)) (q (w 0xdbc10285ad154b 0xf741598292954f 0xc544ca833b0672 0x2aae086801a9553) (w 0x1f02556c31b0cc1 0x2ac63b68aaf8fb2 0x2ace37287b909d9 0x962512c10d1449)))) (q (q (q (w 0xc6c1494ab583da 0x2ae629c8874956f 0x2aee28588650d7e 0x2a7a55ec43510cd) (w 0x19e43304abf87a6 0xa4a291c5790a46 0x19e433d84630c12 0x182655086970d26)) (q (w 0x182411a823f06e9 0x2ae4190887103be 0x2aec20286650862 0x142c432853b10aa) (w 0x19945168a749583 0x2aec10c84231582 0x2b0e0f2832c9583 0x2af643b8ac11579))) (q (q (w 0x2192560c4410c85 0x2a7a562c50b0a72 0x13b43e086e10eda 0xdbc42e4ac78796) (w 0x217c12184c7158e 0xd442a782d910ce 0x199435486ab09ea 0x8640ef84230cee)) (q (w 0x2b1443a44f580ae 0x219455d8abd09ea 0xd2a27ac5cb0a16 0xea44d34abb8eda) (w 0x2b161d4832a957b 0x190a563c4c709d9 0x28141f94ac985a6 0x118a566c32b1597))))) (q (q (q (q (w 0x190c31e848d0c06 0xac431d448d880a 0x99c1214acf8c86 0x19945608ad185a6) (w 0x18ea569c05703be 0xa4c56082b10882 0x2b5635585ed0cfe 0x8fc56a83510cc9)) (q (w 0x2b4e2e581df15a6 0x24e256ac67f0525 0x27a43454ad78a16 0x2b6e1d483f915b3) (w 0x13cc56ecab10691 0x240256fc1330612 0x155c56f4ae18a16 0x108c5168ae095c7))) (q (q (w 0xb941fc4ae58432 0x209a574c64315cf 0x18ec3be85ef0dba 0x110456082e507f2) (w 0x7142e589d50752 0x2b5c3348ae506ca 0x2bae2858948904f 0x7b45394827904e)) (q (w 0x1b743ad832903ca 0x2b6c1fc85ef0efa 0x1b8c38b4a738752 0x13d421a88268e2f) (w 0xb94560482795a6 0x209e413866495db 0x1a577c0f710fd 0x209a578c6d10d9e)))) (q (q (q (w 0x11d430548278a72 0x6ba23ac63d0c86 0x19c0b34af382f6 0x2bde26b8a8295eb) (w 0x18fa57cc7491019 0x2bf624d8afb8bde 0x77c11f8ab706b1 0x2c0618a833695ff)) (q (w 0x1dba39ec6e30e79 0x8d4149476f8dc6 0x2c160bd81969607 0xa4a510c0fd1441) (w 0x1b8c3b14b0782f6 0x1d8e54782848dc7 0x2a5a547c20b1601 0x1d0c1424b0986ca))) (q (q (w 0x2c36323859e9617 0xa4a587c7a308a9 0x286a588c3bd076e 0x286e2f68659071e) (w 0x2c4e35c86bf1319 0xa4c121867b1559 0x190c56782d304ce 0x15bc2944b1583be)) (q (w 0x20a43874b178cfa 0x29841964b198eb6 0x1cd23adc75b0f62 0xcc19c4b1b8fc2) (w 0x2c7e1598338963b 0x2bba590c0fd0659 0x38418f4aef81fa 0xc7e1b28b0081c3))))))) (q (q (q (q (q (q (w 0xe62591c77f07ed 0xd944ca4b2582f6 0x2ca630385ac964f 0x29dc595c64b0d41) (w 0xd2c4d68166965b 0x2cc6500870e965f 0x1b240034b3389c6 0x5e40d74b358d96)) (q (w 0x2ce60e28166966f 0x13c43dc86e50e1a 0xf4c5894b3b8266 0x32a59ec9110cca) (w 0x3dc44a81cb0982 0xb6c169816310a2 0x238412181c500ce 0x1db41a58b3d06de))) (q (q (w 0x1f0437286e10e1a 0x244409984f10f72 0x15c10c81df0846 0x2aaa370c05b098e) (w 0x2c4418f83390066 0x2252555c31506ca 0x101411f8aab0a76 0x2cf64c1805703be)) (q (w 0x2cf448886e11675 0x255c26384f50846 0x26a43ac46e1886a 0x4cc51084f11677) (w 0x203c39c4b3d898e 0x95c59fc7130e73 0x2c4c3574b4182d2 0x13b454c854f131a)))) (q (q (q (w 0x2c125a1c5cb0846 0x18ec149860b08f6 0x16442608663159e 0x1b2436587890826) (w 0x225400388510396 0x184033812d0736 0xcbc29d85370046 0x1d643ad816902c6)) (q (w 0x1eec37286dd0e1a 0x23840e28b430f72 0x244411c823f06a2 0x172c0ef8423167a) (w 0x131c49888c31306 0x29c278475b81fa 0x2c1626381331376 0x72c3308525035d))) (q (q (w 0x6c44a84db02fe 0x10c420f83a708c6 0x19c129885107f2 0x1b74387877d02d2) (w 0x102c23b84e30f62 0x7b44b885af0b5a 0xd4c1a8834f11c2 0x71458289110472)) (q (w 0x15c0ef8423080a 0x3f426389830b92 0x1b8447c875b03ca 0x5fe27a843512ae) (w 0x12143e08a090d39 0x2c4c2c0864b1532 0x11540f685551642 0x1b443c487a30826))))) (q (q (q (q (w 0x1c36486cf0d96 0x138c0308065025a 0x1ebc3e8816902c6 0x3f4263870d0eb2) (w 0x94e2958537038a 0x2a644c683e71685 0x7145828911098e 0x94a36ec42301fa)) (q (w 0x238436e87b90dca 0x71458289110472 0x23e407e817f0cca 0x255c27a84230dc2) (w 0x24c44618981086a 0x94e56e84f082ff 0x1ac236ec12909e5 0x17b456a46e187ce))) (q (q (w 0x7540ec8b208eb7 0x28262b786b08f63 0x2aaa0bfc53902fd 0x1c42555c1df047e) (w 0x2cf63bf8ad59032 0x79412b4b4382c6 0x2d1e35f817e968b 0x2b425a4c6770d55)) (q (w 0x2d2e3218ad183be 0x19945a6c5cb00ae 0x2a625a7cb470882 0x3040d74b51898e) (w 0x136c00d81250072 0x2c5423182110a4e 0x179c2ff85f90c12 0x190c567863b060a)))) (q (q (q (w 0xd441a78b490a46 0x2d3c11c823f06ca 0x15c0ef84050252 0x110433285c90b96) (w 0x2d1c218843f0886 0x15ec26f843502fe 0x84629d88888183 0x254c0ef823f0c12)) (q (w 0x148c53789028a47 0x864211840516a2 0x2d3e1e5834a94df 0x25642918b491206) (w 0x131c27845238432 0x1ee40608a6f0a46 0x172c21184050eca 0x10d40bf8b470862))) (q (q (w 0x182429d88968183 0x8fc1a88b49130e 0x14ec440452383be 0x2d2416c86090ecb) (w 0x77c2918913121a 0x17b434745238cca 0x192c34e4a6f8bce 0x11540f684851642)) (q (w 0x20dc3c487a30826 0x1b3c36f86cb0da2 0x160429b852b0d92 0x1944da84e30f7a) (w 0x131c5a88557025a 0x21e4441889110fa 0x14ec577888910fe 0x1824577816302d2)))))) (q (q (q (q (q (w 0x8e411f836514de 0x108c2028523169a 0x110433285cb03be 0x10d40bf8b470862) (w 0x1d6438684f5038a 0x30437287d10f5e 0x15c1a08b4a8183 0x199406085cb0882)) (q (w 0x10d456b40c1968e 0x2522291c0c102ff 0x2d24291850b15ca 0x3042e582d9047e) (w 0x18541e78af88a47 0x1b2634e86a1059e 0xcb2365c5cb1581 0x1ee23d1c1691632))) (q (q (w 0xe9c54c83f91422 0x182458a8887098a 0x11044ea89431292 0x10140e284310a16) (w 0x30427a85c90846 0x90c1a88b4906ca 0x199402b81df0a46 0x148e36582e50b96)) (q (w 0x28b42a78a891291 0x142c4ea890115be 0x108c291823906de 0x30427a85cb0432) (w 0x5fe060817f0cca 0x28b4291c4351271 0x5fe35f817e8c13 0x13c2365c0a702cd)))) (q (q (q (w 0x2cf40b347bd8ca2 0x15044a34a1187f2 0x29be0bf80c10a16 0x108c35c86091291) (w 0x5fc4a388270432 0x29bc4438aab1202 0x30420280571286 0x2b8c53e46098a16)) (q (w 0x29f61d4868a94df 0x1c44555c0f902d1 0x1b3c36f8007136a 0x1d0c2c086d10faa) (w 0xbb43648285090a 0x1a741e783d514e6 0x245445485b51332 0x252433481c51282))) (q (q (w 0xb9457e46cf8d72 0x20941fc85810d16 0x1b3a368c77b0fa2 0x13cc32884cf0262) (w 0x1b943dc883109da 0xea433485570da2 0x234c35c8949038a 0x108c53789010472)) (q (w 0x13d42e485cb0432 0x251c413860911d2 0x304291817f0182 0x5fe0bc81948183) (w 0xfca060c50b0181 0x206c38c44f58efa 0x1c5451f832a8a47 0x27b42c045c982c6))))) (q (q (q (q (w 0xc04064460989e6 0x23542ab88e28d9f 0x135418e86608da3 0x43c0bc80e48dbf) (w 0x1c461f086b08dcb 0x30238cc64b0655 0x20cc39940c18a2e 0x1f5635f86428e87)) (q (w 0xca2413c17d0329 0xe5433048319596 0xe341e34397872e 0x1c4633f8710878f) (w 0x13c24dac2db0165 0xbcc1fc49ed8252 0x29be55884f0947f 0xacc1e4434d869a))) (q (q (w 0x2ac606f84dc94e7 0x283a565c14506b1 0x27ec1954ae38cd2 0xfdc382834a95cb) (w 0x2bf62b486a895f3 0x259a415c82b0d15 0x3045698b158a22 0x2d1e1b2866495a7)) (q (w 0x2b4c06086c512cd 0x3dc0dc8b049697 0x2d4e39e8258969b 0x2d2a5a1cb4307f1) (w 0x2b2a569cad30d72 0x193c2d04acb86d6 0x191c3524b4b865a 0x2ac433046a58b82)))) (q (q (q (w 0x17b423085eb1256 0x24ae05480ca88c3 0x1992558c819106d 0x16342e84b558d8a) (w 0xc5458e831e96af 0x1ee63a187b8963b 0xcda5acc5690d59 0xa2614483170426)) (q (w 0x2d6e02a805706b5 0x2c0406b8033125d 0x1c225aec3150672 0x17125afc60f0c22) (w 0x16342e74b618c9a 0x1f643f885c496c7 0x13c41a687c10c9e 0x2926524859e8f83))) (q (q (w 0x1fba558cab10fd9 0x1d0c3f447ef901e 0x1f8e40787e28e87 0xcec19c838b14e5) (w 0x29ce08a833e8fd3 0x17425b2c12906b1 0xd5a5b3c2190846 0x13142784b69847e)) (q (w 0x2d865b084f096d7 0x2db6016802f067d 0x28da5b7c5f90d21 0x19543554a3785aa) (w 0x2dce32e833696e3 0x190a5bac65d0675 0x1b640034b77897a 0x2de6120835a8db3)))))))) (q (q (q (q (q (q (q (w 0x32a5bdc0a90365 0xf941ef4b7d8146 0x2dfe106833a87bf 0xd6a5c0c2dd06ad) (w 0x2e0e18a899505b2 0xa4a5c2ca510d45 0x170a5c3c67b1706 0x2c7c19d4b898b12)) (q (w 0x1e163c38784963f 0xf8c1ae82db0365 0x2e3626180cc9717 0x2aa25c7c0310335) (w 0xbcc4274aa99706 0x2e4e05584989723 0x2e56026804f0185 0x2e5e00880090245))) (q (q (w 0x1a8a5ccc05306ad 0x20643f64b9b9562 0x17ec20b85aa8fdb 0x2e762c685cc9033) (w 0x1a7a4e5c9cb1331 0x18843ad4b9f8cd2 0x1e2a5d0c6af0d5a 0x2a562098455152a)) (q (w 0x2e8e18a814513fd 0x186438889f31741 0x16c632a85b093e7 0x1d6c14983e10d59) (w 0xc415a8212974b 0x26de24b89b6974f 0x2e9a4dac04f1369 0x17b43414ba783ba)))) (q (q (q (w 0x18ae2f4862a8d07 0x163a21ec4050879 0x101c26e458f8812 0x1086201842089bb) (w 0x91a121c1df0485 0x77c122424783be 0x182e2f3860a848b 0x83a109c1dd0425)) (q (w 0x77410a420f83ba 0x85e0ee8216842b 0x382532c5e914c9 0xd8c5d140e1872a) (w 0x28de0ee8a36872b 0x17d22fbc5df0bed 0x75c11545f58bbe 0x8be0eb822e8457))) (q (q (w 0xc4a116c1d70459 0xfec209431383b2 0x10ae1fe842a8827 0x7da216c3fd0859) (w 0x178430b41f783aa 0x10461fd84108c2f 0x162a30ac5e10c29 0x7540fc458b8bc6)) (q (w 0x7ee0ea81fa83f3 0x2c72531c07514c5 0xa2c2464b1d86ca 0xa261488288891b) (w 0x272148c5e116bd 0x1b54003409d802a 0x1b3636680068dab 0x352003c6d3000d))))) (q (q (q (q (w 0x1bf406a46d38df6 0x35637f80d48df7 0xa1237ec73f0509 0x1d1414246ff8e82) (w 0xaa63a582a8850b 0xc4a168c74d05a1 0x1dc41c443138eae 0x1cfe3cf84548713)) (q (w 0x11523a0c7a108a9 0x1e9c22a47458f4a 0x11563d484548e97 0x194a2c5c7dd0b15) (w 0x2054329474d9026 0x1d5e40f86748ca7 0x19d23b8c8230ce9 0x20cc36946759042))) (q (q (w 0xb4641982d08da7 0xe2237dc8290df5 0x20a43a643899052 0x1bde40786f68e9b) (w 0x1be2154c80f0551 0x1f6438a46f98fb2 0x3563c380d48e2b 0x1bf23c3c81b0f25)) (q (w 0x206c39f46fd9036 0x1b3640e86cc8e7f 0x1d0237fc81d0dfd 0x205c3744741903a) (w 0x1ca640b87288dd3 0x1e5a3c5c8170f15 0x205c3fc4793902e 0x1e36404878c8f2f)))) (q (q (q (w 0x1a3ccc8090f31 0x202414240079012 0x1d164048744850b 0x1c82377c7cf0ddd) (w 0x1f3c3c747218f9e 0x1e6e3e7879a8f1f 0x1d2a36ac7cf0da9 0x1de4379474b8f9e)) (q (w 0x1c8e3bc87228de7 0x1baa398c7790e61 0x1de43aa46eb8ef2 0x116e22d801a8eab) (w 0x6a203c4070035 0x101400d44038806 0x1026204801a880b 0x6a22cc4590035))) (q (q (w 0x234400d445f88be 0x1e7e491801a8ef3 0x6a3d0c9170035 0x24dc00d47a59266) (w 0x1ea648d801a8f4f 0x6a3e7c8ff0035 0x218c00d47d9924e 0x1fe648f801a8fbb)) (q (w 0x6a404c8450035 0x64231401b910a 0x203e45384628033 0x118a007c00f08c5) (w 0x22f44074015802a 0x163e0f1858e88c7 0x1022070c1e101c1 0x76c2c5440983c6)))))) (q (q (q (q (q (w 0x1de644d87788b17 0x1e823cfc8b50f3d 0x23143d247a19156 0x1e9e46487a68f4b) (w 0x1f3a3d4c8af0f51 0x22dc3ec47cf9146 0x1f7642c87dc8fb3 0x20223fcc8b30ff1)) (q (w 0x21ec00d48099086 0x203e57f835c8037 0x2d2a04ec0090139 0x7b42d3481383da) (w 0x7b45188328902b 0xc341858762902f 0xcbc19581eb1037 0x28e43f08816903b))) (q (q (w 0x5400c892e902f 0x24ba40fc97f001e 0x1742410c1470282 0x1dbc1a348238472) (w 0xf12419c83b1053 0x1a3c322867b05fe 0xce2421c5f90d2e 0x196433f8b1f0792)) (q (w 0x81418c833a908b 0x22161ef835890c7 0x177c14d846d0e11 0xcea453c5a10b46) (w 0x266a45ec3150406 0x8e42e748d19382 0xca248bc61911ff 0xcc19b491b94a6)))) (q (q (q (w 0xa261448317123f 0x2a32491c7890821 0xcaa493c4cb0992 0x24ce51c8a0114c2) (w 0x1a5c34982b11469 0x8741118762926f 0x28c633b86ac843b 0xa2618b82890671)) (q (w 0x297a529c12b15e1 0x4343d04a5f8aa6 0x34e069817294c3 0x2e2257fc0f302d1) (w 0x1c1c09e4b4b8442 0xc5c5924b5f800e 0xc6433c83989747 0x24bc40f829302f2))) (q (q (w 0x24c05180ab0152 0x3340658091012a 0x14a25d4c97f1182 0x135e33c856d09ae) (w 0x2ea425484b5103d 0x5340724ba980b6 0x4340bc831909b2 0x3b409786d881cb)) (q (w 0x2eae0b4816701f6 0x2eb609580ed02c5 0x2eac03280610db1 0xc441a34bab975a) (w 0x1d325d7c12b175b 0xa143b945958b2a 0x1c38143b5876a 0x2ec615582128ee7))))) (q (q (q (q (w 0x207a5d9c2210b89 0x1b522b6c5730ada 0x192c1a24bb581d2 0x2ee610f8348976f) (w 0x261c00780150f4d 0x24403c80cc9777 0x2df60378b7c977b 0x2efe05180930185)) (q (w 0x26fa529c12f14a5 0x1f443b789bf9392 0x1a2c4c04bc18fb6 0x24ba5e1c5df0bca) (w 0x24ba5becbbd16fa 0x25120a6c14d02a2 0x2f1629c815189f2 0x2f1e16282c70d3d))) (q (q (w 0xcfc19e831506f5 0x1cfc3ff85f69793 0x2f3614d8bcb8bbe 0xb141618bb7178d) (w 0x128c39f87aa976f 0x2f4614d85f6979f 0x9c20886d90f21 0x1ad45444bd387f6)) (q (w 0x2f5e1f38a3097ab 0x11525ecc5e30b41 0xb0c1a547558eaa 0x186431f4bdb858a) (w 0x1dce3b9810697bb 0x2e225efc0470b89 0x5a25f0c2c70586 0x17025f1c06501f6)))) (q (q (q (w 0x2f9e2438be58916 0x10425efc04517bd 0x113c251446788ce 0x11bc2d3444f88a6) (w 0x3a42a644a388d6 0x1d1457887c701da 0x19643494be9961e 0x11bc5e64beb867a)) (q (w 0x17942f0869c979b 0xf3c33886a097db 0x2fc6237859e97df 0x18645f9c4350b99) (w 0x2fde2f7868e97eb 0x15642c084850d39 0x2f662ef8bd897f3 0x20425fdc3cf07e5))) (q (q (w 0x1a2a5fec6870b26 0x3443b94b0d961a 0x300601b840297ff 0x3c00c80150f3d) (w 0x19dc35a86928f3f 0x301638a81629807 0x301e0b48b3f04bd 0x1082604c6190ba5)) (q (w 0x2fe2605c44b08f2 0xf2c35046478c8e 0x30060ee8c00981b 0x169a607c15306bd) (w 0x19c434f4c1183ca 0x305630f8a889827 0x305e1df86011419 0x32260cc2890525))))))) (q (q (q (q (q (q (w 0x126260dc0ab095e 0x2ac257861b0876 0x64202443b8ae6 0x1d2c40085f4983b) (w 0x30864068614983f 0x173a611c67b1649 0x18845484c258c32 0x2fee1d08bfa984f)) (q (w 0x30a617382ed0e8d 0x30ae30e823f0b9d 0x2224616c3c11805 0x30be29c853b12ae) (w 0x1ea2618c6b5182d 0x254c00c800f002a 0x30d60e5884e9867 0x1a8261bc78517f5))) (q (q (w 0x255261cc77b1392 0x72c5be4c3b978a 0x130461fc0e5187b 0x3106179884f05ca) (w 0x2c1a3bbc77707b5 0x72c5be81af0602 0x224a583c97f1182 0x19543584c439882)) (q (w 0x2d2461386f0988b 0x230435a8c1707be 0x311e4c48c2792fe 0xe7c61ccc3907e5) (w 0x2fbe5f787089893 0x1a3a60cca911831 0x15c440f8c4b8bfe 0x30643108a890ad6)))) (q (q (q (w 0x230433b86b5182e 0xfca60bc98912fe 0x305a60ccad50efe 0xa4a60bcc4706f6) (w 0xc0417d8b0707ba 0x230426081cb16fa 0x140474b0792fe 0x2fc05e83d50546)) (q (w 0x1dfc37a83f707f2 0xcf40228b44800b 0x5a45f180e717d2 0x23e56a873702ce) (w 0x213c03382f3000a 0x1bb41e080e5160e 0x14dc29d873f1126 0x24b44be88bf0afa))) (q (q (w 0x154c2ac854f062a 0x262427c894502a6 0x54c0728b06800b 0x1bd659e8168817b) (w 0x16487800512a9 0x224c39bc2e5187d 0x28d651a8694960f 0x2ea42ff8b4585f6)) (q (w 0x135c0e582950ada 0xf3c1ea83b5017a 0x2c1c1fb83f90796 0x230419087db0f0a) (w 0x13044bf897d117e 0x224c1e08067109e 0x1cdc4274b079312 0x2e141fb473780ce))))) (q (q (q (q (w 0x17fc1808b4496fb 0x135c0e5856d1752 0x25fc46083cb017a 0x2f61e08067109e) (w 0x1604242873716f9 0x19c42784c1160e 0x251429d8893017a 0x2fba39bc98909f2)) (q (w 0x27241fb82e705da 0x16043ed87d10f0a 0x224c05e8737179e 0x22fc29585370a76) (w 0x25144c4892d12fa 0x262c002806709f2 0x30ec0ac8249182e 0x2f8a05ec955121e))) (q (q (w 0x7a412b47378e2e 0x4a41af83b50432 0x59c1e583cf07aa 0x1c5c39e83f707f2) (w 0x19ec34a4b078f0a 0x24dc31a8a34968b 0x213c61f830105f6 0x1f6c2c0849b093a)) (q (w 0x224c1e08c43160e 0x22fc46083210a76 0xc544c4897f12fa 0x2fba49bc4f9128a) (w 0xb9c1768bcf13de 0x10c05c4a3585e6 0x2f8c1fc8be90546 0x1c543c0816702d2)))) (q (q (q (w 0x95c39d87390df2 0xd7c3a4821903d2 0x11541e583cf07aa 0x23c3bf83f702a6) (w 0x2c1c3ed8581179e 0x14ec44983c1146a 0x22fc190852b0a6e 0xc544c4892d12fa)) (q (w 0x13e44a280bd126e 0x262c4b7890f000a 0x9244aa8c3b182e 0x31041fb400582b2) (w 0x224c5d58ad50efe 0x22fc29b853b08aa 0x13e44a2892d12fa 0x10e1e985590aa6))) (q (q (w 0x13e44a2853b1885 0x16042428454811f 0x1e0c56a87d71756 0x23c1fb8b7d0efe) (w 0x24b44be88bf0a6e 0xf4c27c89450a56 0x305c4c580050086 0x56412489551876)) (q (w 0x10e5cd8b4a800b 0x1dec047c9ab137d 0x1d0c12e40b987ee 0x168c58d825a817b) (w 0x1712151c5890442 0x16242ea8b4b0912 0x183434e46f98442 0x173416e8292926f)))))) (q (q (q (q (q (w 0x180432a867b0ba2 0x207a4dfc6970d26 0x207a51ac4a70966 0x7140024b07947a) (w 0x2e1633d8690800b 0x59a5cdc61d0ba5 0x1bd41fb4ba99832 0x2a443008690982f)) (q (w 0x546004c3f8526 0x310e32a85ce9883 0x311e35c86190d52 0x313635486550b99) (w 0x1ae462386190182 0x313e3b787f2988f 0x2c44628c3e91741 0x2b641f94c53877a))) (q (q (w 0x15642a9874a98ab 0x26b64d6834a8aa7 0x315e30d84310ba5 0x1cca62cca0109c5) (w 0x2c6c2d14a1f943e 0x261c00c8bba9637 0x26ac4e48b2c9777 0x316e41d86a2965b)) (q (w 0x28f262ec60d0d45 0x171262fc6bf0782 0x17542c48221017a 0x31860a989fe817b) (w 0x3182631c6b31419 0x2cfc0b34c61862a 0x77419b4b3f84ba 0x196419d4c6583c2)))) (q (q (q (w 0x5a44c9858098cf 0x13dc32d85d098d3 0x31b629c891098d7 0x31be08f81210035) (w 0x307621784371839 0xd1a638c2fb0191 0x1012639c77b1356 0x27a41fc4c758222)) (q (w 0x31be0888c6e93d3 0x90a047c3d3011d 0x31de2e885cd05ba 0x163a591cad51645) (w 0xf4c05c458f8bd6 0x31e64d5834a8173 0x220248fc91f0671 0x1263dc53b1466))) (q (q (w 0x19a434e4c7d8a02 0xa4c1f086aa98ff 0x320618082fb0eb6 0x3224e3c5ff138d) (w 0x1aaa641c2fb0152 0x2da2642c62107d2 0x2c4419c4c8787c6 0x14e449c4c89823e)) (q (w 0x255c646c50b1917 0x2d1a647cc7d000a 0x240c6478c918d7e 0x190a649c00518fa) (w 0xb945914c819902 0x188c22a87d51756 0x30cc149847f094e 0x1a5c33d86790c02))))) (q (q (q (q (w 0xf4c62f83c11466 0x14dc29589591112 0x142c49c8c2f0a76 0x246445688af12a6) (w 0x1435f81c512a2 0x166478c9318fa 0xd125d5cbe70b01 0x17025f3c3d1044e)) (q (w 0x2eac617c4850902 0x32c01580c89757 0x32617883f88057 0x173263ec23106ad) (w 0x2b4c2e74c8f8c32 0x325634c85cd1927 0x1372341c3930d05 0x45419c4c9781be))) (q (q (w 0x6b416f80b29933 0x1d3441a40b3835e 0x32762fc868e9937 0x13ba64fc5fb0c89) (w 0x172c1224ca18c92 0x16ba651c05705ba 0x1e242094ca596ea 0x24c0664ca7966a)) (q (w 0x32ae26984e69953 0x32b62fe820b0b59 0x32be2e680c10b9d 0x1992658c58d0b59) (w 0x16342d54cb38d72 0x2a416980c2996b 0x2e061708b80996f 0x2c9a65cc24116ad)))) (q (q (q (w 0x19925ccc3151732 0x14c1224cbb8d7e 0x32fe10c835c997b 0x1702660c58d195d) (w 0x1712661c4f313f2 0xb4c12249f993f2 0x331e25e8644998b 0x138a558cab10d3d)) (q (w 0xef45474a499492 0x332608d8b7e951f 0x1982665c13309e1 0xc241954ccd8b1a) (w 0x30166028760999f 0x3002668c71702c5 0x334e19f83390632 0x139a66ac1c502c5))) (q (q (w 0xf4c4e04cd399a6 0xff46654cd78aae 0x18843574cd987fe 0x1abc17181b299b7) (w 0x3376261858485c7 0x10c42e64cdf8d86 0x1aa2671c62519c3 0x15943574ce58c32)) (q (w 0x4041954ce78c3e 0x33ae15b820e99d3 0x2ece20083fd1765 0x1aba676c5a909cd) (w 0x1f0a677c61f0aee 0x2d4c3f34cf19052 0x33ce33b8c8496a7 0x2c1267ac6e30fcd))))))))) (q (q (q (q (q (q (q (q (w 0x3dc5824cf781fa 0x20443ac832a99f3 0x33f63598a3099f7 0x239c1e08b4d1105) (w 0x33643e186e3134e 0xfca441c39b07fa 0x33fe1d48b4d98e6 0x2b8a680c2f307ed)) (q (w 0x1a7a681caaf1072 0xc0c1394d0587a6 0x34262fc85ac9a0f 0xc24685c3d3068d) (w 0xffc07e84e29a1b 0x195464a4d0f87f6 0x344e19885ac9a23 0x8845164d158d22))) (q (q (w 0x3466184874c9a2f 0x2e1268dc4bd0b09 0xb543204b858bf2 0x347e2c685ae9a3b) (w 0x1d9a690c1b902c5 0x10d42e94d238e9a 0x349e0998d0c9a4b 0x33da694c5111259)) (q (w 0x142c4308915038a 0x199452b837311ce 0x34a448e88fd07fa 0x34ae1d4832899ef) (w 0x316a696c5391229 0x27bc3514c5b8ede 0x24742858d2c93df 0x19dc5b74d2d9a52)))) (q (q (q (w 0x17545168921126a 0x23f41fe8bb30442 0x2482516cd29123a 0x318c5b785ef0b4a) (w 0x1afc20083fb0cee 0x79432e833c9767 0x24d430c8bb3192a 0x233c516892519ae)) (q (w 0x1f843f788e719ee 0x1eec3df80e701fa 0x71466c8b051106 0x142c43089150266) (w 0x34b449886bf0a2e 0x34a448e88fd07fa 0x332441c5011232 0x59247ec4bb012a))) (q (q (w 0xf045b749259662 0x123c31e4a2d8cee 0x1ad46794bb38c8a 0x220e441892c99b3) (w 0xfca679c6230c79 0xf2c1af4cf7837e 0x16bc67585aa9a53 0x34b61f3835e99d7)) (q (w 0x1a3a697c6c31445 0x34c633b85f90d6a 0x24b2699cbf70b3d 0x8e41ad4d358a2e) (w 0x34e632e835a9a6f 0x305269dc44702e1 0xad41074c158aca 0x34fe1b083389a7b))))) (q (q (q (q (w 0x35061b08205152d 0x26ea6a1c3a907e5 0x270c1a44d4581fa 0x3c00c87a09a8f) (w 0x2e8a6a4c943002a 0x1d6c5888ba387c2 0x352e18082fb0526 0x1d8a6a6c0950325)) (q (w 0x2f9c1a483cd01a2 0xc5c19b4d4f868a 0x10945a84d51840a 0x187417c863c9aa7) (w 0x9da6aac6971542 0x11526abc23505f2 0x83a6acc46f0a3a 0x16ac1598d5b806e))) (q (q (w 0x1a3c32a85ad1abb 0x357e35f85f91446 0x358613c82d304e9 0x17042e282cb0455) (w 0x358e2c688228457 0x2d125c9c4a91725 0x1b625a2c2931542 0x1f726b2c0f10206)) (q (w 0x21c400780150032 0x35a61ef8b489acf 0x26ac09989c3068d 0xe2c1494d6b9352) (w 0x35b6349868f0576 0x35be019802d04dd 0x5c240dc81b0655 0x12045e74d718106)))) (q (q (q (w 0x35d6240842c9ae7 0x35de1e9855714d9 0x2c445d280930335 0x231c0e586ad07d2) (w 0x153c2ab88791082 0x266c07380f700ce 0x2abc333816302ce 0x1d9c3b6874d0e2a)) (q (w 0x71426381330692 0x198c45888a9115a 0x2264288850b0a02 0xd941b788571142) (w 0x74c0ec81d706e2 0x19d21b8c1db1172 0x140445648c78e96 0x306660c8162915b))) (q (q (w 0x305a6b7c2ad1add 0x31a60bc06705e6 0x9d20c7c0cb031e 0xd726bcc203005a) (w 0x8fc5b14d7b87c6 0x281e50384ee96c7 0xd226bec06702d1 0x142c4544d7f8266)) (q (w 0xdc61b886649b03 0xdea6c1c20b1651 0xdc445f4d858492 0x361e30c8b4886e3) (w 0x22fa6c4c0d90731 0x1a7a1b8c3710d7e 0x13da6c5c3d30ed2 0x1aec3324d8d8cae)))))) (q (q (q (q (q (w 0x7640eb8d7e9b1f 0x19a42ab869c83af 0x142c29c88a89aff 0x144445883711186) (w 0x8d45cd4371917e 0x364e20d84e69b23 0x36561fc825502d1 0x22a6454850b117d)) (q (w 0x22fa6cbc6191929 0x27ec0eb4d998a2e 0xdc444e81d51442 0x14e428888b083ab) (w 0x296a0ebc8bf1152 0x21c0b848a98736 0x7546cc88569b37 0x36661b4866483ab))) (q (q (w 0x210426081cb1255 0x2a8402d806705ca 0x71443c816907f2 0x74c28888b10a76) (w 0x1d8438a80fd1172 0x22743d88a390efa 0x199c349839b06e2 0x215c3d887591022)) (q (w 0x76c0ec866506d6 0x22846cc8899098e 0x22fc0eb88c303aa 0x22fc35f8371113a) (w 0x74e6c081d71186 0x2a620eac65709cd 0x11a42a641d78846 0x74e0e988be83b3)))) (q (q (q (w 0x2fe424086491531 0xdc618d8b2483b7 0x18aa0e9c1d31159 0x123e31e8645091e) (w 0x19123d8c6010d2d 0x2ef2420c5ff096e 0x22fa42bc1d1097e 0x34d443041d383a6)) (q (w 0x1006200858a90c3 0x21822c5c3651731 0x1ad46c348799a1e 0x22761b088bc9133) (w 0x3532450c6b51459 0x177c6ac48ad83a2 0x211633b88449163 0x10a45cc1c1182d))) (q (q (w 0x175415140438baa 0x49400581268547 0x49e2ea8b4a824b 0x213a45ec6b30de1) (w 0x24ba45fc8df010a 0x65a461c8df00ea 0x14dc22a447988f2 0x16245514a2d8a56)) (q (w 0x74c0798bb49547 0x2fac32b8cec81e7 0x47c1e086930d2e 0x2e6600c8c409697) (w 0x9ac22286430c46 0xa4c01b84770426 0x77415b84e70672 0x195c32c867b0cf2))))) (q (q (q (q (w 0x28cc5f586970bda 0x1d8a5dac11f0782 0xb141c080d117be 0xd2412c832d0652) (w 0x1dbc39e86e3153e 0x1d8e0e982210612 0x1d8c12c82990651 0x884184873d0dc6)) (q (w 0xb3c50f82588ec7 0x49c11085d517c2 0x2f7c06886d4943f 0xcb42d18349004e) (w 0x1ccc51c87e11356 0xd0444183090e6a 0x8842ea81ed0b12 0x7c1964be183a6))) (q (q (w 0x220c18486e30ec6 0x132c32947638682 0x2f4436a84110cd6 0x1684453802308da) (w 0x1043b187e70b46 0x1ffc5f0825b04b2 0x220c3a386fd0f1e 0x17542e286f90682)) (q (w 0xc2450f85890442 0x74c09385e103da 0x19cc26886528cd7 0x1044493865289a3) (w 0x2c3c5e5878b0cda 0x248a453c1d308da 0x13443298b350992 0xa6c33588a70ce6)))) (q (q (q (w 0x1f9c2d185a108da 0x1be41a088830ec6 0x10412c81270bc2 0x8842ea85c504b6) (w 0x185a264c1d30b12 0x7d419644d1900e 0x88c030825a8cd7 0x19ce0e98ca68447)) (q (w 0x33723b1c6b71511 0xc0432248078d7a 0xcba50fc601114f 0x7340cd4a419482) (w 0x19e45194be1974e 0x26ac4d48d46982f 0xcb467a85a29883 0x33b61f386ac994f))) (q (q (w 0x58c053c0a71335 0x1e7e4b6879e99eb 0x188415d8d6d1741 0x17fc3cf85611512) (w 0x25b460a8a130d1e 0x32624b6c677116a 0x3445e94c1586da 0x32660e9816902ce)) (q (w 0x9d2687c12d09dd 0x2a3269ac071046e 0x266c276812d084a 0x1f2c2af4a8d83a6) (w 0x48463a47cb8e82 0x351e21f84e698eb 0x7240c04c7598ea 0xd220c0c1b3036a))))))) (q (q (q (q (q (q (w 0x4126a6c1350622 0x4160e98b350e02 0x7ea380c36d1b35 0x189c35841fb852e) (w 0x3c00c88089ab3 0x2a22426c84d002a 0x4dc0824d818d66 0x16126c3c133026a)) (q (w 0x15942c24d9d896e 0xc5469f4565894a 0x3260e080c89a7f 0xf4c1848c7307e1) (w 0xd14022813a98e7 0x156c34e413b868e 0x1e742164d9f8cde 0x156c2ae87089b43))) (q (q (w 0xc2c4d24da383a6 0x12e4256800e9b4b 0x12e635b8bd6895b 0x16026d3c65b09cd) (w 0x74c364446988d2 0xa460e982908d93 0x87240ec1d31039 0x74c59a421d83a6)) (q (w 0x1e0e98006966b 0x249a366c1d30d99 0x74c36c492783a6 0x2bc60e98af08db3) (w 0x1d1a36ac1d30da9 0x74c3a4474783a6 0x2c2e0e98b0a8e93 0x1bfa37ec1d30df9)))) (q (q (q (w 0x74c14246ff83a6 0x2d7e0e98b5e850b 0x1c225f7c1d317dd 0x74c614470983a6) (w 0xed60e983b49853 0x1dca5f4c1d317d1 0x74c5ff477383a6 0x2f4e0e98bd297ff)) (q (w 0x353a529c1d314a5 0x74c40d4d4f83a6 0x74e0e98d649037 0x13f643984fd12a9) (w 0x13f427d850f10cd 0x1c411b827689fb 0x24e4282886480e3 0x359635f89468a0b))) (q (q (w 0x24ba6d4c6bf1b31 0x11526d5c1090226 0x1cbc1164dad88d2 0x1d143e34daf8daa) (w 0x36ce36a87469b63 0x36d65e782f10e11 0x2b3227ec4fd0a09 0x163447f450581fa)) (q (w 0x25340f688d491ff 0x18fc24b80c69b6f 0x18fa6dcc601056a 0x11b42fb4dbb8c56) (w 0x7b42c48aa30b42 0xadc155863e88db 0x1b9e59a86e69b7b 0x1b543954dbf80d6))))) (q (q (q (q (w 0x1484463472b83f2 0x155c35148c78e9a 0x370e0998cf49b83 0x543fc4dc581ee) (w 0x371e4b08019001e 0x37262ff84b30c75 0x30a26e5c6d908a9 0xfcc1fc8dcd879a)) (q (w 0xd2432785c29b9f 0x6840cd4dd194ba 0x7b419641a18332 0x9dc01782709ba7) (w 0x375e32c868e9bab 0x376607e80f5110d 0x376e15e82bb0335 0x2c0e2e981df1605))) (q (q (w 0x1caa6eec3631705 0x1cae194832b004a 0x4e2193c3270b4d 0xa341e241398d9a) (w 0xa143bb428d850e 0x1dde1b08b00850b 0x2c3a6efc0d10209 0x18526f0c5550aa2)) (q (w 0x8c455b4de3858e 0xda41ae8359156f 0xd7455b88849bcb 0x45c1b18b7e910b) (w 0x33a61d38ce8956f 0xd1a6f3c12109cd 0x10b26f4c3090266 0x2a7a6f5cb0f0f26)))) (q (q (q (w 0x1c5c0b24ded8442 0x37c60f6832e9bdf 0x32f61ab8cbd06b1 0x2bc25a9cb530b41) (w 0x108c2e94df38092 0x37de0998c409beb 0x36826fcc13309e5 0x108c36e4da18db2)) (q (w 0x194466546dd86be 0x356c2d54dfb8692 0x44c0b84dfd8b5a 0x14c02781809bff) (w 0x130c31d41818022 0x32bc700c9610d8a 0x380e2f585e70bd2 0x381602a80510721))) (q (q (w 0xa2c1828e0312fd 0x4cc05c4e03851e 0x13ca05cc557038a 0x25fa703c55719ae) (w 0x17ac2f48961195e 0x173c1338b549c13 0x380c2f585e912fe 0x18e422545eb9c12)) (q (w 0x17b4359868e9c07 0x14e44a14e098bce 0x37a44864e0b9306 0x143c6cc895310e2) (w 0x1dec4d58e0b09f6 0x23d41e583a907e2 0x17a42f68a570d56 0x1ae4704898305ca)))))) (q (q (q (q (q (w 0x1aec57e44fb92fe 0x17a42f684fb12c2 0x11841ad44fb92fe 0x14444bf4461862a) (w 0x2e428089528bdb 0x2584172851710e2 0xe741d287488d77 0x18443078a2d15fb)) (q (w 0xf2c1838b7d159a 0x33d4094835d06b6 0x11842ab88f501fa 0x17740e2850112a6) (w 0x17ac4ba82e51252 0x24341b4894312c2 0x13ec4c385ed0d76 0x145c438446192fe))) (q (q (w 0x25fc285897f08c2 0x13ee50283f088c3 0x8722eec6c512c1 0x18ea2f5c30b061a) (w 0x14e44c145ed8982 0x18ec438c6bf0d77 0x17a428584c11286 0xa3c14583050bce)) (q (w 0x179c2f48e0108c2 0xa3c1458461060a 0x4a41af446192fe 0x1b9c03448f58796) (w 0x10a409b8b608dcf 0x24a60e283f6921b 0x25fa4a9c3e716b1 0x99e23082670cca)))) (q (q (q (w 0x1186133887112fd 0x1184438c50b1285 0x99c4bf85dd12fe 0x179c2f485ec84cf) (w 0xa2c133828f060a 0x1afc35d896084cf 0x21c44bf82670d8a 0x1d0c5c4426792fe)) (q (w 0x29c46f4428b956a 0x17a4133863c851f 0x14444b042678bce 0x270c41986a288c3) (w 0x155c09983d319ae 0x179e2078a8c8bbb 0x1afc13345e989c6 0x17b610c8abe84cf))) (q (q (w 0x142c4a182670d75 0x16fc545426788c2 0x155c66b8e071386 0x118609983d30bba) (w 0x20ca35dc52d0521 0x4cc57189c11386 0x7b4194474387a6 0x171e62785c69067)) (q (w 0x37e2438c39b0655 0x16c13b49438aae 0x25d6185832892c3 0x260e2ac860f0d39) (w 0x96a4c3c6fd0ffd 0xbb412f4a058b7e 0x52c3724a7183d2 0x168a372c4d5063a))))) (q (q (q (q (w 0x115255ac1ef081e 0x87c5784b618aba 0x4c436c4df99616 0xe8c3454e01825a) (w 0xd844ca4e098cda 0x350e0e28d429c17 0x4cc020803f1bf5 0x7de0fb85a69bf7)) (q (w 0x169e11686ff0e59 0x38361ea83cf0e8d 0x37fa380c1150e01 0x92c54f4e0f80f6) (w 0x8a4486424b87e2 0xb2416785c2921b 0x4ec00387069c23 0x1c1e24e87088277))) (q (q (w 0x25fa680c1c71a01 0x4c40b2426784ce 0x15a425c497f80c2 0x1b6421484f08973) (w 0xb6c1224e139c02 0x34b41f381b3009e 0x1b0c5194e15839a 0x2fc62068bf09c2f)) (q (w 0x38664408d2d112d 0x179414183131021 0xc4e29088108507 0x2f96546842517c9) (w 0x31fa70ac5691c29 0x386e2ae84ed0912 0x2c3a035c1c100d5 0x1c578828317ca)))) (q (q (q (w 0x1e52e89a9098e 0xa0e3a287c70a95 0x32c24980a30879 0x12f428c4be58896) (w 0x114c2164e1d8896 0x6e43ce87c90a96 0x5940b481311c02 0x13a42118e1d00b6)) (q (w 0x15a4403445382b2 0x201e35e86ae8f3b 0x387e30c856907ce 0x372a710c5f30d15) (w 0x8840938d4d0bc2 0x2e6e11f8b9a9c47 0x96c12f82c3045d 0x38967008a2c845f))) (q (q (w 0x1a72713c04904b5 0x1a2a714c6950cce 0xfec3394e2b8cda 0x225a717c12d1c5b) (w 0x288c64e83c10cee 0x96c0fd825c9c63 0x976235867283f7 0x2a52339c0230ce5)) (q (w 0x13c40b284870046 0x138c235899b0a3a 0x15a468d4e33898e 0x16fc3514e358d7a) (w 0x15742a184549c6f 0x107c2014e398ab6 0xe940f8832e9c77 0x1ae020806a9c7b)))))))) (q (q (q (q (q (q (q (w 0x2652710c3ad1c41 0xfa45a44e3f86c6 0x1af468d4b498c4e 0x38d60e68e349c83) (w 0x2932721c5f90c89 0x38aa722c11506c6 0x19741af4e2b8742 0x392636c8a2c9c8f)) (q (w 0x17425c3c267170d 0x30341ac4e4b8482 0x17bc6084c0d8cce 0x2042608c69717d6) (w 0x2c2a726c5e50bc6 0xe9419742e985d2 0x19bc22a4e4f83ce 0x394635186a10912))) (q (q (w 0x204c19782a50bed 0x28c02c42a583da 0x19c41c086a09ca7 0x395624085808703) (w 0x152c3e3878d0825 0x14c4587478d88d6 0xbbc1744e578a86 0xbbe2fc85b285d3)) (q (w 0xba416186e704b5 0xba64308af11616 0x962373c3a312e9 0xba6430821d05d2) (w 0x1dc212ec25d09c5 0x282290c521070a 0xe1c40840a1859a 0x7a458542cd868a)))) (q (q (q (w 0x1dc60278244870f 0x96a4bac0411c4d 0x25d42788045007a 0x389e0e68d1a92eb) (w 0xd5a69ec0311a79 0x185a72cc1e103be 0x14742a542cf859e 0x19542d544a38946)) (q (w 0x1a6e34d88108a97 0x2eb23b1c6270ec5 0xc4434d8bad826a 0x61c0c283f28d37) (w 0xa4e1338292830b 0x203a04ec2670139 0x99c554480f84ce 0x11d613384749553))) (q (q (w 0x2c42550c2671541 0x99c4f94b1184ce 0x28de1338a3693e7 0x2a421efc26707bd) (w 0x99c5d24a9184ce 0x3e133800e974b 0x6200ac2670029 0x99c4df401984ce)) (q (w 0x30fe1338c3e937f 0x3222629c26718a5 0x99c6404c8984ce 0x30761338c1c9903) (w 0x35a26b6c2671ad9 0x99c6aa4d6984ce 0x352e1338d4a9aab 0x12b25a2c2671689))))) (q (q (q (q (w 0x99c5cc44ad84ce 0x37961338de49733 0x2212581c2671605 0xc3c166426784ce) (w 0x22160a7835c859b 0x1f3a72dc3d10e8d 0x1a5272ec00f0032 0x643d24e5f8c02)) (q (w 0x6400a87d89cc3 0x108c27847d9801e 0x32961028ca49cc7 0x16b2732c62116ed) (w 0x17f42d94e678bfa 0xf9c1334e698402 0x3c00c877884cf 0x39ae6428ba48ef3))) (q (q (w 0x168266dc3e919b5 0xfa41494e6d8b12 0x239407e885e9cdf 0x39ce5ef822a9ce3) (w 0x13c273ac0910071 0x547304e778082 0xa5c1f84e61801e 0x1d1a73cc3290e56)) (q (w 0x23b273dc39d074a 0x20fa73ec86901fa 0x77419d483f8382 0x16242d14e7f83c2) (w 0xb8e1f482e29d03 0x2bbc42a810110b9 0x23bc07e886a9d07 0x35661f48d589d0b)))) (q (q (q (w 0x3902743c1c91b35 0x5e40594e89839a 0x3a2e18182768167 0x1f2a746c12913fd) (w 0x3a3e28e85390a86 0x28ba748c05d02cd 0xbfc1494a2f828e 0x3a561398e9385f2)) (q (w 0x654049817b0525 0x1dda74bcaa10336 0xf741494e99840a 0x196470b4e9b87c6) (w 0x30561e08c151d3b 0x1a4432282d71521 0x3a7e2ff84b31b92 0x1c02750c1fd0eed))) (q (q (w 0x376c34a47018392 0x66c17b8aa09bb7 0x3a8e25a8095019a 0x2f965de842117c9) (w 0x180413c82b30d2d 0x99c752c6b505fe 0x43408d87dc9d4f 0x15dc6e34ea990aa)) (q (w 0x103c5784eab8ade 0x3abe014825c9d5b 0x3ac61d281f10651 0x1cae395839d0e8d) (w 0x3ace30c82ff0c79 0x39723bcc0150ef1 0xc5469b4eb5802a 0x34dc32e88229d6f)))))) (q (q (q (q (q (w 0x3aee164822c9d73 0x11a4700848108a9 0x56c07d85810a56 0x221275ec3fd0aae) (w 0xe641494ebf846e 0x2a4474d8a4e9d83 0x2582762c3bf1d87 0x25860b0823105f2)) (q (w 0xa4a763ce9304ed 0xb2c1164ec98cf6 0x52c0a787f8845b 0x3b407d86d89d97) (w 0x2a441188e949d9b 0x80c016891f0772 0x1f842c48bf09d2b 0xf0474e83389d9f))) (q (q (w 0x3b461028d1e9d3b 0x3b1a769ce0109e1 0x3ae469b84430636 0xa841944eb98472) (w 0x1a7c6f183f09d8f 0x1b0c25585849bc7 0x3a6c57982929dab 0x3b665e383f09daf)) (q (w 0x39a40bc8e9b035d 0x3a6c5508dda9db7 0x195432e835f07c6 0x78469b88b69bb7) (w 0x3b7e2fc854a9dbb 0xb5c6e44ee1993a 0x28da771caa11082 0x28bc69a807107ba)))) (q (q (q (w 0x2a7c11686a280e3 0x2c2c1ec8e50845b 0xa414e86d915e2 0xcb4195846b0702) (w 0xd04441830909c6 0x227c58488c0945f 0x3a6c63e4d3583ba 0xc5419c8b1f1622)) (q (w 0x53c0a5892e98fb 0x3b9e5aa88f69dcb 0x3ba644980f710e5 0x31f2775ccb311f5) (w 0x14ec4b14c7d9a6a 0x3dc4344d358a26 0x3af42764eed9116 0x131c55787d71336))) (q (q (w 0x3bbe6d488f89d7b 0x163c33080df080d 0x3bce23582829de3 0xf8c74d8b111d41) (w 0x8dc772835d1d43 0x31f4086811b125e 0x2c7c7614ef59182 0x3b942a389890672)) (q (w 0x224c44e88c1062a 0x24bc11b835a9d87 0xc540a281170216 0xc5474a8ee49def) (w 0x3a562a389891182 0x3a6c5c38a4f1d81 0x1ddc09181fd01b2 0x137c74a8ec5123e))))) (q (q (q (q (w 0x262477b88c1062a 0x3bd476188930a8e 0x8c475083568eef 0x1fe274ac3151622) (w 0x2314009853916aa 0x46c08683c11d2a 0x2d5429c8eca9d2b 0x19841188ec89d83)) (q (w 0x10243d2840706ae 0x7f4760814f1d36 0x46c74a831f18ca 0x1ddc18a8c7d021a) (w 0xd6c0ef8ea098fb 0x1ddc18a8c7d164e 0xc5458f8e9a98fb 0x8e450d8ef09d2b))) (q (q (w 0x3a542c583570462 0x350458483390406 0x3a6a50dc777062a 0x9e26a0c3551ade) (w 0x11746cc843d1c06 0x13a42c78661192e 0x16cc5528b46992f 0xe3c53483c8954b)) (q (w 0xc5426f8aa5192e 0x14ec5aa8964954b 0x2a445524c97912a 0x35041ab82310472) (w 0x2c74101802d006a 0x35c0b581230012 0x1ddc18a84df1436 0x514091402d98fa)))) (q (q (q (w 0xb400b800d1cfe 0x371a016cc7d09be 0x116422d853b0a2a 0x45c085801b08be) (w 0xd63628d988037 0x151c29c8b551115 0x2e1c330410b992e 0x48c0fe858f01b6)) (q (w 0x2a4458e831f1d32 0x8dc554801b0216 0x3adc5c1835b03be 0x1ddc18a84df005a) (w 0x1ae46cc401b98fa 0x2d5429c88ec805b 0x1c22085c01b11ee 0x42c7774117852a))) (q (q (w 0x33b200dc01b11ee 0xd8447b410b8a9e 0x6e00d816b86d2 0x145674988c304ed) (w 0x2304124817b01ba 0x286e0428e8a8eef 0x6c2552c7770329 0x224a63ec2db05b2)) (q (w 0x50c4974c978a8e 0x340c4cd413f827e 0x39c5254ced8aae 0x340e19b833903ca) (w 0x16c45f81c11751 0xe6c58882f904ee 0x10825d4c8c10492 0x154225847988f2))))))) (q (q (q (q (q (q (w 0x2a9406b81571186 0x12f45d489970eee 0x21cc0e681290492 0x164427484df0a26) (w 0x2c423bbc90f07a6 0x35c06e833918fa 0x1ddc02981570632 0x73443987430a9e)) (q (w 0x243c27488c10a26 0x4a46768963192e 0x173a029c01b121e 0xb640d940dd8c3a) (w 0x23045888ba905b6 0x5ec0bc85148eef 0x230a28ac8c10492 0x11e470e4aa5821a))) (q (q (w 0x434461892f1c0a 0xb7c1f583170672 0x92428a81ad035e 0x137c4cb8513039a) (w 0x1ddc34c859109d2 0x21cc09987430a9e 0x243c1e981cd0a26 0xc4475684e2835b)) (q (w 0x1624214874d1d9a 0x24ba16fca01098e 0xb7c4bb823b144a 0x38e45578b0f09e2) (w 0xd2c3b3876d0a86 0x1ddc4cb81ad0432 0x1d0c2a7855b0aba 0x73428988730266)))) (q (q (q (w 0xf4c3348883098e 0x45474341ad921e 0x258c676813310e6 0x14c00d890f035a) (w 0x1d6c5d14053992e 0x189c62141ad8526 0x262a16fc2351ab2 0x14e02983eb9c6a)) (q (w 0x131c2718b311375 0x5e4056892e8a2b 0x2c423bbc1af0366 0x4fc10189971ac2) (w 0x332a598c8c1010e 0x2cc428c4ba393f2 0x9da598c4e909be 0x14625d4c2f90466))) (q (q (w 0x2cc427484df0e02 0x15ec4f2405380a6 0x14e0298c969663 0x2c1a1fac2eb07e9) (w 0x1b0c583c6790ace 0x26241e08e1719be 0x305443981c1109e 0x21ca60ac1b71312)) (q (w 0x224c0dc8c438a26 0x207a60ac963182a 0x2c1c68d4c7d8ace 0x26241e08e170d86) (w 0x10341414b07839a 0x3506583896299bf 0xd2a6b7c5671da9 0x26ac1e98bad1be6))))) (q (q (q (q (w 0x103c38687cb161e 0x371428a8163090e 0x277c774887319f2 0x350444985450a66) (w 0x4cc6214c15982a 0x243c4418c151a83 0x265c09f4c1592c6 0x224a380c3c10e02)) (q (w 0x1c063808df38a76 0x266a701c56f103d 0x224a702c55719ae 0x19dc35a853b1466) (w 0x4cc702898b1c2f 0x243c60a870110e6 0x3ba460c47019312 0x3056439839b0782))) (q (q (w 0x14e00d80530e01 0x16c59781c1117d 0x262c2b488068e03 0xb7416c870107a6) (w 0xbe413c82710432 0x1c0646082491622 0x9e4138804d125d 0xcfc4cb8e93021a)) (q (w 0x144c43987011aa2 0x38ca380c2051182 0x1db45008715155e 0x1c0464b48078ece) (w 0x35044b1896f121e 0x6c29c890f12c6 0x1b45df470180a6 0xf4c4038346977f)))) (q (q (q (w 0x454183898b10e6 0xcfc19b8a1301ce 0x1b0c64e4e878782 0x3a5618383369d17) (w 0x157a750cc15068e 0x1d143e68ea107a6 0x371424385450a66 0x224c0dc8cf9100e)) (q (w 0x3a1c2898ee910e6 0x81448788830af6 0x29ca2afc98912de 0x181c14947cd8782) (w 0x262c4508df294e7 0x258c4c4896f1c0a 0xa4a2afc90f0abe 0x34d44494b299652))) (q (q (w 0x4cc43982050f9a 0x25bc38089890abe 0x14e00d890f00a6 0x2a446a88b731651) (w 0x157e13a827905a6 0x1c060dc83d31831 0xe6c1e088931dd2 0x2c440d647cd90e6)) (q (w 0x115448686d8835b 0x145c0294b29931e 0x81452c855e96e7 0x20a632788288abf) (w 0xd2c66580491b41 0x1f9c3ef876f1352 0x1d9c1a34a598266 0x5940358cca9a6b)))))) (q (q (q (q (q (w 0x4cc38a8aaf02c6 0x3ec5788e5680d7 0x37bc3e14d5181da 0x3dc0dc85149bdf) (w 0x26ac34d86d89d0f 0x1574386842908aa 0x370c4dd8b050a3a 0x1f2a34dc4c70372)) (q (w 0x370c58284250a66 0x8a43e04ea18372 0x326c6094ead8852 0x14a609c671061e) (w 0x2ae44344c9b96aa 0x3b0664d8b731573 0x3b02761c6b314ad 0x2662760c0531976))) (q (q (w 0x14e44824ed587aa 0x110c6c84eef9222 0x7f41494d579aae 0x3bc619c833f062e) (w 0x3ab46a84ef59622 0x4cc468855d098e 0x3bdc6ab895c9def 0x25940738eed1dea)) (q (w 0x18c42e94ef79166 0x1fe411d8a630872 0x2c4477a8997021a 0x298e45986651aae) (w 0x212c04284c11255 0x355e17c81b70382 0xeb477ac5431b45 0x355c60c8ef98742)))) (q (q (q (w 0x1db45d74d578582 0x2ff277dc6d900d6 0x292468187af060e 0x3bec20784e31496) (w 0x150c72b84550dd2 0x3ab46ab8b11098e 0x924531895d0b12 0x23442ad855d1166)) (q (w 0x131c2a3888b07a6 0x256c77b81331c0a 0x4cc1e98e0512ca 0x2dcc00d88831dde) (w 0x298e7608c9b00a6 0x259a5dfc2fd177d 0x29745944d039966 0x14e46814d579352))) (q (q (w 0x326e0298c9b14c6 0x384c214822913f1 0x3b42638a2d17d2 0x27e6295853701f6) (w 0x26325f4c4250c11 0x298c64d8d039966 0x4343d24a6380a6 0x4cc7024c9b8236)) (q (w 0x10342378a489d83 0x1cc4211822a9ddf 0x102c24d8a2d0896 0x1f4427185811756) (w 0x1efc4d48a010fde 0x7cc5e5422b8f76 0x2a342078a4b1492 0x155c29b822b1aa6))))) (q (q (q (q (w 0x16240e284c70a56 0x14c65d8a6283e7 0x2dd42238aa68e63 0x295e52b8205194a) (w 0x2ae2531c53910d1 0x2c4474a4aa796aa 0x9d410c82330692 0x43408d87f900ea)) (q (w 0x4cc40385471116 0x220c4b289051166 0x295c6368ab981ce 0x31b62c8820516aa) (w 0x4cc70285391a05 0x16445538ab918da 0x6c52b8b55040a 0x295e398805316e6))) (q (q (w 0x218c754853b10d1 0x1c044454aa78fba 0xcdc073810d0736 0x1fe4099831910c6) (w 0x1c06102890512ce 0x39fc65288630805 0x1f3c086888090c7 0x1e9c08688968f9f)) (q (w 0x14ec3e781331c0a 0x1444553870110c6 0x157c761807500fe 0x14c00d873114ae) (w 0x17cc6d1405396e6 0x1c060298a1c8abf 0x3baa398c0531dcd 0x239409988f719da)))) (q (q (q (w 0x1cc447688f90036 0x1c06029870110ba 0x14c3e7ca1d10b9 0x295e76088e490c7) (w 0x23dc3808a5511f6 0x14c431873111da 0x8449240538036 0x3bec2078a4b09c6)) (q (w 0x395c22a86e91d9a 0x4cc75685890a86 0x23442ad855d098e 0x1c0643983d30266) (w 0xa4c40f862316ed 0x19ec33c85ff1d26 0x29ac46086930d2e 0x1f34398c6c3097a))) (q (q (w 0x220c38087cd9312 0x92450588730266 0x14c1b7801b121e 0xeb434481f68e03) (w 0x1dec1128c7883ef 0xf4c34f8de30c2a 0xd2c0248cca90c7 0x20ec41b876f150a)) (q (w 0x3b3452c81f710c6 0x157426380ed01f6 0x19a409983d311a2 0x332c6fd842c83ef) (w 0x1dbc38b89a902ca 0x7dc27187b70f5e 0xf4c468855d098e 0xb2c30a41f78266)))))))))) (q (q (q (q (q (w 0x1db441c834b0d3e 0x7dc20784e100d6 0x1ba439487931016 0x150c72b84550e96) (w 0x156c2ae84c70cd2 0x1f3409983d311a2 0x243c38088730266 0x14c1248a0b06de)) (q (w 0x2aea0fbc01b1106 0x33e40358efb0092 0x115414186eb0372 0x131c206840f09c2) (w 0x37ec0b2406b8266 0x258c0fb896e8c2b 0x325a0fbc05306de 0x262c374c9631c6a))) (q (q (w 0x3a4c732470186de 0x262450983b91522 0x258c35e88c10e02 0x14c0fb836f1316) (w 0xd2a380c53903ef 0x385c4c447298092 0x7dc702898b0e02 0x92450588730266)) (q (w 0x6c029836f121e 0x1c06744898a83ef 0x2c0c18c83b70679 0x10fc31685fd125e) (w 0x163476885ad083e 0x346c01d8ead12ee 0x157472b81cd15e2 0x325c1028133098e)))) (q (q (q (w 0x3ec07680e70a9e 0x153c64b870110e6 0x1f361b7896306de 0x92442788bf1a0d) (w 0xcf403f8aa490c7 0x102c211839b1c3a 0x70428a8b051832 0x92427484df10c6)) (q (w 0x21cc64b82050266 0x284e2e98976924b 0xd1c10c83071249 0x220c3e688070696) (w 0x243c43985910266 0xf4c38047cd86de 0x243c64b854f0f9a 0xfaa380c36f12c6))) (q (q (w 0x21cc64b87010e86 0xfae1b78963121e 0xfaa380cb2302cd 0xf0469743eb8a72) (w 0x34ba3e6c9631312 0x1f3444981b9182a 0x26244b188730266 0x18346fa89768f9b)) (q (w 0x19dc35b8b58924b 0x1f341e583d31316 0x14623e6c98912c6 0xfac3e68a598af6) (w 0x137c1b7890f03ee 0x14c505801b09d2 0x144447b41f78492 0x23b21f5c1f711da))))) (q (q (q (q (w 0x31445d247cd8a22 0x1a4c66c8aa0954b 0x21fc3598aa78cee 0x227c29c853b11f2) (w 0x4cc1f58e0511f6 0x7dc47b88e510ba 0x92400d80531416 0x1fbc41c86a48037)) (q (w 0x183c27687bf155e 0x3b12029c4250aba 0x7de1b088c10252 0x3a1c299855d00d5) (w 0x2c1c44981b91b8a 0x21cc4b183411106 0xf04398406b87a6 0x105c2d943eb9312))) (q (q (w 0x15dc70146a58bf6 0x2ae629d887e9417 0x1d3427183250b45 0x291255dca010fc2) (w 0x384c4584b0383ea 0x2ff44cd830d0aba 0x29243dd87af03ea 0x131c55d84e31496)) (q (w 0x292607e85890cd2 0x33c70e807f1185 0x13a42788e130846 0x2c8e439892d0492) (w 0x1676197859d14f9 0x1f0c3dd86e31366 0x2c8c5b04b598752 0x102c2078b591336)))) (q (q (w 0x3f42a185311492 0x24b426384df10e6 0x2784591c6690036 0x2d845464b738af6) (w 0x14c40fa8e0116c3 0x21cc07e85431496 0x1eec3f58bdf0a26 0x6c49684c71576)) (q (w 0x2aee2c4898b0cd2 0x38045ac853116c1 0x144c43980fd0262 0x2dcc55d840f081a) (w 0x19a4496801b098e 0xabb9316 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,2531760464959142639275102505317450561347376994478089879556),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,6235476935654773530676),(21,7674638256168252850309),(22,140204444147881),(26,136904298651817),(33,314470019239010186554421731369),(41,38387232159450403762200638),(53,2765538794309356121972211900009145009296564264),(56,828762948092764295),(71,1860056471401062422),(78,4422080338314117699579800034803847),(80,1216014784571498502),(83,1265563178176782358),(89,549707643026084246659500474502),(92,4685909891718528237593),(94,31133566412661804285370376),(96,1121523314164293729),(100,1441184869127495697),(105,1270064574820999191),(106,130869245464505973024653331),(110,127008761045158),(112,100067639189659),(114,118209647976595),(121,14942159953224739758086),(130,163423802254450952530827460612),(133,1153061709118103647),(139,428359293447726618612752400430),(146,954862087519273109),(147,13208364209366676987945),(156,19949268380100378662846468),(157,51509329287318229683920247373133037572),(159,136349710737540),(166,136353871487108),(168,16644759636),(181,101717107875892),(191,846764701413179539),(192,67103426624814251550908551),(194,175926021431317),(199,62870636581021727692275848),(208,1004406081533935756),(214,9408654724793481052317),(233,15089819494550180372486),(234,138003005079700),(235,12618469232568678670418),(236,12839492371139302924316),(237,7748752081750438496603893685411872),(249,6830265288632968101584030077723261439473075264048514749071366),(251,76473708526966802272821271),(252,10773348923201055662084),(253,6004316231099598000573751083728900),(260,828761848849604741),(263,810742502202318980),(264,963856088674517077),(265,1026915284316102788),(266,1026919682362613892),(267,1026919682631049348),(270,2150190453584585897409895756611588),(273,89464348038143194538647559),(277,17225200918803400829991551694739619142778962712282564185456646),(278,520002970203373528736757681221962320642054),(279,6004321182859828938078344638955526),(289,819750800968704134),(290,1035923583082487942),(291,1035927981531652230),(293,792375319181330021054232731685),(297,26297162157928486757777430),(302,6896266878942124250284575321800708),(307,77075810226505036154028182),(321,307041169819174324852864073756),(322,38085074311363111413989420),(324,8412562077158187901096),(325,272378244514577812723161440294),(326,103915929854108),(327,26296424243129542303285273),(328,314470321470415540720478142508),(329,102266259734690),(337,31133566403654604560826376),(338,60487095108641116949374121985440030740),(340,128452353101016640017170444),(358,124833028297934009629335590),(359,1648386740299874367),(360,124825649438156246720233486),(367,1148544913472086185),(369,9445881505701805949078),(372,3300654586388159879863221498903696558469988356),(375,139103590449316),(393,1860040528281354290),(399,1121499673590669476),(403,881445952805698018997334089749),(422,215426352397781691466688806934),(440,9224227824150620070045),(448,1720444882952626235),(451,119687567306487366009823269),(452,126035017979635242799349786),(456,76774980719648480066453646),(458,140200014946457),(459,124258908332187),(474,307041168527758110209454997532),(483,1135011022027194523),(495,1148522920622260386),(501,9150598469993240961148),(506,11806195463339513217041),(512,222108194734179),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(520,1459212463857246212),(521,1459221259950268420),(528,1026937276964839556),(533,1468220762757849094),(534,1468229558850871302),(541,127008023109777),(542,1035945575865442438),(551,184724061036560),(553,209543530367282664373927461647807842664406064342138884),(554,15053020595190753755202),(556,923326993851793540),(557,932334193106534532),(559,986377388634980484),(560,38387896242242555199545369),(561,119860593524899),(563,1459212464192790532),(564,1585320401457225760),(566,7383678546517717019819654160678953),(570,9445868003702573760684),(572,564564738251436910443236638852),(582,9445804942310728138925),(583,9445877009802451091630),(593,7221399462647875081333732549099548),(598,1013429776952729733),(604,140204712927415),(612,59488956659663841706005026728650768388),(616,1783494729120989230),(619,139102919516317),(622,981902380739747986),(634,228702579818528),(637,169878707732528),(638,136894969708568),(642,25691961333321128002977817),(650,26297272829385728552280084),(656,1837537925522219069),(657,3186971),(660,1126021967331868829),(677,138004548853956),(681,122408425186410819356295234),(687,172884213794315999365151217887529065201710),(690,1153061707440578720),(694,136354408882380),(709,1121500773102297223),(711,15436906723),(714,126035018155287723565793317),(718,7708078258235267878761939731914772),(723,262474118076930293647676858374),(728,1130533264211607716),(739,11474370266987869290534),(740,18135842874288826065534996),(750,4685968444013389733913),(755,255924466300163609241788862052647153520837195420868614),(756,2096708327793159494998872281430406908870143827015645691910),(757,2150190453584401461496005454520324),(758,1396207702229049397),(762,1639370194458083372),(763,1639378441399271468),(772,29319919505397767626555414),(773,1135037413527748780),(778,6937351691901245574964989965533191),(779,1648386740299874350),(789,1144045712428351662),(803,115465402853036562720612384),(809,1945622115810689074),(821,11363649242107861958661),(825,30225949706249592599814150),(826,14905536733288342437946),(833,1144052860663316671),(845,11601851326022184015423370215506988869807513960452),(850,15369609380),(861,2576175538225075449386119186563116),(868,945824577910286286126261583916),(869,1544752266052026376),(870,1769950938648330244),(871,7674624745369370738828),(872,9371909852130196578344),(873,124824616366432827151122451),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,7748447747163028619411),(878,846811137941312940441556729943),(879,1126024165952250003),(880,1148555359906676919),(881,3547445),(882,117110270566547),(883,1387177408666705956),(884,1148554252810715221),(885,3350793),(887,3318029),(888,140754603188412),(889,3350799),(890,1445673074249859080),(891,3481873),(892,13208332683068297371689),(893,126033542186047456325828627),(894,1751958533056086060),(895,1769972931565568044),(896,2287612455515962130440),(898,2629943),(899,17614238560735380151424580822902341649),(900,262470492037476332793191841836),(901,3350807),(904,140203706269883),(906,3514649),(907,3547417),(908,1387176309222187028),(909,3219739),(912,3318043),(913,3350811),(914,3416349),(916,11437301115362016935943),(917,4505169775593531819311807749270850505491496966),(920,1139547060267614377),(923,15975263196342934249477),(924,3481897),(926,3547433),(927,14352044320389790793794),(928,14499618272979467206722),(929,4686035996358532849689),(930,14794766178158820032578),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(934,1878068121400131634),(938,11252991316006586122306),(939,14757962780698666025018),(941,1148555905367113890),(942,3121461),(945,9408979015306290380975),(946,819740900598652982),(948,3137847),(951,3547447),(952,1035923583082487951),(953,207993875794555023565875363844),(955,614085361879088194185048801412),(956,981897982156013608),(962,3547457),(963,3187015),(965,3252549),(966,37480390189263293207773188),(967,3318085),(969,3252551),(971,3252585),(972,3285319),(973,3318087),(974,140202833346705),(975,1026940575633997924),(976,954843394345042004),(977,16020111946448387969286152),(978,1134987379439861884),(979,1143994578694602878),(980,963850593599782998),(984,140754468438189),(986,3514709),(988,2810153),(990,1540278906014556182),(992,2109625640725028670359478737354774),(997,311992929976338370547801489474),(998,136901278040116),(999,12080021528),(1002,1139547610896007344),(1003,3514721),(1004,1035947774888738918),(1006,684627416702812184),(1008,3416421),(1009,3481957),(1012,76169374120719644240347284),(1014,3449191),(1015,3481959),(1020,1008886589873487968),(1026,274854729019115366590001463342),(1027,6308091860250353609142682482032660),(1028,657604719426961424),(1031,8523251547150365327510),(1032,1860053722890649650),(1033,881506399244266231986032812052),(1034,107598382910851808959569961),(1035,126034354072493372836585513),(1036,15369781453),(1037,51177427936563469212387987540404125700),(1038,51177427936563469212387987541813526534),(1039,136354073264332),(1040,1116993323170717828),(1041,1040455772025577641),(1043,986391683225854100),(1044,1950113068638199830),(1045,37783433354932895502188564),(1048,2287666510258040504352),(1049,11363649245956354228265),(1055,702640708921819161),(1056,1153060607928934576),(1057,77380587539276240172425372),(1058,9408969982265559056532),(1062,981897982155816976),(1067,1013406683718885509),(1072,548888),(1073,1116985627461845008),(1080,1387212592636117012),(1084,186922681524277),(1089,1491011),(1090,855785096552431751),(1100,140204712976574),(1102,824258248953725061),(1104,1148557008569802909),(1107,1153051260938985617),(1108,140754467790909),(1110,8301958157414907936913),(1112,1837528577726857282),(1116,279245718563225617),(1118,140204713124028),(1119,136348636086288),(1121,1116972981131706408),(1123,567611925880340233244750911254186519117874),(1128,38386863152510234679238678),(1146,824256599484260375),(1150,7563957791726800871560),(1151,1071983720276615337),(1158,108211478896886720403791879),(1163,1148544913740587177),(1165,2213848007116409045024),(1167,846777897163571333),(1169,1747442840008957956),(1170,1116983974502907975),(1171,262468981064678267941168398340),(1172,1441205211233648665),(1173,7674638264415596716168),(1175,136349240836228),(1177,15384967400829514850324),(1179,1720506457818873950),(1185,103367843486942513972305945),(1193,1153061709118447799),(1200,5679530306271738107567407213232148),(1206,9445881522747793481828),(1210,846840451219166216171825692679),(1215,10330568516986596392967),(1217,14093884496543895789647),(1219,1643872141999194156),(1223,12618036870511105556559),(1224,139105000063037),(1225,2892057),(1226,855785096552554646),(1227,6936804533563372576901),(1228,1720444885033271358),(1229,1540282755446382614),(1230,6383316631413488566420),(1231,1720444882952806462),(1232,1265563178176659478),(1233,28412966809682178847457288),(1234,11363577188362316300313),(1235,11363577188362450542617),(1236,3383639),(1237,3383607),(1238,1265545583842869270),(1239,18740379584583234373206036),(1240,25691961310803128658108438),(1241,3416445),(1242,113260906021007),(1243,131401304367238),(1244,130857387319462),(1245,10330568524683647590420),(1246,1265563178176757782),(1247,9445872503451897266338),(1248,12655038443398636167190),(1249,1540282755446104086),(1250,1396149973036736534),(1251,140754603188429),(1252,3383679),(1253,38388007008281438160666684),(1254,6936791011218812985484),(1255,11363464594523139842073),(1256,1387154318519672857),(1257,140204713124076),(1258,12080283700),(1259,1253460),(1260,136899398893592),(1261,10201235480),(1262,688152),(1263,16644251744),(1264,1253472),(1265,10201333784),(1266,786456),(1267,2810197),(1268,209460992016416),(1269,2576140874392781259207890914787391),(1270,1540314091527749702),(1271,38387453493361538668937248),(1272,101716973527080),(1273,9445881510652762488994),(1274,10268442710),(1275,7932847631706153353351),(1276,11327819770384600176577518262005056720944719142933),(1277,2548021),(1278,1148519072331514006),(1279,1148519072331612310),(1280,3416405),(1281,139103590695125),(1282,732894054785826105828500078600),(1283,115465033918161135642271766),(1284,1148555359906652350),(1285,140204377366732),(1286,1153061709319864508),(1287,1720444884831944759),(1288,2213825479221123923976),(1289,1117023562760503398),(1290,7010469897823791005838),(1291,1445688469291827220),(1292,18740564052032768300023828),(1293,101166412513425),(1294,12080848948),(1295,1153060606787821713),(1296,11363577185613537116185),(1297,140754468774076),(1298,846777897163399315),(1299,959370087072440467),(1300,968383332164452484),(1301,140754468945981),(1302,15053020599039514230850),(1303,285877396580008239671250824288087577916403415154573318),(1304,1153061709319749822),(1305,1153060609606459549),(1306,16644784337),(1307,105015844151461),(1308,3416373),(1309,101716168220726),(1310,140754468577468),(1311,1441184868859117585),(1312,1535760461839237140),(1313,25692699239112873404039188),(1314,25692699239113973116993556),(1315,1253462),(1316,1416267478572208322202517475896252497161035798),(1317,257522057164249056065618214932),(1318,9334881264245931221140),(1319,7010591510958125162646),(1320,3137857),(1321,14647012062339038109700),(1322,140204713124024),(1323,450664580647670970096684531737),(1324,1117010369560379489),(1325,140754468438125),(1326,3383655),(1327,1720444883154198590),(1328,64079746868077093224218708),(1329,1008889887804006424),(1330,1144045712428294318),(1331,1126021967331434643),(1332,828757450534715528),(1333,1153060606787821737),(1334,115465033918152339079282710),(1335,1400667318371532822),(1336,10920940921525658525704),(1337,9335119980315284979874),(1338,1121498015665127448),(1339,1396185707164614694),(1340,4685743240939793858592),(1341,11400556238304780271652),(1342,1711436586065690677),(1343,2629929),(1344,125909249728676),(1345,1017933926403367090),(1346,3449175),(1347,1724930340168548422),(1348,1153061709319880926),(1349,38387896201690914952200230),(1350,31240779577655527425639675988981227375052806209540),(1351,8449437548707872874653),(1352,1139514621721690274),(1353,1387141674270367780),(1354,262473514794756239832709087236),(1355,828762948898160788),(1356,12618144956902162448454),(1357,1139536614974398660),(1358,1441221703438303264),(1359,1396149973036736550),(1360,1139514621251829917),(1361,107598235332395619655786537),(1362,1153061707238965410),(1363,1153061709319258269),(1364,6789226077373598974100),(1365,10330415389651463372805),(1366,1126024165750956215),(1367,3514711),(1368,1616862093402554430),(1369,1860038328989663302),(1370,107598235323386772274356229),(1371,8449433044008532385925),(1372,810733701343911988),(1373,345768095423503433608595964222373645443157),(1374,11363757346091440709657),(1375,1396185707164639270),(1376,140753461895344),(1377,1387199398496583700),(1378,1387177408264028180),(1379,1540282755446382662),(1380,1153052360450629799),(1381,1121500773102272665),(1382,2287666510258040471572),(1383,140753461969069),(1384,833265998501306502),(1385,1121523314164293758),(1386,3449113),(1387,136903559659604),(1388,1445724208050831420),(1389,4612235516959112167456),(1390,1544764912113598486),(1391,28412966809694825110355993),(1392,136901412159542),(1393,1720444885033271351),(1394,1400652473018236948),(1395,175933739204640),(1396,11807069259534562721824),(1397,139654687866964),(1398,140753461895217),(1399,810733700538114069),(1400,1787965337157812228),(1401,8191210155471317213334),(1402,10330361346455935041553),(1403,1017933926738911410),(1404,2287643989510319243286),(1405,130855843790957),(1406,1842030525804879918),(1407,10330320812410021150725),(1408,846777897297813668),(1409,250089580634885929502739955717),(1410,26297272838392927807021076),(1411,1117016414793998460),(1412,1121496924677243028),(1413,1783483730447679532),(1414,940942028867007175288410374204),(1415,14610298737421724516418),(1416,851279847053607069),(1417,141303955308668),(1418,139654687866976),(1419,140202431103133),(1420,2531609),(1421,10957834409676634619940),(1422,1121499673590669445),(1423,828761849185280148),(1424,11363577184513824161817),(1425,2765522460755743919401845847310746170585423894),(1426,9224227824150620029085),(1427,1121500773102297238),(1428,267918644895784199447479418080907264428498130846236676),(1429,1720444882952634419),(1430,15237582613717973393446),(1431,18740379517029239962648584),(1432,1843224),(1433,1265558230038773780),(1434,1751936540138848260),(1435,8191210140627708854419),(1436,1261061223655587848),(1437,2810165),(1438,2629913),(1439,257506036793998641153001570312),(1440,118854636663162253121731854344),(1441,2213825479221123923988),(1442,9335115446478148223133),(1443,140754199961781),(1444,1153061709319823535),(1445,9445872502353392214173),(1446,2287666511357552099350),(1447,1396220891536605206),(1448,12618144956902162473030),(1449,267426484283635801780595769380),(1450,16711950520),(1451,127008962560166),(1452,103670001267467563626307604),(1453,896317493198864519),(1454,74960337620641672521244806),(1455,25994340335139282386731012),(1457,1071983720276615343),(1458,855785096552529943),(1459,127008760193063),(1460,8523251547150365376687),(1461,1540347076876484630),(1462,846777897163235461),(1463,1153060609606852796),(1464,1153061708313157822),(1466,1022418282630906004),(1468,8523224525002509566087),(1469,8191210148874247389329),(1470,4685968442362444513312),(1471,8449437547608159715461),(1472,1076461478293684399),(1473,828762948898250902),(1474,1153060608197230779),(1475,626473526762809314453939830934),(1476,13208364209916567396390),(1477,8191183131675536392342),(1478,8301827554674377588872),(1479,6936718953624775065733),(1480,136349105922089),(1481,1071978770998018193),(1482,6494006103054195196039),(1483,954848893111279751),(1484,981897982156251301),(1485,127006882062511),(1486,130857387729094),(1487,1720444885033402430),(1488,9445881505702812680354),(1489,2109625644049759195788039638269977),(1490,9445881505701738938530),(1491,125355601207437),(1492,828758550046113927),(1493,886471457437845056170932953120),(1494,1396163717401862163),(1495,1396149973036507155),(1496,1026918033095172228),(1497,140753327743152),(1498,9445872501803636400285),(1499,14094708658021262041135),(1500,11437229051169969717255),(1501,1144034165945630846),(1502,7674638256169058181253),(1503,6383334645811997974663),(1504,13023973324872827199510),(1505,208924121587772),(1506,136353871274081),(1507,1720444884831576111),(1508,74960337607122626161082516),(1509,37480722203628425615786028),(1510,4575283472122610466865),(1511,32039854998555396720312336),(1512,1639378441399271473),(1513,3099395315889445421062),(1514,140204713033950),(1515,1153061709319749815),(1516,1603340298196131876),(1517,1396146124343336982),(1518,1148547662855405744),(1519,13208337187768711176199),(1520,68917073599636132253114516),(1521,10330559509787811454981),(1522,313097664906103861118466553564010214727816),(1523,1396172513025081391),(1524,255044968012293734397450125334),(1525,9445872479811256221844),(1526,210015244607582),(1527,63473212927221098099327446318045315116),(1528,13134550210374361849933),(1529,130857387704535),(1530,140203236540631),(1531,140754468946029),(1532,115465402853049207104331808),(1533,1441221708136013856),(1535,207993875794555024665588318212),(1536,108312969494662),(1537,17114833084),(1538,1391629878721429524),(1539,257506036793989633953746812936),(1540,140203236311206),(1541,68916594074378699415814276),(1542,945862056898437423727169757278),(1543,968378385771675814),(1544,7221171720671603667255883295662148),(1545,38387453497858540018556983),(1547,1153060607526084765),(1548,2287666498711490576404),(1549,932341890627543180),(1550,8043748802220791185540),(1551,269902968788186869195566759980),(1552,1837529677708247086),(1553,9334908288592877338781),(1554,140203236540582),(1555,1148557009844887733),(1556,1819512527466668073),(1557,127008761110703),(1558,140204712566941),(1559,13208337187768711651407),(1560,140204712566957),(1561,981902380337037398),(1562,136350247657488),(1563,1950128466028879904),(1564,4686022485557973057568),(1565,136347831246934),(1566,9150521906049991196817),(1567,77380587633839737786450082),(1568,15237433991081509568534),(1569,16644841496),(1570,1148548762098712766),(1571,1148554809681100897),(1572,38387896201690915220488221),(1573,140754468946125),(1574,9445881514501657575622),(1575,2941239),(1577,77380661294716892325626013),(1578,4612235516959716245536),(1579,15503843494),(1580,1878047779361161236),(1581,1400689310483333182),(1582,1720506457818644542),(1583,1139547608681193629),(1584,1148536114828992693),(1585,1148557009912430780),(1586,103366442524835),(1587,1130504673687797908),(1588,29319919473846178935898120),(1589,8523395679381877997718),(1591,959366236432547868),(1592,7674633752568625479820),(1593,4685743240939995267094),(1594,7859258840735571787910),(1595,8523413684433464918150),(1597,633901773896397117542921576502),(1598,1117016417613070540),(1599,1720444885033402462),(1600,9445881514500113580177),(1601,936844940499099788),(1602,140754603163823),(1603,1040432681274720431),(1604,64382089111547529435299997),(1605,963886876879233110),(1606,1121513963348828246),(1607,140203236540614),(1608,139104932520117),(1609,9187550532427432124542),(1610,1148554810150936802),(1611,136349911851093),(1612,693271812246240726328182636550),(1613,9297974251003831173244),(1614,140754468946149),(1615,1153047412648550576),(1616,1540298698834763798),(1617,131404995559591),(1619,257522057164172478927826354196),(1620,62870636653085369849487496),(1621,120410819035284),(1622,125909249466541),(1623,1121527164602957921),(1624,129757876101284),(1625,17114800312),(1626,129757876101316),(1627,6457112614906776092808),(1628,1040457421293019271),(1629,16980582584),(1630,69520245219352135872135336),(1631,855785096552300583),(1632,1121527164602982497),(1633,272378244514564324466885181462),(1634,1035925232349929606),(1635,140753327890608),(1636,8449437547608159789189),(1637,12617964804669589348377),(1638,1126026915805282482),(1639,1387141674270367764),(1640,1950076232515371028),(1641,64383048373767858728108166),(1642,1261061223655587860),(1643,12655038445049581330454),(1644,17114833071),(1645,140754602934447),(1646,1153045214564450449),(1647,20605184120177088583188296594428018716),(1648,130857387704527),(1649,140203236540623),(1650,1153061709118496990),(1651,1153061707440578750),(1652,1387155418031472669),(1653,8449626707038980866180),(1655,140754602811582),(1656,1544768760739938326),(1657,1153051260871901359),(1658,28412966877236173258014740),(1659,1441205211233746973),(1660,26297272838392927807053849),(1661,36875853429412795251048468),(1662,1148557009912316094),(1663,37781219506949421613187094),(1664,1441205211233591313),(1666,1720444884832075831),(1667,761199607497760904),(1668,139103590695076),(1669,1396185707164614678),(1670,1396185707164639254),(1671,12617996332616565071891),(1672,1148555910400819431),(1673,8707894651363075236021),(1674,633901773896640338319736512693),(1675,38387195238940657773371433),(1676,15385134050509878386741),(1677,140752589668512),(1678,9445804952206936891567),(1679,127008962543780),(1680,1261023840260243476),(1681,1400686560898859058),(1682,130857387614374),(1683,11437553330685045284889),(1684,824256599484973119),(1685,1387177408264028196),(1686,1148518522240155798),(1687,139103590686908),(1688,17114833125),(1689,881490688558824550380616826948),(1690,1873531533537984534),(1691,8523224525002509721750),(1692,1022418282765140118),(1693,7268845915344198615188),(1694,98967322140813),(1695,846777347407683732),(1696,1117016408484929559),(1697,11806479210458009477145),(1698,84628017489329076144701465),(1699,117112082849940),(1700,981901280825409620),(1701,9408654726442077364369),(1702,1396163716931960851),(1703,421967749342159458715783104809592705564676),(1704,309517049491862665985031053318),(1706,77380587570814081209483421),(1707,37726193094674034116331834788630563544042649567236),(1708,1148555359436914863),(1709,887308094182588581),(1710,71335072983966311997833381),(1711,1139547610291798184),(1712,828758550046343304),(1713,1040457421293019305),(1714,1157562007659970644),(1715,981897982155882520),(1716,77380661434355418943291554),(1717,15237433991081979469849),(1718,9445872513896787853474),(1719,139103322103968),(1720,6789122479188201341073),(1721,32039854998554296873140240),(1722,1468229559052197894),(1723,115465033918153988346667030),(1724,6789217063577542893701),(1725,828762948495523990),(1726,10330361346455935025169),(1727,14093884498193632993367),(1728,1148557009912447198),(1729,1139536614974202029),(1730,1116994424628510761),(1731,215421516141055859897210675204),(1732,75564874335441879278198931),(1733,1400689311288770615),(1734,1130525566690705558),(1735,140204444491960),(1736,127006881996969),(1737,125908377288852),(1738,792366253824102893976453062676),(1739,140204444541154),(1740,140754199961769),(1741,6789163015433339715732),(1742,1153045214564819104),(1743,1720444884026613847),(1744,30830486412040401280090116),(1745,2576128491667288936085707345477676),(1746,11363577188362718978073),(1747,124808865546388),(1748,139104932520105),(1749,1116979029519540358),(1750,8276094660117651752209828521984032),(1751,252559716987521837668862312452),(1752,12876304794493026664514),(1753,262463237744553761983627837444),(1754,2150158271677774314969489413120046),(1755,8412679160296561352741),(1756,626460531658767154985043107976),(1757,76775497444674020832575662),(1758,130855843766437),(1759,19948751844240868136501252),(1760,14093884489946423287870),(1761,28412966877248818111520788),(1762,28412966877248818111553561),(1763,1008926177124515936),(1764,140754468847821),(1765,262470492037476332790507159556),(1766,14905446627756126642217),(1767,122113314174699270299787296),(1768,1022632168259496368033604354070),(1769,11363649242107862130708),(1770,828759099802173573),(1771,140754468831411),(1772,954848886466486293),(1773,5132011709816189475976326193266836),(1774,824258249356419222),(1775,163423802254450953630540414980),(1776,119687567288493311217205314),(1778,75262642858011976906588310),(1779,959382182505652357),(1780,11437373172956055117849),(1781,262474119257666047147430658054),(1782,11437445230550093045801),(1783,1544748417559986184),(1784,11363649245956354154516),(1785,136349911621717),(1787,15237433991081509568537),(1788,17613609726801645310645872814238875652),(1790,8707894651362471149736),(1791,55616491367525793297137797),(1792,15089828501747556081668),(1794,4685909891720541560854),(1795,4685909891719534927894),(1796,1711436585125765173),(1797,855784546662424726),(1798,1819524075560099884),(1799,55616823422432118175875205),(1800,13208337187768711503919),(1801,8296352310013454361379438493581316),(1802,631418941572030871145016434838),(1804,53803323994527483543601180),(1805,115465033918169381509677135),(1806,74961296977442542328152200),(1807,140203236532407),(1808,1711436586065633325),(1809,32704555890997843541900107150508521062232009785348),(1810,2150175604651971303139510736576516),(1811,140752589668509),(1812,115461750888651257893732446),(1813,208915598770235),(1814,3689691126247949647876),(1815,247614304797868534487954014212),(1816,9445872502351244279836),(1817,465562775817001839479646700767038520082452),(1818,17114603677),(1819,115457101710114251841454119),(1820,1010197460063806521014512951362),(1821,1031432627436011654),(1822,1387164214124453908),(1823,855784546662293654),(1824,140202833854624),(1825,1153060608197394608),(1826,1139511323186667673),(1827,1022421581300023446),(1828,262472607915924082622751358980),(1829,1040455772025577607),(1830,227056332455986),(1831,1387137825308483604),(1832,8276168942867201469388755357417534),(1833,7305658333200229924999),(1834,12986944728737727963168),(1835,14610384314611207356482),(1836,104465954168995),(1837,14905446627756328017964),(1838,8043708269823003770934),(1839,139104999669933),(1840,1135026966690889852),(1841,1540340479806816278),(1843,125909249400996),(1844,125907236135081),(1845,9445881521098122952866),(1846,13134568226422474448932),(1847,1148522920823586978),(1848,6715425574331791884309),(1849,7261830578286269596025549368918039),(1850,59243416400319521383055493),(1851,12617964804666367746055),(1852,435612606965043339685143058709363996901382),(1853,1819512527668027438),(1854,8264952076524132671509),(1855,101167217795220),(1856,13134550211474074664996),(1857,810733705034899477),(1858,8412526029114077519893),(1859,3210116312180875042841),(1861,139105000005857),(1862,1148519072331612183),(1863,38085775481313039399632962),(1864,10330320810210796642311),(1865,102266461036706),(1867,76470978287234057325674641),(1868,1031427681043259561),(1869,105015642783906),(1870,9335065912380409225364),(1871,9445872513897727434914),(1872,1405091244346761508305260459532958402015862804),(1873,5131957236223072967631589717713032),(1874,9408978989464277033096),(1875,631425891382860636270382727304),(1876,6678405983748827086872),(1877,1148541065248735328),(1878,257522661221316971963724513287),(1879,56494218272293881969218881507607855110),(1880,1387164214124494893),(1881,9445881513402145546409),(1882,981897982156128310),(1883,8523224525002711048342),(1884,8523224525001905684630),(1885,10847144917140509089798),(1886,8701468188776658409987367395074069),(1887,855785096552456327),(1888,4685909891720541560857),(1890,626454788412605287701530558614),(1891,11363685274753373192237),(1892,1139548706112372898),(1893,1008906931979452512),(1894,15089819494548301324294),(1895,15385052988466640101453),(1897,1012738318503120918144163717124),(1898,1720444885033271343),(1899,549700692219197857197966205078),(1900,115464222261428487344062511),(1901,38053654559603037524551198460439871635),(1902,6789226070776596316262),(1903,139105067114692),(1904,140754468774084),(1905,77380587521260192999424157),(1906,136351724003460),(1908,1116978479696093205),(1910,8264843990133075779605),(1911,31435797993682746101833748),(1912,56826302738953897734586516),(1913,307041169819174324852394311708),(1914,21104029996757999467983707291439710252),(1916,2576175536713622981931604893999150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37aa5b0c57b13c1 0x266c278855d0082 0x131c38787bb02ca 0x26cc2ce893296e7) (w 0x150c2988b731472 0x2d84439859d81fa 0x2d8633483a9125a 0x21cc0998eb9121d)) (q (w 0x25dc5b081290a26 0x25bc460801b1576 0x2d8635e8abb9316 0x206c5bbc3d51db1) (w 0x1b8c1978e3d03ea 0x2ff63be88350f6e 0x144c4398b230b39 0x19a400d83a9125a))) (q (q (w 0x138c4998bfc8b3b 0x21405984089647 0x112c2c1807500fe 0x2a3421189771046) (w 0x115423f855d09da 0x102c2078b591c02 0x150c29881cd1646 0x21cc1bc80fd0262)) (q (w 0x224c2ce81290a26 0x24b419084c70a8e 0x1af44c586690752 0x25bc5b0801b097a) (w 0x243c1838e8c8167 0x2ce059898896c3 0x150c4998a4916e5 0x27ec6f44a498a62)))) (q (q (q (w 0x174a4fdc3d3134e 0x10946614bfd8c1a 0x1b140594c158aba 0x9e431a85b28167) (w 0x314603f8207083e 0x2d0c636c1c1109d 0x29a263cc2e50606 0x29a67348201088e)) (q (w 0x7342c18b8b1dae 0x151c4498c511dca 0x2e2e4c488c10166 0x3296103841f0b65) (w 0x9ca661c6bd1315 0x3b9463c807f040e 0xd9c439812906a6 0xd4459b892e99db))) (q (q (w 0xbfc76b4b37846e 0x3b6c4614d0385f2 0x92459b8273088e 0x3b5a59bc8c11a06) (w 0x107c1398e690462 0x23046818b3700fe 0x340e0bc892e966f 0x80474d87771dad)) (q (w 0x23042c18b37040e 0x112a100cced039a 0x1440578015082e 0xcaa028c92f1186) (w 0x80444945839386 0xd9c43980fd0a8e 0x26241d480b31716 0x1b8c73c42018036))))) (q (q (q (q (w 0x24340e947778f0a 0x2abc3a5832b0802 0x38e43a685430fde 0x1db42ae855b1472) (w 0xd1c46887670ed6 0xea4263866907a6 0x16446a084018612 0x80400d890f125a)) (q (w 0x38ca059c0b31312 0x1d844d487150f6a 0x2cc66142018eb2 0x230e74d8de48167) (w 0x258a059c6c50165 0x2cc4c48b378a72 0xca42c9868a9717 0x164e51c89b30e9a))) (q (q (w 0x26e2661c5171715 0x8e469b835d0d4e 0x704602832e8d4f 0x130413c884b03ca) (w 0x13c4211844b0c72 0x292403f840b16b2 0x131c4b386691d96 0x6c059891d0752)) (q (w 0x1ae40948b8b06d2 0x2ac45c44a499716 0x3a6c14a82911563 0xd6c1ac82190796) (w 0x162467d83070616 0x259c75c866912ba 0xda4459891d0752 0x150c2638a490d72)))) (q (q (q (w 0x6c0598b8b0a62 0x33b62438e8e9493 0x37a44cd8ccb07a6 0x269c3ac89ab1352) (w 0x21a452489050266 0x131c73e891d12b6 0x6c1d480b30642 0x2c4a524c5391986)) (q (w 0x3f40948cf50aae 0x330c43a81c50036 0x2e2c0598a4912ca 0x28044d485e89a6f) (w 0x16c0b4870f0e1a 0x14ac124853703e6 0x155c67a8131098e 0x17a60e2801b01fa))) (q (q (w 0x23144c68eb912f2 0x330c43a89711262 0xd040598a4912ca 0x350669b8b8b06d2) (w 0x2e247008cd10fe5 0x1ac43d2860d003a 0x3afc10c8659063a 0x28b41f389fd13fe)) (q (w 0x3f4498854f0aaa 0x8ac5464cd18036 0xc743d2801d00fe 0x4c41f389ff1d7e) (w 0x92429b8cd119ea 0x131c07e852b1262 0x16241a081c50036 0x334627585c48457)))))) (q (q (q (q (q (w 0x3504353822b12f1 0x25c45c583691a6e 0x29244b28cc310ea 0x38f4384422b8166) (w 0x1a9e1e683d11472 0x26c4387846b090e 0x351428a8b051b86 0x24c411589110266)) (q (w 0x6c07e852b12e2 0x25946618875038a 0x3b2a115c0b31492 0x2e2c115836918a2) (w 0x29a44614a498166 0x2924459836914d3 0x14e40598b8b0456 0xcac09982009493))) (q (q (w 0xc244f08e7d10d2 0x16440598321120a 0x220c00d83a90456 0xb4c1234a499492) (w 0x20ea123c27904ea 0x8641a447778eee 0x292629c8a489a6f 0x35060a5814f0f49)) (q (w 0x131c4c78a95003a 0x398c6b14d539262 0x26a42718d5312f2 0x14dc387870d1402) (w 0x1644263812902c6 0x23145344d5381fa 0x7142958d5306d2 0x8ac00d8cc310ea)))) (q (q (q (w 0x2cc52489651716 0x14dc0148a9494d3 0x14ac10085551442 0x2e2e0998cf50a2a) (w 0x330c43a80fd038a 0x25944988a691222 0x6c11585911492 0x14c438440b38166)) (q (w 0x261c2fa422b8a86 0xd1c2c98766930f 0x19a41d484c70802 0x21ca200c3d30612) (w 0xf84579459393be 0x2926255881e93bf 0x2624534c53913c9 0x31e40158c6c95e7))) (q (q (w 0x4a40d48ee519ea 0x180c74d41a98a9e 0x1974136835f198e 0x108c11c88231c3a) (w 0x103c54684ed12ee 0x4c4591840b16b2 0x24b42c88abb0b3a 0x14c42a186691182)) (q (w 0x6a42b38563103e 0x346c2a78743121e 0x137c27484bd02b2 0x131c2a38893039a) (w 0x6c1d480fd1316 0x9ac130835c84db 0x17ec7348cc71d36 0x9b44b784170d4a))))) (q (q (q (q (w 0x1d0c40f890f0352 0x346c2a785630ace 0x224c0e688c1097a 0xea407e898b0a8e) (w 0xf8c1af41a98036 0x9ae71a889284c3 0x2cc4b186e90351 0x262429c8af31312)) (q (w 0x9b61cd89a68353 0x368a2b3c4b30c89 0x33d41e783d505e2 0xfca2cecc191686) (w 0x14440d446e98dea 0x100609984008deb 0x26a46658ced1335 0x2aee09984c70eb2))) (q (q (w 0x2bce0d480b31b31 0x298e0d4851714c5 0x217a5acc51710d1 0x2aec4d34c6d8a2e) (w 0x298c29c89050802 0x220c37a801b0752 0x145c43a440195e6 0x2aee20081a914c7)) (q (w 0x103424385510d4d 0x2c146e189b10e1e 0x24440998d450a2a 0x6c07e893115e6) (w 0x10044b28abb038a 0x2e2c48846a78dea 0x3f40e286a71b32 0x10044b289311576)))) (q (q (q (w 0x6a4059801b0dea 0x208c22182768167 0x145c43541a98472 0x110e28889048803) (w 0x1a9e21484251b95 0x24ba37ac42317f9 0x366c707810900e2 0x224c038c1450392)) (q (w 0x144c55dc9630a76 0x112c0bd847895e7 0x2a8431c8e9300ae 0x11e66b0827904ea) (w 0x1d6413b89ab0bd9 0x79410b832d05fe 0x39c084892f08f2 0x4a40e48d9b1c1e))) (q (q (w 0x2bcc48783091c0a 0xc8426f853b1126 0x21c46080b30036 0x42628989630b22) (w 0x31444108e05121d 0x11e6289812912c6 0xcb412e802909c5 0x284a2f6ca391402)) (q (w 0x864211860d0b7e 0xd1431ccb510d46 0x17b43b387bb106a 0x4d40e48d9b01ce) (w 0xc241e98e05026e 0x14ec4498abb121e 0x258c2ab892d098e 0x4244b784790a26))))))) (q (q (q (q (q (q (w 0x74c19541098036 0x1d5c1e6839d1d5a 0x3b3c3a684550e8a 0x2cc34284c71472) (w 0x11e62c4801b0612 0x91e2d7858d048d 0x6c18484791a69 0xf44113834c88f3)) (q (w 0x1b643a48425026a 0x19ac1ce8521118e 0x1d347678eb10656 0x2cc34284c71472) (w 0xd362c4801b0612 0x14ac0ba85230e4d 0x1bec1d2839d03f2 0xcac1968003026a))) (q (q (w 0x14ec1848a390bda 0x1ad44c54003898e 0x21cc059810903f3 0x1bee5fe89768213) (w 0x28046748cdf09c5 0xa43c647579472 0x2804674832d09c6 0x131c1a387671472)) (q (w 0x864492478d8612 0x1b0c4b148c78d46 0x2c0a509c0b3124b 0x74c36c8af3881e) (w 0x2cc2ab81f89607 0xc9c1f84b8b9426 0xb0c3c287e10bee 0x36bc41d883504f6)))) (q (q (q (w 0x14dc5168053045a 0x1a1412484c7157e 0x74c40183d30166 0x381409b86cd0e5a) (w 0xc9e00d80f10206 0x20ec5a885371ca1 0x2ff63b6876f155e 0x4dc0e983d3064e)) (q (w 0xc9e270801b1c0a 0x24b405986b51316 0x4244398a3b1426 0x33c44cd4c519716) (w 0x1a8c2df822c98f3 0x330e4d489c916a2 0x15e41c88a3500a1 0x11fc160867902f2))) (q (q (w 0x28b43958695032a 0x1d6473c839b074a 0x2ff455f8cc30ef6 0x14ec449857b125a) (w 0xc2463c81370252 0x262c4b785f909d2 0x92435a85f9194a 0x1b540e9896f01ce)) (q (w 0x31e409b86cd0e5a 0x3c449681030612 0x14629d88930392 0x314402883d303f1) (w 0x28ec1b380b30036 0x2e2c50988730212 0x2afc3968cc280a3 0x1ebc0fa876f0d9a))))) (q (q (q (q (w 0x131c2718a450f6e 0x381409a813707a6 0x7940e3886283f3 0x184c161832d16fa) (w 0x8646618daf0eb2 0xf4c1848249157e 0x15e649686cd0e5a 0x2abc41d8a2f16a1)) (q (w 0x1db43b78a391402 0x115402985790ece 0x1b6420683d3098e 0x92400d81f9081e) (w 0x381409a892d026e 0x18e455f45798a56 0xc3b387bb106a 0x38141e981370af2))) (q (q (w 0x24b405986b51316 0x21cc51d801b1426 0x1445c582490212 0x4260e383f880a3) (w 0x1c3c3dd8e7702c9 0x1b5470646398262 0x3892431c0630e57 0x28be26384e3081e)) (q (w 0x1edc371866b1c49 0x2df25c5c0fd145e 0x13a452c4bfd85d6 0x314626f8a5982b2) (w 0x2d42028c0511426 0x1d5c69a4a139caa 0x131c2ae855b07a6 0x10a412947578612)))) (q (q (q (w 0x33944bb4ca58452 0x28b40e98ca51987 0xc2433b892d098e 0x1440598bd7121e) (w 0x155c4c585550036 0xf2c5184cc78a9e 0x138c3db876f068e 0x2f5c4878309098e)) (q (w 0x155c4c580b30a9e 0x194a66fc01b00a2 0x2bc433a817501aa 0x162423c8ca5079a) (w 0xc240598685098e 0x1d1438f8cc30036 0x10342078de10e96 0x24b429d8cc719be))) (q (q (w 0x243c33b85510aaa 0x2cc2ab898b17ae 0x28b223cc54f00a2 0x4dc09a8b03125a) (w 0x262c5eb890f08f2 0x153c4f285570aaa 0x24b4059801b098e 0x12e44b1447980a2)) (q (w 0x14ec0e488928ceb 0x243c51d80709607 0x224c3b78d0d1987 0x262c4cd853b0f86) (w 0x5147534cc78036 0x331c1b388c1010e 0x22644bb4cdf8166 0x40c36a8ca519db)))))) (q (q (q (q (q (w 0xc2449684c701e2 0x138c290859499e3 0x1d24678832b065a 0x1b8c5008eb10e8e) (w 0x1eec1e583cd07a2 0xc244cd8c790f86 0x331c34c8cdf121e 0x2cc342801b098e)) (q (w 0x14862c9847910e6 0x2c0c6cd83271475 0x262c094892d01ce 0x1c42bc890e8b2b) (w 0x331e4c5853b1126 0x16544c585791475 0x167a2bcc595198e 0x1d643ef8eb10bee))) (q (q (w 0x165618485891aae 0x1864663cdc91415 0x165266fc67719ca 0x131c29b852b09c2) (w 0x40c07880b30d0a 0x2cc66f89770036 0x16564018051125a 0x15e2678c3cd1cb5)) (q (w 0x28ec09b81d30b2a 0x24b407381291b36 0x40444981c90036 0x21c75245958036) (w 0x23044878a3b04ce 0x34d64c78a2c84cf 0x337c4bb834d0f76 0x4dc09a8af30db2)))) (q (q (q (w 0x2cc00d84c704ce 0x1a640948051125a 0x164c29085950af2 0x1e32133c87308f2) (w 0x34221a6c55b07a6 0x1ab223cce8b0caa 0x23043498aa107d2 0x107c12345218cee)) (q (w 0x50c0b6820700f6 0x99c4b78873027e 0x2cc2ab898b17ae 0x1ee4f2854f00a2) (w 0xa4c09fc6071419 0x1ec17189df1542 0x262c29d88930392 0x2304059854f0aae))) (q (q (w 0x99c4b7887300a2 0x2c0c6cd407b93ca 0x14ec66188928287 0x283a0b6c87313ca) (w 0x288c333839b0eee 0x91e1e98309193a 0x14449680b30492 0x4dc03d826712de)) (q (w 0x279400d8e05026a 0x3a4c679407b82da 0x2eca0b6c3bb1542 0x17e40b68b851d26) (w 0x1a3c3028a0a82db 0x1ec4c586770a42 0x144059853b1126 0x1ee4f2826712de))))) (q (q (q (q (w 0x158c40f8ee31479 0x7344608d6f1a36 0x258c02880b304cf 0x38341fa874885c7) (w 0x28e43c18e3d1b4a 0xe9c07e870f0e2a 0x18c70043f58372 0x1d2c1fa816302d2)) (q (w 0x6e407e854508aa 0x3372290c55b0aba 0x153c290884f039e 0xd7a290c893125a) (w 0x18ac74d85798472 0x375c1468dc914d6 0x207c25b85ff0d2e 0x230468d8d6f0ac6))) (q (q (w 0x18c555428d8972 0x11543a58e0107ea 0xd7a1fac1b90a8a 0xc6c1c681b5136a) (w 0x3a6c33c8693078a 0xbe42bc862a871b 0x17fc6e488411bae 0x207c2b1838c8af3)) (q (w 0x29ac74d84b90af2 0xfba1c6c8c1097a 0x11fc1fa45799c1a 0x73c4278533071a) (w 0x148467a8129051a 0x2cc19084b91316 0x258c07e8051125a 0xb8c44981b90036)))) (q (q (q (w 0x374149438d80f6 0x3a6c1af865d0636 0x243c628838c8b27 0x12dc5cc438d80f6) (w 0x210c77086790956 0xcba23cce8b08f2 0x28e450089331d5e 0x14419084788957)) (q (w 0xb8c4b180b312de 0x1a3a171c01b071a 0xe3630284170a96 0xb8e03d8c5105c5) (w 0x146c25bc4871de5 0x70440f8515160a 0x161442784b1094a 0x24b4342854f19ba))) (q (q (w 0x12964b181cd0306 0xfb43e186e3134d 0x3f46e1899b18f2 0x35121f6c1330612) (w 0xc240dc8ce91632 0xfb407e84a48963 0x269a252c4b11126 0xf4451c8749074a)) (q (w 0x26c43878a2d079a 0x71466a85958aaa 0x4cc1f684a50c0f 0x14449680b305c6) (w 0x14600d807b01fa 0x58c3878ef318b1 0x14435f80b280f7 0xd363ab834c85c7)))))))) (q (q (q (q (q (q (q (w 0x145c43b47578266 0x1e361b48eb88eef 0x17b4660883518b9 0x26fa420c86110d6) (w 0x2792421cd911542 0x26d600d80fd0aae 0x39f2581c3731975 0x2cc1908b030a22)) (q (w 0x17025d9c01b00a2 0x36644844c598fde 0x31e628b805098bb 0x4dc19382470801) (w 0x31e46d4885f1c0a 0xb8c02880b30492 0x6c07e886101e2 0x220a193cbb3136a))) (q (q (w 0x366422144019b52 0x26d43ab83ec936b 0xb8c342801b13ca 0x2cc0288401064e) (w 0x2ece6d48c6c8eaf 0x28bc5fc839b0e31 0x28043e888390d26 0x26a455786790dc6)) (q (w 0x2a6472e87c30f76 0x210c21184390862 0x35542fc85ff120e 0x228c263855719ea) (w 0x2e6468447199b52 0x327477086550cf2 0x17a4483816d071a 0x228c440871918ba)))) (q (q (q (w 0x14ec20086851b52 0x1441718bb3038a 0x6c19387570166 0x17a628b886c82db) (w 0x8b2636c4231085 0x1f0c557876f1072 0x1b543978c6d1532 0x216442a884115e6)) (q (w 0x131c2f4866506e6 0xfb4184853b0492 0x4d409b83d30aae 0x2bcc724422d9c0a) (w 0x381409a8137098e 0x2afc71b8ac68bd3 0xc3b387bb106a 0x92426380530bd2))) (q (q (w 0x2cc0288401064e 0x381409b83d30aae 0x8b40b6801b0eae 0x6c200875702da) (w 0xc9c17180b300a2 0x15bc2bb8eb482db 0x10065508692845b 0x1d5e6428d6d1461)) (q (w 0x312c1164c6d8cee 0x31e633b88a318da 0x1441718d991226 0x35b2661c16d0166) (w 0x153c3ab4cdd87d2 0x5b43bb47578cee 0x21645534ce980a2 0x216433b8400954f))))) (q (q (q (q (w 0x15dc1c68d668803 0x10041f48cfd0ade 0x145c55388548803 0x2cc4f2853b19d2) (w 0x181a674c2e300a2 0xfb407e83411106 0x33ce58a86078266 0x138c28e84b71995)) (q (w 0x1d9c3b68a01155e 0x33cc51883cb1bd2 0xfb4258854f0c0e 0xd044418ce901fa) (w 0x6c263816d1986 0xb8c02880b30d0a 0x5b60ee8d088167 0x1f0c34986e304d9))) (q (q (w 0x26c2136c4c709de 0x153c35683cb0afe 0x32ba136c67704da 0x2b7427742e3926e) (w 0x24de09b8ca4896f 0x138434b85ef1029 0x125424b8390902b 0x26ac16643918c52)) (q (w 0x1aac24a8a30859b 0x70c57a46298cee 0x28e43f082a495bb 0x2bd60e18d7c854b) (w 0x279c54649939326 0x14ac5f1853704ba 0x292a4f3c0fd098e 0x7b45104ca58c9e)))) (q (q (q (w 0x330e3b388071472 0xcba674cdef1335 0x1f8c4094d458736 0x1ece3db87b30dc6) (w 0x4cc1848cc30691 0x1f842f788129987 0x1f0c3dd86970dc6 0x26726a9c4c709de)) (q (w 0x18346574d6182f2 0xe0c29181749ac7 0xc3406a87890656 0x2804271825d0826) (w 0x1f0c3dd806500c2 0x33a410085370a56 0x3f42ab84c709de 0x1f0c371832e81ab))) (q (q (w 0x7b46a9899b0736 0xcbc45488128403 0xe0e2ad845484bb 0xfa4548813f1749) (w 0x3f4661413f9462 0x134210844a8a47 0x2c9414948a98012 0x330e11f8592964b)) (q (w 0x166c2714d539542 0x366e58c81649adf 0x83a6e4c51710b5 0x186c3214dd78566) (w 0x379605682929bc7 0x12da6f7cb8f0b5d 0x37fa6fac137043e 0x90418e892f00fa)))))) (q (q (q (q (q (w 0x37ba6fdc35d06b2 0x213a6f7c41f0226 0x24ba6ffc0e71ae2 0x8342d74e0380e6) (w 0x81c68f4e0f883e 0x2ad42644e17883e 0x1dac3f087390fde 0xc240f685890ece)) (q (w 0x1f8452d88129c3b 0x8fc5924e339472 0x12a461e4b2586be 0x5f40bc8095103e) (w 0x148a254c1950336 0x12f472145238442 0x346668c88f29c6f 0xcba71ccb19065d))) (q (q (w 0x1eec37189330b36 0x18047594e438f86 0x2a6e20b8a9a9cb7 0x19926f1c4a71bc5) (w 0x2a6272ec51706ea 0x10c44df4e639ca2 0x230433c881f1ccb 0xa4a734ca3d0d26)) (q (w 0x32bc30e861b08c6 0x180432a86790cf6 0x39de34b86930bfe 0x26fc33c84311b8d) (w 0x1a5c45985ff0d26 0x39a673485111cee 0x39de30c861b1775 0x35a273cce9b1649)))) (q (q (q (w 0x227c47d8e898c32 0x3a3630082929d17 0x195433d8c2b0d2e 0xf841494e8f8d26) (w 0x22645a486011d2b 0x3042254c6398c6 0x3a2442984c10b26 0x77c69688c88183)) (q (w 0x4a420580c103c2 0x5a40b184e300b6 0x1d8438a87b515ea 0x131c0f680fd065e) (w 0x1a3a060ce8b038a 0x18f42598e770cf2 0x214e30082ad0c8a 0x3044b388b31d11))) (q (q (w 0x306288839b10a6 0x2fb443c8e55145d 0x27243da87d71532 0x33d43ac87611352) (w 0x131c0f680fd065e 0x4a46a948538aae 0x71429d8cf510fe 0x174a43cc89f0aae)) (q (w 0x187411f83f915da 0x2bbc75e8aa10f06 0x2bb62ab81c50736 0x14ec43c83c310fd) (w 0x214c44f88f315da 0x112a43cc39b038a 0x4a402d85930b96 0x146c0dc8b7302d2))))) (q (q (q (q (w 0x18bc5508dc71116 0x24742da861d0c36 0x17fc300895f1166 0x130457387d48b97) (w 0x1c540b480671096 0xcbc51c877d0ec2 0x2b9e17d87d490ff 0x212c44584c11542)) (q (w 0xe6c43f81c10372 0xae423e487f9166 0x19ec6e383c50966 0x172c550868f0cf2) (w 0x103443f861d0c36 0x1c543da84e30816 0x7b419787611472 0x21e44768e7d1166))) (q (q (w 0x145c1cd84c70182 0x110460440c18a22 0x35a415ccacf06a2 0x20f22e5c6191132) (w 0xb9417d87850212 0x110454c87d50f86 0x187411f85d30846 0x21dc29d88551542)) (q (w 0x3044f288590b96 0x131c28b86651cba 0x71442940c18736 0x153c71385208213) (w 0x4244b1845309da 0x103c2068cdf1316 0x1c543da84e30816 0xcbc3ac87611352)))) (q (q (q (w 0x1a1426384df01fa 0x7b4496897d0b6a 0x1804156863c88a7 0xf0c0a28cc290a7) (w 0x230429d88931542 0x21fe17d892a90f3 0x71c42780830982 0x72418483d31062)) (q (w 0x21e4449890f1542 0x337c4c589e50a76 0x23dc0f6845310e6 0x20e1cd80c11182) (w 0x4a455083c31985 0x14ec2ab8cf5111a 0x256c2e581c512e6 0x144472e8e8510d6))) (q (q (w 0x25bc45a85170cca 0x2c92041ce690106 0x8fc1a782930cf6 0x23040a28e9b0b26) (w 0x3144439853b1126 0x30635f86c312c6 0x5140e48e9b1bf5 0x14ec44980c11182)) (q (w 0x1b0c4b18c5110e6 0x26440f40c18d7e 0x114e0ca819b02fa 0x186c31f82af0335) (w 0x18040e48453094e 0x3144439853b1126 0x90469c85d08b97 0x44c6d588210872))))))) (q (q (q (q (q (q (w 0x224c06085cb02de 0x258c62888730a76 0x398a060c6bf0d86 0x1b643ac89a91392) (w 0xc242638af3065a 0x155c1e988d1026a 0x5e403e8e028227 0x44c073819502e2)) (q (w 0x37d409485370392 0xddc18483d311a2 0x25f426380c1121e 0x224c2ab81ed125a) (w 0x262c62888730a76 0x25bc36189630d6a 0x30604186bf11ee 0x14dc0e38dff0225))) (q (q (w 0x7246fa88310252 0xddc18483d311a2 0x3041cd8879121e 0x14ec4498c5110e6) (w 0x258c4c581ed0aae 0x25f449688f712de 0x20c35f86c30d6a 0x1ad466f4083898e)) (q (w 0x5be30d8ce08183 0x38922e5c2d30c79 0x1eec2078163131e 0x16247198a4b0e1e) (w 0x3f40e281ed0baa 0x24d443b897312f6 0x1bc431ec4c7130a 0x21e635f866506d6)))) (q (q (q (w 0xdd231ec5170c79 0x18f4576ca550a2e 0x257231ec6bf10f2 0x1bc458a48798a22) (w 0x18f635f80830c7a 0x1afc31e86f111f5 0x16044c9884c8c7b 0x1bc624d84a70982)) (q (w 0x3a6c1af82dd1591 0x1ecc517484d8526 0x22dc23185d508fe 0x213407e88a51176) (w 0x71467a81290de2 0x1a723d9c55701fa 0x27245a98a990b7e 0x190c3ef82e51352))) (q (q (w 0xa4c25386230b42 0x21646b385d50b12 0x131c0f687b310da 0x129c42647b38aae) (w 0x3543cf8129114b 0x25ac45a892110d6 0x199c33c867b0f66 0x17bc30085ff0cb2)) (q (w 0xdac29d86970d26 0x36ca3cfc6bf0cca 0x2044727830d0616 0x1f9c3ef82c10dc6) (w 0x199c33d85a10526 0x1a5c34985ef0c02 0x38cc5258639081e 0x257c0f685d50b12))))) (q (q (q (q (w 0x256c4ae891d1166 0x144407e86bf098e 0x18f4041879f13ca 0x175470e8dec8f3f) (w 0x1afc72e47b387a6 0x1afc3cf8e5c9023 0x1bc4094884c8f3f 0x7142ab889f19ea)) (q (w 0x13843f2859e8de3 0x18042ff86f11d7a 0x19e433d86970bde 0x23b42ab86930cb2) (w 0xd043328a750a22 0x16242ea88f30d7e 0x1e7c47788f11cba 0x167e35f80830c7a))) (q (q (w 0x1884550853b111d 0x18f64bd88b71ad2 0x2a84378c6211ad1 0x3f4741887710b2) (w 0x16843f386e3065e 0x180431e85d50b12 0x18f60f6839b0bde 0x1ed44c78a2f02c5)) (q (w 0x1d643b089a90e2a 0x21dc07e81c5065e 0x19dc4c2893512f6 0x131c0f6863d0d1e) (w 0x14ec446463d8736 0x22d44b98cd91542 0x1afc332836b0c7a 0x2a841e186f08c7b)))) (q (q (q (w 0x1e7e2ea8e6c8de3 0x1a3c3af85ef0fc6 0x256a446c1ed065e 0x3f443c888d12da) (w 0x1afc58a89e50cee 0x167c1cd80830c7a 0x14ac3538a988c7b 0x131c3ef89a90a6e)) (q (w 0x1e7a447c0f10206 0x7b4446888f17ee 0x22d6084886f10c2 0x26a439c89750271) (w 0x1d643af840f061a 0xcbc1008a4b19f6 0x21840f68557098e 0xb742e549358212))) (q (q (w 0x223c2708aa28b97 0x22d4333893512db 0x21b443785d50b12 0xd0435f866506d6) (w 0x22d61cd810910c2 0x4b4255870f13cd 0x3a1406a81c50262 0x2484332836b10d6)) (q (w 0x14ec45a896912d6 0xe6c35f84c70aae 0xd7c1e58a1881ab 0x128c100812902be) (w 0xa5410c83c50306 0x30a4236825f04b2 0x2f6436a87c91006 0x18e4186830b1c26)))))) (q (q (q (q (q (w 0x33ec4d487390fc6 0x1d7c51c83fb081e 0x1964333867b0eb2 0x1624446832f1496) (w 0x1a1426381ed0baa 0x256a0afc0fd0736 0x279443c815f0a22 0x1afc041863d01aa)) (q (w 0x2ae206ac8110b3e 0x2eaa0afc89f0de2 0x2c3c3e887bf0fde 0x131c5788007151a) (w 0x7bc2078a4a84bf 0x4c4096853704be 0x17542638cf50a56 0x10a42e2425f8b12))) (q (q (w 0xbb4614821d0daa 0x1fc41f983f9079e 0x3b407d8ebd0f06 0x57c47d855704be) (w 0x29d428888ed038a 0xe6c35f83410cca 0x16242ea88e711e6 0x295450e837482bf)) (q (w 0x128e5288b2a878b 0x18e61e98a7907e6 0x23ec3e68a570f9d 0x23bc478815f078a) (w 0x356041859f01aa 0x28f40afca0b17ad 0x296c3cf43c58d6a 0x167e197875f0fc6)))) (q (q (q (w 0x37ca1e2c0d50789 0x35446083c50de2 0x3544c586750d6a 0x14dc3dd85e6878b) (w 0x38cc525852b0262 0x131c07e81c519ea 0x179e2c485d503da 0x14ac3f18bcb0f3d)) (q (w 0xba4186832d0ebe 0x103420783a5073a 0x17542c481ed1496 0x2f7c4c7859f05d3) (w 0x80439a87bb0fd6 0x7b434284c71c66 0x155c2f385890baa 0x80444788148403))) (q (q (w 0x8062ea892d12fa 0x1b5410e8c2916a5 0x393c590839d061a 0x1e7c3f386e3065e) (w 0x292c20786970bde 0x7b43dd89750b12 0x17542638e330e6a 0x167e496897d13ca)) (q (w 0x167c2f3c0fd1885 0xa2a100c20112c6 0xa4410e86d51852 0xe941ce8131025a) (w 0x7140848cf50a56 0x292c206840f0aae 0x17542c484c703da 0x204c2958bca8213))))) (q (q (q (q (w 0xba439a8a390fc2 0x1a1454c898f008e 0x131c0f68a4b081a 0x8761d285d50b12) (w 0x1ffc5ef830d1669 0x1b8c15287ef065a 0x7b43e187bb0f7e 0x1a2145c5890baa)) (q (w 0x1bac53883f9038e 0x19bc5168bcb179a 0x1f8c3be8cfb0f3e 0x1d7c51c830d0e72) (w 0x874023832f0272 0x1a141458a99131e 0x7b4525840d081e 0x4242ea8589098e))) (q (q (w 0xa4460a8bca80d3 0xcbc7278813073a 0x1eec29586e30fc2 0x1034034899b0f86) (w 0x7b434284c71496 0x25b42ab85890baa 0x25f4361896300d3 0x1a2084c5d5125a)) (q (w 0x1a62ea892d12fa 0xa5412c8e9b197d 0x3804401846d17a2 0x4e62ea81ed0252) (w 0x153c10ec1b71a35 0xdf409c899b02c6 0x2304496868502b2 0x131c525840d081e)))) (q (q (q (w 0x7b43cf85d50b12 0x1f8c38a89e511ee 0x1d7c3b089a90e72 0xe6c0f6832f0eb2) (w 0x424100806912c6 0x20c4bb8341078a 0x179c06a88f712de 0xd041e2806912c6)) (q (w 0x3544bb896f11ee 0x14ac6ab40698106 0x2914196840d0eb2 0x42618484c715e6) (w 0x353c1768a7b1d61 0x35344f281090206 0xc241108e1d126e 0x1754034890f0a46))) (q (q (w 0x23dc4b7897703da 0x20c06a897d125a 0xaac3224069898e 0x16ac6fe85ad088a) (w 0x3560dc888a8107 0x19dc5068c851541 0x357c03441098bf2 0xd5c0a2837c8273)) (q (w 0x172c32e8e9b06be 0x288c1e18aa11bfa 0x23042fc853b1126 0x37f415585ac8403) (w 0xa9632a8c9c8517 0x17e44b18e370516 0x80603481390402 0x288c1e182a51bf9))))))))) (q (q (q (q (q (q (q (q (w 0x12c44f2428b8bf2 0x243c14588930a76 0x4e447b80690402 0xa2e33c86948403) (w 0x18343d789c90d39 0x16b42058dbd09c6 0x19543338dfd0b56 0x17e41458a350d2a)) (q (w 0x2d92152c6b51316 0x5640e28cf506fa 0x18fc0be8a3485d3 0xb4c16d82dd142a) (w 0x21cc0a2835f078b 0x37f432e8e9b05d2 0x131c15283c31542 0x224c2ab88c10bf2))) (q (q (w 0x258c35a898b0a76 0x1cc02c42a58d86 0x5e40d9840306a2 0x26742488497092a) (w 0x37bc2298d3b1b7a 0x23046fe85ab0b5a 0xa2c51a81c9028a 0x195434a42e98bf2)) (q (w 0x39c2fc82e908a7 0x14ec44980fd10e6 0x23dc3618963054a 0x3a6c1e28dda85d3) (w 0xba41e18aa11bfa 0x3f443981450392 0x23042fc82a501ce 0x1b0c4b1853b1126)))) (q (q (q (w 0x86437a42a591ee 0x2a7c4638a9885d3 0x1d9c3dd88351bda 0x83a1e2c3d30aae) (w 0x1cc177892f1ac2 0x7240b88d3b00fa 0x4d41e285ed01ce 0x38146fa88730252)) (q (w 0x243c1bb83090c0e 0x155c29d8893054a 0x1b0c35a89631316 0x25f449688f70402) (w 0x131c03485910272 0x15dc625877880d3 0x1afc33b8bd70ade 0x19ec452877880e7))) (q (q (w 0x180444d86590cf2 0x2cec4c7407d8bfe 0x3f42638b8b0656 0x7cc7218a8c8273) (w 0x21345918449081e 0x1a1409c83070c96 0x4c4094852b0682 0x14dc07e81c519ea)) (q (w 0x330c46d4171898e 0xe6c55083bb02e2 0x2374300807d0d26 0x14ec43e88cf1136) (w 0x3f40e28cf50252 0x30ac0b888da80fb 0x19ec1cd8aa10786 0x1f434786970caa))))) (q (q (q (q (w 0x238c368853b10fa 0x23742748dc900e6 0x1ce35f88cf1136 0x1cc46686071b91) (w 0x357c46c88dd1196 0x1a446f851111ae 0x1a741e7829080d3 0xf8473740738d42)) (q (w 0x183410c85d280fb 0x2cac351842314ee 0x1dbc4d489c91532 0xf4c2ab87b70f5e) (w 0x19ec615829282e3 0x3a6c0d941f38caa 0xa9628b8d668403 0xdde3498b491541))) (q (q (w 0xb8e32a866705c5 0x16021ddce9b101d 0x70460343c5893a 0x1eec4ba446d80ce) (w 0x19ec53944958e6a 0x148e3a58e0c892f 0x167e098806119d1 0x370a2e5c7b904ad)) (q (w 0x2ad472445e7838a 0x1f845d6898f121a 0x1df44d589a914ba 0x162426383f10ef6) (w 0x19d603081668c7b 0x1c22347c56f0fb1 0x125c34b46d18616 0x98224bcaa10d26)))) (q (q (q (w 0xc6c56546eb847e 0xa4a37ace9b0526 0x1294487473593be 0x1adc4be89e50972) (w 0x13ec19744b992c6 0x128e2518acc8ef3 0x38e071852709b9 0x272451c8b2b0655)) (q (w 0x13761f8877b0efa 0xc6c55680e30731 0x1ee618a8ab68a4f 0x2a8a3e4c3611d6d) (w 0x73c3ce47d98baa 0x5b60f1816c8f3b 0x249a3f8c6c31c6d 0x2184082480f87fe))) (q (q (w 0x20464308dde820b 0x19ca409c3fd1b41 0x1ad44e3467387fa 0x21e66328ef0902b) (w 0x2aa2378c6b50de1 0xfec54a487d9cfe 0x223e1fe8dea911b 0x1a9a1c8c6250721)) (q (w 0x1acc63146a787fa 0x42635a8108914b 0x303245ac3011b71 0xf5c60948c78cb2) (w 0x239e0428ea2919f 0x1322486c6b5154d 0xff472844c983da 0x12a60e584a89243)))))) (q (q (q (q (q (w 0x388a364cbed0d91 0xf0451246f98df2 0xa4c2238ba8924f 0xadc1098c65062e) (w 0x139c2d48cd30012 0xce432c86950cbe 0x16a61e0811f067e 0x19ca49acb4b1769)) (q (w 0x72c5df46738082 0x25ae2ea8e1c92d3 0x248245ac4af1169 0x1acc200492197da) (w 0x25b62638a8c8803 0x1a24bacb5b1971 0x39945dd49939922 0x1a145898c5f182e))) (q (q (w 0x14ec44b83c11192 0x2b424cec51112ce 0x78c45248a99152 0x2b0460448a59b2e) (w 0x229454882d905aa 0x18646cb889903c6 0x1d8c6b642d98d66 0xb644ce47639462)) (q (w 0x103c37c42d980d2 0x3b3c4d58a5d0852 0x1c3c3868b050a2a 0x179c66a81c50aa2) (w 0x1ddc58a81330baa 0x14ec71846f992e6 0x1be43428b13162a 0x220c4bd88e31226)))) (q (q (q (w 0x3a7c1168e6a8df3 0x228c35986771862 0x28c41708d6c845b 0x22dc2f3854f1b02) (w 0x2296359867712ba 0x1c3451889ab169d 0x4cc2f38cd50a9e 0x28cc750888a933b)) (q (w 0x131c2c485d51dde 0x8844ce895f0cee 0x153c09f49e78d66 0x28cc44581b91b86) (w 0x267445989e712b6 0x19dc44188a50442 0x8b611685110d66 0x1acc29d8a3310a9))) (q (q (w 0x8b611689e50cee 0x2fc45d6840f1651 0x29741e588d91a66 0x4fc3f089ab1352) (w 0x16ec387870d1462 0x153c2a88b050b7a 0x179c0e2899d19aa 0x226c46e8677098e)) (q (w 0x144446b413f8266 0x233442d813f0b7b 0x1acc441822d11b6 0x1a416c89930df2) (w 0x8b61f08c3e827f 0x204a09fc517027d 0x2f8c5a885810902 0x20e438b8a850fae))))) (q (q (q (q (w 0xb662ab883b106e 0xb6417186bf18f5 0x7142cf8cf5025a 0x145c482885f0aae) (w 0x288a16cc5b50a22 0x97c48383c10d7e 0x242c2ab8883038a 0xb6448487650642)) (q (w 0x97c53a8cba84bf 0x17e468a425f8642 0x97e12f844285b3 0x10c462b88a91bc5) (w 0x305c62f8dc7094e 0xf8665d86bf0a22 0x156c4d58729111d 0x370c243840d0e1a))) (q (q (w 0x6e467c8e871376 0x222a37cc13307a6 0x137c4ad86f907c2 0x3814288895f0b6a) (w 0x105c5cc46f98266 0x5bc65a8cb10cf2 0x1afc65d85f905b2 0x97c37c87298b1a)) (q (w 0x266c28e82828df3 0x3b3c5578ab50d36 0x14c3b3876d0fc2 0x8842c485d50696) (w 0x131c4ae895f12b6 0x14440998e0507a6 0xb5c14942838d0a 0xd2a34dc6450c76)))) (q (q (q (w 0x25744af8221100e 0x16440998e0507a6 0x220c37c82830a22 0x305c152428384be) (w 0x28b423f86bf18be 0x138c42a840f0db2 0xa9643784c70a76 0x4d4152872910d5)) (q (w 0x21a47028171026e 0x220c26385110a2e 0xc3c1c28a8a82e3 0x7bc0f486d50e8e) (w 0xb942f7863d16a6 0x183430887d50c76 0x381409b81350086 0x88435f83d30aae))) (q (q (w 0x129c43485d50b12 0x21b4437886b1ace 0x1afc62f8c170a2e 0x14ec4f240438a22) (w 0x220c02182a590aa 0x97c14181710a2e 0x10e034813f1326 0x19542538d830d35)) (q (w 0x1a445c28d6702e3 0x21641e08c5f182e 0x97e2fc86bf0a2e 0xa0c28b8043054a) (w 0x10e034813f1326 0x23340998e050b79 0x10c6e486bf168e 0x2b1a021c13f00d2))))))) (q (q (q (q (q (q (w 0x26a44e486d91242 0x23443bd8137026a 0x31e209fc3d307e2 0xda448983690d66) (w 0x15ec4da42839976 0xa0c02142a58d82 0x288447987408507 0x220c2ec859b0fee)) (q (w 0x22421c2c40d0682 0xe1405988bb1086 0x16d4124853b0a2a 0x108c2f385510aaa) (w 0x1c3c51c81c5160a 0x23ba1c2c13319aa 0x9b6099897304da 0x14561848e4d0c0d))) (q (q (w 0xa0c021838504d9 0x28c416f8d6c84db 0x22cc1f686770a9e 0x23ea16fc8ed12ce) (w 0x26741c2c98519e6 0x163421185d10432 0xb7c0e2826d160a 0x259a136c0430506)) (q (w 0xb7e4c288fb0c0e 0xa0c13685bd8d66 0x1acc1bb885484db 0x2164434853b0cee) (w 0x10c1b9826d10ee 0x1456263851484db 0x23c44ce85bb0035 0x1c3428a88fb11e6)))) (q (q (q (w 0x4cc0e28cd5160a 0x22cc3ab83ec8a2b 0x16f428a88ed12ce 0x14ec48688548a2b) (w 0x9b428a887710d2 0x9b6141804306e6 0x9b216fca5505bd 0xb7c3bb426d8a22)) (q (w 0xa0c1368a550a22 0x1a5c33d8e8c84db 0x190a141caa10d26 0x3ad216fc4a70c46) (w 0x1a4c51e83738cf2 0x192c2078b228a2b 0x14ac721813912da 0x33d409884c70a6e))) (q (q (w 0xdca09cc557038a 0x4e44838c9d071a 0xbe416f85150736 0x1afc38c8c5d0506) (w 0x220c29d81c51102 0x36a448580b31146 0x4e46d489048273 0x4e46d488e48273)) (q (w 0x9b40218bb3054a 0x17942f186528273 0xfb46f4834d0ede 0x220c1e984c70612) (w 0x1f340998e050682 0xa9634281331c0a 0x7e42cd844d0225 0x155c1a088830bd2))))) (q (q (q (q (w 0x91a089ce05026e 0xd0444182490d7e 0x16ec43641f990d6 0x1eec4208a9f1532) (w 0x2cc08980030ece 0xf4c12484c710de 0x155c18483411106 0x2c0c7028135026e)) (q (w 0x17b46b7832c8167 0x1f0c3dd86e31402 0xa9405989e4848f 0x1f3c021826d0272) (w 0x2ce1368139054a 0x2cc09cc36f1975 0x10cc22540438086 0x9b63bd83ee8167))) (q (q (w 0x3b92152c6a70b89 0x75c4c5434d8122 0x14620ebc9171046 0xdce02184e909be) (w 0x33d470b852112dd 0x224c0948ee50372 0x23044c582670b26 0x243c11c84bd14d6)) (q (w 0x21cc4be86c3094a 0x3a2402183730af6 0x243c25e8a6b1182 0x21cc4be86c3094a) (w 0xe3602183730af6 0x73c427853307e9 0x13b40948425051a 0x131c2908e4319ea)))) (q (q (q (w 0x12944878051125a 0x6e44bb857b12fa 0x1b0c1338893074e 0x10c47b887300d2) (w 0xa3423c896e851b 0x1a41b986c304ce 0x12e44c542678086 0xdcc2bd838d04ce)) (q (w 0x99e02188f700d2 0x31f2146c65906bd 0x10c55d43738ac6 0x144c133806906ce) (w 0x3044c5436784ce 0x243c47b82490226 0x25f4034805106ce 0x34d21c6c04312c6))) (q (q (w 0x24dc57986d9048e 0x390a1f6c4c70612 0xfbe26384ef1456 0x153c1faccdb0505) (w 0x25f402888c107de 0x4d435a86770086 0x25dc089898b07da 0x144124892d071a)) (q (w 0x14ec449897d00d2 0x23dc1b3890f12c6 0x16ec37d41138086 0x2afc35184230432) (w 0x91c3b388351532 0xc2449684c70006 0x4d409b855707a6 0x25f402882491c0a)))))) (q (q (q (q (q (w 0x34c44c540038086 0x44c4b780690006 0x23dc1b3890f12c6 0x144c13340038086) (w 0x152c34a40038006 0x37ca089c4e30816 0x10c00182479c8a 0x137c27489630a32)) (q (w 0x2c1a133c043121e 0x2a4474743678d0a 0x1b0c18a88c10dd6 0x1c5c5f18006871b) (w 0x3162003c7b70f5e 0x1a9c22a87bf0c1e 0x138c20786d912da 0x17542a28533000e))) (q (q (w 0x131c1c689770b12 0x243c190892d12fa 0x4b409488df0b3e 0x262c1b3889319ea) (w 0x10c001826710e6 0x30fc6c48122800f 0x2e1c5278d3f123e 0xc54460812903ee)) (q (w 0x258454841f786c2 0x13bc3e187310e2e 0xd8402188c1098e 0x3a6c0fb438d8006) (w 0x1c1f58a6b071a 0xc46084df0d0a 0x99c25e86c3121e 0x224a003c04310e6)))) (q (q (q (w 0x7de43981b906ce 0x2fc0c480890af1 0x1c4c38a86f70f06 0x128403382f302d2) (w 0x1d2c0e787ad109e 0x25f42a285850e82 0x237c044c57b125a 0x153c43984bd0d86)) (q (w 0xd9c449855b0aba 0x99c4c581f7000e 0x3b92003c0430006 0x3b1411882f91baa) (w 0x6261b088c11522 0x293c06c8399187d 0x247c5ae8123170e 0x3a6c75f81891a7e))) (q (q (w 0xd9c003836114d6 0x243c18a88c109be 0x12f436180030086 0x99c2bd89e104ce) (w 0xa4c32a8d82800f 0xb5c5488b8516de 0x3663f885f90c76 0x230425e800712de)) (q (w 0x99c36180030086 0xa4c33d8526800f 0x1bac6c18a911d36 0x3b5a091c3150b1a) (w 0x23420c4ce9b16f6 0x21cc4c5813307a6 0x1ea0e7c043000e 0x12f40fb806b0112))))) (q (q (q (q (w 0x25f426386850d86 0x38144b18003125a 0x153c00388730266 0x262c0e7855b0aba) (w 0x12f406c406b8086 0x258c00188c10d86 0x21cc4c581331c0a 0x10c035896f000e)) (q (w 0x11fc00e8e4880d7 0x17fc254881f0136 0x196434a86350c02 0x2e9c0be833d17d6) (w 0x24b44be819b032a 0x45403dc1c90782 0x14ec09a81371126 0x1ac4c580031c0a))) (q (q (w 0x279400380430b22 0x24ba044c06b02b2 0x265c51288791752 0x224c08a809b8782) (w 0x21c28989630a76 0x10c001808906da 0x199c507408980d6 0x44c3d786951392)) (q (w 0x262c0038557098e 0xf04044896f0bf2 0x10c6f980430006 0x1e035815913ca) (w 0x39aa035cc4f0b89 0x1ad474f8c311416 0x1c044c6771182 0x17da001c0430006)))) (q (q (q (w 0x8b444c40079006 0x10e35a86771692 0x315c6f182d30485 0x44e25183f281b3) (w 0x4d60df81c510a9 0x73e00480d9001d 0x3ad40fbcd871c09 0x3dc07d88831776)) (q (w 0x99e026844a845b 0x10842188c5701b2 0x28b206cc4a7039e 0x220c6c38e011216) (w 0x30420e7c0f701f6 0x3af42ea87e509c2 0x233448389090aae 0xdb607389131216))) (q (q (w 0x25cc2ea858913f1 0x3814471898512f6 0x11fc06c81cf06da 0xf0462f8c17045a) (w 0x220c19084df0d0a 0x7dc44b41cf8d7e 0x3dc07d88831102 0x360c311829283ef)) (q (w 0x5c21b6c6550c76 0x8b45b785f9170a 0xf0462f8c17039e 0x5c635f832103ee) (w 0x7c06c82a310d9 0x4146b3840f03de 0x137c0c18c5f182e 0x21ac42d86bf0642)))))))) (q (q (q (q (q (w 0x36429d885481b3 0x366702813701a2 0x6fc31c839b0d2d 0x97c43688550442) (w 0x155c06c87290bf2 0x5c453a885b10ee 0x13ba06cc6bf0642 0x3b3c55786a70ab6)) (q (w 0x1f041a587670eda 0xf844ae82210baa 0x257c26384df12b6 0x2e141b6410587a6) (w 0x129c08285f916de 0xf0462f8c171b8e 0x259c07d80ed0266 0x21a42218eed11ae))) (q (q (w 0x228a06cc6bf01b2 0x22cc46488591d82 0x94a06cccbb01b2 0x4160998ba30c9e) (w 0xc034899301b1 0x19c0e0870081b3 0x36628b80d882e3 0xb9c17683810769)) (q (w 0x73e0e2892907e6 0x1b5410c8c2904ad 0x4a40ae813106be 0x66c56e8c3482bb) (w 0x57427787c30e2e 0x24b44be80e7174e 0x2f3a0fbc1e511be 0x38a456e85810c1e)))) (q (q (q (w 0x14ac29b87170fa2 0x131c27787c31352 0x25dc0ae81c50aae 0x230426f84e90246) (w 0xf2c39d80ed01f6 0xf4c4878315079e 0x3af43c18839039e 0x23dc342855701ee)) (q (w 0x24b400185f901fa 0x7dc1068ee512fa 0xf4c1e7890f062a 0x2f240f281cf0796) (w 0x1e0c39d88390782 0x3dc0768ebd11ee 0x21cc77480fb01fa 0xc07384c70d0a))) (q (q (w 0x48e2ab88df12fa 0x34403480e700f5 0xf4c46881370006 0x91c4878df30aae) (w 0x258c4c5812300d2 0xb942e5407b81b2 0x10b431f82191532 0x1e1c23f839118ae)) (q (w 0x175c54d87f5103e 0x17e42c885b50b1a 0xb94254415d946a 0x1cf46808257109e) (w 0x16dc351883b0f0a 0x5744bb82211a2e 0x4a400180e7098e 0x155c1e988d1026e))))) (q (q (w 0x17e4145890f0392 0x2a6c0b7881e82bb 0x7262fc828b0b1a 0x88412d8b2d0e65) (w 0x7c0ae81c912ee 0x60c1e08811004a 0x4dc19081590006 0x243c2ab83d311a2)) (q (w 0x1ec29d8893048e 0x258c4c5812300d2 0x112a012c0d911be 0x2e9203dc16700b6) (w 0x2a2430f862108c6 0xd98d66 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139094060081172),(2,8412530502476195242009),(3,1837536825003573292),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,6235476935654773530676),(18,9372085523306754269269),(21,7674638256168252850309),(22,140204444147881),(26,136904298651817),(33,1148557008704020642),(40,9150346227178059522133),(41,38387232159450403762200638),(52,1139509673046237269),(53,11474343244840013709350),(56,9150413823508030398617),(57,7748194942240954539450896461873196),(61,84632482110379185909473302),(62,140200551743650),(65,9445795941160599322792),(68,140204713115829),(71,1860056471401062422),(77,626472620068435589684727545992),(78,4422080338314117699579800034803847),(80,1216014784571498502),(83,1265563178176782358),(89,936862535100989575),(92,4685909891718528237593),(94,31133566412661804285370376),(96,140204713115879),(100,1441184869127495697),(105,1270064574820999191),(106,1008892084880678937),(108,77078356174452274557976748),(110,127008761045158),(112,100067639189659),(113,117661972979867),(114,118209647976595),(121,14942159953224739758086),(130,257522661221316976361771155481),(132,1148557008569647261),(133,1153061709118103647),(137,38386863039906499495460884),(139,428359293447726618612752400430),(146,954862087519273109),(147,13208364209366676987945),(154,85772108308513),(156,139104932503721),(157,51509329287318229683920247373133037572),(159,21103401195015542052893136594279989252),(161,614073876308939519422123221077),(166,136353871487108),(168,16644759636),(175,9445881522749135487159),(181,101717107875892),(182,16980418723),(183,15503999183),(184,2287612460463764455441),(191,846764701413179539),(192,67103426624814251550908551),(194,175926021431317),(196,549700692145365843807141281937),(199,62870636581021727692275848),(208,1004406081533935756),(212,8523413676736950698153),(214,9408654724793481052317),(231,4259877915453017535615555846947266912510509081),(233,15089819494550180372486),(234,138003005079700),(235,6937198172532161668924108513665106),(236,12839492371139302924316),(237,7748752081750438496603893685411872),(249,9335183031809378451618),(252,2821383216934601733796977343808952431578071046),(253,6004316231099598000573751083728900),(256,67102135271651103980306574),(260,828761848849604741),(263,810742502202318980),(264,963856088674517077),(265,1026915284316102788),(266,1026919682362613892),(267,1026919682631049348),(270,140752589668385),(273,89464348038143194538647559),(277,309517049491862665987245850668),(279,6004321182859828938078344638955526),(289,819750800968704134),(290,1035923583082487942),(293,792375319181330021054232731685),(297,26297162157928486757777430),(302,59156893428488449568292976013284245524),(304,824256600089084054),(307,936857587298918535),(309,140204377382940),(310,1855517135364030496),(321,1153060604506030237),(322,38085074311363111413989420),(324,8412562077158187901096),(325,139104060399804),(326,1130507972356915350),(327,26296424243129542303285273),(328,314470321470415540720478142508),(329,102266259734690),(338,487301963811353673864738312059618219671556),(340,128452353101016640017170444),(348,633902377916805748973685366957),(358,15237452002731508555814),(359,1648386740299874367),(360,124825649438156246720233486),(364,77380587633863380306436277),(367,140751381332143),(369,115461677160245397711233118),(372,127001042673703),(375,139103590449316),(393,1860040528281354290),(399,1121499673590669476),(403,51081801829151545802530837),(422,9150409305613543809165),(435,1139547060267557021),(440,9224227824150620070045),(441,136354543165644),(443,77380661434362019234201757),(448,1720444882952626235),(449,1010197459362780702218998349890),(450,628948802230639558237828341785),(451,119687567306487366009823269),(452,126035017979635242799349786),(458,140200014946457),(459,124258908332187),(474,307041168527758110209454997532),(477,8523224525002107011222),(482,12986944728737727643665),(483,1135011022027194523),(495,1148522920622260386),(506,9445881522747390312605),(512,77078356174456118754607128),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(520,1459212463857246212),(521,1459221259950268420),(528,1026937276964839556),(533,1468220762757849094),(534,1468229558850871302),(541,127008023109777),(542,1035945575865442438),(545,136901412257846),(551,184724061036560),(553,139104060465340),(554,15053020595190753755202),(556,923326993851793540),(557,932334193106534532),(559,986377388634980484),(560,38387896242242555199545369),(561,119860593524899),(563,1459212464192790532),(564,1585320401457225760),(566,31433842382078812268691473),(570,9445868003702573760684),(582,9445804942310728138925),(583,9445877009802451091630),(586,125732122554547016065908743),(587,9445872502350774812829),(597,69288037731723697135210547218877661190),(598,1013429776952729733),(600,3210116305033915244569),(603,28412966863738020437475350),(612,7261835529744121302002566739337220),(616,1783494729120989230),(619,139102919516317),(622,38386863039906499495591956),(634,228702579818528),(637,169878707732528),(638,136894969708568),(642,25691961333321128002977817),(657,314468809833471633322033012780),(659,619038331847659695132846284983),(660,1126021967331868829),(681,122408425186410819356295234),(687,172884213794315999365151217887529065201710),(690,1153061707440578720),(691,140753327726768),(694,136354408882380),(705,846844077627690166491336065044),(709,1121500773102297223),(711,15436906723),(713,8523220015354763034774),(714,3133398996235943522525987700330505006865391638),(718,1416241614287347694560132552116520266902962193),(723,262474118076930293647676858374),(724,1139527816062607517),(728,1130533264211607716),(739,11474370266987869290534),(740,18135842874288826065534996),(750,4685968444013389733913),(757,2150190453584401461496005454520324),(762,1639370194458083372),(772,29319919505397767626555414),(773,1135037413527748780),(778,6937351691901245574964989965533191),(779,1648386740299874350),(788,1153061709319626942),(789,1144045712428351662),(803,115465402853036562720612384),(821,11363649242107861958661),(825,3689691127350883926025),(826,10330361346455935041543),(833,1144052860663316671),(839,9408875428115539132518),(850,15369609380),(851,262474421489161483201370275844),(861,2576175538225075449386119186563116),(868,115457101795687044351639596),(869,1544752266052026376),(870,1769950938648330244),(871,7674624745369370738828),(872,2150158270771006118239079124811820),(873,124824616366432827151122451),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,7748447747163028619411),(878,846811137941312940441556729943),(879,1126024165952250003),(880,1148555359906676919),(881,3547445),(882,117110270566547),(883,1387177408666705956),(884,2287666498711490560008),(885,1040432131183337622),(887,3318029),(888,9408978992213727133853),(889,3350799),(890,9187302803108221173913),(891,3481873),(894,1751958533056086060),(895,1769972931565568044),(898,2629943),(899,17614238560735380151424580822902341649),(900,262470492037476332793191841836),(901,3350807),(904,140203706269883),(906,3514649),(907,3547417),(909,3219739),(912,3318043),(913,3350811),(914,3416349),(917,314468808947960346194156240900),(922,631416521838774197975761789078),(923,15975263196342934249477),(924,3481897),(926,3547433),(927,14352044320389790793794),(928,14499618272979467206722),(929,4686035996358532849689),(930,14794766178158820032578),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(934,1878068121400131634),(938,11252991316006586122306),(941,1148555905367113890),(942,3121461),(945,633902378470293661570809184418),(948,3137847),(951,3547447),(952,1035923583082487951),(953,207993875794555023565875363844),(956,2287666510257906286612),(962,3547457),(965,3252549),(966,9187518980837935956118),(967,3318085),(969,3252551),(971,3252585),(972,3285319),(973,3318087),(974,17114603665),(975,13134568225872583925796),(976,954843394345042004),(977,16020111946448387969286152),(978,1134987379439861884),(979,1143994578694602878),(980,963850593599782998),(984,140754468438189),(985,38387195256953955764576297),(986,3514709),(988,1031424932129742981),(990,1540278906014556182),(996,1040432131384615062),(997,311992929976338370547801489474),(1002,1139547610896007344),(1003,3514721),(1004,13134545706772720951337),(1006,684627416702812184),(1008,3416421),(1009,3481957),(1012,76169374120719644240347284),(1014,3449191),(1015,3481959),(1020,1008886589873487968),(1026,274854729019115366590001463342),(1027,6308091860250353609142682482032660),(1028,657604719426961424),(1031,32039670540121858879045636),(1033,3763487110841554223108),(1034,17114833101),(1035,126034354072493372836585513),(1036,15369781453),(1037,51177427936563469212387987540404125700),(1038,51177427936563469212387987541813526534),(1039,136354073264332),(1040,1116993323170717828),(1041,1040455772025577641),(1043,986391683225854100),(1044,1950113068638199830),(1045,37783433354932895502188564),(1048,2287666510258040504352),(1049,11363649245956354228265),(1055,702640708921819161),(1057,77380587548277941130772637),(1058,9408969982265559056532),(1062,633888171119747713485277249686),(1065,1153060608801218733),(1067,1013406683718885509),(1072,548888),(1073,21103644531930653950168080560643186694),(1080,1387212592636117012),(1086,828762948898046100),(1087,936844940499099784),(1089,1491011),(1090,855785096552431751),(1094,32040223973969267557703684),(1095,32040297760945562395926534),(1100,140204712976574),(1102,824258248953725061),(1104,1148557008569802909),(1107,1153051260938985617),(1110,8301958157414907936913),(1112,1837528577726857282),(1114,9334984841538728763528),(1116,279245718563225617),(1118,140204713124028),(1119,136348636086288),(1121,9187302802008508219542),(1123,115461676867485035196833886),(1127,4685968444562810036279),(1139,626459623562386836869090541713),(1146,824256599484260375),(1150,7563957791726800871560),(1151,1071983720276615337),(1158,1148557003737727000),(1163,1148544913740587177),(1165,2213848007116409045024),(1167,846777897163571333),(1169,1747442840008957956),(1170,141304224743520),(1171,1139511872942481555),(1172,1441205211233648665),(1173,7674638264415596716168),(1175,136349240836228),(1177,15384967400829514850324),(1178,1153060607123431581),(1179,3800421137435417001991),(1185,103367843486942513972305945),(1193,1153061709118447799),(1204,779215654804922503),(1205,93997782959226897801060393),(1210,8523427187535832825991),(1215,10330568516986596392967),(1217,14093884496543895789647),(1219,32947139744644019507281964),(1223,12618036870511105556559),(1224,139105000063037),(1226,855785096552554646),(1227,6936804533563372576901),(1228,1720444885033271358),(1229,1540282755446382614),(1231,1720444882952806462),(1232,1265563178176659478),(1233,28412966809682178847457288),(1234,11363577188362316300313),(1235,11363577188362450542617),(1236,3383639),(1237,3383607),(1238,1265545583842869270),(1239,18740379584583234373206036),(1240,25691961310803128658108438),(1241,3416445),(1243,131401304367238),(1244,130857387319462),(1245,10330568524683647590420),(1246,1265563178176757782),(1247,9445872503451897266338),(1248,12655038443398636167190),(1249,1540282755446104086),(1250,1396149973036736534),(1251,140754603188429),(1252,3383679),(1253,38388007008281438160666684),(1254,6936791011218812985484),(1255,11363464594523139842073),(1256,1387154318519672857),(1257,140204713124076),(1258,12080283700),(1259,1253460),(1260,136899398893592),(1261,10201235480),(1262,688152),(1263,9408839379524223475862),(1265,10201333784),(1266,786456),(1268,209460992016416),(1269,2576140874392781259207890914787391),(1270,1540314091527749702),(1271,38387453493361538668937248),(1272,101716973527080),(1273,9445881510652762488994),(1274,10268442710),(1275,7932847631706153353351),(1277,38386604889072259125649433),(1278,1148519072331514006),(1279,1148519072331612310),(1280,3416405),(1281,139103590695125),(1282,732894054785826105828500078600),(1283,115465033918161135642271766),(1284,1148555359906652350),(1285,140204377366732),(1286,1153061709319864508),(1288,2213825479221123923976),(1289,7140254969859233053838438837116960),(1291,1445688469291827220),(1293,101166412513425),(1295,1153060606787821713),(1296,11363577185613537116185),(1297,140754468774076),(1298,846777897163399315),(1299,959370087072440467),(1300,968383332164452484),(1302,15053020599039514230850),(1304,1153061709319749822),(1305,1153060609606459549),(1306,16644784337),(1307,105015844151461),(1308,3416373),(1309,101716168220726),(1310,140754468577468),(1311,1441184868859117585),(1312,1535760461839237140),(1313,25692699239112873404039188),(1315,1253462),(1316,1117016417277452492),(1317,257522057164249056065618214932),(1318,9334881264245931221140),(1320,3137857),(1321,14647012062339038109700),(1323,450664580647670970096684531737),(1324,1117009262330699801),(1326,3383655),(1327,1720444883154198590),(1328,64079746868077093224218708),(1329,138555176222744),(1330,1144045712428294318),(1331,1126021967331434643),(1332,8389304344),(1334,115465033918152339079282710),(1335,1400667318371532822),(1339,1396185707164614694),(1342,1711436586065690677),(1343,2629929),(1344,125909249728676),(1345,1017933926403367090),(1346,3449175),(1347,1724930340168548422),(1349,38387896201690914952200230),(1351,8449437548707872874653),(1352,1139514621721690274),(1353,1387141674270367780),(1355,828762948898160788),(1356,12618144956902162448454),(1357,139103590695117),(1358,1441221703438303264),(1359,1396149973036736550),(1360,1139514621251829917),(1362,1153061707238965410),(1365,10330415389651463372805),(1367,3514711),(1368,314473646274736963223181312038),(1369,1860038328989663302),(1370,107598235323386772274356229),(1374,11363757346091440709657),(1377,1387199398496583700),(1378,1387177408264028180),(1382,2287666510258040471572),(1383,140753461969069),(1385,1121523314164293758),(1386,3449113),(1387,136903559659604),(1388,1445724208050831420),(1389,4612235516959112167456),(1390,10330613552982870114321),(1391,28412966809694825110355993),(1392,136901412159542),(1393,1720444885033271351),(1394,1400652473018236948),(1395,9335174028460092154001),(1396,11807069259534562721824),(1397,139654687866964),(1398,9408979025199009005736),(1400,1787965337157812228),(1402,10330613552982870097937),(1403,1017933926738911410),(1404,2287643989510319243286),(1405,130855843790957),(1406,1842030525804879918),(1407,10330320812410021150725),(1408,846777897297813668),(1409,139104932405401),(1412,1121496924677243028),(1413,1783483730447679532),(1414,940942028867007175288410374204),(1415,14610298737421724516418),(1416,851279847053607069),(1417,141303955308668),(1418,139654687866976),(1419,140202431103133),(1420,2531609),(1421,10957834409676634619940),(1422,1121499673590669445),(1423,828761849185280148),(1424,11363577184513824161817),(1427,1121500773102297238),(1429,1720444882952634419),(1431,18740379517029239962648584),(1432,1843224),(1433,1265558230038773780),(1434,1751936540138848260),(1435,136354475253845),(1436,1261061223655587848),(1437,2810165),(1438,2629913),(1439,257506036793998641153001570312),(1440,118854636663162253121731854344),(1441,2213825479221123923988),(1442,9335115446478148223133),(1443,140754199961781),(1446,2287666511357552099350),(1448,12618144956902162473030),(1450,16711950520),(1451,127008962560166),(1452,136904230830104),(1455,25994340335139282386731012),(1456,9408956471458153259031),(1457,1071983720276615343),(1459,127008760193063),(1460,8523251547150365376687),(1461,1540347076876484630),(1462,846777897163235461),(1463,1153060609606852796),(1464,1153061708313157822),(1466,1022418282630906004),(1467,14094753694022032130095),(1468,8523224525002509566087),(1470,4685968442362444513312),(1471,8449437547608159715461),(1472,1076461478293684399),(1473,828762948898250902),(1476,13208364209916567396390),(1478,8301827554674377588872),(1479,6936718953624775065733),(1480,136349105922089),(1481,1071978770998018193),(1482,6494006103054195196039),(1483,954848893111279751),(1484,981897982156251301),(1485,127006882062511),(1486,130857387729094),(1487,1720444885033402430),(1488,9445881505702812680354),(1490,9445881505701738938530),(1493,886471457437845056170932953120),(1495,1396149973036507155),(1496,1026918033095172228),(1499,14094708658021262041135),(1500,11437229051169969717255),(1502,7674638256169058181253),(1504,13023973324872827199510),(1505,208924121587772),(1506,136353871274081),(1507,1720444884831576111),(1511,32039854998555396720312336),(1512,1639378441399271473),(1513,3099395315889445421062),(1514,140204713033950),(1515,1153061709319749815),(1517,1396146124343336982),(1518,1148547662855405744),(1520,68917073599636132253114516),(1521,10330559509787811454981),(1522,313097664906103861118466553564010214727816),(1523,1396172513025081391),(1524,255044968012293734397450125334),(1525,9445872479811256221844),(1526,210015244607582),(1527,63473212927221098099327446318045315116),(1528,13134550210374361849933),(1529,130857387704535),(1530,140203236540631),(1532,115465402853049207104331808),(1533,1441221708136013856),(1534,38387453479833145385943057),(1535,207993875794555024665588318212),(1536,108312969494662),(1537,17114833084),(1538,1391629878721429524),(1540,140203236311206),(1541,68916594074378699415814276),(1543,968378385771675814),(1547,1153060607526084765),(1548,2287666498711490576404),(1549,932341890627543180),(1550,8043748802220791185540),(1551,269902968788186869195566759980),(1552,1837529677708247086),(1553,9334908288592877338781),(1554,140203236540582),(1555,1148557009844887733),(1556,1819512527466668073),(1557,127008761110703),(1558,140204712566941),(1559,13208337187768711651407),(1560,140204712566957),(1561,981902380337037398),(1563,1950128466028879904),(1564,4686022485557973057568),(1565,136347831246934),(1566,9150521906049991196817),(1568,15237433991081509568534),(1570,1148548762098712766),(1571,1148554809681100897),(1572,38387896201690915220488221),(1574,9445881514501657575622),(1577,77380661294716892325626013),(1578,4612235516959716245536),(1581,1400689310483333182),(1583,1139547608681193629),(1584,1148536114828992693),(1587,1130504673687797908),(1588,29319919473846178935898120),(1589,8523395679381877997718),(1590,1153061709319749794),(1591,959366236432547868),(1592,7674633752568625479820),(1593,4685743240939995267094),(1594,7859258840735571787910),(1595,8523413684433464918150),(1599,1720444885033402462),(1600,9445881514500113580177),(1601,936844940499099788),(1602,140754603163823),(1603,1040432681274720431),(1604,64382089111547529435299997),(1605,963886876879233110),(1606,1121513963348828246),(1607,140203236540614),(1609,9187550532427432124542),(1610,1148554810150936802),(1611,136349911851093),(1612,693271812246240726328182636550),(1613,9297974251003831173244),(1614,140754468946149),(1615,1153047412648550576),(1616,1540298698834763798),(1617,131404995559591),(1618,257522056684620191652565516308),(1619,257522057164172478927826354196),(1620,62870636653085369849487496),(1621,120410819035284),(1622,125909249466541),(1623,1121527164602957921),(1624,129757876101284),(1625,17114800312),(1626,129757876101316),(1627,6457112614906776092808),(1628,1040457421293019271),(1629,16980582584),(1630,69520245219352135872135336),(1632,1121527164602982497),(1634,1035925232349929606),(1635,9445881522749135765727),(1636,8449437547608159789189),(1637,12617964804669589348377),(1638,1126026915805282482),(1639,1387141674270367764),(1640,886396504000112941366606348311),(1642,1261061223655587860),(1643,12655038445049581330454),(1644,17114833071),(1645,140754602934447),(1646,9445881522749269598370),(1649,140203236540623),(1650,1153061709118496990),(1651,1153061707440578750),(1653,8449626707038980866180),(1654,1148557009844944998),(1655,140754602811582),(1656,1819512527802261548),(1658,28412966877236173258014740),(1659,1441205211233746973),(1661,36875853429412795251048468),(1662,1148557009912316094),(1663,37781219506949421613187094),(1664,1441205211233591313),(1665,1116979029653635204),(1666,1720444884832075831),(1667,761199607497760904),(1668,139103590695076),(1669,1396185707164614678),(1670,1396185707164639254),(1671,12617996332616565071891),(1672,1148555910400819431),(1673,8707894651363075236021),(1676,126037158072189611890327607),(1677,140752589668512),(1678,9445804952206936891567),(1679,127008962543780),(1680,1261023840260243476),(1681,1400686560898859058),(1682,130857387614374),(1683,11437553330685045284889),(1684,824256599484973119),(1685,1387177408264028196),(1686,1148518522240155798),(1687,139103590686908),(1688,17114833125),(1691,1396207697397170198),(1694,98967322140813),(1696,1135007721545826428),(1697,11806479210458009477145),(1698,1387212592636002324),(1699,117112082849940),(1700,981901280825409620),(1701,9408654726442077364369),(1702,1396163716931960851),(1704,309517049491862665985031053318),(1706,77380587570814081209483421),(1708,1148555359436914863),(1709,887308094182588581),(1710,71335072983966311997833381),(1711,1139547610291798184),(1713,1121523315975774305),(1714,1157562007659970644),(1717,15237433991081979469849),(1718,9445872513896787853474),(1720,6789122479188201341073),(1721,32039854998554296873140240),(1722,1468229559052197894),(1723,115465033918153988346667030),(1724,6789217063577542893701),(1725,828762948495523990),(1726,10330361346455935025169),(1727,14093884498193632993367),(1728,1148557009912447198),(1730,1116994424628510761),(1733,1400689311288770615),(1734,1130525566690705558),(1735,140204444491960),(1736,127006881996969),(1737,125908377288852),(1738,792366253824102893976453062676),(1739,140204444541154),(1740,140754199961769),(1741,1391626030229389320),(1742,1153045214564819104),(1743,1720444884026613847),(1745,2576128491667288936085707345477676),(1746,11363577188362718978073),(1747,124808865546388),(1748,139104932520105),(1750,8276094660117651752209828521984032),(1751,252559716987521837668862312452),(1752,12876304794493026664514),(1754,2150158271677774314969489413120046),(1755,8412679160296561352741),(1757,76775497444674020832575662),(1758,130855843766437),(1759,19948751844240868136501252),(1760,14093884489946423287870),(1761,28412966877248818111520788),(1762,28412966877248818111553561),(1765,262470492037476332790507159556),(1766,14905446627756126642217),(1767,122113314174699270299787296),(1768,1022632168259496368033604354070),(1769,11363649242107862130708),(1770,828759099802173573),(1771,851279296895164548),(1772,954848886466486293),(1774,824258249356419222),(1776,119687567288493311217205314),(1778,837764099563708551),(1779,959382182505652357),(1780,11437373172956055117849),(1782,11437445230550093045801),(1784,11363649245956354154516),(1785,136349911621717),(1787,15237433991081509568537),(1788,17613609726801645310645872814238875652),(1792,15089828501747556081668),(1794,4685909891720541560854),(1795,4685909891719534927894),(1796,1711436585125765173),(1797,855784546662424726),(1798,1819524075560099884),(1799,125909249466501),(1800,13208337187768711503919),(1802,631418941572030871145016434838),(1804,53803323994527483543601180),(1805,115465033918169381509677135),(1807,140203236532407),(1808,1711436586065633325),(1810,2150175604651971303139510736576516),(1812,115461750888651257893732446),(1813,208915598770235),(1814,3689691126247949647876),(1815,247614304797868534487954014212),(1818,17114603677),(1820,1265544484197007380),(1821,1031432627436011654),(1822,1387164214124453908),(1823,855784546662293654),(1824,140202833854624),(1827,1022421581300023446),(1829,1040455772025577607),(1830,227056332455986),(1831,1387137825308483604),(1833,7305658333200229924999),(1835,14610384314611207356482),(1836,104465954168995),(1837,9445881522747994382505),(1839,139104999669933),(1840,1135026966690889852),(1843,125909249400996),(1848,6715425574331791884309),(1849,7261830578286269596025549368918039),(1850,59243416400319521383055493),(1852,5071174386037333283627667668836502),(1853,1819512527668027438),(1854,8264952076524132671509),(1855,101167217795220),(1856,13134550211474074664996),(1857,810733705034899477),(1863,9445872503451226136738),(1864,10330320810210796642311),(1865,102266461036706),(1866,1148522920018280610),(1867,76470978287234057325674641),(1868,1031427681043259561),(1869,105015642783906),(1870,9335065912380409225364),(1876,6678405983748827086872),(1877,1148541065248735328),(1884,8523224525001905684630),(1885,10847144917140509089798),(1886,8701468188776658409987367395074069),(1888,4685909891720541560857),(1891,11363685274753373192237),(1892,1139548706112372898),(1893,1008906931979452512),(1894,15089819494548301324294),(1895,15385052988466640101453),(1897,1012738318503120918144163717124),(1898,1720444885033271343),(1902,6789226070776596316262),(1903,139105067114692),(1906,136351724003460),(1908,1116978479696093205),(1914,21104029996757999467983707291439710252),(1916,2576175536713622981931604893999150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3640d6857708c5 0x1acc60b8c3119b2 0x2a4460140d998be 0x3dc43d412399b2) (w 0xc06c812310b2 0xa2206cc02500d2 0xadc19f41238772 0x39fc5488293141a)) (q (w 0x36628b80d882bb 0x48c31483e902b9 0x28f460b837b103e 0x3ba41e086b5184e) (w 0x9400180e700d2 0xc77488a101b2 0x48e06c802500d2 0x1a20aec39500d1))) (q (q (w 0x49a0e4c025185a 0x26a452e898f09a2 0x175411082590e66 0xb341e6826c83ef) (w 0x7de1c381f6845b 0x2bc4214805f0179 0xbec427822d03ee 0x12cc2ff864105ca)) (q (w 0x1abc11085891416 0x131c02183e912ee 0x2304496897d0d32 0x2a4431082c10d6a) (w 0x3fc4608c030736 0x224c0df800301de 0x25bc0ae890f0392 0x36446f802500d2)))) (q (q (q (w 0x960128d310246 0x17e2c686251929 0x9601280d912c5 0x2f61e08be117d5) (w 0xd2a06cc5110049 0x1b0c05e40ef8ed2 0x1a4012800301ce 0x2f6598802480d3)) (q (w 0x364034889301ee 0xdcc2c240698006 0x3b940d940ff839a 0x73474d83730162) (w 0x181419c881f06f6 0x2fac34b8659041a 0xa1c1e08a33182e 0x3ba407e849711ee))) (q (q (w 0x9400180e710e6 0x1a603480d91182 0x1b0c03481590179 0xe1443b4025804a) (w 0x3f444f828280d3 0xc7418c85121a 0x35ac3bd40bd8cee 0x2f403440d99252)) (q (w 0x940018d991ce2 0x21dc07e88fa80d3 0x1a600180690d66 0x2f62ab8537027d) (w 0xf4c3088c5b17cd 0x1df433883888247 0x14ac1f98b0b02e6 0x4fe38e81c705e2))))) (q (q (q (q (w 0x72c04288e717c9 0x4fc41e815d8982 0x48c73d80bd05ca 0x137c27485d90b6a) (w 0x3a0c0c1824901ce 0xc9c42c83d30aae 0x1ff4184802510de 0x40c36a8af103a6)) (q (w 0x34409b813310ba 0x220c0018e711c0a 0x295a0e4c0251b32 0x1afc0e441f781fa) (w 0x1a60018e7d00d2 0x39c40fb81090709 0x9444f8e831b32 0x42635f800301fa))) (q (q (w 0x94702813703f1 0x155c42e800301e2 0x7246d48e708393 0x3a0c084840110ee) (w 0x1a401285910006 0x2c0c28880031cfa 0x1a60128139004a 0x262c36681371c09)) (q (w 0x25dc2ec80c10fee 0x25f4028892d0492 0x9451d810301e2 0x1a400180fd10e6) (w 0x1ad446082828183 0xfa466386ae8213 0x42608486b50c42 0xb9409f815d109d)))) (q (q (q (w 0x230449684df017a 0xf4c274810301e2 0x224c18481091316 0x28ec073897d0202) (w 0xc07e8873004a 0x16442ed40bd80d2 0x155c0918e7b017a 0x1b543fe81091316)) (q (w 0x16d449b81d315e2 0x24b412484c70182 0x40c078897d00a2 0x224c0128a3b0612) (w 0xc07e88730202 0x1a447b896300d2 0x404084889280a3 0x50a05ec0690006))) (q (q (w 0x3f443980e70252 0x343448740c192c6 0x13bc3e180710ede 0x2f44c585570182) (w 0x224c4b18025098e 0x23dc07e88730202 0x14602880690006 0x3b041e08c031315)) (q (w 0xd844398ee9121e 0x94124800313e2 0x1c6028806912c6 0x22602880690111) (w 0x3ba47608a4d121d 0x1a400180e710e6 0x21c04d8df2817b 0x1c4044898b017a)))))) (q (q (q (q (q (w 0x258c012800301ce 0x144c028c05100d2 0xc07e887300e3 0x21e03488f700d2) (w 0x27c4774836700a1 0xc0128249010e 0x39c74e402580d2 0x9404380510006)) (q (w 0x940388ee8804b 0x1a42001c0690006 0x18641ef860110a6 0x9633b86b51132) (w 0x32c2028c65d06b1 0xf7a034c58d1aba 0x1c635a88991cb6 0x1c603881e3122d))) (q (q (w 0x18341af83cb0d45 0x4a42e885d30cba 0x272454c84ef0846 0x3552043c5571352) (w 0x226361816d0bf2 0x232204dc5b709d9 0x2f60ef81e3184a 0x1a52060caeb1315)) (q (w 0x1afc316894503aa 0x207a080caa10506 0x18b41458139882a 0x2a840b785cd0202) (w 0x2caa080c6bf128a 0x393c09680650e56 0x58c0b4897f065a 0x2abc38b86e31072)))) (q (q (q (w 0x24b42118a990f86 0x237c4b781ed0202 0x3a3c35f897d11ee 0x7140018c2b1542) (w 0x180473c41018aae 0x18041dd413f8d22 0x4fc35f837d0d2a 0x50c5cd8aa08287)) (q (w 0x13bc54c81290846 0x8fc694415d8aae 0x50c1cd8aa107e6 0x1e1438b81630252) (w 0x195432e815d0f86 0x221a080c1c50202 0x24ea0a1c8930a16 0x7264b1815d8a16))) (q (q (w 0x1f5c3cd8d750b01 0xcbc14a87611c1a 0xe9c0f683bb0226 0xdf447b88df12de) (w 0xfe20e9c5b512fa 0x23dc46f83a704aa 0x24f46f888d283ef 0x3a3c4ea850b0736)) (q (w 0x1b8c0b481f70d7e 0x7143e187850e2e 0x1c543be8d9483ef 0x7b419787611472) (w 0x142c1d3893d11a6 0x4a409881d313aa 0x50c0fb84ef1532 0x155c0e280030202))))) (q (q (q (q (w 0x13cc09486ea83f3 0x954465422d8846 0x1b8c1fc81690656 0x8b43e187850e2e) (w 0x8fc1cd865d0ba6 0xa0c7478c2b0c3a 0x2f3c2c0422d838a 0x1f5c5fc8af508d2)) (q (w 0x1d643b089c90e2a 0x25bc123c1ed065a 0x97e4be88f711be 0x24f44a0824711a5) (w 0x133412f89d50a16 0x91e328864907fe 0x714001855703f2 0xfcc47a816283f3))) (q (q (w 0x1974043877b0e1a 0xe6c5508c2b047e 0x9406081c51d1e 0x2374447426d8006) (w 0x5a42c082550902 0x1e1438b87d707f2 0xa260e2883b1072 0x2fb434e8489111d)) (q (w 0x14fc747839b0512 0x13bc54c81310a5e 0x16d4136814303ee 0xc01280c10aae) (w 0x3042ab822c8513 0x74a116c003004a 0x2a6409481310a16 0x4940a181f709de)))) (q (q (q (w 0x714144864b045a 0x94060855703f2 0x2a8434a42898006 0x174430e862d0caa) (w 0x24bc12084390ba6 0xa8e35f810f023a 0x2a64094813103a5 0xa8c0a181f709de)) (q (w 0x71414486bf128a 0x94060855703f2 0x142c09241f78006 0x133412f86bf045a) (w 0x7dc328864907fe 0x3040e281f90aae 0x2512092c003004a 0x7e628881f78a0e))) (q (q (w 0xc092822d8392 0x230428587a0824b 0xa2600b800d0026 0x11a42c0852f1ae5) (w 0x1c543eb8a9915ea 0xcbc3ac87611352 0x24544a088d303da 0x275428583a7127a)) (q (w 0x74a166c557038a 0x12542778a990252 0xcbc3ac8a391352 0x25bc1d381ed03a7) (w 0x50c16688f711be 0x27740e2812504da 0xa2401280c10aae 0x7142ab82470006))))))) (q (q (q (q (q (q (w 0xa2401280c113ba 0x8b6001822d0006 0x3044ee82a30201 0x7244a28289004a) (w 0x8b435f80030d86 0x50c1d381d28203 0x237c0f681250202 0x71435f88f712de)) (q (w 0x1b0c0e4855713ba 0xa2401280c1045a 0x133412f41018006 0x155c08086510c92) (w 0x1b0c49681c9038a 0x2774060822d0d7e 0x4060018289004a 0x267c34e8bf913d5))) (q (q (w 0x1f6c41d846917da 0x1e8a092c3ff0c92 0x1f8412e414383da 0x32ea0e4c1ed1472) (w 0x40448781d386ea 0x8b64de81628203 0x301419642478252 0x1b2212ec30d025a)) (q (w 0x4b4116425f97f2 0x26840b1422d899e 0xcbc0fa881a84db 0x38341f942899c7a) (w 0xb36288893a8547 0x1acc1bb4327928a 0x17e404143678cee 0x4041b6c58d0d7e)))) (q (q (q (w 0x25142c68a02870b 0x1a469743878006 0xe141c340698bf2 0x1bc72941018202) (w 0xe161208439029e 0x30a21c3c4c10c85 0x397a1c6c6d5073a 0xd6a1c8c3bb1542)) (q (w 0x7861dd81e103be 0x476048811d0335 0x3121ccc4871025 0x6960be81a5095a) (w 0x25121dcc58d1501 0x3ae21ddc0031b52 0xf862da83691dba 0x9c46ea82b7042d))) (q (q (w 0x1c543c18928842f 0x17e44b743e982c6 0xb0473d86d503ea 0xcb419586010526) (w 0xa34183831b0d2a 0x2304496897d06be 0xafc3288ac287d7 0x207c542809903ae)) (q (w 0x173c3508491106e 0x195433386791046 0x3a4c1d386951126 0x262c2ab81130c02) (w 0xf2c1f38e9b07ba 0x4a4096813107d6 0x75e0e288c10472 0x13bc092c4cd0249))))) (q (q (q (q (w 0x1c41f5c98b0aae 0x58c38687171352 0x16d428581c503ae 0x262a0ebc1010776) (w 0xd7c69683cb0226 0xcac1838651048e 0xb5616a8292848f 0x91c2ab80711315)) (q (w 0xe6c28581c50472 0x75e08083bb03ae 0x91e1f0812919a9 0x16d44c58125010d) (w 0x9ca038c0710472 0x49611c82b70562 0x1a5415682b304e5 0x356418d8293024a))) (q (q (w 0x155c4c586771a5a 0x16c09480710a9e 0x23040e2816902c6 0x1d843718715048e) (w 0x40411c81d70eb2 0x496285896280e3 0x275408083bb00e2 0x183450340718006)) (q (w 0x1f442e989a91392 0x155c30485810846 0x243c0018ae083af 0x1b046cc407180e2) (w 0x2402123c00303ee 0x1c4123890f0a12 0x1b72038c1010006 0xf2c30685d31372)))) (q (q (q (w 0x21c324899f0d3a 0x21e4e489a90aae 0x40604881cd0349 0x6961cf83ab0e8d) (w 0x19dc35b85690ec5 0xac61758928848f 0x276a1ddc30b0655 0x5fa038c00300e2)) (q (w 0x8ec683417f821e 0x79408e817f0ff2 0x28e4195832d0736 0x34843b3884b1116) (w 0x16c1848d0d19aa 0x4cc0b181b702ca 0x2304123898a82ff 0x22ac123894887c3))) (q (q (w 0x91e00183e10a12 0x258c459836712cd 0x4cc6908cd51116 0x259c43888bc86cf) (w 0xcbc14b83f887c3 0x5fc49d43ed874a 0x70466a800303f2 0x5fe038813302c6)) (q (w 0x1c40bf824706cd 0xf2c44c898a82ff 0x1c344d58d0d1bd2 0x1c4099817f03f3) (w 0x343400180c086cf 0x1e643e343ef8266 0x2744024854d1aea 0x13cc2348581099a)))))) (q (q (q (q (q (w 0xfbc67e854f09de 0x91c1b383e1038a 0x37a41a48d0d0796 0x28e44d589a90fb6) (w 0x5fc387870d0e2e 0x4cc2da80030d0a 0xc4ea80710612 0x91e00181f682ff)) (q (w 0x91c4b181f919a9 0xc0ae41f98266 0x142c5768948848f 0x335438689ab1a1a) (w 0x7e42888133048e 0xc0bf80710682 0x23dc1a081d283f3 0x1c6038817f03f2))) (q (q (w 0x21ca0bfc4650e11 0xc4ec41d380e2 0x2202038c07103a6 0x77c11c82350506) (w 0x195c6a3882283a7 0x10fc6d341f98caa 0x91e42182831856 0x85a1b3c23f0505)) (q (w 0x74c2fc821785f2 0x22041bc8d550506 0x91c44941d39146 0x3d407381d31182) (w 0x77c1b341d380e2 0x18744dc8c86848f 0x230444982470506 0x3d40e9837d121e)))) (q (q (q (w 0x74e001894500e2 0x74a1b3c05506b9 0x18b434a43e1924a 0x3742e783ef9542) (w 0x174a1ffc6570cb6 0x7e421f8d9107de 0x230444983ff09ce 0x3d4073890f0472)) (q (w 0x204a0fcc003128a 0x1c5c244816700c2 0x27241f584f3140e 0x7142ab86991352) (w 0x1f1422781d887d7 0x16040308b350f56 0x1c343e8816715ba 0x155c001868507d6))) (q (q (w 0x139a0ecc1c5125a 0x195432b816f0272 0x18041e183910516 0x4a446081e1050e) (w 0x16d444988df03b2 0x3ac07c80f501ce 0xdf44a281f9121e 0xc0e983e103f2)) (q (w 0x4c433a413980e2 0x4e609c88f683a7 0x76633c84d30a51 0xa0c6aa8235042d) (w 0x35da044c6c30112 0x292407f41f98266 0xe6c3498a3d0cf2 0x1a44b781ed0652))))) (q (q (q (q (w 0x258c361808911be 0x28e4557883b03f2 0x34343b3876d0ede 0xc2407a88c11126) (w 0x1c41bc88f70266 0x142c034c1390682 0x3fe00183268113 0xd3c1a98aa1027d)) (q (w 0x272404382e3047e 0x155c03486bf1976 0x18741cd8ae88273 0x160424d82831d1e) (w 0x71409c877b0fa2 0x221c35f80ff0aae 0xc04489011156 0x3fe03880f500d2))) (q (q (w 0x343466b876914d9 0x1a209cc55707a6 0x4e40448003059a 0x30a2034c0ff0266) (w 0x2261fc83f3079e 0x1a6034800313a9 0x6207fc67706ed 0x1bc451e413f94ce)) (q (w 0xb8e2118b6a842f 0x3fa193c41509cd 0x23044c588930d6a 0x3fe03880f500d2) (w 0x15dc6c0434f8a16 0x19dc455837686f3 0xd3c4a488870d66 0x1c407a80690006)))) (q (q (q (w 0x337444c407181fe 0x23ec33b889f0d6a 0x13ba034c07100d2 0xd3e2ad80ff899a) (w 0x21ca1bbc1cb1d2d 0xc3436a439180d2 0xc03489d887c3 0x28c06240698722)) (q (w 0x4de09b8bb8818b 0x20ca1c8c7491841 0xc2441943eb89f6 0xcbc1868bd287df) (w 0x58c58c8cce87ff 0x6ec07a85c88803 0x113618481330863 0x1c3451c89a90b05))) (q (q (w 0x2b72227c1630e1e 0x187c1bc44798266 0x125607a844e86f3 0x5a224bc6511531) (w 0xe9c21844a19c72 0x193403544318612 0x1742035c2530692 0x365c45b44a39a6e)) (q (w 0x194403544a583c6 0x1584672406b820a 0x12b62bb8cda8953 0x1aa25cc1330801) (w 0x1346110806b8266 0x344a270cae51bd1 0x32ec5118d5f0caa 0x101a27dc5f9193a)))))))) (q (q (q (q (q (q (q (w 0x1884573446388c6 0x33bc2568e948a13 0x14562bb868e895b 0x373a28cc74b1851) (w 0xb9c1fb41a5834a 0x6960d283d10a43 0x1482294c41d1bcd 0xbec149452187aa)) (q (w 0x6ee0dd89ba8a67 0x15322a2c5ef0b55 0xffc40b454b9b62 0x38021ffc1ed1066) (w 0x19457f454d80ca 0x15e60328aaa8ac3 0x27244d481db0b01 0x20dc5428a9883b7))) (q (q (w 0xfe22c1cbf90902 0x223a2c2c3ab05da 0x11e27684ef008e 0x1ee21184eb00f5) (w 0x128a2cdc36310f9 0x1b62251c42309d6 0xfd2275c0f901d6 0x1e6c39743f58d6a)) (q (w 0x26a44e48a6c8b3f 0x31042dd84f28b7b 0x130464045bb9352 0x144131835e8b8b) (w 0x39c6a245c98cba 0x172e32a8da70d2a 0x176e0ee81e31501 0xd7a2f3c4d3162d)))) (q (q (q (w 0x3ac11645e9829e 0x129c259800e8bdb 0x4c421484f28bef 0x181e2678d0e8c0b) (w 0x57a2f4c2410bd1 0x4cc09c415f938e 0xbd437e874e8273 0x18421489a28c47)) (q (w 0x335c65046298262 0x11862ab813308c2 0x25f431cc50112a1 0x190653e88f28c7b) (w 0x2e72327ca510d3d 0x3f40b146538c36 0x12cc3158dbc8ceb 0x37e2347c28708ae))) (q (q (w 0x1b144b2469b8436 0x236238808c8d43 0x30bc241864d09d9 0xf641138ab088e3) (w 0x15e02b835e87b3 0x120e474800311d5 0x35220e4c1c90e1d 0x58a35bcc330006)) (q (w 0x1aa00fc167003e 0x368a035c2290852 0x1602360c3ad0742 0x1c343e88167016e) (w 0x1152361c1331ad6 0x1b0c2aa86dd8a7a 0xeb41d082eb0e92 0x1b0e29683f307ee))))) (q (q (q (q (w 0x59c29e803f1b95 0x2ebc1a58555003e 0x1dfc4d58d6b15aa 0x4cc29686c30ef6) (w 0x130418080cc8d87 0x1bee29684548df3 0x240237ec2eb179d 0x38fa380c9030006)) (q (w 0x70451f4719828a 0x115c2398dba8e3b 0x11ce18484e088af 0x2632270c00511a9) (w 0x78c2e84729988e 0x145c46041e383be 0x17e4658472b90b2 0x19dc35a8b6e8e63))) (q (q (w 0x3c4081813a8e77 0x2cec665413b8612 0x1d5e0e08d7c8e9f 0x33fa3b1c1530311) (w 0x1c5466a47658612 0x3ec36a47778eda 0x31bc273478781da 0x192427847998a82)) (q (w 0xd8411b826e8f37 0x1eae25a844a8f47 0x5060a081470f51 0x3120a3c0eb0d99) (w 0x1d3c4d346cd80de 0x71c51f474f898e 0xf6e16283da8f5b 0x1f062c485d51755)))) (q (q (q (w 0x1f1607581ed04b9 0x1f1e00185391319 0x1a3632c868d0671 0xa1c15582b7091d) (w 0x1f36285898a891f 0x4cc5498b1902cd 0x1f962fd85aa8f9f 0x1a6a3f8c3a91061)) (q (w 0x121c44747f58746 0x4c474882f49023 0x1d1c37f86d50ea2 0x208e1fc83f3058a) (w 0x66a418c2c90509 0xfe20c9c193078e 0x1b521e3c3af037a 0x324c5ce484181d6))) (q (q (w 0x180c2b348438b1a 0x3074217800e8acf 0x37dc5b384f2885f 0x120a429c1331352) (w 0xb8414944838a02 0x23e426f848290b3 0x217600482448907 0x320a241c48313a9)) (q (w 0xaec42c44bb8976 0x190e1c586450c86 0x1a6a42ccb71195d 0x12cc64f485f861e) (w 0x21b62fd8cb490d7 0x32d2361c1c50d85 0x263c384486f8bfa 0x1a54316869290e3)))))) (q (q (q (q (q (w 0x196c5f9865710f3 0x5d60ba86d290f7 0x1b4e20c809708f9 0x15c630f857117a9) (w 0x31b23b1c1cb0ec5 0x26cc58648818d6a 0x3e40a348918fc2 0x11c62408470828f)) (q (w 0xb520edc55703b5 0x2c22156c38b055a 0x80c11c83611af2 0xd8625a86cc85ab) (w 0x104244bc53913b9 0x193473948998046 0x29744d484f309da 0x138c2358e2c9137))) (q (q (w 0x22863268ca6913f 0x32b2451c4391c95 0x136c54148a58b1a 0xce41a986da9153) (w 0xb841af4353862a 0x62170c23f16c6 0x1744248c4911032 0xce236dc4db0b1a)) (q (w 0xd4618a838b06a2 0x16b423b816f0031 0x2654198838b8b5e 0x135432b858d0a4e) (w 0x37e26d80df09b2 0x37c1a886db0b9d 0x173a06dc58d01b6 0x198434085d10922)))) (q (q (q (w 0x37e2c6831501b6 0x35c4ca83330715 0x1a041c980df06a6 0x36c3308397071e) (w 0xa4a06dc3150b1a 0x5c2c6823f195a 0xccc73340df81b6 0x35c170835b0526)) (q (w 0x37c06d8017062a 0xaec19e40d78b1a 0xb8206fc20b0b5a 0x35c06f82930296) (w 0xc542c6801701b6 0x36e2c688a281af 0x37e46281dd0e61 0x77c1208e0f0809))) (q (q (w 0x35c2c685cf0b9a 0x18b45a3892e83bf 0x163406d84030b56 0x163470781df01ae) (w 0x18b45a388c081af 0x77c06b81dd0b5a 0x46c01c40d78b1a 0x82c1df833c8073)) (q (w 0x2194001886681b7 0x234c00188d483bf 0x25140018954847f 0xd4618d8a3685c3) (w 0x21ba1a9c2f3078d 0x167c75d438b8836 0x74c578438f885a 0x3aec1a443938ac2))))) (q (q (q (q (w 0xa6c3454397868e 0x138a1e3c3ad07e2 0x29bc1a544919482 0x3aaa26cc4c70266) (w 0xa9c04644db8ad2 0x5060a48140811b 0xe3a153c2ad0c85 0x17841c8438f8092)) (q (w 0x132618484c88723 0x115a0c4c1cb0311 0xbcc236445788ee 0x5c6179817088db) (w 0x1bf212ec0eb04b9 0x78c4df42818502 0xffe51c83fe83c7 0x4ea140c2811b69))) (q (q (w 0x3464485413b90c2 0x23e223bc5e50bc6 0x66a293c87501fa 0x167e69e81930566) (w 0x178e18488070691 0x21b22f2c5df0c81 0x19f42544641882e 0x26c63f44a98d7a)) (q (w 0x190e1ef8ba08137 0x24f236dc3ad0191 0x11f237ec94d0006 0x273a430c0990c06) (w 0x107c2d743b38766 0xd8604a836090db 0x4cc665881109dd 0x21be2a1888e9023)))) (q (q (q (w 0x26cc2a183c70e11 0x332c3e187bb0f0a 0x86c110821f10de 0x1d0c1a5855d0ab6) (w 0x21be09984c707a6 0x22de03280fb02c9 0x192c1a183c70d35 0x31c21a1c311061e)) (q (w 0xd0c1a5469b8986 0xd0444183d3068e 0x22ee58989888687 0x60416e86190489) (w 0x1ab433e867f051a 0x26341f388bb0d5e 0x70459f4181828a 0x3e426448bb80ce))) (q (q (w 0x1ce43b38a391ba6 0x2e5a464c76b0fde 0x91443e8e9b151e 0x4a44ca8b8306b6) (w 0x232e06b8315118a 0x39c293836510f9 0x23466528a42919b 0x92a46ac06710a1)) (q (w 0x263a125c76f0f0a 0x37041408837150a 0x25e41488b7d13de 0x231449889810f1a) (w 0x14444b2898d0aae 0x2ccc55548d9898e 0x76a46dc065081e 0x237638687170fb6))))))) (q (q (q (q (q (q (w 0x155c3e187db1425 0x2c9c6e988f891c7 0x8c4c4889f1b7e 0x370432583cb09c6) (w 0x2d44557883917f2 0x1204242849d0f5e 0x131c498858103b6 0x239647186e30aae)) (q (w 0x1e3447c8dd311c1 0x138c3398989164e 0x27bc34e83cb0c96 0x263c240848912f2) (w 0x28044d489c916a2 0x1b8c47287d30fa2 0x155c26388c511c6 0x238e28889888ce7))) (q (q (w 0x19d40e98be31c5d 0x1dfc5008ad509c6 0xf7a472c4c70efa 0x2ce215cc6190572) (w 0x1f0c3b7834b04a2 0x4cc6b5899b0e1a 0x21d41e582b91222 0x186428b854f10b2)) (q (w 0x23145898cb3188e 0x23844c488e312ca 0x171442842b98d32 0x7144628b2f00ce) (w 0x88409988e312ca 0x239e4c48b471222 0x149467788191cc1 0xf2c35786ab0caa)))) (q (q (q (w 0x262428b887511ce 0x21ac15581ac8a4b 0x371473088950d4a 0x239e462854f0ade) (w 0x2e9435686551959 0x2d1c48888c511ce 0x262428b8875038a 0x2142474c8e312ca)) (q (w 0x16cc0338445114e 0xf2c2fe820b165e 0x188447388e9174a 0x4cc11085250c3e) (w 0x23145a38911038a 0x145c43a88e312ca 0x8842f144459312 0x17f404145258266))) (q (q (w 0x229e32186550bc7 0x42e462854f0216 0xd7a453c8a70d59 0xb5c32e820f10ba) (w 0x21ac041863b0556 0x39842fd86a50966 0xf9c67788a70ade 0x7140858cf50252)) (q (w 0x23e429385251222 0x25c428b8875088a 0xae44bc85d51626 0x231449889810d32) (w 0x23844c488e312ca 0x130446a8c688217 0x1a9c5a842b98936 0xb5e38787bb17c6))))) (q (q (q (q (w 0xe7438488dd17c5 0x28042558e4f113e 0x239429082d71472 0x33d411685370262) (w 0x155c26381c50a56 0x260447c852705af 0x21d447189651262 0x23345bf8d408957)) (q (w 0xc544658cf501ce 0x21d40e284ab06ca 0x137c2ea89710a2e 0x42c4c6855711c2) (w 0x12ae4c488e312ca 0x8b446e867302d1 0x155c67a81310252 0x1f0a31dc8e312ca))) (q (q (w 0x11540238e010e6e 0x14ac67a85370c76 0x131c4988981038a 0x298c47189650aae) (w 0x145c4c446739312 0x21766438b108e6f 0xd9418a88950672 0x1cdc43a852701ee)) (q (w 0x2384462867301ce 0x25e44c4810b131a 0x298a255c9110956 0x26344c488a79d82) (w 0x12ac47189650216 0x5941268a208217 0x12dc3e187170dc6 0x131c09980fd1336)))) (q (q (q (w 0x8c44f44ab8612 0x1ce43da8d4d04b6 0x1d643af87611356 0x24dc1108a43065a) (w 0x21d244fc4c70612 0x24c429288cb8e6e 0x149a292c1ed1302 0x23844c485250a2e)) (q (w 0x40c1c6452591f2 0x1ce4194832d04b2 0x26043b3876b1472 0x2384110810b1262) (w 0x131c47c8309126e 0xe94678438d8a4a 0x373412c48d59302 0x2354549875f0e72))) (q (q (w 0x24c44c081030daa 0x227c01184c891ab 0x1d7c52e873904b6 0x2354521832d0eb2) (w 0x884085838d1bda 0x23e4184893711c2 0x227a1c6c525098e 0xe346a680f112d6)) (q (w 0x42c47082210a4a 0x155c39440f191f2 0x262447189650a9e 0xe342558a62871b) (w 0x262447c80f112f2 0x3b0458940f191c2 0x13264c488e312ca 0x13044c686191901)))))) (q (q (q (q (q (w 0x11e442884c91d82 0x4cc4cd87c30e2e 0x23141c6873710ea 0x25e447088e312ca) (w 0x149620b87aa871b 0x13242228ec11319 0x238407888e312ca 0x353436c40f1871a)) (q (w 0x3b3c4d58ab508aa 0x884387870d0fc2 0x203430b44458b12 0xd2c2e186d91c22) (w 0x8844d58a5d1a9a 0x15fc4dd44c98b12 0x1f7c5f884551d9a 0x154422288b70992))) (q (q (w 0x109403581330aae 0x162411084c7020a 0x16845e88258820b 0x3844401874703d2) (w 0x22dc1a586d90daa 0x1f7c3b78ecf0fde 0xc44187870d0e66 0x31043e187bb0f7e)) (q (w 0x1624082899b096e 0x4cc03580f112e2 0x259426389311302 0xe34110810b11c6) (w 0x3c64c48a6311c2 0x3c44888b470905 0x72c36641059312 0x1e9418f8851056a)))) (q (q (q (w 0x3a6c58888b90572 0x233408d810d0796 0x4a443e8b271706 0x21d40e288e1118a) (w 0xd9428b853b112a 0x155c07889110906 0x25944c481051626 0x1e1c61441e991c6)) (q (w 0x73c0e983f9079e 0x1e0c41c87170736 0x39c75e87c30672 0x14ec0f48cf51336) (w 0x155c28b8875038a 0xd9418a81051626 0x259449889810906 0x3c448888e111c6))) (q (q (w 0x186442c41059312 0x2b3c42641cf8d72 0x196433f8e610966 0x231435786ab0ade) (w 0x1ab20f4c3e719de 0x91212cc67d0ade 0x159a133cca304ce 0xd7c18d82930602)) (q (w 0x11b4205885104ce 0x238446281ed11a2 0x99c72342b58966 0x25c42fd84170b56) (w 0x96473084b3056a 0x33bc0e781e90c42 0x38920f4c6b907ce 0xb5c29b88db0c76))))) (q (q (q (q (w 0x4a40f4898d0ce6 0x21d429381c519ea 0x259426389311302 0x3c4488810b11c6) (w 0x262447081050642 0x11f2133c9890a2e 0x180c6a082af0832 0x39840f484b30ace)) (q (w 0x96443a852719de 0x2c4c0c083e70c86 0x99c2a78557131a 0x238c4b284c7118a) (w 0x262407889110216 0x370a078c1050642 0x3f409989bb0b2a 0xe7446c4105838a))) (q (q (w 0xa543a58e0d0226 0x4a429b88c30c76 0x26342ab852b19ea 0x7140828911005a) (w 0x259446289311302 0x3f4078898911c6 0x326c44a402d9196 0x25941ad82370a76)) (q (w 0xc54078836f11c6 0x4164c4802d0906 0x14ec44a811b1a81 0x238c4b28483020a) (w 0x3502082c989005a 0xdbc082887d113a 0x3c44c4802d0906 0x4144538910820b)))) (q (q (q (w 0x120c1b78cb3131a 0x25944c480f1005a 0x134c666402d91c6 0xa4c730831b0d02) (w 0x16344628c2b02de 0x2592082c6410716 0x1e14680410b91c6 0x7a618a835a8303)) (q (w 0x99e0b1854d02d1 0xabe15e847b0c15 0x248a15ac5571da9 0x155c3a142b98e7e) (w 0xe841878b4c857b 0x26a43de834685af 0x1fec2ec438b9356 0xc04299438d8e96))) (q (q (w 0x388470d8bee8833 0x26cc4d489c90a42 0x1f6c3e987d10f0a 0x30dc41d44458cd2) (w 0x160223dcbef0e12 0x3882264c5570b06 0x149e1d682ed13d2 0xad2299ca510a41)) (q (w 0x76a2a6c52114a2 0x159e3bd87830fae 0x38607180e10cc1 0x23b4241853913a9) (w 0xd7a071c8f70a22 0x24c36744839372 0x165629688048b07 0x9fc2a185311009))))))))) (q (q (q (q (q (q (q (q (w 0xae601382b884ff 0x19c418783d70711 0x6c40c68c8287af 0x2d320d8c0a90396) (w 0x71466b85571386 0x29f42458c1e8b87 0x272441789990d3e 0x2a4a301c7590dc6)) (q (w 0xd82125c6e30496 0xfb440d43618396 0x31e04880c68c17 0x217a31dc84501c5) (w 0x386c02346738622 0x255c0168946808f 0x1b3633489ca8cff 0x1b3e18488c91bd9))) (q (q (w 0xe42394c6191085 0x37841e247338522 0x12c1ae47a588aa 0xa8419747ab809a) (w 0x14e42a088868f7b 0x1fbe21784f68f7f 0x1aea401c4690a95 0x140438046bb8a7a)) (q (w 0x31fa406c50b0e03 0x125c194481b950e 0x20ec41b86e3150a 0x14e448044979afe) (w 0x2034422c9111087 0x3692426c50b0886 0x39ec0444851873a 0x140433f40898a42)))) (q (q (q (w 0x6a2082c10510b3 0x16341b48d990c62 0x9041b38cb88353 0xc743f88c010796) (w 0x79406b80e3060e 0xf2c3278d428483 0x25d4201814b06b2 0xdc06086690482)) (q (w 0x18b433185ab0b5a 0x16346578d970c1a 0x35c07181c50a72 0x35c0d480828483) (w 0x62041c58d195e 0x17ec1498e3b1152 0x186c61580830bfa 0x1634451858d195e))) (q (q (w 0x35fc49c40838482 0x198441284d31392 0x19a457b868114fa 0x17f4060800f0526) (w 0x32d467587e50bde 0x30ac6cb860d0106 0x163465781a90c36 0x20e06b80e30a72)) (q (w 0x20c18d85e30525 0x32bc0d48c2b0482 0x22aa041c0d70b1a 0x20e29c80830bb6) (w 0x16ac2d684e50b3d 0x29f441e85ef0396 0x1e144d988550f5a 0x35fc41d88350a82))))) (q (q (q (q (w 0x143c42d88770cd2 0x2192060c0e30752 0x13f4060824193ae 0x35c3068d970a72) (w 0x163465781a90106 0x36a41b64083820a 0x20e42680d70106 0x17bc060c64b14f9)) (q (w 0x1b8c41685ad0656 0x12443db87b503ca 0xea407e84c709c6 0xd9e2888964820b) (w 0x252a272c5111295 0x35c1b644fd8006 0xcbc37a8e7c8a1f 0x19a453e882f0dc6))) (q (q (w 0x38c4b3893b0752 0x17f40ee81e50a22 0x35c65a8d1f0bde 0xd9c2c68c2b1b2e) (w 0x27920eec50b0a1e 0x163449d894b020a 0x774205850b0a22 0x35c071850f06ce)) (q (w 0x20e041884d0a02 0x213404181a911fd 0x41630383928107 0x1d220d4c32106e9) (w 0x192441541dd875a 0xcaa1d6c3a90ca2 0x1b8c41680c18182 0x143e1d487b70f6a)))) (q (q (q (w 0x167e44380031111 0x38a2f1cb110671 0xf3c1f54005800a 0x1c7230dc30b073a) (w 0x2d64318c0fd142e 0x24ec00180f10752 0x924260884b0a16 0x18fc65185928c93)) (q (w 0x33476582af0126 0x193e0e588b3177a 0x624569854f008d 0xc044f685b50b26) (w 0x20c22584230c9e 0x131c4af89051166 0xc07885430a62 0x95c1548830808f))) (q (q (w 0x29f461486690ef2 0x8bc04585971c12 0x1b5459a872f0dda 0x11c02d8165025a) (w 0x1ce438a882f12fe 0x102c20789a91392 0x1d84371888b0a86 0x124442587590ebe)) (q (w 0x3f4318832f0a8e 0x3c426383a916b2 0x24742da893b0006 0x252c324824912be) (w 0x20c4ad81ed0a02 0x150c2ce40478a16 0x24744348e7d0382 0x145c1d4832112be)))))) (q (q (q (q (q (w 0x142c50d893b1096 0x259c6d483670472 0x4a44a583691966 0x22cc48285010f1a) (w 0x1f22023c04711ae 0x2412045c2d51d96 0x151c49d40f19d96 0x46c090822f9116)) (q (w 0x368c30381768553 0x152429a894b0316 0x1c843458153011a 0x1c944d989a90dde) (w 0x1c341ea8e0d05e6 0x348460c8b430e1e 0x4a4334895f123a 0x3dc0ae408d8372))) (q (q (w 0x19a40dc8527011a 0x23438c8868811b 0x222c3f483c906fe 0x2d1c3508cb312ce) (w 0xe6c04588d71976 0x217418a8365163e 0x3c400e8b1d0552 0x20c4ad83151166)) (q (w 0xd9465d8b470d42 0x22e482804701c6 0x1fe40868111045d 0xd9443e8b790552) (w 0x32ec350808b062a 0x11c0718365168e 0x18645b84047920a 0x1444023408b9b2e)))) (q (q (q (w 0x23622284c8808f 0xad40ed853d0b29 0x1f5c41289c91afe 0x142c42140f1905a) (w 0x203448840f7808e 0x5de6cc80f781ee 0x28b20c5c3e7039d 0x393c2908bf90e92)) (q (w 0x28e44e487830fb6 0x1c3c38687150e2e 0x50c0b4864b0616 0x374a0a1c1c501fa) (w 0x1e0c3b0808907c2 0x91c30e8482845f 0x1a4c2cf8aa1054e 0x1c5433a81290a76))) (q (q (w 0x130450f81f3045e 0x19403080671092 0x71401289590286 0x253448c893901fa) (w 0x77c11f88af0c7a 0x142c280867f00d2 0x2d1c07180470106 0x3dc332836b02ee)) (q (w 0x946468046804b 0x62c02341438a02 0x225c023418b81ee 0x20d412f422f804a) (w 0x109c36a42478fa6 0x17943a3870901f2 0x28e44d986e7065e 0x153429e852d048e))))) (q (q (q (q (w 0xea40e287c50a4e 0x38c0f685570cd2 0x1144046425f87fa 0x1b9c41983910ca2) (w 0x14f42f082471472 0x7b412f84970a4e 0xea40e2852d0a9a 0x2362ab80e30cd2)) (q (w 0x16d4046850b1279 0x50c11785390106 0x11c07b8b47004a 0x5dc28588d2811b) (w 0x23402380250a72 0x50e29c8aea811b 0x62c023808d004a 0x19fc2a08046804b))) (q (q (w 0x23601286bf0a16 0x5de443811b14c1 0x11c43e8b790a72 0x140433f808d062a) (w 0xd9428580250d7e 0x5dc2f1418b81ee 0xc541b2858b16d2 0x582117c8871156)) (q (w 0x1c0c0008041020e 0x13cc2408745111e 0x20dc3868a850c0e 0xd544cc808703ae) (w 0x14f4296822f0796 0x250448a8557038a 0x4a429c89390482 0x142c33f808d0316)))) (q (q (q (w 0x11c2da83210a02 0x601286bf01ee 0x2366a18a511331 0x74c41140f78aae) (w 0x41e07c80eb0daa 0x5a4227803d0511 0x11ec2b388dd020e 0x3dc1ea83cf1c1a)) (q (w 0x388429682471472 0x155c0e2853d01e2 0x9044a08915127a 0x3c61d486691272) (w 0x3c207bca4710cd 0x16d4280867f0a72 0x9435f80470106 0x6285800101c6))) (q (q (w 0x402385391625 0x1ae40008aeb004a 0x1f1c4b34001804a 0xb2023c511004b) (w 0x2562041c0030a72 0x18544084047808e 0x14c44d589a90e2a 0x269c3ac87610a86)) (q (w 0xea4263813301fa 0x204a078c003005a 0x332c24384a30622 0x26a4429897f116e) (w 0x138c3db87af0e2e 0xd0444185b5100e 0x2b12083c133098e 0x140402341618612))))))) (q (q (q (q (q (q (w 0x154407f404795d6 0x106020881081ff 0x208a0c5cd110d61 0xca45e183f9052e) (w 0x28e44d987150ef6 0x7143b3876d1356 0x75e1d480f901d6 0x1e6c3a488b114f9)) (q (w 0x15544d989a91786 0x268c387870d052e 0x1240b387cf1422 0x75c1a48daf007e) (w 0xea414783d1079a 0x71409983411106 0x75e07c80eb0612 0x71414783cb039d))) (q (q (w 0x62a117c001008e 0x6620c5c6250aee 0x26604c819b033e 0x2647308577188d) (w 0x12942f381cf00fa 0x39c117839b0b6a 0x75c44a84e90cfe 0x16d40008249008e)) (q (w 0x564190807101ea 0x11942f38e608133 0x15444e8874b112a 0x1241368ccb0aaa) (w 0x1bfc0c5872d072e 0x16d44c0867f19e2 0x13a412483411106 0x5641908071038a)))) (q (q (q (w 0xd244d4870f1472 0xf341e883cb0612 0x335438689ab1bd2 0xfb40b080010266) (w 0x1c3c38a8a390f06 0x4099809919aa 0x32ca04cc1c5008e 0xf3416b416186de)) (q (w 0x2640b080e28317 0x3840da4161808e 0x6d66598046833f 0x4ea0ebc51710c9) (w 0xc241a38345008a 0x4ee27e893a808b 0x220c1a386730695 0xfac2fa422f8682))) (q (q (w 0x2014400827b05ce 0x1474237848b0e96 0x2f0c3458ae30d3e 0x19a4125882f1076) (w 0xea418483411106 0x220c1d887f4848f 0x97e194824b8682 0x277213dc5871ac5)) (q (w 0xf4c123429794d2 0x10fc5ab42478d0a 0x142c14b88588553 0x145c28081de852f) (w 0xa5e285829703bf 0x1c343b788b70685 0xe2c3e1877b104a 0x131c1e981331996))))) (q (q (q (q (w 0x8be45b822e85ab 0x1aa216bc00f08c5 0x171442543438aee 0x186404583cb02e2) (w 0x252c09988b30d72 0x21ba1a2c001052e 0x3414467883b0ede 0x19a426383411106)) (q (w 0xec1608242868f 0x9fc1e3888f1b46 0x26ac4d985430ef6 0x174c10c834b0ece) (w 0xd0444185b50c1a 0x156c2ae83d30cd2 0x20a441d403b8846 0xb5401d8d05068e))) (q (q (w 0x11c33483d30e86 0xb44af88d7068a 0xa5c4a580010266 0x17643cb8e568077) (w 0xd0444187430aba 0x6c1b781b5005a 0x252c09d803b0492 0xa5c00085b512be)) (q (w 0x6e288850101c6 0xf2c1e9808b008d 0x6c166403b8002 0x5416b401b8a16) (w 0x6160c281628117 0x14040dac2bd1271 0x32ec023850b128e 0xa5c000836f1966)))) (q (q (q (w 0xe1a121c01b01c6 0x1b0c06c884705ca 0x1ae462383cb0a9e 0xaf40238619039e) (w 0x400d83411106 0x140449c8941052e 0x153c17280d884ff 0x430c8c470faa)) (q (w 0x78a06cc01b052e 0x381c2e184230736 0x211c26080d9008e 0x251c6b2803b02e2) (w 0x140449c813304fe 0xa5c00d800111a6 0x138201dc50b0486 0x6c07182970a02))) (q (q (w 0xb6430e8ec881b3 0x163466080df114a 0x32ec35f836f01b2 0x6c07186850006) (w 0x14e442c40d98076 0x6c01d84df01b2 0x142c28089388037 0x36628588588077)) (q (w 0x35b415384411b21 0x73c1ba86771806 0xc8400083411976 0x129400d829702b2) (w 0x37e02386b30b6a 0x6c190807109c9 0x14040e7c29702b2 0x98c15440df81be)))))) (q (q (q (q (q (w 0xdb42fc8731196a 0x78e00d83211976 0x294c6df82eb1615 0xe740b4812b025e) (w 0xa740e28cd5153a 0x269c5908dd30cd6 0x26ac51c87150ef6 0xd0444187670eda)) (q (w 0x253407e80010612 0x56400d832100e2 0x15645164243852e 0x1b6416182cb16fa) (w 0x29dc5d7812f1b5e 0x19ac0e283d31a1a 0xd0444185b51ba6 0x253400080fd0612))) (q (q (w 0x56400d832100e2 0x93c2d3427f852e 0x2a740b483a5176e 0xf4c53b83f3073a) (w 0x16d40978309038a 0x1d644e4800101fa 0x28e43be87610e2a 0x73c0f1824304fe)) (q (w 0x18e401d80df0a02 0x56400d832100e2 0x78c1218d0d052e 0xec06f8501039e) (w 0xc8403880010c72 0x37e14b81590036 0x73e0fa88a11485 0x2b320f1cd9b1ba5)))) (q (q (q (w 0x177449c4243873a 0xa5c00080470a72 0x322a13fc0df0cfe 0x19fc13f86990132) (w 0x26606f801b052e 0x374c164803f0b4d 0x1c5c37189c502ca 0xec41d187c30ede)) (q (w 0x131c3a784f104a6 0x256c49d813301fa 0xfe184894b12be 0x582129cc8b1295) (w 0x362c686427f857a 0x128c429429d8cd2 0x1d3c4d387591356 0x11ac40842a78612))) (q (q (w 0x4dc28e895f1486 0xc242558539098e 0x1d644d489ab01fa 0x14e44a542a99442) (w 0x42da82a905af 0x3642808511052e 0xb6600d81ed01be 0x168c2d085f11131)) (q (w 0x2cd41a4878904a2 0x18403289ab0fc6 0x374c0f187590ebe 0x7b418483411106) (w 0x16942f98cf084a3 0x2cd43c4853d0822 0x1f8c6f481370daa 0x220c3ac875f1356))))) (q (q (q (q (w 0x24ec0f683090682 0x3e428589410a22 0x4cc32684cf04a2 0x37c06c82d90076) (w 0x34ac14b801b0002 0x7b406f80d90612 0x11a09bc0010036 0x12dc2a78557188e)) (q (w 0x142c49d801b0612 0xb6401d81330a22 0x94609b8001052e 0x26a4278839909dd) (w 0x87c12583ef0eb2 0x3e403281e2843f 0x87c0e287c483c7 0x4cc09b825103c6))) (q (q (w 0xb6401d893b1282 0xa5c00083090b6a 0x37c06c850b0a22 0xea423941378036) (w 0xe3c2168795028e 0x16d427884ef090e 0x37c06c83411106 0x414b81330036)) (q (w 0x7c41d185a683c7 0x1cb40a3832d199e 0x1b8c6f483970592 0x16d40f187c30ede) (w 0x36418483411106 0x4cc09b801b01be 0x1d320f8c001052e 0x5843348d7f04f6)))) (q (q (q (w 0x1eec55788d31072 0x16d401f8ccb0a72 0x142c28882970612 0x6c06f80d90a02) (w 0xfe00081370b22 0x78c0f884770f75 0x41a0803f0092 0x78e09b801b0642)) (q (w 0x142c0f8c51104a5 0x87e06f80d90a02 0x11dc0b285430081 0xc841a080fd0a3a) (w 0x155c0b040418266 0x2abc020893b11a6 0x12dc3b3876d0e2a 0x4cc01f81e30692))) (q (q (w 0x6c18485b5043e 0x142c28882970002 0xfe09b80df01b2 0x131c49d827f11a5) (w 0x409b803f043e 0x3642858511052e 0x183404c403f81be 0x24ec49e88d31982)) (q (w 0xfc280850b0a22 0x16341d482a68083 0x4020853912b6 0x37c06c8511052e) (w 0x87c020c03f0036 0x163420581068133 0x7944af895b1a3e 0x16d407e82a90a72)))))))) (q (q (q (q (q (q (w 0x144414b80010036 0x26401f80df01b2 0x1ddc1a44107843e 0xc2421f8b570432) (w 0xa5c10f81330036 0x24f4288893b0002 0x4de01f850b020e 0x214c38a857f02c5)) (q (w 0x79419687590ec2 0x6c18481371a3e 0x414b821f0266 0x24f42c685111276) (w 0x4de01f850b020e 0x11c0e586270e69 0x4cc27989430a9e 0x22ac0008297043e))) (q (q (w 0x144449d8cc1110e 0xfc2858107127a 0x1b8c12f834882c3 0x67a0f1c3090ede) (w 0x26dc313807d0eb6 0x250c0b0854f008e 0x55c63b842309e6 0xd04107800b0012)) (q (w 0x924280832102b2 0x144449d8cc11156 0x1f0c01f893d0b1a 0x3ac07c81e503c6) (w 0x142c0838941026e 0x36404c821f0266 0x400d829701be 0x19f407081988017)))) (q (q (q (w 0x32d402f84171732 0x35fc15b82b3008e 0x34f40f1883b0016 0x1404190834103ca) (w 0x26412480df01b2 0x2504000821f0266 0x3304306858d110e 0x41c49e85111276)) (q (w 0x3ac073803f0a16 0xa5c00d813701f2 0x35fc39480468017 0x8641a4876f1076) (w 0x2c68f843f16ae 0x24ec49e8cc10c1a 0xc2410f8133020e 0x144414b80010036))) (q (q (w 0xfc06f80d90a16 0x24ec12682a88017 0x1040dd834902ca 0x142c28885b50266) (w 0x1c543ac89ab01ea 0xc2400583b30ec2 0x400d80df01b2 0xf1a000c21f052e)) (q (w 0x1b8c301877d105e 0x269c2a185311472 0x19a41d483411106 0x3b1c345400b87a6) (w 0xdbc071401b8762 0x1063348ada807f 0x20fa023c3d30ec9 0xf4c566405f8372))))) (q (q (q (q (w 0x272404d40998612 0x1dbc54f409b9352 0x103c0fa8ca681b3 0x3863cc80e281bf) (w 0xd2a083c91f01c5 0x47c0714137844e 0x188468e86aa823f 0x5862ba8aa482af)) (q (w 0x194418582c510e1 0xfb42968d4307f2 0x28e44d487830656 0xea4387870d0e2a) (w 0x454071419f838a 0x142c29c88d2822b 0x2c9c07141bb91c2 0x7d629e819e83c7))) (q (q (w 0x5a210fc31901c5 0xcaa0cfc1c5033e 0xfe416283ed0da2 0x1ae4677424b87e6) (w 0x94e1f3825884a3 0x97e04a8c831541 0x38a13dc3bd01c5 0xcdc07141fd83fa)) (q (w 0xa5e19d80e284ff 0x38a104c20901c5 0xce407142a7932a 0xade1b280e28553) (w 0x38a08cc11901c5 0xcfc07142d9867a 0xcde4e680e28633 0x38a19cc99701c5)))) (q (q (q (w 0x434071411b8236 0x44608880e2821b 0x38a090c12101c5 0x80c07143338666) (w 0xcee1b180e28407 0x38a18ac31501c5 0xedc0714317862e 0x81610280e2867b)) (q (w 0x38a105c20b01c5 0xc841be420d841a 0x83e190820e867f 0x38a10ac3210429) (w 0xcd407143318662 0xd161e080e2866b 0x38a1a3c3bf01c5 0xc7c07143639602))) (q (q (w 0xd9643e80e2863f 0x38a1b5cb1101c5 0x2d1c071436d9612 0xdd65b680e286df) (w 0x38a1bec39501c5 0x2a440714387963e 0xe465c180e2871f 0x38a1cacb7501c5)) (q (w 0x30c407140e581ca 0xe6662980e2872f 0x38a1d9cc8901c5 0x162c07143b798de) (w 0xefe63080e2877b 0x38a1e0ca8f01c5 0x2a5c07143c99992 0xfae6a580e287c3)))))) (q (q (q (q (q (w 0x38a1f7cc7501c5 0xc846ad43fd926a 0x109e6ee80e28823 0x38a220c7b901c5) (w 0x3aa407144459c16 0x6b60d680e288a3 0x38a231ca2501c5 0x16a4071446b9d32)) (q (w 0x11ee49380e288ef 0x1c2021c04301c5 0xc8403440718642 0x64e190819280d3) (w 0x38a190c3211bad 0x1e8c07144838d1a 0x125e51380e28917 0x38a01cc03901c5))) (q (q (w 0x36c07144a3995a 0x35e06b80e281b7 0x38a0f4c1e901c5 0x166c07144a598ce) (w 0x12de29480e28957 0x38a0bbc17701c5 0x194459040e3914a 0x1326011802109c6)) (q (w 0x133e4a28001127d 0x11f2270c58d10d9 0xcba272c095082e 0x3b7c5b744fd83ce) (w 0x133c001894e8a3b 0xc5c19e82d88a53 0xe561ca85ae8a6b 0x148a0eec3a103b9)))) (q (q (q (w 0x61c3ab88b911ba 0x14fc29781b90756 0x26a456a8104830f 0x3832082c77b0efe) (w 0x2c3c0828cf70b0a 0x14bc2ab81bf0e96 0x3cc11645238a7e 0x383458581d315e2)) (q (w 0x16142908561079e 0x148c2b388dd19ee 0x2fba079c557037e 0x27243ed852f08d2) (w 0x1614386871711ba 0x3a411645238a42 0xf2c3e08cec81d3 0xe6c38e8cf7179e))) (q (q (w 0x25f46988c0312de 0x1604234852f125a 0x1f6c4c585411312 0x1c3438b852314ba) (w 0x24b44be81050726 0x26cc060410581d2 0x7346ce40c19472 0x19f42b586a88a47)) (q (w 0x2bc42348b0e8a9b 0xb20adc0f902b6 0x11bc2fa402d8006 0x14444aa456194fa) (w 0xcbc0738d928aeb 0x1354269808a8b0b 0x116c03a80b28b0f 0x9643168a088167))))) (q (q (q (w 0x134025835e8b17 0x15402b45958896 0x17f410585b280ab 0x15de2bb8c4480af) (w 0x3a6c02ac0550b29 0x61e0c380f28b2b 0x106c02b85db0b29 0x262a2cbca810cba)) (q (w 0x176c2cdc2bd00fa 0x106c02b850712c6 0x13e42858955121e 0x224a2cec4df13ba) (w 0x168e08f859f8a82 0x162c00a4395872a 0x262c1ca837b0166 0x165c487859d057a))) (q (w 0x14342ed80110012 0x141c4b184df13ba 0x1a9427c850b12aa 0x2a0432a841b0b66) (w 0x23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,16979255381),(2,8412152194057900466201),(3,1837536825003573292),(5,314474552821509697308184715289),(7,119860593524869),(8,69218862422751812028178484),(10,119860593524871),(12,119860593524883),(13,114859316620756203868667949),(15,1261025489527685125),(18,1144037459110846549),(21,7674638256168252850309),(22,8322211925),(26,136904298651817),(28,59243416400315122732539956),(29,16710811732),(31,136901614182452),(32,4686036004052832485408),(33,1148557008703864884),(34,767548819398283230912360677397),(35,4686035974915774218262),(40,1022421581367271574),(41,38387232159450403762200638),(42,7674728344656025108615),(43,125907236134964),(47,85771570913305),(52,1139537709519003701),(53,3837386685925652897799),(56,9335092916379678318617),(57,7748194942240954539450896461873196),(61,693309293373984481352859516953),(62,140200551743650),(65,6510272597),(67,124830114095222515898785879),(68,122113314269300151107788832),(69,981900731069595794),(70,38388006895683748747452441),(71,1860056471401062422),(76,4685743240939995136020),(77,1022576860456655824562393112658),(78,4422080338314117699579800034803847),(80,1216014784571498502),(83,1265563178176782358),(92,4685909891718528237593),(94,15503483006),(96,15385147566804842225684),(98,7674566190327542120583),(99,62870636581019528467644549),(100,1441184869127495697),(105,1270064574820999191),(106,1008892084880678937),(107,127008962437172),(108,1950092727203307558),(109,9335083923479846879284),(110,127008761045158),(111,257522057164249040121491521541),(112,64383048409769164197863476),(113,127008962355252),(114,118208037281844),(116,3468379716619109343251),(119,1724912745834659862),(120,32040297747438610395078681),(121,2576128492271751800853725983252505),(123,14362001432),(127,1540284404982276118),(128,68007870329103000978653317),(130,8052730660229118212299733325815833),(131,846777896961876020),(132,140204713115805),(133,16912449632),(134,86321663205428),(136,117107988783156),(137,38386863039906499495460884),(138,86321931657268),(139,428359293447726618612752400430),(140,117108257234996),(141,86321663090740),(142,7859159740101682143365),(143,117108525670452),(144,117107988668468),(145,4685936917164583174191),(146,15034130528),(147,13208364209366676987945),(154,85772108308513),(155,11437445230550092996630),(156,4685909891718528278553),(157,1139533865390080096),(159,9224371949235441213587),(160,824242854582845526),(161,1144051203006505057),(163,14499438108649850052614),(166,136353871487108),(168,16644759636),(171,9445881521099062771887),(173,32154218092820564943392167222132992806042644660230),(174,136904230830164),(175,1153061709319962807),(176,1153061706769203362),(181,101717107875892),(182,16980418723),(183,15503999183),(184,279245718563242001),(186,68627115144758503900436649918075142163),(187,7822090597270244720668),(191,507587455961990950708201242668),(192,1950111969126457361),(194,96724396025092382354776086),(195,2576128492271751800843279817449489),(196,67102135271651103778979985),(197,562982392705581078),(199,62870636581021727692275848),(201,76168673036345256067563573),(207,170158797820741757707687475583432677031944),(208,1004406081533935756),(210,122113314174696520581120029),(212,833265997897203765),(214,9408623198495906701364),(216,67103057689934427164221585),(218,529902414568618331010683559961),(221,1135044006570106920),(228,695799682665359981947662966804),(231,257522056684557133011377881093),(233,10330568516987066195975),(234,138003005079700),(235,136903425425432),(236,1139532766214004893),(237,124834577955048838641868832),(238,1842040974185308206),(239,139104932757528),(240,1040432681274671254),(241,1121500773102043188),(244,828762947891413044),(248,1121513969187528790),(249,9335183031809378451618),(250,46691668915620048241965111133295812628),(251,16644841556),(252,115465033918153988346667033),(253,6004316231099598000573751083728900),(254,95119098552372),(256,67102135271651103980306574),(257,92919806599220),(258,125905424130100),(260,828757449729155124),(261,125905692565556),(262,125905155432500),(263,774711505958502453),(264,963856088674517077),(265,1026915284316102788),(266,1026913085091250229),(267,77380661434337277001351325),(270,140752589668385),(271,12013690932),(273,89464348038143194538647559),(277,309517049491862665987245850668),(278,3468379716618840866835),(279,51513264173823492832552645276297535510),(287,1139528367697362984),(288,14227767320),(289,2287662006658413101076),(290,1035923583082487942),(291,4686036000754431860777),(293,435612607086797223265232412327411653541908),(296,140204444344510),(297,140754602909879),(300,140754602909886),(302,3209972179399069605907),(303,626460531585038719437711319185),(304,824256600089084054),(307,1012719580152844817852717539348),(309,140204377382940),(310,28412966809682178847457300),(317,103915459944500),(319,846777896962129972),(320,262470492148165809932799000625),(321,1153060604506030237),(322,38085074311363111413989420),(324,6247244631740855176926266120110086),(325,139104060399804),(326,1130507972356915350),(327,26296424243129542303285273),(328,314470321470415540720478142508),(329,102266259734690),(331,828760198978109492),(334,4686036005152478371862),(337,122113314269300151577575456),(338,487301963811353673864738312059618219671556),(339,855785096552300596),(340,846777896961998900),(342,105016045478050),(343,138554371768461),(344,11806353090425982754833),(346,14093884498192760496175),(347,136901614297140),(348,262470492258846274375257702421),(350,4686035998007800291353),(358,136903425523796),(359,1648386740299874367),(360,124825649438156246720233486),(362,2576175536713327825010979210862617),(363,1008923972664475733),(364,846774597487591476),(367,140751381332143),(368,139104865665236),(369,1540347084392816662),(372,127001042673703),(375,139103590449316),(393,1860040528281354290),(394,12282388532),(395,12550823988),(396,846777896022474804),(399,1121499673590530100),(400,851272699623800885),(403,117112082899092),(408,103916265316404),(409,101715899752500),(410,103914923008052),(411,6936696433976699617332),(412,6936804526965497307188),(413,101717107744820),(414,103916399468596),(415,1116994423688986677),(417,1153061709118554319),(418,139100905775156),(419,139100905906228),(422,9150409305613543809165),(423,1540300897656692758),(424,860288146155643045),(425,1441220602986995729),(432,112710479126663),(433,846777897297674292),(434,828762946817654836),(435,138555176222816),(437,851275997957562420),(438,1121496923536261172),(439,140754199961652),(440,9224227824150620070045),(441,136354543165644),(442,846777894210412596),(443,9334836216703174738065),(444,140204713124047),(446,140200014716980),(448,1720444882952626235),(449,1010197459362780702218998349890),(450,127005875118215),(451,828760199582089268),(452,126035017979635242799349786),(453,15237402456538739040278),(454,262475026394806660183716544552),(455,1139514621251829812),(456,828762948495392820),(457,8052809885368284702762095335383058),(459,140204712501300),(460,77380661294716891050516532),(470,563009332619681812),(473,64382089098034530724585524),(474,307041168527758110209454997532),(475,959348643239198748),(476,127008962683044),(477,1387141674538803220),(478,1121500773101920308),(479,1148536114828992564),(480,8449437548707335872564),(482,12986944728737727643665),(483,14020966716627682312237),(484,8449437545957482864692),(491,15385156547615750807578),(492,314473646274736963223181254703),(493,11732696719070832541745),(495,1148522920622260386),(496,828762947757178932),(500,29318738738110273448755220),(501,9408636703796895031348),(502,11807303344999421444116),(503,7859258840734296490036),(506,1148557008099885213),(510,1153060607123234868),(511,8458022326779394266463513256206342),(512,18135916674775919785852948),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(520,887303695867617333),(521,1459221259950268420),(524,102266460979345),(528,1026937276964839556),(531,824254949345116212),(533,1468220762757849094),(534,1468229558850871302),(535,981902929958592674),(536,3578916077418162888726),(541,127008023109777),(542,1035945575865442438),(544,1031424930250530868),(545,136901412257846),(546,855784545856962612),(550,29319661129369800717606937),(551,232759023736076107084845989908),(552,5608481308422950846488),(553,139104060465340),(554,15053020595190753755202),(555,9371981930071911170222),(556,923326993851793540),(557,932334193106534532),(559,986377388634980484),(560,4685936918815998140441),(561,846777895552704564),(563,1459212464192790532),(564,1585320401457225760),(565,1031427681043161140),(566,3837107434709196111889),(568,108211478896886720404004943),(569,26296424243129542303227924),(570,9445868003702573760684),(571,1139527816062410804),(572,84628386433217748785111057),(573,1139511871331786804),(577,9482766002593492795444),(581,55314850262481736611979316),(582,9445804942310728138925),(583,1153061158020030629),(584,25692699239116721896062996),(586,232759023736076107085114449942),(587,959370087072161844),(592,18135842811238431282331656),(593,125909249400884),(594,1130504672546816052),(596,140203236532443),(597,824242854515867700),(598,1153061706232332450),(600,3210116305033915244569),(603,117112082309172),(604,26296350433634148407255060),(605,923334141616988300),(612,841892317138354110433968857093),(615,14227914836),(616,31435871731111196889522201),(619,139102919516317),(620,26297272838396777641328665),(621,140202699489376),(622,38386863039906499495591956),(624,127008962281605),(626,8707894641468544098449),(629,15089733919008555704326),(634,228702579818528),(637,1153060609539743912),(638,11363464594522804396052),(642,25691961333321128002977817),(644,9408979025200753795217),(647,1535796199658266644),(650,1148544363783618662),(652,262470492037476332793191866409),(654,1153060608197296316),(656,1441221702901375008),(657,1153045214564819101),(658,1031437027898433672),(659,4612235513110284541984),(660,1139537163924963430),(665,1724948479425716256),(666,842263300809064500),(674,125909249589357),(677,307041169597786374370585231388),(678,1153061708313092311),(681,122408425186410819356295234),(687,172884213794315999365151217887529065201710),(688,114861382656092462492590124),(690,1153061707440578720),(691,11843381705806361255968),(694,136354408882380),(696,140204712845519),(698,15101247574),(699,1148548762098589886),(700,10330415394599735599109),(705,7674624745370176069774),(706,93095737678494378804813860),(707,117112150016204),(711,15436906723),(713,8523220015354763034774),(714,62871374567894211116679303),(717,5030510526790408831916151765655577),(718,8449568157495179845684),(719,136349911851105),(721,9150544409202573189172),(723,262474118076930293647676858374),(728,1130533264211607716),(733,124825465155388385798840342),(734,15237582613719651172374),(737,314466089639624969573263155222),(739,11474370266987869290534),(740,8375677594009993519254),(741,762647537465770511650624282660),(749,15369674915),(750,4685968444013389733913),(755,140202431127709),(756,1040435979809603719),(757,2150190453584401461496005454520324),(758,3468379728164182761491),(762,1639370194458083372),(763,14631444613),(770,12618036868861837647879),(771,1540282755445891091),(772,29319919505397767626555414),(773,435612607086737796702331885493606645022724),(779,1648386740299874350),(781,4685927890723740713001),(785,32038674262801896899411984),(788,31133308234798268361678855),(789,1144045712428351662),(792,25691887514813037763829777),(797,9408969982263881269300),(800,15504023757),(801,9445881505702342918306),(803,115465402853036562720612384),(809,127008962633926),(826,10330559516384881221654),(831,138552828133500),(833,1144052860663316671),(839,1144040762948034725),(845,8301823051074750234764),(850,15369609380),(851,262474421489161483201370275844),(859,9335034403677772824780),(861,314474553005990655441970348076),(864,2576175536713622981926657091674158),(865,2535563673064448460006931931799569),(868,115457101795687044351639596),(869,1544752266052026376),(870,4686036004055584063548),(871,31133566376633007601950745),(873,1062963875027329157),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,1441220603255398417),(878,123315045764145496063590466),(879,1126024165952250003),(880,1148555359906676919),(881,3547445),(882,117110270566547),(883,1387177408666705956),(884,2287666498711490560008),(885,1040432131183337622),(888,9408978992213727133853),(889,3350799),(891,3481873),(892,779210706197250184),(893,123315045764145495258267714),(894,1139536064413335652),(895,1769972931565568044),(896,1139547609150963766),(898,2629943),(899,17614238560735380151424580822902341649),(900,262470492037476332793191841836),(901,3350807),(904,140203706269883),(906,3514649),(907,3547417),(909,3219739),(910,1441184868859060241),(913,3350811),(917,1335320),(921,2576140869556192473976843096408108),(923,16912687228),(924,3481897),(925,140204712960188),(926,3547433),(927,14352044320389790793794),(928,14499618272979467206722),(929,4686035996358532849689),(930,14794766178158820032578),(932,1842030525603495980),(933,14942340130748496445506),(935,26297272838395678129823769),(938,11252991316006586122306),(939,1261030437329993745),(942,3121461),(945,67103315912816914985099409),(946,4611965271844411670550),(948,3137847),(951,3547447),(952,1035923583082487951),(953,207993875794555023565875363844),(962,3547457),(963,14942245541958624911366),(965,3252549),(967,3318085),(969,3252551),(971,3252585),(973,1540298698364862486),(974,17114603665),(975,13134568225872583925796),(976,954843394345042004),(978,555406626740433578801424519068819323617297),(979,1143994578694602878),(980,963850593599782998),(981,855785096552194183),(982,1441205211099373585),(984,140754468438189),(985,38387195256953955764576297),(990,11363685274753373151252),(991,116558702551137),(992,886471457400942560273295024160),(997,311992929976338370547801489474),(998,17047396478),(999,215419702752330945951726510088),(1003,3514721),(1004,13134545706772720951337),(1006,684627416702812184),(1008,3416421),(1009,3481957),(1014,3449191),(1015,67103426737417438857805974),(1020,1008886589873487968),(1025,479138177808791629520237438207410460426268),(1026,274854729019115366590001463342),(1027,6308091860250353609142682482032660),(1028,657604719426961424),(1031,32039670540121858879045636),(1034,17114833101),(1035,126034354072493372836585513),(1036,15369781453),(1037,38388006954230545581228102),(1038,51177427936563469212387987541813526534),(1039,136354073264332),(1040,1116993323170717828),(1041,29233154995240032919033185300244865282274670821380),(1043,986391683225854100),(1056,122406174444903459155132420),(1057,954863184950075446),(1058,1135023666544517174),(1064,1387155418434150425),(1067,1013406683718885509),(1072,936861435589664925),(1073,21103644531930653950168080560643186694),(1077,140752857964720),(1084,139105000087740),(1085,1139537713747878076),(1087,936844940499099784),(1088,140204712902818),(1089,1491011),(1090,855785096552431751),(1094,32040223973969267557703684),(1095,32040297760945562395926534),(1096,126035128867289459990233148),(1099,8389402648),(1100,1459212463857246217),(1101,8377363106487111451337596602859560),(1110,8301958157414907936913),(1112,1837528577726857282),(1114,9334984841538728763528),(1116,279245718563225617),(1117,31433842382079911780335633),(1118,140204713124028),(1119,136348636086288),(1123,115461676867485035196833886),(1125,16912449560),(1127,4685968444562810036279),(1134,10367642179909597126688),(1150,7563957791726800871560),(1165,2213848007116409045024),(1172,1441205211233648665),(1173,7674638264415596716168),(1175,136349240836228),(1177,15384967400829514850324),(1193,1153061709118447799),(1204,779215654804922503),(1215,10330568516986596392967),(1217,14093884496543895789647),(1219,32947139744644019507281964),(1223,12618036870511105556559),(1224,139105000063037),(1228,1720444885033271358),(1229,1540282755446382614),(1233,28412966809682178847457288),(1234,11363577188362316300313),(1236,3383639),(1237,3383607),(1238,1265545583842869270),(1239,18740379584583234373206036),(1240,25691961310803128658108438),(1241,3416445),(1248,12655038443398636167190),(1251,140754603188429),(1252,3383679),(1257,140204713124076),(1259,1253460),(1262,688152),(1263,9408839379524223475862),(1265,10201333784),(1271,38387453493361538668937248),(1273,9445881510652762488994),(1274,10268442710),(1275,7932847631706153353351),(1277,38386604889072259125649433),(1278,1148519072331514006),(1279,1148519072331612310),(1280,3416405),(1282,732894054785826105828500078600),(1283,115465033918161135642271766),(1285,140204377366732),(1288,2213825479221123923976),(1300,968383332164452484),(1302,15053020599039514230850),(1304,1153061709319749822),(1306,16644784337),(1307,105015844151461),(1308,3416373),(1310,140754468577468),(1313,25692699239112873404039188),(1315,1253462),(1317,257522057164249056065618214932),(1324,1117009262330699801),(1326,3383655),(1327,1720444883154198590),(1330,1144045712428294318),(1342,1711436586065690677),(1343,2629929),(1344,125909249728676),(1346,3449175),(1347,1724930340168548422),(1349,38387896201690914952200230),(1353,1387141674270367780),(1356,12618144956902162448454),(1357,139103590695117),(1358,1441221703438303264),(1360,1139514621251829917),(1367,3514711),(1369,1860038328989663302),(1374,11363757346091440709657),(1386,3449113),(1387,136903559659604),(1388,1445724208050831420),(1390,10330613552982870114321),(1391,28412966809694825110355993),(1392,136901412159542),(1397,139654687866964),(1400,1787965337157812228),(1402,10330613552982870097937),(1404,2287643989510319243286),(1405,130855843790957),(1406,1842030525804879918),(1413,1783483730447679532),(1415,14610298737421724516418),(1417,141303955308668),(1418,139654687866976),(1421,10957834409676634619940),(1431,18740379517029239962648584),(1432,1843224),(1433,1265558230038773780),(1435,136354475253845),(1438,2629913),(1440,118854636663162253121731854344),(1442,9335115446478148223133),(1450,16711950520),(1455,25994340335139282386731012),(1456,9408956471458153259031),(1467,14094753694022032130095),(1470,4685968442362444513312),(1472,1076461478293684399),(1476,13208364209916567396390),(1478,8301827554674377588872),(1479,6936718953624775065733),(1480,136349105922089),(1481,1071978770998018193),(1482,6494006103054195196039),(1483,954848893111279751),(1487,1720444885033402430),(1488,9445881505702812680354),(1493,886471457437845056170932953120),(1496,1026918033095172228),(1502,7674638256169058181253),(1504,13023973324872827199510),(1506,136353871274081),(1507,1720444884831576111),(1513,3099395315889445421062),(1515,1153061709319749815),(1517,1396146124343336982),(1518,1148547662855405744),(1521,10330559509787811454981),(1523,1396172513025081391),(1524,255044968012293734397450125334),(1528,13134550210374361849933),(1530,140203236540631),(1533,1441221708136013856),(1534,38387453479833145385943057),(1535,207993875794555024665588318212),(1537,17114833084),(1540,140203236311206),(1541,68916594074378699415814276),(1543,968378385771675814),(1549,932341890627543180),(1551,269902968788186869195566759980),(1553,9334908288592877338781),(1556,1819512527466668073),(1561,981902380337037398),(1564,4686022485557973057568),(1565,136347831246934),(1566,9150521906049991196817),(1570,1148548762098712766),(1572,38387896201690915220488221),(1574,9445881514501657575622),(1578,4612235516959716245536),(1588,29319919473846178935898120),(1589,8523395679381877997718),(1593,4685743240939995267094),(1599,1720444885033402462),(1600,9445881514500113580177),(1601,936844940499099788),(1602,140754603163823),(1606,1121513963348828246),(1607,140203236540614),(1611,136349911851093),(1612,693271812246240726328182636550),(1614,140754468946149),(1620,62870636653085369849487496),(1621,120410819035284),(1624,129757876101284),(1625,17114800312),(1627,6457112614906776092808),(1629,16980582584),(1630,69520245219352135872135336),(1634,1035925232349929606),(1637,12617964804669589348377),(1640,886396504000112941366606348311),(1642,1261061223655587860),(1644,17114833071),(1645,140754602934447),(1649,140203236540623),(1651,1153061707440578750),(1656,1819512527802261548),(1658,28412966877236173258014740),(1661,36875853429412795251048468),(1662,1148557009912316094),(1664,1441205211233591313),(1665,1116979029653635204),(1666,1720444884832075831),(1668,139103590695076),(1669,1396185707164614678),(1677,140752589668512),(1681,1400686560898859058),(1682,130857387614374),(1683,11437553330685045284889),(1686,1148518522240155798),(1688,17114833125),(1697,11806479210458009477145),(1704,309517049491862665985031053318),(1708,1148555359436914863),(1714,1157562007659970644),(1720,6789122479188201341073),(1725,828762948495523990),(1727,14093884498193632993367),(1730,1116994424628510761),(1734,1130525566690705558),(1735,140204444491960),(1737,125908377288852),(1741,1391626030229389320),(1743,1720444884026613847),(1745,2576128491667288936085707345477676),(1746,11363577188362718978073),(1747,124808865546388),(1748,139104932520105),(1750,8276094660117651752209828521984032),(1755,8412679160296561352741),(1758,130855843766437),(1759,19948751844240868136501252),(1768,1022632168259496368033604354070),(1772,954848886466486293),(1776,119687567288493311217205314),(1778,837764099563708551),(1785,136349911621717),(1787,15237433991081509568537),(1792,15089828501747556081668),(1798,1819524075560099884),(1802,631418941572030871145016434838),(1804,53803323994527483543601180),(1805,115465033918169381509677135),(1807,140203236532407),(1808,1711436586065633325),(1812,115461750888651257893732446),(1813,208915598770235),(1818,17114603677),(1822,1387164214124453908),(1824,140202833854624),(1830,227056332455986),(1831,1387137825308483604),(1835,14610384314611207356482),(1836,104465954168995),(1850,59243416400319521383055493),(1853,1819512527668027438),(1856,13134550211474074664996),(1864,10330320810210796642311),(1865,102266461036706),(1869,105015642783906),(1893,1008906931979452512),(1897,1012738318503120918144163717124),(1898,1720444885033271343),(1906,136351724003460),(1908,1116978479696093205),(1914,21104029996757999467983707291439710252),(1916,2576175536713622981931604893999150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752569 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce49781111b4d 0x142c4b1801101c1 0x2a0432d841b0a0e 0x1aac15e898a8023) (w 0x13e44aa890f0b3a 0x16cc319862f0caa 0x142c4b184df13ba 0x106c54080110a0e)) (q (w 0x39c29a889281c3 0x8f457a829306a6 0xf2c0b3812906be 0x1e1438b89c91332) (w 0x155c2c087db0fa2 0xd4e4ee80670386 0x237a1bdc3df0d55 0x262c059848b06a6))) (q (q (w 0x213c25b80e106f6 0x112431b862f0c66 0x196c008849b0982 0x2a042d986550cba) (w 0x141c4b185db09be 0x15c27c850b12aa 0x168c4b140118836 0x12cc25385871b26)) (q (w 0x24ba059c50b0a0e 0x47c6c984d50b2a 0x141c4b185411126 0x83428580b3062a) (w 0x176c20d80570022 0x2ce2cd89dc8023 0x206432b8a0b0d61 0x6b46d38d930c42)))) (q (q (q (w 0x2cc2a08893023e 0x262c2ed841b00ae 0x2554008890f057a 0x2774283896309f2) (w 0x1a52008c50b09be 0x195432d8d93066a 0x26242fc82ef0b56 0x46285841b0022)) (q (w 0x7146a183db07f1 0x3e476940b38752 0x1614197807b098a 0x1dfc4d48a3915aa) (w 0x24b420d877b0efa 0x27740e284f912aa 0xea4283850b12c6 0x1b9a03dc4df0022))) (q (q (w 0x2cc60f8e2b0eba 0x30f4427807b0192 0x1d0422a87750dca 0x24b42c885550aae) (w 0x14b41a083a912fa 0x4426f89dd0a7a 0x142c4b184f912aa 0x127460f407b8a0e)) (q (w 0x1f5c41785811c56 0x9f437387610dc6 0x38614083f88167 0x28e43eb877d0b02) (w 0x174365427d8ec2 0x3e470086d909de 0x9f4194832f0ca2 0x71412e83a908aa))))) (q (q (q (q (w 0xcbc07c882284fb 0x1c5c371871d0192 0x12742c087db0f0a 0x9741d480b304fa) (w 0x20642c340b3838a 0x9f620d8d931b4e 0x30f2087c10f1879 0x213c0878d9309aa)) (q (w 0x14b429e807b0166 0x25544be892d0b22 0x142c4b189dd09f2 0x1ee26f80110a0e) (w 0x1604059c53d1bc1 0x17403187d715e2 0x39c19784a10ec2 0x1304253884f04fa))) (q (q (w 0xea44be892d0936 0x137c4ee81c504ba 0x142c4aa850712c6 0xb8a087c01109f2) (w 0x1d646c9844b1352 0x1f3c54980e700b6 0x106c48781330802 0x27740e284f912aa)) (q (w 0xea4283850b12c6 0x97608784df0022 0x192c32d85450d15 0x28e44d983290b0a) (w 0x167a13ec0110836 0x1df41fc82e500f6 0xea4087825d04fa 0x137c4ee81c50022)))) (q (q (q (w 0x1ee283850b12c6 0x3b941f983cb0b91 0xcc3be890f0642 0x28e423086951322) (w 0x25dc4c586551b4e 0x1c469885ab0b96 0x71403d89890bf2 0x137c4ee850d0836)) (q (w 0x142c4aa850712c6 0xce0f2801109f2 0x58c22a80211c01 0x7d43dd898f033e) (w 0x3041d6852d0a7a 0x137c4ee807b0752 0x141c4b1897d125a 0x25dc00884f912aa))) (q (q (w 0x142c17789890772 0x369c07385b30bde 0x71420d80331502 0x142c28389dd12c6) (w 0x2c424c401189be 0x99c0e984ea8067 0x26a42ab8a0680e3 0x17ac196407b9392)) (q (w 0x1af467340b1849a 0x67e0ad832a821f 0x237a126c20b05b1 0x1afc27d425d8a16) (w 0xe6c4d2834484cf 0x9f634e8e290c96 0xb8e048811b0335 0x1fba022c0fd0089)))))) (q (q (q (q (q (w 0x195432b86791032 0x2be057805885df 0x6ec12e8501047d 0x144446f41bb91be) (w 0x2a820ddc1bb11ae 0x12cc2ff8a3d02ae 0x2d405b83f8847f 0x9762a3802c816b)) (q (w 0xc862bc86d50111 0x6ec03b806d125d 0x55411e826080db 0x8f623581ba80ef) (w 0x9864a4800312b1 0x1a42194c25d1115 0x17e435f85ad0caa 0x219c07e8ad6865b))) (q (q (w 0xb7c6194335948e 0x1a4c141867905f6 0x1d5c4248a3d115e 0xe9c44486bf066a) (w 0x72452388670736 0x44a785d5066a 0x123c20841c98d7e 0x439d832d0a3a)) (q (w 0x7244a643538d7e 0x726124839b06a6 0xdee07c80650941 0x2241118841065d) (w 0x1f9c3c2873d0dc6 0x1a5c4ac85ef0b42 0x16242ea837b117a 0x25441a9894d1b6e)))) (q (q (q (w 0x714000894f1232 0x92443385111296 0xd4e0e48a470d7e 0x1c5c39e82230641) (w 0x2e2420942238f0a 0x1e3c29b8a430522 0xf3c1768255049e 0x224295830d0996)) (q (w 0xdec19083f307f2 0x1d6452e84a100c2 0x1d8438a8a390efa 0x842127c1c5065e) (w 0x93c4ac85091542 0x19c424803b0982 0x22bc48c89510942 0x252c0e28001129e))) (q (q (w 0x72452388670a22 0x36da0e4c33506a6 0x72612481c904ce 0x291c43382670009) (w 0x72412485111296 0x30cc16f82928393 0x19ec2ff86011d26 0x22bc34986970cf2)) (q (w 0x8460e481bb0d7e 0x14ec49c42558736 0x99e288894b0a16 0x22bc1418cd912b1) (w 0x26413388890d7e 0x99c444834501fa 0x142c49c82550422 0x7240dd8da91206))))) (q (q (q (q (w 0x252c5238867038a 0x9e40dd41c98a22 0x81610281ba8423 0x2be20a4c149084d) (w 0x32a40d6421b8436 0x6ea12ac87f07d6 0x1874692426784ea 0xf3c176874884eb)) (q (w 0x148457e83f307f2 0x6bc0518d0284f3 0x8c41b542df8366 0x5ac18a8e5906ae) (w 0x2440178cb6866b 0xdb41c387dd035a 0x78c1ab84510296 0xf9c18a82b7077a))) (q (q (w 0x30e03c80c286a7 0x20f409a835310e5 0x6dc0df81c706fa 0xadc6c743538e56) (w 0xdf41a9886910e6 0x1114054877086a7 0x38642b483e70366 0x6dc18a834100be)) (q (w 0x17e1a981b90d32 0x17e02f83151c29 0xc5402f816b13fd 0xf9c0f1896280bf) (w 0x17e1a981c500be 0x331412280a90185 0x30e7658091029e 0x30c1ab82b712c5)))) (q (q (q (w 0xce2061c3e7062a 0xf9c061816b066a 0x30e445884b1d96 0x3a19ac79d1011) (w 0x1af4087852304b2 0x53c0a583350ad2 0x6e402f80c307ce 0x6dc1a981c1038a)) (q (w 0xcd42888892866b 0x7140dc805f0186 0x17e0db83530382 0x7144b140c39c3e) (w 0x21cc02f80c30002 0x17e1be805f0002 0x30e09a80d510d1 0x35c206ac1150955))) (q (q (w 0x222c0de884b0676 0x144c0db814501aa 0x4ec2a38736826b 0x13a44fa41bd9276) (w 0x222c09a8119037a 0x3560a2851301aa 0x6fc08a85171125 0x3560a280d50956)) (q (w 0x2441ba81010321 0x46602680c48203 0x4d641e81c51095 0x5160e081c710d1) (w 0x1fe418f8a371729 0x46c086836b0126 0xd6c1c88e9b07ba 0x22cc4b181e306ca))))))) (q (q (q (q (q (q (w 0x2ec418f4191862a 0xf040498969172a 0x3a6c08d845106d6 0x78c1b2835b0722) (w 0x6440e2872b10e6 0x4d40c181b7062a 0xd5a0c8c0d5028a 0x3a6c1b5802f196e)) (q (w 0xe1c15482970122 0x1cac22887dd037b 0x6f20dfc183062a 0x7144598ecb0236) (w 0x6440a7814b037e 0x6dc18a8145026a 0x12fc015419181aa 0x2d54772402b8152))) (q (q (w 0xf8c1ab82d30056 0x46c080402b862a 0x1adc3418cbc8203 0x102400080350cc2) (w 0x117c203845908b6 0xecc1b581011dca 0x52c0a78153062a 0xd45aa88c0806b)) (q (w 0x64402f81b70056 0x3545aa88728057 0x2d5442740358322 0xac01ac0350382) (w 0xd40c8402b8322 0x17e5aa8190806b 0x1eac1b980950189 0x28c2c18e9b0312)))) (q (q (q (w 0x24ba051c4c31182 0x3a6c1b5820908c6 0x230405182a707c6 0x644015803500be) (w 0x6e4439402b836e 0x2d5406140359126 0xae06a802b006a 0xd202fc60715e1)) (q (w 0x31601582b701aa 0x21ca080c301057d 0x35601582b701aa 0xb7c0c4827b05c5) (w 0xb8c08c892e8323 0xdcc04a8c8306d6 0x130c18a835f0322 0x160c0d381968233))) (q (q (w 0xf8c74d836b0126 0x3b9408c41918986 0xdca08cc19105c6 0x6c4054869b012a) (w 0x6520d3c4c306d6 0x4640cac179021a 0x7044278191034e 0xac15b80c501aa)) (q (w 0xac15b88c1036e 0xadc06a81c512c6 0x1404497402b8056 0x35628588c0818b) (w 0x46620185111181 0x1fe428080830f51 0x46649787a10232 0x46608c80d50805))))) (q (q (q (q (w 0x1e8401680c50f51 0x207a06ac0d5018b 0x116422f845b0a16 0x22a062c0c501aa) (w 0xedc0bb408b8032 0x5de28581de81ab 0x159209ac1450269 0x1afc28e41458d7a)) (q (w 0x69e2a1802c8323 0xf620dec5df130d 0x178440241bf8c22 0xb4e1e985c283bf) (w 0x37a15cc3fb0571 0xea406040df8206 0x40e3348b768183 0xfa20b6c16d05dd))) (q (q (w 0x3ec26442df838a 0xbf617e81ba85df 0x6ea17fc2ff0375 0x7f40dd41ff83fe) (w 0xcd61b481ba83fb 0x6ea181c3030375 0xbdc0dd42f985f2 0x20604081ba85ef)) (q (w 0x6ea042c0850375 0x80c0dd407580ea 0x5ae0b581ba8407 0x6ea118c2310375) (w 0x8d40dd42338466 0x8ee11d81ba846b 0x6ea11cc2390375 0x1fc0dd4207840e)))) (q (q (q (w 0x9a613481ba80ff 0x6ea131c2630375 0x8dc0dd426584ca 0xfe01f81ba846f) (w 0x6ea138c2710375 0x9dc0dd426f84de 0x6ee13981ba84ef 0x84a122c2490489)) (q (w 0x92410742138492 0x8561248214841f 0xcfa139c2490609 0x9240d443058492) (w 0x4160e281048353 0x24ba124c2050b5d 0x10142e643398a16 0x1e9c2048619017a))) (q (q (w 0x70436d82a2817b 0xbd429e87a48547 0x51c57886d90ea2 0x14b414480f901d6) (w 0x350c16281c50752 0x14e428887f8867f 0x24bc06283390f42 0xc0c0e88b8c818b)) (q (w 0x312048c09103a3 0x10fc27b4339846e 0x5342d984170ada 0x182a1a9c5b3083e) (w 0xcbc0b4803d0042 0xd1416080fd0cea 0x23044be839b1542 0x37cc37187170f0a)))))) (q (q (q (q (q (w 0xbfc17c829286d3 0x85e35a821686eb 0x3121bec3d30d9d 0x174a1cac07f00ea) (w 0x9da1d6c4390476 0xd461ae835b06a2 0x8421dbc2310525 0xc7419c43b985fe)) (q (w 0x31219cc9ff13fa 0x6cc0bc817b1bca 0x8141f043d9835e 0xf8628b896287b7) (w 0x13ba1d1c3a30775 0x6f21ddc4f1090e 0x3a6c15343e988de 0x22cc10181fd1d96))) (q (q (w 0x10062a3888a87f7 0x8dc03a835104cd 0xd5c156827086a3 0xf543088b9e8807) (w 0x101e6cd832e880b 0x33ec18685eb0549 0x1e7c2f985310d0e 0x1d643af8a5d0fc6)) (q (w 0x292c197840d081e 0x131c2c485d503da 0x155c30242a5805a 0x7fe0ff81ba8813) (w 0x3721d6c6190759 0x6406240dd846a 0x190a007c00f002a 0xdc10740158f62)))) (q (q (q (w 0x10360fe83628033 0x5ac11b815503d1 0x5ac1a3840c82ab 0x28f41e1816083d3) (w 0xc4e28f831282c3 0x43c1a3c259001d 0x2ac007410f8d7a 0x19b41878388881b)) (q (w 0x1d4438d86ff02e6 0x4c062417385ea 0x3a006c017001a 0x1ad42b884d7047e) (w 0x15ac00a40138cee 0x15c410b86f1001e 0x6f406040158d6a 0x107c73a40178746))) (q (q (w 0x85e0fe83b8837b 0x8fe1aa82ad04dd 0x1382137c3e110d1 0x15340074207840e) (w 0xd562b886b5138e 0x2f21c4c31704fd 0x33203ac07500fe 0x2f60e5809305fa)) (q (w 0x33606e86551ab1 0x37617c823504ed 0x27cc62683750919 0x12a430c85690e22) (w 0x163454d42fd8d7a 0x46c5c782d88773 0x93613d824c8823 0x6f610680790379))))) (q (q (q (q (w 0xd22027c04f0489 0xe3a068c31101a2 0xc4639d83550c42 0x83a1a4c5550789) (w 0x8140dd43c58da6 0x23f420680ca8827 0x103618180cb8396 0x32c20dc4af001d)) (q (w 0x2182213c30311fa 0xe046d244398816 0x11162298d088703 0x15cc0c684bb001d) (w 0xf8c05487630356 0x72c0a98aa10786 0x802054c00d09ae 0x12bc05585830ae6))) (q (q (w 0x2ae00681cb02a6 0x15642bf82791459 0x6ae1858242831b 0xd7414a831b076d) (w 0x140c439420186b2 0x2232185c5010487 0x127431140298052 0x15644f7812316fa)) (q (w 0x1b8c1f6412387a6 0x1e0c12543b78f0a 0x92e38787151472 0xf4c1f987050089) (w 0x169c2c480de808b 0x199c40c8a8b12de 0xc244be86950caa 0x103c0e740df8bfe)))) (q (q (q (w 0x11fc06f881e839f 0x39ec38485530daa 0xe6c1e9892d12fa 0x89c2e340df874a) (w 0x15b21e1c29117ce 0x73c27b896f0772 0xf0c4bb843510f6 0x1d0436c87950856)) (q (w 0x14dc29584e9145a 0x73e184892d12fa 0x2df441d82c301b1 0xf4c2ac86130d46) (w 0x135c06f81cf01b3 0x4ac097839b074a 0x26c428281ab0252 0x14dc28080fd038a))) (q (q (w 0x37e1e983090a56 0x213c04084d7084d 0x48a040c1b7038e 0x291c43941238522) (w 0x140427480df0257 0x135c0b0881e81bf 0x37c4c586b50ae2 0x37e0068501121e)) (q (w 0x21ca097c6590d29 0xa2040c1c50102 0x28e4499832f1c7a 0x22fc065884e8053) (w 0xfe406482e502c3 0x1c2457e80290efa 0x25f429b852b145a 0x71e51a80fd125a)))))))) (q (q (q (q (q (q (q (w 0x1fcc41d86471755 0x2f42c941cf8fb6 0x127411c88bf109e 0x1f6c0e7858112ee) (w 0x3120e7c00d0ab2 0x4f4161c237019e 0x383401e8c0f0dae 0xedc0b48675025e)) (q (w 0x1b4c0e7871706d2 0x71c23f881f0bfe 0xf540a984d7146a 0x25f427483cb079e) (w 0x544c58341125a 0x1404040830b01fa 0x13d21dbc00d01be 0x28b43848afd0052))) (q (q (w 0xee60d585370a56 0x18fc24e860d13dd 0x1e141fb82e505ea 0x28d440f81cf0bfe) (w 0x11fc040815309ae 0x3400a898b0ab2 0x44c1d286ff0ea2 0x24b44be83b90ab2)) (q (w 0xedc0d580151316 0x1404040830b01fa 0x5820e7c00d01be 0x58651a82e505d6) (w 0x10bc51485ff0da5 0x33c271840b0896 0xf4177813d101e 0x280456a816900b6)))) (q (q (q (w 0xb7c3be877f1472 0x135c51a81611252 0x3f4040897d09d2 0x14dc516870b001a) (w 0xc2c1a0892d12fa 0x4f626b8160807b 0xf42ac861316fa 0x2041db81cf007b)) (q (w 0x140406f80151316 0x11404c40df801a 0x1ff409185d8808b 0x14dc2958afd0e12) (w 0xe94184892d12fa 0x1162748045073a 0x26ac3bd813d07ed 0x1d2c3fd85d917ce))) (q (q (w 0x262c1e9804501b2 0x14ac48780130612 0x204496897d0a6e 0x188a022c00d01be) (w 0x44c5be849d074a 0xee42ac860f13de 0x103442740d98356 0x303a091ca35117e)) (q (w 0x19d40978b5f0586 0x174031871706d2 0x12742c08c690fb6 0x207c2ff86d30246) (w 0x28d40e3847f0ab2 0x13a41e583cf09ae 0x262c1a08081125a 0x11418580fd002a))))) (q (q (q (q (w 0x2bf43fe413d801a 0x3642ac85d90226 0x24b44be813d0772 0x544c580df0102) (w 0x34022830b01fa 0x3641ea803c81b3 0x20402280151316 0x26b466a4015801a)) (q (w 0x562808014807b 0x13a401d404582a2 0x54200ac045002a 0x140400a88930a76) (w 0x545e28988802b 0xf2c1008e0c802b 0x140400a4045801a 0xa4c18d8358802b))) (q (q (w 0xf12040c00d1d36 0x14040a840d990c2 0x85408040df8a72 0x4a080caa1168a) (w 0x320c0804013801a 0x207c2ff80950da6 0x11b442781cb0876 0x135c51a859103da)) (q (w 0x194c0074101801a 0x135c080896f0c82 0x312080c0fd086a 0xd84369819702f2) (w 0x72c40f85ff012a 0x1c1a09ec4c109ae 0x186c1d28c6907aa 0xbcc31880671172)))) (q (q (q (w 0x5860f680fd038a 0x4f40e5825f001d 0x3426b8a350876 0x12743cb8b0e8357) (w 0x19c0b08c690bae 0x24b44be81ab109e 0x4c4c580fd038a 0x213a080c9770202)) (q (w 0x1dfc56a81ab0eae 0x4c4c58101031a 0x14dc295892d12fa 0x25dc29d889301fa) (w 0x37c4c484f9128a 0x2ac09e4101802a 0x243c427839b0157 0x7b41be8161049e))) (q (q (w 0x24b4009898b01fa 0x364352413d92fa 0xa4413e40d9882e 0x272451c83811c9e) (w 0x28b413c877b0efa 0x17e406c881f08fe 0x3f40e2813d12de 0x4c4c584d7146a)) (q (w 0x25f4496852b0a6e 0x2514080853b1126 0x5406f898909f2 0x2c404f82d081b3) (w 0x30a43848e0d00c2 0x15e40b487570522 0x2b5437988511c9e 0x1df43bf8a2d1472)))))) (q (q (q (q (q (w 0x6342ac85530ef6 0x54009898b01b2 0x37c4c4892d12fa 0x3f429b852b038a) (w 0x13e44a2853b1126 0x4e28082430202 0x195468480190b55 0x5635f85f9193a)) (q (w 0x663ab8b3d0e39 0x258a005c7b30015 0x1404009809f89fe 0x1af4291800e8027) (w 0x24fa058c1cd028a 0x13f206cc9790a72 0x8dc1ad40df8762 0x1fe03f81fe8203))) (q (q (w 0xa4a054c0a90155 0x3455040ab801a 0x516006836a827b 0xe3a0b0c00d07bd) (w 0x345d0418d801a 0x71e00683988357 0x32020e7c00d0765 0x3421741ff801a)) (q (w 0x85600683ea8403 0xfba127c00d1689 0x3474d425f801a 0x6b600681ac84f3) (w 0x7ca13ec00d0b25 0x3414141f3801a 0x62600681888507 0xdda149c00d0de1)))) (q (q (q (w 0x3403e42c3801a 0xb46006888080fb 0x1062156c00d0559 0x343f742df801a) (w 0x10e006804285df 0xfd2185c00d1451 0x3412a4369801a 0xdae00684ac84ab)) (q (w 0x8fa1bbc00d07b1 0x341ba423f801a 0xe06006840286eb 0xc4217ec00d05f9) (w 0xc040c4400d801a 0x1fe17f807e8623 0x91e484824712f1 0x155c17fc50712c5))) (q (q (w 0x7d60fa8162871f 0xe660e283a70929 0x10944d487cb1335 0xea455e874f0eb2) (w 0xeec44643b1805a 0x1c3c3dd81650046 0x3f428780c109c6 0xb42988543098e)) (q (w 0xede2608c3c8767 0x213a0e1c1c31d21 0xad40ef43b7876e 0x1c3446e89c900f6) (w 0x57e35a815e80f7 0xf741b842b59316 0x7d60e281f486e3 0x1d94678853d0e95))))) (q (q (q (q (w 0x25f4496890f0266 0x21cc0e2801312aa 0xf9c62285ce8773 0x2ac14a83b90472) (w 0x15442aa80cd0e22 0x255403489890a9e 0x2842066c6190026 0x243c1dc813305da)) (q (w 0x15441d48873038a 0xbb600989550aaa 0x1d22058c5e70161 0x2fec1fc88b10536) (w 0x27243c1868b080a 0x1c3c38687151366 0x148c087429b8cd2 0x5ca1dcc6bd07ce))) (q (q (w 0x28e44d980eb0036 0xa743b38473058e 0x4cc69383d318e6 0x6e33483a90612) (w 0x22c415081030e91 0x3044e487830746 0x1c3c38687151472 0x40e1d48165080e)) (q (w 0x1e0c1f6828907d1 0x1c3c38a8a390182 0x2420b2c3a902d2 0x1b60a58ee500da) (w 0x11bc76a81ed002d 0x3044e480df065e 0xea4387870d1472 0x3062b18188802f)))) (q (q (q (w 0x7da0b9c50705c1 0x7de0b989890a8e 0x2554449855712c6 0x8e413e429d8026) (w 0x243c099843084fb 0x5cc35a896317ae 0x153c439801312aa 0xa7614e898b1126)) (q (w 0x258c0fbc01303ed 0x224c14e89890a82 0xe3c1b4898a853b 0x153c4aa898905c2) (w 0x1c3c0148e0c8543 0xa607e81690dd2 0x1242125c3a90495 0x58c70080210046))) (q (q (w 0x3f41d480290496 0x150c22a874b098e 0x103c2d8896e8043 0x124409f82bb0566) (w 0x5e40f58861032e 0x306c61e8085088e 0x62404983010df2 0x4a40998e01121e)) (q (w 0x115426380fd0752 0x840e0884f0a86 0x153c0e68507128a 0x15742ab8963097a) (w 0x255414e82a10ab6 0x21cc496897d0026 0x9e477281ae8047 0x2f4048817d121e))))))) (q (q (q (q (q (q (w 0x213c0c181230036 0x16c2ad80210382 0x3f42ae80230206 0x153c0e68507128a) (w 0x25542ab8963097a 0x21cc009829d0542 0x5d2014c92d12fa 0xcac16f875906fe)) (q (w 0x2bc4067830d187a 0x40c014806100ca 0x840e0884f0046 0x150c72b87450e3e) (w 0x141c4a280fd098e 0x156c2ae8963097a 0x25544be892d0aae 0xa841d4818310e6))) (q (q (w 0x92a011c013053a 0x2bc405940298a7a 0x277c16f409180c6 0x24442781cb187a) (w 0x58c0948131025a 0x243c372802902d2 0x153c4be892d0972 0x15542a881c50752)) (q (w 0x14e44a285e7146a 0x8c4c588730542 0x2460098955053a 0x29f437385990b81) (w 0x38043cd82850c2e 0x1a9c1758cf11016 0xfe4064874b08aa 0x29743c1853d1a86)))) (q (q (q (w 0x1c5451c89b31352 0x7141d4870f0e1a 0x380436e40b38b12 0x3344bb80b302ce) (w 0x7144be892d0246 0x262c2f385550aa2 0x444b789550046 0xa741508539128a)) (q (w 0x24407580f90026 0x14641fc40cd90e6 0x28e43c1853d0dce 0x33e1d4870f0e2a) (w 0x196440f861f0dc1 0x4a422a89ff08ca 0xbb4067816700e2 0x24b4066830503da))) (q (q (w 0x15440e2854f12fa 0x8c4c585e70aaa 0x2514008896f12aa 0x4c14e82a10a72) (w 0x13ac36e40cd90e6 0x33a081c05d019f 0x334081812300c2 0x14e44a285e70122)) (q (w 0x25f449685510aaa 0xa74150887312aa 0x246011898b0026 0x255425c83b9121d) (w 0xa841d4854f10e6 0x8c4c58013053a 0x21cc07e809112c6 0x2444b180b1128a))))) (q (q (q (q (w 0x153c14e80231316 0x258c35e821c8163 0x153c011898b0122 0x14bc07040238162) (w 0x1df42c0846903b6 0x1d643b08a390fae 0x44c1ea83cf0512 0x444b782b5074e)) (q (w 0xd44be892d05c2 0x1134487813101ea 0x224c0118399074e 0x246439801312aa) (w 0x224c04885411311 0x258c0fb88928123 0x146c09140918122 0x76c19080b50a96))) (q (q (w 0x1df40b4858108d2 0x1d8451c87150fae 0x4c41ea82890eb2 0x25f4496844f0226) (w 0x25bc01680910306 0x71411682e10022 0x4c4aa898910e6 0x1c2d040b18046)) (q (w 0xc8c30885b715fa 0x13341898d9f09da 0x1f844d489c90a96 0x127424f870f0e1a) (w 0x16240168c6902d2 0x30f2003c3a5038a 0x126c42780cd8606 0x25bc0118c69000e)))) (q (q (q (w 0x1b9405881c50022 0x244496897d0306 0x25dc230890f05c2 0x4c4aa898900d2) (w 0x218c091400790e6 0x11a42a5851b14be 0x26a44e487db0812 0x24b4386871711ba)) (q (w 0x714016818312fa 0x38343088bfc819f 0x18c57886d51616 0x33626080cc81c3) (w 0x58c09880e1109e 0x7141168007019e 0x2c41ce83a50046 0x244496897d0dca))) (q (q (w 0x25dc230890f05c2 0x4c4aa898900d2 0x231c1b8400790e6 0x47461e8ee505be) (w 0x213c41d84c10396 0x7b42ea846d0446 0xe6c3728007060a 0x24b4230890f0162)) (q (w 0x25bc4bb809112fa 0x71411682e10022 0x25544c4806910e6 0x243a003c0230026) (w 0xe6c149844f0266 0x714003898b1806 0x26244aa802310e6 0xb8417f80910026)))))) (q (q (q (q (q (w 0x1cca003c0131312 0x20bc63f81db1c42 0x1d8437189c90fae 0xf3c29e82890eb2) (w 0x262c046866907aa 0x4c4296897d125a 0xea401181c5089e 0x444b7801312aa)) (q (w 0x21cc0038539128a 0x5a424e80288163 0xa60e2852d18d2 0x1f6c71e833f07f1) (w 0x1c5438b8a390f06 0x33e0e283a90e1e 0x14f43bd86a71565 0xcac1d186511046))) (q (q (w 0x4c4067812d0a5a 0x33e1d481c5089e 0x1f5c3be80b50b01 0x25da07ac7611472) (w 0x3d471e8063019e 0x48c496897d0052 0x71404880b10bce 0x8c1d4801312aa)) (q (w 0x14e44a2801112de 0x34b2067c873000e 0xcac06783070472 0x24b4091802901ea) (w 0x4a425c890f12fa 0x14e44a280b10bce 0x8c0e2844f0122 0x4c4aa80070752)))) (q (q (q (w 0xb7c61e402990e6 0x644ff884f0636 0x179c51a8029060a 0x243c09486e50162) (w 0x14e425c844f128a 0x21cc0098955038a 0x1c1d480910046 0x10451c87bc8053)) (q (w 0x2c2c15182f10efa 0xea40318af10daa 0x48c05e80c08083 0x782031c84f097a) (w 0x2bc41228b0b052a 0xc14032835d0146 0x104427887f00c6 0x4a4098816500b6))) (q (q (w 0x25f4496844f045a 0x7340098955097a 0x243c01489630122 0xf3c1ea83cb0132) (w 0x1c1d488730226 0x18a020c98b0046 0x18e42788bf00da 0x20ec17386e30511)) (q (w 0x16c446384dd12de 0x4fc1e582bb0566 0x5e443081af032e 0x1be461e8c1b088e) (w 0x24b40c480930602 0x25fc25e83a912fa 0x18c18281cd002e 0x243c02081c1109e))))) (q (q (q (q (w 0x8c00989550e86 0x21cc048802912c6 0x1392036c0071316 0x10e40f040998bf6) (w 0xa940f689770922 0x1b41b9809912de 0x24b42838945098e 0x213c25e83a912fa)) (q (w 0x1d0c4878063060a 0x70400989551316 0x1c01188730082 0x1b6048802912c6) (w 0x1f0c37180df1039 0x251426e899b07aa 0x52c61e850705ca 0x5c4bf806d0252))) (q (q (w 0x24b43a1890f00c6 0x12f41d4809112fa 0x4c4aa802912c6 0x213c003898b0046) (w 0x1e43980410382 0xa44b18e350121 0x3fc6d64007800e 0x10a44d487db09d6)) (q (w 0x268c386871711ba 0x1e1405a401782ce 0x13bc30487c30053 0x139c22584c50846) (w 0x10cc057404180b6 0x2b409e882680c7 0x76421f80590346 0x3b9411b8063103e)))) (q (q (q (w 0x1b9420a841d0232 0x28d4020812280b3 0x16c02c84e709a6 0x8c4be892d002e) (w 0x3f44a281c501ce 0x11844878091000e 0x4c4aa806912ee 0x3832020c8731316)) (q (w 0x3a02031c3f30192 0x367c54c83250b6e 0x56c23384cd0626 0x27243f087d70b02) (w 0x1df43c185671352 0x162407580fd0ef6 0x3e470087910262 0x18c17283b680db))) (q (q (w 0x4c436a806d07f2 0x8c4be892d0082 0x444b780eb01f2 0x243c04886e5038a) (w 0x2554034897708c2 0x3f44a2898b0026 0x382020c873000e 0x139c269812300ba)) (q (w 0x25f4496805b00b2 0xb0c175884e80b3 0x2c2c70682c11252 0x4c40368af10daa) (w 0xe941ce8059002e 0x8c4be892d0082 0x25bc07580f901ce 0x3f44a281c50022))))))))) (q (q (q (q (q (q (q (q (w 0x11844878091000e 0x4c4aa806912ee 0x1f62020c8731316 0x1f9c204846917a6) (w 0x175411187c30fb6 0x71407580fd03da 0x1a44bb804100b3 0x25bc011897d125a)) (q (w 0x1c07e89450022 0x21cc00989551316 0x1b543bd82a28083 0x1ec11c81c3010e) (w 0x7144be892d12ee 0x40a031c2bd121e 0x1a9c00b8609093a 0x3e44be892d00c6))) (q (q (w 0x14f41d4852d01d6 0x71400989551316 0x262443980070046 0x159c15140178082) (w 0x4c470086d508aa 0x24b4066884f002e 0x14b407580f912fa 0xea437281c50a7a)) (q (w 0x262415e890f0122 0x4c4aa898b0082 0x21cc00380fd128a 0x1b5446e81d2802f) (w 0x5c2938e0d0e12 0x14b429e83d5079e 0x1044c48669011a 0x8c4be892d038a)))) (q (q (q (w 0x444b780eb01f2 0x21cc00380fd128a 0xbfc00989551316 0x21cc00380fd128a) (w 0x5c0848090802f 0x369c64789768083 0x182420a8423084a 0x18e23f849d103e)) (q (w 0x30246fb8239121d 0x2cc211804912ee 0x59c4d184eb0e1a 0x14f4031810308aa) (w 0x3e4073897d125a 0x8c296869901d6 0x25bc0098955038a 0x48c02089890022))) (q (q (w 0x1c07e89450bce 0x126048801710e6 0x9f411c807f125d 0x11fc36e4063875a) (w 0x1a64be892d103e 0x2c2c71585990dcd 0x350c1fc80c9058a 0x1e1437189b31136)) (q (w 0x16043ed87d30fa2 0x119422a86a7093a 0x1cb4031897700d2 0x243c0a38af10dca) (w 0x4a409981311c02 0x25f449681230092 0x8c29680eb01f2 0x25bc0098955038a))))) (q (q (q (q (w 0x1044c483a90022 0x1c07e89450bce 0x8e00b809110e6 0x12638e8b3d15b9) (w 0x246c02d82e50195 0x64a031c3090f9e 0xbec1808081069a 0x18c48786e5187a)) (q (w 0x179c51a80e70396 0x7b418280170122 0x2514008896f0046 0x4c4aa800701fa) (w 0x71402089890752 0x1f3c5b0406390e6 0xbcc03380491236 0xc140f68063109e))) (q (q (w 0x2514008896f0046 0xea400b800701fa 0x21cc0e2801312aa 0x251417f80411312) (w 0x1e439800701fa 0x275a00bca870d39 0x1c00989550106 0x10635a8a308047)) (q (w 0x1a024c0831289 0x1e01189630a26 0x255a011c1eb06f5 0x1f0422a40638392) (w 0x1c3c3e987eb00e2 0x156c0e0801a80d3 0x6e0998743008e 0x2572036c0251291)))) (q (q (q (w 0x52c062407181b2 0x1ee19c814f0672 0x220c3ac8e4d0761 0xd041848abd0266) (w 0x1fe2988543098e 0x24e4043c50b000d 0x137c0f840918026 0x1c00980630122)) (q (w 0x26609989ae8123 0x2abc41d81f902b9 0x1c693876d0ede 0x145402040a38122) (w 0xe6c60140ad8796 0x71440a80ad051e 0x44ae897912f6 0x3a056c091000e))) (q (q (w 0xa544c0867d02fe 0x6ac67e86ad0c3e 0x153c2a885550d5e 0x9b41e583cd07a2) (w 0x1c44181c50132 0x1c22057c0910266 0x3fc1f6854f08d2 0x26a43c187db0082)) (q (w 0xf2c1e683d11472 0x1c3438a8717084a 0x335405780990e1e 0x71404881331106) (w 0x376466c82828083 0x250449d89490082 0x28c0568087128e 0x155408b81aa8083)))))) (q (q (q (q (q (w 0xa46df40998a9e 0x268c30482290f86 0x1a9c04c8adf09e6 0x94412c800f08ca) (w 0x3e407583cb07a2 0x7d43b2818b0a5a 0x250449d8949038a 0x1041d48087127e)) (q (w 0x24405181331106 0x2402014c0070002 0x1a014c029010e 0x1992014c0290a22) (w 0x1c0148041866a 0x12c400d807e8053 0x137c482807112be 0x24401685390006))) (q (q (w 0x27ea04cc0070002 0x1c221802d0752 0xa4048802d0a72 0x393403f80f08147) (w 0x131c1848abd0eb2 0x110a03fc02d0a72 0x1c03f802d0a72 0x10405180910052)) (q (w 0x4e41b34029800e 0x4cc02340419222 0x1b14020809915c2 0x1c04880290d7e) (w 0x257c00d8904808f 0x10402381c50372 0x24401486c50d7e 0x1ae404c8aeb000e)))) (q (q (q (w 0x6e00380290d8a 0x1afc009850b0cfd 0x1c2020c0070052 0xa02023c0010a16) (w 0x1e1441c83f91306 0x182427987c3155e 0x7d407c80eb0d4e 0xea429e852d0cd2)) (q (w 0x1fe2ab808d079e 0x1b5418e801d0189 0x4c41a8804506b2 0x245403f8129025a) (w 0x2341e580871282 0x24419a85390aae 0x1b1400d80470082 0x11600380290d7e))) (q (q (w 0x157430784251035 0x24ec26385310042 0x11448e895f0a16 0xa436286bf008e) (w 0x860208091000e 0x2f443f8ecb0101 0xc0c2608085177a 0x6dc0e280c3026a)) (q (w 0xa436281590042 0x6e003801b066a 0x6c589814312cd 0x1c01486b90d8a) (w 0x91c28585288037 0x8600380010026 0x244230808315c1 0xa600d8021000e))))) (q (q (q (q (w 0xd9c2858b550275 0xdf4008895a8083 0xa40108b55120a 0x1c0ac801b0352) (w 0x2414005893a808b 0x1040228b5512be 0x4c0d480210052 0x2e00d8159000e)) (q (w 0x2c0488cb300d9 0x56400d80070352 0x1c0d48b55010e 0x222005c01b02b2) (w 0x8622a86d50ace 0x82014c3a701e5 0x4b4098853d1c02 0xea403f852d0046))) (q (q (w 0xa5400a4021838a 0x245401089471c1a 0x1c000893f1282 0x24400d8083010e) (w 0x192c337819e802b 0x30e42de8a390fae 0x1dec3be87830ace 0x8c36a8089002a)) (q (w 0x18a42f689151282 0x1c0008083127e 0x6c2ab81c5010e 0x123c10740158122) (w 0xe6c0c8832d083e 0x251c6b28699002a 0x24fc4a089150042 0x6c04180870002)))) (q (q (q (w 0xa0a00ac0070122 0x13042f7864505f6 0x11b43f388470f3e 0x7b42ea80590446) (w 0x35942f680150dfa 0xa40108887128e 0x20c49f8941122a 0x40098557038a)) (q (w 0x21c048801b000e 0x21c1668006802b 0x14440384021802a 0xc04380070002) (w 0x5a001c0910042 0x5e2ae860f084a 0x1b8c14a882f0ac1 0x7ac765832f0312))) (q (q (w 0x17d2011c3a9003a 0x380424883b303ce 0x1ffc22a84c7111a 0xea429885430e7e) (w 0x31fa014c02d01fa 0x26c39c84ed140a 0x1d643af89a91392 0x7ac011832f0a9e)) (q (w 0x222c425802900ca 0x1ffc15280190a8e 0x19a400b85430e7e 0x3f41d48531098e) (w 0x2c0038511005a 0x84001801b002a 0x14444af40038122 0xc288891c8033))))))) (q (q (q (q (q (q (w 0xe00a80070032 0x10f410780790895 0xd8435284170602 0x944129800f10d6) (w 0x6c000801307ce 0x130400386b90016 0x4285893e802b 0x1c0018aea8033)) (q (w 0x3c2ff89d28043 0x1ae4005825306f2 0x9ca011c0070042 0x17ec155865502ae) (w 0x5443586a51032 0x94400784b30036 0x1c35c825307ce 0xae419740158016))) (q (q (w 0xffc40b86290aaa 0x7b42ea80691472 0x3c2328015127a 0x641f3825304a2) (w 0x1c01086b90016 0x221c0e283a90a5a 0x4c011867f0a82 0x24400d8941122a)) (q (w 0x21c1664015810e 0x1a00ac007002a 0xb429c8003162a 0x11f2001c0150122) (w 0x105c155820f0062 0x256c2fd886b0d4a 0x25744af891d054a 0x94400784b30a22)))) (q (q (q (w 0x6c00083e704a6 0x14e41d480fd0016 0x1ae400a8091005a 0x2774001c0070006) (w 0xb429c826e8017 0x4c00180f70016 0xd5a001c0070a22 0x18942bb40078462)) (q (w 0x9e4607400b99c6 0x5625a841a8027 0x3a00cc2f71255 0x1bea005c00b0bce) (w 0x11c42c0401b8a7a 0x4b457840218aaa 0xa6352800e8047 0x3412010c0210e11))) (q (q (w 0xd1434a40318b7e 0x14bc58740418006 0x155c496897d020a 0x87c0888296808b) (w 0xab43d540478006 0x8dc0b5827104ce 0x26ac6e840598006 0x4ac008804880d3)) (q (w 0x128c32e824c80db 0x8ec062407f8006 0x1bc0c74087840e 0x17e41a284448113) (w 0x444a285391312 0x952046c003040a 0xd4a048c0030396 0x2662fc8d090cb6))))) (q (q (q (q (w 0xbec0528a350111 0x31445c824f109e 0x9fc1e480e70416 0x1a5409783d30906) (w 0x11ec4c5828b0d2e 0x255400685f9068a 0x251429c802d1312 0x2346c280030022)) (q (w 0x1b60368159121e 0x224c008853b1289 0x5dc465406d80da 0xdac1a3408980da) (w 0xc40c84a300fa 0x22644b808880fb 0x34c4031846104c1 0x4426789470a02))) (q (q (w 0xb42808062811b 0x2442046c08d0137 0x1b4008808d0e02 0xcf41c4408d8112) (w 0x6d44a440a38006 0x4401f8cb30a02 0xaf401d40a58006 0x2be30f8342815b)) (q (w 0xf2c12c8417001d 0x1fc07380af007a 0x195464281ad00ae 0xc099822100fa) (w 0x252435c803b0f7e 0x4426780a5015a 0x1954642403d8a72 0x15e001807d035a)))) (q (q (q (w 0x224008803d1089 0xf6046868500da 0x18a036c0030379 0x1e4062407d805a) (w 0xc13d406f80de 0x226001829680f3 0xa9a046c0030411 0xc15440a58006)) (q (w 0x2be00182d8815b 0xcda058c0030631 0xc08f40b38006 0x3060018110816b) (w 0xcca061c0030241 0xc10f40c98006 0x33600183148197 0xcf2067c003062d))) (q (q (w 0xc10540d98006 0x386001820c81bf 0xd12075c0030661 0xc1b140f18006) (w 0x3e6001831e81eb 0xd9207ec00303c5 0xc0a240ff8006 0x426001836c8207)) (q (w 0xe1a088c00306dd 0xc0c641138006 0x4660018390822f 0x18ea072c00301c9) (w 0xc1cb411d8006 0x48600183b4823f 0x1dca095c003038d 0xc5ff41398006)))))) (q (q (q (q (q (w 0x1600180048277 0xef209ec003039d 0xc08341438006 0x51600183be820f) (w 0xf220a3c0030781 0xc10a41578006 0x576001825e82b7 0x11020b2c00307f9)) (q (w 0xc0fd41698006 0x5de00181ac82eb 0xe20bec003092d 0xc06d40398006) (w 0x35e00180d681b7 0x12da0bfc0030949 0xc06a41898006 0x38e00180e281ab))) (q (q (w 0x4320c6c00308ed 0xc19d410d8006 0x64600182b6831f 0x10a08ac0030229) (w 0xc08d40438006 0x64e00182e28237 0xfa0cbc0030a69 0xc102403f8006)) (q (w 0x68e0018202833f 0xaa0cac0030329 0xc0b5402b8006 0x6a600181fc82d7) (w 0x8f20a4c0030291 0xc1ed41ab8006 0x6be00181e8835b 0xfea0dac003042d)))) (q (q (q (w 0xc12441b78006 0x55600181548373 0x932006c0030019 0xc20841bd8006) (w 0xe00184128387 0x278c01e851304dd 0x14044b141c7807a 0x21409a41c9807a)) (q (w 0x9c402d8219165e 0x259c1ba83d30422 0x67c01f8cb30146 0x201a042c13302b2) (w 0x5c09ac4291aa2 0xf4c33482d50696 0x73e11084c70266 0x94412c80df0051))) (q (q (w 0xa635c83cb00ae 0x201c073807f00ad 0x259c35c80290696 0x222c0428221039e) (w 0x257c441859104ba 0x24ec099800112ba 0x1f44a58011007a 0x4449d89630392)) (q (w 0x13fc014c1c7007a 0x1fe08d80c480af 0x4433f851105c1 0x157477c829a810b) (w 0x65c1ba80028393 0x58c0b380e700b6 0x67c10c82270392 0xd2a0e7c7430266))))) (q (q (q (q (w 0x4d609984d9026a 0x213c45f83030005 0x4d410c81cf0382 0x325c4be83d30b22) (w 0x444a287430aba 0xc31a8d1a839f 0x65a001c19f1962 0x8d404380ab021a)) (q (w 0x111c0014087833e 0x163407181b9010e 0x153c0e681cf12ee 0x25144aa8c970e86) (w 0x21444180110a22 0xe0e3802900ae 0x4d2043c5111289 0x175c0ba40e38442))) (q (q (w 0x223c3fb872700c2 0x1ce407d87410e7e 0xd2c3b58807034e 0x25dc2c685d10432) (w 0x108c2ad855d01c6 0x255409982d50e86 0xf4c441859112fa 0x2140088003010e)) (q (w 0x14440e3802900ae 0x336c0bb40038052 0x21e12e826a810b 0x444a289551316) (w 0xa402b80030a22 0xc221890e8007 0x34c6854003807a 0xc3c1d083d70e46)))) (q (q (q (w 0x2aa014c70908aa 0x1f4170403d819e 0x65406240578cfe 0x38e194894a81a7) (w 0x4d608b82310701 0x67c0668011128e 0x5d600181ab02d6 0x67c06681351311)) (q (w 0x140400181ab02d6 0x15e008817500ae 0x4d600885011289 0x251428887bf1275) (w 0x4402c80d50306 0x6ac0b581ad033e 0x325a0bac0570006 0x67c1c082310206))) (q (q (w 0xc0d580cd02d6 0x15c29c8174835b 0xe0411881030802 0x5ac0cf805702ea) (w 0x67e00181ab019a 0x14440ba81ad00ad 0x37c0404057833e 0x5040a4811701ea)) (q (w 0xc2748169031e 0x50600889448103 0x149422e80db0139 0x29943158b97009a) (w 0x2a431f82dd048a 0xb94179884f0982 0xc06b80cd0022 0x2aa026c5f900ae)))))))) (q (q (q (q (q (q (w 0x39406280771846 0x5b434a4077819a 0x3ac2fc85250ada 0x9e40a980cd06b2) (w 0x276001809901be 0x91417d82dd0c7d 0x213c260809d086e 0x15c06b805b00ce)) (q (w 0x26406f80130bf2 0x3ba45a08003019a 0x1341ac80eb00ee 0x38400982790432) (w 0x54c04c81e501be 0xc0158057019a 0x4d404088730d32 0x344c540139312))) (q (q (w 0x4d429c80131312 0x3ba2006c4ff12c6 0xc06680e7037a 0x38408d80ae8027) (w 0x36280800c809b 0x9e41228147172d 0x344aa40778232 0xd6c03b80fe8103)) (q (w 0x35c066801101fa 0x1de001819100ae 0x18c33286c505ad 0x4449c80810322) (w 0x902006c00d0006 0x45464b40818022 0x5a4016882101fe 0x2044398003031e)))) (q (q (q (w 0x2cdc0164081801a 0xdda04cc00d0282 0x154069409d839a 0x73400180cd082e) (w 0xc066804c80ab 0x213c1808c3c809b 0x4c0de88b9021a 0xc06683cb04f2)) (q (w 0x6ca009c15900ae 0x40c35282db06e6 0x2b6438e40a981d6 0x16cc427839b0bde) (w 0x107c08d806d009a 0x20641b9406d81c2 0x13a028c09d00a2 0xdcc04e81b3050e))) (q (q (w 0x15c06b804d00aa 0xc066835f039a 0xc066835f0152 0x15a026c4bd039a) (w 0x51c028404f80da 0x4c0278ee5009a 0x19a404c8c97097a 0x50401680810006)) (q (w 0x195440c4013801a 0x26435e810f12a6 0xc009898b07ce 0x3140ab87be8027) (w 0x1b140a7814b1276 0x275c33280771aca 0x4c0c880cd0022 0x55c44540118006))))) (q (q (q (q (w 0xf8403b8ecb04ba 0x33433286c50106 0x4400180130322 0x5444aa4003801a) (w 0x5f408380c4801b 0x4e08382128023 0x13606080c30189 0x30c027c1a30111)) (q (w 0x8dc08b801080a3 0x6bc13c835d0462 0x282008c16b019a 0x15605f80bb00ba) (w 0xc06780130145 0xc1858c0a8027 0x1762b682ee80af 0x15c0e180970cbe))) (q (q (w 0x115a036c0e50336 0x6741ba89f70466 0x112c0cc842102f6 0xe5418580c500ae) (w 0x17203bc00301ca 0x17632f812f0bfe 0x15c03b81a118d5 0x2bc13181a30616)) (q (w 0x28d4072839500da 0xafc119824e80db 0x1a5433d83750376 0x15c22584210bfe) (w 0x32408d830b018a 0x15e001839501e2 0x15c078805d00d9 0x15e07284d7146a)))) (q (q (q (w 0x16041fb80b702cd 0x23c5e0877b0e1a 0x9da036c1c507a6 0x17fc12782f90466) (w 0xc2c062844b0842 0x17402b8107036a 0x48c51a806d0252 0x1a6407284d7072a)) (q (w 0x2624078890f09be 0x1a5203bc0030a72 0x112c21085ff1b1a 0x17402b81070616) (w 0x28d4072839501e2 0x2aa02bc00309ae 0x1804100800f0066 0x196409788790bfe))) (q (q (w 0x68c08d8197015e 0x135c51a8057029a 0x262407880770a9e 0x258c26f86990a72) (w 0x258c12180051be6 0x9e2019c003001a 0x3941ac80c5011a 0x5540b580cd02a6)) (q (w 0x258c12180051be6 0x2554001800d0066 0xce11a8274801b 0x3202bc10d00fd) (w 0x3234031405d8a02 0x252a02ec05d001a 0x3602e800d0a02 0x21ca02ec00312dd)))))) (q (q (w 0xb44a280638a1a 0x342308897001a 0x6d401e813c80ef 0x137c4eb403d81ba) (w 0x20604184ce80ff 0x1dc439800d00fe 0xd3c242875480ef 0x27042c082f508d2)) (q (w 0x1b414c82c71782 0x17741e981c505a6 0x220c2ab897d0172 0x3403b81330682) (w 0xdb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,229),(2,1026874047126118425),(3,7010591510958326538280),(5,9408879926217474031773),(6,15033426006),(7,14631420108),(8,1139527815995244584),(9,6936818046011723456553),(10,14631444625),(11,4686022490507453284431),(12,7674633752568625430568),(13,15053106172381041901634),(15,1261025489527685125),(16,2194797043431818748834835700577517553563620568793553928224),(17,119989097627472091896922116),(18,1144037459110846549),(20,38093843211326643285699623509914927496649601548316),(21,1499169),(22,8322211925),(24,115457101795687592563761191),(25,127008022847528),(26,136349912072225),(28,7231862353554092130437),(29,16710811732),(30,8523355129940049723432),(31,16711622696),(32,139105000063133),(33,17114833127),(34,5030352047795253962174880773546009),(35,117110337732755),(36,136353669718103),(38,14295408774),(39,828760197904244776),(40,959367887646138408),(41,38387232159450403762200638),(42,45199228305374108293393178723526778892),(43,10537312390),(44,851280945893924904),(46,2031716),(47,983027757818548724374880436228),(49,16644743192),(52,124825649627337668176429078),(53,3837386685925652897799),(54,9150593936701966966824),(55,9799082121),(56,1135033564968681574),(57,7748194942240954539450896461873196),(58,1040411787466358824),(60,12684992669),(61,1148519072331235368),(62,136903559970901),(64,116555078443095),(65,6510272597),(66,1153061707238965405),(67,1148554259521527893),(68,101167016476820),(69,119860929085644),(70,101166680875141),(71,1860056471401062422),(72,1148532264726044808),(77,16711123029),(79,16644759648),(82,104465954168982),(83,1265563178176782358),(86,103366442500244),(87,103366039732372),(88,103366442385556),(89,846764701413171340),(90,14295474325),(94,7674624743720103247912),(98,9798992004),(99,62870636581019528467644549),(101,1466515),(102,1499315),(104,1396146123604926483),(106,81922609545244),(108,12685107357),(113,1008923974744932437),(116,3468379716619109343251),(119,1724912745834659862),(120,16980091037),(121,2576128492271751800853725983252505),(122,103366442541220),(123,14362001432),(124,136901815623844),(126,136901949841558),(128,6789226075723526103080),(129,12685000861),(130,982999348172499781774869766169),(132,136901479923860),(133,16912449632),(134,10537312403),(136,17181909175),(137,101167016550548),(142,1148555906038071444),(143,17114833069),(144,37480611392548597035008028),(146,15034130528),(147,13208364209366676987945),(149,1153061707239104669),(155,11437445230550092996630),(156,25389877308237277976117252),(157,25389877308238377689071620),(158,959367887646474397),(159,9224371949235441213587),(161,136901949841543),(162,140202162454711),(173,140199612096657),(174,117112082849926),(175,140204713115831),(176,140200551833772),(178,140754468642973),(181,12416639016),(183,15503999183),(184,279245718563242001),(185,139104865755350),(187,140199410892957),(191,138001058660500),(192,1950111969126457361),(194,96724396025092382354776086),(195,2576128492271751800843279817449489),(196,14295908485),(197,562982392705581078),(198,139102516609181),(200,16711622839),(201,846764701413154949),(202,103364831715475),(203,102815344337044),(209,11074052136),(210,122113314174696520581120029),(211,5839167565),(212,11611185192),(216,67103057689934427164221585),(219,8264970107969702985768),(223,38387896246749454301323311),(225,846774597219229829),(228,382498484449131593350447838612681763700768),(232,8301741978034784763944),(233,10330568516987066195975),(234,138003005079700),(235,136903425425432),(238,1842040974185308206),(239,33551455035463848864268334),(249,1139548709937668268),(255,1153061708313002129),(265,1026915284114505769),(269,18740379562073483647385622),(277,309517049491862665987245850668),(279,51513264173823492832552645276297535510),(280,100617059360808),(282,127005338427432),(283,100616522227752),(287,472950223541218124266982146088),(288,14227767320),(302,5839167517),(305,101716034101288),(306,91820295004200),(308,101716033871912),(311,15033171992),(316,12819292332),(322,38085074311363111413989420),(325,139104060399804),(326,1130507972356915350),(328,314470321470415540720478142508),(337,1000352270494192435406259298321),(343,138554371768461),(344,11806353090425982754833),(350,4686035998007800291353),(353,1139506373773656209),(359,1648386740299874367),(360,17114833118),(362,2576175536713327825010979210862617),(367,12483698833),(368,139104865665236),(372,127001042673703),(380,11879702568),(382,140203236532264),(383,16644743264),(385,11879456808),(392,8191178624776166097041),(403,117112082899092),(420,12986944724889436946449),(424,828762946817548328),(426,140204713033943),(437,140754602811564),(442,12483698728),(449,1010197459362780702218998349890),(450,127005875118215),(453,15237402456538739040278),(454,262475026394806660183716544552),(457,8052809885368284702762095335383058),(458,9799016488),(470,140203235794984),(483,14020966716627682312237),(514,1720444885033345071),(534,1468229558850871302),(560,4685936918815998140441),(564,1585320401457225760),(566,3837107434709196111889),(570,9445868003702573760684),(572,84628386433217748785111057),(615,14227914836),(616,31435871731111196889522201),(620,26297272838396777641328665),(621,140202699489376),(656,1441221702901375008),(659,4612235513110284541984),(665,1724948479425716256),(687,172884213794315999365151217887529065201710),(691,11843381705806361255968),(698,15101247574),(711,15436906723),(719,136349911851105),(733,124825465155388385798840342),(755,140202431127709),(756,1040435979809603719),(763,14631444613),(771,1540282755445891091),(772,29319919505397767626555414),(788,31133308234798268361678855),(831,138552828133500),(839,1144040762948034725),(861,314474553005990655441970348076),(864,2576175536713622981926657091674158),(865,2535563673064448460006931931799569),(868,115457101795687044351639596),(870,4686036004055584063548),(874,1823994134176776196),(876,1842008532686258180),(877,1441220603255398417),(879,1126024165952250003),(882,117110270566547),(885,1040432131183337622),(889,3350799),(891,3481873),(900,262470492037476332793191841836),(906,3514649),(907,3547417),(924,3481897),(929,4686035996358532849689),(932,1842030525603495980),(933,14942340130748496445506),(948,3137847),(951,3547447),(962,3547457),(963,14942245541958624911366),(965,3252549),(969,3252551),(982,1441205211099373585),(992,886471457400942560273295024160),(998,17047396478),(1003,3514721),(1008,3416421),(1014,3449191),(1025,479138177808791629520237438207410460426268),(1034,17114833101),(1057,954863184950075446),(1058,1135023666544517174),(1067,1013406683718885509),(1072,936861435589664925),(1089,1491011),(1090,855785096552431751),(1096,126035128867289459990233148),(1099,8389402648),(1100,1459212463857246217),(1110,8301958157414907936913),(1114,9334984841538728763528),(1116,279245718563225617),(1117,31433842382079911780335633),(1119,136348636086288),(1127,4685968444562810036279),(1134,10367642179909597126688),(1228,1720444885033271358),(1229,1540282755446382614),(1233,28412966809682178847457288),(1236,3383639),(1237,3383607),(1241,3416445),(1252,3383679),(1262,688152),(1288,2213825479221123923976),(1306,16644784337),(1324,1117009262330699801),(1326,3383655),(1327,1720444883154198590),(1343,2629929),(1346,3449175),(1358,1441221703438303264),(1386,3449113),(1390,10330613552982870114321),(1400,1787965337157812228),(1402,10330613552982870097937),(1405,130855843790957),(1413,1783483730447679532),(1415,14610298737421724516418),(1421,10957834409676634619940),(1432,1843224),(1433,1265558230038773780),(1435,136354475253845),(1450,16711950520),(1470,4685968442362444513312),(1472,1076461478293684399),(1480,136349105922089),(1481,1071978770998018193),(1487,1720444885033402430),(1502,7674638256169058181253),(1507,1720444884831576111),(1517,1396146124343336982),(1518,1148547662855405744),(1521,10330559509787811454981),(1524,255044968012293734397450125334),(1528,13134550210374361849933),(1530,140203236540631),(1533,1441221708136013856),(1540,140203236311206),(1564,4686022485557973057568),(1565,136347831246934),(1566,9150521906049991196817),(1572,38387896201690915220488221),(1578,4612235516959716245536),(1601,936844940499099788),(1611,136349911851093),(1612,693271812246240726328182636550),(1621,120410819035284),(1625,17114800312),(1629,16980582584),(1637,12617964804669589348377),(1640,886396504000112941366606348311),(1642,1261061223655587860),(1658,28412966877236173258014740),(1664,1441205211233591313),(1666,1720444884832075831),(1669,1396185707164614678),(1681,1400686560898859058),(1682,130857387614374),(1686,1148518522240155798),(1714,1157562007659970644),(1725,828762948495523990),(1727,14093884498193632993367),(1730,1116994424628510761),(1745,2576128491667288936085707345477676),(1747,124808865546388),(1758,130855843766437),(1798,1819524075560099884),(1805,115465033918169381509677135),(1808,1711436586065633325),(1824,140202833854624),(1898,1720444885033271343),(1906,136351724003460),(1914,21104029996757999467983707291439710252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752569 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x35ea03bc5391289 0x221203fc16b0462 0xb8204bc16b046e 0x3b9400684e90022) (w 0xb840b580cd00a2 0x2624487800d09d2 0x2e0423a401180da 0x5ac06681130d0a)) (q (w 0x2d409e800305f2 0x224c03b816b019a 0x1a14363890f0a82 0x4634c806d0022) (w 0x32ec33f406d8a16 0xfc00684e900da 0xaf444b80998022 0x90204ec099001a))) (q (q (w 0x14e449e40a18a72 0x2e0457d40a38006 0x36408186cd06ea 0xd42054c0cd0736) (w 0x2a405680d5029e 0x20e43eb85810936 0xfc00685571332 0x2b2054c887019a)) (q (w 0xd5c02b82310206 0x221c05483cb0286 0x210c29c80cd007e 0x1b40508541038a) (w 0x460088099013a 0x1dec38681851125 0x23c0c681c507a6 0xd040998d851312)))) (q (q (q (w 0x2c3a036c1590aae 0x11a401688030726 0x2e445be408f838a 0x36f4223860d116a) (w 0x1040078a3503aa 0x1a64300868f0516 0x604427409981e2 0x124c27680c70f86)) (q (w 0x18d4225800f0846 0x13140208a350bfe 0xbc0c481d51956 0x155c04c8213006e) (w 0x96a04cc00302ca 0x19c3d6821914fe 0x484020884f051a 0xa1c14a86010586))) (q (q (w 0x60c4be82131dca 0x33407880af03ca 0x4ec4d1409d8006 0x112c033846d0846) (w 0x32ac0e58a35109e 0x7401b81c3005e 0xf2c1ea83cf013a 0x16d4496802d0132)) (q (w 0x714314896f0baa 0x2bc0f281830aae 0xbe00180cd01e2 0x213a04cc39b01e5) (w 0x3c2238187116a 0x1a3c34a867903aa 0x25f404c86990c02 0x14fc022409d925a))))) (q (q (q (q (w 0x84c0c484c500a6 0x25bc2ea85b5013a 0xeac07940458006 0xf541e78b0a80a7) (w 0x2bc0298045013b 0xbc44981050132 0x3344be892d0aae 0x2c2c1738b7c805f)) (q (w 0x3cc297839f0522 0x14c0e285570a7e 0x224c0828053013a 0x24b42ab802f016a) (w 0x5bc045402f92fa 0x1046d38cab0bfe 0x84c0f980370312 0xc06680f1015e))) (q (q (w 0x5bc193800e806f 0xa2c02086550cae 0xde07880370c02 0x23a020c6711891) (w 0x272456a87d714be 0x1dec3bf87830ace 0x3a40208b0b0a42 0x27402981c50aae)) (q (w 0x24b42ab810500a6 0xdc4bb404192fa 0x10444980b5005e 0x1b44c4890f001a) (w 0x2514008800d00c6 0x2772017c00d005a 0x32642d2403789be 0x2bc427680650c9a)))) (q (q (q (w 0x181c2c0848103ca 0x1c240578b0b03a6 0x1c5c3f08a850fae 0x14b41cd83a10d12) (w 0x20ec41a88371072 0x14f426f89991872 0x19a40e285270aae 0x182400e80228083)) (q (w 0x122424280c503a6 0x25dc36485e911ba 0x149c4968d7f0d76 0xaf448780cd038a) (w 0xc334855712de 0x3141c289768047 0x127400e87c1109e 0x181c2c086d50036))) (q (q (w 0x2a143f687d703a6 0x20ec41b88390e2e 0x2c2c3a486e50046 0x1041e583cf1c1a) (w 0x714293897d125a 0x2d415e890f019a 0x155c4b785411126 0x3b5200ec0030cd2)) (q (w 0x71400e80238a66 0x4401b800d0aae 0x124006401d805e 0x44c109401d803a) (w 0xde285801c805f 0x75c08884611201 0x13a403e84cf1aca 0x7401b80a10083)))))) (q (q (q (q (q (w 0x2fec0104045801a 0x1e1454287ed0fae 0x1cc41d88371072 0x245426785d50a5a) (w 0x149c01185391282 0x155c0e280a30a7a 0x1040228669001a 0xdc00e8011001a)) (q (w 0xd2a00ec1250023 0x26ac4e4838b0062 0x34008826f0266 0x33444cc402187a6) (w 0x3f41ad83cb0432 0x29740c880cd0252 0x15242af40319392 0x257c48e822a806f))) (q (q (w 0x7449d800d005a 0x348c68540418022 0x24ec0168669098e 0x441378133003a) (w 0x89c0774045801a 0x1141878041080a 0x5c3bd8825078e 0x25742c4802107a6)) (q (w 0x9bc09989630002 0xb4334895b098e 0x34008801d1276 0x15c44540218006) (w 0x42407c80590a8e 0x24144b18191036e 0x7449d802d0042 0x40a020c011001a)))) (q (q (q (w 0x2b426082790362 0x19c073884b0226 0x153c0e4816702c6 0xc412e899b1116) (w 0x24744d489c9080a 0x16240c880cd12be 0x9bc01089050056 0x3400e893b005a)) (q (w 0x44ae80410baa 0xc008895b12c6 0x2fec290822a8063 0x10429380310ef6) (w 0x257c48e802b002e 0xb4334895b098e 0x2414006801d1276 0x258c000895d0042))) (q (q (w 0x1444006c0030022 0x5e001896f0023 0x8ba00ec4ff0019 0x1dbc38b89b3078e) (w 0x8641d88350f0a 0x76006801d0ae9 0x32018cb310019 0xdc61c40418a0e)) (q (w 0xd41d7818b18aa 0x24b44be801d1126 0xde00b866907a6 0xe2c1a582e9173d) (w 0x2e7a022c9ab1392 0x27241c5834b0b7e 0xa8c17a40499356 0x1b043a583f10ea6))))) (q (q (q (q (w 0x20943ef8e2117e2 0x16240df80490ef6 0x19a41e98133002e 0x743a1855b0aba) (w 0x18fc15781d080a7 0x174c261830304d2 0x13640e08423109e 0x77c5e382cb153a)) (q (w 0x157464b8b9f0c1a 0x150c3bd87430ab6 0x24b40298977008a 0x243c09983d312fa) (w 0x19a4020894502d6 0x13a401881731312 0x166001800d003a 0xa466582250859))) (q (q (w 0x20dc3b78a850696 0x1e4c02c883b106a 0x20947108543161e 0x156c0298977008a) (w 0x131c12e87430aba 0x24b44be8041128a 0x5c33483d30266 0x7427481731312)) (q (w 0xc40b5890f001a 0x16e42db84d88053 0x368c3b7813680b3 0x16468288cf1076) (w 0x1244128e210a86 0x19a41e981330b12 0x743a184c7002e 0x1242a1838c8093)))) (q (q (q (w 0x25143a1855d0ab6 0x5cc4c480290082 0x13a4006816b121e 0x24b44be8031003a) (w 0x15ec0b9810a8053 0x14a02cc4e9001a 0x1da45ed40498092 0x65461e4053978e)) (q (w 0x213c18181cd097a 0x1b040298a9d0382 0x1d0c64b800d0736 0x25dc02285430ef6) (w 0xf4c4be892d0092 0x19a402089450266 0x19600e803100b2 0xfc4151805305e9))) (q (q (w 0xf4c00e81330cd2 0x38843a580650ea6 0x1143bd88250a86 0x15742ad804912ee) (w 0x5c09983d30e86 0x164334892d12fa 0xc400e8041128a 0x2940d18ee4808b)) (q (w 0x12604b80570162 0x40c03f804f1dc9 0x33404b804900ae 0x3b9408080568093) (w 0x6a403c808d0162 0x243c066804904f2 0x1044a28c97008a 0xa600e802900b2))))))) (q (q (q (q (q (q (w 0xd401b82e70435 0x5fc09f403587a6 0x5e403c88ad0426 0x215c61e810d032a) (w 0x4a01bc003039a 0xbec16f83010206 0x153c3068b93006e 0x1d0c2118d05109e)) (q (w 0xb5425e802102e2 0x19a401a8507128a 0xf4c6c281731312 0x25f401484e9001a) (w 0xc4487813302b2 0xbc0444013803a 0x386c1c140218006 0x26a44e481a71332))) (q (q (w 0x3b4098877b0db2 0x22e40b883f701f6 0xbe01684c705e6 0x2c2c5f181d300bd) (w 0x20dc1d08717150a 0x8c4cc8c391076 0x30f2011c02d0cd2 0x64c0ca8ee50622)) (q (w 0x40c1f181b0806b 0x213c011854f006a 0xac496897d005e 0x12f40168c97039a) (w 0x29c0b3400d801a 0x103c5998be28047 0x4c409687870daa 0x1843c3402f898e)))) (q (q (q (w 0xbc77a802319ea 0x149c1ea83cf1c1a 0x5c00e802d0cd2 0xb43348527001a) (w 0x4c0158041128a 0xa44be892d0062 0x36008801d002e 0xdac007856f05a1)) (q (w 0x3e40a86b5023e 0x464c4800d1316 0xac2009c4f912a9 0x30ec008401787a2) (w 0x251200ec955013e 0x2cdc0084023992e 0x144c03189450053 0x77400d402b90e6))) (q (q (w 0x12745f4402d87a2 0x2264448402f8aaa 0xbc43c5877d1422 0x1c2458785f30db6) (w 0xf440e2802d0a7a 0x15414f85a48063 0x1f8437b88990afa 0x1df43c08a110b76)) (q (w 0x1b6c178878b0ef6 0x1c2458786f30be6 0xf442c4853d0036 0x4cc0e2802f0d86) (w 0x1b0c0178031005a 0x5da00dc1c50266 0x72c00a80bd0032 0x179c00d884f117e))))) (q (q (q (q (w 0x258c0e2852d0316 0x4402e88830a0e 0xac099898b12fa 0x3426f801d121e) (w 0x224c2a082fe802b 0x1dc00ac011002a 0x39044c540118022 0x258c2b481cd001a)) (q (w 0x251412e88930022 0x3400e898b002a 0x31408e86de8023 0x3341f28006802b) (w 0x13400a400782d6 0x6a411f80f4802b 0xd6c1ab804b02c2 0x14409e8015046e))) (q (q (w 0x56003816b019a 0x6602b81030161 0x262c0b5814512a9 0x1ea00dc00d0022) (w 0x34008898b02d6 0x6412e8892803b 0x1c00e80090346 0x262c00a894502d6)) (q (w 0x6c2da858f0022 0x3022003c003001a 0x40c057400982ba 0x13540048263046a) (w 0x461d680b50196 0xe41ba82af17b9 0x68c20e85f7032e 0xeb40088395018a)))) (q (q (q (w 0x22008c003016a 0x1d426a804704ca 0x44006803d075a 0x2ba004c5e70086) (w 0x40c02b80ad04c6 0xcc1d68d250cba 0x1c4bb861917ea 0x8c006898b12aa)) (q (w 0x18641aa89890026 0x25544c5800712ee 0x18c0404011801a 0x167a009c0070022) (w 0x25dc00789890012 0x2964006898b000e 0x25da004c0110026 0x258c4c5800705fa))) (q (q (w 0x142c003c00d0012 0xfc659800d1292 0x1c04d8009800e 0x4429c80088023) (w 0x345aa89668013 0x1c004803f1966 0x260658020800f 0x46260806f0121)) (q (w 0x22ea009c00d0f99 0x1200ac00705e6 0x24200cc0070006 0x11e40b3884f00b6) (w 0x1c2200dc0070266 0x14f400b86db0692 0x4cc0e2852d0316 0x1c5c3ed87150f06)))))) (q (q (q (q (q (w 0x30f45de8008802f 0x5c427815b0396 0x2d42f38a350036 0x3c4c481c512fa) (w 0x26242cf80070a16 0x220c0ac8d85001e 0x277400980190a16 0x26285890f000e)) (q (w 0x26ac03482cf0695 0x88440581a50ef6 0x492007c007001a 0x12cc43040098012) (w 0x1bac0058177082a 0x2622005c3e7019a 0x2c6a00bc50b02be 0x25dc12b85890baa))) (q (q (w 0x2c0f780270432 0x2bd4094813b1a5a 0x25bc06681d315ba 0x213c0338183125a) (w 0x1c28586e50022 0xb2412b400b8006 0xe84057828503ca 0x34043d686db0736)) (q (w 0x1c4c38a87390f06 0x213c03382f30016 0xd0405a86e50022 0x277400281c5019a) (w 0x4c00b850b12fa 0x167c001800d000e 0x2400980170a16 0x3a002c507024a)))) (q (q (q (w 0x1dbc06881390daa 0x1c343f98cd5003e 0x7fc3068069024e 0x5421288470982) (w 0x4cc11084d1038a 0xec480806b1276 0x1ae42ea81110a22 0x133c4a0893d122a)) (q (w 0x277400289451292 0x160038003001a 0x344c5400989be 0x3e04180048017) (w 0x2540ca8c830205 0x5e29c80048027 0x4e00881cb0025 0x13fc00cc0290009))) (q (q (w 0x1404389548037 0x2e00580190036 0x944ac40198a02 0x3600680050032) (w 0x6403e853912b5 0xe00180050016 0x6407b800f04dd 0x72c0598010801f)) (q (w 0x214095884b0126 0x5c4a58133002a 0xc2ea801900fa 0x884005800d0d72) (w 0x460038005001e 0x6e002801901c5 0x136c42584b30025 0x6c0998011002a))))) (q (q (w 0x88400780171296 0xc00c807d0baa 0x14003800b001a 0x1f4342800100e2) (w 0x24002800b0032 0x442289048003 0x6403e86850222 0x14005800d0d72)) (q (w 0x144400540018012 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,(R u37 (R u1 Z1678 1) 37),(R u120 Z2794 120)⟩,⟨⟨Z184,Z3945,Z184,Z184⟩,(R u21 Z1052 21),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨⟨Z478,Z4054,Z478,Z478⟩,(R u120 Z1224 120),(R u108 (R u100 Z2257 100) 108),Z3412⟩,⟨⟨(R Z669 u69 69),Z4158,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3871,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,Z1763,(R u120 Z2841 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3985,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1083 21),(R (R Z2032 u36 36) u56 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z505,Z4087,Z505,Z505⟩,Z1288,(R u46 (R u37 Z2284 37) 46),Z3447⟩,⟨(R u79 Z754 79),(R u32 Z1504 32),(R Z2563 u58 58),Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3898,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,(R u108 (R u100 Z1849 100) 108),(R u120 Z2909 120)⟩,⟨⟨Z393,(R Z4012 u60 60),Z393,Z393⟩,Z1129,(R u120 (R u100 Z2056 100) 120),Z3302⟩,⟨⟨Z541,Z4118,Z541,Z541⟩,Z1341,(R u46 Z2345 46),Z3519⟩,⟨(R u32 Z794 32),Z1545,(R Z2615 u59 59),Z3722⟩⟩,⟨⟨⟨Z149,Z3926,Z149,Z149⟩,Z1016,(R u101 Z1901 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1170 85),(R u46 Z2135 46),Z3337⟩,⟨⟨(R Z587 u44 44),Z4136,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1422,Z2411,Z3569⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1595 79),(R u37 (R u21 Z2716 21) 37),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u101 (R u65 Z1704 65) 101),Z2799⟩,⟨⟨Z261,Z3951,Z261,Z261⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u46 Z3178 46)⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,(R u57 Z1239 57),(R u108 Z2261 108),Z3428⟩,⟨⟨(R u46 Z691 46),(R Z4165 u60 60),(R u46 Z691 46),(R u46 Z691 46)⟩,Z1470,(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,Z1785,Z2851⟩,⟨⟨(R u79 Z334 79),Z3995,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1102,(R u100 Z2044 100),(R Z3258 u123 123)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R Z2325 u110 110),Z3491⟩,⟨(R u79 Z768 79),(R u32 Z1513 32),Z2586,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3908,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,(R u108 (R u100 Z1862 100) 108),(R u57 Z2924 57)⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3317⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R (R Z1365 u28 28) u59 59),(R u46 Z2349 46),Z3525⟩,⟨(R u79 Z804 79),(R Z1550 u96 96),Z2636,Z3749⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3931,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1023,(R u46 (R u37 Z1907 37) 46),(R u57 Z3106 57)⟩,⟨⟨Z460,Z4039,Z460,Z460⟩,Z1188,Z2170,Z3353⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4141,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1429,(R u79 Z2418 79),Z3575⟩,⟨Z896,(R u79 Z1599 79),(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,(R Z1734 u36 36),Z2824⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R Z3206 u122 122)⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,(R u57 Z1251 57),(R u108 (R u100 Z2266 100) 108),Z3434⟩,⟨Z718,(R u85 Z1487 85),Z2541,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R u100 Z1797 100),(R u120 Z2894 120)⟩,⟨⟨(R u79 Z346 79),Z3999,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1106 85),(R u100 Z2048 100),(R Z3263 u123 123)⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,Z1325,(R u46 Z2335 46),Z3506⟩,⟨(R u79 Z774 79),Z1518,(R Z2592 u122 122),Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,Z999,(R u37 Z1878 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1154,(R u57 Z2083 57),Z3322⟩,⟨⟨(R u79 Z556 79),Z4127,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1372,Z2383,Z3546⟩,⟨Z818,(R u32 Z1558 32),(R (R Z2644 u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R Z1037 u116 116),(R u37 Z1915 37),(R u57 Z3118 57)⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R u32 Z1196 32),(R (R Z2194 u44 44) u59 59),Z3384⟩,⟨⟨Z612,Z4146,Z612,Z612⟩,Z1436,Z2425,Z3591⟩,⟨Z901,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2770,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,(R u100 Z1751 100),(R u120 Z2837 120)⟩,⟨⟨Z293,Z3981,Z293,Z293⟩,(R u21 Z1078 21),Z2009,Z3211⟩,⟨⟨Z501,Z4083,Z501,Z501⟩,(R u121 Z1271 121),(R u108 Z2272 108),Z3441⟩,⟨(R Z722 u110 110),Z1496,Z2554,Z3647⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,Z971,(R u100 Z1801 100),(R u120 Z2905 120)⟩,⟨⟨Z374,Z4006,Z374,Z374⟩,(R u85 Z1110 85),Z2052,(R u120 Z3295 120)⟩,⟨⟨(R Z533 u15 15),Z4114,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1337 u122 122),(R u46 Z2341 46),Z3512⟩,⟨(R u32 Z789 32),Z1533,Z2601,Z3716⟩⟩,⟨⟨⟨Z139,Z3921,Z139,Z139⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4026,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3327⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,(R Z1390 u123 123),Z2390,Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),Z1571,(R (R (R Z2672 u36 36) u56 56) u60 60),Z3763⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3941,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1041 u116 116),(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨Z473,Z4048,Z473,Z473⟩,(R u120 Z1215 120),(R u108 (R u100 Z2251 100) 108),Z3397⟩,⟨⟨(R u79 Z645 79),Z4152,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1443 u96 96),Z2429,Z3613⟩,⟨Z906,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 Z2790 120),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120)⟩,⟨⟨(R u100 Z185 100),Z3947,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1057 21),(R u37 Z1960 37),Z3155⟩,⟨⟨Z479,Z4055,Z479,Z479⟩,(R u120 Z1227 120),(R u108 (R u100 Z2258 100) 108),Z3417⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,(R u21 Z1455 21),(R u108 Z2467 108),Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3872,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,Z1765,(R u120 Z2842 120)⟩,⟨⟨(R u79 Z331 79),Z3986,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1084 21),(R (R Z2034 u36 36) u56 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z507,Z4088,Z507,Z507⟩,Z1293,(R u101 Z2313 101),Z3449⟩,⟨(R u79 Z759 79),Z1507,(R Z2565 u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3899,(R u1 Z99 1),(R u1 Z99 1)⟩,Z983,(R u108 (R u100 Z1853 100) 108),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z400,Z4013,Z400,Z400⟩,(R u21 Z1130 21),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨⟨(R u79 Z543 79),Z4119,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1352,(R u46 Z2346 46),Z3521⟩,⟨Z795,Z1546,(R Z2616 u59 59),Z3724⟩⟩,⟨⟨⟨Z152,Z3927,Z152,Z152⟩,Z1017,(R u101 (R Z1904 u69 69) 101),(R u108 Z3097 108)⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4138 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1423,(R u79 Z2412 79),Z3570⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1596 79),(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,Z1712,Z2804⟩,⟨⟨(R Z269 u5 5),Z3952,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z488,Z4059,Z488,Z488⟩,(R u57 Z1242 57),(R u108 (R u100 Z2263 100) 108),Z3430⟩,⟨⟨Z692,(R Z4166 u60 60),Z692,Z692⟩,(R u85 Z1475 85),Z2511,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,Z957,(R Z1787 u36 36),Z2858⟩,⟨⟨(R u79 Z335 79),Z3996,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1103 85),(R u120 Z2045 120),(R Z3259 u123 123)⟩,⟨⟨Z515,Z4094,Z515,Z515⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2330 46),Z3495⟩,⟨(R u79 Z771 79),(R u32 Z1514 32),(R (R Z2588 u116 116) u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3909,(R u65 Z116 65),(R u65 Z116 65)⟩,Z990,(R (R u100 Z1867 100) u116 116),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z3318⟩,⟨⟨(R u79 Z550 79),Z4124,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1366 u28 28) u59 59),(R u46 Z2353 46),Z3531⟩,⟨(R u79 Z805 79),Z1553,Z2639,Z3752⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3932,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1026,(R u46 (R u37 Z1910 37) 46),(R u57 Z3111 57)⟩,⟨⟨Z462,Z4040,Z462,Z462⟩,(R u32 Z1190 32),Z2188,Z3359⟩,⟨⟨(R u108 Z595 108),Z4142,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1430,Z2420,Z3577⟩,⟨Z897,(R Z1601 u96 96),(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R Z1735 u36 36),Z2826⟩,⟨⟨Z287,(R Z3958 u60 60),Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,Z1256,(R u108 (R u100 Z2267 100) 108),Z3436⟩,⟨(R Z719 u110 110),(R u85 Z1488 85),Z2548,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,(R u100 Z1798 100),(R u120 Z2899 120)⟩,⟨⟨(R Z349 u69 69),Z4000,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2049 100) 120),Z3291⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,Z1328,(R u46 Z2336 46),Z3508⟩,⟨(R u79 Z775 79),Z1519,(R (R Z2593 u116 116) u122 122),Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3917,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1001,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3323⟩,⟨⟨(R u79 Z557 79),Z4128,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1375,Z2385,Z3550⟩,⟨Z830,(R u32 Z1560 32),(R (R Z2645 u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z3937 u60 60),(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1038 u116 116),(R u101 Z1932 101),(R u57 Z3124 57)⟩,⟨⟨Z470,Z4044,Z470,Z470⟩,(R u32 Z1199 32),(R (R Z2195 u44 44) u59 59),Z3390⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4147,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1440,(R u79 Z2426 79),Z3602⟩,⟨Z902,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2771,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z941,(R u100 Z1752 100),(R u120 Z2838 120)⟩,⟨⟨(R Z296 u69 69),Z3982,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1080 21),Z2011,Z3227⟩,⟨⟨Z502,Z4084,Z502,Z502⟩,(R u121 Z1274 121),Z2276,Z3443⟩,⟨(R Z723 u110 110),Z1500,Z2557,Z3649⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z972,Z1808,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z377,Z4007,Z377,Z377⟩,(R u85 Z1111 85),(R u120 Z2053 120),Z3296⟩,⟨⟨(R Z534 u15 15),Z4115,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1338 u122 122),(R u46 Z2342 46),Z3514⟩,⟨Z790,Z1536,Z2604,Z3718⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R Z1013 u28 28),(R u101 Z1894 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3328⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,(R Z1391 u123 123),Z2394,Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1579 u15 15),(R (R (R Z2673 u36 36) u56 56) u60 60),Z3764⟩⟩,⟨⟨⟨Z181,Z3942,Z181,Z181⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,(R u120 Z1218 120),(R u108 Z2252 108),Z3401⟩,⟨⟨(R u79 Z647 79),Z4153,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1445 u96 96),Z2435,Z3614⟩,⟨Z908,(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,Z924,(R u101 (R u65 Z1698 65) 101),Z2796⟩,⟨⟨(R u100 Z186 100),Z3948,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z3158⟩,⟨⟨Z480,Z4056,Z480,Z480⟩,(R Z1229 u96 96),(R u108 Z2259 108),Z3424⟩,⟨⟨(R u46 Z684 46),Z4160,(R u46 Z684 46),(R u46 Z684 46)⟩,(R u21 Z1456 21),(R Z2485 u110 110),Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z953,Z1782,Z2849⟩,⟨⟨Z332,Z3991,Z332,Z332⟩,(R u21 Z1085 21),(R u100 Z2042 100),(R Z3237 u59 59)⟩,⟨⟨Z508,Z4089,Z508,Z508⟩,Z1296,(R u101 Z2316 101),Z3452⟩,⟨(R u79 Z761 79),(R u32 Z1511 32),(R Z2566 u58 58),Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3905,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u108 (R u100 Z1855 100) 108),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z401,Z4014,Z401,Z401⟩,(R u21 Z1131 21),Z2064,(R u120 Z3307 120)⟩,⟨⟨(R u79 Z544 79),(R Z4121 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1363 u28 28) u59 59),(R u46 Z2347 46),Z3522⟩,⟨(R u32 Z796 32),(R Z1547 u96 96),(R Z2618 u59 59),Z3742⟩⟩,⟨⟨⟨Z155,Z3929,Z155,Z155⟩,Z1018,Z1905,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,Z1182,(R u108 Z2158 108),Z3341⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4139,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1424,Z2416,Z3572⟩,⟨Z883,Z1597,(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,Z1729,Z2806⟩,⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z3188⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,(R u57 Z1245 57),(R u108 (R u100 Z2264 100) 108),Z3432⟩,⟨⟨Z705,Z4167,Z705,Z705⟩,(R u85 Z1481 85),(R u121 Z2516 121),Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,Z959,(R Z1788 u36 36),(R u120 Z2887 120)⟩,⟨⟨(R u79 Z343 79),Z3997,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1104 85),Z2046,(R Z3260 u123 123)⟩,⟨⟨Z516,(R Z4097 u60 60),Z516,Z516⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2332 46),Z3500⟩,⟨(R u79 Z772 79),(R u32 Z1515 32),(R (R Z2589 u116 116) u122 122),Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,Z992,(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4018,Z405,Z405⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z3319⟩,⟨⟨(R u79 Z551 79),Z4125,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1367 u59 59),(R u46 Z2354 46),Z3536⟩,⟨(R u79 Z807 79),(R u32 Z1554 32),(R (R Z2641 u116 116) u123 123),Z3754⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,Z1032,(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,(R u32 Z1193 32),(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨⟨(R u108 Z601 108),Z4143,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1434,(R u79 Z2421 79),Z3578⟩,⟨Z898,(R u32 Z1609 32),(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z933,(R u100 Z1749 100),(R Z2829 u56 56)⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,Z1076,(R u101 Z1998 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z497,Z4081,Z497,Z497⟩,(R u121 Z1265 121),(R u108 Z2268 108),Z3437⟩,⟨(R Z720 u110 110),(R u85 Z1490 85),Z2551,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u100 Z1799 100),(R u120 Z2900 120)⟩,⟨⟨Z371,Z4002,Z371,Z371⟩,(R u85 Z1108 85),(R u100 Z2050 100),(R u120 Z3292 120)⟩,⟨⟨Z528,Z4101,Z528,Z528⟩,Z1331,(R u46 Z2339 46),Z3509⟩,⟨(R u79 Z776 79),Z1525,Z2594,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3918,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1008,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121)⟩,⟨⟨Z429,Z4024,Z429,Z429⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3325⟩,⟨⟨Z558,(R Z4130 u60 60),Z558,Z558⟩,Z1384,Z2387,Z3551⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1562 32),Z2651,Z3760⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3938,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1039 u116 116),(R u101 Z1934 101),Z3129⟩,⟨⟨Z471,Z4045,Z471,Z471⟩,(R Z1205 u56 56),(R u108 Z2201 108),Z3394⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4149,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1441 u96 96),(R u79 Z2427 79),Z3608⟩,⟨Z903,(R (R u32 Z1630 32) u64 64),(R Z2776 u56 56),Z3793⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z943,(R u100 Z1753 100),(R u120 Z2839 120)⟩,⟨⟨(R Z298 u69 69),Z3983,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1081 21),Z2020,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z503,Z4085,Z503,Z503⟩,(R u121 Z1277 121),(R u46 (R u37 Z2278 37) 46),Z3445⟩,⟨(R u79 Z752 79),(R u32 Z1501 32),Z2560,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z979,Z1817,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z378,Z4008,Z378,Z378⟩,(R u85 Z1112 85),(R u120 (R u100 Z2054 100) 120),(R u120 Z3298 120)⟩,⟨⟨(R Z538 u15 15),Z4116,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1339 u122 122),(R u46 Z2343 46),Z3515⟩,⟨(R u32 Z791 32),Z1543,Z2610,Z3719⟩⟩,⟨⟨⟨Z146,Z3923,Z146,Z146⟩,(R Z1014 u28 28),(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1168 85),Z2112,Z3331⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,(R Z1392 u123 123),Z2399,Z3566⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1591 79),Z2700,Z3773⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3943,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1046 21),(R Z1957 u110 110),(R u121 Z3143 121)⟩,⟨⟨Z475,Z4051,Z475,Z475⟩,Z1220,(R u108 Z2253 108),Z3403⟩,⟨⟨(R u79 Z648 79),(R Z4156 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1446 u96 96),(R u46 Z2437 46),Z3615⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R u101 (R u65 Z1703 65) 101),Z2797⟩,⟨⟨(R u100 Z187 100),Z3950,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u46 Z3166 46)⟩,⟨⟨Z484,Z4057,Z484,Z484⟩,Z1235,(R u108 (R u100 Z2260 100) 108),Z3427⟩,⟨⟨(R u46 Z690 46),Z4161,(R u46 Z690 46),(R u46 Z690 46)⟩,(R u21 Z1462 21),Z2488,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,Z1783,Z2850⟩,⟨⟨Z333,Z3992,Z333,Z333⟩,(R u21 Z1086 21),(R u120 (R u100 Z2043 100) 120),Z3246⟩,⟨⟨Z511,Z4090,Z511,Z511⟩,Z1305,(R u101 Z2320 101),Z3488⟩,⟨(R u79 Z764 79),(R u32 Z1512 32),(R Z2567 u58 58),Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3907,(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,(R u108 (R u100 Z1859 100) 108),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4015,Z402,Z402⟩,(R u21 Z1133 21),(R u57 Z2067 57),(R Z3313 u96 96)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R (R Z1364 u28 28) u59 59),(R u46 Z2348 46),Z3524⟩,⟨(R u32 Z797 32),(R Z1548 u96 96),(R Z2619 u59 59),Z3746⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,Z1020,(R u37 Z1906 37),Z3105⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,(R u32 Z1187 32),(R (R Z2168 u110 110) u122 122),Z3351⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4140,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1428,(R u79 Z2417 79),Z3574⟩,⟨Z894,(R u79 Z1598 79),(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z930,Z1732,Z2823⟩,⟨⟨(R Z272 u5 5),Z3954,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1068 85),(R u101 Z1987 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z492,(R Z4062 u60 60),Z492,Z492⟩,(R u57 Z1248 57),(R u108 Z2265 108),Z3433⟩,⟨Z708,(R u85 Z1482 85),Z2537,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,Z962,(R u100 Z1796 100),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z344 79),Z3998,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1105 85),(R u120 Z2047 120),(R Z3262 u123 123)⟩,⟨⟨Z520,(R Z4098 u60 60),Z520,Z520⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2333 46),Z3505⟩,⟨(R u79 Z773 79),(R u32 Z1516 32),(R (R Z2591 u116 116) u122 122),Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3915 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z3321⟩,⟨⟨(R u79 Z555 79),Z4126,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1369,Z2382,Z3545⟩,⟨(R u79 Z812 79),(R u32 Z1557 32),(R (R Z2642 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3934,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1036,(R u46 (R u37 Z1913 37) 46),(R u57 Z3117 57)⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,Z1194,(R (R Z2193 u44 44) u59 59),Z3378⟩,⟨⟨(R u108 Z607 108),(R Z4145 u60 60),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1435,(R u79 Z2424 79),Z3579⟩,⟨Z899,(R u32 (R Z1627 u28 28) 32),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,(R u100 Z1750 100),(R Z2830 u56 56)⟩,⟨⟨Z291,Z3960,Z291,Z291⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,(R u121 Z1268 121),(R u108 (R u100 Z2269 100) 108),Z3439⟩,⟨(R Z721 u110 110),(R u85 Z1493 85),Z2553,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u100 Z1800 100),(R u120 Z2901 120)⟩,⟨⟨Z372,Z4004,Z372,Z372⟩,(R u85 Z1109 85),(R u120 Z2051 120),Z3293⟩,⟨⟨Z532,Z4102,Z532,Z532⟩,(R Z1336 u122 122),(R u46 Z2340 46),Z3510⟩,⟨Z777,Z1532,Z2600,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3920,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3326⟩,⟨⟨Z562,Z4131,Z562,Z562⟩,(R Z1389 u123 123),Z2388,Z3559⟩,⟨(R u21 (R u1 Z842 1) 21),Z1566,(R (R (R Z2668 u36 36) u56 56) u60 60),Z3762⟩⟩,⟨⟨⟨Z179,Z3939,Z179,Z179⟩,(R Z1040 u116 116),(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨⟨Z472,(R Z4047 u60 60),Z472,Z472⟩,Z1214,(R Z2222 u123 123),Z3395⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4151 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R Z1442 u96 96),(R u79 Z2428 79),Z3610⟩,⟨Z904,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2777 u56 56),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3870,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u100 Z1754 100),(R u120 Z2840 120)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3984,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u21 Z1082 21),Z2026,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z504,Z4086,Z504,Z504⟩,Z1282,(R u46 (R u37 Z2281 37) 46),Z3446⟩,⟨(R u79 Z753 79),(R u32 Z1503 32),(R Z2562 u58 58),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z980,(R u108 (R u100 Z1846 100) 108),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z379,(R Z4011 u60 60),Z379,Z379⟩,Z1128,(R u100 Z2055 100),(R u120 Z3301 120)⟩,⟨⟨(R u79 Z539 79),Z4117,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1340 u122 122),(R u46 Z2344 46),Z3517⟩,⟨(R u32 Z793 32),Z1544,Z2613,Z3721⟩⟩,⟨⟨⟨Z147,Z3924,Z147,Z147⟩,(R Z1015 u28 28),(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z447 65),(R Z4031 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1169 85),Z2117,Z3333⟩,⟨⟨Z570,Z4135,Z570,Z570⟩,(R Z1393 u123 123),(R Z2406 u15 15),Z3568⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,(R u37 (R u21 Z2710 21) 37),Z3775⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3944,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1050 21),Z1958,(R u121 Z3144 121)⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,(R u120 Z1221 120),(R u108 (R u100 Z2254 100) 108),Z3410⟩,⟨⟨Z651,(R Z4157 u60 60),Z651,Z651⟩,Z1447,(R u46 Z2439 46),Z3616⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),(R u120 Z2793 120),Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
