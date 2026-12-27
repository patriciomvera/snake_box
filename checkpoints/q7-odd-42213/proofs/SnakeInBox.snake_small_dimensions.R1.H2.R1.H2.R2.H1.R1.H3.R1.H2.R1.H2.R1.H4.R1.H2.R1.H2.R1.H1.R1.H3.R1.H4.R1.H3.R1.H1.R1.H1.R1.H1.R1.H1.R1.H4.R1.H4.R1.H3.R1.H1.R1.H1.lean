import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (lf 57349) (lf 1499191) (lf 12913288357382577635406) (lf 3326217)) (node (lf 3025491222364862709779) (lf 140200551866551) (lf 468430992672604198) (lf 3260747)) (node (lf 125906229436549) (lf 14027432133) (lf 17248919761) (lf 2064508)) (node (lf 12684992653) (lf 1098999269653364932) (lf 8523833435) (lf 12684992653))) (node (node (lf 13221568645) (lf 101717107974313) (lf 17114587343) (lf 3211553)) (node (lf 954862087049461892) (lf 55531042086981) (lf 15638257893) (lf 3318163)) (node (lf 100617059377319) (lf 14027448519) (lf 2023669) (lf 126455917625396)) (node (lf 11745419407) (lf 135254830145734) (lf 68727664771132) (lf 11745419407))) (node (node (lf 1122313) (lf 8254906427) (lf 6913040483) (lf 3162411)) (node (lf 155037179789339) (lf 1468220762757849094) (lf 16712016041) (lf 3260783)) (node (lf 468400752277372936) (lf 123709085573265) (lf 16980582645) (lf 136353669906516)) (node (lf 11879653521) (lf 1810525) (lf 69826371108926) (lf 11879653521))) (node (node (lf 13892722831) (lf 68723570810925) (lf 486445941139210276) (lf 3350935)) (node (lf 29140078370853) (lf 647245) (lf 139104127393965) (lf 117657408552976)) (node (lf 12483674284) (lf 14430150867) (lf 17114783927) (lf 138553766936676)) (node (lf 29140480991253) (lf 139103322218701) (lf 1157564759124410592) (lf 29140480991253)))) (node (node (node (lf 1106053) (lf 34638307581975) (lf 123710025162959) (lf 3293461)) (node (lf 1220629) (lf 17114325175) (lf 9076870068535266394310) (lf 3260753)) (node (lf 1368103) (lf 15906480325) (lf 1153052362330144944) (lf 117659019165736)) (node (lf 4228259887) (lf 9003002017000365523092) (lf 17114833147) (lf 4228259887))) (node (node (lf 13221798021) (lf 136901614297257) (lf 53332622934096) (lf 3178789)) (node (lf 1252047976952643590) (lf 14295867589) (lf 1908967) (lf 3228003)) (node (lf 127005875314855) (lf 13893165199) (lf 2007219) (lf 116560447045686)) (node (lf 16040452239) (lf 6241869907) (lf 9445872513900345131196) (lf 16040452239))) (node (node (lf 11342520455) (lf 12819325083) (lf 1876069) (lf 3309867)) (node (lf 122056529363086) (lf 15503909063) (lf 68726792429645) (lf 3252619)) (node (lf 128104447385737) (lf 14027432081) (lf 16980549861) (lf 125358687682646)) (node (lf 3557187603) (lf 53332555767885) (lf 9445881521099197104318) (lf 3557187603))) (node (node (lf 2951695233922430500872) (lf 103916332548268) (lf 9003056068993060733092) (lf 3260741)) (node (lf 55528088969221) (lf 1695949) (lf 69826438291503) (lf 136349106503696)) (node (lf 7315267629) (lf 14430134419) (lf 2039929) (lf 139653412798566)) (node (lf 29140413874196) (lf 1135030266232520908) (lf 3219847) (lf 29140413874196)))) (node (node (node (lf 2483101701) (lf 34088551759894) (lf 15101321423) (lf 3293463)) (node (lf 1243039678052057092) (lf 4228259873) (lf 9076870068535266164902) (lf 3244381)) (node (lf 30239321546759) (lf 5436465223) (lf 1153051262549885104) (lf 136350717116456)) (node (lf 7449468967) (lf 51682885648454) (lf 17114816699) (lf 7449468967))) (node (node (lf 2617434119) (lf 16711622837) (lf 141302345490653) (lf 3309861)) (node (lf 101165808386184) (lf 14295801989) (lf 15638257833) (lf 3178861)) (node (lf 819750800968704134) (lf 1712209) (lf 2023603) (lf 126456051843126)) (node (lf 3288703017) (lf 4501428942933745877018) (lf 9445872510601273245884) (lf 3288703017))) (node (node (lf 9731907717) (lf 9224227824150620029082) (lf 55531981545509) (lf 3309875)) (node (lf 122058542629006) (lf 127008023044231) (lf 16980484325) (lf 3277179)) (node (lf 8560118009301034123400) (lf 1712273) (lf 16443547829) (lf 139652339056726)) (node (lf 11289668611578937106450) (lf 12839366271999406669900) (lf 17249067261) (lf 11289668611578937106450))) (node (node (lf 7674638256168252850312) (lf 8523341883) (lf 61029942616135) (lf 3211591)) (node (lf 10773348927599370608644) (lf 5436448837) (lf 17114718439) (lf 1474612)) (node (lf 7315365933) (lf 51132995510293) (lf 1153058410315284664) (lf 7315365933)) (node (lf 101716973625493) (lf 53332690034775) (lf 3293443) (lf 101716973625493)))) (node (node (node (lf 4630814725) (lf 1107989974287311026) (lf 17114587355) (lf 3244315)) (node (lf 12147925125) (lf 34088887386144) (lf 57731273498665) (lf 3211615)) (node (lf 56628540137479) (lf 7449731143) (lf 811091) (lf 116560312827956)) (node (lf 11879702695) (lf 1108007568553951430) (lf 68727731888189) (lf 11879702695))) (node (node (lf 11208351879) (lf 4094124083) (lf 9445746397716005126304) (lf 3227943)) (node (lf 12349341832) (lf 1026937276964839556) (lf 16712016101) (lf 3309933)) (node (lf 26940786663461) (lf 15101206735) (lf 1859795) (lf 117661971955796)) (node (lf 11879702697) (lf 16846151899) (lf 69827243532351) (lf 11879702697))) (node (node (lf 1187977) (lf 68723570860085) (lf 486445941139456068) (lf 3162431)) (node (lf 1319057) (lf 1044949476048404616) (lf 16980484269) (lf 92368640737296)) (node (lf 483375) (lf 6107603027) (lf 16712130775) (lf 138553498501216)) (node (lf 12550856883) (lf 139103322218715) (lf 17249050873) (lf 12550856883))) (node (node (lf 3422724115) (lf 69823216705591) (lf 56631493189671) (lf 3342663)) (node (lf 99517145063557) (lf 7315497029) (lf 17114718383) (lf 1835104)) (node (lf 15906250925) (lf 414377900465750036) (lf 2056315) (lf 15906250925)) (node (lf 9002857885867424759956) (lf 69825498701903) (lf 3178761) (lf 9002857885867424759956))))) (node (node (node (node (lf 155653) (lf 34638307680295) (lf 123710025195735) (lf 3178773)) (node (lf 14161191059) (lf 17114325179) (lf 495453140528185382) (lf 3293515)) (node (lf 810742502202318980) (lf 14832771277) (lf 17248919729) (lf 2080894)) (node (lf 15906349229) (lf 990909030104334484) (lf 8523833403) (lf 15906349229))) (node (node (lf 10000375941) (lf 12416639157) (lf 1843297) (lf 3244321)) (node (lf 47832446984211) (lf 55531042021381) (lf 15638257893) (lf 3342687)) (node (lf 96218610196615) (lf 14966989007) (lf 2056437) (lf 136351522422836)) (node (lf 16040452263) (lf 1108007568553951430) (lf 563017030879117372) (lf 16040452263))) (node (node (lf 1188959098322862084) (lf 4501284810151336230938) (lf 194620404039779) (lf 3195179)) (node (lf 14698373275) (lf 1468229558850871302) (lf 1908905) (lf 3285391)) (node (lf 468400752277356552) (lf 14027448465) (lf 16712114405) (lf 138552693194836)) (node (lf 1466419) (lf 53332555817045) (lf 9445881521099734106334) (lf 1466419))) (node (node (lf 13892968591) (lf 11658900734477227950124) (lf 9003074085041039229124) (lf 3178821)) (node (lf 55528357437477) (lf 745549) (lf 1135037413527748780) (lf 123154966773776)) (node (lf 1417261) (lf 14698586323) (lf 16577781975) (lf 139653278580836)) (node (lf 33538661720085) (lf 139103053717709) (lf 3162371) (lf 33538661720085)))) (node (node (node (lf 1204359) (lf 34088551858214) (lf 140202833862871) (lf 3326229)) (node (lf 46732801122323) (lf 17114325167) (lf 9076870068535266394278) (lf 3293521)) (node (lf 30239724216359) (lf 15906611405) (lf 1071986469257216176) (lf 123156577386536)) (node (lf 7449485359) (lf 1098999269653250196) (lf 16980599003) (lf 7449485359))) (node (node (lf 1543577607) (lf 16711622839) (lf 53332622934048) (lf 3195173)) (node (lf 10805747849) (lf 15369609413) (lf 15638257833) (lf 3309923)) (node (lf 127004935774343) (lf 16040845519) (lf 2056439) (lf 117659958689846)) (node (lf 1450033) (lf 8255152219) (lf 9445872513900345000124) (lf 1450033))) (node (node (lf 1122439) (lf 16845889723) (lf 57731139264549) (lf 3326251)) (node (lf 122058542678170) (lf 14430036103) (lf 68726792429613) (lf 3187075)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 16980549845) (lf 126458199326806)) (node (lf 3959873587) (lf 68725987057749) (lf 9445881518900173848766) (lf 3959873587))) (node (node (lf 7674566190327676371080) (lf 138551150198956) (lf 9003074083391570215076) (lf 3293509)) (node (lf 55528894341157) (lf 1794253) (lf 1648386740300070990) (lf 138548129792016)) (node (lf 4094009381) (lf 14698569875) (lf 141303956283577) (lf 139654620758136)) (node (lf 32988905898004) (lf 1135028616763703500) (lf 3227907) (lf 32988905898004)))) (node (node (node (lf 4630585349) (lf 105015777091751) (lf 17114603743) (lf 3326231)) (node (lf 12147925139) (lf 4094042145) (lf 9076870067985174806694) (lf 3277149)) (node (lf 56628540153895) (lf 6376005711) (lf 1007715) (lf 138549740404776)) (node (lf 4228243471) (lf 51682885648406) (lf 16846119099) (lf 4228243471))) (node (node (lf 4764917767) (lf 16711622825) (lf 1153045214564942032) (lf 3326245)) (node (lf 10738630792) (lf 15369543813) (lf 16712016101) (lf 3195245)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 2056419) (lf 136351656640566)) (node (lf 26941055115281) (lf 14967087323) (lf 2089087) (lf 26941055115281))) (node (node (lf 11342520453) (lf 1548349) (lf 59930430971973) (lf 3195197)) (node (lf 1318945) (lf 1035945575865442438) (lf 15906676941) (lf 3309947)) (node (lf 8560118009301034107016) (lf 15101206673) (lf 16443416757) (lf 125359358771296)) (node (lf 12282405043) (lf 12839492374438441861196) (lf 141304359002337) (lf 12282405043))) (node (node (lf 7674638256168252833928) (lf 4228309039) (lf 57731273252903) (lf 3227975)) (node (lf 99517413531813) (lf 6241787981) (lf 16040911055) (lf 1490998)) (node (lf 11879686309) (lf 50583239802948) (lf 1121531563521933496) (lf 11879686309)) (node (lf 103915996881045) (lf 69825498701915) (lf 3318163) (lf 103915996881045)))) (node (node (node (lf 9463472261) (lf 1107986675685277862) (lf 140202699579599) (lf 3293467)) (node (lf 14295408773) (lf 4161142816) (lf 66527500754985) (lf 3244383)) (node (lf 10846928735012546469894) (lf 5302181903) (lf 811059) (lf 117659824472116)) (node (lf 12819243183) (lf 122060220809414) (lf 68726792364093) (lf 12819243183))) (node (node (lf 13355835527) (lf 8254890043) (lf 1153045214564843680) (lf 3260711)) (node (lf 101165808386184) (lf 1630279) (lf 136904835899561) (lf 3342701)) (node (lf 57727649128485) (lf 1712335) (lf 1859763) (lf 123159530176596)) (node (lf 11879702673) (lf 14967070875) (lf 69827176546398) (lf 11879702673))) (node (node (lf 1384585) (lf 4094074925) (lf 486445941139456036) (lf 3211583)) (node (lf 1843361) (lf 127556637982856) (lf 15906480301) (lf 98965710602256)) (node (lf 163831125229612) (lf 5704933395) (lf 16712130743) (lf 139653010145376)) (node (lf 12282388627) (lf 139103053766869) (lf 141304224751841) (lf 12282388627))) (node (node (lf 1812127763) (lf 69823216672815) (lf 61029808136231) (lf 3162443)) (node (lf 125906229469349) (lf 5167947789) (lf 140203773452463) (lf 1867876)) (node (lf 12684992677) (lf 50583239688212) (lf 8523849851) (lf 12684992677)) (node (lf 9002839869819446395028) (lf 69825364451415) (lf 3211529) (lf 9002839869819446395028))))) (node (node (node (node (lf 155655) (lf 34638307680279) (lf 140202833862875) (lf 3227925)) (node (lf 14161240211) (lf 12819292335) (lf 128108608413863) (lf 3342667)) (node (lf 1026915284316102788) (lf 15906513101) (lf 17248690353) (lf 98967321215016)) (node (lf 1433647) (lf 1098999269653364884) (lf 8255135803) (lf 1433647))) (node (node (lf 11074183301) (lf 136901614297269) (lf 53332690051105) (lf 3277089)) (node (lf 47832446984199) (lf 1459212463857246212) (lf 128108608659625) (lf 3162467)) (node (lf 127005338443943) (lf 14966972615) (lf 2007267) (lf 138550545711156)) (node (lf 12819226767) (lf 1794139) (lf 68726725247036) (lf 12819226767))) (node (node (lf 1188972292462395396) (lf 12819341499) (lf 15504023779) (lf 3244331)) (node (lf 119859250946194) (lf 14430101703) (lf 16712016041) (lf 3309935)) (node (lf 101716705222823) (lf 15101206733) (lf 16712114389) (lf 139652204838996)) (node (lf 3691421747) (lf 68725987057755) (lf 9445881521099734106302) (lf 3691421747))) (node (node (lf 927837190414786694) (lf 139100906021045) (lf 9003074085041039229092) (lf 3195205)) (node (lf 29139809902597) (lf 745551) (lf 1957999) (lf 125353990062096)) (node (lf 3288703013) (lf 14295916691) (lf 16577781943) (lf 136354877866086)) (node (lf 32988906012708) (lf 1008927827197329612) (lf 3187075) (lf 32988906012708)))) (node (node (node (lf 9798992004) (lf 34088551858198) (lf 15101321431) (lf 3211543)) (node (lf 46732801122309) (lf 4228358193) (lf 8781695141208057757862) (lf 3342673)) (node (lf 25841275035655) (lf 14832738445) (lf 1153052362329948336) (lf 125355600674856)) (node (lf 4228243495) (lf 1761367) (lf 16980598971) (lf 4228243495))) (node (node (lf 2617319431) (lf 12416622761) (lf 53332622835744) (lf 3227941)) (node (lf 12416458901) (lf 13758931077) (lf 16712016103) (lf 3342691)) (node (lf 127005875364007) (lf 16040714383) (lf 2023651) (lf 123157516910646)) (node (lf 3288719401) (lf 6376087635) (lf 9445872513899808129212) (lf 3288719401))) (node (node (lf 11342520455) (lf 12550824091) (lf 59930162520133) (lf 3227955)) (node (lf 999903581619568782) (lf 15503777927) (lf 1639370194458083372) (lf 3195259)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 16980549813) (lf 136353804124246)) (node (lf 3691405331) (lf 68725987057741) (lf 9408965512754617893054) (lf 3691405331))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 9003074085041038983332) (lf 3342661)) (node (lf 55528894275589) (lf 14631420108) (lf 1648378493358686254) (lf 139647641436176)) (node (lf 3020201997) (lf 981902380739747986) (lf 1153058410315284712) (lf 139654889193596)) (node (lf 103916265447589) (lf 1135030266232471756) (lf 3252619) (lf 103916265447589)))) (node (node (node (lf 2483200005) (lf 855785096552530086) (lf 140202699612375) (lf 3162395)) (node (lf 14295408787) (lf 4161241136) (lf 1908841) (lf 3293533)) (node (lf 56627600613383) (lf 7449747535) (lf 1007699) (lf 139649252048936)) (node (lf 7449600047) (lf 47834259308566) (lf 2072701) (lf 7449600047))) (node (node (lf 4765048839) (lf 1116994424628740264) (lf 1013431976714698912) (lf 3162407)) (node (lf 12349341844) (lf 125908377247941) (lf 1908965) (lf 3244397)) (node (lf 1035927981531652230) (lf 53331750395921) (lf 2056403) (lf 138550679928886)) (node (lf 3288702993) (lf 16846135515) (lf 69827243663455) (lf 3288702993))) (node (node (lf 1122437) (lf 4094124085) (lf 57731139018789) (lf 3277117)) (node (lf 6509830161) (lf 127557309087940) (lf 15906676909) (lf 3342715)) (node (lf 385069) (lf 1728595) (lf 17114800375) (lf 126458870415456)) (node (lf 12550840499) (lf 12839492372788973043788) (lf 17249067257) (lf 12550840499))) (node (node (lf 1204243) (lf 8523341879) (lf 61029808365639) (lf 3260743)) (node (lf 95119098552453) (lf 7315529805) (lf 16040911023) (lf 1736788)) (node (lf 12685025453) (lf 50583239802900) (lf 1153058410315186360) (lf 12685025453)) (node (lf 6936804533563976614036) (lf 53332690001999) (lf 3326211) (lf 6936804533563976614036)))) (node (node (node (lf 10000343173) (lf 1107989974287311014) (lf 14967038159) (lf 3326235)) (node (lf 14295670933) (lf 4026925088) (lf 66527500738601) (lf 3277151)) (node (lf 10847144907794660253702) (lf 7449862223) (lf 679987) (lf 123157382692916)) (node (lf 16040468655) (lf 135254830145746) (lf 68727664902236) (lf 16040468655))) (node (node (lf 13356032135) (lf 4228341811) (lf 1153045214430625952) (lf 3309863)) (node (lf 155035032051730) (lf 56630687948871) (lf 15638241449) (lf 3211631)) (node (lf 468400752277372964) (lf 14027448465) (lf 1728691) (lf 125358553464916)) (node (lf 11879686313) (lf 14698569883) (lf 69827176546366) (lf 11879686313))) (node (node (lf 112161729912964) (lf 8389107765) (lf 468429893160960036) (lf 3277119)) (node (lf 15100813457) (lf 127557309087880) (lf 139104127590605) (lf 100065222246416)) (node (lf 1433773) (lf 6107619411) (lf 17114783975) (lf 126459138850916)) (node (lf 1482805) (lf 123709890928845) (lf 17249050849) (lf 1482805))) (node (node (lf 3422740499) (lf 11732696719070832541742) (lf 495453140528414790) (lf 3195211)) (node (lf 125905424130181) (lf 7315628109) (lf 1144045712428351662) (lf 1884262)) (node (lf 11611185293) (lf 121510330671253) (lf 8389615707) (lf 11611185293)) (node (lf 9002857884217955877012) (lf 69825364418639) (lf 3227913) (lf 9002857884217955877012))))) (node (node (node (node (lf 141838207991812) (lf 30239992635415) (lf 15101321435) (lf 3277077)) (node (lf 945853788618653843) (lf 140200551833775) (lf 131407143297191) (lf 3178833)) (node (lf 1026919682631049348) (lf 14832738501) (lf 1153052362330144976) (lf 100066832859176)) (node (lf 3288719399) (lf 1098995421161226388) (lf 13946306041455445753914) (lf 3288719399))) (node (node (lf 13221666949) (lf 12416639145) (lf 53332689952801) (lf 3293473)) (node (lf 1252030384766599174) (lf 1459221259950268420) (lf 16712016103) (lf 3195235)) (node (lf 100616656707719) (lf 16040714439) (lf 2007251) (lf 139650057355316)) (node (lf 16040583343) (lf 6376104027) (lf 9445872513900345131228) (lf 16040583343))) (node (node (lf 9731907719) (lf 12685107355) (lf 15436906723) (lf 3260715)) (node (lf 104464343318670) (lf 15503843527) (lf 1941613) (lf 3342703)) (node (lf 97318121808009) (lf 1712333) (lf 16712114357) (lf 123159664394326)) (node (lf 3959857203) (lf 68725718605909) (lf 9445881521099733975230) (lf 3959857203))) (node (node (lf 26940249612297) (lf 139100905971885) (lf 8707908163813707907236) (lf 3227973)) (node (lf 55528894308389) (lf 181425459019852) (lf 69826438291535) (lf 126453501706256)) (node (lf 4094042157) (lf 14698602707) (lf 16577650871) (lf 138553901154406)) (node (lf 32988906012692) (lf 1135030266232520916) (lf 3195139) (lf 32988906012692)))) (node (node (node (lf 1409359877) (lf 30239925518358) (lf 140202833862863) (lf 3277079)) (node (lf 1243022085866012676) (lf 4228358177) (lf 9076843046387410583718) (lf 3178845)) (node (lf 56628003282983) (lf 1695823) (lf 1153052362061512880) (lf 126455112319016)) (node (lf 3154436111) (lf 52232641372183) (lf 17114816731) (lf 3154436111))) (node (node (lf 4764803079) (lf 136901614280873) (lf 53332488618016) (lf 3260709)) (node (lf 12416458889) (lf 15369674949) (lf 136904835915945) (lf 3211625)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 2023635) (lf 125356540198966)) (node (lf 26941189333009) (lf 8255168603) (lf 9335178535360133824700) (lf 26941189333009))) (node (node (lf 9731907717) (lf 16845856923) (lf 59930162520101) (lf 3277107)) (node (lf 122058542678158) (lf 127008023109831) (lf 1639378441399271468) (lf 3219847)) (node (lf 8560118005452542083208) (lf 1843409) (lf 16443547861) (lf 138552827412566)) (node (lf 3959840787) (lf 68725718556749) (lf 141304359002361) (lf 3959840787))) (node (node (lf 7674638256168252850316) (lf 4228341815) (lf 1892455) (lf 3162439)) (node (lf 10773348923201055662084) (lf 1679437) (lf 1648386740299874350) (lf 1376296)) (node (lf 7315234853) (lf 1744981) (lf 9445854497302812360888) (lf 7315234853)) (node (lf 103916265447573) (lf 1826911) (lf 3260675) (lf 103916265447573)))) (node (node (node (lf 4630683653) (lf 9076653869361651925158) (lf 14967070935) (lf 3195163)) (node (lf 117110136283283) (lf 4161241120) (lf 66527500755045) (lf 3342685)) (node (lf 56628540203047) (lf 6375989319) (lf 1007667) (lf 100067638165556)) (node (lf 4058562945784431820814) (lf 51682885550102) (lf 68727732019293) (lf 4058562945784431820814))) (node (node (lf 11208302727) (lf 4228358203) (lf 1153045214564941984) (lf 3211559)) (node (lf 12349243528) (lf 125908377182341) (lf 15638241449) (lf 3260781)) (node (lf 1384489) (lf 1513254010252525584) (lf 2056371) (lf 139650191573046)) (node (lf 3288670225) (lf 14832853147) (lf 69827243663423) (lf 3288670225))) (node (node (lf 11342585993) (lf 8389107771) (lf 59930162274341) (lf 3309885)) (node (lf 158336117121040) (lf 114362498449544) (lf 16980484301) (lf 1179664)) (node (lf 483373) (lf 5839167571) (lf 16712130791) (lf 136354475212896)) (node (lf 12148170899) (lf 123709890978005) (lf 17249067233) (lf 12148170899))) (node (node (lf 1543675923) (lf 8523341871) (lf 61029808365607) (lf 3293511)) (node (lf 125905692598437) (lf 6241755205) (lf 17114718415) (lf 1753174)) (node (lf 11879686285) (lf 46734747664404) (lf 1153058410180968632) (lf 11879686285)) (node (lf 9002857885867424759972) (lf 69825498701911) (lf 3350935) (lf 9002857885867424759972)))) (node (node (node (lf 11074084997) (lf 1107989974220161190) (lf 17114587351) (lf 3178785)) (node (lf 117110136283269) (lf 1613893) (lf 13282196222757368004648) (lf 3293535)) (node (lf 10847144912193109417990) (lf 6375989263) (lf 67076786634802) (lf 125356405981236)) (node (lf 12819226791) (lf 135254360342726) (lf 68727664902204) (lf 12819226791))) (node (node (lf 891803995215036551) (lf 4228341787) (lf 1859683) (lf 3326247)) (node (lf 155037179535378) (lf 56630687883271) (lf 2040041) (lf 3244399)) (node (lf 468396903785332744) (lf 15101206735) (lf 9224480056518695862450) (lf 126458065109076)) (node (lf 11879686289) (lf 9224371956933029675162) (lf 69827176415294) (lf 11879686289))) (node (node (lf 9731956871) (lf 8389107757) (lf 486444291670442020) (lf 3326271)) (node (lf 1351717) (lf 127557309071496) (lf 139104127590573) (lf 116557896908816)) (node (lf 1532079) (lf 5839151123) (lf 17114783959) (lf 136354743648356)) (node (lf 33538661834773) (lf 139103322218709) (lf 17249018081) (lf 33538661834773))) (node (node (lf 5570224147) (lf 12819325111) (lf 495453140528414758) (lf 3244363)) (node (lf 125906229502117) (lf 6241755149) (lf 17248936113) (lf 2031736)) (node (lf 15906218149) (lf 134704470204565) (lf 8389615675) (lf 15906218149)) (node (lf 9002857885867424645268) (lf 12913288357932669026382) (lf 3293449) (lf 9002857885867424645268))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe15e83f50721 0x85610a85310439 0x7d60fa852903fd 0x16fa0ffc1d30431) (w 0xd5c1c9421d8af6 0x167428a83728ee3 0x1dd628a85be8ee7 0x16b23bbc4b105b1)) (q (w 0x11b22d6c5b10a46 0x82a233c4670a4a 0x3bc0ad827b0216 0x17942f686290c8a) (w 0x11b600385e30bd6 0x122a0d4c1a900c9 0x170a2d8c5310a76 0x8323bcc52f0a6a))) (q (q (w 0x1df62df877b8a2e 0xe0a3bfc51d0725 0x8321c1c38b0a4e 0x16242d3438b838a) (w 0xd5c1ba47818a96 0x1e162af839c8f07 0xe6e1cd852f0741 0xe1a1d0c409058a)) (q (w 0x18ea04fc09f0562 0x134438f463b8d86 0x134439e47878e4a 0x36c05c47898e86) (w 0x1e36220847c8f17 0x15d23c7c09d0709 0x19f22bbc5770a42 0x1b0c35b47918d9e)))) (q (q (q (w 0x1e4e2a2856c8d6f 0x1c4611682310e21 0x174c2c482670b55 0x1e5e14581608f2b) (w 0x15da3ccc2890429 0xa2410c479b898a 0x1344231479d8ac2 0x1e8625e84628f3f)) (q (w 0xe723d1c2c9073d 0x14542dd47a5881a 0x1ea615483808f4f 0x1c4438282330e45) (w 0x1eae2c485a88e23 0xe6a3c7c5530f1d 0x9d42df47ad8596 0x1ec624b87528f5f))) (q (q (w 0x29a30bc6cf0c2d 0x12fc2bb47b38c1a 0x1ede11986ee8f6b 0x27437a47b98dfe) (w 0x14c40fc47bb8de2 0x1efe30680a88f7b 0x63e0c9818f0415 0x10f20c9c2a90705)) (q (w 0x7140f447c1869e 0x151c2a087248f87 0x1f1e20f839a8f8b 0x18423e4c4d10b59) (w 0x1a8434145f38be6 0x18460ad82e70c92 0x7e23e5c4f902c1 0x15ca3e6c09703ae))))) (q (q (q (q (w 0xb2c00647cf898a 0x56c2fb864a8fa3 0x15cc293839e8c97 0xe123e9c5590596) (w 0x158410c47d586c2 0x1f6609382148faf 0x117201fc127007d 0x16340b047db8a36)) (q (w 0x1f7e20f87848fbb 0x1c5a3f0c54b0709 0x1c1a3f1c705044e 0x1f8e3f1822d0446) (w 0x1f9637782270de5 0xc0616d830105b9 0x582309c5f70c25 0x135c2d647e782e6))) (q (q (w 0x1fae165839e8fd3 0x8523f6c1db0019 0xa040b047ef8242 0x1fc626385ac8503) (w 0x1eb23f9c35706ed 0x10341cd47ad8806 0x1fde2c085be8feb 0x86a3fcc1bd02a1)) (q (w 0x14741bb47fb8ac2 0x1926324815a8ffb 0x1ffe06d84130875 0x2006258812b02a1) (w 0x159416687ed0435 0xc1c17647ed8252 0x10ec21e83250766 0x20163ba83929007)))) (q (q (q (w 0x79a403c5670435 0xed429f4809838a 0x202e04a800c876b 0x164059480d8136) (w 0x20462bd85a0901f 0x1c5a409c2310e31 0x82a40ac22b0462 0xd1c16f481784ea)) (q (w 0x168240dc2a91033 0x9b4105481d8a2e 0xb9c3c886bc903f 0x1eba411c4ed1043) (w 0x20961fb88170a2e 0x17aa413c5890b85 0x1c32288298d92 0x99413381609057))) (q (q (w 0x1c414867e905b 0x6409f482985ce 0x179c2f487b2905f 0x7140f245e9800e) (w 0x20ce364867e9063 0xe4241ac51308b5 0x1374231483787ee 0x20e628d820a89bb)) (q (w 0x117241dc1c50415 0x17dc2fa483d81ce 0x17de0eb80868beb 0x3ec232850302a5) (w 0x146422c4503845e 0x5ec0b0483f86e6 0x7fc0fd81f904fe 0x76429f484183a6)))))) (q (q (q (q (q (w 0xdcc14f84629087 0x211e073813c908b 0x1672424c1d902c1 0x9d441d484b8af6) (w 0x16742638506909b 0x9740f3484f8af6 0x214e164871a90a3 0x142419084db05d9)) (q (w 0x5e428348558a1e 0x141c27188578a1e 0x6640a2813090b3 0x216e2c88160828b) (w 0x10ba42ec4170739 0x9742d0485f8662 0x1a431c57b10c3 0x21822f5c5ed0bd6))) (q (q (w 0xc1427145ed8796 0x20da271c5090a1e 0x192c363486186ae 0x219e17c859c90cb) (w 0xdea434c8490431 0x74c0fb486b8112 0x21be092816090db 0x79a415c82b02b5)) (q (w 0x19140ad48718a2e 0x21ce28b859c8c8b 0xb9a43ac51308b1 0x14542d0467f8cfe) (w 0x1db243cc37310ef 0x7e243dc5d50bb2 0x137c232487d82f6 0x21fe28b85be89bf)))) (q (q (q (w 0x178c0034881902e 0x175439345e38bca 0x1732441c8250bcb 0x1d42442c58f0832) (w 0xfbc2154887902e 0x222e2c485c49113 0x2192446c3570729 0x16fc0ca84ed04e2)) (q (w 0xadc234488f8b76 0x22461fb842a856f 0x862449c25d0b3d 0x21322b5c5290ad6) (w 0x20740f348958212 0x22660e181e6912f 0x86230ac6cb0c29 0xa0c2e6489b8386))) (q (q (w 0x1c9c4128852913b 0x205411887250b9e 0x12142ab85730212 0x12142ab856d0f8a) (w 0x15142b945cf8f8a 0x1d3c430887a90a7 0x15dc2a08743113f 0x214c15d82c90ae6)) (q (w 0x22862ab84850456 0x15b2451c05700e1 0x12142ab88a58bb2 0x21ec44a8734914f) (w 0x15b445088a70b9e 0x15da2e7c4850aae 0x67c098887b8466 0x1d3c430876d0b8a))))) (q (q (q (q (w 0x121401e82bb0aae 0x1d0c4508523090e 0xb242e785410a8a 0x16406c80b8912b) (w 0x2254164889e9143 0x173c2a085450e86 0xf2c2d045cf8576 0x17b62f686f4912b)) (q (w 0x15ec381489f8a8a 0x15ca44fc5cf113e 0x12142ab88a78456 0x71444348a9913e) (w 0xda406248878e56 0x344443839d06ce 0x4c40af81a1033e 0xf408485730466))) (q (q (w 0x155c1f783f71152 0x1bca068c89f090a 0x22a42bd815f8f5e 0x214a068c5cf01a2) (w 0xd841ce48878466 0x93c126853e913f 0x3460688702849b 0x100417387910d31)) (q (w 0x10062c8889c849f 0x2ea2c8c1a100c9 0x6dc14e40bb80b6 0x3462ea80d08f23) (w 0x15ca44ec5270fbd 0x1c6a454c2310a8e 0x42440a82311106 0x1792441c2c901a2)))) (q (q (q (w 0x214c38c82bb10c2 0x1c6c2ab84851106 0x9aa068c0d10592 0x704451426b82f6) (w 0x155c45480d08e33 0x8cc2ba40d1890a 0x121401e85570262 0x8ac2ba471b81a2)) (q (w 0x15d606884850aae 0xfdc441c57b0f5d 0x15b42a184e29147 0x1c6c0ae81990b2a) (w 0x155c2e780d10aea 0x138a068c487090a 0x15042a1813102ba 0x15b41158233028a))) (q (q (w 0x10e20a2c03d0aee 0x15ba2bac3c101a6 0x5122e7c547044a 0x51624384850aae) (w 0x1d6a242c40d0869 0x3460a280d10bbe 0x10d238dc29f0705 0x175406848ab8642)) (q (w 0x34c14b40d1828a 0x22b628d845a828b 0xc1428448af83d2 0x13ec0b048b18a1e) (w 0xd9c20183989167 0x19963678664916b 0x184245bc03d0435 0x120245cc4e709d2))))))) (q (q (q (q (q (q (w 0x111424548bb8a32 0x22fe2568572917b 0xf84460c3450879 0x231626385a89187) (w 0x10ea463c33f0875 0xaec24948c9881a 0x7405a48cb89ca 0x150c2b948cd8172)) (q (w 0x23462538576919f 0x91413548d38bbe 0xe52135c1fb03f2 0xa7c22e48bb9176) (w 0x235e26885a891ab 0x7da3f3c19b0fcd 0x7ea46cc5250a76 0x1a46dc5250a76))) (q (q (w 0x102c1cd45f58bea 0x12842b1848e91bb 0x4bc10d48df888a 0xa06143828091c3) (w 0x238e2a8810103f5 0x74c0ff819f0435 0x14ac2c6816111cb 0x23a6220847e91cf)) (q (w 0x7ea475c56503fd 0x102c3c2487d90fa 0x23b614081fe8f0b 0x2102477c4410901) (w 0x1584476484191ca 0xd3c25482dc91db 0x23ce1ef838491e3 0x23d626982ab08c5)))) (q (q (q (w 0x16f247bc4450911 0xb3447848f98af6 0x171c27c885a91f7 0x20cc33348fd8b96) (w 0x1e72419c2a705ce 0x1e5c47e48ff83a6 0x24062ae84f10802 0x240e2d3853308d5)) (q (w 0x216c0b082830b8d 0x172429585ca920b 0x6a619681a88b93 0x1e4a2c8c0390b21) (w 0x156c2e745cb8ab2 0x241e2ac88528b9f 0x1ed247fc22311fd 0x15343ca49098bbe))) (q (q (w 0x200602688008f2b 0xada26fc54909bd 0x156c2b542b78a9e 0x240e2a489028ad7) (w 0x1a281c5470a05 0x179c00345f18be2 0x1e2f780068bcf 0x56a2f7c64102b5)) (q (w 0x191c0ad46418c86 0x190e32681d082b7 0x742323c64f03a1 0x19ec17341d18ca2) (w 0x193e33e82e68c9b 0xb9a328c68105cd 0x1a14173467b8d06 0x19f6354844285cf))))) (q (q (q (q (w 0x110a340c6ad0885 0x1aac22146838d4e 0x110e35284428d0b 0x161a352c6d10b0d) (w 0x1b342c346a78daa 0x161e36985868d53 0x18d232cc6cb0cb1 0x1b2c33746358d96)) (q (w 0x17be36585ee8cdf 0x110a326c6cb0c99 0x1b3c31544438d96 0x194e36786528c57) (w 0x179a355c6cf0d65 0x1b3c32045e78d9e 0x193e367864e8c83 0x1aa2341c6cf0d05))) (q (q (w 0x1b242fe46a98d9e 0x181636486048bfb 0x18e2316c6c90c59 0x1b2433346398d92) (w 0x19ce36486728ccf 0x19f2321c6c90c85 0x1b0c317467d8d92 0x1ab636186c08c5f)) (q (w 0x19d2334c6c30cd1 0x1b0c34446758d86 0x1e36180068d13 0x19420adc6c302b5) (w 0x1a842ff46518d86 0x182635086088bff 0x189a30dc6a10c35 0x1a8433546278d42)))) (q (q (q (w 0x19de35086768cd7 0x1a52345c6a10d15 0x1a8434f46958d42 0x17c635085f08d3f) (w 0x197a33dc6a10cf5 0x1984319465f8cc2 0x1876330861c8c67 0x180231fc6610c7d)) (q (w 0x198430546018cc2 0x12ee25d85028c17 0x11aa281c0e7115d 0x1182330c5a5098e) (w 0x1f6c0f246a181ce 0x12c47d46b381ce 0x1b0e12e87008d83 0x1b260e481c71055))) (q (q (w 0x1b2e25a82af05bd 0x7ec43e801f0209 0xd3c15982de8d9b 0x159424746cf896a) (w 0x9a2369c1290da3 0x169c288858d037a 0x12dc2a484d10b5a 0x101420782ec8dab)) (q (w 0x22be0c185aa8fb7 0x20040a78173020d 0x1f5a095c12b0962 0x130c16e48fb8502) (w 0x13c4284490b869e 0x1bc2487c4ab121b 0xcfc219491184ba 0xd940064913881e)))))) (q (q (q (q (q (w 0x160c3d749158f1e 0x9601281f6922f 0x24661ad83591051 0x1f7248dc7fd03cd) (w 0x5e62d685ab02f2 0x1f7608781151055 0x11fa48ec5890b8d 0xfcc3fb491f8226)) (q (w 0x1ee03d80be8fef 0x832490c11311d1 0xf0c1b94923839a 0xf0c1f9842a924b) (w 0x24a620f891c924f 0x1fc2495c55f1239 0x113428f492d8782 0x24c62c685aa925f))) (q (q (w 0x1956131815b0ca9 0x1202499c3ef0b7d 0xc2c2d549358226 0x24e61f187a8926f) (w 0x24ee20e841705d9 0x83a49ec5170415 0xf041ba493f8222 0x250e0e5851e9283)) (q (w 0x16824a2c41d0735 0x157c2e649478afe 0x27e2a9809e9293 0x252e0c4818b0b79) (w 0x25360c4818b0b81 0x253e32686b1099d 0x24f44a5495182d2 0x118249ec189030e)))) (q (q (q (w 0x19343434953802e 0xb241cc4687866e 0x5a426749558ac6 0xa942fa866c92af) (w 0x174441342a5802e 0x256e144891c92b3 0x19124aec5d11255 0x12024afc23d0c86)) (q (w 0x61c10849618a36 0x110428f49638312 0x259e0b385a492cb 0x20fe26482a1107d) (w 0x251a4b4c68b066d 0xcc240496b84ae 0x62c0c388e892db 0x25c6220845a92df))) (q (q (w 0xdd41bd82a11231 0xc5c18e847c92e7 0x25b6018896c92eb 0xa242af841f0b8d) (w 0x107c3b649778b12 0x25ee278850e92f3 0x254a4bec44108b1 0xb8c19b495381d2)) (q (w 0xbf4230497f85ca 0x192c35d498185ee 0x160c2df498392ae 0x11624c3c271130b) (w 0xb24244498985fa 0x25b24c5c4f10952 0x1744494498d8882 0xc542dd49298abe))))) (q (q (q (q (w 0x147a4c7c3f9085a 0x167a227c597089e 0x107c39b487590ea 0x264e014800c9323) (w 0x259a4cac015027d 0x13c42e6496782d2 0x26661b087a2932f 0x16aa4cdc4a905b1)) (q (w 0x15344cec5890ba2 0x268613685be933f 0x268e15d83ef0735 0x16fa4d2c1bf0a19) (w 0x160c2de49a787f2 0xe1c18383e89353 0x26ae27b882687d3 0x153413384d90f55))) (q (q (w 0x269627289a4935b 0x26be17882f50ee5 0x122a4d8c6c709d9 0x19224d9c4a909e2) (w 0xa6a4dac1ad0362 0x4b424549b784ee 0x17444d649b989ea 0x26f613e82969377)) (q (w 0x9f24dfc57d0b41 0x14e424449c18cba 0x12a416484f10746 0x271629985cc9387) (w 0x1faa4e1c5631385 0x157c1cf49c78ace 0x171a4e4c2cb06c2 0x16242e889ad0502)))) (q (q (q (w 0x27364c386109397 0x13b24e7c35906e5 0xc6424049d18d8a 0x44c22084991242) (w 0x12a427888b093a7 0x25561b089549163 0xb724eac2bb0735 0xd1c17649d78592)) (q (w 0x16342d449d98676 0x209c0d3890493b7 0x16a2495c9ad1256 0x26b60b0882d09b2) (w 0x19ea4eec28b11f9 0x24924efc3f907e6 0x17542e5492586b2 0x278627285c08b97))) (q (q (w 0x10ba4f1c3cb0855 0xaec1d14335866a 0xe8c29c848e93cb 0x27a61e5873493cf) (w 0x27a4f5c2c505d9 0x15f42ce49ed86c2 0x27c6164839a93df 0x27ce18082b905b5)) (q (w 0xb723bec2750ef9 0xb52023c04706a2 0xe1a4fac2dd0042 0x12fc2b94097812e) (w 0x9601281f893ef 0xb5a4fcc1130279 0x14602882ad0692 0x15b2462c2531189)))))))) (q (q (q (q (q (q (q (w 0xda400649fb897e 0x27fe2bd85ba93fb 0x216c0b082830b89 0x2162500c1bf0376) (w 0xf8c3c04a0389ee 0xa2c2e24a0589ae 0x28042874a0789f2 0x15542ea856c9403)) (q (w 0xdf61be81fc9413 0xdca505c25f0539 0x25d42164a0d88a6 0x283e01a82c092eb) (w 0x1334153866b0d71 0xdd40b880171423 0x285622989ce9427 0x1dce26482a10ee5))) (q (q (w 0x285e13981170415 0x25d418a831108f9 0x28660da829c92eb 0xe6250dc4c70b49) (w 0x157c4c54a1d882a 0x1734272847e9317 0x287e2d085790a26 0x16cc24480d10915)) (q (w 0xbac1f340d18aaa 0x1ac426642eb87da 0x1721f6c5ef07cf 0x6e03780710036) (w 0x192463c411118d 0x19606580c9034a 0x172065c32905a5 0x1c40bb8023061a)))) (q (q (q (w 0x1584445402380d6 0x1ae2ee85a680bb 0x169a0bbc3ef0721 0x15944704a2189a2) (w 0x86c01b80b691c3 0x15042ec85709447 0x289e025800c944b 0x11a2514c4b9119d)) (q (w 0x198c1534a2b91b6 0x6a42e64a2d8bc6 0x28be43e81048353 0x6a2518c3190585) (w 0x154c0fc41a98a6e 0x135407f84649467 0x28de2228464946b 0xe0251cc361073d))) (q (q (w 0xabc1c04a3b86c2 0x28fe1a78510947b 0x29061e283f10855 0x290e12f89670539) (w 0xdd2522c34f0875 0x83a1d6c3a7075a 0x177c2194a478226 0x292e06d84369493)) (q (w 0x10e2526c4f90b91 0x15744cb4a4f86a6 0x29461638488932f 0x294e2ae84f10b85) (w 0x1f7a52ac23b1285 0x71428f4a5786c2 0x22ae20488aa94b3 0x2cc05a805b0469))))) (q (q (q (q (w 0x13dc20785c894b7 0x1ffe2eb87fe94bb 0xe7a52fc2af070d 0x5fc0814a618ac6) (w 0x299602d80b694c7 0x17223d1c5630f45 0x10d2533c4f70842 0x8cc3e74a69869e)) (q (w 0x29b62c48a0694d7 0x231a537c2750529 0x3644074a7181b6 0x29ce25f8a08901f) (w 0x2c2499c9330739 0x15b202bc0d900ae 0x23ca53ac4ad0aae 0xc1c1c348f38a82))) (q (q (w 0xfa41c24307870a 0x29de0db829a87d3 0x16f253cc5df0aed 0x156444f4a7b84ea) (w 0x15042ac88a494fb 0xc8c1b382ec914b 0xb74180839f0736 0x15642ef856c94ff)) (q (w 0x2a0e26884649503 0x2a160e282750419 0x79a412c1131049 0x153c52f4a878112) (w 0x24e62a5893894bf 0xcec16f4a8986c2 0xb2c1804a8b8572 0x2a3e16682da951b)))) (q (q (q (w 0xb5a510c5491441 0x141a548c3450556 0xabc1c14a93833a 0x1eb41764a95813a) (w 0x13444ed47ad8742 0x2a5e0cd850c93b7 0x1eb2367c0550d9d 0x2a4602582cb1522)) (q (w 0x10d254cc36514bd 0x152446b4a9b8822 0x2a761b3839c91af 0x169254fc4af0ae5) (w 0xda43d14aa184ba 0x2a9602d86cc9547 0x29b2553c33b0a1d 0x17444954a6d8ba2))) (q (q (w 0x97404488089257 0x2aae06f84669553 0x2172556c3cb06e5 0x8ac467485d86ce) (w 0x2abe29c8462919f 0x118a558c1db0435 0x149c29c846914c6 0x2ace1a782de94c7)) (q (w 0x2a6255ac129029d 0x12c05c4a99812a 0x2ae6144821e956f 0x87a55dc0d50539) (w 0x17442d34abd8ace 0x2afe2a4858909a2 0x2b062a085d90add 0x86a561c05b0f15)))))) (q (q (q (q (q (w 0x154c0fd4ac58252 0x36c05a4ac7813a 0x8401380b69593 0x156c11588528043) (w 0x2b362b3889e9597 0x28962ad822b1449 0x233e2ad84b9119d 0x2e2567c3c10b5d)) (q (w 0x2a9405b4ad180b6 0x26ae20789aa954b 0x47a569c2410529 0x158455c4ad58c72) (w 0x2b5e11081f89573 0xb544fa83090571 0xba419f8a028573 0x2640064a038bae))) (q (q (w 0xb444fe4ad98126 0x27f62b1839b073a 0x83c13780771055 0x7da56dc20b142e) (w 0x54256ec0fb03aa 0x85a56fc1250372 0x155c56042178aca 0x2b862ae84889583)) (q (w 0x2b8e17e83a705cd 0x210a4ccc5631331 0x157424848438aca 0x9ec3084ae589e2) (w 0xa40814ae784f2 0x22c04685f48053 0x2bae1e5887895d3 0xbb2062c2490189)))) (q (q (q (w 0xd1619c8249868a 0x58202ec28100b9 0x16ac2d38183048a 0x1b2636481e695db) (w 0x28762af83671439 0x17a2577c0590161 0x7ac0e281c90032 0x1ea2578c37103ce)) (q (w 0x5bc1f647a987ba 0x16842cf82fd089e 0x2bd60b785a495e7 0xe5257bc26103ca) (w 0x2be6052820f006a 0x201257dc3110585 0x2c2402c27507ee 0x19ec2c34afd81b2))) (q (q (w 0x1ece32787b295ff 0x22f2580c05b02a5 0xb2446f48bd825a 0x2c0e567837291bf) (w 0x1ed2582c4451315 0x8c42bb4b078bb6 0x2c2e07f84de9613 0x222a586c4bf1611)) (q (w 0x10a587c4f10aba 0x17542b74b118c02 0x2c5629a83a29627 0x14c45634b178b9a) (w 0xfdc2dd4b1990a6 0xf2c3c14b1b8af6 0x2c7e266859e963b 0x2a9a590c0490161))))) (q (q (q (q (w 0x13c40684aa789ee 0x2c961e583749647 0xb0a3f8c2530fe1 0x156c5354b278ce2) (w 0x1c6e044871a9653 0x20da595c05b0165 0x2cb64c783110a2a 0x10b245ec5651179)) (q (w 0x14940684b2f8662 0x175425384f10ade 0x2c8e2538b2281a3 0x1442496c2531259) (w 0x1f82598c4d70696 0xd4c21d47e186c2 0x89c532443b81ba 0x1f562a287d49667))) (q (q (w 0x342587c5d1161d 0x175c48940d18aba 0x23be24b88ee9227 0x263259ac49711d1) (w 0x155c45f498d892e 0x2cde2a78a3c917f 0x2b7a4edc54913b5 0x12b45604adf8956)) (q (w 0x2b762a88adc9583 0x2c8258cc2311631 0x125c4b84b21844e 0x1dce1e787729673) (w 0x272a095c0090255 0x15344d649cb8ac2 0x248624c8920935b 0x1236246852d0921)))) (q (q (q (w 0x20fa026c04d0255 0xf3c4d7412b879e 0x20fe2af892a8923 0x24ae16d802713e5) (w 0x26be24d849d0eb9 0x2cee37284970dcd 0xb9a59ec0e70f85 0x20f259fc3c30792)) (q (w 0x25b4415483d8882 0x7940c4823700ee 0x20ec107813d03d2 0x7925a0c113038a) (w 0x7145a0813d02ce 0x3c0f44b418226 0x7a25a0c1c51682 0x175c5274b4381da))) (q (q (w 0x156c114856e949f 0x256e2b0895a968b 0x2d1e11b82390415 0x62441cc83908fd) (w 0x99c2d64b498316 0x102c21d4b4b89b2 0x1cd447f876c8877 0x49c0a74b4d8e4a)) (q (w 0x127438a4b4f8092 0x2c00480a096a3 0x193c34c83fe8017 0xb9c1e3837296a7) (w 0x2d5e2fa8a2d16ab 0x2d6605181cd041d 0x219e1e7886706e5 0x2d6e2f18603011d))))))) (q (q (q (q (q (q (w 0x3c25aec22d0175 0x18a40784b5f82ca 0x2d8e04980b496c3 0x2742a98a2f158d) (w 0x11640b784ce945f 0x2d6a5b2c51908ba 0xe8a5b3c0a3014a 0x10e21d1c55f0816)) (q (w 0x2b5a207c339081e 0x97c2d04ad783a6 0x82c01880a896d3 0xf41cd4b6b841a) (w 0x158c16488b496db 0x16041fd85ba916b 0x2dc63bd85bc96df 0x10d25b9c6790585))) (q (q (w 0xd0417649419282 0x174c4ad4341869a 0x10b4179842a869b 0x124093815096eb) (w 0x2de62ec874296ef 0x2dee2f8863d0239 0x2df639784970e61 0x1a4a5bfc2270e69)) (q (w 0x6d43084b818ca2 0x6d62168b750d0e 0x1b2580c4c51601 0x13640be850b065a) (w 0x5fc0b9850a9707 0x2e162f185f882ff 0x2e1e07785f10c61 0x2bfa5c4c3fd0b81)))) (q (q (q (w 0x25ce28f89730756 0x147c35283f70b81 0x15542ab87688d4b 0x135c1a3850695ff) (w 0xa7413789b49717 0x159c1ce4b8d852e 0x14425c8c369171f 0x39c0f44b9389a2)) (q (w 0x54400f814a972b 0x239611188e4972f 0xf46326868f07a1 0x7940f38015170d) (w 0x23e40c8883a9733 0xf3c1e38ae70c22 0x27025cdc26104b2 0x88443649c182b6))) (q (q (w 0x2e7e03b8b5a973b 0x2e861fa83f10cfd 0x21225d1c18b09d9 0x212610a88fb0242) (w 0x238e04c822311c5 0xe0a562c5651589 0x122a5d2c2b10136 0x19cc1614ba78942)) (q (w 0x44c41d4ba98cfe 0x2eb605288289757 0x15da514c5591451 0x44c0a04baf8972) (w 0x2ece2ae85c49763 0x118a5b9c5f516e5 0xe4a014c4650052 0x88c5174bb58146))))) (q (q (q (q (w 0x17a41ca4a2f83a6 0x2ee61138214976f 0x2da46ac8d50711 0x2345a14bbb8112) (w 0x2efe1c78210977b 0x2f060b5817108b5 0x2f0e12a825b0c95 0x17642bb4bc5967e)) (q (w 0x2f2602c82dc978f 0x25860898961102d 0x95c5e5c25f0c21 0x1efe2f387be979b) (w 0x175c2834bcf839a 0x2e165c2804297a3 0x22ee15f80a51175 0x2f4e2be83c70b39))) (q (q (w 0x44c4b089a31101 0x2f5604585e89347 0x9d44b08bbf1101 0xf41cf4bbf8226) (w 0x2f662bd859e97af 0x7925edc3c51171 0x37c0f54bdd81ce 0x2f861ab837297bf)) (q (w 0x2f8e06d88cd13f9 0x2f961fc84e70b75 0x50a5f3c47b027d 0x11725f4c0e30362) (w 0x23ba5f5c0e90546 0x147a5f6c115057e 0x4442f54bef8c86 0xe9c2ce4bf18c8a)))) (q (q (q (w 0x2fc1214bf38afa 0x30611f80c097eb 0x8fe08e86410c6d 0x2fde13b82710c91) (w 0x17aa4c6c98d1119 0x4f40a080a50022 0xd5c4334bf996b2 0x1e9629387a497f7)) (q (w 0x7925fec31905cd 0x11fa5ffcb9902ca 0x44c5ac4c018a26 0xcd61e683349807) (w 0x20ea602c26f0c89 0x65423f4c078272 0x107c4cb4c09831a 0x20ec09c81e49817))) (q (q (w 0x183a606c1c5052a 0x4fa607cb6b000e 0x2d0607384411682 0x32253bc0d514ed) (w 0x15242324c118076 0x9b4084883a9827 0x305e04685ea982b 0xb0c01780350281)) (q (w 0xe440198b9e9833 0x223260dc3570ee2 0x19cc0478c1900ee 0x3076173867f0c16) (w 0x307e00780e90285 0xe521a6c4130699 0x640a14c219752 0x309618b83949847)))))) (q (q (q (q (q (w 0xdca48ec5d31239 0xe9c4e74c27945a 0x30a633682e7054e 0xafc0a0802b1119) (w 0x2fdc5c44115822a 0x30ae15388330cd6 0x74411e82390529 0xa844c48372847b)) (q (w 0x23bc18c84ee9313 0x255c59c813911d2 0x30b64b786bb0d8e 0x2d5633682a716a9) (w 0x22e2617c4ef08fd 0x30c6474813d01c6 0xff41c8831913fd 0xafe15f898c9867))) (q (q (w 0x1946328869307a5 0x1c4194805f05a5 0x1574413405f85b2 0xb941e9407189e2) (w 0x30d657d8390931b 0x2c3a527c413149d 0x2e8c4d44c378512 0x30ee5fb83fd1873)) (q (w 0x1afe35f8c390c89 0x2e8c4c485130b79 0x193a61cc6c705ce 0x90c35e851b1312) (w 0x2fc4d4858309da 0x2fe61c861d0c96 0x2d4a4dfc3c7137d 0xf0c33f40bf817e)))) (q (q (q (w 0xe445ba842b0622 0x167a61cc357085a 0x2d644144c3d8996 0x61c08f48298226) (w 0x4fa61fc13f0286 0x1a3c1e94c41806a 0x2c7e2bf8b1e8d1f 0xf1c32686110d62)) (q (w 0x31162bf859e9887 0x3c40a08155023d 0x30fa623cc3f16be 0x310c3474c498c7e) (w 0x95c58f468f8c9a 0x8440888b72963f 0xe5418b8275177e 0x2d7c0a04c4b86ae))) (q (q (w 0xbdc5164c4d827e 0x31460098a2c989f 0x1c9a629c47b108d 0xd343934c558f3a) (w 0x315e38b87250e3a 0x31664ff83190c21 0x74262dc2bd0c21 0x2fec17341d18be2)) (q (w 0x31761fd83fd0af6 0x317e12d80eb03d5 0x16fc2e083ab17f9 0x31862f88bfd97ee) (w 0x27fc10e819518b1 0xb0c33b89d098b3 0x1f428f844113a3 0x2dbc3d782770bd2))))) (q (q (q (q (w 0xb941c880330b7e 0xa8c3b883570756 0x30f612f8c3c98c7 0x2334632cab70019) (w 0x4f2633c22301b6 0x26d408f8c6981c6 0x2ff64c3863d17fa 0x1cd4635c5dd0f81)) (q (w 0x23aa636cc6701b6 0x31b439687550446 0x9b413a85e900ea 0x194418c82bd1712) (w 0xe4401982f70782 0x31b6151877106ae 0x19cc03e89650585 0xc64173867f0bea))) (q (q (w 0x259601989ff0af6 0x1c94635c0db18d5 0x318c4b28c6d0e3a 0xe441ba82f70782) (w 0xd5c1bb82a30ee2 0x17d4616823c92cb 0x110428f807d0be2 0x98e1318294847b)) (q (w 0x47c0ac8155031a 0x30fc02181b7027a 0x194c31f860108a2 0x1f433886790a3e) (w 0xcc11e8b730586 0x194e17b8391047b 0x26d409e80e304c5 0x44c28f82050396)))) (q (q (q (w 0x17c45b986570882 0xe4401986530146 0xd5c17283ab078e 0x222a102c2a30ee2) (w 0x98e2ae84fb0516 0x13bc59c813911d1 0x23fc3ad465392a2 0xbdc32846578e5a)) (q (w 0xd5c1bb8375185b 0x23b611188ec98c7 0x31b6254834f05a9 0x1e54476c8ed0de5) (w 0x29a23cac3c10e06 0x1db4637c0db0826 0xdd41e08c6b18e3 0x20b2639c35712ca))) (q (q (w 0x15742e8899f140e 0x1d6c3ac87550b12 0xe4463182bd18e6 0xddc4b282050782) (w 0x1c82631c35706ea 0x31ce15d82bd18da 0xb9c2fa80a318ad 0xa7c631871d18e6)) (q (w 0x1dc41c8803305ee 0xddc4b282050546 0x23a2631c35706ea 0xa5413e810f032a) (w 0x147c2bf8599136a 0x19ec32f85f500fa 0xcc22082bd05ce 0x31ce63687688cbf))))))))) (q (q (q (q (q (q (q (q (w 0x31b437e4c75853e 0xbdc14f83570cbe 0x31d232fc2a30576 0x17d417382bd18de) (w 0xbdc1e0865f0146 0xd5c1c880330576 0x1be410282a30ee2 0xddc1ba896518c6)) (q (w 0x11d428f420586ae 0xb941d58b6f0586 0x19bc34883d30cbf 0xa9c03e86630cce) (w 0xe4401982f7145a 0x318e0518a2c92cb 0x25963b8835712c9 0x31d626884b50a21))) (q (q (w 0x174c63bc5891441 0x645f38ba898f3 0x27fc18c88330026 0x27842464be7878e) (w 0x47c32f8c5a93c3 0x190431b86450c86 0x2efc51885c08cbf 0x26d433b865f04ea)) (q (w 0x4fc0c389870362 0xc00980190286 0xe4401982f712ca 0xbdc5f3877106ae) (w 0x1dc41ab83910066 0x2d343ca8c568cbf 0xbdc0198a2d0146 0x28b40518c570cae)))) (q (q (q (w 0x1fea3cac03305ee 0x1c0c37987fb8446 0x1c9c63c871e92cb 0x70c4b24a318e4a) (w 0x1c724b2c3ab0a3e 0x31243404a319462 0x29a5f3c13f08f2 0x30fc31e8c498be6)) (q (w 0x2f9c4b287b3057a 0x4fc084803306ae 0x25966378c728f67 0x1d545f3c4a315c9) (w 0x25964b287530eb6 0x42451887b30226 0xc0098019027e 0xa7c1e087710f2a))) (q (q (w 0xd5c1c882bb05ee 0x3c409e47958cbe 0xa5413e8155031a 0x147c2bf8599136a) (w 0x19ac32c84430c66 0xaf403e86630cda 0xbdc4198a2d054e 0x95c34746598066)) (q (w 0x1902347c3c70c22 0x18dc355c6ab163e 0x6c434782bd187e 0x640a1813f030e) (w 0x19643d9c2f70026 0x19661e3803306ae 0x3144089882f1459 0x4fc0848964905f))))) (q (q (q (q (w 0x31444178a2d0032 0x197c3ca86590146 0xddc17b829f0782 0xe4401982bb06ea) (w 0x816102877106ae 0x19b431a8633188d 0x318232cc2a70cc6 0xa445c4465f8bea)) (q (w 0x18441888319085a 0x18423cac987035a 0x19124b2c2bd021e 0x2e2413b8ad595aa) (w 0x5044b28ba90632 0x2c7e4c38be90f2a 0x82432480e3027d 0xc645c4827b04f2))) (q (q (w 0x28c2fa85f1167e 0xd5c1c88033163e 0x1e5258fc3c30ee2 0x2aec02147958362) (w 0x2cfc4b286011782 0xf0c22082bd1862 0x18042ff8bfc9577 0x2e2406a82770086)) (q (w 0x2ea41888319085a 0xcc4c387951576 0xf0c3b883570722 0x31a43224abb963e) (w 0x19c13d82790412 0xc4418c842d1712 0x2e142fa85eb167e 0xcc58f8abb0146)))) (q (q (q (w 0xbdc3b883570722 0x1b1432940678546 0x194e0d6867b1752 0x23b638189bb11d9) (w 0x8ec5694abb969a 0x8f633d823d0b0e 0x82c289813908b5 0xa4414981cb0486)) (q (w 0x8ec28f4ad3936a 0x81c2288649052a 0x5040a1810b0412 0x2e145f484cf15a6) (w 0x186403d8c3901aa 0x17d42f585f10d76 0xbdc55d86198146 0x1dc41ab83910066))) (q (q (w 0x19c15183cb0786 0xd444cd87209577 0x194c36d876f00b2 0x1c82329c2bb036e) (w 0x1c5c11e876f186e 0x194c30c87270e4a 0xa7c15180671576 0xd5c1c8803305ee)) (q (w 0x19e1e583c30ee2 0x20cc3098003014d 0x8245c4423d967e 0x2ea400c8319027e) (w 0x28c4178c51145a 0xbdc11e46198066 0x2c44336423d8786 0x308a329c2a70cb2)))))) (q (q (q (q (q (w 0x35432986598026 0x8f43b78311085a 0xf0c30c80330f2a 0x1dc41ab839105ee) (w 0x194e47f87028c33 0x128c16c47958de6 0x1bb43b4805906a2 0x31dc37d499b8ec6)) (q (w 0x2f9c3b34abb8ba2 0x266c55d8ad38ec2 0x50c09f81b70212 0x20bc6288a2d0032) (w 0xa7c1e087950146 0xf2c01982bb05ee 0x128c3c384629337 0x15243b78721088a))) (q (q (w 0x20ba3c3c7250e3e 0x20cc5d4823d0006 0x19c30c899b0f0e 0xe4401982f7053e) (w 0xf2c1e1877106ae 0xd5c1ba8377040a 0x4be097848e80cf 0x14ac2bc89a10431)) (q (w 0x123e0078994840b 0x186600780150285 0x18640d888651745 0x220418c81911836) (w 0xe445df82750b82 0x1cd23c3c98706ae 0x31244da49958446 0xcc03b86191337)))) (q (q (q (w 0x1dc4c387870bd2 0xd5c1c8803300ce 0x74c3fd47878ee2 0x268638186f30ff7) (w 0x2c4639a87fb0ed9 0x5409f81091341 0x293a4d0cc1b001e 0x293e37c86d701b6)) (q (w 0x203c3764b1f8e06 0x2b962548ae497cf 0x18640db8a4f17cd 0x293e1e080891836) (w 0x17a2476c8ed1621 0x2ff61c88b118066 0x7aa0d7c1af0c89 0x21fa611c0e104b6))) (q (q (w 0x7a40f58143051a 0x2f52618c0130032 0x30c432f4bd5811a 0x197e1bb8c2305ee) (w 0x19144da825b14dd 0x1942618c5eb0be2 0x16fc2e085810632 0x311e33582a6986f)) (q (w 0x28b261bcc3717ee 0xcc05187c301ce 0xddc17b87710722 0x30c2624c35706ea) (w 0xcc4c3884d0216 0x2343b883570722 0xb52618c7870116 0x133a16ac34f096a))))) (q (q (q (q (w 0x39c28181eb02e2 0x1f0c0728c4898a3 0x1dc41ab8bfc9893 0x1a8449686b297fb) (w 0x384236492d86e6 0x7245fe446d838a 0xddc07382a303d2 0x39c2364c5b86ae)) (q (w 0xbdc61b839088db 0x30de1ab837506ee 0x30dc1e3825918b1 0x3845fe81c903ce) (w 0xbdc1c880e501ce 0x2ff61ab837506ee 0x197e0f481c90cbd 0x1dc41c8803317fa))) (q (q (w 0x2f525fec35706ea 0xe445fe8c378066 0x31225fec77106ae 0x2ff63c38bfd1862) (w 0x20ca618c639187d 0x8dc2df4c598ede 0xf0c5d442378b06 0xc646154c618792)) (q (w 0x3940708c5918c2 0xddc3b883910066 0xdd462d83c90786 0xcc1ba865f06ae) (w 0x2f543b883570722 0x1dc41ab83910066 0x170418c8b728cbf 0x312404682751756)))) (q (q (q (w 0xcc3c3865f0146 0x2ff43b883570722 0x13c42228ae08cbf 0xd343b147878942) (w 0x17a25fec72f0ea6 0x50a615c03301ca 0x71c58880131336 0x266e0198c2b03d2)) (q (w 0x1dc41ab839106ee 0x1524268846a9857 0x147c21f829f17fa 0x1d8221fc3570756) (w 0xa7c21f875905aa 0x97407380df0576 0x1a4c33482a6887f 0xa9a1e9c2f707a6))) (q (q (w 0xf4a333c6450cce 0x10fe073825d087e 0x20cc33182bd0885 0xf4c2cc851f054e) (w 0x10fc0f34c4985ee 0x30ac00181c903d2 0xd5c1c8837506ee 0x87a21fc65f00ce)) (q (w 0xf1c33f4c2b8ac2 0x6cc0d74c59879e 0x134425a8466835f 0x61c5c2813e8367) (w 0x6be2f58645035e 0x4f24c6c2e11319 0x10fa62dc7dd035e 0x1dc41ab8391186e))))))) (q (q (q (q (q (q (w 0x31be03b85e898d3 0x1dc41ab83910066 0x268440786da98e7 0x197c6398619036e) (w 0x10fe634843f0112 0x268609e810b0c89 0x313e1ba8c4f06ed 0x309a56dc11315b5)) (q (w 0x1a9a613c2e1131a 0x1f0a11dc3ab0476 0x313a1d5c08d01ca 0x31a61d58357167a) (w 0x96c12a89b51341 0x309a639c1c503ca 0x2b6a613c5f50d2e 0x309c5b981c501c2))) (q (q (w 0x2d1c0d74c7986ae 0x31e409e81e502ce 0x7146138b730226 0x39c6394c7986ae) (w 0x17ac2f88c7918f7 0x904139864498f3 0x1a140db851f052a 0x3845c68adb01ae)) (q (w 0x188c0e28c7304ba 0x17ac2f8835718fb 0x17c46348c7918f6 0x29405183ab0bd6) (w 0x1d74209890098f3 0x90428f49018ec6 0x82414a4c7b8416 0x31e460d806698ff)))) (q (q (q (w 0x10fc3b883570722 0x5c52783729903 0xe4463c80671902 0x197c1ab843f0ee2) (w 0xa3c22186a4887f 0x10b4331866904aa 0xc4418c82a703ce 0x8f400181c90ede)) (q (w 0xd5c1c880331336 0xdc41e483c30ee2 0xcc0518c688cd3 0xd5c1c887710cd2) (w 0x78c63f466986e2 0x17a45c28c730282 0x17c42f58c3901aa 0xe440198077011a))) (q (q (w 0x17a2352c77106ae 0x95414881e5180e 0x17ac4da8c39038e 0xcc03b808d0be2) (w 0x1dc435283570722 0x19a61ab866906ee 0x23451682f10851 0x19a41ba837300ee)) (q (w 0x1dc41ab83910066 0xbc45aa4669887e 0x10a40468ae90622 0x19a41e5837506e6) (w 0xd5c3b883910066 0x2afc3924669887e 0x1c0a352c7270e3e 0x2b4c3b6499b9576))))) (q (q (q (q (w 0x1a9447681131336 0x4fc1c881090576 0xd5c60d800f002a 0x10fc1e583c10cbe) (w 0x306a32fc66900ce 0x23b61ab8373002e 0x197e33480670cbe 0x7242fa86bb18a1)) (q (w 0x7a41e483cb0546 0x19a6073837506ee 0x17c42f58c730bd1 0x1dc41ab83910066) (w 0xcc334808d0116 0x10fc07383910ee2 0x10b2334c65f06ae 0x82403d82430526))) (q (q (w 0x1ac430a8635023e 0x25444ab89830622 0x11040b481870066 0x254c09f851b0a26) (w 0x3c00a8c1f17d6 0x10fc1e183c91836 0x1dc433480670cbe 0x19c47683570722)) (q (w 0xf2c476407b8cd2 0x19a4033843f00f6 0x1ee2e8895a80cf 0x90e55f81878e5e) (w 0x13c461580390265 0x171c2e4853709f2 0x2f7c481443f8ac2 0x185626887c904a6)))) (q (q (q (w 0x18d61f783c10485 0x23f441382450f95 0x6cc231817b0a5a 0x235c2688549096a) (w 0xfbc32fc5d10b12 0x18d41b98187053e 0x33a0c3c3ef06ae 0x1c0221fc289087e)) (q (w 0x61e3818067030e 0x1ae41fa86951319 0x308c4c084cf129e 0xd5c1ba8503075a) (w 0x256c396463581ce 0x1f2e06d8a448cd3 0xbc620494f8cd2 0x17441f7894e92a3))) (q (q (w 0x256c0388730929f 0xa845d085eb17da 0xfbc1ab85d1125a 0x1c6045808d129e) (w 0x1c02496c02b027d 0x1c6033863500e2 0x25441ca80311259 0x61c03887028c6b)) (q (w 0xa5c0db80d680e3 0x3840f18bf7052a 0x36c2ee8a44830f 0xfdc1f786f9125b) (w 0x29a2038c07100ce 0x1c4380494f8782 0x19a6334875a80e3 0xa8c57181c90be9)))))) (q (q (q (q (q (w 0xdd41bb850303d2 0xc5c5db495181ce 0x254415181c91307 0x39c1ab837703d2) (w 0x266e0e38c5a92a3 0x20ca040c0a30101 0xbdc1e98a4f87ea 0xeac1ba8377075a)) (q (w 0x309c1ff43d386ae 0x147c0c383af0d46 0x31cc0708adb0d02 0x187c2f585f115d2) (w 0x2be41e9808b0bc6 0x61e1d58357038a 0x1a0428f82410d4d 0x9060e2883b0906))) (q (q (w 0x61e038818700cd 0x90410481390529 0x2b6c16184eb072a 0x17c463980e103c6) (w 0xfc41fb86c70cf2 0x22c2f58ae907ea 0x71457c83ab07a6 0x13c45d9413986ae)) (q (w 0x19c09c81868483 0x17ac639413980e2 0x39c3e1808b0be2 0x7141d58af90272) (w 0xf9a038c35700e2 0x7ac0728c230bc6 0x17ba09cc1e70392 0x13340a086b1035a)))) (q (q (q (w 0xc5c1ca802b0062 0x167c09c81879066 0x79c0728517038e 0xf3c12e8c2303d6) (w 0xd5c1ba8377075a 0x168c17c8a2c8273 0x18d40ef851706e2 0x22c046835703c2)) (q (w 0x17ac4c18c5883bf 0x22c04683570c6a 0x7840ef837307a7 0x13320efc13906ae) (w 0x2bdc0f0c5a505f2 0x147a1f3c6bb04ba 0x13c45d344eb875e 0xf9a2d1c55d088a))) (q (q (w 0x4e41b881df15d2 0x169417c81868c3f 0x78c1ab896b137e 0xdc430f863501c2) (w 0x1c409c808d06ae 0x29c1ca418780ce 0xb9c307861f862e 0x2341ab8ae9000e)) (q (w 0x6b462140078116 0x2fdc1ff46a7879e 0x193c34c86a7052a 0xf3c1d383cb0cf6) (w 0x197406b89bc8d4f 0x1976324815b0c4e 0x1ad6266867d0d69 0x19742bf8c450a3e))))) (q (q (q (q (w 0x50424181b7035a 0xff41ca802b0062 0xd5c3538317063a 0x167a353c3cf0796) (w 0x1a35ac51f0d6a 0xf4c07081e30d4e 0x61c1b983a7079e 0x1c4033813903be)) (q (w 0x132c4cd413986ae 0x2dcc2208b390a3e 0x17a417283af072a 0x2544046808b000e) (w 0x4e4073812b0c6a 0x1e038806706ae 0xf3c6248c630729 0xddc1d681e70796))) (q (q (w 0x71457c83ab06ea 0x44c241413986ae 0x17c41e58c7c830f 0x2be409c808b0bd6) (w 0x77e1d58357038a 0x2ba40ef83e706e5 0x2be403880670272 0x4e60038357038a)) (q (w 0x42c42381891075 0x96413085f10c92 0x39c3e181e50116 0x7141d58af90272) (w 0x1e1ab8071000e 0x239a038c63b187d 0x2d2c51087370446 0x17743ad413998ee)))) (q (q (q (w 0x2d345fe81390ba2 0x1c7209cc3c118ae 0x2fdc4d441df8bba 0xe540d889b508f6) (w 0x29c61f8143027e 0x18f400180190026 0x19ec327860d1066 0xeb4003813907fa)) (q (w 0xdd41bb82f700ce 0x19ac318413986ae 0xc462683d3854e 0x418b83950056) (w 0x18ee000883307cf 0xddc1d682f70272 0x1c033835706ea 0xf0412187028273))) (q (q (w 0x2d341f7835706ea 0x1c033813907ee 0xfbc0ef8a448273 0x20ca0efc71d01b6) (w 0x14cc231466b802e 0x25461f787ca8d4f 0x12d4420852d08c5 0x260e3a9822309a2)) (q (w 0xa7c2a6808912a2 0x266e3e5872c92a3 0x260a4a8c3ef12a2 0xa7c2a680890bba) (w 0x26f62ee872c9307 0x239a4a8c9511306 0x1d4c1118a211696 0xdcc1e083ef0f96)))))))) (q (q (q (q (q (q (q (w 0x239e1f7899b06ae 0x254447385dd0df1 0x265456441df83be 0x77c473c7250eb2) (w 0x4e400380670112 0x1c9c03d87168273 0x25461fb83ef03bf 0xfdc1f789cb0e05)) (q (w 0xfdc5a689510de6 0x4e600380670272 0xf0451883fd0ca1 0xdd41bb82f7075a) (w 0x16e428f495186ae 0x60c51089009307 0x15342c485ab0b4e 0x240451087529203))) (q (q (w 0x118a480c5890ba2 0x111426889958942 0x153448087630ed2 0x2d4c18b831d030e) (w 0x248e05189229337 0x50c0d88c3b1369 0x1b142fa80190026 0xff431d867b05ce)) (q (w 0x9d45df89231397 0x248a4cdc29f1336 0xe524c1c1cd1306 0x4c09f82c3040e) (w 0x260c28f85f50032 0x28c61fe83570d0a 0x17d400c8013027d 0x266c4a84a6996b2)))) (q (q (q (w 0xddc17b83c1075a 0x1d624a8c35706ea 0x260c4e5499b98e2 0xb9c53481130d0a) (w 0x18ec4cd83fd0cf6 0xeb41e082f712a2 0x25461ab837506ee 0x444017c02f1899)) (q (w 0x44401783949397 0xbe31585e7014a 0x15a438e82351591 0x4e44a880890402) (w 0xb0a55dc067000e 0x29a43378ad38226 0xa9c31986631396 0x272e00b82e31852))) (q (q (w 0x139428d881f0b91 0x2b6e08981870902 0xe5403b80a51459 0x19c1ab82e31396) (w 0xe524e5c017000e 0x140518b5915a6 0x1a6434e802f0cea 0x19c1ab89cb07fe)) (q (w 0x28b24e5c017000e 0xc5c1f3839500ee 0xd5c00b89cb05c2 0x1c09c89cb92a2) (w 0x9cc6174ad380ce 0x44c10782110a36 0x240648087029673 0xffc34e86ad1672))))) (q (q (q (q (w 0xe9c1e08317071e 0x18640db8b1e8d5b 0xf041ff8699005e 0x1ab41ca8077074e) (w 0x2c7e4a8835706e6 0x2c7c18e81871201 0x2b4c1b983c10d5a 0x19c003813906ae)) (q (w 0x248c62546ad9576 0x5c5b3890184ea 0x18640d886409577 0x42c2768b5b0d7a) (w 0x8445b881cb0222 0xa5a569c275041a 0x56c32a862501ae 0x1afc33e851f0b06))) (q (q (w 0x6b40d881b7040e 0x3c00a8619027e 0x248c5df8ad316ce 0x25441ab83fd04ea) (w 0x1c09c89cb0b07 0xf044cd462580ce 0x1ab431283730d7f 0x1c09c83570b06)) (q (w 0x11144ca458380ce 0x4dc2ca85828c4b 0x25460e58c7a8d5b 0x26565ac848f011d) (w 0x30624cdc01716b5 0x844178842f0522 0x294088863b072a 0xd5c01786711336)))) (q (q (q (w 0xfd42ca8139000e 0xdc4356806707e2 0x1aa428f402f802e 0xe541378b270d06) (w 0x1405180791246 0x165409c8357005e 0x1ab41f883f707ea 0x80c28f402f80ce)) (q (w 0x29544da85870536 0x1a145c689950d53 0xf2459f867b0c16 0xd5c0178373084a) (w 0xfdc1f883f5000e 0x19c2ca81390d5a 0x2e343548a68805f 0x2cfc33d863b0d0a))) (q (q (w 0xdd41bb84250792 0x4e40038357005e 0xfc41fb83f50b2a 0x2d6a017c6ad00ce) (w 0xf2441746a9891e 0x22ec354837506ee 0x1ab4017811316b2 0x1c1ab85950272)) (q (w 0x181c31780f0805f 0x1ab60b780f08d53 0x110c28f82390c8d 0x26fc35686290c5e) (w 0x4e433583af17e6 0xf9c31a8005002e 0x8e61ab8067000e 0x1e433184430a3d)))))) (q (q (q (q (q (w 0x19ac1d78b57054e 0x5c09c806706ae 0x31bc61244438472 0x5c03382390886) (w 0xac626423986ae 0x3064221c3950062 0xe52323c63516be 0x191c637882f8586)) (q (w 0x1a6434e862b0cea 0xb8c17c884b07fe 0x19c1ab823905c2 0x5c1b88139000e) (w 0x18bc18b84428473 0x23c30186070c9a 0x2ea2221c0050002 0x31bc1ca8647862e))) (q (q (w 0x193c2f9861e8ceb 0x5461f86370c7a 0x110c33a8003001e 0x18645d185bc8c3f) (w 0x260c28f8b5b0406 0x19ec33e81110d8a 0xf3c62c860b132a 0x1c1ab8c5d0af6)) (q (w 0x250a101c067074e 0x18bc5af464f8afe 0x2d6c3038635022a 0x4560038357011e) (w 0xc5c1f38c6f0729 0x175c52243e785c2 0x19cc0898a308c0f 0x195c38e462f94d2)))) (q (q (q (w 0x19ec31d862e8caf 0x1c1ab8c5d18b2 0x15ec03383fd07f6 0x43c60c462f879e) (w 0x17e4320866f0ceb 0x31bc02183950bf6 0x1b1631a813d0286 0x10c1ca86750281)) (q (w 0x1824047800500ee 0x18c433785ef0bfe 0xa4c36280f10c52 0x10bc2d280d504be) (w 0x1c33582f105f2 0x25ac03383f107ea 0xd5c55680170796 0x19d660181148cdf))) (q (q (w 0x248c10881111335 0x22ee1f88a4e8d8b 0xbe4217828f0b49 0x2d9c36288bb05e2) (w 0xf2c55680170cde 0x19be003806706ae 0x1904078810f0279 0x18ac4da85a504be)) (q (w 0x2d4c34c869f05f2 0x1c033823907fe 0xdcc00b896b0cde 0x1aa4047462b86ae) (w 0x4f234cc0050c6a 0x18cc32586ad035a 0xe5428f8c2908f2 0x2fcc03b807916d2))))) (q (q (q (q (w 0x18ac08a82e3075e 0x19bc00380670472 0xd5c1b9801712d6 0xd5c1b9801707ce) (w 0x2d4a11cc00700ce 0x2e7c1f3c395062e 0xe9c337800706ae 0x1832315c3cf00ce)) (q (w 0xe54354c0a70d56 0x6b40d8868f062e 0x110c31580030c32 0xd5c11c83a7079e) (w 0x8e6337800700ce 0x1a7433e84eb07fd 0x2d64085815b0c8a 0xc5c34c8b5b00f2))) (q (q (w 0x2d4a0adcb67072a 0x97c4df85a505f2 0x19d44b5866f02b6 0x5c5b38395062e) (w 0xd5c11c800706e6 0x2d9c1f3415b80ce 0x8e4337800706ae 0x56c1e78067074e)) (q (w 0x191433e851e89d7 0x26d2315c2570b32 0xa5c2bf80d70c4e 0x81c104862b0d6a) (w 0x1a3c18b8395040f 0x6b40d881b70226 0xf3c2758619091e 0x19bc033835702b6)))) (q (q (q (w 0x2bcc09e415b8472 0x9c45fb81b704be 0x313447c804304ee 0xe5428f847908ea) (w 0x110c08a8b9f00f2 0x2fec30f83fd0cf6 0xd5c00383fb0af6 0x56c62e86010c66)) (q (w 0x6c4347411580ce 0xdcc08a8619035a 0xfec33783570cd6 0x15ec5fd806707fa) (w 0x80c1b9411582b6 0xff408a8abb177e 0x1c033835702b6 0x147c6238684822b))) (q (q (w 0x43c333415b8b32 0x17a403e815b0906 0x2d4c18b831d072a 0x56e12f82570c76) (w 0x80e0d681b70cb9 0x8e609e83d301e1 0xa5411c818d15a9 0x8e635a857f0406)) (q (w 0x167a221c0d70539 0x8e423e85131422 0x196c33282a68473 0x5540d8829504fa) (w 0x17a403e823902ae 0x2d4c18b831d072a 0xddc003815b0c76 0xf3c58e8067075a))))))) (q (q (q (q (q (q (w 0x5561ab811506ea 0xe540d681b10d51 0x6400987b30286 0xddc31d8b1d0006) (w 0x4541d68375079e 0x55e1ab8067000e 0x55c0aa83fd1065 0xf3c03383ad06ee)) (q (w 0x5561ab811506ea 0x313a0abc2730c91 0xe5405180070c76 0xddc3178b53062e) (w 0xdd41e78b1d075a 0x5541ab8067022a 0x6c40db820682b7 0x4c0a1813f035a))) (q (q (w 0xe540c3815b0032 0x18bc5a98317063a 0xf3c58e83ad06ee 0x4540aa835706ea) (w 0xaec3c3401380ce 0x2d9c33a83950ece 0xd5c1ba8373002e 0x1db43b08139000e)) (q (w 0x4dc033858307ee 0x1d9a08ac013005e 0x1d8408481130b46 0x18ec53441558eda) (w 0x182c0aa899506ee 0xfc408a83c9167e 0x4e42c183f507ee 0x19c1ab802f0026)))) (q (q (q (w 0xe52009c137000e 0x4f2017c1410056 0x184408ac96512de 0x2e7c1ca83171752) (w 0x15fc22b84cb0c6a 0x19c4df85a10b4a 0xdcc151812b000e 0x2d6a09cc01306ae)) (q (w 0x113431a851f00f2 0x5561d78bf308ae 0x4f40c8818d11f1 0x30fa0adc57b1296) (w 0x3c00a8beb0882 0x1922103c08f0002 0x132c28f81cf022a 0x456220845b0b2e))) (q (q (w 0x10a11cc597125d 0x23a40a0819514ee 0x30743258005021e 0x18144da825f011e) (w 0x25ac15181390bfa 0x2c745d082e70cf6 0xfd41f883cb155a 0x4ac003806706ae)) (q (w 0x1dc1f3427d8026 0xc5c086802e8907 0x182432685ef136a 0xbe0478b5b0c06) (w 0x120c2bd892f1095 0x97c0aa802f00f2 0xdcc4b581390546 0x1c03383570f06))))) (q (q (q (q (w 0x43613e80130256 0x16c209cc3a716a5 0x1c8455c84f10952 0x4243ca87170e4e) (w 0x13ae4da8155827a 0x6dc32280431861 0x13ac2ff8155035a 0x144c2cf825704be)) (q (w 0x1cda0aac2a308b6 0x175c21f44eb8c0e 0x34c2758c670e4e 0x15fc2cc8203053a) (w 0x55407184510a3e 0x195c03e82390f1a 0x4e418b831d072a 0x1c1ab8075000a))) (q (q (w 0x4dc095806707de 0x4e6009810d04fa 0x19120aacc450405 0x55412b859917de) (w 0x5042288457035a 0xc4015863517d2 0x2d4c18b83950bd2 0x1c1ab82a30272)) (q (w 0xe9c13e80130256 0x116209cc067021a 0x5562208115089e 0x81a101c3a70905) (w 0x183a103c6050c72 0x2d6c053800f00e2 0x257c14b400f8c6a 0x21d40db844f01ae)))) (q (q (q (w 0xac0ac82570282 0x38c5ad802f0062 0xe543c6800f002a 0x188c62c8317063a) (w 0x4e41bb8203040e 0x4c095800706ae 0x19c08683a704fa 0x19ec08a8ba8801f)) (q (w 0x2f342cf4071800a 0x1c41ca807d0472 0x3082038c57b02b6 0x16f40e7807d1172) (w 0x38c2288bf70a3e 0x19ec2bd835700e2 0xe9c009812b07fa 0x2ea2038c00500ce))) (q (q (w 0x1dc03c839502aa 0xd5c002807106ee 0x4c09583fd0cf6 0x19c007810d074e) (w 0x167c12b864280e3 0x18d422884570a3e 0x81c1bb82a30bd6 0xff42bd867f00e2)) (q (w 0xd5c08683a7001e 0x4c095800700ce 0x1c65738b52801f 0x2d641ca81130c8d) (w 0x4ac1ab80050146 0x19c1d38013001e 0xd5c03880be822b 0x4c007812b00ce)))))) (q (q (q (q (q (w 0x2fe0d789a080e3 0x17ac22684cb0c9e 0x2fe2f580be8273 0x4e622b86350271) (w 0x167c12b825f017d 0x2fe31a845b0a26 0xc740858273032d 0x316432289b5063e)) (q (w 0xf9a0aac5eb0be2 0x193c0aa80a51202 0x4e405f80e308a2 0x3c09583570546) (w 0x19c1d383cb0026 0x190205fc10d022a 0x35c310861717ea 0xc5c1ca8209052e))) (q (q (w 0x123c0d681b700e2 0x146c2208b5b183e 0xf2c003845d0c6a 0xddc08a8067074e) (w 0x165c0078357017e 0x4342cd80130996 0x113c0e5802e80e3 0x1c2658071002a)) (q (w 0x45403383a70256 0xd5c05f8377021a 0xba007c013001e 0x21d44a9825704be) (w 0x45405f8377001e 0x19c1ab810d074e 0x3e009812b000e 0x140518829105d)))) (q (q (q (w 0x30640c48648805f 0xe540e5821101c6 0x2be4088863517da 0x19cc01785eb014a) (w 0xfd41f88ba10cf6 0x2d343ca81de805f 0xfdc00783ef000e 0xa84017407180ce)) (q (w 0x19c1ab83730546 0xba05fc0710026 0x4c03383570546 0x43605f83c900e2) (w 0xbc60f895712a5 0x19ec35c810d06ee 0xfc403880bf0792 0x4c033835707ea))) (q (q (w 0x1c5a6402f801e 0x174c5254071801e 0x74c1118aa4817f 0xbb208ac737021b) (w 0xf641f080db118e 0x45405fc5d3017e 0xfbc003854d0cae 0x224017844900ce)) (q (w 0x1c4009835706ea 0xbc007800718ae 0x153408686f280e3 0xdd404488e70892) (w 0x3c017801306ae 0x1d4103410d800e 0x2cc0258055001a 0x19fc086871d01b6))))) (q (q (q (q (w 0xa8403883fb07fa 0xd5c1ba83730112 0xbc009800700ce 0x436007870080e3) (w 0x88c0e986cd0161 0xbc63586f8822b 0x1c608680710782 0xdcc150802f16a5)) (q (w 0x19c18b801306ae 0xe941a287fe821b 0x3c3ac876d021a 0x2d9c1ca410d805e) (w 0xdcc151810d0273 0x4c003835706ea 0xbc00786bf00e2 0x55601786f8821b))) (q (q (w 0x43403383ef1259 0x2eb4480410d82aa 0xfec00982a30542 0x9d4491806707fa) (w 0x26020aac071021a 0x2b4c3288b67002a 0x248c0aa837306ee 0xfec1fe8275177e)) (q (w 0xd5c0178071021a 0x3c009800700ce 0x3e0e28af8800f 0x130c559401395d2) (w 0x1544515402f80b6 0x1192033c0fb096e 0x1354233407189aa 0x1982086c4b701ee)))) (q (q (w 0x15440fa88db04a6 0xa24424415581f6 0x15c0d480ce82b3 0x158459082890f3a) (w 0x56e503890480af 0x20b40d4c28b1499 0x73e29087bc835f 0x258a009c3570025)) (w 0x248c14d85eb014a 0x1df84e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,544992735355641897),(5,116560313360519),(7,391858251249393671),(9,15089828512194930057237),(13,62871669684270893737582734),(16,13221953669),(17,66800826099900788803485832),(18,9002857885867424759941),(20,604186074354943536044875022504),(23,15101100201),(31,7305734904839054360711),(35,127556637565063),(38,8523422683936004055175),(40,112713230590085),(43,77077212183564285021257876),(46,9445881522748464226476),(47,4706088545150464891001834642219144),(50,8191282198221545406598),(51,8449491592453157101716),(53,9335178535360133865692),(56,9003056068993060544676),(61,140204712902839),(64,26297162090371741957390355),(75,9002970490152766840979),(79,117112082702469),(93,101166412464276),(95,140204712927454),(96,155037179830299),(98,119859586490514),(101,1035945575395221638),(104,140204444541112),(134,125907236135081),(138,73752887536048240099328148),(149,563007134804648013),(151,74357498236005667501957255),(156,26297162157928486891855876),(162,10805035068),(170,567035782147082346309694234716),(171,1819488887966720044),(172,1148519072331563177),(173,9445881521099733975212),(175,100064081952862),(187,122601385640006),(188,77380587606836832189685934),(191,1071984268623061157),(195,4058752127206894788649),(199,30239925592079),(201,120960574922900),(212,140754602934447),(215,9445881522747390533813),(217,139103590449316),(218,240188780698889963043815800864),(231,1112492474403037332),(232,17531416866987303042596868),(239,14647106637932689358852),(240,110016861721360227189096492),(250,846777897163456660),(255,1107989974287311029),(258,9261094287950891442270),(266,104465954168998),(267,8523251547150365376678),(270,69827377741886),(283,69825297096763),(285,15053110685878018875453),(286,2028481148843450010019422204518406),(287,30829748429675369062522886),(288,1153061709118496958),(289,9408979010358151512118),(292,123709689569486),(294,9076897086833086128283),(295,4649007398023202455628),(305,1153061709319823535),(309,76171329507118304313360532),(320,140200551833772),(338,3099395315889445421062),(347,8560320698775009263749),(348,8744801651410431770822),(351,4464575992130507022343),(362,125909182496964),(371,224306412503116),(373,138553499295956),(384,127557107761288),(387,1098995421161300116),(410,563003284902903825),(416,123709689569425),(418,15101280465),(422,140204712927415),(446,604181540181999570305777287332),(449,120960574849172),(453,34088551882774),(461,14899929286),(464,15101255887),(465,1148541614467727558),(469,382836208453361669),(470,52232909922324),(474,74357940935342691024781490),(488,3542193746401240399948),(489,1319609671501783044),(500,76171329655755785862004884),(502,4021840609816753848364),(512,1148553160883421371),(519,9445881507354093674656),(541,1153061707440644241),(545,1297089473267761168),(551,37782953708079925550268453),(563,1062977070777794724),(566,2576009637333004807194080471728132),(578,1013430876867526816),(582,1071984270166769830),(584,68725181653069),(605,77682671420237203461447816),(622,76473561146694288360972484),(623,9335097462319832473764),(625,77380550686333686760472748),(641,3984965149811403989012),(693,1157562009875103927),(698,9445746397715198877729),(699,140754200363192),(707,14905536733288342437946),(712,113260906021007),(721,140203236565158),(726,1153060608667254972),(728,1071984270166614182),(740,1153061708313116862),(741,1148554809748152533),(743,1153058409375260853),(753,213856219611140),(754,1157562005512503348),(755,216055242866692),(756,243207025469734916),(757,218254266122244),(758,954831848667357237),(759,213858904293420),(760,222652312633348),(761,3318039),(762,224851335888900),(763,945855437886095507),(770,3252501),(772,3318037),(773,3350805),(776,3320765255823988736044),(777,3350807),(778,77380587539282838314983444),(780,468400752277233669),(781,3318043),(782,3350811),(786,1099008066954502340),(790,3252517),(793,3350821),(794,3837314625581896466439),(796,3252519),(799,3350823),(800,216057927548972),(802,217707194990636),(804,222105241501740),(805,224854020571180),(808,4575224926977527496780),(809,12282404990),(810,4575067281746565644332),(811,1008875592206434356),(812,468412297619251205),(815,1148557008570138820),(820,77380587516765934992490550),(821,3689754181594427990037),(827,3318087),(829,222657145061452),(831,217709342736460),(832,224307217989731),(833,216060880781411),(835,405368501919383568),(836,3285329),(837,3318097),(842,3318109),(847,3318111),(848,3984965149812410720297),(850,8117378109642684268596),(851,9261364533069216522436),(857,3837377668281373466665),(859,3285357),(864,15503990919),(865,16911933493),(868,18135842856281024290144260),(869,125908377272456),(871,15369773189),(872,8560329705973257527462),(873,8560329705973257527465),(874,77380587539282839121330345),(904,101712879058984),(908,936841641964216462),(909,120960573808661),(951,463924093772251215),(952,51682885672982),(953,68726255427661),(954,69825297276990),(955,8523332619641111781512),(956,1153061708313116883),(957,67624126308374),(958,69825297047574),(959,51682885394454),(960,9445881522748330311893),(961,50583374045204),(962,140202833797330),(963,140203236565190),(964,1067469668241670228),(965,15101001864),(966,495453140528439366),(967,120960574963893),(968,32988100558865),(969,1153058410315186389),(970,12147736630),(971,140200551858348),(972,140200082071718),(973,140754199969961),(974,140200082071730),(975,9335151507164830122180),(976,9003074083391570215081),(977,15503909074),(978,135256373731543),(979,69826371108947),(980,1099002018432434381),(981,9445881522748867313852),(982,123709488201863),(983,69827176415287),(984,8412724170455587283040),(986,17181909176),(987,16711622696),(988,12416122920),(989,9999908916),(991,387322213545590788),(992,140752589652128),(993,30240126828564),(994,136905640345652),(995,17114521798),(996,1153060608197492924),(997,17181712606),(998,9002970478057333629075),(999,1121531563521540265),(1000,118210855846020),(1001,1121523864993988743),(1002,1121517267924459668),(1003,1148522370933645490),(1004,855785096552456327),(1005,140202833862860),(1006,31131979875570177766735876),(1007,17114521810),(1008,1139531666433941652),(1009,101708449873960),(1010,12415582248),(1011,105015844151461),(1012,1153060607593390268),(1013,135254360342663),(1014,8523292079547011637380),(1015,855785096552505513),(1016,1153060607592603709),(1017,47834460618772),(1018,15101255878),(1019,69825498669118),(1020,8560118007651766681736),(1021,140200014946470),(1022,46733808001044),(1023,17114603728),(1024,1040432680804884615),(1025,9445746390018014355616),(1026,572010484828921878),(1027,968375087236792486),(1028,32989040254996),(1029,117107988676740),(1030,14295408774),(1031,1212561),(1032,69827377725500),(1033,1121512867863625780),(1034,136901613240372),(1035,69822679760934),(1036,127557107744904),(1037,127557644689544),(1038,68725651243059),(1039,105007051849766),(1040,201766424133708),(1041,4095636601008770613294),(1042,4685936918815998140457),(1043,9445881522749001547998),(1045,2140029502323630850052),(1046,139100905971886),(1048,32989040255012),(1049,3689754181594427990020),(1050,554002134774620196),(1051,572010484829143110),(1052,4058752127206357917734),(1053,34088551882790),(1054,3837386693623106936873),(1055,1148557008100319413),(1056,9076897063741529956500),(1057,75566866777478066511241399),(1058,604186074354943536038968729682),(1059,3837377660034230853670),(1061,69827377856604),(1062,69822679785510),(1063,77380034150464824210858076),(1064,68723033915412),(1065,1121531562716471480),(1066,77380034150470326601253037),(1067,1153052362061512877),(1068,77380550686333686760734924),(1069,140204578291884),(1070,16510574807),(1071,114905475416096),(1072,572010484829167686),(1073,69827377725493),(1074,201764276387884),(1075,563017029335531597),(1076,9076653869361651892396),(1077,81919790981188),(1078,9002857885867559002276),(1079,1040433780048076967),(1080,67623992074260),(1081,68726725247027),(1082,4612172464368527114300),(1083,68725651431484),(1084,563000536661000252),(1085,140754200363177),(1086,9002839869819446468756),(1087,69825297104947),(1088,572008833883758630),(1089,69827377741879),(1090,1148553160883396798),(1091,1121531562716471465),(1092,122602056810528),(1093,9445881522749001547966),(1094,47834460635158),(1095,4686022489958167199788),(1096,572010485164728352),(1097,68727664902197),(1098,563017030140862524),(1099,563000534983155732),(1100,98410317651988),(1101,1107989974287310899),(1102,17114767575),(1103,135254830145749),(1104,1507473),(1105,572025878663061559),(1106,139104932921559),(1107,1121531563521933495),(1108,136905708339381),(1109,8302025743298712887456),(1110,486445941139071012),(1111,77380587633871627382128813),(1112,1153061707843215536),(1113,1148549312122667180),(1114,127008694296791),(1115,9076694401758298259591),(1116,38387490413869084560539692),(1118,8781695141208258961583),(1119,136905574113464),(1120,1153045214430601376),(1121,1153060607928934560),(1122,9445872513900344090685),(1123,140752589545632),(1124,1153045214095081632),(1125,9076838540034976899143),(1126,12349341829),(1127,16711983287),(1128,140754200355000),(1129,136904701649080),(1130,4949452701291341344343972727504932),(1131,1153060609606852796),(1132,1022420481855627428),(1133,1022418282630906004),(1134,140202833797318),(1135,127008962699430),(1136,1040432681274720391),(1137,1031424932129947781),(1138,135252212621487),(1140,495453140528439334),(1141,1040435979876753589),(1142,3468402264857574277141),(1143,544992186539229222),(1144,127008694124680),(1145,9335174021313602404500),(1146,1099005867797004493),(1147,9076870068535266418886),(1148,69827377872958),(1149,1148519072331612332),(1150,9445881518899099844780),(1151,17114259637),(1153,77380587570812985120686244),(1154,9445881518899099713708),(1155,1121523864994226360),(1156,16711950520),(1157,123708347064456),(1158,9445881513402213130416),(1159,9445881513402145570985),(1160,12080619581),(1161,140202833838287),(1162,990909028157669508),(1163,69825297080375),(1164,3136320334185749331972),(1165,382843355748802580),(1166,9408979023552627589310),(1167,4058752127208773836841),(1168,495452590638030889),(1169,47832917008403),(1170,53332421550148),(1171,572010485097603104),(1172,140204712845502),(1173,8560316187477793742984),(1176,9445872510600199241915),(1177,9076766473642228793406),(1178,3837386691973973729321),(1179,77380587633871627382005948),(1180,139102516822221),(1181,14967038156),(1182,69822679752751),(1183,247725470047715335),(1184,68010268644528307246350356),(1186,14430101702),(1187,68725651243067),(1188,9408965508355497582782),(1189,69827176046639),(1190,69825296998447),(1191,123709957603421),(1192,441397847418920998),(1194,127008492937429),(1196,1148557009711120606),(1197,1153061709319749815),(1198,1148557008100319422),(1200,4685941425713019543593),(1203,68725651152941),(1204,1824002384541089808),(1205,8389361723),(1206,468430992672219143),(1208,486445941273698340),(1209,11510708177673530382704159784512483238466725920772),(1210,3837386691975785865248),(1211,1153061709319692471),(1212,1135029716073300092),(1213,9445881511203122577584),(1214,486445941273698372),(1215,184724061036560),(1216,468429892825489444),(1218,69825297104955),(1219,8523595835),(1220,3837377684775725842509),(1221,140203236540631),(1222,1567320846489067599),(1223,572024229395554336),(1224,1004420926618452022),(1225,108312969494662),(1227,1148555359436914878),(1228,15503909077),(1230,1148557009576755388),(1231,1148557007965880501),(1233,64984448745712030623129641),(1234,9445795929612170174575),(1235,572024229395554366),(1236,69826370846779),(1237,9445881522749001441487),(1238,9445872513896452366510),(1239,1035953266741813289),(1240,1837529677708247086),(1241,1148553160413692070),(1242,222105241526313),(1243,69822209974304),(1244,9076843046387410460847),(1245,140204712566957),(1246,1157564204669730870),(1247,68725584339004),(1248,4648863265240792809516),(1249,140203236507863),(1250,9408947493957323702462),(1251,118211594346631),(1252,140202162692231),(1254,38386863166017186210103340),(1255,50583642480708),(1256,4095636594411230838790),(1257,463926292258414633),(1258,14899929159),(1259,1044962121573073032),(1260,1786065),(1261,1153060608197230779),(1262,9445881518899099721900),(1263,1824027674583752780),(1264,70126220825214540153864254),(1265,563003286044188704),(1266,1108007568553951303),(1267,74357498236003469619675302),(1268,9297978721614351212598),(1269,119861197504711),(1270,118211795656837),(1271,68726725247067),(1272,15503966423),(1273,8560316187477793636484),(1274,127557309087877),(1275,136905708437688),(1276,3837386668332997222436),(1277,140754200477940),(1278,127008492937348),(1279,69827377872990),(1280,77380661402830224840327313),(1281,9408974512256620175567),(1282,1153061709319676109),(1283,1153061709118619823),(1284,140204444647656),(1285,68722698330144),(1286,4021863141561068068946),(1287,1468220762757849127),(1288,4021840609817492029444),(1289,269901155104287026273338302525),(1290,4021863141561068118101),(1291,56628540227631),(1292,32988368994321),(1293,130300517253180),(1294,140202431144134),(1295,42374132388109497791028127430919815206),(1296,1153060609606852828),(1297,9076626847213796098183),(1298,16980582583),(1299,9799016580),(1300,136904567349432),(1302,3689691126247949647876),(1303,8412674664949647474820),(1305,7859159753297432559764),(1306,9003056068993060610221),(1307,9003074085041173471396),(1308,135254360367302),(1309,1098999269787607236),(1310,1099004217925476562),(1311,1153051262550024368),(1312,563003285842878496),(1313,68725651120160),(1314,140752589668512),(1315,463901001544704022),(1316,1121520017173348560),(1317,140752589668572),(1320,9076870068535266394319),(1321,1153061709118496990),(1323,17114521813),(1324,549493036112338997),(1325,1116992775226917012),(1326,1153061707440578750),(1327,125908377288852),(1328,127008023134406),(1329,70126147096801536703266948),(1330,12349415572),(1331,140754602811582),(1332,1012666387416795292665098059782),(1333,136905708437673),(1334,140204713099439),(1335,69823015346224),(1336,17181712591),(1337,17114800372),(1338,140754200461543),(1339,53330475032593),(1340,136904768757944),(1341,69827176546359),(1342,136904097587413),(1343,1108013066111991944),(1344,1121530463204942039),(1345,9335151507164830122148),(1346,69822679785494),(1347,81917643235378),(1348,139102651064525),(1349,70126110207823037835837572),(1350,1044953324808372359),(1351,1044962120297414791),(1352,125909182636167),(1353,9445795942808658780335),(1354,125908847075509),(1355,9445804952206936891567),(1356,15369674899),(1357,1013430876397756576),(1358,135254830178519),(1359,9187586568371612090537),(1360,68726725247029),(1361,15503909011),(1362,9003038029852519579796),(1363,1153061707910340784),(1364,81922005327925),(1365,1062977070777794597),(1367,9003074085041039106244),(1368,1107986675685179539),(1369,127558449922184),(1370,70126220762173494038659208),(1371,12349341831),(1374,968378385771675814),(1375,140204712960220),(1376,139104932913336),(1377,15101001897),(1378,1040432681274720425),(1379,959367887847833764),(1380,15101001876),(1381,136904768659639),(1382,122060220833975),(1383,9335178535360133562461),(1384,12349415584),(1387,9002857885317668872340),(1388,12147925126),(1389,633902377325937933076073472041),(1390,8449455565305607004329),(1391,1040432680737775752),(1392,9408911461862038323398),(1393,1837528577726980174),(1394,140203236311206),(1395,38386715538020300621275180),(1396,1842018980395655174),(1397,563003285440069692),(1398,77380587633871626241040558),(1399,101165808386193),(1400,28110661563314022130049030),(1402,563000534983090213),(1403,563000534513369133),(1404,391858251249369095),(1405,1468229559052197894),(1406,101165003055240),(1407,136905774579814),(1408,1121497474097553572),(1409,626473226745202394264494555204),(1410,140203236565207),(1411,139104932864184),(1412,140754200363189),(1413,9335097462319832539309),(1414,17181909173),(1415,140204712976574),(1416,319785261900906500),(1417,9408961009155393257656),(1418,1130538761300140230),(1419,77078097870495646521802942),(1420,1121523864859746468),(1421,572025879535558743),(1422,563003285574426644),(1425,140204444541154),(1426,563003285440184340),(1428,136905573720233),(1429,11342708884),(1430,4685909891720273322016),(1431,114905475432480),(1432,9445872504003465158832),(1433,12282306708),(1434,544996034964398118),(1435,125908847075538),(1437,8486529173794392449040),(1438,454893802491289620),(1439,1837521980522930254),(1440,31435871794153345201283110),(1441,454892702778163205),(1442,9445854496202495025321),(1443,33539064520742),(1444,3837386668333064380454),(1445,1153060607593193645),(1447,8560118013149324804231),(1448,9371702663459204046949),(1449,4649011904371877331020),(1452,47832447107091),(1453,234198726703366148),(1454,99517145022612),(1456,14315123789751604518916),(1457,101167217770643),(1458,110016824845891427021455428),(1459,3209981195393813356548),(1460,68727664771117),(1461,10256777048639016419346),(1462,122060220457095),(1463,69826371084375),(1465,3763487110841554223108),(1466,53332622811168),(1467,8560118013149794607239),(1468,1157562007659970644),(1469,30829305680793252013326340),(1470,8486529194685113376822),(1471,1135008822265348150),(1472,191870819483724),(1473,5132024096773881398442093855252616),(1475,30224768984008543076139012),(1476,572017631654699070),(1477,1153060608801571021),(1479,122060220809399),(1480,122060220588179),(1481,9445872504003733618864),(1482,454892702778335252),(1483,8560118009301034123397),(1484,247606143699950350403966746630),(1485,314474552341826793549437788213),(1486,9002857885317668872356),(1487,234199826416320516),(1488,1783478785128718412),(1489,1648378493358686257),(1490,14765695109),(1492,3763541157889266212870),(1493,463904850171043881),(1495,140754200338616),(1496,3837386668332997222408),(1498,423386199232012307),(1500,104465886945446),(1501,12349145109),(1502,454910295165779973),(1503,4685941425714160394281),(1504,468429893160902701),(1505,224854221955118),(1506,29319882602901320837275694),(1507,139104932921528),(1508,127557309087889),(1509,37782252628212985899728942),(1511,3173087706696638316548),(1512,9408911464061128679632),(1513,68726725238869),(1514,3136189716049103593478),(1515,1108003719927357575),(1516,69827377856572),(1517,2576175538225075449395465706487852),(1518,454896551270432809),(1520,50583374045252),(1521,1040455223880638648),(1522,572024229798355023),(1523,139647909871632),(1524,468429889603969032),(1525,3837377684775725506565),(1526,4464575992130506661895),(1528,143617668984422448746939432964),(1529,68726725271643),(1531,222109872152620),(1532,982955826473883111824445194263),(1533,563017029469773901),(1535,247606143699950353152745816070),(1536,554003234286264358),(1538,1783460090746355756),(1540,468430992672546863),(1541,1148555359436857534),(1542,279256165937225769),(1543,25994192765705135744663556),(1544,999908529421893767),(1545,9335115478367811158180),(1546,105014568083509),(1547,14647097629632178044934),(1553,29140078370836),(1558,4575224926977527496773),(1561,572025877991931983),(1562,98531217857769513719308294),(1563,3136266277794537988117),(1566,68727664844845),(1575,30226281806164425760096260),(1576,901257829137542566309928443924),(1577,274854124593148583168899940393),(1578,6789226076824916705332),(1580,1783494178157273166),(1583,55528894341140),(1584,30831187487404843432730630),(1586,101165808369796),(1590,127008694124740),(1591,243207025671061508),(1594,1153060608197394608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80e4b58a430c91 0x1c4c383820783be 0xe5403b808e8473 0x16c26182d90576) (w 0x8e400b829f06ae 0x23fc30281dd002e 0xbc42138ba10cf6 0xfc41fa80070662)) (q (w 0x9f61ab83730f06 0x169218fcaef0db1 0x147c2c383e78996 0x47423c86490cd6) (w 0x2d64139826f051e 0x23c00281cd1246 0x2e8433d86050c72 0x10fe00b83f107ea))) (q (q (w 0x34c06a8b5d063d 0x224003827d085e 0x115c077427d8f06 0x2e840f28af70c5a) (w 0x16942d082f90a2e 0xc7e389870504ba 0x80c14e8189052d 0x1c5c39a848384ba)) (q (w 0x77c1018724891f 0xdcc00b848f0026 0x1c820efc78306ae 0x24440848129143e) (w 0x158439282890f32 0x80c24187008407 0x2e84173867b03be 0xfd41f782f1084e)))) (q (q (q (w 0x1e0c00b831f07e2 0x109e003835706e6 0x10fe5b3843f0729 0xb9c37984838026) (w 0xdcc00b83f107ea 0x2a8439a448f86ae 0xa3c3bd44eb8e2e 0x2d9c2c1cbfb0b4a)) (q (w 0xdcc17c80170e4a 0x2a84380459786ae 0x123c17c84eb0b2e 0x34c02b835706e6) (w 0x9f418f8427085e 0x5c04483ef000e 0x9f63c1835706e6 0x2e8433d843f0471))) (q (q (w 0x8e600b83f107ea 0x16941478b670ef5 0xbc417c8bfb085e 0x88c3f187130472) (w 0xdcc00b81dd045a 0x115c266423986ae 0x168428b8af703ca 0x1f8c5bf84eb04ba)) (q (w 0x1ae40ef8483044e 0xfd45d082e70cf6 0x8e418f822707e2 0xd5c1b98783002e) (w 0x100443741df800e 0x17c2ae84f10b46 0x43402d83510382 0x2a843b086eb096e))))) (q (q (q (q (w 0x13ac06980d50b2e 0xa8417882f9085e 0x8e418f822703be 0xfbc003838d04fa) (w 0xd5c1b98017053e 0x554397405f8f06 0xbe42c141558e6a 0x1d820efc35706e6)) (q (w 0x145c0f2406780ce 0x17e02f87028473 0x1c1a13ec4c305b1 0x1e0c044800714ca) (w 0x1c564870a863f 0x4e618b81388803 0xd5c1b9801703ba 0x9cc10844278f06))) (q (q (w 0x2d6c30180350bde 0x192c340443f811e 0x147c139844d08f2 0x10fc03c892316b2) (w 0x2fcc5b48b67072a 0x109c1d7cb53075e 0x77402f896b063e 0x1e0c1ab8373002e)) (q (w 0x109e06d80ba863f 0x1c18f87130eb2 0xc7e3c1808900be 0x77c34d869f040d) (w 0xb8400b8b6707fe 0x77e1ab837305c6 0x2240ee815500ce 0xd5c1b982a1053e)))) (q (q (q (w 0x1c4c0ef870680cf 0x1c18f81dd00ce 0x4e2033c78300be 0x1e0c1ab8373002e) (w 0x1c3f18139875e 0xdcc00b81dd00be 0x25ac033878306ae 0x7f429d846882ab)) (q (w 0x3ec2a884bd04a6 0x77c39785a50e0e 0x1c0aa82a105f2 0x1e0c04481dd00be) (w 0x5561ab8373053e 0x19c0aa822d0e25 0x12943984067800e 0xc5c18e846708fa))) (q (q (w 0x37c22b8b530e5e 0x26fc28b851303ca 0x13ac12e84c70b42 0x17c00387070e2e) (w 0xd5c0338373053e 0x79422b8b9882ab 0x714550825d15ee 0xdcc1ba808b001e)) (q (w 0x55409c820786ae 0xdcc00b805f000e 0x4e64b5835706ea 0xbe42758aa103bd) (w 0xdcc1ba805f0272 0xa52033c35700ce 0x4e60f28b9902ca 0x9cc0aac4790239)))))) (q (q (q (q (q (w 0x77e1c7820d041e 0xc7e12a825b0c91 0x194c033c0670e01 0x10fe11c85a0875f) (w 0x2a8412e848388ae 0x1c3a247cb330e0a 0x37c23e84670946 0x2d4c0f28317063a)) (q (w 0x16844df85170a26 0x2a8412e84c705f2 0x123c14f87050e1a 0x2241ab8373075e) (w 0x1c02f80670f06 0xfbc101872680bf 0x19c02f8227075e 0x7941e980ee80bf))) (q (q (w 0xbe42d0851715ee 0x123c02f8aa104ba 0x2241b98017075e 0x19c00383570f06) (w 0x19e02d890a80bf 0x119a02fc05f0e01 0x147a101c4b709a2 0xe540ef826f0b0e)) (q (w 0x2d9c00280791246 0x1c3774079811e 0x118c296815a83bf 0x174426884b7021a) (w 0x18e40098078821b 0x2e8433d82e70c0a 0xa841f883f506ae 0x5c02f8595000e)))) (q (q (q (w 0x1bec1ab837506e6 0x17c1f7865f0de6 0x1e61ab8373053e 0x17c1f780bf0df1) (w 0x36c37c407980f2 0x15242c4810c817f 0x1e603c8702821b 0x1b5a0adc3ef00f5)) (q (w 0x56c03c43af81b2 0x267a02fc70300be 0x1c0403cc5d1035e 0x17c1e583c107de) (w 0x34024878a82b7 0x8b421380930132 0x1c37781af8df2 0x56e378815b07a7))) (q (q (w 0x109e0dc81bd02c1 0x123e02f83cb0df1 0x17ac49180c10101 0x4c0f483770032) (w 0x18741ab800f038a 0x30655f87528103 0xfbc252c5d10cd1 0x294c39844eb8eb2)) (q (w 0x162412182bf0ba2 0x1ec38042bf8e6a 0xfbc57482bf00f7 0x19fc040848f0782) (w 0x56c1fa8b3f0792 0x25ca2c1c05f074e 0x1cc40f3844104aa 0x17442f58a530392))))) (q (q (q (q (w 0x16241bb82430546 0xf041f783570e6a 0x19fc040848f0b06 0xe9c1fa8b3f0792) (w 0xfbc15f815b00be 0x19fc040848f0782 0x56c1fa8b3f0792 0xfbc03d805f074e)) (q (w 0x123c275807b891e 0x1a8c57483768487 0xe9c5a983ff05ee 0x1a5c0408690857f) (w 0x3c1d382bf131a 0x1ec121808186ae 0x1ee0ad805f091e 0x2fa121c62901dd))) (q (q (w 0x22444c42bf8846 0xfbc12e80570f3a 0x1f9437786f3057e 0xd343804057800e) (w 0x56c379805707ff 0xd34383405780f6 0x10021a6c0070e26 0x10061008569046a)) (q (w 0x1002227c44f10e9 0x202404480bf1656 0x1ec21181dd04ba 0x147a200c15b00ae) (w 0x1004040415582aa 0x15c03d842300be 0x3ec5ce405782b6 0x9fc0b0405f8aa2)))) (q (q (q (w 0x89c568407b850a 0x15e02b87028103 0x56e1ab88ed06e9 0x22421580d30175) (w 0x8ec28f40bb8f06 0x313c13fc5f508a2 0x13943c642858032 0x14440ce882c8803)) (q (w 0x135c1a38b8b0b52 0x13e428644518a9a 0xc0c132882d084e 0x162426b85a70b52) (w 0xa143e1448f8a9a 0xa160e2880906ee 0x7a40f38b4304fd 0x1a3419b427f86ee))) (q (q (w 0x35457482f10622 0x1e0c214837302b6 0xd5c1c880330856 0xd4436d415b8ee2) (w 0xbb2275c2d901aa 0x1e42c1c4190842 0x1bbc37885d1091e 0xf2c1e080070e02)) (q (w 0x1c02247c05702b6 0x161e02b815b0796 0x2c3a2cbcc370721 0x16b22cdcae5182a) (w 0x6f426c815302f6 0x1f940ac85d10986 0x161c1e080070de6 0x77c02b815b00b6))))))) (q (q (q (q (q (q (w 0x1dbc2cd86fc8beb 0x28c1428ae9167e 0xf2c24785870bea 0xe4415d803302b6) (w 0x56e02b83570ee2 0x2992142c3d30de1 0x56c14243d3845a 0x123e14f802e850b)) (q (w 0x7a413f8019189d 0x167c22b8c4e8b0f 0xddc28b81c90032 0x17d61ab81e703d6) (w 0x5b40b280690885 0xc4418d8b99008a 0x7945788c59089e 0x18845ea81c5040e))) (q (q (w 0x2342f385eb0bf6 0xd5c12e85f500ee 0x16ba0b6c033000e 0x94c29482ed09c2) (w 0x2bc43ce84190842 0x89c0ac8589094a 0xdd2103c3c10e5a 0xdda18dc3770b0e)) (q (w 0x1d645ea8375040e 0xd5c1c8803302da 0x56c3b880070e16 0x1922103c057050a) (w 0x285c173851f0b0a 0x792221c2bd0882 0x1d52227c25b01d6 0xa8422784430b36)))) (q (q (q (w 0x2ba40e282bb06ae 0xbb2252c08d0be2 0x43419d84e18832 0x28b425e82ef05b2) (w 0x1c2c14f84a50ea6 0x2343ac82bb000e 0x11044c48442821b 0xb660e28357089e)) (q (w 0x110e5cc82550c91 0x26345b982d90181 0x16c08683730782 0x1d64003870b06ae) (w 0x2ba434b808d0be2 0x81c0e280a30636 0x1dc41c8803302da 0xa140ad805706ae))) (q (q (w 0x4360ed8ac48183 0x35a103c0dd0dad 0x2cac377406980d2 0x56c0038089017e) (w 0xe440b6834c81af 0x30402b877106ae 0x2b4216cc15b050a 0x1014176431b96fe)) (q (w 0x174c20784371186 0xd5c1ba83c10636 0xe440b680bf05b2 0x56c06080570ee2) (w 0x306142835701ae 0x9fc00c825b170d 0x71405187c303ce 0x35c1ba83770182))))) (q (q (q (q (w 0x1dc41c8803302da 0x1c1ab815b050a 0xf2c05d405780ae 0x3060e98ac48177) (w 0x1b4a02bc0570e05 0x35e2588ac50a76 0x5520adc18d0239 0x83410785b904f6)) (q (w 0x24c04c8c6482ab 0x9fe33b82c282db 0x11ec0c8811d0c7a 0x9d42e088810632) (w 0xd5c1c88033000e 0x2d72142c0570ee2 0x15c0ef83f7017e 0xc6e03d8bb885b3))) (q (q (w 0x26411680bf18c9 0x15c1fb82d90126 0x2fc56842d983be 0x6d45e08298869b) (w 0x11042e084e91172 0x16dc08d88e8836b 0x110428f81b504ee 0xbdc053823d00fa)) (q (w 0xf4c0ef411b8786 0x16bc280827c836b 0x8140d2882d15da 0x74c2a687d9007e) (w 0x1bcc380800d00b6 0xf0414f81af0176 0x24c04c878306ee 0x77c11681b50112)))) (q (q (q (w 0xd5c16c83910576 0x11044c4403f80ae 0xb64142803e8177 0x1c143f18ac2807f) (w 0x15c1fb871d000e 0x1f8c53241a5807e 0xddc04480070e0a 0x29920d7c03f06ae)) (q (w 0x6d600387050112 0x261c26184eb0235 0x184c31f805b0066 0xa7c033871d167e) (w 0xaec06b8721057a 0x1f8c0da87830ee2 0x1c1438b83570722 0xfc0d281af000e))) (q (q (w 0xd3c4a0411b80ae 0x1c7406d8b2b0112 0x46c14283ef07ee 0x1c1ab803f0e0a) (w 0x2fc058403f80ae 0x16c1bb811b8112 0x89c02b83f706ae 0x16f45d18294834b)) (q (w 0x1cb41f7894e835f 0x69439680db06e6 0x1bbc02b83f706ae 0x89c56141a5800e) (w 0x15c1fb86f9036b 0xff41fd8c2c840b 0x1cb213ec05707ee 0xfdc0d28205091e)))))) (q (q (q (q (q (w 0x69600386ef00ae 0x22c04685eb18b1 0xdda102c37706e6 0xfc1ab87710b2e) (w 0x1fb406b4299834a 0x2fdc45c85c081af 0xb6412d8af085b3 0x1be216cc2f70cf6)) (q (w 0xaf416c43d38786 0x10b43aa42bd8066 0x79c10a828f0252 0x16ec2e0851704da) (w 0xaf45d483110632 0xbdc1b8898707a6 0x1dc41c88033044e 0x69401f805706ae))) (q (q (w 0x2bc20dac1b50532 0xc6421685c1051e 0xaf615e8ba90622 0xaf216cc48f0531) (w 0xcc1e182f7130e 0xb6439687710722 0x69401f805706ae 0x1dc20dac1b50532)) (q (w 0xd5c1ba81a50b2e 0x6960ef803f036a 0x7a40f3816b01dd 0x147c23c82c282d7) (w 0x83431e85b90cee 0xff41c78155041e 0x63c034829a82ab 0x110a034c275127a)))) (q (q (q (w 0x2ec0dac13904b6 0x18dc0228069023a 0xbcc17f86230bf2 0x17ac2f185e70be2) (w 0xddc102808d0ca2 0x2ee0e28275109a 0x2ec13e8b9b15e1 0xe5405183fd07f6)) (q (w 0x15c0e2800f02aa 0x6941ab803f000e 0x694142805707ee 0x9d403481b48177) (w 0xa8417d82f1038a 0xfec1fe82e7008a 0xdcc02b800707ee 0x17ac31185f10026))) (q (q (w 0x3c04685e30bf2 0xd5c05d83750116 0x694142803f034a 0xfe1e58890800f) (w 0x2ca2022c0070dfd 0x2d1202bc0450a8e 0x2b42034c4c50baa 0xfdc4f180bb81a6)) (q (w 0x1c8c3e289090e3a 0x2ca4391411d800e 0x15c08e8057000e 0x1a42948c54823b) (w 0x15c391811d0e4e 0x3dc26f4057800e 0x8a4110872280d3 0x122a02bc00700ae))))) (q (q (q (q (w 0x48c0a840f789ea 0x10642e4411d8372 0x6962ee8a2082ab 0x2b7446c84df02c1) (w 0x53c0a98199105a 0x6d607d805b097a 0x2a2a0efc4c114f1 0xf409a420585d2)) (q (w 0x53c0fd81991256 0x14c402d84c51602 0x9f62a38a6b0aae 0x11043aa883715fd) (w 0x141416f829f08ba 0x1bec2ab835701b6 0xb4c01e81510172 0x3e44f982bb040a))) (q (q (w 0x15dc25d827d01be 0x29ac02d852d0aae 0x15c1c6836f098a 0x2f1a02bc0450a8e) (w 0xd45b94205898a 0xa162ab8a9e84fb 0x58214cc2770439 0x7e40fa81d501e6)) (q (w 0x2e4069842a857b 0x15da16cc3cb07ee 0x1c39184c50bca 0x16c561871d05b2) (w 0x1c8a16cc0570e4a 0x15c16c8007040a 0x81612f83e680af 0x15a16cc9dd1209)))) (q (q (q (w 0x15e09b80070e22 0xbce26982ab08cd 0xbb217dc283084d 0x123217fc3d907c2) (w 0x6448d438f89ca 0xf9e06a833687a7 0x1dc4107831704f9 0xd3213ec357072a)) (q (w 0xf2c431434d8466 0x2dc0448896881f 0x15c119825d00b6 0x22dc00640578796) (w 0xd361a680448887 0xd3209ac1990269 0x15e380804500ae 0xd361e783c70c21))) (q (q (w 0xd3c0338803005d 0x123e61a842888f3 0x77a252c3470a21 0x8cc3cd41df8466) (w 0xe3e15d838e8977 0x7a4627801906ed 0x76445985b0898b 0xf2441944df842e)) (q (w 0xddc1ba800309d7 0x427544c5898a 0x46e113811a8003 0x55a275c4b11569) (w 0x3dc0b0415784de 0x1ec10f853b03b2 0x162c1a244f58aca 0x15a0d2c1a50daa)))))))) (q (q (q (q (q (q (q (w 0x11202bc0450bb2 0x11b2022c0570976 0x131c350405781ca 0x9d45d540e58b5a) (w 0x1104073845a88db 0x7ac3f8850288b7 0x1616279848c8a03 0x161e58784d90501)) (q (w 0x141a2cbc9090e39 0x40423445b189e6 0x2ba433c45b78566 0x123e1ab8375091e) (w 0x1d8a2dcc5491505 0x13ec24545e596a2 0xf04299884489f7 0x152426887c911ae))) (q (q (w 0x17ee1a78c748beb 0x1c3e184550fe5 0x1616163858488ab 0x15740b0886f09f5) (w 0x137615584dc89f7 0xbb22feca750dfd 0xa0c0b045ff89e6 0x17f42ec86fe8c03)) (q (w 0x181e2798a508bfb 0x142230bc5410dfd 0x185c2fe461d8332 0x16a4263845a8bfb) (w 0x1da424c856d0a56 0x150450485410ec6 0x185e2fe84bf0bb2 0x150430b8a730e4d)))) (q (q (q (w 0x187e24c89708c2f 0x1bf422dc49908b5 0x17642a085a9098e 0x12fc2b6852b0df6) (w 0x18862ec85410bfa 0x8042ad88150add 0x15be25f85d90a82 0x1c5a311c33b05d9)) (q (w 0x2aca2b7c56f104a 0xc9414f8a45015e 0xae41e082ff06e6 0xd3c29585a90b56) (w 0x15bc38e85970ada 0x185c3108721097e 0x15042fe835706de 0x68c30e40af8bb2))) (q (q (w 0x282441887368347 0xc9612980e70a82 0x15041928a090ec5 0x20c43984325897e) (w 0x11b4379456f81ce 0x1cba2b7c2530ade 0xc942b7875d08da 0x2be05785fd144a)) (q (w 0x36c3e088c705fd 0x1bfc05786f0864b 0x10e06a8042815f 0x235c014817b08c9) (w 0x13442a4852b0a5a 0x17642b684b30bb2 0x2be05784b30a92 0x15b6014817308c9))))) (q (q (q (q (w 0xe3a057c0af0dfd 0x2bc377456f8212 0x16ec13888b8815f 0xa0c3cb45978b7e) (w 0x16344dc81608b53 0x2fc21e458d8a66 0x185e2508a368bfb 0x15c62ad822b0ae1)) (q (w 0xc7a30ec3330859 0x160c4ad46218be2 0xdd400083768c4f 0x15c0f24001898a) (w 0x18ae1368baa898b 0x9a2317c1c70c21 0x3840f24639848a 0x2141de836c8c77))) (q (q (w 0x2160ec884304a2 0x8ea128c1d311c5 0x884060423b8b32 0xbce25a82f28183) (w 0x2d3a1b6c4a90b09 0x174c4d543bd844e 0x166624c883c8b0b 0x2cc221dc5d70875)) (q (w 0x89c5bb45d38bba 0x16de2a885b68c87 0x26e22fdc5dd0bf5 0x12a430346478aca) (w 0x193620f883e8c0f 0x279a327c49b1761 0x89c0ac46518ac6 0x6d611681b482b3)))) (q (q (q (w 0x2d22329c40d17c5 0x6fc5c1465b822e 0x176c53a465d8686 0xa0c4d645db8a82) (w 0x19962c4828b0cc3 0x2be05785d91619 0x12ea333c8a10dcd 0x229a057c0af0bb2)) (q (w 0x2bc37f44bb8ab6 0x2a9c17d85c8815f 0x1a9c2d742fb89ee 0x1e7a334c3c1053e) (w 0x5b4564466f896a 0x2c3a0b6c22301b6 0x17442c482630cc2 0x19ce49b87aa84c7))) (q (q (w 0xf940cd83b30b91 0x134425a84510a12 0x235c41684f91442 0x29d21f2c5d10b12) (w 0x4840a844518bb2 0x2b5c132882d084e 0x20b415e46758a9a 0x1c3424b870e857b)) (q (w 0x19a41ba467d935e 0x1c24a83570fe6 0x126c3aa4669815e 0x127437d467f8e16) (w 0x1a3600386ef0d0b 0x1a3e38a849b0ed1 0x2f54348c28f10e1 0xc6421685bb0b82)))))) (q (q (q (q (q (w 0xe4c41b80330622 0x123a34bc35707ee 0xd5c1c9803318c2 0xd5c1fb88370d2e) (w 0x22042b785c0891f 0xc922b7c3f7106e 0x137417643258bba 0x1a6622285490c0e)) (q (w 0x162c34dc60705d9 0x1524581469d8a56 0x2f54000469f89a2 0x11c45b785bb0a2e) (w 0x20dc34b87710066 0x6003835707ee 0xd3c41684f90a0d 0x16242e883e511ae))) (q (q (w 0xce454d43e589a2 0x1a8e13a856e8d43 0x1c0a346c68d015d 0x1c24a856d121a) (w 0x11142688549015e 0x163434f456d8d1a 0x118c14f8b0b105a 0x191c2b284d10a92)) (q (w 0x17442b6458d888a 0x14ac07b456d8e06 0x20b41e081a31442 0x118c14f85f506e6) (w 0x3de2688549088a 0x3dc0d1c5d10e05 0x1c24a83570ada 0x28b207bc68d015e)))) (q (q (q (w 0x10a403b803305e2 0x197c1f783930722 0xdd41b98017053e 0x19fc3478abf0782) (w 0x2bc003835701ee 0x1a6207bc68d0892 0x5ec34f852b0b16 0x1114231829f0c2e)) (q (w 0x125434684d10a92 0x15b60578357000e 0x1c24a86a30de5 0x3dc37c80af06ae) (w 0x11142b680290b1a 0x125434684d10a92 0x3de1ab80af000e 0x3dc37e849b0ddd))) (q (q (w 0xbb207bc0af000e 0x141c1ec83e109ee 0x1254347834f157e 0x17fa2b6c5dd09a2) (w 0x1a74283806b07b2 0x111423182ab069e 0x2bc00384950ada 0x177434684d10a92)) (q (w 0x5ec014406b81ee 0x332014c4450c2e 0xcac13680d3048e 0xcb414a829d02c2) (w 0x6ac0ba819d09fa 0xa41a785fb0a0e 0x17742688549092a 0x17ea066c2530b66))))) (q (q (q (q (w 0x334416834f1526 0x3dc2ee806b0bea 0x12541ab868d09a2 0x123a035c0af000e) (w 0x1c24a83570d46 0x109c42a84fa819b 0x294c1418ae10832 0x16242e88b0f09e2)) (q (w 0x1c24a870301ef 0x243a0cec06b015e 0xa0c213816109b2 0x1c0c2e88b0f14da) (w 0x6760ce852d00d6 0x1c24a812909e9 0xcb606183be8657 0x109e3b184970ed1))) (q (q (w 0x123e38f84970e41 0x2bc00384970df9 0x67427dc6fb09eb 0x15b63d88754833b) (w 0x1fe223cc0db08f1 0x125402d831b044e 0x117a2c6c0070252 0x144c150837315c6)) (q (w 0x2e242de81e305ce 0x6445378b6f0b82 0x2345748b7b127a 0x213422a800f1246) (w 0xd5c066872d04ea 0x1a8c38e40cd88de 0x1a8c39741e38e2e 0xd5c0f180cd0ea6)))) (q (q (q (w 0x4dc2c68007092a 0x336057819d00d6 0x11562ee847900d5 0x117e27a80cd819a) (w 0x441b84731099 0x1c1ab875d0ea6 0x1c066848f08be 0x622a80af033a)) (q (w 0x794340823b14b1 0x1cdc0e2801306e6 0x11bc1ab87f30656 0x20dc5888392819b) (w 0x23437c83f70d46 0xd5c06687f30116 0x185c06f80690892 0x15242688463053e))) (q (q (w 0x1254035844501ee 0x78a066c0af000e 0x3dc06687270656 0x1ac222806906ae) (w 0x2bc00384950002 0x33611380d680d3 0xf84176834f0b61 0x1a42ee81a507b2)) (q (w 0x1ac0578007092a 0x1c0a034c00109a2 0xa7c1b983c1157e 0x1c24a835708c6) (w 0x35e05784d10a92 0x14ec113879d0e05 0x35e000806b01ae 0x1cdc3b78013167d))))))) (q (q (q (q (q (q (w 0xdcc1e08abf0ed2 0x1a400083570fe6 0x22c04686208027 0x1f0c0078a1703ca) (w 0xd5c3b48737038a 0x94c41886f281ef 0x37c07b85d10f56 0x1ac009829f0406)) (q (w 0x1a400084d10a92 0x1442009c0d70df2 0x35e14e81ab10be 0xdda009c0130de1) (w 0xcc5ea8375047a 0xfdc41b86970726 0x80a07bc44906ae 0x94c14f81eb01be))) (q (q (w 0x1ac1ab866906ee 0xe420cec4d10a92 0x16c08d41e388e2 0x46e035820101ee) (w 0x1704239819116f5 0x1df40198275109a 0xd5c1fb883701ee 0x2bc0358137000e)) (q (w 0x45c310813881ef 0x9d442681c5001e 0x46c07b87550e5a 0xd5c0ce808b011a) (w 0x4224806b026e 0x4e378801300d2 0x69417f832700cd 0x4c2ee834f0a0e)))) (q (q (q (w 0x1c24a800109a2 0xaf2000c06b015e 0x1534116805b15be 0x4e044806b0002) (w 0x1dda034c54d0579 0x200416681790a0a 0x1a404c8093001a 0x8b402d8adf105a)) (q (w 0x1fcc14f83750782 0x42a6806b06ae 0x1a402d8ade815f 0x4e00980ae81ef) (w 0x2be37e84970df5 0x1ac0da801309f5 0x24c40b040018002 0x1402009c54d105a))) (q (q (w 0x3b4364406b81ce 0xe4208dcc5f03d6 0x19dc33d8afb0752 0x47e016811e8273) (w 0xf6c0bcc3e305d9 0x16244578780833b 0x140c37d41a58a96 0x79c136889a836b)) (q (w 0x6b44db4203852e 0x66e0cd81608477 0x3f622280fd056d 0x46a11ec3df0de9) (w 0xec208dc277051e 0xade1fd835d0b02 0xa7215ec1c703cd 0xcae12d81eb02ca))))) (q (q (q (q (w 0xea61fb87750add 0x2941078035072d 0xad615a82ec8763 0x26d2228c54108a1) (w 0x115614e829704e2 0x2bb420c842102f1 0x17445878a53140e 0xe4a0bcc55d0b12)) (q (w 0x180c048445f86ba 0xd7c5da44718bc6 0x13d613a83a888f3 0x11c4637835f0725) (w 0x4241c7883686bf 0xfdc40b87750b82 0x42c41d438f84ea 0x232c1c844fb84f6))) (q (q (w 0x436113810c8a03 0x14063ba85010b81 0x24fa281c0db1655 0x94c3594505814a) (w 0x17741ef87c08a23 0x22b45ee456f81b6 0x1acc38d81ea8b1b 0x192c4d845b181ce)) (q (w 0x79400a84708beb 0x15bc37c45ff9012 0x191e11982848c43 0x1774000823d0f81) (w 0x8f600086210e76 0x8f230bc5490c2d 0x4310873b01b6 0x18860e28bdc847b)))) (q (q (q (w 0x297a32fc0950709 0x134415784b5155e 0x72415246698a96 0xd8c1c0467f83d6) (w 0x291a340c54b07b6 0x1284014468d838a 0x29a4363402989a2 0x146446a469789de)) (q (w 0xdf4235469986aa 0xa0e1418a6686fb 0xc8c26c81750a19 0x16241458aec8647) (w 0x116c4628bdc8517 0x22430a445b838a 0x189a235c54b0712 0xc8c4134615940a))) (q (q (w 0xc8e27b856100ba 0x6a2313c40514a5 0x94c543469d8842 0x1a7e2a585ab070a) (w 0x2d02009cb4b0025 0x215c14046a38226 0x1aa613c86488d4f 0x1806533869d0c01)) (q (w 0x2c3c210819d0515 0x16242a586fd14a6 0x136402e86f28d57 0x1762a582530f56) (w 0x5c4da86350be1 0x7ac28e81c70392 0x12740738bdd0d66 0x26b414182ec838f)))))) (q (q (q (q (q (w 0x160c03c81a907b6 0xa0e50285890e42 0xbb41ed841900f1 0x6a332c66514ce) (w 0x452356c15d0376 0x289a06cc09d01b2 0x4561c280b306ca 0x10ac15283c101c9)) (q (w 0x1632072c00116ea 0x16ac3c08253098e 0x16362c480e70a96 0x1dc07282a50a21) (w 0x22434c83930c6a 0x2dd421583c100d6 0x39c24e854b0002 0x3965d2811480d7))) (q (q (w 0x1bba08acba5145d 0x1c0c35584970d46 0x1c5430a8706854b 0x16362c687028a23) (w 0x1084381895b0de5 0x1634210c19d0e06 0xa961528511093a 0x1624533869d0cc1)) (q (w 0x163650286648a23 0x55230ac7150e0a 0x299c49082ed09ca 0x28140bc828b0e42) (w 0x11620aac54b0e4e 0x44c49089d30d2e 0x2c3c141844117da 0x5e624e826d04e6)))) (q (q (q (w 0xa5c069809d01c9 0x267c263825302f2 0x1c0c0aa854b0f02 0x14440ce41558c2a) (w 0x5540bcc6f10e06 0xc8c270895a82ab 0x152c2d587950e2e 0x1c0c2108a050b12)) (q (w 0x27420aac2a502aa 0x20dc23d81910632 0x1dd42e0887f0416 0xfdc4028275014a) (w 0x71e14981c68517 0x21fa152c61906bd 0xb41528b950236 0x1ac0e388470286))) (q (q (w 0x4377849d01ce 0x1bca035c28b07ee 0xf0408ac6f1022a 0xa2c03583f70856) (w 0x1bc406c86f28237 0x1ac08d80d50dae 0x1bec2a581550516 0x9e4262406b8df2)) (q (w 0x3660e2850508f2 0x794282898500ad 0x15e0e2847901b2 0x6e03781810035) (w 0x16ea037c247018d 0x276c2bc8161134a 0xabc23540c791ae 0xe2206cca210a6a))))) (q (q (q (q (w 0xabc2a5890303e6 0x556597850c8237 0x14d408d80d90de1 0x3662688a210f92) (w 0x1bf4210862b14cd 0xa43778703033a 0xa606c81dd0a96 0x152c01487ab0e05)) (q (w 0x18e4037402989a2 0x77400d81bf04d2 0x1b5c03086ad018e 0xcc406980d5033a) (w 0xa41fb84290856 0x3641f183c109a2 0xa40bc80d88053 0xd0c0dd801a80df))) (q (q (w 0x67436b882d00c6 0x224406980d50de2 0x58200dc3e30782 0xd0c03080ff0d5a) (w 0x1bc40ce86d706fa 0x14dc44880d301aa 0x6c46b89db0a66 0xf041f1802900de)) (q (w 0x1ac268854b01b2 0x18d42f4401b8df2 0x14740e4877f002e 0x1acc0738bdd03d6) (w 0x11e4238402980ae 0x2fdc596896880af 0x6dc14b842d16ea 0x18e1fb829d0362)))) (q (q (q (w 0xf52035c2231081 0x19fc359406f9702 0x10b2063c0e717ba 0xb415240d9965a) (w 0x39c62888470286 0x10a406a8686805b 0x42ca806f0856 0x4f431f811e8237)) (q (w 0x13b40718be90d8e 0x74208fc7af111e 0x147c09e807d01d2 0xa408f844108f6) (w 0xe440198291051e 0xa613b87af0726 0xc7c1468c530271 0x10ac13b849d00c6))) (q (q (w 0x10ac1e08115085a 0x1fdc5b787af0052 0xcc0d189870b02 0x46c1ae83910726) (w 0x1bbc24e84230036 0x144c220888e8053 0xbdc22c806381c6 0x1182074c2fd1302)) (q (w 0xbd4178845900c6 0xa40d180e90852 0x108c00d86ef093a 0xa2c01681148053) (w 0x1a4c34a86b7136a 0x165421483c107aa 0xb84377849d0002 0x1744381898705ca))))))))) (q (q (q (q (q (q (q (q (w 0xb601484230036 0xc4418a87a7106d 0x17440148703005a 0x68a014c4230036) (w 0x6c014802d87ee 0xf9c21440298846 0xa437d40638856 0x16ec0ca84ec8053)) (q (w 0xe4c0198ba881d3 0x12d453141158722 0xf045d28a3d152a 0x152c01682af0856) (w 0x6e01484230036 0x24e4025865d05d9 0x14e400681030dae 0x1a04231809d0136))) (q (q (w 0x2a6425a81b30cd2 0xa42a584d1055e 0x20aa00dc01b01aa 0x540c4816504de) (w 0x20240f2829d052e 0x16243814029838a 0xec401482530b56 0xf0423c854b038a)) (q (w 0x47448a40298856 0x8b402d84c3174a 0x116438f402d8026 0xe441aa85190f1e) (w 0xb7c16e829f0576 0x1e04263805b0986 0x46c01687268237 0x10b4198801b0052)))) (q (q (q (w 0x178a014c42b0782 0x1174358872701da 0xd5428c8b650f1e 0xaec1cb8391014a) (w 0x130c16f82dd053e 0xa42e8876300b6 0x10ac5ba83310782 0x11e400d8595085a)) (q (w 0x16ac12985fe8053 0x16240e2854b0002 0xcec0308718805b 0x6c016819d0dae) (w 0x11e406a870301a6 0xb60e283b10052 0x43dd8b5d0de1 0x68c01680d30036))) (q (q (w 0x1bca014c28b0052 0x174421081a502b2 0xb6014801b0e06 0x1a2418f8a1912fd) (w 0x183430785f30c82 0x147c23a888e814b 0x29c03b807d0656 0xe4413b8033014a)) (q (w 0x16043fb8b6f0726 0x3644c3806f06ba 0xce5ba842b085a 0x1bca03ec09d0ce9) (w 0x1fdc034826d0fde 0x1f8c3dd806f0de2 0x3642158b750066 0x6c09b80010b2a))))) (q (q (q (q (w 0x1bca016c02d0052 0xa401680d30102 0x12f416f40298036 0xcc4016c2af00b6) (w 0xbb2019c01b085a 0xb41a48681067a 0x354034c6d7055e 0xa6014801b0066)) (q (w 0x235c1e0825301ad 0x13442c48abf0ba2 0x29613786408103 0xbea053c53909b9) (w 0x8b437840d78986 0x30c0d2816081b3 0xbb41ed8363077e 0x281426181a905f6))) (q (q (w 0x80a061c5890ba2 0x89c2b080b70112 0xa41f780c281db 0xa41fb87030036) (w 0x30e2e880d68053 0xa7206bc6770c79 0x71423c83b117fe 0x2afc4ce8b7d04a6)) (q (w 0x125c237842b0782 0xf6c1b1869e8237 0x1624061811d85da 0x2df40e285d1140a) (w 0x152c08d83ef0102 0xa424a801b026e 0x188c016408188de 0x20424786a507b6)))) (q (q (q (w 0x11bc2d9801b0b2a 0x17445028029092e 0x160c17d811c8103 0x6c3988721038a) (w 0x28142c48029092a 0x2cbc28740c38ba2 0x9b41f7829b0356 0x30c2788b0f14a6)) (q (w 0x162401484950ba2 0xa2c5be40818102 0x1c0a061c46f084e 0x30c019811b87ee) (w 0x1da2019c0810052 0x1c0a08ec7310516 0xa424a81c5071e 0x341b1865e823f))) (q (q (w 0xaa416682c705da 0xf0416f82dd174a 0x16c216842b0662 0x47408f873707ee) (w 0xa424a801b0a96 0x1c8208fc0330102 0x47c38b872709ea 0xcc0408029092a)) (q (w 0x3ec15781b28067 0x47e2e8858c8103 0xa400d80810185 0x3da040c033023e) (w 0x174414140c3813a 0x30e11680c281ef 0x3de0ee826301ed 0x3dc08e80c30035)))))) (q (q (q (q (q (w 0x32a019c0810066 0xd4438c82dd0076 0x20624a8b3b00b6 0x35404080690035) (w 0x6c014803301a6 0xd445004069871a 0x1c0c36b855d09e2 0xa424a828b0346)) (q (w 0x1a401986f301aa 0xbb405389388067 0xb434082db0642 0xb6157854b00b6) (w 0x672034c0fd0199 0x94c02e85ab09ee 0x152c2c485d101da 0x6f4083405d8402))) (q (q (w 0x2540068643077a 0x10ac1e08ba5016e 0x123c02e842707ee 0x89c05d805b092a) (w 0x1f400d80330052 0x125400d822700b6 0xb202ec0290066 0x6c02e8029092a)) (q (w 0x13ac07a831a805b 0x434026805b001a 0xcc0168129044e 0xcc01680c10036) (w 0x6c01680690036 0x6e0198029092a 0x1be2014c09b14c5 0x29ba00dc56f0036)))) (q (q (q (w 0x94c0a2402d8356 0x13603b84708067 0x1e4202ec0d50dad 0xfbc2e0406981aa) (w 0x20627988f680fb 0x5fa053c9f50019 0x574174834709fa 0x3060858bf08177)) (q (w 0x30e20383d70869 0xa61c180290701 0x122c244803d0261 0x3361ec8a4a8197) (w 0x3b620482c50731 0x33207bc5390925 0x102c48e40fd8806 0xf42d1411d8abe))) (q (q (w 0xb1c040411f8f0e 0x98431d40818ac6 0x14d42bc89328273 0x15c1af41458a56) (w 0x5661e282e680af 0x21e1b481db010d 0x1ca20aec3ef0439 0x3320bcc72b0002)) (q (w 0x129c25d40cd880e 0x4cc0058a2282ff 0x14a410c821b033e 0x156c2ef81df0ae2) (w 0x14c00641818456 0x89c094814f077a 0x2f5c053410d821a 0x29e16485631546))))) (q (q (q (q (w 0x19020d1c5df14e9 0xb0448c867112a2 0x187c0b4813c834b 0x72c32040e381c6) (w 0x13bc4b686bd041e 0x28220d2c007034a 0x28220d4c4bf113a 0x1ed20ddc5430972)) (q (w 0x97441841bf8baa 0x7462a289fa838f 0x25120efc4d10c2d 0x174446b41f3858a) (w 0x23460742038b12 0x305a116c1c50116 0xd6c1ba42478116 0x19419480c884d3))) (q (q (w 0xf7446040658736 0x9de43b83748193 0x9e623f8a0f08f9 0x10da141c3c513dd) (w 0x14541ca428b87ae 0x26e04d8386854b 0x2f72170c09d1465 0xf2c3b642e5903a)) (q (w 0x154c04b42e98002 0x5c40b4829c812f 0x25e1b2809685e3 0x10bc2158313066d) (w 0xbee2ef8bae85ef 0x2922188c4031539 0x105c15a4315867e 0xc6e1648c6c856b)))) (q (q (q (w 0x229204dc2b10135 0x175c4bd4323897e 0xf2c248842e866f 0xd0e26d84a4867b) (w 0x227c20b89eb073d 0x27ea1a4c3611512 0x109414d435d8bb2 0x1494591435f8b82)) (q (w 0x72c060437d94ea 0xe0e26986248703 0xbb21c3c5591539 0x19ac1ba43898742) (w 0xf04444438f86e6 0xe7e02a8a26872f 0x106c1d0c55f12b1 0x128404043bd89ee))) (q (q (w 0x3a607485be8103 0x2ac2168c2d114c1 0x8dc5e543bf8ace 0x15ec2df89ff032a) (w 0xf8e2e88a0487ab 0x171c57681a7104d 0x9d453b43e78b12 0x108611987128837)) (q (w 0x5d612281750335 0x66e29285211365 0x3a411b819510c9 0x15ec1fd8b6f043a) (w 0x1594166812e81d3 0x6561b583b4825f 0x4b445e81a7043d 0x23d417641a78aca))))))) (q (q (q (q (q (q (w 0x154422286d1064e 0x84c0fc421f86d6 0x1a6a109c1d3048a 0x8de23484650612) (w 0x159404288eb03da 0xd9429a8551088a 0x122a042c36b06d2 0x20c0428213043e)) (q (w 0x20e2a884450aca 0x17dc47581f1046d 0x14fc12685930496 0x74c22285650106) (w 0x28d40b040838aa2 0x20c2a88445025a 0x5840f88070810b 0x15440e981a70436))) (q (q (w 0x159422280850106 0x11940c181fc80e3 0x582042c55101fe 0x20c0388085034e) (w 0x32038c1d3088a 0x74c22285b711c2 0x1c6251822300e2 0x62c18e83a71045)) (q (w 0xbf414a85bf0b7a 0x974408857b1126 0x2160ec87e68107 0x16c562821502a2) (w 0x436258810d044e 0x432061c0db0185 0x1842086c6ef0252 0xa5c2d2818905ea)))) (q (q (q (w 0x4b6521896b053a 0x35e16180d702b5 0x20820c1c517102d 0x20442cf81af05fa) (w 0x15ec2d083a70af6 0x69e47c821d063a 0x6be26884b51825 0x56e106815b041d)) (q (w 0xd02109c2cf0fe9 0x5a42cf421f8622 0x4c20b4c25f052a 0xcbc2b280390342) (w 0x15c201cc489091a 0x156445442378a8a 0x92e2ea837c848b 0x2b32126c5530f99))) (q (q (w 0x105c1c342c3881a 0xc262a484dc859b 0x35a193c54106b9 0x12d41f24035806a) (w 0x38e24c80e281af 0x1a8a014c54f0051 0x125c3b0435d8932 0xd3c19b43658ece)) (q (w 0x10fc2638aaa86d7 0x97414f83711542 0x1fcc044850286fb 0x1c021c3c02f053e) (w 0xafc21a43a78002 0xafa1dac3c1057f 0xb1c01c43e587de 0xe61a784f30822))))) (q (q (q (q (w 0xf921c1c2ab0705 0xd3c1c781150782 0x30cc2bd8bfb08de 0x5c407443e586ae) (w 0x30cc1f289bf17a6 0x11bc2248357074e 0x2f4c50989ce81d3 0xd5c17183c7137e)) (q (w 0x125401c82ec82e3 0xe61c38445000e 0x142c24581990195 0x32c27887028197) (w 0xe426983830a42 0x11141a78007092a 0x2f4201cc0e9070e 0xbb4269870309e2))) (q (q (w 0x125401c85650c0e 0x3a4222834f000e 0x175c2c786268073 0x3a401c87030197) (w 0x2fec619838e8073 0xf0420382be81d3 0x15ec5fd8c33071e 0xafe1d2834f06ae)) (q (w 0xafc389849b0ecd 0x11240008007070e 0x1f2a15fc7030072 0x1bf2171c4050bae) (w 0xb8c15f43a58936 0x78e0f189fe857f 0x1c4a171c28111f9 0xe43b3849b070e)))) (q (q (q (w 0xb8a1f2c001000e 0xf0448942e38ac2 0xa7c155837305da 0xaec03382d50d1e) (w 0xe41ab839103c6 0x19e00383e5057e 0xafe1f7834f0769 0x219c2bd87ff0d1d)) (q (w 0x12c169830f071e 0xa7c01782d51566 0x5c403382bf06e6 0xd3c24a8357071a) (w 0x1c1f280390892 0xbc01c86fc805f 0x2f4c50a8170805f 0x19f201cc007078e))) (q (q (w 0x19e003802f070e 0xf041c78a0d1095 0x4541f780db086a 0xe42bd8c3317f6) (w 0x11bc1a78357000e 0x1274389411580ce 0x5dc21941718ec2 0x141c15c830b0576)) (q (w 0x179427885d710b2 0xdbc1c38171022a 0x1c24a83570002 0xbe033802f069e) (w 0x14cc42d81990915 0xcfc19740678aba 0x2f605e82b6822b 0x9845ec816f1061)))))) (q (q (q (q (q (w 0x22d415582ec82df 0x1d52040c31b0102 0x1f3a0b8c7530b32 0x1cf20bbc22f0a8e) (w 0xae63a482b78002 0x60611588d30301 0x9f215fc4b31501 0x8bc142427d88e6)) (q (w 0x400d873e845f 0xc3e2b3873085ab 0x2a02145c4070515 0xc34039431b897e) (w 0xc3620f89f080e7 0xd2197c1db0f39 0x2d64491888d08e6 0x22fa01ac0070146))) (q (q (w 0xb245e440a38462 0xd8c1eb878e870f 0x26404984428723 0x74c40343b583a6) (w 0x158c16480f6878f 0xda43c240f78f46 0x101624b897c87cb 0xb9c573861316d5)) (q (w 0xd6628e835906b6 0x1ffa203c1b11415 0x2f045ec4433869e 0xfdc14c44378996) (w 0x11662eb8a4a8533 0x2f8215fc543057d 0x13345e9445d8796 0x2f62230c6bb05ce)))) (q (q (q (w 0x10241cd446985e2 0x11c620689f088d7 0x11ce2bd89111129 0x1672096c12d085d) (w 0xbd61e6842905ea 0xd5428c89e50901 0x11fe13985ee8853 0x120624d89d512c1)) (q (w 0x1d2a246c4e5109d 0xc5c23e448f961e 0x44c0c185bc88fb 0x3b4176418384ea) (w 0x14bc03540ed8622 0x9cc602406b8a4e 0x18b430480911246 0x124600a80ef0c62))) (q (q (w 0xada02bc3b100ad 0x7341c042b78036 0x74c1118ac68703 0x45c32d81968763) (w 0x128613d818f09d2 0x13a408b893d032d 0x251a08bc27b031e 0xbe4508418f84b2)) (q (w 0x1694252c457032f 0x2341b98af7087e 0xf2c44a88970a2a 0x105454e44b1838a) (w 0xf740c944b38abe 0xb8a262c09d0327 0xbc3a242e38816 0xbc37a44dd8ea2))))) (q (q (q (q (w 0x12d451f44eb8dee 0x13be01b821489db 0x1cfa201c4031495 0x1bd227bc74b005e) (w 0x2dd403745038796 0x141616a874a80df 0x1d221a4c5670691 0xf345ed42b7856e)) (q (w 0x144635082ec8a0f 0x115611d831f08a9 0x10d228cc25f0c95 0x1bda10fc40d043e) (w 0xb9229bc6f50002 0x6022b7c5b10782 0x177c2e785570f26 0x60637984a70df2))) (q (q (w 0x15c6379822b11a1 0x11ca0bfc17f0de5 0x6042a286f50a8e 0x15c42ec870102fe) (w 0x5fe2b885d50e06 0x60625785df10f5 0x11ce1188547117d 0x1c022b8c1c510a1)) (q (w 0x8ba2c1c001163a 0x12b4443422f8a8e 0xfc422f44ad8aae 0x16362a28a3a88bf) (w 0x20442ef85030e75 0x12bc2ab825d110e 0x16c625782330aee 0x16c42dbc0d10e05)))) (q (q (q (w 0x8bc37845b18466 0x2b043a145b18b62 0x12b611985b1095a 0x16c62bd835714b1) (w 0x9742d8844b1061 0x1abc3418a588897 0x15a4022844b093e 0xd5c0bf813708de)) (q (w 0x8cc06887030af6 0x1140bb86f0808b 0x12b42ab81810e8e 0x1c042a08646808b) (w 0x20442db4045808a 0xf2c11786f104ba 0x8cc14285410e02 0x8b2022c045095a))) (q (q (w 0x21340f480d18062 0x5de0e28275150a 0x60613a807d0731 0x82a116c109102d) (w 0x3460e2820d01a2 0xa1642681090ca1 0x191c2928b230e05 0x155c116848a8733)) (q (w 0x12bc3238525038a 0x27f2116c17f0732 0x6042438b9700fa 0x9d411684e509fe) (w 0x191c2bb85270732 0x155c11786f10466 0x11602284af02fe 0x1f610683810421)))))))) (q (q (q (q (q (q (q (w 0x92c0bf82750e05 0x8b623986f08303 0x155c4548c0d0de1 0x5fc022870b0302) (w 0x22a4378422f894e 0x155c253822f04ba 0x8ce2288700845f 0x974606422f845e)) (q (w 0x6042ed87010703 0x234a1ccc22f02fe 0x8bc2b483990f72 0x1bc42a381a28733) (w 0xe020d1c22f0732 0x92c381422f84ea 0x68e0d1817f1146 0x68c3a485430145))) (q (q (w 0x2c8c11787028147 0x111405186f102fe 0x1140d187090e92 0x714022870917ba) (w 0x28e116825d02fe 0x28a116c8351125 0x129c12240a38346 0xe0437740a38146)) (q (w 0x1140c080a30de2 0x106c36f404582fe 0x11602282328147 0xcb20bfc26f08fd) (w 0x1bc20c0c367082e 0x304416941a38c9a 0x1674229838e8467 0x83a125c35717f6)))) (q (q (q (w 0x5c125851704fa 0x11742c18035111a 0x1bc201ac3cb000e 0x11a45fb4025804a) (w 0xa615780288497 0xc5213ec4a906d5 0x2a5c2e242d38812 0x107c16c431589f2)) (q (w 0xcb612e889685b3 0x79a0ebc1d70de1 0xa740c4832b0c5e 0xf14215432b852e) (w 0x7462ef81d086cf 0xa7444981650471 0x1bc211cc25b05e2 0x8c437840f381e6))) (q (q (w 0x7de0fb86f08463 0x1bc20fdc1fb0de1 0x7e437841ff83fe 0x89611286f083f3) (w 0x1bc204ec09d0de1 0x7d437841fd83fa 0x2860ee80a083eb 0x1bc2049c0930de1)) (q (w 0x7bc37840998132 0x7c60f886f083df 0x1bc2178c5470de1 0x154c378436b8a9a) (w 0xe3e2a886f08703 0x1bc207cc0f90de1 0x88c37842218442 0x74e0e986f08447))))) (q (q (q (q (w 0x1bc20eac1d50de1 0x3ec378426584ca 0x3fe07f86f081f7 0x8d2080c1010de1) (w 0x774081423583ba 0x41e0ee81068207 0x1bc20f6c1ed0de1 0x21b4378426784ce)) (q (w 0xf1642086f08733 0x1bc2204c8ff0de1 0x9ac378441790fa 0x112e41686f084d7) (w 0x1bc2228c8d90de1 0x26ec378445391b6 0x27e04f86f088d3 0x1bc2239ca950de1))) (q (q (w 0x2a94378447f95b2 0x122e2fb86f0890f 0x1bc224fc9ed0de1 0x2d8c37844a79632) (w 0x2e0ee800a895b 0x1bc2257c8e50de1 0x1fec378425184a2 0x1e603c86f089ff)) (q (w 0x1bc202fc05f0de1 0x5b437841cf839e 0x149e58486f082db 0x1bc2131c2630de1) (w 0x4c37840d781ae 0x15060ee8a5a8027 0x1bc2122c2450de1 0x25c37842e185c2)))) (q (q (q (w 0x93612686f0812f 0x1bc2038c0710de1 0xf1c37843918722 0xed61da86f0878f) (w 0x1bc21d8c3b10de1 0x1314378406b80d6 0xa60ee8028898b 0x77615187fd1685)) (q (w 0xa8e3a080450e7d 0xf4e04683d303d5 0xa8e15180010e95 0x14622a1c40b1489) (w 0x88c0ff451984ae 0x151e1658a3883ff 0x14842a38ba51015 0x151e0c983610f52))) (q (q (w 0x2e9404a87ad0019 0x148407640958a8e 0x151c1b08095070a 0x3b63618808812b) (w 0x2541eb83dd0711 0xf641f089ea812b 0x82c28d89348713 0xf76178831a87b3)) (q (w 0x157c2c784150b85 0x1ae0358b8e8a43 0x1bfa1ecc11307b1 0x12d4231454789d6) (w 0xd62231c2ab09a6 0xd661ba837b05f2 0x90a269c25d0add 0x234068883102fe)))))) (q (q (q (q (q (w 0x222c0ba85088487 0x9741be8aea8a9b 0x7e21bec3cb065a 0xe7c36541f983ae) (w 0x12d401445519532 0x154e18186228053 0xa6014855106c6 0xb6c182832105d9)) (q (w 0xabc2a784bd0f42 0x2a641cf83630a72 0x11ca014c0290aa2 0xd8c2a880290aa6) (w 0xc162518a8e8053 0x8ca16fca2705bd 0xb2c37c842f01a6 0xc1416d83b3076e))) (q (q (w 0xcc41e0804b05da 0xcec1a78b370606 0x153c04d84b505be 0x3415780291532) (w 0x153c54c80290136 0x8ce408875a8053 0x119a157c52d1389 0x11ec41b42db9436)) (q (w 0x92e125829685bf 0xd9a182c5d714b9 0x95415e432187e6 0x5960b28830857b) (w 0x9e21b1c31308c1 0x16f432085130ce2 0xc41c542799352 0x2bdc12140319076)))) (q (q (q (w 0x90e12e832d038a 0x9121b3c8a3074d 0x21ac0fe42458972 0x2a842418aea8767) (w 0x7721f9c3cb04ba 0xfd401a41dd811a 0xe9c2c18b670ee2 0xf861f087e8806b)) (q (w 0x29211fc031047d 0x56c1c5863704e6 0x2960e2800500ee 0x1bba0adc55f05b1) (w 0x9d4041405f80be 0x9ec0b786a885b3 0x11864f4872884f7 0x1d42239c5030e01))) (q (q (w 0x1d1223dc7450002 0xbc395448386fa 0xbb225cc72d0e52 0x252c4db44bd88c6) (w 0x19ec173824b0a32 0x15ec06a83350642 0x54e0a986ee8497 0x7ea07dc0fb0ddd)) (q (w 0x7e20fdc09303ae 0x15405b41f98126 0x11741d342e78132 0x140e24d800688bb) (w 0x1cba024c0490ddd 0x53c37745198052 0x153e551800c829f 0x8b22a8c2af1315))))) (q (q (q (q (w 0x6c4325422d81ce 0x2f0c14b829d04e2 0xc742fa45538476 0x145c43f8a7b063b) (w 0x13600a804c8aaf 0x1b7a2d8c38b0062 0x16de37086e9005e 0x16f611180d3156d)) (q (w 0x88c2de847f1591 0x13c02e86f88b7b 0x88c06980990162 0x16f437c404f8b7a) (w 0x341118ab68b7b 0x13e02780d30126 0x34c058805900b9 0x13e11185bd009e))) (q (q (w 0x19ca1f0c5dd07c1 0x6c0bc45bd8b12 0x152433745c38e56 0x263c19089cc8b9f) (w 0x130e26186ee8643 0xa8a0c0c5930301 0xfc1d342a38a0a 0x164e4f183a6807f)) (q (w 0xed206bc02901ad 0x175c17143b58446 0xe601c83a685c7 0x153210fc567043d) (w 0x1edc2bb454d8ba2 0x130626086ee8aef 0x1bba0dec1bd0ddd 0x3cc37740f581ea)))) (q (q (q (w 0x12de25b86ee81e7 0x1bba255c4ab0ddd 0x70437742298452 0x6e60dc86ee8383) (w 0x1bba0a3c1470ddd 0x14c377405b80b6 0x3e607c86ee80a7 0x1bba113c2270ddd)) (q (w 0x48437742218442 0x48e09186ee8243 0x1bba092c1250ddd 0x52437741298252) (w 0x49e09386ee8293 0x1bba06cc0d90ddd 0x544377414b8296 0x5360a686ee82a3))) (q (q (w 0x4ca098c1370261 0x4dc0824133826e 0x40e09b8102820b 0x54a09bc1370469) (w 0x4c2055c0ab015a 0x88c17040ad833e 0x130453c423583a6 0x147431a42e18f6e)) (q (w 0x2c4a063c1e5018e 0x6442ab45558aaa 0x155e10682110396 0xa0e141884b049d) (w 0x9d453d8c3d0aad 0x16c0a745578af6 0xd3c4eb45db844e 0x159c113821a8bc7))))))) (q (q (q (q (q (q (w 0x7f61c081fc8bcb 0x5822f4c1270019 0x3ba2fbc1bd0372 0x17bc05486290006) (w 0xc7c12a825b0be6 0x83408c81e703d2 0x3be0e2820b01a2 0xb7208cc3cb1541)) (q (w 0x14020f4c05b0986 0x85410d826d0a76 0x32106c5650252 0x21a04bc49f012e) (w 0xee41dd853f06fe 0x28e422381db13d6 0xaa44cc839d001a 0xd844e385670562))) (q (q (w 0xaa624e84d2810f 0xefc3eb82870265 0x12c0068aa303b6 0xa1e05b805500b6) (w 0x2522158cb6d0265 0x24d4272851b103e 0x15da0c3c113030e 0x25a1bfc4c10baa)) (q (w 0x2ec0814087810e 0x5440ec85f6812f 0x206205dc2270bca 0x15da155c2ab096a) (w 0x7d21dcc5d90982 0x15ca07cc09901f2 0xa404343bb8982 0x1f42043c361138e)))) (q (q (q (w 0x8a41dd44d386d2 0x1b40be81068777 0x70401d803d029a 0x260048351008e) (w 0x203201dc19f0265 0x2d4023c0b90092 0x54c09a814e80db 0x86c0428150816b)) (q (w 0x4840b04085842a 0x23ec14081d9042a 0x6400b87c2820f 0xe5418b83928033) (w 0x4d626088528267 0x1240bec085029d 0x13042aa41c1824e 0x15142ad83ba83b3))) (q (q (w 0xe4e22285ce862f 0x169c22583030629 0xdac2c484d70b7a 0x58407981528607) (w 0xd9201bc123006e 0x44c41c41238052 0xc560db864e82c3 0x119a035c3b500d5)) (q (w 0x321b2c4b701f6 0xfaa1cac6cf1522 0x1f4455982ad153a 0x102c26181e900b6) (w 0xab61f2834f0abe 0xcdc033c85700cd 0xdc0a5433789e2 0x13c43bc83a2806f))))) (q (q (q (q (w 0x136c28643a38816 0xe8c16782ed0696 0xa2c20882ec8747 0x124029800c8517) (w 0x21407a85e88777 0x3d60798398810b 0x17a21ccc0930789 0xe641e284ff0132)) (q (w 0xf1a04cc0d90ac2 0x3d21f5c221024e 0x3d61b5822104ce 0x99e39480070e55) (w 0x90a208c26d01a1 0x262121c3f30796 0x89c05c4099871e 0xf9c2c282fe89ff))) (q (q (w 0xf9e2af840b0bae 0x14061f9837d0e5d 0x6f4055832f0109 0x13fc14381070986) (w 0x16c2af86f3044e 0x27ac0de8342810b 0x130c3e3815b0966 0xe3412187010ba2)) (q (w 0xbb2042c6f9010a 0xab2055c1f30966 0x175c52581e90712 0x216042840b069e) (w 0xbfa083c34f0909 0x21437a4243877a 0xa1e00386f6810b 0x4643b782f91065)))) (q (q (q (w 0xe9c1ab803908ba 0x1d22156c3d30dee 0x9741d387010406 0x125c156832f84a6) (w 0xfcc1be875c855b 0x1be415682a30ece 0x13ac04284c3050e 0x109457b4085810a)) (q (w 0x132455042398472 0x21604286f4855b 0x714248823900ad 0x8e62b881c7002a) (w 0x1f1c3ef82e709a5 0x68c38042e781b2 0xb9e04282e68347 0x1ac46e4343850e))) (q (q (w 0xeca035c40b0abe 0x119c232829f0a76 0xece2638389871e 0x2c921e9c2bb0801) (w 0xb6a200c3cb10ee 0x1d2216dc879053e 0x5c01a4465892e 0xd601c845d0b06)) (q (w 0x2df401a84650e95 0x6e40a9445d8ada 0x141406b846488cf 0x94c16d40018002) (w 0x11cc2fb81d503ee 0x16c37c80d902a6 0x12541c780fb0e02 0x26405740d788ba)))))) (w 0xd0c042800101ae 0x15a4173854705ce 0x18dea 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1148544363044741160),(3,66527433515093),(4,70126109906042825508036648),(5,116558232870965),(7,391858251249393671),(9,1153060607593136180),(12,37936842579973),(13,139102516093015),(16,13221953669),(17,66800826099900788803485832),(18,9002857885867223064628),(20,1876181),(22,97315302375479),(23,123703179010133),(24,34088551882759),(25,12684894270),(26,36573585103552732704702504),(27,574460400068223070638363279400),(28,66526561099861),(29,1035932928863944745),(31,572010484829167648),(33,9740317738225044078596),(34,2040039),(35,959367886438309928),(36,9195020328),(38,378322711207911430),(39,12281348129),(40,112713230590085),(41,9195003944),(43,28412966872745219692077060),(45,1122344),(46,9664471073),(47,1031427681042202664),(49,12396648918379894784076),(50,8191322730618191741062),(51,633902378396452642630600884401),(52,53330340814865),(53,1148541614467506228),(54,117110337699880),(55,307038449662306733038871625760),(56,127008962437172),(57,66800826302577616448790664),(60,1148557008100360244),(61,12819292332),(62,2287643987311497232388),(64,127008962781399),(65,572025878998401077),(67,118211795673140),(73,10000425012),(74,15101255893),(75,628943666140936430689460854825),(77,134154714497157),(78,14295408692),(79,117112082309172),(80,954845044417790005),(81,64078381673879059237888041),(82,30829637780736124196659219),(83,8560329699926749085863),(85,17114521804),(86,860287595594170409),(90,574473698252265853157117050920),(93,8560257624737571733544),(94,85233956170207278378991634),(95,1319008),(96,17531453724441157293981700),(97,123709756711120),(98,119859586490514),(99,2109620688964945342835172097466404),(100,1153045213960839328),(101,140203236532443),(102,140754468741339),(104,3173222820734921252885),(108,12415565864),(113,463926289976598566),(114,1098999269652955284),(116,2576175541549510750351607013744722),(118,138542156521492),(119,2089335803179020477182021611143208),(121,95118829191208),(122,1139511322648936488),(123,130857387614374),(124,846777893941313576),(125,125905154768936),(126,1153060607929049303),(127,125905692565556),(128,125905155432500),(129,774709854475821097),(130,1026915284114505769),(131,123709823836320),(134,15503646760),(138,8781663611061588770958),(139,572013781216280623),(140,563009333559468085),(141,139644487065687),(142,1148557008301646014),(143,140203236565127),(144,100617059360808),(145,9298194958170220077161),(146,127005338427432),(147,100616522227752),(148,127005875298344),(149,563007134804648013),(150,37782510945688110338900000),(151,1044962122311065735),(152,819750800901324841),(153,47834259382294),(154,1121531561441165352),(155,1116994424627699753),(156,562979093835259945),(162,138003138732094),(163,97317853143080),(164,128104178720808),(165,8560118009300832780328),(166,8560081975006121230376),(167,8560118003803140194344),(168,8560118009300832550952),(169,8560118009300698333224),(170,77380034168461628520775712),(171,222105577119788),(172,15053106167432971141196),(173,140754602877100),(174,122604070346814),(175,100064081952862),(176,4058752127206357917737),(178,270246217769164845),(180,68727664525357),(181,88255274419400942389723140),(182,15100993588),(183,572025875844210733),(184,69521647351997886754103337),(186,12819341489),(187,4685860351023115575332),(188,1139528367697477686),(190,74357498024312843367677992),(191,213859239911468),(192,120960977658043),(193,572017632728244265),(195,5172633486054134205238603736866857),(199,68725651234869),(201,123709353992340),(202,74357940935342691024519315),(203,490947339595644932),(205,140204176105638),(206,139103053717710),(209,140202161963060),(210,772468305686171296656277982380905747113042722044642639876),(211,572025878998401084),(212,17114800343),(215,139103590695076),(217,139103590449316),(218,8412201743549473300500),(220,11879702568),(221,17114800357),(222,11879686184),(223,17114800312),(224,9076843020546001133608),(227,68723168157732),(231,1112492474402766900),(232,136905708282069),(233,12282388532),(235,12013690932),(236,1148554810553204776),(238,55531041890309),(239,139103724937380),(240,110016861721360227189096492),(241,38388006931717495716503634),(244,13960265768),(246,103916265316404),(247,103916265185332),(248,101715899752500),(249,1761487),(250,846777896022474804),(252,1098981675520647220),(253,1098979475155214388),(254,7859159749997756579892),(255,135252682399796),(257,140204712960188),(258,68726255484973),(259,15100813328),(262,69822255308792517060386856),(265,127008694264015),(266,104465954168998),(267,8523251547150365376678),(270,69827377741886),(271,8302025743297101955217),(272,101717106917416),(273,12416639028),(274,136901614297140),(275,12416639016),(276,136901614297128),(278,4612172464368526991401),(279,572025875844210729),(280,16711622708),(281,9371954864486903152700),(282,117110606323764),(283,140754200207543),(284,309515236545895644104562745384),(285,69822142816288),(286,16979329111),(287,2068959301668795535373010177687591),(288,1153061709118496958),(289,1148557008301695191),(290,136904567349300),(291,1787975784867209222),(292,123709689569486),(293,572025878662987793),(294,959370087072161844),(295,4649007398023202455628),(296,125906363392052),(305,140204712976436),(306,139100906020916),(307,7896161326732369788982),(308,50583239294995),(309,76171329507118304111788084),(315,563000536660934676),(316,2576138397908276654113774499119148),(317,14905541237433698803765),(318,140203236532400),(319,1824013929413140486),(320,140200551833772),(321,309517654397570906560058212428),(322,574474001885821943895132921909),(323,117655865196629),(325,9445746398265291145376),(332,572025878663061551),(337,1139537163924963430),(338,67625804152854),(340,7858875991880922210345),(341,15369609352),(342,563005484933161013),(343,1148548762098712766),(344,8486502191232848289833),(346,8449613206687674122437),(347,1139536064412590180),(348,1139536064413335652),(350,3959857172),(351,136904567431383),(353,123709488275639),(358,16711901399),(360,127008023134343),(361,1121520017039089871),(362,1139537157682937943),(364,572025878998343733),(365,70126146885093315647807548),(367,38387490413872933589631015),(368,16711950376),(369,1148541614467506348),(370,4612140932571314167849),(372,9371513496330056687701),(373,138553499295956),(376,16712114228),(377,15369609380),(378,563017030140936269),(379,12396648917279309037584),(381,136904567431352),(383,139103322218702),(384,127557107761288),(385,9445881522749001277492),(386,140202833731774),(387,1098995421161300116),(388,1139538264443338957),(390,17114652887),(391,1112515566226948150),(392,135255031505111),(394,4464575966838652018696),(395,136903493345320),(397,136905574064343),(398,4095636603756207259692),(399,222105442885678),(400,2576175541549400078886664677982240),(401,16980582615),(402,2072801),(403,16980582646),(405,27203708975711215706963988),(406,68725651185684),(407,9408803302893414752309),(410,563003284902903825),(411,77380661425344924375326928),(414,563003285440143392),(416,123709689569425),(418,15101280465),(420,139102651064503),(422,37782363340203724858834988),(428,2576135918400793430707230954848276),(430,463926290647785513),(431,4685968444013792444464),(433,1010196854678509964920586076204),(434,1062975419294580776),(435,572010484829167671),(437,16980549684),(438,15503843494),(446,8560320643241886785589),(447,17114800168),(448,16443416628),(449,134155922612429),(451,1044962121573073041),(452,584377824689692690899568074804),(453,34088551882774),(455,16443547700),(456,123709756710964),(457,139103724937412),(458,125909182636178),(459,122610378350624),(460,9076897063741529677876),(461,14899929286),(463,1196169),(464,1148557009174118615),(465,5192928279894472848732961946075309),(466,126451958226985),(467,8322211925),(468,70126220505421030774784055),(469,382836208453361669),(470,52232909922324),(471,1318928),(472,117110270623796),(473,574473396168303807056684163124),(474,1107994922022248500),(476,16980582440),(477,9799016488),(478,140204712845519),(479,968375087236694163),(482,9076897063741529686068),(483,968375087236694068),(488,3542193746401240399948),(489,1076469719328677989),(490,38388006882170751916015677),(492,3837386676580274069545),(494,136904298913844),(496,139103322087612),(497,140204712829133),(498,140202833797267),(499,1148557009576796375),(500,76171329655755785862004884),(501,968374534258720808),(502,4021840609816753848364),(505,563005485268770869),(511,140202833535100),(512,563003285440004116),(513,1153045214430716119),(514,544994935452770372),(515,68722496970784),(516,17114259508),(519,572025878663045173),(520,7047043592457938182165),(523,9002839868169843277876),(525,572010482681323537),(528,1135044007711178792),(531,9371981942711529709673),(532,74357129228999522687541286),(537,2089185),(539,4686036001857030864941),(541,140202833797265),(543,563000534983155748),(545,74356280539203979342659716),(549,139100905914420),(551,55528894382125),(552,1022420481855488052),(553,1022418281489924148),(554,1819524072003149856),(556,140202833854684),(557,5192923331761572231898179614187561),(559,53332421566486),(560,9298113876332685008950),(561,134155788370125),(563,8560118008750942519336),(564,140204712501300),(565,123709488226502),(566,572013781216305193),(568,15503990999),(569,138552692973661),(572,51682885427219),(573,1144053407936053374),(574,4058752127208774164559),(575,10000318516),(576,67103315660587294345584681),(577,628943666104074446298487201845),(579,9003038029852318007348),(581,945840594076459060),(582,77379812681405018284089436),(583,9408979005958091751510),(591,118211795263540),(592,4685941425712012869679),(594,490930295487635460),(595,1121523864859607092),(597,15638257704),(598,101165808377908),(599,135252212572212),(600,4612122914324514005045),(603,15638241320),(604,7896161326732369723446),(605,136905574121655),(606,1099004218328170702),(608,16712015912),(609,1908776),(610,123709353992244),(622,9371959417022582866041),(623,631419546256333135841051639974),(624,140202699505868),(625,77380550686333686760472748),(629,123709421158521),(630,1153051262348697776),(631,855785096552194183),(634,8560329651540653170743),(635,8486515701484524347494),(637,571987392802971689),(640,70124412715494607849701429),(641,544992185599828009),(642,1139537163924217958),(643,314474553005990655443782287404),(648,1013430877068820640),(652,117110202990646),(656,1153061708313092311),(659,140754200363060),(667,16980295892),(672,1116992773884641333),(673,1153061707440644256),(675,136354543091924),(678,77078356160950272977076413),(679,127008022511748),(680,9408911461311678439614),(681,1842042070140002336),(683,4686036000757518884886),(693,1157562009875103927),(695,64379912048927321551708201),(696,68723168157716),(698,9445746397715198877729),(705,53332153114644),(707,1148557009107083447),(710,1121517267924459716),(712,113260906021007),(713,436900846740611104),(715,38387896242240906133602348),(716,463926291520200745),(717,9408979015304477073461),(721,140203236565158),(724,17114325164),(726,1153060608667254972),(728,3099332257800228478997),(731,9150598488138068394000),(732,1139538264443338916),(737,1139528365683712054),(740,1153061708313116862),(741,1148554809748152533),(745,1139538264174731440),(749,1044935730005311528),(753,1044962122244219016),(755,216055242866692),(757,218254266122244),(758,954831848667357237),(759,213858904293420),(760,222652312633348),(761,3318039),(762,4095636594410358423596),(763,12483698728),(765,139103590686896),(766,1153045214430625888),(768,140754602811564),(770,3252501),(771,135255434215631),(773,3350805),(776,3320765255823988736044),(777,3350807),(780,468400752277233669),(781,3318043),(782,436900846203306001),(784,454896551404675113),(786,1099008066954502340),(790,3252517),(793,3350821),(802,217707194990636),(804,222105241501740),(805,224854020571180),(807,4464575966839121977352),(809,127008694263992),(810,4575067281746565644332),(811,1008875592206434356),(812,468412297619251205),(813,468430989786751023),(819,126456186060816),(829,222657145061452),(834,125352446599209),(837,3318097),(838,463901001746030614),(840,553977392339886100),(851,77380661366798127675728055),(857,3837377668281373466665),(864,15503990919),(865,16911933493),(871,15369773189),(952,51682885672982),(953,68726255427661),(954,69825297276990),(957,67624126308374),(963,140203236565190),(964,1067469668241670228),(965,15101001864),(977,15503909074),(978,135256373731543),(981,9445881522748867313852),(986,17181909176),(987,16711622696),(991,387322213545590788),(992,140752589652128),(1000,118210855846020),(1001,1121523864993988743),(1002,1121517267924459668),(1005,140202833862860),(1006,31131979875570177766735876),(1007,17114521810),(1008,1139531666433941652),(1013,135254360342663),(1018,15101255878),(1019,69825498669118),(1028,32989040254996),(1030,14295408774),(1031,1212561),(1032,69827377725500),(1033,1121512867863625780),(1035,69822679760934),(1037,127557644689544),(1042,4685936918815998140457),(1043,9445881522749001547998),(1048,32989040255012),(1049,3689754181594427990020),(1051,572010484829143110),(1053,34088551882790),(1059,3837377660034230853670),(1061,69827377856604),(1062,69822679785510),(1065,1121531562716471480),(1067,1153052362061512877),(1068,77380550686333686760734924),(1069,140204578291884),(1070,16510574807),(1072,572010484829167686),(1073,69827377725493),(1075,563017029335531597),(1076,9076653869361651892396),(1081,68726725247027),(1083,68725651431484),(1084,563000536661000252),(1088,572008833883758630),(1089,69827377741879),(1090,1148553160883396798),(1097,68727664902197),(1098,563017030140862524),(1099,563000534983155732),(1104,1507473),(1105,572025878663061559),(1109,8302025743298712887456),(1112,1153061707843215536),(1116,38387490413869084560539692),(1124,1153045214095081632),(1126,12349341829),(1127,16711983287),(1134,140202833797318),(1135,127008962699430),(1143,544992186539229222),(1144,127008694124680),(1145,9335174021313602404500),(1148,69827377872958),(1150,9445881518899099844780),(1155,1121523864994226360),(1163,69825297080375),(1167,4058752127208773836841),(1168,495452590638030889),(1170,53332421550148),(1171,572010485097603104),(1172,140204712845502),(1173,8560316187477793742984),(1181,14967038156),(1186,14430101702),(1190,69825296998447),(1194,127008492937429),(1197,1153061709319749815),(1198,1148557008100319422),(1200,4685941425713019543593),(1203,68725651152941),(1205,8389361723),(1206,468430992672219143),(1210,3837386691975785865248),(1211,1153061709319692471),(1212,1135029716073300092),(1219,8523595835),(1221,140203236540631),(1224,1004420926618452022),(1225,108312969494662),(1227,1148555359436914878),(1228,15503909077),(1233,64984448745712030623129641),(1235,572024229395554366),(1239,1035953266741813289),(1242,222105241526313),(1246,1157564204669730870),(1247,68725584339004),(1248,4648863265240792809516),(1249,140203236507863),(1251,118211594346631),(1252,140202162692231),(1257,463926292258414633),(1260,1786065),(1263,1824027674583752780),(1264,70126220825214540153864254),(1269,119861197504711),(1272,15503966423),(1273,8560316187477793636484),(1275,136905708437688),(1276,3837386668332997222436),(1279,69827377872990),(1281,9408974512256620175567),(1291,56628540227631),(1294,140202431144134),(1300,136904567349432),(1312,563003285842878496),(1313,68725651120160),(1314,140752589668512),(1317,140752589668572),(1321,1153061709118496990),(1323,17114521813),(1335,69823015346224),(1336,17181712591),(1337,17114800372),(1339,53330475032593),(1341,69827176546359),(1342,136904097587413),(1343,1108013066111991944),(1346,69822679785494),(1348,139102651064525),(1350,1044953324808372359),(1361,15503909011),(1364,81922005327925),(1371,12349341831),(1374,968378385771675814),(1375,140204712960220),(1380,15101001876),(1381,136904768659639),(1383,9335178535360133562461),(1389,633902377325937933076073472041),(1397,563003285440069692),(1402,563000534983090213),(1403,563000534513369133),(1404,391858251249369095),(1406,101165003055240),(1410,140203236565207),(1411,139104932864184),(1415,140204712976574),(1418,1130538761300140230),(1419,77078097870495646521802942),(1421,572025879535558743),(1426,563003285440184340),(1431,114905475432480),(1434,544996034964398118),(1438,454893802491289620),(1439,1837521980522930254),(1443,33539064520742),(1456,14315123789751604518916),(1459,3209981195393813356548),(1460,68727664771117),(1461,10256777048639016419346),(1468,1157562007659970644),(1470,8486529194685113376822),(1477,1153060608801571021),(1479,122060220809399),(1480,122060220588179),(1481,9445872504003733618864),(1482,454892702778335252),(1487,234199826416320516),(1493,463904850171043881),(1501,12349145109),(1502,454910295165779973),(1503,4685941425714160394281),(1506,29319882602901320837275694),(1511,3173087706696638316548),(1513,68726725238869),(1516,69827377856572),(1518,454896551270432809),(1522,572024229798355023),(1523,139647909871632),(1525,3837377684775725506565),(1531,222109872152620),(1532,982955826473883111824445194263),(1536,554003234286264358),(1540,468430992672546863),(1541,1148555359436857534),(1542,279256165937225769),(1553,29140078370836),(1563,3136266277794537988117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf60a7803d0169 0xeca042c41505d9 0xa0426f409984a6 0x89c2ed815102e6) (w 0x2be09484ab00b6 0x1eaa06bc2c911b9 0x15742e885870a9a 0x28744ec41d589e2)) (q (w 0x13c407b84ab014e 0x44c585390592 0x4a40cd81d4814f 0xb1c270419b8956) (w 0x2e2c0cd872b0b36 0xe9c38085d1104e 0x425584f10aba 0x12ac05785008337))) (q (q (w 0x66c12e86f90962 0x1712057c0a70002 0xd3c19b88570b52 0x2bc2eb84f10aba) (w 0xbb2057c0010956 0xef42e883030a42 0x6e409281508337 0xa2410b41258956)) (q (w 0x1bcc0e982210252 0x1bda0a8c0af0002 0x29c0578151006a 0x35c27540358df2) (w 0x180a01ac0350002 0x5404885b102fe 0x15c411c80eb014a 0xd437a4091838e)))) (q (q (q (w 0xaec58a85c6806b 0x157c5d58adb04da 0x14d415d8186814b 0x29e2af839d0736) (w 0x2252057c08b04d1 0x1912075c2590afe 0x54605785eb031e 0x61e22284a30611)) (q (w 0x29a0c7cb9f1649 0x126c05341f78816 0x7de24d81f6814f 0x9660e6835b0a3d) (w 0xa9a104c20917f1 0x7241bb8b950792 0xc045835b015e 0x72624787008117))) (q (q (w 0x12744d78b0f0ec1 0x24a43804269806a 0x17444bb42818dee 0xe9c136828085cf) (w 0x46407081968613 0x21dc1b9843f07e6 0x9741e58897011a 0xd0e582872e866f)) (q (w 0x65e57b81970231 0x1be418483370069 0xd0e1a18730866f 0x118a1bbc55f03fd) (w 0xe3c05587df0a72 0x302410289c08157 0x1cc4055872f0882 0xf2c4b589c30b66))))) (q (q (q (q (w 0x12921cec5b31322 0x5044928bd30022 0xc4c0c6824f027a 0x290c19e842b1382) (w 0x25ac1ce804f085e 0xe341e580350b66 0xd0a127c309066e 0x93c24d849d06ee)) (q (w 0x93e19b803504da 0xe3c44282c70979 0x15742788787088a 0x126c24e87310e5e) (w 0x1024133c03504ce 0x195c19b824f04da 0x22a127c5b3066e 0x3840bf87bf0cc6))) (q (q (w 0x1a34089802b027a 0x1d9a045c3ab0c9e 0x2c3c38040e19252 0x9b401a808b01c2) (w 0x382045c38d049e 0xd424d8269160a 0xef4181808484d3 0x2162af85d112ba)) (q (w 0x9a404583038e02 0xbe41f6408b84da 0x464575813904d3 0xc2612e81c507e6) (w 0x2bd219bc17f16c1 0x4f4008833704be 0x2baa19bc64f0226 0x10ba0f0c3cb03c2)))) (q (q (q (w 0xa3c19e842b06c6 0x5fc32586b103c2 0xd8e1e5827304de 0x2da42bc8c0b0df9) (w 0xf2c136833706c6 0x9bc139808b0612 0x69219bc035049e 0x110447780e317d6)) (q (w 0x38e089892113a6 0x23c0a180050085 0x2bac2d2861908ae 0x17e41e58277053a) (w 0x96404740058c06 0x15f41d6844d0cb2 0xc4c3088283124a 0x14147842b085e))) (q (q (w 0x9cc137817f0c06 0xcdc102812b0796 0x22c18483cb071a 0xd4127826f04e6) (w 0x1bf427880f6800b 0x23c03b820f0212 0xbe4153866d0c16 0x2bac2d28517002e)) (q (w 0xd8c12f8b690802 0xc24002849b093a 0x9bc01a808b0796 0x1bda002c24f04e6) (w 0x22e0028043874e 0x1d2207bc005050d 0x4cc084874b0b46 0x182c0478077041e)))))) (q (q (q (q (q (w 0xbe441982a70cda 0x169428b8515002e 0x2da42008aeb137e 0x126c24e836304be) (w 0x22c1e5830901ee 0xd41378273000a 0x18641bd4005849e 0x5c575408b8cb2)) (q (w 0x247c3aa40f78802 0x144c2e6899709ca 0xf3c1f6412b8af2 0x15420a1c5a10b3e) (w 0x1be20bfc75509e2 0x14d45c74005800a 0x47420585c70e6a 0x1413685d70abe))) (q (q (w 0x6941ff872a834b 0x16820d2c005005e 0x292a102c29d0aea 0x1334107c59d0782) (w 0x4407886330d76 0x27040c6813d0282 0x16cc102825d04ae 0xbbc2bc81a5006a)) (q (w 0x171c2c782ed0696 0xc142eb840b0abe 0x1bf2078c00504da 0x95c4e0818d166a) (w 0xbb4078834b040a 0x15e42c784e509e2 0x157c20585c70b92 0x1418285d70b66)))) (q (q (q (w 0x1bda078c1a504da 0x40a0c6c005005e 0x3c40c6417382e6 0x9f4254806681e3) (w 0xd3c2eb84f10482 0x6360fb876680cf 0x69617783ed041d 0x6340d289210df9)) (q (w 0x13c42bc858f05da 0x102c2e485c709ca 0xc142eb855f023a 0x9bc13986f7006a) (w 0x1401780f104da 0x14cc2c784bc81e3 0x35c2e389af0a46 0x175c01a855f0816))) (q (q (w 0x19c27b411d860a 0x19e01a849b023a 0x175c2af840b11f9 0x19c078816309d6) (w 0x1bca002c26d000a 0x47612e80f1809e 0x1414d82950502 0x2eac07041a5800e)) (q (w 0x143808b0f010a 0x10a40c74085806a 0x22c32781130056 0x270c37e418f8796) (w 0x22c03e818f831e 0x21412e855f0796 0x6940028035052a 0x139415d8b16810b))))) (q (q (q (q (w 0x5fc2af816107b2 0x6940028035010a 0x2bc0604085883e 0x3061e5883b01d6) (w 0x1f720bfc95b0e5d 0x5fc42386fd03ba 0x294c2d683c1015e 0x16242e8820309b2)) (q (w 0xd414a825504a6 0xa2439a417f800a 0x6940bf8468834b 0x216042841f0b52) (w 0x21414d811d0529 0x58437e4085800a 0xd41d08a5309ca 0x47620f85d10b12))) (q (q (w 0x2b62d1811f0159 0x1c0412e855f031d 0x1401a8295023a 0xf2c045807d083e) (w 0x1401a811d0e02 0x1c37b86f9010a 0x1bdc2e8815a810b 0x1414a825f0e02)) (q (w 0x2160428163000e 0x150a045c04f0535 0x175c08ec29b01a6 0x2161438085000a) (w 0x1d540ff837d0501 0x157c1c68495135e 0x21424d849d0686 0x7520adc30d006a)))) (q (q (q (w 0x2c143b0898b0a4a 0x58e01a849d092a 0x126c1a1828902b5 0x56e01a8085093a) (w 0x1cc41d3837d0811 0x12543a589af0eaa 0xcbc14a417f8936 0xd4042849d000a)) (q (w 0x1cbc0568266831f 0x56c0bf818f0116 0xd4042849d000a 0x56e056872e8117) (w 0xfb20bfc3a50069 0x14740c7c87310ce 0x4c410581850a2e 0x8042d1811f0212))) (q (q (w 0x6163428034823f 0x2d1c1e5825f023d 0x168c10181090e02 0xa54129817f030a) (w 0x21437c849d000a 0x1cc2045c08b006a 0x19c01a849b0512 0x1a9a08fc08b010a)) (q (w 0x47c278815b069e 0x175c01a849d092a 0x47e045808500ce 0x13da0adc3e50729) (w 0x175c24d8005023a 0x160458085006a 0x35c08ec0ad0e91 0x19c08f8201000a))))))) (q (q (q (q (q (q (w 0x21424e808b005e 0x9a45754005806a 0x19e12e80eb0232 0x2164ae8397157d) (w 0x22e37982e70e01 0x6b422480670df1 0xd4002808b0362 0x1bca045c30300cf)) (q (w 0xbda045c08b0512 0x1ac40f08293067a 0x25ac32485ef0d16 0x102439641198796) (w 0x6c4033808b0232 0x1401a81b7035a 0x1c14040678892 0xbda045c6f30512))) (q (q (w 0x1dcc4da868b01e2 0xf2c08c896b07e6 0x3c60d881ad036e 0xb9408fc37103d5) (w 0x1d4c12e817101ce 0x5c4144837682e3 0xd404580f10e5a 0x19e1438067000a)) (q (w 0x1d9a0b8c5d11725 0x1b9c1a881710232 0x1d540db81ad0362 0x125424d849d135e) (w 0x140d5803500ce 0xa44042870080cf 0xd40028bab04da 0x13e422540858dfa)))) (q (q (q (w 0x5c62af82030336 0x292042c0850e02 0x104459e40a5883e 0x1c052875d01c2) (w 0xd743b040a5806a 0xd405285d10ece 0xa1c04281a3014b 0xc22042c0670df2)) (q (w 0xeac07580c10312 0x1bf2060c3cb12ce 0x6b408c877301c6 0x141e58967036e) (w 0x63a070c5b3006a 0x3ae28b851d0396 0xa340a1841f0255 0x6c42af826d04de))) (q (q (w 0x72c1a680ea8257 0x5841ec820b0632 0x6c432d81130256 0x3ac3b980e281d7) (w 0x3843aa87470cb6 0x142d98007010a 0x20c2042c03500ce 0x1d2c101817104a6)) (q (w 0x462070c3a70ece 0xf2c4b381b7035a 0x26bc37c80e101c7 0x21424d849d0276) (w 0x19e002803500ce 0xbb2042c54903a9 0x17441de85211162 0x3ae27880050356))))) (q (q (q (q (w 0x16cc4c58979055d 0x69403380eb09e2 0x1c02075c06701d6 0x3ae07581198a6e) (w 0x303426b829302a9 0x148413683ef05da 0xef4587819b0742 0x13c42ae81ab0ba2)) (q (w 0x2cf414680d08257 0x4ac38041438c42 0xd40758067000a 0xae40a1826282ab) (w 0x5540e48701015a 0x1c033846f000a 0x1be401a80eb0402 0x140788034815b))) (q (q (w 0x1dc03e40eb815a 0xa4c20080f7011e 0x181434582f70522 0x25ac32286490ee6) (w 0x259c0db81ad01c6 0xd407580c10796 0x1aca03ec0ad000a 0x97407382e5023e)) (q (w 0x12a41a88386811f 0x140db86e3015b 0xd403380070e8e 0x58c1a1407d80fa) (w 0x30601a849d08de 0x1cac38080850e91 0xd424e84950182 0x2c140958760810b)))) (q (q (q (w 0x11bc08e81c88183 0xe9c04282010182 0x1403e849d00ce 0x1f424e80e3006a) (w 0x19e37c8035000a 0x13dc3ae8243157d 0x126c24e80850ece 0x19c01780350116)) (q (w 0x2afc052836a80fb 0x1f4033824307ce 0xd4033807d031a 0x19c00281ab04fa) (w 0x35c070875c810b 0x21424d849d0276 0x1401a807d00ce 0x1f6033802f0dee))) (q (q (w 0x175c27880cb0745 0x22e26a84ec810b 0x6ac37982e30df6 0x29603385d7000a) (w 0x23c035843b0db9 0x1401a81b700fa 0xb8a035c0a500ce 0x35c398875d0116)) (q (w 0xd4035849b093a 0x19c2eb80050356 0x10ec05386e680d7 0x140db840b006a) (w 0x1ae01a806700d6 0x143418582070871 0x124c16782ed0696 0x1724299885b033e)))))) (q (q (q (q (q (w 0x13c40658a53010a 0x6dc2eb81ab00d6 0x102c2af8005006a 0x1cc3ed406b80ce) (w 0x3743e08a4500b2 0x16dc1a985d70356 0x1401a81b70ad2 0x1637a806700d6)) (q (w 0x187201ac0e7018d 0x82422f867b07ea 0x95c13981570c8a 0x6dc0348a77066a) (w 0x71a033c0d5080e 0x12035c5710b62 0x274183407394ae 0x206a03ec38106c2))) (q (q (w 0xeea042c4c300b6 0x12ac09480bb077e 0x17ac03b816a8117 0xdec00c85e680ef) (w 0xc45b580d10c1a 0x170200cc0af038a 0x2cfa047c5bb0d22 0x2961fc84250aa6)) (q (w 0x29e09c8bdd07d9 0x1bfa057c18b0be9 0x15c439b40c18646 0x241c2e580890452) (w 0xf0423984c10faa 0x32063c6ff0182 0xfbc0af40d58fd6 0x11cc2bd8a7d062e)))) (q (q (q (w 0x31e37f80c1018e 0x11ca06bc07b10d1 0x15640638421026a 0xad2060c0c10dfe) (w 0x166437d80c7883a 0x29f42c6829f0dfa 0x165437f8473008a 0x166206ec0c10782)) (q (w 0xc8c3b340e1853e 0x39e37f804501ba 0xc8c3a180e10b19 0x30406e86ff0782) (w 0x31c2c640c181ce 0xf043a1876114fa 0x30406e86ff0646 0x31e236876c8183))) (q (q (w 0x3041b7832308e5 0x177c20140c18dfe 0xbb41a585fc81bb 0xf0416985df01ba) (w 0x30637f80c10df2 0x16ba06ec85d05d9 0x22a070c58b076e 0x6f4285408b844e)) (q (w 0x48406b84fd09b6 0x130c02d82270176 0x25a05dc56703e6 0x12d415582f300aa) (w 0xcec16281e8812f 0x3ae117876681cf 0x1bd4380840f0e05 0x15643db81350646))))) (q (q (q (q (w 0x15ac01d821a81e3 0x12ec3da87d30a52 0x12fc2ac80450456 0x31e06387668077) (w 0xbb404b82e50ec5 0x97411781f3059a 0x31e1918045018e 0x218c39a40f781e2)) (q (w 0x3c401d80f70e6e 0xb8411940f18646 0xc8c078870104ba 0x4763d2831a81ef) (w 0x1cb2063c0c701ed 0x3dc01d80c7023a 0x1bfc0d4855901e2 0x89c106403b8182))) (q (q (w 0x21e41f981968183 0xf2c196808d04ba 0x2032063c1c5011b 0x1502078c0b70382) (w 0x11c56440f79552 0x1e2a023c22701b6 0x47e113811d80b6 0x1d82095c2370de9)) (q (w 0x233c3b141358052 0x4ee014875c8273 0x2912037c06f0855 0x1d8a064c0c90516) (w 0x7443a941438052 0x46c37b41558052 0xee437f411b8076 0x220c381415f8e02)))) (q (q (q (w 0x1bca08dc11b02be 0x1bfc260811b1596 0x46e37f837f0dea 0x57e37f80450df9) (w 0xec37b88250285 0x14ac22d41618236 0x57c2ec8161064e 0x1c0408d86ff0a8a)) (q (w 0x176409586f282bf 0x2b2a095c6ff02be 0x4ac39a8161897e 0x1da2095c6ff02be) (w 0x3ae37f804501d6 0x3ac23686210285 0x15ba075c59504ba 0x58439841438932))) (q (q (w 0x58428c4045808a 0x3ac12e80450286 0x29cc08d86ff0256 0x11637a86ff0a8a) (w 0x1bfc2ef80db0191 0x11637a80450df2 0x1cda064c3f3074d 0x97437f88110272)) (q (w 0xec37b83a70796 0x1bdc1d380c7008a 0x1cba075c0450076 0x31c0df822b0376) (w 0xe9c37c86ff01d6 0x31e022803b0dee 0x11406380c90df1 0xb82063c03b0dee)))))))) (q (q (q (q (q (q (q (w 0xe9c06386ff045e 0x1bcc01d86f7008a 0x31c2ef87b50456 0x31c21987030dfe) (w 0x11628287668077 0x31e380801b0ded 0x17da064c563061d 0x1d2a075c2ed0302)) (q (w 0x1cda08dc76900e6 0x2f62095c72b00e6 0x1d6a09cc2610996 0x1cd20a1c74700e6) (w 0x9d4068415f8b86 0x96c0b28a6e82c3 0xc40b0804c82c7 0x9d454285711062))) (q (q (w 0x8fc426416184ba 0x1034522416584ea 0xfbc4f0416b937a 0x9d442682850212) (w 0x5fe002847a82e3 0x9e42e0851308f9 0x16ea0c0c27514f6 0x43e274810f1802)) (q (w 0x61638180730ded 0x5620c4c0050e89 0xf5c22c4159879a 0x1c0c501841305da) (w 0x62e0c984c30052 0x8b417282fd0069 0xd612e803b093a 0xf6c0ce89eb1289)))) (q (q (q (w 0xb240b8418d8fc2 0x58c0c041718956 0x1c1ab81e2831f 0x2a240c64193874e) (w 0x1be4192874e831b 0xb1c19c82dc832f 0x32c04282ec8337 0x1cac16c8751000a)) (q (w 0xec02d819b023e 0x1be40cb874b0956 0x12ac02d85e28197 0x174c129802c823f) (w 0x47c065402d87c2 0x5c40a1411f8dfa 0xec3aa808b0e5a 0x852045c0cb023e))) (q (q (w 0x1cac13682270252 0x20e3a582d90106 0x21416380c305d9 0x1be402d834f11e2) (w 0x43608684b88197 0x47e16c823d0e01 0xea076c08901d9 0x47c3a2410d821a)) (q (w 0xbc065810d000a 0x22c1c686f90076 0x1be402384f68197 0xec045838d0196) (w 0x15a406d80f6821b 0x1cc41c6803b008a 0x43404586f90196 0x4a42b2817c8197))))) (q (q (q (q (w 0x16c37980f7844e 0x244065410d8956 0x79402681e68123 0x2554063803a809b) (w 0x5940c885c107de 0x205c018804d04aa 0xdbc237838b02c6 0xb640868275038a)) (q (w 0xea08fc10d08de 0x244380417d830a 0x11bc0be801b0337 0x47c086803b06de) (w 0x79400a8056821b 0x1d1200ac1c503ce 0xec0e28005011a 0xd7a046c2d900af))) (q (q (w 0x5340b281ab0322 0x34400c80df057a 0xea4084873902ee 0x11ec13a8163102e) (w 0x16c255808d0e02 0x434002846f0196 0x1c0a046c03b038a 0x47e01d810d000a)) (q (w 0x23608f81710119 0x234060840f0e51 0x11bc06583f7021a 0x1c04041811f0e02) (w 0x5e2041c11f08de 0x16c255808301ee 0x1dc2041c10d011a 0x21841fb8583186e)))) (q (q (q (w 0x37207bc7290197 0xb2453f40dd83e6 0x32402d84ab021b 0x20e237808d0106) (w 0x192c33d81590559 0x9bc0ab83f507e2 0x113c12e806b002a 0x2440e28a170472)) (q (w 0x3b40c5406b86de 0x1ac37c803b0036 0x1bdc01d801b0e02 0x11e02386f880d7) (w 0xcaa046c06b0de5 0x97409683cd1776 0x10b419983ae8123 0x16c520809107ea))) (q (q (w 0x11c113806d01a6 0x3c2046c08d0123 0x1584261822700b6 0x2340af876d0193) (w 0x23601d801b00d6 0x23439580c90ea1 0xfec1e8406b80d6 0x204410e82fd07fa)) (q (w 0x23613a825d17b2 0x141c1ea861b0179 0x5448b827b17ca 0x2c6c0cd816f08f2) (w 0x561fb857b0b7e 0x261c09c85071021 0x54398851904ba 0x20c1fb8b1b05ea)))))) (q (q (q (q (q (w 0xec2bd801b06de 0x36c0618510817b 0x2044042834f0782 0x1ac05e86f904ba) (w 0xec00d8700817b 0x24604880bd817a 0x2140f483d310b1 0x10b42f083310986)) (q (w 0x16cc2b4842307ee 0x20c091804500d6 0x1b406981350052 0x89c01d801b0122) (w 0x1bdc05e8047017a 0xe9c02b86f8808f 0x43a284dd0e6e 0x15e01d8083008e))) (q (q (w 0x1ca2035c2d90e61 0xbd40358193002a 0xec023808307ee 0x5602b857b0b2a) (w 0x1be425c802f0119 0xec02b8047002a 0x17043ba82de802b 0x15e13a83f71102)) (q (w 0x5602380150231 0x1be424a837d084d 0x1d1426e8007074e 0xec04180470002) (w 0x15ec02385ec8003 0x47437c40018002 0x600a82270002 0x11c00083a70de9)))) (q (q (q (w 0xe340c240018dee 0x11e01d8001002b 0xe3402381610de5 0x2402e406b8002) (w 0x26c261806f001a 0x147c0c784e70b6a 0xeec03b84490882 0x2dac03a800300fe)) (q (w 0xc7c32285f30c5a 0x1c042a586fd022e 0xc43fb804d04aa 0x71413a8163150a) (w 0x11c041836106de 0x1bcc0358001071a 0x404a86f88007 0x2f1440440038006))) (q (q (w 0x139c37a80d10032 0xe340e28117031e 0xc37e800104ea 0xe340c286f30106) (w 0x1012004c03b0002 0x1844150837905fa 0x17c41ad82590b02 0xaf4077831f177a)) (q (w 0x139c23b86f51012 0x15a42a081810112 0x128442681630006 0x9d4018808b038a) (w 0xe3401d8009017e 0x36c0b540038002 0xc39a80010e5a 0xe3401d81850012))))) (q (q (q (q (w 0x2fc08340038002 0x97439688110782 0x24000838d02c2 0x41c681850006) (w 0xa437d40038076 0x1bd408b80ee8013 0x71401d84970012 0x1bf4000838d04ea)) (q (w 0x61437980030106 0xe01d8001071a 0x20c06e83470175 0xc2b3803b00e6) (w 0x11b437e40018002 0x1ca2001c0010de6 0xc0c240198146 0xb5a018c03b071a))) (q (q (w 0x2dc0508021165e 0x15a409b80b901a6 0x2a8c4cc80010076 0xc44f883ef0592) (w 0x3455180028043 0xc601080550096 0x1da409583150dd9 0x12c0068aa30062)) (q (w 0x84020805900aa 0xec0008073071a 0x19141238b3c8043 0x266412a87530e76) (w 0x4443aa8c0d11be 0x13ec23682750212 0x1cb40a18163109a 0xec000838d0042)))) (q (q (q (w 0x1b9415486ea8043 0xd2440786c300d2 0x401489c7101a 0xc601083610076) (w 0x10b433d83330dad 0x11544ef86f5124e 0xbbc000880f00ba 0x6d2023c56701ba)) (q (w 0x192c35d8097099e 0x1bd420786fd021e 0xbbc0398b8f07de 0xec0008c23057a) (w 0x144c0478974809b 0x43c2cb88b90c22 0xdd437e80a50786 0x308c02683550dea))) (q (q (w 0xbbc0238089057a 0x4010856701ba 0x174597404d8062 0x284013805105ae) (w 0xe7c1f780dd008e 0x13455182c913e2 0x1be401880210ace 0x8400a803a8043)) (q (w 0x22ac1248434802b 0xa010c40d0fea 0x542b481370ca6 0x1c02001c03b0002) (w 0xc4401083c11022 0x36c36180030ace 0xe7c0594021802a 0xc62068b9101b6))))))) (q (q (q (q (q (q (w 0x33c55e83290b21 0x11e5c88065018a 0xd04011806105fd 0x28400e8047043e) (w 0xc4429e80310016 0x159c1618b91171e 0x36c3fa80210006 0xe340c28015081a)) (q (w 0xb4409d40038076 0xec24d849d06c2 0x12c05b800b0002 0x5602a854e8017) (w 0x158c086401d8dfa 0xec24d84950dfa 0xec24d801d0002 0x4dc001800b0002))) (q (q (w 0x2e000803b0ad2 0x7624a804b1519 0x401d8097135d 0x5416483008043) (w 0x1cc06e801d0042 0xc2b384950076 0x2e37b80038016 0x5dc15180df03bd)) (q (w 0x1423d800108da 0x1c0400187390076 0xec00180c6802b 0x1c01a8000803b) (w 0x74004803b0016 0xec15480088043 0x1bd2004c01d0002 0xec00580070042)))) (q (q (q (w 0x86275803a803b 0x125427a80090029 0x400e849b008a 0xc004870102fe) (w 0x5cc2fd40158076 0x5437c86cf03be 0xc380804502be 0x401d801d0936)) (q (w 0x12541be8738802b 0xc0048023803a 0x411780f68063 0x120c00a80310012) (w 0x24002801d092a 0x1372018c0150076 0xc437c84b9045e 0x140008003002a))) (q (q (w 0x54200ac03b0012 0x3c37c82990796 0xbc1d5870102de 0x1d243b1872f06ae) (w 0x127400a873d056e 0x240028001003a 0x16ba007c0030076 0x5ec0ed858b032a)) (q (w 0xacc081899305da 0x1e241c981df0c0e 0x61c2a4849d074e 0x4bc2b280090e02) (w 0xc022800f088a 0x125401d80010936 0x8c005c00b003a 0x29a00ac0030012))))) (q (q (q (q (w 0x147412e8893130e 0x139424482bb106e 0x2c6c222856505ea 0x1cfc2bd83f70532) (w 0x7424d84950e8a 0x14000800b001e 0xdf400a803b0012 0x2e005801d092a)) (q (w 0x2c37c80090041 0x32c37c400b8006 0x1cf43a48763005e 0x1400782010016) (w 0xc00e849d0012 0x1202000c03b0002 0x37c0fe400387de 0x42c40b813d0386))) (q (q (w 0x94c12b80af0bea 0x23e45df81a702d2 0x2600082750af6 0x13ba005c001010d) (w 0x8840a5814f02ea 0xe22007c001024e 0x56000838f159e 0x7616d80991095)) (q (w 0x32010c00101b1 0x9c0dc80370126 0x1144229844b04ca 0x3ec26885b906ca) (w 0x54a011c001096e 0x39c02d82f301d6 0x9e00084b701f6 0xc600680530169)))) (q (q (q (w 0x108c01482eb004d 0x8e37b80210046 0x87200ec0010039 0x372001c2750006) (w 0x41c785630706 0x1ca4001873e804f 0x740c240358e8a 0x126c4fc401d896a)) (q (w 0x7406f86fd006f 0x38c37983cb003b 0x9c0148449006a 0xd601187010dfe) (w 0xee13a849b1345 0x52023c7450e7e 0x203c0a281f103de 0x9d420d803b0dce))) (q (q (w 0x14b406e40158002 0x2f9a025c1af05e6 0x37c0f88037036e 0x11c00a811b0096) (w 0x9c25a84d10052 0x19e200ac6f30002 0x25b416080a90c26 0x8442738475039a)) (q (w 0x44c0c18961102e 0x106c374404d84ea 0xda4070848a80a3 0xaac16e87d113d6) (w 0x13441c7805906a2 0x7b40288001096a 0x1dac025810103e2 0xd400a87330002)))))) (q (q (q (q (q (w 0x405540158046 0x38c00e4015802a 0x11c22487010796 0x760148005004e) (w 0x14b429c82b301a9 0xe3c0fd81af0366 0x1f4416e40358002 0x1bb405b83510126)) (q (w 0xdc09f81b70082 0x424d81130076 0x46c20d8666806f 0xd406f8101006e) (w 0x1401384b5003a 0x1bfc37980010052 0x23e200ac023002a 0x1c042f083cb091a))) (q (q (w 0xd4429b801d8846 0x106c3708275096a 0x8c00287510e56 0x543a680290e72) (w 0x124233844a802b 0x77c2dc803108a2 0x3ec1c781fb096e 0x228c37940238002)) (q (w 0x8c3808703004f 0x5401480050042 0xde1d482d48047 0xda020c275177e) (w 0x9d425a80410936 0x3a201bc8a30e02 0x11841ab857b0072 0xdc394815f0b86)))) (q (q (q (w 0xde1c680290892 0x1dec099827f02ad 0x2d9c152825f15f2 0x5c2ce85a510e6) (w 0x1da43128583098e 0x1c1b9849b053e 0x1cdc174870106ae 0x8c01b817f0e8a)) (q (w 0xa4002838d071e 0x5637f8001002a 0x5e0008b790a4d 0x1c0a011c0290de9) (w 0x6fc37b86f306ce 0x540118231048a 0x10c428740158002 0x4c40d08199022a))) (q (q (w 0xcfc36082c706da 0x40fa403789e6 0x10600081ee8073 0xbc2023c00103ad) (w 0x41b5404b8002 0x14e000838080a3 0x74a02ac001071d 0x407f40598002)) (q (w 0x186000881280bb 0x1022032c0010789 0x420b40698002 0x1b6000826a80d7) (w 0x11a2037c0010895 0x432a40738002 0x1de000809e80eb 0x121a012c0010049))))) (q (q (q (q (w 0x424f407f8002 0x21600084a68107 0x942043c0010959 0x403c408b8002) (w 0x23600081ce80f3 0x4a047c00102d9 0x412640138002 0x1c600080708123)) (q (w 0xed2049c001078d 0x41d840978002 0x26e00084c48133 0x11fa04fc0010721) (w 0x411140a18002 0x29600082248147 0x272053c0010461 0x41ee409d8002))) (q (q (w 0x2ae00080fa8153 0x13a057c00103f1 0x4079404f8002 0x2d600084ae8167) (w 0x17a05cc00103f5 0x411a405f8002 0x2f600080f88177 0x3d205fc0010731)) (q (w 0x41f540c38002 0x1f6000807c818b 0xb72000c00103fd 0x12401e86f9069e) (w 0x15401080b90062 0x12dc055846f002a 0x5600a86f88063 0x56c37f803b0e05)))) (q (q (q (w 0x29c17d403d8152 0xf401485470093 0x32018c031002a 0xf655b88cd010e) (w 0x97c18e408781b6 0x69c10e88f904ae 0x5404086fc818f 0xa427540c98062)) (q (w 0x1d92064c0150192 0x151a040c2bf0102 0x12401880810052 0x5637980c9002a) (w 0x3a018c1890e81 0x2e4006400f896e 0x89c05580550116 0x17c055800f002a))) (q (q (w 0x17406b400f802a 0x1760528a288093 0x28c05a80490069 0xd638080150ace) (w 0x22c05184430735 0x57400a856700b2 0x28c00080bf04da 0x61400a856700aa)) (q (w 0x17437f8035071a 0x140c3b54035802a 0x3c00a80710ed2 0x1bda007c0290062) (w 0xbc37f4029806a 0x54027803f0df2 0xd4034800e806b 0x3e01480150046))))))))) (q (q (q (q (q (q (w 0x3e00788cf0029 0xc1b087a30df9 0x63200ac7010042 0x1fa00ac015013a) (w 0x27403e80dd0a62 0x54011c00f00a6 0x2b400c40158de6 0x1cf424e804d0e7e)) (q (w 0x28200cc00f0e52 0x130c05b892b0596 0x3c010802980b6 0x5600a8019006b) (w 0x1d9415d849907b1 0x24ec01089550736 0x1d7c13a807d0046 0x3c00a87330e82))) (q (q (w 0x27402d80b6802b 0x5600a86f68033 0xaec24e89610ea9 0x24ec1cd802112aa) (w 0x3c3a9807d0046 0x1cb439d87570e8e 0x940064015802a 0x1b7a011c0530122)) (q (w 0x9b401a8a771142 0x2c2b380a30002 0x28c00c4025802a 0x6dc57e86e0806b) (w 0xd4082829d003e 0x2ec051806b04a6 0x13c02c809d0132 0x8a00fc00f00a6)))) (q (q (q (w 0x854090812700de 0x89c02c80c300f6 0x9400f87388047 0x2c3a3401f802a) (w 0x2e00a801f0e76 0x2f405787d113e5 0x130c007805b0042 0x7e00786fa802b)) (q (w 0x8401e80330029 0x9d41b7870100a2 0x51c0a484e2804b 0xebc01c80b10166) (w 0x94c272824b0112 0x23e42f089a706b2 0xf2c5b4859d1022 0x16cc01285950af6))) (q (q (w 0x3c010800b04ea 0x2b437e40258de6 0x94026841b0dae 0x49403740258de6) (w 0x125c02d80150dfa 0x560108051003e 0x142406981470161 0x139421780890072)) (q (w 0x269c263835904a6 0x167440888f90662 0x742bd83cb16d2 0x2c2d987010bc2) (w 0x125400a802104ea 0x2e005836f004a 0x26bc20d80ad0dc9 0x3c012800b093a))))) (q (q (q (q (w 0xb2402d8a7e8017 0x1cbc5be849d0ac6 0x3c01284950016 0x5600780288017) (w 0x1d2005c00b0df1 0x2c37f401d82ce 0x8744a6801c8017 0x9b414d8297130e)) (q (w 0x13c2b380590432 0x16c05080b6803b 0x72012c0c5044e 0xac4049401d8146) (w 0x159c05180b513e2 0x9400e83ef0053 0x29c005c6f70016 0x2c2ac804b13ee))) (q (q (w 0x8400c400b8dee 0x7602b800a8033 0x1cfc13a84ab0751 0xe9c00e80190016) (w 0x7600588a30016 0x1c041c6801b0a6d 0x1d0401187328073 0x2c38083a70072)) (q (w 0x1a2c0314023803a 0x10dc17a8bf70a0e 0x8744ff827109ce 0x15ec1fb84970882) (w 0x85a01cc00f0df6 0x1bf402c812900da 0x1654029809d0de6 0x164c39f403d8042)))) (q (q (q (w 0xfdc02780c107ee 0x9e01c803d004e 0x13c01a803f0e81 0x2c01180270e66) (w 0xee43804023803a 0xc5c37940278046 0x10aa011c01d0046 0xf2c1fb86f3009e)) (q (w 0x8c00580358dea 0x1bfa00ec027003a 0x464380800b0036 0xc8200dc00b071a) (w 0x15ec17a8299080e 0x13c379402387ee 0x7400588a30046 0x234429401b8036))) (q (q (w 0x1dc0824023814e 0x214011852f02f6 0x3c04e80a710a6 0x7600d801d097e) (w 0xe3402184bf002d 0x5c4518034802f 0x2e005801b003a 0x3c3af82b70ec1)) (q (w 0x2e00586f8802f 0x130c00dc02d05d9 0x2c2ee80fd01ce 0x7600787490076) (w 0x1d2400e80a90ebd 0xf8200ec00f0016 0xbb41a2843d0066 0x177410980fd05fe)))))) (q (q (q (q (q (w 0x2c13a801d0eba 0xbfa00ec00f0e92 0x194009809708d6 0x177402880a3016a) (w 0x7439785670016 0x4e00787610e92 0x14bc2d5804111e5 0x2c1c1ef81550a56)) (q (w 0x4c1c680170572 0x108c3b080510bba 0x52009c00f0016 0x4c0018021012a) (w 0x2c3a480a90ebe 0x11c43ae4015801e 0x3c3a4800b002a 0x940ae8028802b))) (q (q (w 0x4c2b3800104da 0x3c3a480150e5e 0x2c0108ac88027 0x126c5df4015813a) (w 0x39401b82ec802f 0x27402984a90136 0x5c3ae80db013e 0xbc39e80150402)) (q (w 0x5600780130016 0x5439780a31591 0x2c017873d013a 0x1ed2009c00f0026) (w 0x2c00ac5df014e 0x4e00780130ebe 0x7600580210239 0x17741a780db1191)))) (q (q (q (w 0x108c0cb87010016 0xac5e740218016 0x50409e88170022 0x31c2ab81ad0216) (w 0x127401082750006 0x11bc15840038026 0x9b410e80c707de 0x8ec00080b50436)) (q (w 0x16402785670146 0x7401080030de6 0x2a437f40018dee 0x600086f70016) (w 0x12a453880cd0035 0x17741c68017008a 0x57a001c00b0e02 0x2c1c68003011e))) (q (q (w 0xff400440038002 0x4009849d1106 0xc051809d0de6 0x13ac0058087003a) (w 0x1bfc000800b071a 0x1e2000c00b002a 0x18040ce82ed0832 0xe1f185d100e6)) (q (w 0x652004c0010309 0x341c283e9008e 0x1c0a005c053101a 0x64002400d8002) (w 0x32008c6ff001a 0x4402587b703b2 0x3400187008023 0xc403081be8007))))) (q (q (w 0x111c00540138002 0xd842af89c90106 0x1654004874d061a 0x26007800d0026) (w 0x274033880f0dad 0x1bfc008849d0022 0x3400986f9003e 0x3400980030012)) (q (w 0x4c0298a730de6 0x10cc0068069001a 0x261b78003801a 0x1d8c24e80070309) (w 0x3c00180110002 0x1bfa000c0010ed6 0x60008009000a 0x4006804b14e5))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h32 h44 h58 h59 h64 h75 h76 h78 h79 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1341,(R Z2408 u15 15),Z3359⟩,⟨(R Z429 u137 137),Z1592,(R (R Z2618 u59 59) u179 179),Z3666⟩,⟨Z929,(R u101 Z1932 101),(R u120 Z2899 120),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u85 Z1110 85),(R Z2164 u108 108),(R u57 Z3117 57),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1422,(R u79 Z2428 79),Z3470⟩,⟨(R Z510 u78 78),Z1729,(R u120 Z2674 120),Z3756⟩,⟨Z967,(R u101 Z1985 101),(R u121 Z2930 121),Z4043⟩,⟨(R u85 Z1167 85),(R (R Z2221 u75 75) u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R u21 Z1462 21),(R u57 Z2490 57),Z3517⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1787 u33 33) u36 36),(R u120 Z2691 120),Z3822⟩,⟨(R (R Z1014 u28 28) u148 148),Z2046,(R u121 Z2973 121),Z4121⟩,⟨(R u120 Z1227 120),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u120 Z1227 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1518,(R (R Z2567 u58 58) u178 178),Z3613⟩,⟨Z894,(R u37 Z1873 37),Z2799,Z3908⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2093 121),(R u121 Z3038 121),Z4146⟩,⟨Z1296,Z2369,(R Z3313 u96 96),Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1358,Z2413,Z3418⟩,⟨Z459,(R u79 Z1598 79),Z2641,Z3692⟩,⟨Z936,(R u101 Z1937 101),(R u120 Z2907 120),Z4024⟩,⟨(R u21 Z1131 21),Z2168,(R u121 Z3132 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1429,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩,⟨(R (R Z534 u12 12) u15 15),(R u100 Z1749 100),(R u120 (R u100 Z2679 100) 120),Z3769⟩,⟨Z971,(R u101 Z1997 101),(R u121 Z2934 121),Z4054⟩,⟨(R u85 Z1171 85),(R u37 Z2281 37),Z3206,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1487 85),Z2541,Z3524⟩,⟨(R u79 (R Z772 u75 75) 79),(R u100 Z1799 100),Z2770,Z3854⟩,⟨Z1031,(R u100 Z2050 100),(R u121 Z2977 121),Z4125⟩,⟨(R u57 Z1245 57),Z2340,Z3261,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1547 u78 78) u96 96),Z2591,Z3637⟩,⟨Z899,(R u101 Z1889 101),Z2824,Z3915⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),Z3052,Z4153⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2379 u78 78),Z3320,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3428⟩,⟨(R (R Z481 u12 12) u14 14),(R u32 Z1614 32),Z2645,Z3745⟩,⟨Z944,(R u37 Z1959 37),(R u120 Z2911 120),Z4031⟩,⟨(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u76 Z1436 76),Z2464,Z3495⟩,⟨(R u76 (R Z612 u75 75) 76),(R u100 Z1753 100),(R u100 Z2683 100),Z3810⟩,⟨(R Z983 u81 81),Z2011,(R u121 Z2938 121),Z4058⟩,⟨(R u32 Z1193 32),(R Z2299 u173 173),Z3210,(R u32 Z1193 32)⟩⟩,⟨⟨(R u100 Z180 100),Z1496,Z2551,Z3560⟩,⟨(R u79 (R Z776 u75 75) 79),Z1811,(R u120 Z2790 120),Z3870⟩,⟨Z1040,(R u120 (R u100 Z2056 100) 120),(R u121 Z2981 121),Z4132⟩,⟨(R Z1256 u17 17),(R Z2351 u14 14),(R u120 Z3292 120),(R Z1256 u17 17)⟩⟩,⟨⟨Z404,(R u32 Z1557 32),Z2600,Z3644⟩,⟨(R Z908 u17 17),(R u37 Z1906 37),(R u120 Z2837 120),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1085 21),Z2135,(R Z3101 u108 108),(R u21 Z1085 21)⟩,⟨Z1328,Z2383,Z3325,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1390 u75 75),(R u79 Z2424 79),Z3445⟩,⟨(R u76 Z499 76),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2651,Z3752⟩,⟨Z956,(R u37 Z1970 37),(R u57 Z2926 57),Z4039⟩,⟨(R u85 Z1156 85),(R Z2217 u108 108),Z3168,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1452 21),Z2485,Z3501⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),(R Z1763 u97 97),(R u100 Z2687 100),Z3816⟩,⟨Z990,(R u100 Z2042 100),(R u121 Z2942 121),Z4114⟩,⟨(R u120 Z1215 120),(R u101 Z2316 101),Z3227,(R u120 Z1215 120)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1507,(R (R Z2562 u58 58) u178 178),Z3606⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1867 100),(R u120 Z2794 120),Z3900⟩,⟨(R u21 Z1050 21),(R u57 Z2070 57),(R u121 Z3028 121),Z4139⟩,⟨(R u121 Z1274 121),Z2358,(R u120 Z3301 120),(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z414 1),Z1566,Z2610,Z3651⟩,⟨Z923,(R u37 Z1911 37),(R u120 Z2841 120),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1106 85),(R (R Z2142 u58 58) u170 170),Z3105,(R u85 Z1106 85)⟩,⟨Z1337,Z2390,Z3351,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1352,Z2409,Z3412⟩,⟨(R u65 Z441 65),(R u79 Z1595 79),(R (R Z2619 u59 59) u179 179),Z3668⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),(R u120 Z2900 120),(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1111 85),(R Z2165 u108 108),(R u57 Z3118 57),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u76 Z1423 76),Z2435,Z3471⟩,⟨Z528,Z1732,(R u100 Z2676 100),Z3757⟩,⟨Z968,(R u101 Z1986 101),(R u121 Z2931 121),Z4047⟩,⟨(R u85 Z1168 85),(R Z2222 u75 75),(R (R Z3183 u58 58) u190 190),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1470 u157 157),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3519⟩,⟨(R u79 Z660 79),(R (R Z1788 u33 33) u36 36),(R u120 (R u100 Z2692 100) 120),Z3823⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2047 120),(R u121 Z2974 121),Z4122⟩,⟨Z1235,Z2330,Z3258,Z1235⟩⟩,⟨⟨(R u79 Z346 79),(R Z1525 u14 14),Z2588,Z3632⟩,⟨Z896,(R u37 Z1875 37),(R Z2804 u117 117),Z3909⟩,⟨Z1076,(R u121 Z2096 121),(R u121 Z3039 121),Z4147⟩,⟨Z1305,Z2372,Z3317,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2414,Z3420⟩,⟨Z469,(R u79 Z1599 79),Z2642,Z3694⟩,⟨Z941,(R u101 Z1939 101),(R u120 Z2908 120),Z4025⟩,⟨(R u21 Z1133 21),(R Z2169 u108 108),(R u121 Z3137 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u76 Z1430 76),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u76 Z602 76),(R u100 Z1750 100),(R u120 Z2680 120),Z3773⟩,⟨Z972,(R u101 Z1998 101),(R u121 Z2935 121),Z4055⟩,⟨Z1182,(R u37 Z2284 37),Z3207,Z1182⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u85 Z1488 85),Z2545,Z3525⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z1800 100),Z2771,Z3866⟩,⟨Z1037,(R u120 Z2051 120),(R u121 Z2978 121),Z4126⟩,⟨(R u57 Z1248 57),Z2341,Z3262,(R u57 Z1248 57)⟩⟩,⟨⟨Z401,(R (R Z1550 u78 78) u96 96),Z2592,Z3639⟩,⟨Z901,(R u101 Z1891 101),(R (R Z2827 u53 53) u56 56),Z3916⟩,⟨(R u21 Z1081 21),(R u121 Z2109 121),Z3091,Z4166⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2380 u78 78),Z3321,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1372,(R u79 Z2418 79),Z3430⟩,⟨(R u76 Z488 76),(R u32 Z1620 32),Z2646,Z3746⟩,⟨Z945,(R u37 Z1960 37),(R u57 Z2923 57),Z4032⟩,⟨(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121),(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u76 Z1440 76),(R Z2482 u108 108),Z3496⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u100 Z1754 100),(R u120 Z2684 120),Z3811⟩,⟨(R Z985 u81 81),Z2020,(R u121 Z2939 121),Z4062⟩,⟨Z1194,(R u101 Z2304 101),Z3211,Z1194⟩⟩,⟨⟨(R u76 Z181 76),Z1500,Z2553,Z3599⟩,⟨Z777,(R Z1817 u97 97),(R u120 Z2791 120),Z3871⟩,⟨Z1041,(R u120 Z2057 120),(R u121 Z2982 121),Z4133⟩,⟨(R u121 Z1265 121),(R Z2353 u14 14),Z3293,(R u121 Z1265 121)⟩⟩,⟨⟨Z405,(R u32 Z1558 32),Z2604,Z3645⟩,⟨Z920,(R u37 Z1907 37),(R u120 Z2838 120),(R (R Z3945 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3102 u108 108),(R u85 Z1103 85)⟩,⟨Z1331,Z2385,Z3326,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1391 u75 75),Z2425,Z3447⟩,⟨(R u76 Z500 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2656,Z3753⟩,⟨(R Z957 u17 17),(R u37 Z1971 37),(R u57 Z2927 57),Z4040⟩,⟨(R u85 Z1157 85),(R (R Z2218 u75 75) u108 108),Z3178,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),(R Z2486 u108 108),Z3503⟩,⟨(R (R u76 Z617 76) u108 108),Z1765,Z2688,Z3817⟩,⟨Z1002,(R u120 (R u100 Z2043 100) 120),(R u121 Z2943 121),Z4115⟩,⟨(R u120 Z1218 120),(R u101 Z2317 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u120 Z1218 120)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u32 Z1511 32),(R (R Z2563 u58 58) u178 178),Z3608⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R u100 Z1868 100) u108 108),(R u120 Z2795 120),Z3901⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2074 57),(R u121 Z3029 121),Z4140⟩,⟨(R u121 Z1277 121),Z2361,Z3302,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z417 1),Z1571,Z2613,Z3661⟩,⟨Z924,(R u37 Z1912 37),Z2850,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1107 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3106 57),(R u85 Z1107 85)⟩,⟨Z1338,Z2394,Z3352,Z1338⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1353,Z2411,Z3415⟩,⟨(R u65 Z450 65),(R u79 Z1596 79),Z2630,Z3670⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R u120 Z2905 120),Z4017⟩,⟨Z1129,(R Z2166 u108 108),(R u57 Z3124 57),Z1129⟩⟩,⟨⟨(R u65 Z69 65),Z1424,Z2439,Z3472⟩,⟨Z532,(R (R Z1734 u33 33) u36 36),Z2677,Z3765⟩,⟨Z969,(R u101 Z1995 101),(R u121 Z2932 121),Z4048⟩,⟨(R u85 Z1169 85),Z2276,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u85 Z1475 85),(R u121 Z2516 121),Z3521⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1796 100),(R u100 Z2693 100),Z3824⟩,⟨Z1020,(R u100 Z2048 100),(R u121 Z2975 121),Z4123⟩,⟨(R u57 Z1239 57),Z2332,Z3259,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z349 u69 69),Z1533,Z2589,Z3633⟩,⟨Z897,(R u37 Z1879 37),Z2806,Z3910⟩,⟨(R u21 Z1077 21),(R u121 Z2100 121),(R u121 Z3040 121),Z4151⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3318,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3424⟩,⟨Z479,(R u32 Z1608 32),Z2643,Z3696⟩,⟨Z942,(R u101 Z1940 101),(R u120 Z2909 120),Z4026⟩,⟨(R u21 Z1140 21),Z2170,(R u121 Z3138 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u76 Z1434 76),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u76 Z603 76),(R u100 Z1751 100),(R u100 Z2681 100),Z3774⟩,⟨Z980,(R u101 Z2000 101),(R u121 Z2936 121),Z4056⟩,⟨(R u32 Z1187 32),(R u37 Z2287 37),Z3208,(R u32 Z1187 32)⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1490 85),Z2547,Z3557⟩,⟨(R u79 Z774 79),(R u100 Z1801 100),(R (R Z2776 u53 53) u56 56),Z3867⟩,⟨Z1038,Z2052,(R u121 Z2979 121),Z4130⟩,⟨(R u57 Z1251 57),Z2343,Z3263,(R u57 Z1251 57)⟩⟩,⟨⟨Z402,Z1553,Z2593,Z3641⟩,⟨Z903,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2829 u53 53) u56 56),Z3917⟩,⟨(R u21 Z1082 21),(R Z2112 u97 97),(R Z3099 u108 108),Z4167⟩,⟨Z1325,(R Z2381 u78 78),Z3322,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1388 u75 75),Z2420,Z3441⟩,⟨(R u76 Z489 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2647,Z3747⟩,⟨Z946,(R u37 Z1961 37),(R u57 Z2924 57),Z4033⟩,⟨(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1442 u96 96),(R Z2483 u108 108),Z3498⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z1755,(R u120 (R u100 Z2685 100) 120),Z3813⟩,⟨(R Z988 u81 81),Z2026,(R u121 Z2940 121),Z4063⟩,⟨(R u32 Z1196 32),(R u101 Z2310 101),Z3225,(R u32 Z1196 32)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u32 Z1501 32),Z2557,Z3602⟩,⟨(R u32 Z797 32),(R (R u100 Z1865 100) u108 108),(R u120 Z2792 120),Z3872⟩,⟨(R u21 Z1044 21),Z2064,(R u121 Z3026 121),Z4134⟩,⟨(R u121 Z1268 121),(R Z2354 u14 14),(R u120 Z3295 120),(R u121 Z1268 121)⟩⟩,⟨⟨Z406,(R u32 Z1560 32),Z2606,Z3647⟩,⟨Z921,(R u37 Z1908 37),(R u120 Z2839 120),(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1104 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3103 u108 108),(R u85 Z1104 85)⟩,⟨Z1335,Z2387,Z3327,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1392 u75 75),(R u79 Z2426 79),Z3449⟩,⟨(R u76 Z501 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2662,Z3754⟩,⟨(R Z959 u17 17),(R u37 Z1972 37),(R u57 Z2928 57),Z4041⟩,⟨(R u85 Z1159 85),(R (R Z2219 u75 75) u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),(R Z2487 u108 108),Z3505⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1782,(R u100 Z2689 100),Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2044 100),(R u121 Z2944 121),Z4116⟩,⟨(R u120 Z1221 120),(R u101 Z2320 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u120 Z1221 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u32 Z1513 32),(R (R Z2565 u58 58) u178 178),Z3610⟩,⟨(R u76 Z821 76),(R (R u100 Z1869 100) u108 108),Z2796,Z3902⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R u121 Z3036 121),Z4141⟩,⟨Z1288,Z2366,(R u120 Z3304 120),Z1288⟩⟩,⟨⟨(R u1 Z420 1),(R Z1579 u15 15),(R (R Z2615 u59 59) u179 179),Z3663⟩,⟨Z925,(R u37 Z1913 37),(R Z2858 u117 117),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1108 85),Z2161,(R u57 Z3111 57),(R u85 Z1108 85)⟩,⟨Z1339,Z2399,Z3353,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1355,(R u79 Z2412 79),Z3417⟩,⟨(R Z455 u75 75),Z1597,Z2639,Z3689⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),(R u120 Z2906 120),Z4018⟩,⟨(R u21 Z1130 21),(R Z2167 u108 108),(R Z3129 u53 53),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u76 Z1428 76),Z2444,Z3473⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1735 u33 33) u36 36),(R u120 Z2678 120),Z3767⟩,⟨Z970,(R u101 Z1996 101),(R u121 Z2933 121),Z4049⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3205,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1481 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3522⟩,⟨(R u79 (R Z771 u75 75) 79),(R u100 Z1797 100),Z2753,Z3825⟩,⟨Z1027,(R u120 (R u100 Z2049 100) 120),(R u121 Z2976 121),Z4124⟩,⟨(R u57 Z1242 57),Z2335,Z3260,(R u57 Z1242 57)⟩⟩,⟨⟨Z370,Z1544,Z2590,Z3635⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2823,Z3911⟩,⟨(R u21 Z1078 21),(R u121 Z2102 121),(R u121 Z3041 121),Z4152⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2378 u78 78),Z3319,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2416,Z3427⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 Z1609 32),Z2644,Z3742⟩,⟨Z943,Z1958,(R u120 Z2910 120),Z4027⟩,⟨(R u21 Z1141 21),Z2188,(R u121 Z3143 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1435,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3493⟩,⟨(R u76 Z608 76),(R u100 Z1752 100),Z2682,Z3794⟩,⟨Z982,Z2009,(R u121 Z2937 121),Z4057⟩,⟨Z1188,(R u37 Z2290 37),Z3209,Z1188⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1493 85),Z2548,Z3559⟩,⟨(R u79 (R Z775 u75 75) 79),Z1808,(R (R Z2777 u53 53) u56 56),Z3868⟩,⟨Z1039,(R u120 (R u100 Z2054 100) 120),(R u121 Z2980 121),Z4131⟩,⟨(R u57 Z1254 57),Z2346,Z3291,(R u57 Z1254 57)⟩⟩,⟨⟨Z403,(R u32 Z1554 32),Z2594,Z3642⟩,⟨(R Z906 u17 17),Z1905,(R (R Z2830 u53 53) u56 56),(R (R Z3943 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),Z2117,Z3100,(R u21 Z1083 21)⟩,⟨Z1326,Z2382,Z3323,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1389,(R u79 Z2421 79),Z3443⟩,⟨Z495,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2649,Z3749⟩,⟨Z954,(R u37 Z1969 37),(R u57 Z2925 57),Z4034⟩,⟨(R Z1154 u151 151),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3166,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R Z2484 u108 108),Z3500⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1758,(R u120 Z2686 120),Z3814⟩,⟨Z989,(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121),Z4064⟩,⟨(R u32 Z1199 32),(R u101 Z2311 101),Z3226,(R u32 Z1199 32)⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1504 32),Z2560,Z3603⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R u100 Z1866 100) u108 108),(R u120 Z2793 120),(R (R Z3896 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),(R u57 Z2067 57),(R u121 Z3027 121),Z4138⟩,⟨(R u121 Z1271 121),Z2356,(R u120 Z3298 120),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1562 32),Z2607,Z3649⟩,⟨Z922,(R u37 Z1910 37),(R u120 Z2840 120),(R (R Z3951 u14 14) u78 78)⟩,⟨(R u85 Z1105 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3104 u108 108),(R u85 Z1105 85)⟩,⟨Z1336,Z2388,Z3328,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1393 u75 75),(R u79 Z2427 79),Z3469⟩,⟨Z505,Z1712,(R Z2669 u56 56),Z3755⟩,⟨(R Z962 u17 17),(R u37 Z1973 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4042⟩,⟨(R u85 Z1166 85),(R (R Z2220 u75 75) u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1461 21),Z2488,Z3506⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1785,(R u120 (R u100 Z2690 100) 120),Z3821⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2045 120),(R u121 Z2945 121),Z4117⟩,⟨(R u120 Z1224 120),Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u120 Z1224 120)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1515 32),(R (R Z2566 u58 58) u178 178),Z3612⟩,⟨Z883,(R (R u100 Z1870 100) u108 108),Z2797,Z3907⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),(R u121 Z3037 121),Z4145⟩,⟨Z1294,Z2367,(R u120 Z3307 120),Z1294⟩⟩,⟨⟨(R u1 Z421 1),(R u79 Z1591 79),(R (R Z2616 u59 59) u179 179),Z3665⟩,⟨Z927,(R u37 Z1914 37),(R u120 Z2894 120),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1109 85),Z2163,(R u57 Z3112 57),(R u85 Z1109 85)⟩,⟨Z1340,(R Z2406 u15 15),Z3357,Z1340⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
