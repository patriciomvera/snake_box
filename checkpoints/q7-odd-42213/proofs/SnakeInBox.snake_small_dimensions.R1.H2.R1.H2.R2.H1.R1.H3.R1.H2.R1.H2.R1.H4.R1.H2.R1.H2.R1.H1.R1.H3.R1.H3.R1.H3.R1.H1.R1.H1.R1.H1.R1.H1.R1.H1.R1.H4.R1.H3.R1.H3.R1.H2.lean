import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2722803 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4094009381) (lf 12617996332616565440534) (lf 3424565)) (node (lf 6493974569610265067656) (lf 12617949332) (lf 1585320401457250336) (lf 3539303)) (node (lf 1261025489527685140) (lf 106115691372719) (lf 69826572574767) (lf 100066027552796)) (node (lf 106113677893777) (lf 1679437) (lf 141304358969585) (lf 12885450816))) (node (node (lf 4630683653) (lf 7449468967) (lf 14967087323) (lf 3506497)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 1603336999258325028) (lf 3187075)) (node (lf 6107144219) (lf 141300197728433) (lf 141303419347121) (lf 12215148598)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 3195139) (lf 15435874371))) (node (node (lf 11208302727) (lf 62126769446957) (lf 1008927827197264028) (lf 3457357)) (node (lf 12147925125) (lf 4362575901) (lf 136904835916005) (lf 83572547584016)) (node (lf 8117414157133615939732) (lf 6778626117) (lf 2040039) (lf 16107462768)) (node (lf 100617059377319) (lf 6510223439) (lf 3408153) (lf 139652339056726))) (node (node (lf 42333143965709) (lf 132503030800529) (lf 8523604055) (lf 3440993)) (node (lf 5838659591) (lf 4362592315) (lf 62129722662989) (lf 10939990040)) (node (lf 4362346521) (lf 180325276237892) (lf 1007675) (lf 117659824472116)) (node (lf 483375) (lf 1080978823360118928) (lf 3309861) (lf 16644882534)))) (node (node (node (lf 1597573) (lf 90673421238059478307602444) (lf 14564384921) (lf 3359031)) (node (lf 1543675923) (lf 1499191) (lf 123709890896033) (lf 3244399)) (node (lf 88520954929301) (lf 1144019321196298414) (lf 110621361578709332567638062) (lf 123155772080156)) (node (lf 123705863905425) (lf 6241755205) (lf 141304358904001) (lf 125357211287616))) (node (node (lf 11074084997) (lf 11879702695) (lf 53332555816989) (lf 3293509)) (node (lf 99516071190675) (lf 104466222637210) (lf 127558718357668) (lf 3416479)) (node (lf 1286173) (lf 1153027620231151776) (lf 8892402629997261095088) (lf 1597603)) (node (lf 125905692598437) (lf 7449747535) (lf 3293443) (lf 16107724912))) (node (node (lf 1122313) (lf 106114751783081) (lf 6510338139) (lf 3408215)) (node (lf 30238247673875) (lf 4094009373) (lf 136905372803301) (lf 105562780467216)) (node (lf 6375563287) (lf 15369543813) (lf 2089175) (lf 17046986878)) (node (lf 127005875314855) (lf 62128917192781) (lf 3522841) (lf 15772418144))) (node (node (lf 112710479126669) (lf 3557187603) (lf 123710025162959) (lf 3539297)) (node (lf 118207768879251) (lf 69823350956087) (lf 7315693613) (lf 13087473688)) (node (lf 6510092321) (lf 180325276221448) (lf 208915397443676) (lf 105565330604086)) (node (lf 1532077) (lf 14832672917) (lf 3162411) (lf 2031723)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 15101272217) (lf 3506487)) (node (lf 84672462880915) (lf 1396146124410372118) (lf 9445746397716005191840) (lf 3441009)) (node (lf 7969714099905612644488) (lf 1441187619047702576) (lf 1974385) (lf 131951865233436)) (node (lf 319523) (lf 14027432133) (lf 141303956119745) (lf 131954281152576))) (node (node (lf 13221798021) (lf 16040583343) (lf 6510321693) (lf 3424585)) (node (lf 86321931657349) (lf 33539064504349) (lf 61029808365607) (lf 3539325)) (node (lf 51129237020685) (lf 1597507) (lf 1007715) (lf 15033720928)) (node (lf 125906229502117) (lf 7449862223) (lf 3449251) (lf 17047249022))) (node (node (lf 92918464454791) (lf 132504104607919) (lf 69825498701903) (lf 3539287)) (node (lf 5838675991) (lf 106115557138605) (lf 1117024664621465828) (lf 123154966773776)) (node (lf 10551960982613844475918) (lf 6912925767) (lf 1761463) (lf 1597608)) (node (lf 97318121808009) (lf 62128917192721) (lf 3490077) (lf 126459138850916))) (node (node (lf 3154255887) (lf 33538661834789) (lf 1144036915530088654) (lf 3457381)) (node (lf 963870385950048390) (lf 4228341815) (lf 130307497500845) (lf 126454038577176)) (node (lf 35736342732817) (lf 1794253) (lf 208914457788476) (lf 123157516910646)) (node (lf 1925295) (lf 14765555860) (lf 3326251) (lf 16644964464)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 6376104027) (lf 3375425)) (node (lf 29139004465171) (lf 1531963) (lf 6913040483) (lf 3359091)) (node (lf 972865490711117960) (lf 1441187618913386528) (lf 1657386792662171696) (lf 1376419)) (node (lf 1368227) (lf 15906480325) (lf 1157564758318907584) (lf 14362894422))) (node (node (lf 4764917767) (lf 35737416622097) (lf 14832853149) (lf 3195211)) (node (lf 10268876933) (lf 35738221977629) (lf 1612345298024710182) (lf 3441023)) (node (lf 121508719763613) (lf 811075) (lf 811059) (lf 15436374118)) (node (lf 56628540203047) (lf 16040730831) (lf 3383707) (lf 14362173526))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 6376087639) (lf 3342685)) (node (lf 3691175955) (lf 864795044787617948) (lf 1941739) (lf 16644177936)) (node (lf 2214830097) (lf 56630687883271) (lf 141303956185305) (lf 2031784)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 3490079) (lf 139653278580836))) (node (node (lf 113261375774854) (lf 1387137825643986964) (lf 1585320401457348688) (lf 3408231)) (node (lf 18143619768329) (lf 69823216672815) (lf 69826572574823) (lf 139648178307096)) (node (lf 53330676293657) (lf 1925327) (lf 1720444884831944766) (lf 15772074038)) (node (lf 1417261) (lf 1540282755446358086) (lf 3211569) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 999917878962077846) (lf 3473717)) (node (lf 7674638256168252850316) (lf 12148048020) (lf 1585320401323032608) (lf 3178861)) (node (lf 1261021641035644936) (lf 140200686117047) (lf 69826438291535) (lf 105563585773596)) (node (lf 123705863938193) (lf 5436448837) (lf 141304358969569) (lf 13087801408))) (node (node (lf 4630814725) (lf 7449600047) (lf 14832853147) (lf 3522881)) (node (lf 10182728842672787832836) (lf 12819341499) (lf 128108474179749) (lf 3219847)) (node (lf 10404369013426366930962) (lf 141300197728417) (lf 141303419314385) (lf 12885426211)) (node (lf 10773348923200854310916) (lf 1695823) (lf 3227907) (lf 15436636262))) (node (node (lf 13355786375) (lf 62126769446929) (lf 1826911) (lf 3359055)) (node (lf 6641530511650192507012) (lf 33538661785629) (lf 128108608659625) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 6778560517) (lf 2040023) (lf 2031651)) (node (lf 96218610196615) (lf 7583965263) (lf 3424537) (lf 125359358771296))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 8523604047) (lf 3473761)) (node (lf 5838921751) (lf 69823350956091) (lf 7584194637) (lf 100065759117336)) (node (lf 6509830169) (lf 1477224662940811272) (lf 8523833435) (lf 15772057652)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 3211559) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 136904298930391) (lf 3408183)) (node (lf 1812111379) (lf 34638307581975) (lf 141302345375905) (lf 3285391)) (node (lf 119307817394327) (lf 1581121) (lf 140203907735783) (lf 125354795368476)) (node (lf 123708011454617) (lf 7315497029) (lf 141304358772929) (lf 126456722931776))) (node (node (lf 13221568645) (lf 12819243183) (lf 6241869853) (lf 3342661)) (node (lf 10268876947) (lf 1548349) (lf 129757741613220) (lf 3441021)) (node (lf 51129237069845) (lf 9445602264933595480224) (lf 9445818464107209818288) (lf 14362001443)) (node (lf 99517145063557) (lf 6375989319) (lf 3326211) (lf 2031683))) (node (node (lf 1677795335) (lf 97318524493969) (lf 53332690001999) (lf 3424599)) (node (lf 47830433718291) (lf 106115557187765) (lf 132506789388457) (lf 9664225296)) (node (lf 10551960966120767406094) (lf 1026932878448541828) (lf 2089143) (lf 12215189558)) (node (lf 127004935774343) (lf 7584096337) (lf 3244315) (lf 131956428636256))) (node (node (lf 918828891648401540) (lf 3959873587) (lf 140202833862871) (lf 3375461)) (node (lf 100615582834823) (lf 4362592303) (lf 7315497005) (lf 117657945423896)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 208915397443644) (lf 12214362166)) (node (lf 1925293) (lf 14765719748) (lf 3244331) (lf 2031851)))) (node (node (node (lf 1597587) (lf 12684992653) (lf 16711884953) (lf 3522871)) (node (lf 1220629) (lf 1396149973036613654) (lf 9445746397716005126304) (lf 3457393)) (node (lf 972865490711134356) (lf 1441187619047702560) (lf 62129856946225) (lf 16644276252)) (node (lf 417827) (lf 15906513101) (lf 141303419248833) (lf 16644571200))) (node (node (lf 1105927) (lf 16040452239) (lf 6241755165) (lf 3457353)) (node (lf 99516339658901) (lf 4094124085) (lf 61029808136231) (lf 3359103)) (node (lf 85835946946058649289785356) (lf 565315) (lf 1007699) (lf 15301640227)) (node (lf 125906229436549) (lf 7449731087) (lf 3457285) (lf 123159664394326))) (node (node (lf 92919001325703) (lf 106114751766697) (lf 6510338127) (lf 3359067)) (node (lf 30238247673863) (lf 106115557138589) (lf 1925227) (lf 125353990062096)) (node (lf 10551960982613441822734) (lf 5839052807) (lf 17249018089) (lf 14362673238)) (node (lf 128104984289445) (lf 132506252353743) (lf 3522845) (lf 15772450916))) (node (node (lf 5301739535) (lf 29140480991253) (lf 1843297) (lf 3506533)) (node (lf 1253401) (lf 69823216705591) (lf 1080994218401956012) (lf 15771828248)) (node (lf 53330676293661) (lf 1925325) (lf 2089087) (lf 125356540198966)) (node (lf 1532067) (lf 120960776175764) (lf 3391789) (lf 139654083887216)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 8255152219) (lf 3408193)) (node (lf 15944596496389) (lf 4228358203) (lf 1876069) (lf 3391859)) (node (lf 1269787) (lf 106115691421857) (lf 13577312605488510795824) (lf 12080021539)) (node (lf 1351717) (lf 13758931085) (lf 1157561459784024256) (lf 15033172035))) (node (node (lf 4765048839) (lf 62126769446959) (lf 15101305037) (lf 3244363)) (node (lf 12147957909) (lf 4362575925) (lf 1612349146650951718) (lf 3473791)) (node (lf 121508719730837) (lf 1614019) (lf 679987) (lf 1335403)) (node (lf 56628540137479) (lf 14027448463) (lf 3178773) (lf 15772336214))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 8523604059) (lf 3318163)) (node (lf 5838659603) (lf 851282596235411612) (lf 1958123) (lf 139647641436176)) (node (lf 4362346525) (lf 1035945575865442498) (lf 140754200363224) (lf 17047027838)) (node (lf 1044928033423917192) (lf 132505178579089) (lf 3522847) (lf 15435915366))) (node (node (lf 26939175854089) (lf 11363464594523139899412) (lf 12986944728738600452128) (lf 3424615)) (node (lf 18143619751945) (lf 8523341879) (lf 62129856897103) (lf 10469269532)) (node (lf 53330676293649) (lf 1794243) (lf 1720444884026638398) (lf 131953610063926)) (node (lf 3288703013) (lf 1540282755446358038) (lf 3326257) (lf 3288703013))))) (node (node (node (node (lf 1204357) (lf 7315365933) (lf 15101272279) (lf 3506485)) (node (lf 7674638256168252850312) (lf 103366241058964) (lf 141302345490641) (lf 3309933)) (node (lf 1261025489527685128) (lf 140200686117039) (lf 69826438291503) (lf 13087506460)) (node (lf 123708011454621) (lf 6241787981) (lf 141304358969537) (lf 117660629778496))) (node (node (lf 78582687194285503361908741) (lf 7449468943) (lf 1810525) (lf 3547567)) (node (lf 10182836931262867980292) (lf 12685107355) (lf 129757943210180) (lf 3375485)) (node (lf 119859250954395) (lf 869299194305052832) (lf 9445818464107210014928) (lf 12886237248)) (node (lf 10773348927598900822020) (lf 5436465223) (lf 3252619) (lf 1925187))) (node (node (lf 11208417415) (lf 11215908654132681342992) (lf 53332690034775) (lf 3457359)) (node (lf 1237015) (lf 4094074925) (lf 132506789404841) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 11953940561512599404548) (lf 2039991) (lf 2031779)) (node (lf 127005338443943) (lf 6510223437) (lf 3473689) (lf 126458870415456))) (node (node (lf 95117487743109) (lf 3691421747) (lf 123710025195735) (lf 3490145)) (node (lf 47832446984199) (lf 35738356211759) (lf 7584194605) (lf 105563317338136)) (node (lf 4362346513) (lf 180324605132808) (lf 8523833403) (lf 16644472884)) (node (lf 1433773) (lf 5839151123) (lf 3227943) (lf 16107044971)))) (node (node (node (lf 1335431) (lf 15906250925) (lf 123709622509721) (lf 3424567)) (node (lf 10134659219) (lf 1396149973036711974) (lf 9445746397716005191888) (lf 3375473)) (node (lf 119307280507017) (lf 35738356260913) (lf 132507191861423) (lf 126454307012636)) (node (lf 123708011454609) (lf 7315628109) (lf 141303956250849) (lf 12885778496))) (node (node (lf 13221601413) (lf 12819226791) (lf 6510321741) (lf 3375433)) (node (lf 10537312403) (lf 35738222026781) (lf 1062977070777794724) (lf 3473789)) (node (lf 51131384569883) (lf 1153027620231053472) (lf 9445818464106941382832) (lf 14362632278)) (node (lf 125906229469349) (lf 7449731143) (lf 3350935) (lf 2031811))) (node (node (lf 1677795333) (lf 132503030849705) (lf 69825498701911) (lf 3473751)) (node (lf 1677910023) (lf 106115557187741) (lf 136904835899561) (lf 13087408144)) (node (lf 10551960982613844508694) (lf 5839118407) (lf 1892567) (lf 12886278208)) (node (lf 8486322024707295297670) (lf 6510223377) (lf 3277083) (lf 16644833376))) (node (node (lf 1171471) (lf 3691405331) (lf 140202833862863) (lf 3391845)) (node (lf 118207768879239) (lf 69823350956079) (lf 110016382146554406048989228) (lf 123155503644696)) (node (lf 35736342732825) (lf 1695949) (lf 208915397312572) (lf 13087719478)) (node (lf 1433763) (lf 14765719700) (lf 3260715) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 15906349229) (lf 136904298930329) (lf 3391803)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 9445746397715736690848) (lf 3482023)) (node (lf 972861642219094152) (lf 11806208975238779502624) (lf 62129722499121) (lf 139648446742556)) (node (lf 811043) (lf 14027432077) (lf 1157564758855909600) (lf 139650862661696))) (node (node (lf 1543626759) (lf 8781505959783715618958) (lf 12839366271999406604316) (lf 3490121)) (node (lf 10537345173) (lf 4094124061) (lf 1612349146651181126) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 581699) (lf 1007667) (lf 15302156388)) (node (lf 8412526040113556504708) (lf 100949364644900102929432590) (lf 3514795) (lf 125358687682646))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 8523620447) (lf 3391835)) (node (lf 47830433718279) (lf 106115557073053) (lf 893035) (lf 15771762704)) (node (lf 1318945) (lf 6912794631) (lf 17249018073) (lf 15033761888)) (node (lf 792726454291169416) (lf 123709085573265) (lf 3359007) (lf 131956697071716))) (node (node (lf 113809185431687) (lf 1387141674136125476) (lf 53332690051153) (lf 3539301)) (node (lf 18143619768341) (lf 8523341883) (lf 1067481769849749676) (lf 131951596797976)) (node (lf 35736342700049) (lf 1695939) (lf 1720444884832075870) (lf 126456051843126)) (node (lf 1925307) (lf 1761367) (lf 3440943) (lf 17047683198)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 6376087635) (lf 3440961)) (node (lf 29139004497941) (lf 4228341811) (lf 1603340847750594628) (lf 3252619)) (node (lf 1946378259) (lf 141300197744817) (lf 1657386792661942320) (lf 12080930868)) (node (lf 55528894341157) (lf 15906611405) (lf 3162371) (lf 15033983072))) (node (node (lf 9597689991) (lf 62125695688721) (lf 15101304989) (lf 3293515)) (node (lf 10537312389) (lf 35738221912093) (lf 1071984270166769830) (lf 3506559)) (node (lf 121508719730829) (lf 1630403) (lf 1666398938913718322) (lf 1925283)) (node (lf 10846928735012479320070) (lf 16040714383) (lf 3277077) (lf 131955757547606))) (node (node (lf 684626317392527492) (lf 106114751733905) (lf 69825364418639) (lf 3375457)) (node (lf 47832446984211) (lf 1564735) (lf 1941613) (lf 85772107743256)) (node (lf 6509830173) (lf 1035941177349128326) (lf 1040507) (lf 100067638165556)) (node (lf 1044931881915957384) (lf 132506252353681) (lf 3178789) (lf 15772467302))) (node (node (lf 44533509398543) (lf 1387141674136010772) (lf 1585320401457348640) (lf 3457383)) (node (lf 10330320810210796666888) (lf 106115691405495) (lf 62129856897071) (lf 10940022812)) (node (lf 106113677893785) (lf 1925339) (lf 14093884496544365527102) (lf 16644489270)) (node (lf 4094042157) (lf 1540278906820018198) (lf 3375413) (lf 4094042157))))) (node (node (node (node (lf 1335429) (lf 7315234829) (lf 16711885015) (lf 3522869)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 141302345474257) (lf 3211631)) (node (lf 1261025489527668744) (lf 1144019871287689390) (lf 110620845065368920025317422) (lf 117658213859356)) (node (lf 106113677861009) (lf 5436448781) (lf 141304358904033) (lf 123158187999296))) (node (node (lf 10000343173) (lf 91277957943850287122137102) (lf 6510321755) (lf 3227973)) (node (lf 86321931657363) (lf 12819325083) (lf 129757943210148) (lf 3391869)) (node (lf 119859250946194) (lf 1153027620231151792) (lf 9445818464107210014896) (lf 1335363)) (node (lf 99517413531813) (lf 6376005711) (lf 3260675) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 11216124826914795126800) (lf 69825498701915) (lf 3359063)) (node (lf 1677910035) (lf 4094074909) (lf 136904835915945) (lf 100065222246416)) (node (lf 4228079639) (lf 15369609413) (lf 2089191) (lf 17046683683)) (node (lf 100616656707719) (lf 7583965261) (lf 3490073) (lf 15033262176))) (node (node (lf 95118293082253) (lf 3959857203) (lf 140202833862875) (lf 3514795)) (node (lf 100615582834835) (lf 4362592311) (lf 7315693645) (lf 10201096216)) (node (lf 6509830161) (lf 180325276237832) (lf 7315628093) (lf 139650057355316)) (node (lf 1417379) (lf 14564237461) (lf 3309863) (lf 16108052592)))) (node (node (node (lf 1597575) (lf 12684992677) (lf 16711950553) (lf 3473719)) (node (lf 10403111059) (lf 1396149973036711958) (lf 8302034753247350751392) (lf 3408241)) (node (lf 720660063086346376) (lf 11806208975238779502624) (lf 9372022478413690945710) (lf 15771861020)) (node (lf 303139) (lf 100344827939109294114897932) (lf 141303956250817) (lf 15772155968))) (node (node (lf 13221666949) (lf 12819226767) (lf 53332555702301) (lf 3408201)) (node (lf 12147925139) (lf 4362575931) (lf 1892455) (lf 3506557)) (node (lf 51131384602653) (lf 1153027620096835744) (lf 9445818463007429755056) (lf 15033172003)) (node (lf 125905424130181) (lf 5302181903) (lf 3416479) (lf 17046683715))) (node (node (lf 1677860873) (lf 106114751783057) (lf 6510338135) (lf 3490135)) (node (lf 3691192343) (lf 103916399665309) (lf 136905372803241) (lf 117657408552976)) (node (lf 10551960982613844508686) (lf 6912860231) (lf 1892535) (lf 1376323)) (node (lf 92919941079177) (lf 7583965201) (lf 3375389) (lf 139653010145376))) (node (node (lf 1140973575) (lf 1482805) (lf 1008928926708973774) (lf 3424613)) (node (lf 118209782161559) (lf 8523358271) (lf 132507057823949) (lf 125354526933016)) (node (lf 53328528777241) (lf 1679555) (lf 1711434935858593852) (lf 117659958689846)) (node (lf 1532079) (lf 14497120404) (lf 3309867) (lf 17047576702)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 1117015867454570648) (lf 3350935)) (node (lf 29138736029715) (lf 104465886920854) (lf 9445746396616225063072) (lf 3539313)) (node (lf 972865490711134344) (lf 1441187619047604256) (lf 1657386792662171728) (lf 1376291)) (node (lf 1351843) (lf 14832738501) (lf 1157564758855909568) (lf 14362001475))) (node (node (lf 2617434119) (lf 1450033) (lf 15101305051) (lf 3162443)) (node (lf 99516071190661) (lf 35738221977645) (lf 1612349146651181094) (lf 3408255)) (node (lf 85837127663781805736230924) (lf 680003) (lf 811091) (lf 15435874339)) (node (lf 1368103) (lf 14966989007) (lf 3547567) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 132503030833321) (lf 69825364451415) (lf 3178845)) (node (lf 47832447000599) (lf 103915996946589) (lf 909419) (lf 131951059927056)) (node (lf 2214830105) (lf 56630687948871) (lf 16712016089) (lf 1925288)) (node (lf 1044931881915957412) (lf 132506252353741) (lf 3473695) (lf 16644866148))) (node (node (lf 113811198697607) (lf 1387141674136125460) (lf 53332690051105) (lf 3359079)) (node (lf 13745439023113) (lf 4228309039) (lf 1957999) (lf 16644243480)) (node (lf 53328528744465) (lf 1794255) (lf 1720444884832075838) (lf 12214689846)) (node (lf 1053944579064430754) (lf 52232641470487) (lf 3178801) (lf 1053944579064430754)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 104576584825608357357961242) (lf 3473729)) (node (lf 29138736029701) (lf 4228341787) (lf 1603340847750594596) (lf 3449251)) (node (lf 3959660571) (lf 106115557105825) (lf 1657386792527724592) (lf 12214255651)) (node (lf 55528894275589) (lf 15906480269) (lf 3187075) (lf 15302418532))) (node (node (lf 10134560903) (lf 35737416605713) (lf 14832738461) (lf 3342667)) (node (lf 12147990677) (lf 4362575917) (lf 132506789404901) (lf 3539327)) (node (lf 6936696433977169445004) (lf 1613893) (lf 2089209) (lf 16107044899)) (node (lf 10847144907794593103878) (lf 1712209) (lf 3375385) (lf 16644751446))) (node (node (lf 1155085) (lf 132504104607913) (lf 6376054863) (lf 3408225)) (node (lf 3691175943) (lf 35738356244535) (lf 7584194661) (lf 10200834072)) (node (lf 2214797329) (lf 5436399685) (lf 1007707) (lf 13087703092)) (node (lf 1044931881915941000) (lf 1080987069898670284) (lf 3227941) (lf 131956831289446))) (node (node (lf 44533509398537) (lf 12617949348) (lf 12986944728738600452128) (lf 3506535)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 69826572574799) (lf 98966515908636)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 1153061708313116862) (lf 139650191573046)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3391797) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fde0ad82e70625 0xfe23fcc35107f1 0x19823fdc3570896 0x15e23fec5c30d3e) (w 0x200617d87ff8aba 0xbfe17f830503ed 0x19b2401c5330af1 0x2016347866d8d52)) (q (w 0x16fc2dc864707fd 0x113c404c105100f 0x1ae1cd806a9017 0xa02406c44f07fd) (w 0x1ad4323480f85a6 0x1822409c62d1023 0x115440048158d6a 0x206635486a6902f))) (q (q (w 0x11f42b4881b8cbe 0x207e273842d103b 0x16742cf85dd0345 0x13e42bb45dd8002) (w 0x208e40885be9043 0x20962bc8535051d 0x16c42da86b90c22 0xfea413c64b0c9e)) (q (w 0x99414748298a76 0x1ad4359482b81c6 0x15e4417c6a5105b 0x20c62ae84610ada) (w 0x15a4419c8190d1d 0x27413b48358a2e 0x20e629d82b9106f 0x12d2406c0d11019)))) (q (q (q (w 0x2ec1f6483b8932 0x16e434c853c907b 0x20fe354861a8d33 0x1972420c6a30c71) (w 0x211635988438d6a 0x162c24848478902 0x212e2c1855a9093 0x1932300c69f0c01)) (q (w 0x17f2426c67d0d2a 0x13343c4484f902a 0x191a3a6c74d0f26 0x21461fc88439086) (w 0x1884429c6670cc9 0x215e41f85fe90ab 0x15d242cc85308fd 0x14cc2ba485b8aba))) (q (q (w 0x15da42fc3f910bb 0x1f4c0fb48618aba 0x218e0cb81a7035a 0x1574432c2e90af1) (w 0x21a635a861890cf 0x1a92435c619062d 0x205430c486d8d6a 0x1bfe05d86fe90df)) (q (w 0xcba438c25303ed 0x150c3e0487384be 0x1a3243bc53f10eb 0x21ee33b88798d6a) (w 0x1d9a2e8c5b50ba1 0x1aa4347487d8176 0x17bc32d863c90ff 0xa02440c1e306d6))))) (q (q (q (q (w 0xecc42f4883815e 0x16b42f843af875e 0x200c1fc45f183c6 0x11fc422880090bf) (w 0x1bfe05a86fe910b 0x52443c6a90bfd 0x18123d6c7450f5a 0x21a435948898cce)) (q (w 0x65c0cc81da90d3 0x223635a86769117 0x158c2bc488f8cd6 0x17be2f781e29123) (w 0x147443cc8790d65 0x225643c85769127 0xfea44bc0bf0501 0x191c35988999006))) (q (q (w 0x21bc189489b8b72 0x16e43048290913b 0x180630086aa8c13 0x10c42b6489f8ada) (w 0x228e02481189143 0xc4a452c82f0ad5 0x227414648a78c32 0x20fc35348a985d2)) (q (w 0x462455c313107f 0xe6427948ad8162 0xdac4208686915f 0x193c42f48418a0e) (w 0x18442d885b50d72 0xba4226828d0c1a 0x16d634f864a8b63 0x217e1fc864b8d72)))) (q (q (q (w 0x16c429a853b10ca 0x1a7c31845b1889a 0x22ce1b386611163 0x1a7c30648b58902) (w 0xa3445bc6b90c1b 0x1a742d148b98af2 0x13ca45dc0010bd6 0x22f625284a90422)) (q (w 0x15b245fc4dd0ad5 0x15b2460c5af0d4e 0x231624188c39036 0x18ea463c26504e9) (w 0x14c424f48c98d3a 0x233622683f89197 0xa32467c2e9062d 0x99414648d18a72))) (q (q (w 0x234e4228578851b 0x22ba2d5c5ad0b55 0x77c254820d0a42 0x11e22d6c1ad094e) (w 0x235635e88af90a6 0x1a9246bc81708aa 0x199c32748d99022 0xa3246dc6110c9f)) (q (w 0x15742b648dd85d2 0x115417d88b891bf 0x206c24148e18aba 0x239617e832891c7) (w 0x11f242ac8550625 0xaac195485190a2 0x1dcc26f877a91cf 0x23ae455856c91d3)))))) (q (q (q (q (q (w 0x9dc42bc8570625 0x23be1e5848291db 0x11f2478c8c308f9 0x23d640688f39086) (w 0x15aa47bc8db07fd 0x236c14848f9907e 0x35c13283ff11f7 0x23fe272856a91fb)) (q (w 0x18d2405c0d11015 0x144c2b546358cce 0x17262db85c89203 0x1202481c4dd0a4d) (w 0x168c000490587a2 0xe4c27a45a38b4a 0x15a22d2c5270a5a 0x16dc30949078716))) (q (q (w 0x24261e588d68c27 0x78a303c5b70c0d 0x6c413f48bb9176 0x17ae2f581e28363) (w 0xdaa485c5310939 0xb2c0fb463b8c76 0xb5c16781f6921b 0x20fe41f857085af)) (q (w 0x1a4a487c3cd0db5 0x244633186938d2a 0x1702489c4830a3e 0x18ba48ac5ff0d52) (w 0x16dc34b49178cda 0xa022dbc6230a3e 0x1a543194697841e 0x219248cc5c50c67)))) (q (q (q (w 0x14d42bc48658a6a 0x167c2ce80009237 0x167e40885fc8b3b 0x202a47dc8fb07f9) (w 0x1a7c2e1480b82c6 0x40448ec61d0b87 0x24861738292923f 0x2032491c04d020d)) (q (w 0xfb22dcc5b90c8e 0x24960498647884a 0x249e1f8833f06c5 0x11f2494c44f0f81) (w 0xd24254492b8cba 0x24be29d83fc925b 0x24c62ae82e911d5 0x24ae0b784311255))) (q (q (w 0x15b2499c09f020d 0x17fc35382770a6a 0x17fe32f85af8b5e 0x4042e3888904ed) (w 0xffc42184809113 0x24de48c8104926b 0xf7a49cc3cb1269 0xf7e0428081072a)) (q (w 0x137c3ca858f0fe5 0x24f602c87529277 0x11e2470c1b711c1 0x1aa432f893f8796) (w 0x215c13a49418d4e 0xb1c0ae88f090af 0x251626f85689287 0x251e27282c50ad5))))) (q (q (q (q (w 0x11e24a4c3c508f1 0x188418c48439086 0x199624186650cce 0x24324a5c16908f9) (w 0x83c16c490d85a2 0x250e2188942929b 0x21e428c494f8aba 0x213c13b49518aea)) (q (w 0x254e207855a909f 0x25562548399094d 0x109424e833f07e5 0x247c18c49578a62) (w 0xb040b68318923f 0x256e35a866a92b3 0x257623082ef0af1 0xffa44ac8950a31))) (q (q (w 0x12d24afc35108c2 0x24324b0c3fd0a6e 0x258e1968329049e 0xca4197825905fd) (w 0x259e1e7836692cb 0x15d24b4c09301fd 0x484440496b89f2 0x256c359496d823e)) (q (w 0x224e44985748d67 0xc1a4adc69f0d71 0x7da183c1e503d2 0x19da166c2cd05aa) (w 0x137c25b856b10da 0x61419746778932 0xd9c48c80fe90db 0x140c28288809233)))) (q (q (q (w 0x25c629b84b892df 0x14644b9c69f0d21 0x45a4bac4b70cf6 0x13e433b49778082) (w 0x137c4ba46778aba 0x20024bac49909f2 0x223c24f497988c2 0x25ee128832c911f)) (q (w 0xcb419783010599 0x7dc16688e492fb 0x23964be825b04a2 0x19ba4bfc121083d) (w 0x1ad42e7466f8d3e 0x4844bf81350ca6 0x256c33d45cf87c6 0x224e2ae88928ca7))) (q (q (w 0x125233ec6950cf9 0x11a424a495b87a6 0x167c13d497f87a6 0xf9413480990802) (w 0x25b6038896c8b3f 0x47403780711175 0x5640a68151023e 0x47e26f856a80df)) (q (w 0x44a338c6950ce1 0xfca013c117004e 0xa8c4a648bb884a 0x18c24a6c2830502) (w 0x96c0fb463192e6 0xca419782fd0602 0x260617e81f692e7 0xfba4c1c3510f79))))))) (q (q (q (q (q (q (w 0xc2419249858176 0x26261e78368930f 0x24c5c2fb1061 0xb7419445ab8b56) (w 0x944486498d8556 0xcb4180890c931f 0x38c3bd4991865e 0x265617788309327)) (q (w 0xa0a4cbc1ef05b1 0x21a42bd49998366 0xa0a4cdc4f9062a 0xc07846978d2e) (w 0xbbc4cd499d800a 0x21fc28c499b88c2 0x189431146a78d4e 0x21fe35f83150c47))) (q (q (w 0xa5a18ac2ef0629 0xf3c28f42298452 0x26861ee8086933f 0x268e1a884990971) (w 0x13e425d86530af5 0x1a7c33d49a586a2 0x1a7e22184908cf7 0x269e0f281ef05b5)) (q (w 0x8a618082290659 0xfba4d4c81306cd 0x2e408c802b8056 0x157443f895c9357) (w 0x18942ed49ad85de 0x229645287fe8bb7 0x1c024aec55d12b9 0xb0438649af8582)))) (q (q (q (w 0xdac46486269363 0x26444c789729193 0xb4412d832e92e7 0xb6016806a84b7) (w 0xd6a035c4db0a1d 0xcf41ae435b867a 0xd2e19d834a867b 0x13ca0e6c1990399)) (q (w 0x136427a435d89b2 0x6d60cb81b489e7 0x203a27ac4091309 0x1354276450f8166) (w 0x6f60c881bc89db 0xd120dfc191037d 0x63c0d043458666 0x142626b85088343))) (q (q (w 0x68a283c4d70a0d 0x63c0d241a3831e 0x203e068895e834b 0x173a1d7c45d075d) (w 0x135c4b745cf88b2 0x17760c785dc92bf 0x22d4c5a90001 0x169c00045a18b42)) (q (w 0x962d980248003 0x78a2d3c5e903c5 0x17cc10441e38bda 0x89e2fa82268413) (w 0xdaa150c6150541 0x18e41b545b38c6e 0x17b631e836a8bd3 0xe3a1b5c63f06d5))))) (q (q (q (q (w 0x190c1da438f8c82 0xed632283b48be7 0x14f220fc655083d 0x1ad42ea453d8d36) (w 0x17ce35a85f28bab 0xa82104c6a90411 0x1aa420f42a18d52 0x14f6354853c883f)) (q (w 0xe3a012c6950049 0x1a541da438f8d2a 0x171e33385c6876b 0x174a2ecc6670bb1) (w 0x1a842d345d38c4a 0x16ce35085b28b4f 0x17a22d0c6a30b41 0x1a742ef45e98d46))) (q (q (w 0x179634e85e48bbf 0x22fac69d0c4d 0x1a2c0f140018d16 0x185632d862883c7) (w 0x17b22d4c65b0b51 0x185c2fd45ed8cb6 0xdd61ba80148bf7 0x5219dc33b0029)) (q (w 0xdbc00a43318662 0xdee1bd801486df 0x5230bc7510029 0x1e0c00a46258f3e) (w 0x18a63d880148c4f 0x5231bc7a90029 0x1db400a46398f32 0x18fe3d180148c7b)))) (q (q (q (w 0x52320c6e90029 0x1d7c00a46438f3a 0x195636680148c8b 0xdfa00ac7050029) (w 0x1ca41bf40138026 0x26004837e8cb7 0x196a007c00f06fd 0x1c9c198437f8e7a)) (q (w 0x185e38c86168663 0x189a312c7350c49 0x1d2431446278e4a 0x18de3a086368c53) (w 0x18f231cc72d0c71 0x1ce431f463d8e42 0x190637086408c7f 0x1912321c7310c85))) (q (q (w 0x1b1432a46458e3a 0x5637e80148cab 0x1eb22d6c4cd0b59 0x1fac004800f0026) (w 0x199e336849e8cb7 0x1a2e07580e70675 0x1a5607580e70f59 0x1a6e17380e3051d)) (q (w 0x1a7635f8613051d 0x38c13282fb12f2 0x47c09685688d43 0x1adc2ed8819029a) (w 0x118417d89790d7e 0xa0a351c4df0aba 0x137c4cf46a9835a 0xe2c44046b58486)))))) (q (q (q (q (q (w 0x127c25084d503fe 0xf941a985a28717 0x17b2362c3fb07fe 0x1dfa366c45f08b2) (w 0x1a6a374c2ef05ce 0x6ac141470584ca 0xf4e1e9848c8e43 0x20642b88957023d)) (q (w 0x1ad426f868f0cda 0x5344b681508e53 0xcb239ac15100e6 0x9644c04305860a) (w 0x1cf61978329049e 0x15a23a8c17911dd 0x19b440c849f0a62 0x96412781f68ebf))) (q (q (w 0x1e0e06485a28edb 0x11f23ccc4471121 0x211423e479d8892 0x1e8e136828e8f3f) (w 0x42de40c98192 0x16f605f83ec8003 0x12d23d4c0950b51 0x224624c87b189f2)) (q (w 0x1e0a17ac2f50af1 0x33c147478381a6 0x184c416882492af 0x1272412c6690cba) (w 0x157408f496d89be 0x26062b0856c92df 0x8742bb498f856a 0x17ec1b549918436)))) (q (q (q (w 0x86c10c82928bf7 0x26ce0fe8570933f 0x12e2000c0010149 0xec425a40398072) (w 0xdc01c40a58756 0xc4a1d5c4990073 0xc419d49b585c6 0xabc1708312936f)) (q (w 0x4c00786249373 0x7fc4d949bb8012 0x26f62e381009367 0x26da4dfc0bf07e1) (w 0x15942bb49b7832e 0xfbc1cb84409383 0x17b434284ec9387 0x26d615789b48d0b))) (q (q (w 0x4c004800f0c71 0xb0438949c58f76 0x22ce4598482938f 0x27262e1861d0625) (w 0xa3a48ec91d020d 0x219640a882d10ca 0xda62e2863306d1 0x7f424f85310add)) (q (w 0x206433681ff03f6 0x27361a183649397 0x15e244bc2d3112d 0x22dc40b49cf905a) (w 0xfbc1cb834a93a3 0x1405789d387da 0x22ae45588de800b 0x23c23cfc79f0ffd))))) (q (q (q (q (w 0x275e22a89d58aba 0x23aa4ecc6130d01 0xc4a475c4310582 0x111c2f648f991f2) (w 0x111c31d49db88a2 0x101c1f649dd88a2 0x27860cb827e93bf 0x278e08387fd0901)) (q (w 0xa3a4f2c2d3050d 0xc624f3c619102a 0x20fe15f84e5107e 0x21ac432c2e910c9) (w 0x21142ba486b85d2 0xb5c14049e988fa 0x12c08249eb817e 0xd04273849c93db))) (q (q (w 0x33c173828e93df 0x27ce1cc834a93e3 0xa42052c0a50901 0x17ac2d487830376) (w 0xe9425a47838bde 0x1422052c0a50752 0xccc1b043a58d0e 0x114c2404509866a)) (q (w 0x248606789208d0f 0x49a4fac2bb0ad5 0x10c440e4127811e 0xf3424049f782de) (w 0x31414b49f982ee 0x13e42ae883493f7 0x13e42ae8950906b 0x1adc40c811e92a3)))) (q (q (q (w 0x1a8e07186a293fb 0x225626f855d1129 0x27fe32e881107f5 0xfea23fc81b08fd) (w 0x27fc23e4a018a66 0x253e22a894e93ff 0x1ffc2ae88c10d6d 0x23c2501c431058e)) (q (w 0xd4449a4a058a66 0x28261e5844f140f 0x282e27d834f0969 0x244628e89110905) (w 0x283612d82ff0651 0x283e089803f0231 0x2846478853313fd 0x1fe2471c8e30ae1))) (q (q (w 0xd441ff497192e2 0x2856469847c9427 0x13fc1a683af0be5 0x12d21d7c82d1022) (w 0x285e1ff85f3909a 0x28660c0876d065d 0x12e24b6c49912d9 0x21e428b4a1b909a)) (q (w 0x287620283ec90f3 0x2586408888d12c1 0x27fa50fc499093d 0x109c2228a2187c6) (w 0x23bc40d85709447 0xc62512c42d09c6 0x35c1fe49b39366 0x28a61328276944f)))))))) (q (q (q (q (q (q (q (w 0x1812515c2e90f5d 0x164424849bd937a 0xfac01783ec945b 0x176c17d814c805f) (w 0x28be40b84550d7e 0x120a456c0591159 0x2740804a3182de 0x28d60bc81009467)) (q (w 0x28b42c18a2b0f01 0xba44134a2b8922 0x133c3a74a37889a 0xf2c51dc7a71473) (w 0x18cc199833506c2 0xc444808576947b 0x1a6430d86b70d4a 0xcdc13282bb0a7a))) (q (q (w 0x2406174855d0672 0x28fe19b8335144d 0x20f2482c1671209 0xf742494a418822) (w 0xcdc19a83fc9487 0x291e1ea8494948b 0x402524c6070ce9 0x292e40688239046)) (q (w 0x255a411c82307f9 0x14f4324495784ca 0xfb41cb83ee949b 0x270e4e183ec949f) (w 0xaec528c9e70625 0x29560be811294a7 0x295e20a85910ab5 0x13e441086530969)))) (q (q (q (w 0x1d3a52cc339066a 0x15043d04a5b898e 0x28e651c855a94bb 0x291252dca5b0f41) (w 0x1e8406b84f90be6 0xcd42a185410f2e 0xbec4ab4a458672 0x297e2ec861092af)) (q (w 0x33c4f882e7029a 0x1274402851694c3 0x298e264855a900b 0x14b2532c04f0209) (w 0x13dc36587a704c2 0x12d41df83cd0796 0xce4199833506c2 0x299e22688668667))) (q (q (w 0x16042c787af0f02 0x16043d788cd0c96 0x25aa325c337066a 0x29a622688cd8aba) (w 0x772200c0e30801 0x297c1474a6b80a6 0x5841894a5f829a 0x242537c2e714db)) (q (w 0xcb2538c0e90152 0xd72116c1d7045a 0xee42bf4217842e 0x62c24a43b9876e) (w 0x29d629f87ae94e7 0x1e8247fc2bf11fd 0x14fc2a087af0f62 0x22343d58339066a))))) (q (q (q (q (w 0x29de174828e8f63 0x1eaa53cc55b0f55 0xf3c28e4a7594ea 0x62c36587810486) (w 0x110c20046cb8312 0x291437386cb092a 0x19fc32785430f2e 0xcd453a84f9096a)) (q (w 0x1eac3b58339066e 0x29e452d87b10d1a 0x28e43d344018f56 0xd72200c7ab0802) (w 0x29643d346cb842a 0xba452e87b18aba 0x16342c887af0f02 0x1eac3b584010b06))) (q (q (w 0x19fc31a85088803 0x13e419c8335096a 0x15043d0853f0f5e 0x1eac20083bf0673) (w 0x28e6267855a8cff 0x1eac3a7867f0f4e 0x122c51587b08cff 0x1dac33f858d090e)) (q (w 0x1e8429f87af0802 0x1e9a243c7ab0a82 0x12142ad84cf0672 0xefc3d5874f090e) (w 0x22c430e44018802 0x1eac2078400890b 0x1e6c1e583388803 0x1a4c28d43398802)))) (q (q (q (w 0x122e15d8274890f 0xf2c3fc88130a11 0x150c3cb4509866e 0x19fe423857a8a37) (w 0x28ea3d8c0c5051d 0x2d44ef48138672 0x150c325879693bf 0x1e9c200879b0ed6)) (q (w 0x204e409855b0672 0x204a199c3330f41 0xf9c14148138826 0xcca515c1ad0952) (w 0x18cc33e8a3d0a82 0x1e9c3258a3f0c9a 0x1dac200879b0672 0x21a199c8130dce))) (q (q (w 0x10061ed833980d2 0xcce28d83330e9d 0x1eaa28dc1730625 0x10241f643338666) (w 0xaec189464b8176 0xccc2a287aa8dcf 0x1dae18182968e9f 0x47c352882d12b9)) (q (w 0x2ec14148138aba 0x6b405482829477 0x28fe1f384a8947b 0x21c2522c8290521) (w 0x9340ee48718492 0x10641b54a59838a 0xbe44404a5b871a 0x8840de4a5d85e6)))))) (q (q (q (q (q (w 0x120253ac4b50972 0xa0a07cc36701f2 0x2bc0484a79817e 0x35c414828e94f7) (w 0x28ca53ec811102a 0x16ac52d4a3382ae 0x15b413b856b003e 0x2ac1f74a7f84ea)) (q (w 0xb1c4504a818826 0x59c24048a18aba 0xd442d84a83879a 0x14fc2a087470e6e) (w 0x103c39745b18322 0x64c2454a858b62 0x133438b448b831e 0x2a2630c8310950f))) (q (q (w 0xd444d1884d07fd 0x10c416088f09517 0x27264e48100951b 0x22ca547c4c70e2d) (w 0x104c36f4a918796 0x6441a884b89527 0x137c24f4a95832a 0x2a662098984952f)) (q (w 0x1d0a390c0c10e41 0x56c1894a9b8a8a 0x217642e83fa953b 0x2a7e54d80e30e3d) (w 0x150c2ad8a850e55 0x1cdc2268a8a950b 0x64429f85410e8e 0x2a8e54a87369543)))) (q (q (q (w 0x1c5a552c8b70aed 0x15045514aa7899e 0x127a555c88d1553 0x63c26f8aab0cd6) (w 0x16444a94aab832a 0x1cca543ca87155b 0x150c3958a871556 0x2aae0c5832c950f)) (q (w 0x2a1c39f8aa71559 0xba454f8294950f 0x64c0c8853f0e8e 0x150c3958a9b0e3e) (w 0x2a8a54fca870e46 0x150439b4a8f951e 0x2a142c6873f09f2 0x1d1c2ae82e90aee))) (q (q (w 0x19f435f8a8f0a7e 0x1c8c54f860f0c26 0x1cac54d871f150e 0x223c54a4a858a86) (w 0x1cfc399873709be 0x1c5c26784cd098e 0x150c3958195031e 0x1d1c5348736832b)) (q (w 0x2aa23a3c53f0a82 0x2a52447c60f0cfa 0x1d1c39b86b90cf6 0x1cbc2a1872b0a82) (w 0x11342ba4737950a 0x28ac39947478aba 0x150c39580d71542 0x1cfc2c787170ab6))))) (q (q (q (q (w 0x654542872f0e6e 0x156c5498a9b0e3e 0x1cdc39f81950b1e 0x6542d88722832b) (w 0x150c3958a850e5e 0x120a0caca9b0e3e 0x6543a145b18862 0x1c5e1e688b4832b)) (q (w 0x1cbe2c4850b0b49 0x1cce1e5843108f1 0x96c48682ff12f5 0xb1c37d425b941a) (w 0x64c04980b504f6 0x1cde0ca871b031e 0x2954062888f0521 0x1d0c0c981910826))) (q (q (w 0x2a6c38f47238e46 0x9d416386fb0e46 0x221c0c787370916 0x63e0c981950e36) (w 0x183c33e8aa90e85 0x64c0c880d70522 0x63c36f8a9b0e3e 0x63c33c8aa8831f)) (q (w 0x58c240418f8e86 0x64e0c3832c8323 0xc4a0cac3b7092d 0x150c39543b785de) (w 0xd2a0c7c743031e 0x194c4b5439b8736 0x85e1cf82168917 0x296a329c4c514b1)))) (q (q (q (w 0x5cc47546df89aa 0x96e2c4825a8df7 0x2982116c2490459 0x90441f471b82c2) (w 0xf0c22e83ae8e3f 0x63c04d87a8875f 0x1cae2c38a428e47 0x1cde40a88111489)) (q (w 0xd441f280cb07f9 0x9e452484a08e7f 0x1ea646884b68e87 0xc601884a30695) (w 0x128e05d8985149e 0x20fe1e584df11c5 0x126425ac3510969 0x23463e989ba911f))) (q (q (w 0x197a475c0cb07f5 0x25ee26f88ef0ebe 0x12724c2c35107f9 0x26ee29b834109c2) (w 0x2836208818b0231 0xdec19d844107e1 0xd2c1f84a2b86de 0x24a622a89289487)) (q (w 0x137c0ae843111c5 0x1fc438987d70796 0x10c44eb87f4948b 0x1fac389825b02ba) (w 0x42c16982ab148a 0x2ec2098283032e 0x1aa2085c0bb0d52 0x104c3f54a498176))))))) (q (q (q (q (q (q (w 0x10c41e688d694ab 0x1c4c3be86d90fea 0x14341ad804694b3 0x108452140478466) (w 0x29621adc46f06e2 0x8d403b835b0afe 0xa5c16984d1008e 0x194c52240478386)) (q (w 0x28ac0e18a6b008e 0xb4c15584130812 0x1c8452a8871121a 0x292451d81970596) (w 0x43c191831b030e 0x290a023c0bb0216 0x29ec09283710846 0x1c8405d804700ef))) (q (q (w 0x292408582d30596 0x65c05d8a2a808f 0xf2c1e686d6846b 0x14c03b82348637) (w 0x42c5248a3b008e 0x1c8405d82cb05a6 0x2262023c0bb0502 0x1de071846105f6)) (q (w 0x1f32085c8cb023d 0xa02023c413008e 0x11c251435b8176 0x1c84535823488df) (w 0x74408c423585a6 0x1411a431f863e 0x2ec023831f035a 0x156c00287ac846b)))) (q (q (q (w 0x46408a8323008a 0x6b42378235039e 0x1c84023835b0176 0x1952023c0bb0506) (w 0x1b5400780090026 0x6560ca8490839f 0x86610c82210a39 0xc4211ac84712d5)) (q (w 0xc7e174826513ce 0xc8e05786a90009 0x11be01f80430805 0x128e2b184570ae9) (w 0x1346068845907f5 0x63c22b845d1101 0x3440b081048a1b 0x12041c2847c8ac7))) (q (q (w 0x1be0c7806e8ca7 0xe2a354c18f12bd 0x63c2ce438b831e 0x16860c785a08b3b) (w 0x168a2d5c18f0b55 0x63c2d445a3831e 0x17be0c785ee8b53 0x17c236ac18f0e69)) (q (w 0x63c2f545f1831e 0x169e0c785a68bd7 0x1b120f1c18f03c5 0x63c44046c5831e) (w 0x60c780008e6b 0x29723c1c18f0f05 0x63c53f4881831e 0x232e1e08734831f))))) (q (q (q (q (w 0x1efa4afc2ef14d9 0x1baa4f3c6f70812 0x279c515c4070826 0x15142a0877493cf) (w 0x1cd41a0849c9487 0x292620986f4948b 0x6fe2d485e7037d 0xd60a68035029d)) (q (w 0x53617784550ffd 0x14a252ac5a90bdd 0x188c1894a5980d6 0xbbc0a68a5b8d7e) (w 0x16c08b414d82d2 0x298629f877e94bb 0x17940de4a698a8a 0x15043f141bd8bd6))) (q (q (w 0x3c32145e58a7e 0x29ae3e480130012 0x21b2536c5ab06d5 0x2a94146486d859a) (w 0xa360dc850505f2 0x16ce2d986570869 0xcf62a6833d0805 0x9d413b801f0bb9)) (q (w 0x1db403280808807 0x111431d45dd80aa 0x21bc3fb46578896 0x99406b828e8edb) (w 0x21be2a087ea8fef 0x29fe08b808d0231 0x462542c5450ef1 0x15744104a878172)))) (q (q (q (w 0x225627c8894951f 0x1cd2549c15f0209 0x14e425a4a9589ca 0x2a7e05c8a0c9537) (w 0x1cd2550c53f0fd5 0x127c100829b0832 0x47c505821f0ad2 0x12644ba84df13de)) (q (w 0x25d62ae87a509a6 0x1eec551c35106c1 0x13342528543067e 0x25d44684aa589b2) (w 0x20b44588577154a 0x1a443368819111a 0x224c28e868f0d1a 0xdf41bc8373079e))) (q (q (w 0x8dc3f5855d09f2 0xdf41bc825d039e 0x1d5c12f87e706e6 0x125a0e7caa10fde) (w 0x15043ee4379831a 0x20b403b41cf839e 0x35c39b40779022 0x2a9e06b83fe92eb)) (q (w 0x129a0e7c1cf0fd5 0xf9429e4aa98336 0x25de0228976955b 0x11340bc80d710d5) (w 0x113451b83fe90d7 0x2ac621e8492955f 0x7c43e98863094d 0xc420f8c4d903ea)))))) (q (q (q (q (q (w 0x81424f48638576 0xf2c55242058402 0x2ace1118734954b 0x1fe255ac40f0fd5) (w 0x200e408882d1006 0x21ac5424ab78c32 0x101c20987bb0de6 0x1e3c11b8ab50f92)) (q (w 0x2a843f787eb039e 0x2ae644a87e6956b 0x1d8c15d80cf063d 0x73c3c78779046e) (w 0x1f242c68ab89577 0x156c2a187bb10d6 0x1de41748abb03e2 0x1f743c782370a8a))) (q (q (w 0x2a843f78ab510de 0xb6255cc1cf0fd6 0x74408c82810272 0x7ac51d80bb107a) (w 0x63a0e8c1cf03ea 0x134c2ae886708ba 0x221c40c82650f4a 0x186c06e80e5105a)) (q (w 0xaec188831f0c32 0x1de417481d10ec6 0x8dc2a185450f76 0xb62072c1cf0f1e) (w 0x63e13f82830166 0x2ad455c80e50de5 0x39655087ef0fd6 0x25c20e8c2bf0e69)))) (q (q (q (w 0x3943ab41eb86a2 0x7d60bc831681cb 0x17aa18fc0b30e1d 0x4620d0c1a10bbe) (w 0x8dc44a45df8822 0x133c3f384cd0fa6 0x2a843f780e50eae 0x1e3c177886f0fba)) (q (w 0x1fac55087ef039e 0x73e16e89fa81cb 0x7ae408888d03d5 0x1cd20f8c1f10ead) (w 0x104c2ad483d89fa 0x25c62a187ba90df 0x1fda4fdc4d9094d 0x16d4509489d913a))) (q (q (w 0x113406b87470d72 0x150c3f787bb09f2 0x1f9c2a087dd0a7e 0x136426d80e50a4e) (w 0x1f22550c86f0de6 0x2a142ad8aa1081e 0x104c28789c2950b 0x2a941a5450f8176)) (q (w 0xfbc3ab8373115a 0x2284387817d016a 0x22c4209850f0ec6 0x1d1c35b86b91032) (w 0x13e41be85430f76 0x16443e485410fba 0x16143f7858f0fce 0xffa1b9c6f3150a))))) (q (q (q (q (w 0x214c1e5835101f2 0x1ae42da88b10d7a 0x1fbc22684f90e8e 0x15043ee83730b0a) (w 0x16443e4858f0fce 0x15ea07cc971150a 0xba451b88290d3a 0x22ba1b9c44d01ae)) (q (w 0x219c1f686bd084a 0x104c2a280bb0ef2 0x166429483bf0f1e 0x39407c8a8508e6) (w 0x1eec22684d909b6 0xdf629f87ef0a86 0x53226cc19b03ad 0x3e43c784db8576))) (q (q (w 0xdf43b1853f0fde 0xa3c044840286fb 0x47c0dd826504ee 0x157415d88dd11fe) (w 0x206435f86070c26 0x2261748a8f0d6e 0xa020f8c11f03e1 0x1d8c15582c1063e)) (q (w 0x1f742a287790112 0x1f9c2c187ef0a82 0x1e3c1be87c90b1a 0x7c43d28a8501f2) (w 0x1adc40c80890ec6 0x1f743bc82e9151e 0x1e3c3d285410a8a 0x15742c687e701f2)))) (q (q (q (w 0xdf43e485830fde 0x20444c241f1950a 0x29d42d485e6863f 0x20a425988b886fb) (w 0xdcc2268a37155e 0x127a287c0d705d2 0x126426f875709b2 0x208435b866d01ca)) (q (w 0x6b44fd40e58aba 0x2243e987630eae 0x184c14981b701ca 0x16343f388210d7e) (w 0xba406b850f0f92 0x150c3ee87790f76 0x1fbc2ae85410a8a 0x1e3c54287a50a7e))) (q (q (w 0x3960f886f301f2 0x1d5a07cc4270d51 0x1d5a0f8c7d3099a 0x136607287e7099e) (w 0x128c0fd83c31101 0x287c28b8519151e 0x19b434686bb13de 0x223c33c888d0cfa)) (q (w 0x126426c84df09f2 0x1fbc3ee87790f76 0x14fc2a085450a86 0x3940f887a509a6) (w 0x1fe429b84b481cb 0x1d1c35c85b50cf6 0x27f42bb41f1889a 0x11e2269c4f90aba))))))))) (q (q (q (q (q (q (q (q (w 0x208226cc3cb089a 0x1aec08f8519061a 0x223433e88190d1a 0x157427c84df0cf2) (w 0x127448b83608bcf 0xfbc05a84408de7 0x2d4089470f87d6 0x1d8e48e83188eaf)) (q (w 0x209c3bcc8290d39 0x1e3e17480d710ce 0x22423d2c85f12d5 0xf1c28f47bb8bce) (w 0x14dc33d84b48f93 0x13e44b587a50d72 0xcfc45d47a586a2 0x113455347d38126))) (q (q (w 0x1f9e04b8a6c8fbb 0x15d622885030ae9 0x2702341c5a70d05 0xb2439a47ef85c6) (w 0x217e1f285a29043 0x22b62b082b30ad5 0x145a1a0c3410de5 0x1b9a457c51d03fe)) (q (w 0x99c15046e782f2 0x22e62c5857e8543 0x14aa072c0e50fd5 0x14c425b47eb87ba) (w 0x38c414869a9177 0x147246ec811089e 0x88c25b48ff8446 0x2e408a421f843e)))) (q (q (q (w 0x1d5e0be8756922f 0x15da4b8c5610ad5 0x90c28f49c385d2 0xbd62b282f493f7) (w 0x27f617082eb0bd5 0x1e8a25fc4bf0949 0x39417f40dd81ba 0x7de07281f685ff)) (q (w 0x16922d6c0e50b59 0x39416b45a581ca 0x1e8e07288bc85af 0xb3245ec0e51219) (w 0x3944be42cd81ca 0x25ce0728972921b 0x224b1c0e512c5 0x39439e400981ca))) (q (q (w 0x259607289648e7b 0x4a007c0e5001d 0x3944f5401381ca 0x96e072825a92fb) (w 0x2862472c0e511c9 0x39443849eb81ca 0x1cbe072872e90e3 0x1772436c0e510d9)) (q (w 0x62c38440e581ca 0x164c4b945dd82fa 0x286617285ee92e7 0xbfa542c2f10e69) (w 0x14c0e64aa185a2 0x6b411688bc954b 0x186030838e845b 0x15c201cc03914e9))))) (q (q (q (q (w 0x14d413a438f8576 0x65c1414a758ada 0x2abe24c84a0954f 0x46255ac4f70afd) (w 0x23c0a04ab980b6 0x2af60688a329577 0x107a55fc1ad04fd 0x27f4189441f8abe)) (q (w 0xbf617e81f69583 0x2b0e13282bb04ed 0x9d217ec30105f9 0x164c4724ac58406) (w 0x2b1e280851891cb 0x44a564c38506c1 0x2242565c17f082a 0x7ac32e484d909a))) (q (q (w 0x20ce419811e83d7 0x2b361ea83d90cb5 0x27fa50dca1b144d 0x1043d649ff82c6) (w 0x2b3e02786d8944f 0x156a568c1810649 0x2512569c4cf0b1a 0x14c314490b9216)) (q (w 0x1a944168a8e95ab 0x2b6627c81f095af 0x1bce1e584df0de5 0xa3a563c991158d) (w 0x6e425b4adb8c16 0x138c54a4add89fa 0x26264588988952b 0x158a4ffc44f13fd)))) (q (q (q (w 0xda40824adf8b92 0x2b86319836686d3 0x2b4a4d4c04b1351 0x199c2e04ae3882a) (w 0x119c236865a8ccf 0x2b9e29f87f295cb 0x2242574c1610201 0xd5c50b4aeb86a2)) (q (w 0x20a413b4aed88ba 0x2bc623087a495df 0x2c40538ad5022d 0x2c620a8acb02fe) (w 0x287a4a5c44f1295 0x15745784acb8336 0x157457887c495ab 0x13b634184ec95e3))) (q (q (w 0x1a0e1e588430ff1 0xd443fc85310be5 0x136c3fa45f38f4a 0x2bce2d189fc9087) (w 0x2bd646f882f14cd 0xc4a57bc3d7092d 0x131c3ef491d923a 0xb3419744c7899e)) (q (w 0x6640eb4af982fa 0x13342ad4afb832e 0x2bfe00d836495fb 0x2862580c6310a2d) (w 0xb744734a1985be 0x54e091815291cf 0x6f22f9c4f90be5 0x6f617182ed0482)))))) (q (q (q (q (q (w 0x1cd2171c0d115d1 0x21c40ee4ae98a02 0x97c57d488b9116 0x246e434891a9607) (w 0x16fa582c16d0e11 0x13ec41e4b0794fa 0x246e48d88ec907b 0x2392268c3e309a1)) (q (w 0x115448248e5830a 0x39600380e49613 0x20f254ac4d51529 0x56436a483d89ae) (w 0x3960c380e48dab 0x1a7a4ffc0d113fd 0x13c083469f82aa 0x295c3ca4b0b82ea))) (q (q (w 0x58437b4b0d9096 0x12e64ec84b8961f 0x16fa4ecc16d0201 0x246c18946098c12) (w 0x5cc0bc86dc9237 0x286c29c88fa9623 0x8ec2f84a1b81ae 0x26f413c4b138482)) (q (w 0x201e4038100937b 0x2aca3fec7fd0201 0x2f40a24ab3875a 0x8ac0fb40bd80c6) (w 0x2c5617187928457 0x13c1e78ae10b89 0xaf42f74ae19616 0xb0c2f742ad855a)))) (q (q (q (w 0x26ec31d42bd8562 0x26ee1fd86c507c6 0x9da585c3910695 0x7ec18c4b1784ce) (w 0x227215bc2b704fa 0xcea44ec2e702c2 0xd1c1bf800f0026 0xcdc1fc43498692)) (q (w 0xd4c4044335866a 0x299219bc0d50096 0xf8c1fd437f82ea 0x16ec0514a6588ae) (w 0x1b12051c74f0b3a 0x18da2cec5a301c2 0x245451445bb8156 0x27444449158202))) (q (q (w 0x2c6613280d702de 0x16fc443881115dd 0x20aa577c1010b82 0x2c6e17d80e311ee) (w 0x99407188f70d35 0x237640a88dc91ef 0x2c760f281e90611 0x22e136808b0e35)) (q (w 0x12e238dc93706cd 0x12e647d82910a6e 0x23ee0ee825d0db5 0x12e650d853b0971) (w 0x2c6a49bc0d71229 0x9ac52a4a1b88c2 0x12e606b84b894ab 0x282c58dc3e314d9))))) (q (q (q (q (w 0x2ad258fc9850e7e 0x30a590c96105ba 0x213c3fb4b23811a 0x2c961a887c4909f) (w 0xb8e1738b0705c5 0x2612565c66d1595 0x77234dc69b0a76 0x5bc3784b2784c2)) (q (w 0x10bc2414b298e1a 0x209c3bc88989657 0x252a3bcc2fb01c6 0x234a44cc8dd0cba) (w 0x234e193847d05ba 0x17ca4a5c15d0e29 0x1c722f9c7a50a66 0x90450c47a593c2))) (q (q (w 0x2caa4f0c3190626 0x36c2ce43c98792 0xd5c41d459d8d8a 0xf141b546c589f6) (w 0x16ee05c85ba9657 0x1f6a4ddc34d1375 0xe92596c4d7111e 0x223c4d185e90442)) (q (w 0xab44f043a5965a 0xd8400e83448bd3 0x17d432b436186ce 0x25c2d549e186c2) (w 0xe442524b2f813e 0x1c8c1564b318726 0x1de62308778855b 0x273254ec2b91539)))) (q (q (q (w 0x841b249cd809a 0xf961f288ea8043 0x5b44ec87230bd1 0xd4439f837c8bd3) (w 0x258414584ba86fb 0x35c34d428b911a 0x55c082469b9022 0x26ee4dd83fe91d7)) (q (w 0x248e39189230b51 0x17ba48cc3cf1231 0x17cc3c849239246 0xdf2599c44d0f16) (w 0x13432e8811111a 0x28dc500437d8096 0x143e22680d70a1e 0x15962b282f30af1))) (q (q (w 0x257a4ccc0c11331 0xaec500c6b10c46 0x6145164b3593ea 0x236646c856a945b) (w 0x2cde21882c711e1 0x10ac0514b3982de 0x2cee3a785a30c76 0x20fa59ec17b0901)) (q (w 0x67441e4b3f8862 0x19b433e8a1f111e 0x157c1fe86490c9a 0x137c2b589710a66) (w 0x1a9433589ef06a2 0x15be481856e92e3 0x240e0b0815f0d91 0x291a5a0c5f30fc1))))))) (q (q (q (q (q (q (w 0xb1c58c4a4788d2 0x139426f84029633 0x41400c81009687 0x6ec1ac84b8968b) (w 0x2d260c68084968f 0xdaa5a5c1b31259 0x2fc50e4b4d884e 0x2d3e37f8280943b)) (q (w 0x2d3a2f3c5e715d5 0x2d3e13782ab0582 0x25724e7c9cf0c31 0x2a525a8c64f0d7a) (w 0x24e25a9c5610abe 0x20f428b493986a2 0x25c624c897096ab 0x27bc4c2841d0749))) (q (q (w 0xe9c3368811111a 0x41438d85c10b7e 0xd4424c84af1012 0xca61668328874f) (w 0x102c569441d830a 0xdb41c88a588817 0x213e132884e94b3 0x221c40888391309)) (q (w 0x2744ec85c10b7e 0x261645e82809073 0x63a569c4cf15f5 0x63e0f9819703ce) (w 0x2a2257dc4cd0c2d 0x8dc22688030576 0x1c645718ad30e62 0x151431e471985d2)))) (q (q (q (w 0x3400380111007 0x189c3a487191513 0x63c32285430e5a 0x14fc0088007001a) (w 0x2b4e2a087388e33 0x2a2238cc7450e32 0x191439386270112 0x1c0068745031e)) (q (w 0x63e38c87410022 0x63c38cc53f0c51 0x44003800d0e8a 0x63e3a28ad30dc2) (w 0x3400380110c2d 0x2b261c48ac895a7 0x145626f851506c1 0x28ea5abc38d0b65))) (q (q (w 0x293c1a54b59832e 0x2d665ac871c96b7 0x52553caa70e39 0x24243a44b5d858e) (w 0x24262c785850e82 0x1bf421289df0c71 0x1d044a7890915b2 0x1d242c8858f0e62)) (q (w 0x1c370818f0a7e 0xffa37ec011001a 0xd443128741109a 0x133426780e308c2) (w 0x1bf42a1886f0e5a 0x4429f874915a6 0x1bf6370800d000e 0x1eb22d8c3cb0b61))))) (q (q (q (q (w 0x3400880070dfa 0x2a3c0e789608dfb 0x1eb20e7c82d09f2 0x1c00886fd1512) (w 0x28ec37046fd801a 0x1b860cb86fd0e3a 0x129c1ae819712a9 0x1cc62a186388dfb)) (q (w 0x1e9414180bf05b1 0x7cc0cb81e70e3a 0x1c7629f874883e7 0x2bec0cb81e70df9) (w 0x18e42a18744832f 0x1bf610e851683cf 0x27023d2c5430f59 0x80444042f385e6))) (q (q (w 0x27bc50f856b151e 0x115c33688190d76 0x285c33c867d15da 0x1574370849901ae) (w 0x18f41a88aeb09f2 0x151439687490c7e 0x442a1853f0a82 0x1cec393800d000e)) (q (w 0x1c008862509be 0x10f41f94201801a 0x14440cb820087e7 0x65e008800d000e) (w 0x13e42ae88330a31 0x10dc248420189be 0x5d418c463d88ca 0x10f450e47278486)))) (q (q (q (w 0xb602d802c8e77 0x4400381970f59 0x9945294197801a 0x12761af849c9067) (w 0x324147804b14a9 0x170c3068105168a 0x213650587348c1b 0xfaa3d1c4cd0f45)) (q (w 0x10f41f54909880a 0xc36186860c92ab 0x1836408888d163d 0x10944a287a311a1) (w 0x258420786a507d6 0x2b642ae84f914d6 0xd44288853f0c52 0x190406b85410c7e))) (q (q (w 0x1e944e2833b1532 0x65c1bd836f06ea 0x18fa468c6171006 0x9c42b549c18a82) (w 0x19b440c853d143e 0x137c2ae8aeb0cf2 0x271431f87190932 0x19141bd83750f4a)) (q (w 0xdbc3d1862511a2 0x150428881970676 0x103c4aa8b5c84e3 0x223453583f712e2) (w 0x13e457581f10be6 0x1e944e2833b0662 0x65c1bd836f06ea 0x189438c88d10c8a)))))) (q (q (q (q (q (w 0xcec13885110f46 0x9c64e0819706de 0x185a198c4130e1d 0x13e425a427184e2) (w 0xfce20883f286eb 0x2122138c2710f59 0x14cc1fe43f78316 0x12d63bc87f487fb)) (q (w 0xde229ec4ff10b5 0x17c21bcc59307ba 0xad615a82c9158e 0x2a605480b70c71) (w 0x185e07380eb0c71 0x191602980590c71 0x2387c0970b41 0xa2419980dd0fee))) (q (q (w 0x12dc33d822681bb 0x293c01883ee844f 0x221c40c8a748063 0xd062708340896f) (w 0x6ac2098b5b1531 0x1d9c43e875b035a 0x19a4052838a89c3 0x172417282df0cda)) (q (w 0xb044e4891f0b82 0x2960b7849913b2 0xf242b8898f1041 0x1d7c338865f0d5a) (w 0x137c56e86c5093e 0x2943ca858f0fe6 0x1fb40b784311446 0x1dfc06b84990f5e)))) (q (q (q (w 0x2762052c8770a8a 0x1fcc3ca84df0cce 0x1dfc06b858d0b22 0x24ea1c5c8770a8a) (w 0x19e42e4875f146a 0x1f3c21880a50d02 0x1dfc06b84990716 0x1832052c8770a8a)) (q (w 0xff44e689451592 0x204424c835101ae 0x1f8c0cd80a48717 0x1ab41c540a58a82) (w 0x19ac33986710c6a 0x133c3f984df093e 0x15142ad87c10efe 0x18a401980a50a86))) (q (q (w 0x24c05f80af0e2a 0x15043f1849913a6 0x6ac0cd87af0fda 0x25ea052c1ad0fb2) (w 0x1f6426787f30862 0xe2e20787cf02de 0xf2627b8929142d 0x103c3e781631495)) (q (w 0x1f0437c80d706a2 0xf242964635880e 0xf2c3f984cf0b1e 0xf263e08351077e) (w 0xe2c38a82d313d5 0x1b6c0db888b0ab2 0xd44024804f0972 0x26140f784070f82))))) (q (q (q (q (w 0x18b20f7c0930e92 0xf240f783670b72 0x1d243ca89850492 0x126420787cf0ece) (w 0x1f0406b83510fb2 0xe920f7c093080e 0xf142df8445111a 0x41440483cb0782)) (q (w 0xe2e1a884af0e36 0x18321e4c4cf164d 0x35c1a884990682 0xd043358a968683) (w 0x1b6c1e487f30796 0xe2c0248019009e 0x5e425c8b47036e 0x1fb406b863503de))) (q (q (w 0x103c3e786f90f5e 0x1f041a887d90932 0x15143bf4019880e 0x6b405285e50032) (w 0x138437c87670336 0x10b424140198fea 0x643ad40a5878a 0x21c1dd80808033)) (q (w 0x197a0f7c1810103 0xb321a0c8ef096e 0xaec42b424f849e 0x20543d880b08717) (w 0x231c0ad85fd0e2a 0x99415d86e90716 0x83c0da40b18efe 0x13340e9832f1356)))) (q (q (q (w 0x1e5458685910316 0x15144ce43c98826 0xf242a280b0880f 0xe2a058c26f0336) (w 0x15143bf86e904ca 0x2c40cd87cf02d2 0x9ec16387148793 0x261a270c093016a)) (q (w 0x6d40f281e9041e 0x74c01880b90212 0x4262a28413099a 0x97436d81671411) (w 0x3143f987cf03ba 0x29fc0aa8a088a5b 0x267429680450c52 0x314084854310ee))) (q (q (w 0x151420985410fc6 0x1812022c7cf0fe6 0x24a4270843110b2 0x1b6c1e887f50a86) (w 0x45438a8155030e 0x9940228757022e 0x9bc0cd85450efe 0x1e5405887cf0826)) (q (w 0x1fcc3fa875b0792 0x4262c7886e808b 0xf243ca8045099e 0x281a022c75b0fea) (w 0x24a40b383cd01c6 0x150c36d877f10ee 0x1f8c022805b0a8a 0x1d6c05887cf0a82)))))))) (q (q (q (q (q (q (q (w 0x24c4de40458fea 0x9940cd85570062 0x21dc2a2877f01ae 0xf261fe85688163) (w 0x150c3e080d71379 0xff637c82650336 0x138622583c11269 0x12c0dd86090209)) (q (w 0x156640a869a8a5b 0x1ab413a8535023d 0x287c33a86710c0e 0x15642fe45b989be) (w 0x150c3bf87c1118e 0xaec2a087e30a8a 0x24c19f87428ab3 0x1f6401883eb0932))) (q (q (w 0x9940cd84cd0aae 0x23ea304c5450efe 0x23f4024804f036e 0x103c3e789291016) (w 0x15043f183510ab6 0x4ec197460d8f82 0x155c30481550062 0x1dfc30681d30162)) (q (w 0x150c2a087e30a8a 0xbdc0df40b18df2 0x29f44ba8b4507ca 0x1be406887af0efe) (w 0xd4c2e4854f1022 0x120449a86690cba 0x3442278a090fc6 0x21d41e586f902c6)))) (q (q (q (w 0x16442c787cf0fe6 0x15643ca40b18162 0x1d6c3fa819b0162 0x1dfa058c0450df2) (w 0x55c04e854507fa 0x11405887150df2 0x2bda00cc7f50032 0x23c09f40458876)) (q (w 0x13942b8408d811a 0x24a423e408f8592 0xd1209dc8530163 0x1634531413f8706) (w 0xd1621c83ec85ef 0x9f21a9c0b507e5 0x23b21c1c1fd03f6 0xfce132816d013a))) (q (q (w 0x2cec43383b10aed 0x7c04c8037105a 0x23b452884330c32 0x22a449883130716) (w 0xba41f9855d04ca 0x10f41f643f38582 0x155e22689d487fb 0x109421886ff07d9)) (q (w 0x8044c688948ab3 0xb7456b856a8c13 0x8dc197832d0556 0x18262ae84df0c12) (w 0x22aa119c23300f1 0xa8c184460d85de 0x200441789448613 0x1acc54746358aba))))) (q (q (q (q (w 0x19d62a187608ccf 0x2942306c2c10c19 0x145a340c8f90a6a 0x2c2c1f5469b8786) (w 0x1bfe22a86348d67 0x30a339c8530ce5 0x19ec3d447438006 0x57c1b447618c26)) (q (w 0x6dc0e74369879e 0x127441d41cf8976 0x1a94355888d0cde 0x230c23c449d8932) (w 0x5f41828af88f47 0x1afc3b086b8860b 0x163c51c47618aee 0x2434127873c8f53))) (q (q (w 0x1ec643f87fe849f 0x12fe1a484ef097d 0x8ca241c7fd0905 0x12c2d14233877a) (w 0x115444243bd809a 0x1fee3fd87348ffb 0x642410c18914b9 0x118431a419188aa)) (q (w 0x98c2c987ea8c6b 0x1fe442f863a8fd7 0xaa41dc44d0a06 0x5f408c402b8172) (w 0x112439a48498172 0x61c131808690af 0x217e336896c90b3 0x1c6a005c00b0e85)))) (q (q (q (w 0xbac0e84743809e 0x5e44dc81f50632 0x1a1e1e0868683eb 0x2cda43ac22f00f1) (w 0x279c1f6487d8aba 0x1c3e04f870e90ff 0x82e151820b0455 0x2a32115c4af0749)) (q (w 0xeac41d43a582e6 0x1fe41ff834307c6 0x16d433d89ef0942 0x113435b86b90cda) (w 0xeae0f883510932 0xf8c41d834315fd 0x223c1ff89ef006e 0xd441d589a30ff2))) (q (q (w 0x16d435b866d089a 0x126435c867b1162 0x19ec3a784af165a 0x14dc01c40378d72) (w 0x223440883ff07f2 0x31c0668af28073 0x31c06685a28757 0x12a4496833a819b)) (q (w 0x9c6138863687f3 0x1d020d9c3f90366 0x13043ac4197832e 0x22f40d843f98986) (w 0x59436841b185fa 0x13061a484a48943 0x1caa261c18d148d 0x109c46546378306)))))) (q (q (q (q (q (w 0x11f6329847d0902 0x15aa395c0a50e69 0xc4615f831103fe 0x88e3ff822310b5) (w 0x1d0621b843b0cb5 0x185a41dcb03032d 0x7a4072461781de 0x2216207895481cb)) (q (w 0x2220d8c3010361 0xe6452c40899202 0x13861a684e08603 0xda22cec3350b39) (w 0x34c2964369809e 0xcd619a89ba81a7 0x265a296c00904e1 0x21a44af489583ca))) (q (q (w 0x15744a248a992ba 0x20de16388369157 0x5b41748a5b1385 0x232e05683ec9187) (w 0x1dfc3b487bb0ee5 0xede4e783b691a3 0x4fc1b248fb85de 0x62455c413f86ce)) (q (w 0x24ee13288ec9203 0x88a4a2c4371481 0x11343c74955889a 0xabc1358a508f1f) (w 0x2044497828e92e3 0xf3c38d492f902a 0x1d743bc876692f7 0x19d633a85450a7e)))) (q (q (q (w 0xbbc0b484551429 0xb0459f475d8aba 0x10c4332476782e6 0x2302332c1730582) (w 0x22d2460c65f0a66 0x21424c2c3c1069a 0x28224c3c44507c6 0x13f4488498d81a2)) (q (w 0x24462188a3089fb 0x3441ff49978796 0x73602081cc9373 0x11a33ac6750ec9) (w 0x21ce43987658316 0xb4412f822d0b49 0x10440028644845b 0x132c05d8047141a))) (q (q (w 0x1d941968231045a 0x97c3968873117a 0x142c98046800b 0x8b6236895a800b) (w 0xfda118c25b0ce9 0x22f433a425b88ce 0x1cb61c4890688db 0xa1a31ec4050c79)) (q (w 0x37c0514287947e 0x23b4528801f01b2 0x7e17382650716 0x28dc226882914a1) (w 0x8ec34240a382f2 0x43401540d98e6a 0x43601b87fe81bf 0xe2e22a82fb1405))))) (q (q (q (q (w 0x2292259c4b30fb9 0x27444ab47658aba 0x21ce27b85a49053 0x22960c2843d0921) (w 0x22f64ab88b71001 0x13ca476c2691559 0xfc14b439d873a 0x98c5a4403f8082)) (q (w 0x241e456873489e7 0x3e244bc8970ce9 0x27c3f340f9885a 0x9dc04b84028fcf) (w 0x26ee29a89f492b7 0xffa4dec55d1669 0x5e441f48f391e6 0xf6424b49c18576))) (q (q (w 0x157c222881c9387 0x271615f85f0903b 0x275a4ddc9bb04ed 0x206408549cd8556) (w 0x237a085c4df0cda 0xaec45449cf8c02 0x27561d2870093a3 0xa124ebc04f13c5)) (q (w 0x104c1f649df815e 0x19b440c890a93c7 0x2fc4f2490b89be 0x35c4ec49e58cea) (w 0x206431089b293b3 0x26ce15f85c10b8e 0x15c216fc2df12e1 0x157c3d14971858e)))) (q (q (q (w 0x5a400f47a3884e 0xb9c528401f8576 0x241e4a3890693d7 0x281e3758a570f65) (w 0x2852102c2051489 0x285622a82fb02ba 0x258e4b28aa112c5 0x1c1a4b4c5c912d1)) (q (w 0x16fa50ec7850582 0x3c2964a1f925e 0x60c4e1452d8026 0x28c627f867e9387) (w 0x186c2e089ed0bd1 0x17a60b682890666 0x197a05fc0bf0ce9 0x10a4510410b8216))) (q (q (w 0x20940c84445888a 0x33c22a82fb13db 0x118445e4a218796 0x13fe27f8880946b) (w 0x28de08280970779 0x2272419c2e71065 0x119c2964a398576 0x6564e18491032a)) (q (w 0x15aa233c1571229 0x25ba4e1c2c5158a 0x1822417c8cd105e 0xc5251fc5910316) (w 0x10f446543158486 0x257c4348a8e9197 0x1afc547486985de 0x257e4ab82fb0c26))))))) (q (q (q (q (q (q (w 0x203a0dec3590379 0xb4c33a435996a2 0x258e4b1867485a7 0x1d4c3bc85450e95) (w 0x1d2e29f875b0a86 0x24521a4c34907d5 0x1d6e0ab809d058e 0xd8246ac8d51199)) (q (w 0x1d6248ac4df09c6 0x98c19c474b8e96 0x267c47f43398302 0x13404f81028eb3) (w 0x178c1a8803891ff 0x178e0ad83f28073 0x261a39dc73b0ce9 0xef44994987884e))) (q (q (w 0x99c10d87fa9267 0x109c37383190a76 0x20443108277056e 0x16fc2e388870b5e) (w 0x86e0bc82bb0b82 0x16ba059c0b30ce9 0xade2e0821b085a 0x41a3fdca0510a1)) (q (w 0x23c210dc1790436 0x1472478c55f084e 0x19d228ec5011322 0x9fc33a41a7834e) (w 0xa0e141867484ff 0x19d2140c2810ce9 0xb4433a42cb8596 0x2ee05d867485a3)))) (q (q (q (w 0x30a142c2850ce9 0x2bc33a40c384de 0x2de05b8674815f 0x19d2060c0c10ce9) (w 0x9bc16d41ab8356 0xb3e167867485b7 0x6d20d6c1ad0ce9 0x16b433a41b584de)) (q (w 0xb5e16b86748b5b 0x19d227ac4f50ce9 0x253433a46978d2e 0x264613789a6929b) (w 0x19d24d3c9bf0ce9 0x29c433a497d92fa 0x281651d8674937f 0x19d251dca7b0ce9))) (q (q (w 0x28f433a464b8c96 0x290653c8674947b 0x19d2023c0470ce9 0x1c8433a43238646) (w 0x291655f86748e43 0x19d24b9c9730ce9 0x2d3c33a435b86b6 0x292e5a58674948f)) (q (w 0x19d2527c26f1645 0x6c433a48839106 0x6ce0d986748363 0x19d2005c26f0015) (w 0x251433a426f9332 0x2a60548674928b 0x19d2002c0050ce9 0x277c33a4287850e))))) (q (q (q (q (w 0x16f62de86749333 0xca233ac0e31065 0x15143df42298452 0x20ce16782848653) (w 0x1ec2092c4230249 0xd22211c2ef0486 0xdb42b68425080a 0x1ccc3e6434986e2)) (q (w 0x1af4429855d0692 0x1adc40c896f0fae 0x10441fe43498ffe 0xabe15789c48e67) (w 0x11fe218847f1141 0x26ea4e2c5330749 0x1df24ddc8871032 0x199c4b649df8a96))) (q (q (w 0x8c0d0466785f6 0x20643af890b131e 0x113c545402389be 0x2a940eb41a181c6) (w 0xae4528475f83be 0x2674013490b84ca 0x240439486ce804f 0x294626684a88e53)) (q (w 0x105405c84070229 0x20843674407927a 0x24c4dd868f0d6a 0x185c15d84df0e52) (w 0x2b8c3de8407082a 0x1ef40448876880f 0x1dbc2a087b715c6 0x1efc3da8753080e)))) (q (q (q (w 0x2ec1fe8a1c880f 0x1ca21fec30b082a 0x2b8c3de83fd0176 0x101c3a987b5082a) (w 0x28fc3de43fd8f7e 0x15043db875315c6 0x1efc1fe87850f6a 0x16b21fec7bf10ee)) (q (w 0x1e140448a3d0c8a 0x1f04503855b0ede 0x14fc26685450f7a 0x10541fe875315c6) (w 0x15043db80f308e6 0x1d743c243fd8f7e 0x1ecc2ac83fd0f66 0x136c3df83fd0aaa))) (q (q (w 0x101e3c283fd0f66 0x10561fe84db0f65 0x2ec43780310505 0x105407989e70063) (w 0x21dc3c287bf080e 0x15143b744078f7e 0x3cc51587a8882b 0x2bf22acc7bf080e)) (q (w 0x3cc30487b51456 0x1edc2ac87bd080e 0x15663df88770a82 0x2a40538a030e0d) (w 0x45c08980530c8a 0x16c54186ce8153 0x1dbc40b86bd10a6 0x21dc29f89290a8a)))))) (q (q (q (q (q (w 0x16b61fe87b30f7e 0x1b3c08d8167145d 0xc74190825d0552 0x18e44bb81dd1116) (w 0x2a406285ad14fe 0x154c49482fb004e 0xff43d985590aaa 0x1dbc29f8877080e)) (q (w 0x1ef2013c7bf0a8a 0x280c3fe800507a2 0x1b3c49482fb0862 0x5540be81870e0e) (w 0x21dc29f876f004e 0x1ecc3df84070a8a 0x462002c75307fa 0x14fc3df40278166))) (q (q (w 0x344067876e8153 0xc7605782828553 0x12521e8c44f0f7d 0x27fa1fecae50b16) (w 0x10b427185690a66 0x101e22786531036 0x20b4408844d10b9 0x116c23185b2892b)) (q (w 0x15661e68b3c88b7 0x242a17ac45505e9 0x296a2d6c2e701c6 0x22ea30bc95d05de) (w 0xec43f742198432 0x21321d8c68509da 0x2c74193421f843e 0x926124874a864f)))) (q (q (q (w 0x1efa276c4b50f7d 0x2bf43a546459426 0x1196232865a8d0b 0xa12205c40b0e95) (w 0x35c403465b8356 0x1d2c48086d88d6b 0x56c2d647298486 0x122e24588908b5b)) (q (w 0x1f7a178c2f11055 0x131c3c586f10212 0x1443d641098a82 0x1d2a263c74b00ae) (w 0x132c3a547538352 0x1fbe492856c8997 0x215a40dca450e95 0x1d2a23ec47d0d0e))) (q (q (w 0x16c3a541c98392 0x1efc5a087f480b7 0x15de43c85769043 0x27ea415c4cd094d) (w 0x1cc0a7484d879e 0x13143a5407388c6 0x11e023874a90af 0xb4c1658125137d)) (q (w 0x192c5ac82810676 0x1102092c0bb09ea 0x1d5c0c5846f0842 0x2ec0768a0f022a) (w 0x192c27a83970812 0xac5068046872f 0x2ec2048397024a 0x6ac3a54125800a))))) (q (q (q (q (w 0x77e0ef874a8357 0x1d2a1cbc65b0e95 0x14c3a541a7834e 0x1106266874a8843) (w 0x1d2a0e5c1cb0e95 0x94419741ad835a 0x1b8439c42518b26 0x273422a88d288df)) (q (w 0x3b43d644f58aba 0x7543a5465b81d2 0x7160e2874a8dc3 0x2bc205bc0b7072d) (w 0xa413843978a82 0x2852014ca0f0232 0x1df438987398862 0xc8c078485d8aba))) (q (q (w 0x283c089812507ea 0x11c208874b0316 0x9c406f8a0c81e3 0x2d644b980e701d6) (w 0x44c02380f10316 0x11e023818b0822 0x1d2a078c88d039d 0x1ea43a5412595c6)) (q (w 0x11e05d8046839f 0x1c3438a86090e15 0x1ea60e787f28647 0x39404383bb00f1) (w 0x1540c381e504b2 0x1e44c8832481cb 0x16143e7407990ea 0x150c00242598b22)))) (q (q (q (w 0x125a2c2cad90777 0xb1c4c584250d66 0x23a44e980b50646 0x62c2c885451356) (w 0x14fc02385410f86 0x150c00285110826 0x1174542432389be 0x2a3c46684a30372)) (q (w 0x13e4446882d0976 0x15b4492827a8947 0x464016808c8977 0x1c243ab80b50052) (w 0x12ec15582c70bba 0x6a425186a50bfa 0x12941a882650336 0x13342c887711056))) (q (q (w 0x14191854515fa 0x138c27285850a86 0x11c3a784d509ba 0xa6288855d0826) (w 0x17743848591065d 0x145c28c83cb046e 0xb1c21289e3016a 0x1a342b585690556)) (q (w 0xeea016c0470d4a 0xb441688cd08c2 0xa627c855d0052 0x221c40c87ef1451) (w 0xa6014874a805b 0x23617d869d102d 0x1dd42a186a10009 0x150402380290a8a)))))))))) (q (q (q (q (q (q (w 0xc2c084874a8053 0x73a084c02901e6 0xc6c23f41a98826 0x5540be81870e22) (w 0x250c023431b808e 0x2a0a191c4550aba 0x15440886d70cba 0x144c1827107fe)) (q (w 0x3be06280ef01ce 0x3bc3bd82650119 0x2d40628119141e 0xc6c19187110eae) (w 0x104c02381a908aa 0x1cca046c1090052 0x1a144e940ef816a 0x104c0c589ab0b22))) (q (q (w 0xa40d4808d0f96 0xd0c58d86988637 0x9ec557859f0bfa 0x10ac2e743238932) (w 0x1b5c14c81590d52 0x6740ea825d10e2 0x223c28183230336 0x1d3c338867d13de)) (q (w 0x9944c187e50aba 0x3bc38882c70ef6 0x11c079854108de 0x62c4bb80330126) (w 0x11842a2899300a6 0x14209831b0b76 0x13343ea84990a86 0x2343e58a570e96)))) (q (q (q (w 0xce08480290352 0x754037825d0dad 0x9ec0cd819f033a 0xbec01985d70c06) (w 0x14c4c987d508c2 0x16ec4bb874b099a 0x1c44163831b0126 0x143bd826501de)) (q (w 0x150c0c58a570a8a 0x2340d487e50f96 0x104c023874f0052 0x104c29f87a90053) (w 0x1be0148a688067 0xd740f282530ebd 0x13345288347094e 0x150403782890e96))) (q (q (w 0x144429f80290032 0x25c438a408d8066 0xfbc1f580b5084a 0x1f3c379833f0213) (w 0x1264356804714ae 0xcc04687d909be 0x150401487e306a2 0x11a0cfc4130a7e)) (q (w 0x1f6426f86ad0212 0x104c29f8029011a 0xfa424b41098066 0x62c4d589d31616) (w 0x1bcc3e741a98826 0x154c084833f0352 0xcc04687d90932 0x150401487e306a2))))) (q (q (q (q (w 0x173a046c19f0a7e 0xa640ac87350abe 0x75412e88710db6 0x1c5431482c700a6) (w 0x24c05a80b9084a 0x67454083ef07d6 0x2b7424f833f036e 0x25b44d186c513de)) (q (w 0x2bf43ec849909be 0x11c079846f0e9e 0x19f433887ed0032 0x1f8c019874b011a) (w 0x104c29f85410052 0xd9c05a88a280a7 0x28241e581551296 0x1f8c1a8805304b2))) (q (q (w 0x23431980330a82 0xa4209853f01c6 0xa443b403380de 0x15443be40298066) (w 0x1d2a029c0290067 0xe2c3fa406f83b6 0x11c38987cd0a92 0x62c3ab80530052)) (q (w 0x2312029c0ed022e 0x2a3a046c43102de 0x20b44568947043e 0x1a3c3468819111a) (w 0x20d428b842d084e 0xf2c2ae84df0932 0x10b441a40ed89f2 0x15043db410989c6)))) (q (q (q (w 0x54345835282b3 0x1bb20cfc0e701d6 0x1bb20d4c16902c2 0x1b0a0eacb11160a) (w 0x56c0b2801500aa 0x44c507811901ce 0x15620880bb02aa 0x15405984110225)) (q (w 0x37c0cf421f82aa 0xc2c079818f043e 0x5542ef80550252 0x190a02ac0550166) (w 0x5a425040df82d2 0x5a43908754833f 0x15407580e701be 0x2cc02d810e81bf))) (q (q (w 0x56c0b4819f0e12 0x1560aa805501be 0x37e36081790da1 0x67e0ba817b0dd9) (w 0x15602a8545161d 0x1bda0e3c1c70e95 0x2c7210fc71302da 0x96621b841104b6)) (q (w 0x1ac3a584cf0a49 0x7b413885410b1a 0xe441b687ad0676 0x1d12035c5730732) (w 0xcec03587490a7e 0x7660ec874a80d7 0x9c2035c06b0695 0x1d14207806b05ee)))))) (q (q (q (q (w 0x79c19d406b8676 0x96e267874a83cf 0x11bc0c784c51075 0xcec138818f8e96) (w 0x26dc02481da84f7 0x1d2c13884cf0332 0x27e20ccc33b0e8a 0x98431986550cc6)) (q (w 0xd2c1a8830106ca 0x133c13d81ed067e 0x150431f874b04e2 0x15cc0cc833b0e8a) (w 0x79c0358643089a 0x66619d87450e3a 0x190c0edc1790ce9 0x18e441d872500d6))) (q (q (w 0x132419d846f0a86 0x2a242a082710332 0x156a035c74b0676 0x7cc553858f07ce) (w 0x66419d82710992 0x63a035c7ad00d6 0x67c06f418f81e6 0x6661ee84f281bf)) (q (w 0xce20cfc36d097d 0x60412741e787b6 0xe00180e483db 0x6ca072c2bb148d) (w 0x135c4204197832e 0x28e17480a28367 0x6520f9c44b1309 0xaec4dd41958306)))) (q (w 0x9ee0b28314849f 0x101a180c4271039 0x594211431582c6 0xc8e27185148637) (w 0x1d2a06cc1ff01b1 0x9543a541ff84a6 0x95612b874a84a7 0x12bc25d0e95)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,7121222419309793476741),(2,14362550358),(4,119860593524869),(5,702645114753835061),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,17047003262),(15,3578961114515558858776),(16,1477219162093846533),(17,8458044611211885939178449555259421),(18,128450877253388956818538501),(19,7969714102104837128244),(20,16711688345),(21,118757524578437),(22,15385557402067514351669),(23,14765719685),(24,1153058408301273140),(25,16644759606),(26,10551960982613844508679),(27,14130777974245820211287),(28,15238776072569176645686),(31,104465886683271),(34,9445818456959042035872),(35,12953264180),(41,7969961819875551805575),(42,100609676443681),(45,10268844169),(48,1052281677784264068520481103889),(53,108311694327940),(55,127554490237064),(57,86442881931259165788028945),(59,227057674674231),(60,510089633350347654773764833333),(64,7637744768020833730696),(68,4685981958109330333749),(69,3468280650071422443539),(70,4501442447133477412889),(71,1711429986982141981),(81,314466089639638480372145266710),(82,193520556679200),(84,17114513494),(87,10000425012),(88,12987651859851130929184),(89,86321931657268),(91,103364361756724),(93,10268876852),(94,8117414157133615865989),(95,10537312308),(96,10000310324),(97,5756068780064155664437),(100,1396149973036507155),(102,1787965337627713540),(105,3800277004653611393031),(108,18112881625602677411431079099828224049),(110,6287762397439232959580875475959812),(111,1008889889078911009),(114,10268188733),(118,314470926044064373018454409269),(119,15100780697),(120,1022593785491953438311590846534),(124,314470321470447075263718572076),(132,4685981958111478022221),(133,1589832797647241252),(134,38387195256960555451867198),(143,1711434936194211900),(146,136905372737689),(147,119859250946199),(157,15828450447202401878048),(159,12102523333613012975620),(166,69825498456124),(169,47525620721578902731620965680362438670),(172,136903559790678),(199,16174571673),(200,1585336894332993561),(201,9445602264932789985425),(202,633902377990565719615758114961),(203,8855482116398015103028),(204,8892344059556766269576),(207,1085494519159013581),(208,3800484196078684921894),(209,1315106069726666756),(210,1315106070263537668),(211,11611185204),(212,123155503390753),(213,11074052148),(214,15369281588),(216,8449478085502699847732),(217,277332120254960645426268094510),(218,1026915284114505781),(222,172882219891467661308025227170367893020711),(223,30830043577577798159613956),(226,15503581351),(227,12282290311),(228,15503646887),(229,15503515783),(230,1035927981531652233),(231,136905372664001),(232,2150158270771006118245676865765422),(234,1008892088639037473),(236,1044931881714614408),(237,3579060199205053571097),(239,127555161325704),(241,1806001728584532012),(243,8892253987565024190600),(245,1589827299619561510),(246,9445602261083559796881),(247,62569032400989367489888392),(248,572017632728588375),(249,436896997912608776),(250,53171270007002193323556708665327484953),(251,102266259734690),(255,12953460909),(256,4685981958111746293808),(258,484580037223544979833145699940831389499438),(260,126034501461787381667758092),(261,105016045478050),(267,16108069005),(268,911232072313303401007386591279),(269,144296839352532795393407993016485148786696),(271,1116978479695929377),(273,210015244501039),(275,272377942098479825194458595342),(276,633883637795498102418650144918),(277,59485508672314747789346716269643661378),(278,77380661380305078804144288),(280,9408924951215812640820),(281,16040190086),(282,314473646385412920766806753312),(292,12953460911),(295,1878060422603907092),(296,8892344059559652221088),(297,11879686289),(298,16174686381),(299,12953460881),(300,68010157896526919519019161),(301,16712081641),(311,15369019444),(312,131951194325124),(317,11806488226453558624273),(319,12617809972),(320,12617678900),(321,11007066164),(322,103365100077108),(323,8560320693825529217076),(325,124825649622825273462874167),(326,4686022490505305563183),(336,126035017979635242799374362),(340,117659958190103),(342,2150098845719558013830939430526982),(343,1842030526073380910),(346,67964530076134675750636250732641624093),(347,382494994779407358908464291239632392364052),(350,14905446626656480772125),(357,106115557187636),(358,869298643609600157),(359,103916399468596),(360,106115557072948),(361,106115556941876),(363,851275997957562420),(365,851282595698409525),(367,292766415063351318),(369,3468379734762796032020),(376,1396163717200535605),(377,1720444884026351671),(378,210015244525627),(379,1121528813736173784),(382,869299743725289634),(383,1148524020670759074),(384,486442092177580064),(386,77380661164105355031191705),(387,139650863194285),(388,1144019321397625006),(390,4694451154981720122096879808084199672020934678),(392,14020966714974589665325),(394,508960090045915161),(397,4685981953161528049681),(398,11007057972),(399,1860043276791988246),(401,12102523340762456309809),(403,77380624270623806024188077),(404,14362796118),(408,9187487474884346937497),(409,1491011),(410,7221384604042931439805398318759940),(411,423386195876323335),(414,8191327264457878585478),(416,34155733486827728462446624),(418,120411020042388),(420,5030569957884641215860031472762909),(425,123708212748441),(428,572013783363887129),(429,12617719860),(430,131957301805228),(432,12102523333613684621382),(436,508944142966112273),(437,15053020595190753755202),(439,923326993851793540),(441,38387453493357689371549721),(442,13208440776058034995287),(444,8892344074404938391697),(445,986377388634980484),(446,874016801191287238682191536137),(447,1261043631469543441),(449,1387137825576951828),(453,572010482681421853),(455,1711427238203236405),(459,9187487424850460147799),(461,125357547167876),(462,130307430523052),(466,549492487161913373),(467,20937612818534210665086773302172762120),(469,262463238002884740209696759812),(471,1860056472676393039),(472,34894767841060027128888498719814821849828503699500),(474,128452427041132916653998094),(475,38387896201692564689485856),(476,1153061706366836926),(478,1787965337627672585),(484,114860570922775532060327958),(488,136353803935839),(489,77380144799411771899838671),(495,594278926303732231058777817224),(498,1540282755445891091),(505,38387305775272318627741725),(507,77077323035185857238147225),(508,15638257893),(510,631424381738367772259096469664),(512,72845344589573134576918664),(513,6247229765882061438279230744051718),(517,136905372737751),(522,136903559659574),(526,77379554359468629844836509),(527,15385007946422381330458),(528,10268778631),(544,16712016101),(546,3579078225696647258134),(557,314468810054909132746732879900),(562,9150598493086072553676),(563,18135916674774270518411284),(566,869298643609600052),(567,15436374040),(574,7139670653092971817871136736509984),(577,29319845686869884097708052),(578,2695489),(579,15680241429891399680048),(581,38387896287281850947977286),(586,15237582622516415488022),(590,14056914439506230026321),(601,6936898554770341732061924385153049),(602,139654620438583),(603,1878051626175340580),(604,3800421130838347137049),(605,940927525114542247355758297124),(608,1062977070777974990),(609,77379554463065167384551569),(611,136349240926345),(613,16175145189),(616,188022595969049),(617,4685981958111746310204),(620,12987079847173117673559),(621,69825498456117),(624,436896997912608790),(630,139654621478967),(634,77378373691252078984003616),(638,279805582297433744277508579360),(639,21103786620225480697436294949592555564),(643,13503521126143398363182),(644,4169428084752600719427),(646,2576128491667288936085707345477676),(647,38387195238940657437827097),(653,11806353092076257116189),(654,115465993148859566883733551),(662,131956026753228),(670,1720444884227965007),(683,4685909894469454888992),(684,1585320401457127441),(689,1261055728781828104),(690,1720444882952609847),(695,7707949547534311202693076124139580),(698,14093884496543895789647),(699,38387896287285699708321854),(718,1788117074863382532),(720,1769950938648330244),(721,1787965337157812228),(722,77380144857964065150337196),(723,1751958533056086060),(724,1823994134176776196),(725,1842008532686258180),(726,391848905400557597),(727,1878051626175340564),(728,1585329197751205917),(729,262472305979671133941301526556),(730,3449175),(731,1445717610041311280),(732,4169428086949341995044),(734,120960775856180),(737,3449113),(739,3514649),(740,3547417),(744,3514653),(745,3547421),(746,3383583),(748,3514655),(749,3547423),(753,4685950412020546707485),(754,16711139430),(755,4685981958111746515009),(756,8437762201606905936544709327659030),(757,1783483730447679532),(758,14942340130748496445506),(759,1819512527466643500),(760,1842030525603495980),(761,572019281996005463),(762,3252549),(765,11252991316006586122306),(767,1589821250023628820),(768,3121461),(771,3547445),(772,77378373619194486019907685),(774,572007734573269021),(777,3547447),(778,3318085),(779,572004985794428960),(785,3547457),(786,1026900988382969956),(787,864771401797632064),(788,1143994578694602878),(792,3023177),(793,3481929),(794,4685981957011630907447),(795,77077913344508114605678737),(796,963850593599782998),(797,14610298737421724516418),(798,1153045214363574432),(799,1035908187637710950),(800,684627416702812184),(801,1008886589873487968),(802,12618689956779578343446),(803,14496727133),(805,120960708714548),(807,3514711),(809,1585320401457225760),(810,657604719426961424),(811,119687567288493311217205314),(813,1117010915356762244),(818,436893148682518557),(819,4685981958111746359351),(822,3416421),(823,3449189),(825,2924897),(826,391848905400557600),(827,4685981958111746293798),(829,3449191),(830,3481959),(831,38387453493361538668937248),(832,32643395485580735895830550),(833,34155954870293305429254226),(834,140754200338648),(835,193520556695584),(841,3481969),(842,1116993323170717828),(843,11611045940),(845,1657386792662171727),(847,9445746396616224137249),(849,38387564191836529467064349),(851,1715933587817988144),(858,28412966809694823700963348),(866,13208377720165559361615),(869,131957301805245),(870,14942340133497879494722),(874,47522051017484428944849675546773340177),(879,15053034108739421585474),(880,96768164659336),(883,11806353092076257058841),(884,139650191073343),(893,549492485215731741),(894,13577312604387119865903),(895,4685981957011966492727),(898,1396163717603188789),(903,14499438108649850052614),(907,3579091727149680435208),(908,1121476580557750398),(909,2951794321361308139528),(911,508957339790188576),(913,14942159953224739758086),(915,11806425149670160539665),(916,614086269532584511198001111089),(917,58488181990141856815126896510853546016),(918,208915397189701),(919,631422266376505428678762954924),(920,1121476580557750358),(922,262470492037476332793191841836),(923,15237433991081509568534),(924,572024229395357725),(925,123709487816756),(926,77378373745326065200660625),(927,1540287703248216083),(928,136354543149262),(929,2951794321361308139537),(931,1720444884026662999),(933,168),(934,128105990357056),(935,67),(936,12987016787981905698841),(937,15369347237),(940,911217564834384499353651109910),(941,247727118509875222),(942,69825498677313),(944,38387896273771049448300582),(945,19647258394216945212882952),(946,572016532612694076),(947,508962289740161053),(949,1148524020133838998),(950,1400655222267109405),(956,8523538487),(961,3456759802610970293228846808983953707041439748),(967,4685909891719199383577),(972,1720444883154198590),(974,1585320401323122720),(975,4685909895569302077472),(977,436900847009005628),(978,118207298977924),(982,136349240836228),(984,38386863053418398359093280),(989,4685981958111746375745),(996,1657386792527700016),(1001,118753497489429),(1006,103367843486942513972305945),(1011,2150158270771006118239077379776518),(1013,8892402629996791210129),(1019,11437373172956055117849),(1020,1540287703718486098),(1021,29319919527919614054334496),(1022,4685909894468985085984),(1023,210015244501054),(1024,210015244501047),(1025,1121476580557750326),(1026,34156213174253781957345348),(1027,28412966809682178847457300),(1028,28412966809682178847457288),(1029,436896997308571656),(1030,1540284404713701401),(1031,1540300898461999129),(1032,3383639),(1033,4685981957011295182908),(1034,3383607),(1035,210015244525623),(1036,3416445),(1037,15369470004),(1039,4501460470880117825568),(1040,9372063008610239520862),(1041,26297162157915840696205332),(1042,13023973324872827199510),(1043,12655038443398636167190),(1044,572010482681421849),(1046,3383679),(1047,4685981958111746572348),(1048,572007736049909820),(1049,842263300809064500),(1050,4685981960860659843152),(1051,1387137825643929625),(1052,31133049881308641494245398),(1054,279808000370424893023302664236),(1055,4169419077553211539488),(1057,1144050651304042549),(1058,3137889),(1059,1724931989905735712),(1060,7969862720892540354693),(1061,1148554809748234456),(1062,1657386792527601681),(1063,26296424243129542303227924),(1064,29319919527919614859722784),(1065,3514721),(1066,1589806406750928928),(1067,16175145191),(1068,72845455346594921403482248),(1069,210015244632158),(1070,1116992773616033889),(1071,1878063173933506628),(1072,210015244632126),(1073,1441187619047645232),(1074,15237582613718174720022),(1075,1720444882952658999),(1076,4685981958109330374681),(1077,38386973832963681350451225),(1078,77379554359460933263442077),(1079,140754200363161),(1081,77380144830940264873164911),(1083,16711139414),(1085,3023207),(1086,4685909895566684586013),(1087,120956211871768),(1088,2576128490155799620174094440783916),(1089,12617670708),(1090,136904298758301),(1091,3416373),(1092,18135842874288826065534996),(1094,3383655),(1097,4685981961959567392816),(1098,105565801275548),(1099,12953296948),(1100,436899747228819511),(1101,15237582613719651172374),(1102,3210026235790281318425),(1103,169882734526524),(1104,1711437683899146269),(1106,9445746397715736567965),(1107,1855518784765788192),(1108,572004985794428953),(1109,1711437684973281372),(1110,208914457518133),(1111,1657386792661942317),(1112,3449161),(1113,3579082725450534092808),(1114,3579091732649788833800),(1115,3137847),(1116,9408911458013143376062),(1118,572008833413980185),(1119,208923115077692),(1120,194069976997948),(1121,314473646274561299195126587417),(1122,4501442453731889610784),(1123,1387141674270367780),(1124,11990861078954968186946),(1125,123709554925715),(1126,1720444884228038750),(1127,11806488200064608370720),(1128,628942455813060655077682364470),(1130,38387564200849228897681488),(1131,572010485164671031),(1132,188574432329788),(1133,2810167),(1134,1860039978256965687),(1135,208915732856892),(1136,752170963269247026),(1137,3984933619668022165536),(1138,8892344059559316570269),(1139,9445602257235134111805),(1141,1261023840260243464),(1142,15385134050510213914643),(1143,1585329197751697440),(1144,436900847008841760),(1145,29319919527919614054105110),(1146,29319919527919614054105113),(1147,3468379737512246435893),(1148,4501491978483175751712),(1149,4686022485558174384160),(1150,28412966809694825110355993),(1151,1261037034399776773),(1153,105562780213273),(1154,1585329197751713809),(1155,517249470738941896732370571442872218198062),(1156,123709823836356),(1158,77378373722804218773110941),(1159,1143993478645817425),(1160,1585320400517308441),(1161,34156139337732942207516704),(1162,12102523340762456391750),(1163,972861642218995845),(1164,279795606261043420941825220616),(1165,314465182133603519358027694100),(1166,19647332235236435579535368),(1167,19647258394216945212899348),(1168,1396151622304055321),(1169,381133864561177878004133271037390616674310),(1171,12102054985640717107208),(1172,139652338819167),(1173,1855536379099062297),(1174,127558718095493),(1175,15237402456538739040278),(1176,4685887361626099081248),(1177,983009018435173888415909429253),(1178,29319919505397767626555414),(1179,26296350433634148407255060),(1180,34155954870293305093259286),(1181,19647332235249081842401300),(1183,1585329197751713884),(1184,1715933586945458268),(1186,123709756219444),(1187,1711434936193818669),(1188,1585320401457348685),(1190,864796142285783092),(1191,69825498357789),(1192,4685981960860659859504),(1193,140754200363233),(1194,1720444883154165807),(1195,1396185707164639257),(1196,1441187618107924505),(1197,6247229765882061438279230744109062),(1198,210015244443713),(1199,4685981958108659228697),(1200,15237506057473788264470),(1201,77380661164097658315481140),(1202,77380661164111952100982929),(1203,1477242804882251784),(1204,15975551421770813849608),(1205,14093884496544566927454),(1207,1711437684973281340),(1209,72846082535909921343668276),(1210,15237433991081509568537),(1211,972869339471618183),(1212,210015244443703),(1213,34154737092412526970413064),(1214,95668384538676),(1215,77380144799408473029337248),(1216,208913383784507),(1217,1080981565830127687),(1219,436899197473046560),(1220,1896077570093490184),(1222,4169428084752130506777),(1223,208913383776285),(1226,572007736049934396),(1227,1585329197751181337),(1228,103365100068916),(1229,314470925933311831188466696224),(1230,117659959222405),(1231,1396146124343336982),(1232,72846082459336082153635976),(1233,1612345298226176038),(1234,38387564200847579160231974),(1235,120959433678900),(1236,1544778657351016455),(1238,4685864843627962171424),(1239,819740898450972726),(1240,1035913683047817277),(1241,1265562077188431904),(1242,1441221704109482016),(1244,1540282755446259737),(1246,572016530666463257),(1248,34155881083315909267202073),(1249,14020912671778255814701),(1250,436900846472011805),(1251,136349911359549),(1252,19647332235236435579551764),(1253,1878056576125116461),(1255,169883070070844),(1256,572004985794371609),(1257,125358822293636),(1258,55011880726109111991148598),(1259,29319919473846178935898129),(1260,84628017399257081986621460),(1261,122408425186410819356295234),(1262,119688342092277903713206338),(1263,17114791990),(1264,54500498010216865679595968775403913282),(1266,106113879220276),(1267,14563328024),(1268,38387896273767753061204000),(1269,2398346975799809409046),(1270,314466089897960452498001174550),(1271,195719848542285),(1272,1396151622304153625),(1273,130307430326404),(1274,1711434935858372661),(1275,4501491996077509025817),(1276,1585320401456799761),(1278,1783483730917580844),(1280,1715941281379090457),(1282,11007107124),(1285,1612350795918622799),(1286,1013416029299310728),(1288,29319919527919613383016470),(1290,4686022487209253724189),(1291,33249260510085932839911446),(1292,14905446628856175190060),(1293,572004986129932341),(1294,963875883843239997),(1295,10367462021079417413654),(1296,572019281593032729),(1297,436899197472735254),(1298,508960089374687264),(1299,1116984526607818884),(1300,1387141674270367764),(1302,75263934305763913476087965),(1303,4685909874124798509078),(1304,314470925711982435748956061728),(1305,1261037034668236822),(1306,572004985123282969),(1307,983009018435173888415909462037),(1308,391848905400557593),(1309,84672462872628),(1312,11007139892),(1313,16710942774),(1316,1121528263174127640),(1317,127558717841460),(1318,1544801748974714930),(1319,5756068781163868618805),(1327,28412044404934395033763862),(1328,136901412503606),(1330,1540300897656692758),(1331,14093884482798926438455),(1332,16711139382),(1334,262470492037476332790507159556),(1335,1441187618913443865),(1337,77379554490087314971697305),(1339,11437553318590417354774),(1342,15237433991081979469849),(1343,972865490711109768),(1345,193520556818449),(1347,972865490711019653),(1349,3800484194429417340950),(1351,1720444884228038718),(1352,4169401060404446363656),(1353,1261021641035620360),(1354,34156176199688194714189870),(1357,1612349146651090995),(1358,1441187619047645213),(1359,1013416029299212421),(1361,1477237308465479748),(1364,129757943210021),(1365,9445746381771072995481),(1368,9445746397715199426717),(1369,2251609936497299083896645445173292),(1370,1153061707239112815),(1371,11843381709105365966910),(1373,66497856775238581576958099),(1374,1261055727976554521),(1376,119695462535472761065013280),(1377,1387144423049437204),(1380,180326148710470),(1381,1878091761571389541),(1382,1117016417277452433),(1383,136349105725449),(1384,7121298999746992775313),(1386,69826572509271),(1388,572019281996030039),(1389,1873531533537984534),(1390,13208377720165357772847),(1391,1950106471769513992),(1392,4169279448368080388113),(1394,1148554259522642124),(1395,136905304817776),(1396,21103786620225480697445307646606786604),(1397,13208440776058035019863),(1399,232759023736076107084845989908),(1402,38386973855493774786396215),(1408,1481746407194722384),(1411,10367493555622657843225),(1412,1585336895406874641),(1413,125358352932996),(1415,136349642924065),(1416,702645111263600673),(1417,15089945617330784911409),(1418,10331293679543891730452),(1419,1387141674538803220),(1420,3579060193707361017881),(1422,139650796011693),(1424,8377269068685465818510895134269462),(1426,1035951066040688711),(1428,8486204919017993150497),(1429,123314344747334449559617602),(1431,15089733919008555704326),(1432,127558718464205),(1433,72544035543912610829885504),(1436,4501442454829589045273),(1437,2150165698411241641351949769031684),(1441,6247261965319256811479373325680646),(1442,1261025489527685125),(1443,463918594066161671),(1446,123314344747336098625716290),(1449,4538408008819061309486),(1450,61146779985817524438604509915531132972),(1451,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722803,get4 s2722803 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722803 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2a12ec25f0e95 0x9343a5425f84c2 0x92e125874a849b 0x1d2a0e9c1d30e95) (w 0x15c3a5405980b2 0x146028874a80af 0x1d2a0e0c1c10e95 0x6bc3a541c38386)) (q (w 0x75e0eb874a835f 0xada0eec1dd0e95 0x109c3ce42618576 0xce60d684a8856f) (w 0x89a19dc25d03b9 0xa8c16d42278372 0xd2e26583388687 0x1ac13881250661))) (q (q (w 0x1504237837b06de 0x2bd2198c0f30f5a 0xaec49843658582 0x1ac06183ee86df) (w 0x1eb403588850662 0x30c20787ac8187 0xcc440686408187 0xdee2a0863f06a2)) (q (w 0xb7413181810659 0x1af44fc87ff0caa 0xdec408864f0cba 0x15742268b39002a) (w 0x9c42c783310c82 0x1eb438c87a50c72 0x5606186430c4e 0x14fc314850f1005)))) (q (q (q (w 0x190c00a83310c82 0x18e42a0863f0186 0x75a00ac7ad0f4a 0x6dc29385a50422) (w 0x7c454580c389ee 0x1134313825d0b1e 0x14fc31286290a1e 0x1ac138825b0696)) (q (w 0x35c2a0863f002a 0x156a035c3310c82 0x846207858d04b6 0x200c138806b0c86) (w 0x1ae3d687310f5a 0x18c12f81831341 0xd4447f81be84c7 0x6c13c403b8076))) (q (q (w 0x1aa00dc09f0206 0x132c29441bf838e 0x11d428e87348697 0xdee2ae842d08a2) (w 0x150437880290f15 0x95412681f68777 0x1efc1a889b884ab 0xf9e234846487b7)) (q (w 0xfa627783470959 0x21a203c09307e1 0x5540248acf04ae 0x18142e381010206) (w 0x9e613280d704f2 0x108e15d889d0ded 0x9742c984cb0a5d 0x1b64567896688cb))))) (q (q (q (q (w 0xdc41b684c088df 0x57c38d447f873e 0x128636c8acf079e 0x124c19682ff08e1) (w 0x1d4c06884a1031a 0xdc41b684ab03a6 0xd4420886f70e8a 0xd1c48487bf0fc2)) (q (w 0xe5423287f10876 0x74e23f840f073e 0xe542328ad50fe1 0x24243df87e1073e) (w 0x162c3fa843b068e 0x1e20e9c40f03a6 0x14403583f1015a 0xf64043808300ae))) (q (q (w 0xd1c1b6818d04ae 0xbfc45c40798876 0x25843fa844309ee 0x1d14068880f1372) (w 0x1f84056c81106a2 0x13c43a984aa872b 0xd44237862d072a 0x13bc23243958fc2)) (q (w 0x74c1d0439f87ae 0xe520e9c3470876 0x1bdc1b881d3159a 0xd1c48487bf0822) (w 0x103c1cf87f10876 0x11bc056862c83a7 0xfc2056c7e106a2 0x15c028806b015e)))) (q (q (q (w 0x63412b8079010e 0xe4c10b84f1015a 0x1efc1cf87f103a6 0x1bdc21d83471212) (w 0x17ba03cc40f0822 0x34440440ad8d9a 0x132c26041d38886 0xe4e1b8836d09de)) (q (w 0x90411d829f1245 0x4cc18c831301aa 0x87c389873f0202 0x20442e385d10c36) (w 0x17f4302888700d2 0x1fa4570827d0db2 0x17c1a886f70f56 0x11bc242872680bf))) (q (q (w 0x1c4c03481338db2 0x6b415d805f013a 0x12ac1a886f70336 0x1e4c3df87e10822) (w 0xd1c48483930fe2 0x17e20780790876 0x2b3c0ba80d10e35 0x9f61df8acd0db2)) (q (w 0x1e4c13e805f0741 0x1bdc3f0835100f2 0xd1c48487bf0822 0x17e1b8840f0876) (w 0xa7416c88371035 0x2b44dc427d8532 0xc4c120823b04fa 0x188c303881112b2)))))) (q (q (q (q (q (w 0x1eac3f486b10d4a 0x1e4c38982c106a2 0x22b416c881a815b 0x18c41b0427d8532) (w 0x20f41e186150a2e 0x8ec13e87350bde 0x1fa424d89590482 0x9f63c987130f56)) (q (w 0x4fa14cc4fb0d35 0x17d41de81070136 0x1a4c39f82990c76 0x187c40888b10b86) (w 0x126c13e86190c3a 0x1c4c1a887ab0fd2 0xb0405685710856 0x1a02056c7930e26))) (q (q (w 0x27d44d3427d85ce 0x2044268429d8abe 0x104437b829d0d4a 0xa7620789090f7e) (w 0xef40838021027d 0x1cfc14c863b0bea 0x172440888b10d26 0x1ac435286ab0d5a)) (q (w 0xf0c1b0402186a2 0xef42d5863b0c56 0x51209fc04d0096 0x15c41c782ab017e) (w 0xd9c1e185b3053f 0x11cc2378183027e 0xb6609487ab0fd2 0x1b642d98183053d)))) (q (q (q (w 0x1fa4239884d0532 0xb6214fc1290f56 0x1a4440888b10e7e 0xa74010829f0d1a) (w 0x1eac3f4849b015a 0x1efc1a884110dee 0x2c3c20787931212 0x17c26e821709e2)) (q (w 0x1e4c3f084110702 0xd1c20783930fe2 0x1fd2010c0790876 0x1b842a582371336) (w 0x1df202fc1c7007e 0xce421180798a9e 0x10ec48487bf07f2 0xd1c20784110042))) (q (q (w 0x21c01e8082815b 0x1df42038278807b 0x12a410b819b0a9e 0xfe42608b310672) (w 0x1efc1b680ad0f26 0x1bdc21d83471212 0xdc40cf840f0822 0x138c3e440218042)) (q (w 0x19642fb8435048a 0x1df2056c5f10b4e 0x16442c587bf096a 0xfe455484ba833f) (w 0x25bc2b587d709ba 0xfe425342178aba 0xa762158a9484f3 0x2a7a14fc0ab0225))))) (q (q (q (q (w 0x3ac03542d980b2 0xa7a1b0ca7f022e 0x1084035429f81ce 0xa7e14f82d906c2) (w 0x14a1b6c059122d 0x2ac03540538842 0x51c0a4857886e3 0x51e13b81350a6a)) (q (w 0x1aa0a4c3030659 0x24ea075c0eb01ce 0x6ac502438f85ce 0xe5612f81de8727) (w 0x6be1fc81af1259 0xd821cfc02f149d 0x8dc0ee4361950e 0x6b450243a1836e))) (q (q (w 0x101e0cd81d887af 0x1de4211c53f0f9d 0x11963e685450ee2 0x724238c85703b9) (w 0xe03280028393 0x2182032c2b3162d 0xef2176c2ed0a0a 0x67424f447f8e7e)) (q (w 0x69c0ef448589d2 0x124e0e1804103ee 0x258a1e9c46907a5 0xec1ff4469831a) (w 0x62c197403b87ca 0x4c0078014893f 0xb6c12c822d0012 0x127c55580450546)))) (q (q (q (w 0x11c0c5818f060a 0x1720c7c25d0822 0x124c0eb405d8386 0x3c004806a845b) (w 0x104453940098026 0x4e0228008801f 0x116208818b053d 0x10144bf863d0025)) (q (w 0x108402c80148027 0x71c02886e0802b 0xa7e23287b284b3 0x14b2151cb1306d5) (w 0xf4042806900ea 0xf641ea852c80eb 0x1341d5407580ea 0x282c54a42db8482))) (q (q (w 0x10b42b38b548757 0x138c2b84421884e 0x5fc01344938c76 0x128612b8ad0804f) (w 0x61419682490839 0x128e0be8324883b 0x215c12681c503b9 0x12962278904838b)) (q (w 0x64a255c3990d95 0x11c37141938606 0x11c37743038ed2 0x12ee1598980895b) (w 0x9c2256c4ad0f11 0x762138c05100ae 0x1aa25fc1ad0996 0x1e0088007001a))))))) (q (q (q (q (q (q (w 0x522006c18107bd 0x33c47540118b12 0xf7e2c588a48293 0x6d205cc0b90661) (w 0x14f439a41b58996 0x28c2198c45505ea 0x130633f8ae908a2 0x27b2262c4cb0fad)) (q (w 0x1d8a266c455019e 0x9a413383bd0546 0xb8415142678c76 0x21fa134c9c9123e) (w 0x33c4f544cf816a 0x272226bc26509ab 0x24cc06644ef946e 0x1a1c31d84ef018e))) (q (q (w 0x187431085c310a6 0x31e0bc82bb0dce 0xd3c14c85f50645 0xc6412082a313fa) (w 0x198c31188b10d26 0x33617086690cc2 0x534191c5490fe9 0x334240414d8576)) (q (w 0x3361e582bb018e 0xa8c54a85b703e9 0x31c22982eb05c2 0x532063c3cb019a) (w 0xf0c54a40cd8a86 0x53627c89511126 0x7d61ea83d90011 0x26f41db838d08b5)))) (q (q (q (w 0x1eac3f48b0f05de 0x4a42ae82bb0dee 0x150c1918543019a 0x1d4031806a85c3) (w 0x1d613881830102 0x1d404380690011 0x1a61388183159a 0x218203ac05100d5)) (q (w 0xb6c0834081905a 0x170418983190202 0xfd426741078c36 0xb6e21282e101e6) (w 0x87c3f483f30065 0xb862a182db0e26 0xc8a175c39f07d9 0x2cea170c54305c2))) (q (q (w 0x53c01a857b0766 0x4ac30c85d5105a 0x246c54e80990142 0x1fa4221815b05de) (w 0x10cc17080f30572 0xd62a182db0e26 0x5c424783dd0db1 0x15443be83f302aa)) (q (w 0x10343f48425006a 0x1c4c06687cd05c2 0xd2201ac54305b6 0xae422183e705de) (w 0x5541f940998fe2 0x2642a884910efa 0x10942b980350b2e 0xb6c38987e90616))))) (q (q (q (q (w 0x150c3e682e1081a 0xd62a18323019a 0x2661e6817713ad 0x1cd2050c4f90aed) (w 0x3365148065058a 0x1a4c17988af06f5 0x3342fe8603105a 0x99427c80d3165e)) (q (w 0x1574146847708ea 0x1144223842d06d6 0x91403d8366819b 0x17dc1e1834f076a) (w 0x13e40a685a70e6a 0x233435c88b10d76 0x251c1c186a680f7 0x19403d412b89ca))) (q (q (w 0x233435f86070256 0x1f9a03dc55d09f2 0x9da0a6c34f06aa 0x182c52f8887025a) (w 0x9944ab80cf05f6 0x13fc3ff412d813a 0x2064416894710b6 0x53e2ae865f0cba)) (q (w 0x5c61e088470ae9 0x21c0e085230675 0x2f40318057059a 0x1c12e818103da) (w 0x1f34414803280c7 0x21e19185430dee 0x79c56740bd8a86 0x257c3f041e78092)))) (q (q (q (w 0x1bdc2a8854d0efa 0x55c096803283db 0x7b43f8412d8886 0x9162a487f503db) (w 0xcf213bc4630e69 0xf4c1f682eb0016 0x2f42c98425080a 0x2e12280350f26)) (q (w 0x4a16dc00711c9 0x164c00582e1830a 0x91401a8793017a 0x1bdc09687128017) (w 0x1df2096c00b0fea 0x110c09682db117a 0x91437b87f50016 0x152405e80350f26))) (q (q (w 0x24340ff82fc8017 0x150c00540bd800e 0x16602c865a8017 0x46408980e90029) (w 0x2d40be812d8016 0x1f34218871313ce 0x1e4c00580f307ea 0xb641b84245806a)) (q (w 0x1034096840d00a6 0x1e4c00582450316 0x1cd2005c543006a 0x1a4c505883d0432) (w 0x157c2b084e5111a 0x238c32e86630a62 0xf2c4778a25118a 0x1fd201ac7ab0fd2)))))) (q (q (q (q (q (w 0x227c51440538a96 0x10fc21c8008825b 0xacc16285ea8013 0x157409680328433) (w 0x1bdc04e800b0fea 0x9163898549058e 0x125a0a3c1471465 0x130c31e8741159a)) (q (w 0xf7a16cc18d080a 0x10140f687f508d6 0x7b63c98245010e 0x7da122c00705fd) (w 0x1c16b41f7800e 0xbae003846c85af 0x1cf2166c0070599 0x1c4b242f3800e))) (q (q (w 0xcee003897c85ff 0x21b2118c0070461 0x1c17e433d800e 0xd26003897285fb) (w 0x82a0d8c0070361 0x1c114420b800e 0xd3e003841c8453 0x952182c0070609)) (q (w 0x1c1164255800e 0x1e0038468845b 0xb1c096855d0645 0x1bdc0058713013a) (w 0x7b4043859305c2 0x55c0a342e18f26 0x181c2e486f7013a 0x1a9441686b10ba6)))) (q (q (q (w 0xb1c005855d0ada 0xb843be82db0e26 0x21e043879303da 0xf404182330fd5) (w 0xcb417e8213042a 0x164c1ee818d05e6 0x20e0438322807b 0x15243fa8a0111bd)) (q (w 0x20c15d86f70016 0x3cc1fa89e68107 0xbec3be40878106 0x1a944168a8f0aa2) (w 0x15243fa855d0ada 0x1b820a3c00b0fc2 0x15340a341ed84ae 0x51e38982c70fe2))) (q (q (w 0x1df43e6838b0e25 0xd0a10ac5510646 0x974196849f163a 0x4a119c5930316) (w 0x1e4c10a818b0b26 0xc8a0a3c1470106 0x51c38987e90bc6 0x29c00a41478066)) (q (w 0x2122053c1170226 0x29c074865b002a 0x1e4c0be808701d3 0x3a2043c083028e) (w 0x3a6041814702fa 0x21a08bc5890609 0x21e3e685491086 0x224074c0e90f25))))) (q (q (q (q (w 0x21c20685510efa 0xc8c3f087f10106 0xaec4e78ac2842b 0x103400581110126) (w 0x196c041814702fe 0x59436c805b04c6 0x15443be800b06de 0x51c041840d01d2)) (q (w 0x153404382150646 0x20e1598a948017 0x2b6a005c5430015 0xba4096802d01ea) (w 0xaec132855d06de 0x22ac24e8834810f 0x13d2074c4f909be 0x7340ef40f582c6))) (q (q (w 0x2c276411183ae 0xd4427c80f0828f 0x153c56a87e081e3 0x1fc43fa800b0f7e) (w 0x20dc300896e839b 0x5ac07f4215858e 0x1f82131c6d9159e 0x7343be42e18a9e)) (q (w 0x2c045644147828e 0x1cd20e6c38d070a 0x1ac430380650256 0xe144024065920e) (w 0x1174245412b8712 0x2182179c55d06ae 0x4aa182c7f7116e 0x99c41b412b871a)))) (q (q (q (w 0x99e15d816d013a 0x143444085010609 0xc1616282b308ba 0x19c36c8acf1525) (w 0x184404981450b8e 0x9143fb884f05aa 0x1d6401d42d585ba 0x20444ba86930b8e)) (q (w 0x17f43018605102a 0xee06b8a29109e 0x35c1a1c09d08cd 0xd5600587bf0efa) (w 0xffc01d89a9165d 0x10d41a683c30cb2 0x1fa43d583550b66 0x2c3df877d01ae))) (q (q (w 0x147c10e80ac8077 0xf42056c3690a2e 0x151c3f043558016 0xb521b4c14706af) (w 0xb5600587bf01ae 0x1aac408866f0669 0x193c1e443358d4a 0xb5455a81cc86df)) (q (w 0xd0c38985b3030a 0x1efc06b87e90f56 0x10943e6858b0016 0x2b2431880ac839b) (w 0x159c2d98389070a 0x73416382b3058a 0x1fa43d5841908be 0x1efc06b83510f26)))))))) (q (q (q (q (q (q (q (w 0x1df41aa84430016 0x1bdc3f8814706d2 0x12ec54a8570815b 0x15fc27b89610d4a) (w 0x1c4c21e818505aa 0x1eac22c845f0686 0xd4425c81b901ae 0x162c221800b0f7e)) (q (w 0xda43be83550f9a 0x1e4c0a386f70fe2 0x95c1f041cd815a 0xdba16ac3b90656) (w 0x1fdc49786110d4a 0x2a541c082d505ba 0x2ac422c845f0d9a 0xb1438985ef030a))) (q (q (w 0x73415582c70566 0xd543e6858b015a 0x51c3f487ab0886 0x12e40dc80d70f26) (w 0x1bdc00587bf06a2 0x2b63be83690fe2 0x73606b81631271 0x15ac564841b0075)) (q (w 0x28a404b8b430ae2 0x1f342c5832b0556 0x1c4c12b8181039a 0x1fdc41b846f05ba) (w 0x184c30388190c66 0x191432886490c9a 0x1e4c0a387ab015a 0x2d1c06b826506a2)))) (q (q (q (w 0x1bdc3be800b0f7e 0x51a01dc7f106d2 0x77201dc03b0a96 0x2cbc57740ad84ae) (w 0x51e19b84e106d6 0x109c22782d581a2 0x2c3df87e90f56 0x5e415d87f1144a)) (q (w 0x66c26e82788657 0x27041a088e30fae 0x5e43f883cb0656 0x1f8437b803b0576) (w 0x1efc0bc898c8657 0x4021a0c7f10016 0x2cbc10d426184c2 0x112c32b836b077a))) (q (q (w 0xd0e1a88179130e 0xec37b83410655 0x90c03486d88657 0x99a034c7f1046e) (w 0x16bc22c845f071a 0x41c5778887049e 0x93a133c2bb013a 0xaec083826909c6)) (q (w 0x93e0d184b6820f 0x1c7c1de85630b82 0x17b42d9863b0bc2 0x25c04f82670576) (w 0x41e22c845f020e 0x15c41de8adf0d61 0xc7a134c5b30c76 0x2c5444485bf0a76))))) (q (q (q (q (w 0x1efc06882bb0616 0x16dc18c431f8016 0x17ac2b088f88683 0xd04120823b13fa) (w 0x23621b7c71b077a 0x41c13486450abe 0xd4415d836f078e 0x2c3df80d104ce)) (q (w 0xc7c04b87ab0fd2 0x168c3118ac086e3 0x41c32283370ca2 0x1fa43d584e309ca) (w 0x2c3df80d10576 0x41e18f8097013e 0x41c1b783c306e1 0x34415d87e90f56))) (q (q (w 0x25c00587bf06a2 0x29342684107863e 0xf0c134855f07c6 0x16e41b78273078e) (w 0x25c083849909be 0x1eac1a88267063e 0x1efc06882bb0fd2 0x1fc41b48b0f0016)) (q (w 0xee195803b0dee 0x6c25888ed0f05 0x99414885651386 0x6e42d88190aba) (w 0x221c49788e71451 0x40e08185c10b7e 0x4741c383c114d9 0x4d409b847b0242)))) (q (q (q (w 0x12c02682c70862 0x1fa43d5809d01fe 0x113c37b816301a2 0x762083c00b0f7e) (w 0x231c0cd819d098a 0x12404b8783058a 0x40447f81b70372 0x99417888fd1016)) (q (w 0x58c06887e90f56 0x1efc1a8844f0dee 0xec3c9825d0016 0x11ec3e98362823b) (w 0x1b6456783cd01fe 0x13a41a587d681ff 0xefc162856b09ba 0x157417a84f701f2))) (q (q (w 0x1fd4058885b126a 0x4743be81810022 0x1eac12e81070e26 0x58c06887930076) (w 0x1efc1a8844f0dee 0x197435e80ff0016 0x181c2e988190c66 0x204432786130b92)) (q (w 0xf6c32886490c9a 0x58c06887e106a2 0x105c3df844f0dee 0x1fd2058c00b08e6) (w 0x1df441480f98a8e 0x2c42a780b10dee 0x24c31989268163 0x2b3c08281030b8a)))))) (q (q (q (q (q (w 0x164c5588637077e 0x286c3fa803b087a 0x1d6c389818506a2 0x1bdc00587bf01a2) (w 0x3fe05887cd0f26 0x3fc57281e703a5 0xd4450d87f50076 0x1efc068875b0e26)) (q (w 0x1e4c05887cd0016 0xbc43c140ff8dee 0x19b404f8097090a 0x6e408184990c26) (w 0x79c3eb86510c92 0x2b9401083db11fa 0x10f455883790886 0x9942c987e90f56))) (q (q (w 0x6141a88a1b0fea 0x1efc068875b0e26 0x1b641ee87930016 0x1f3437b80ff02be) (w 0x14a010c03b0162 0x98c2df8811101e 0xb6c01e8713013a 0x3443f080210efa)) (q (w 0x1f3437b800b0f7e 0xec3c9825d0162 0x78411281528043 0x16742e586890a0e) (w 0x23fc26883e50afa 0x16fc2ec864f0d7e 0xd3453e86110c26 0x286c3ad82fb12ae)))) (q (q (q (w 0x1e4230855d01a2 0x8425785470fea 0x144437b800b0f7e 0x5e413040218076) (w 0x288c329814680f3 0x2034408865d0576 0x1f841a880d1089e 0x2c3df87e90f56)) (q (w 0x1bdc01087cd02f2 0x3fe21681468163 0x2c415d861701f1 0x1f340bc800b0f7e) (w 0x1fd2058c6f70042 0x185c18f80f986ae 0x1efc389821f013a 0x8415d86f70016))) (q (q (w 0x205438289de8207 0x185c3fa85630b7e 0x1efc01082bb0dee 0x60c55841078016) (w 0x161c0838acf07ba 0x40c58786170fea 0x1bdc01d800b0f7e 0x110c01082bb0162)) (q (w 0x237c5ab856a820f 0xd441ab411d8aba 0x34430b88090fea 0x1bdc00587bf161e) (w 0x41e08380210576 0xaec00588a90f7d 0x2ac2010c6f70042 0x40c0c1840115ca))))) (q (q (q (q (w 0x97c01087f50b0e 0x41c0248acf07ba 0x8601d86f70162 0x217201dc695021d) (w 0xcd44b740b182fa 0x1fa400b81af0fae 0x10c44a088a0802f 0x6dc1fc80ac8207)) (q (w 0x2c2414a87d70db2 0x1d940a7861309be 0x200417d842d0d7e 0x1e8c3f487ab11ae) (w 0x11341e58ad90fc2 0x2b600587bf04ca 0x1b6440088451505 0x113401080ad00b6))) (q (q (w 0x8a2056c00b0f7e 0x5f43be8695017a 0x5c0818713015a 0x113456c85950fc2) (w 0x2c3df80210ae6 0xfc200bc7f108e6 0x10c43898021016a 0x2a8c23c833f084a)) (q (w 0x193440886330cba 0x1fc41e587e10c8a 0x1fd42a3800b0f7e 0x5e3c98355002e) (w 0x88c1d689490365 0x214c32283ff14ca 0x1abc408882d092a 0x1eac21888a10d4a)))) (q (q (q (w 0x2c3df87f5089a 0xcb41098244815b 0x1b640c382ff10b2 0x197423d83bf079a) (w 0x151c3f086451022 0x15ba05ec58904ba 0x1f8429988570a16 0x2064408864507f6)) (q (w 0xf3423d865f0cba 0x162405e805b0db2 0x84218815d015a 0x1efc227825d0a22) (w 0x18c34a40ad8016 0x2a0c40b86d90efa 0x2044327865d0d7a 0x72c55d87ac80c7))) (q (q (w 0x7140ee899d059a 0x19143f088570392 0x43c227825d00c6 0x18e3df817d016a) (w 0x1b64251813d03dd 0x155c418816705ba 0x97403184250012 0x97408b40098f7e)) (q (w 0x125411181b280c7 0x19742168351105a 0x1e8c46284e1126a 0x113c1e681671506) (w 0x16c00440bd8aba 0x18c3fa80bd0db2 0x1efc3d580ad0e26 0x5c28880210016))))))) (q (q (q (q (q (q (w 0x230434140098f26 0x14a00bc3cb08f2 0xb8400587bf15b2 0x59c45a40ad8fe2) (w 0x12402d86d9079a 0x1c4c0be80b5021e 0x8422780c5129e 0x2c3df87e106a2)) (q (w 0xf340f5847a817b 0x5540db86d90862 0x443b581930e26 0x2f43fa858900c6) (w 0x113c06280210fc2 0x2c3df80e30efa 0x1df4056854f04ba 0x1e4c00587bf01c6))) (q (q (w 0x12dc31740098012 0x17b41d7865c8023 0xaf421784290902 0x2b61e5844d025e) (w 0x10bc21482f90981 0xac416180ad025e 0x32056c3cb089a 0x7dc093822f06ee)) (q (w 0x1284033810f054e 0x360be805b04ae 0x226c36c865d1611 0x50417d800d01c6) (w 0x1c4c0be80b5028a 0x1fa43d58425015a 0x2415587930042 0x1efc3f8844d08e6)))) (q (q (q (w 0x1972033c7f50016 0x1fc403384d900ee 0x19e3fa800b0f7e 0x6dc3f0805b08e1) (w 0x2a0c14a86450db2 0x184c2da885301c6 0x1ffc35f86b90d7a 0x974058832505ba)) (q (w 0x84144826500ce 0x113400482ab0f26 0x19e00587bf0fea 0x1fc403bcad905c1) (w 0xea056c7bf0fea 0x2d436c805b0006 0x1ffc35e88531506 0x5f425182dd05fa))) (q (q (w 0x2b412e82c70e26 0x1e4c01080670efa 0x1fd422680090556 0x52a001c00b0f7e) (w 0x19a439a85db00e2 0x1b640b384a509c2 0x5040a2811b001a 0x1094213842d016a)) (q (w 0x5f423987e90f56 0xd5a006c44f0fe2 0x24fc32e88110c8a 0x1e4c3be80e3001a) (w 0xb1415980030556 0x8400482c70e26 0x2c3df87f1089e 0x1c4c03180030a96))))) (q (q (q (q (w 0x1e4c0108003058e 0x21542ac40038012 0x1dc3df400982f6 0x113455b851a801b) (w 0x18e05580b88077 0x19e3fa84db0005 0x5cc21889c510a1 0x2c33a87be80ef)) (q (w 0xc0b4877d0006 0xc2a580668007 0x181c40c82168007 0x25e441086bf0d6e) (w 0x2c3df87f508c2 0xc3e6841104ca 0x25dc37040678042 0x2b60558063002a))) (q (q (w 0x151c3f0883d044d 0x138c54a8071047a 0x263c2b685710a62 0x262435540718f56) (w 0xfbc024833f00e2 0x127c10780ad141a 0xb7412281f903fe 0x1d0456683b90db2)) (q (w 0xfdc0078425086e 0x62c221845908be 0x67c03387bf0822 0x1f3416380210016) (w 0x3e3be87930006 0x127c056820f0489 0x2b6208818b1556 0x1244572839107d5)))) (q (q (q (w 0x10443c9818b092e 0x2c601080030f9a 0x1c62b6855f00e1 0x176c36a84e300c1) (w 0xcfc03886b10d5a 0x7e40ff80ad07de 0xee436c82dd048a 0xe8c1fe83bf159a)) (q (w 0x109421b87410876 0x67c033800f0162 0x1fc40c587e90f56 0x1f342088793058e) (w 0x1df4010800301c6 0x3e389800b0f7e 0x912030c0ef0f99 0x184007406783fe))) (q (q (w 0x107a007c0210006 0x3a038c4590242 0xc3e680210466 0x3c2c9818f0f26) (w 0x1e4c00187cd0042 0x3e001802100c2 0x1df43df85ad0e25 0x2b92056c00b001e)) (q (w 0x2c624884970722 0x218c465834500d1 0x1c1417388150c32 0x1df43df8411016a) (w 0x1f34056800b001e 0x1efa034c0210006 0x1df4007800b0b5a 0x1fd42c380b0815b)))))) (q (q (q (q (q (w 0x1c1430986bf12ba 0x1c4c0bf843d06a6 0x2c3df8411015a 0x1df400187cd0042) (w 0x14a007c069001e 0x90c15c8069935a 0x10441b081890db2 0x1e4c0ad87bf0fe2)) (q (w 0x3c00187cd008a 0x2b6389800b0042 0x54055872900d1 0x1c4c15c815b015a) (w 0x10443f8800b0f7e 0x1f3400780450f26 0x52034c0210006 0x5fc053836101ce))) (q (q (w 0xc3e6841100d2 0x82034c021001e 0x3c00187cd008a 0x1b840da81dc808b) (w 0x1fd418389ad046e 0x1e4c034800b0f7e 0x18c0e382970a96 0xae40aa836d022a)) (q (w 0x10441b0817f0e26 0x8400187cd001e 0x1b52031c0450f26 0x1afc219823f0bb6) (w 0x25742308995135a 0x18c062805305de 0x5fc36c87130572 0x1eac1b081550312)))) (q (q (q (w 0x1e4c00587bf0fd2 0x1f340078411008a 0x1cd2031c0210006 0x8fc2ed80730542) (w 0x1adc21584330472 0x26542ae89ad0d7e 0xaec0b282ef12ba 0x46c0bf871300a6)) (q (w 0x39c36c80910226 0x18c00a805b0156 0x1efc3f487ab0822 0x3c00187cd0016) (w 0xe02287930042 0x2312007c15b0c2d 0x1c5200ac2c70862 0x86388870d15b2))) (q (q (w 0x1ef43e081030e0d 0x1f8c00b87f2808b 0x84163843110fa 0xc2a0800b008a) (w 0x1c1c1e58014802f 0x114226855d0f7a 0x113400b40458f82 0xe2031c00b008a)) (q (w 0x22c4551801d0b42 0x36c070865d0cc2 0x13f200ec481116a 0x15845a984e301b2) (w 0x261c00a88e30896 0xae43b380170862 0x1fcc3ca83510796 0x8403187e30fda))))) (q (q (q (q (w 0x11200ac0030a82 0x5e38386eb02de 0x23bc548853106f9 0x2c641a883cb011a) (w 0x1ebc3f982c70862 0x8403186f90fc6 0xc2a0800b002e 0x1bd456c86f88073)) (q (w 0x8401c816f1652 0xc2a0800b002e 0x1f3c1cb87b2802f 0xc00580170f96) (w 0xe65998794802f 0x8401c81730029 0xa400284650e9e 0xc2a0800b002e))) (q (q (w 0x5429f8002802b 0x5e2a28002802b 0x1163ca80290df1 0x9942e08887106d) (w 0x8543da4063957a 0x103c2ad88770882 0x164413280030016 0x1ef43c284150006)) (q (w 0x1dfa034c0030016 0x1dd429f807395aa 0x18e031808d8a82 0x5ac19682570dad) (w 0x164449b82dd02aa 0x18c3bd8791109e 0x1a404e8003058e 0x560018545002a)))) (q (q (q (w 0x2a3a031c0050dd5 0x1a627c882d0516 0x18c29f8ad50089 0x5400183bb0016) (w 0x1e4401486f48123 0xc00a80910053 0x2c1c7876e802b 0x2460b6809d0572)) (q (w 0x29e2a085ad0ee9 0x2ae00582a91071 0x24405589370ee9 0x27415c80030a82) (w 0xc2a2801502da 0x1ec402d83a08123 0x1ba40ad86c7134a 0x1b8c22084610636))) (q (q (w 0xc2c2b9808911a2 0x27605383510572 0xc04e85ad14c1 0x2c0488063002a) (w 0x3c573409d802e 0x18c04e80030572 0x5600a800b0122 0x14fc1a88a1b0e29)) (q (w 0x151438085410e1a 0x54001800b0e0e 0xf2c1a8801c802b 0x194041812c803b) (w 0x13e42238451019a 0x157414683cb0212 0x2354213807a80cb 0xa341e5810900ca))))))))) (q (q (q (q (q (q (q (q (w 0xacc00840658aba 0x139454a81a3122a 0x53441a85e10bea 0x114406689db13ba) (w 0xf2c08480ed088e 0x4604f855d051a 0x3ec458814d06cd 0x235411a86b9084e)) (q (w 0x4240328011119a 0x1e5c43b83cb0aba 0xc2a087b70f72 0xc00584150016) (w 0xcc2008c00b0f66 0x206441689470446 0x644511865f0cba 0x15740688163062a))) (q (q (w 0x1f6c3e283cb089a 0x4400185410f42 0x245439688c880cb 0x13e42ae8aa30a2e) (w 0x17cc22e845706a2 0x1ee346862d0d4a 0xf1c18285b30ad9 0x157403486a500f6)) (q (w 0x17cc22e845706a2 0x4456a806480f7 0x20e227801080cb 0x58c00ec01d1271) (w 0x17940418509039a 0x108c001801100ca 0x31a008c00300ca 0x1edc3dc87970892)))) (q (q (q (w 0x2c51280030a82 0x19600881790576 0x289403288f1018d 0x15043cb87b90f6e) (w 0x440bc82bb0006 0x20e22780658016 0x15043d087db05a9 0x23c451280650006)) (q (w 0x4415d81790106 0x24e406b801c8123 0x20c0488509013b 0x196008817900ca) (w 0x117407886a50239 0x21ec14c408388ae 0x152c3e740918d8a 0x1ecc51c87710106))) (q (q (w 0x1f143cd87c70016 0x4415d80030a82 0x20e03280150252 0x19f41b586c5027d) (w 0x193404b8b2f0c66 0x3444dc8aef1012 0xd443e3879b0576 0xcdc00185410f8a)) (q (w 0x44041800b0f66 0x2a6c4ad40a780ca 0x27d408f89470a26 0x181c40c867d0632) (w 0x1944324864d0c46 0xaec2af83e30ff2 0x25c1b740ab866e 0xf1c27180d115de))))) (q (q (q (q (w 0x1e6c15d80ab014e 0x1f1404183510f8e 0x1ecc00880030a82 0x3cc0d480650016) (w 0x2cbc59540118022 0x1ad406984e1126a 0x1dea032c26501ae 0x261c03280838a8a)) (q (w 0x15043ef87e50f4e 0x1f7c4c18163089e 0x2c3de80030a82 0x22ca008c0110f96) (w 0xa7a032c42d078a 0x440058063089e 0x2ae29f86f8814f 0x1d3c0b4801f0039))) (q (q (w 0x7e29f8044803b 0x1792056c3bb15b2 0x2b4094801d09b6 0xa7c03180150006) (w 0x76053800b0022 0x5a422786470ff5 0x2d401482bb1492 0x1f7c4c180150dea)) (q (w 0x18c00e80030a82 0x460058011053e 0x55436483bf0e85 0x160c2488195091a) (w 0x35c1a8807b0f2a 0x28b43c2878b0f1a 0x11cc09485410016 0x4421e8003081e)))) (q (q (q (w 0x761448333002a 0x1edc29f895f0f81 0x29e00185410016 0xd3a058c7790bc9) (w 0x212c3ca40b58b22 0x1fdc16e80b50e9a 0x17cc1ff86510c26 0x2c406b840f06a2)) (q (w 0xc00a8011014e 0x2c2a00ec01d0886 0x164424b8885005e 0x2d621e840f030a) (w 0x1b2448183cf0e85 0xd443ca8583032a 0x126c05a878d00f6 0x11cc09480b1003a))) (q (q (w 0x4421e8003081e 0x35c1448333002a 0x1a1405a401d814e 0x1da203dc40f0b22) (w 0x4403d8017003a 0x1b9200bc003002a 0x4403d801701de 0x135a00bc003002a)) (q (w 0x1f042c181951206 0x150400587b70112 0x4421e8003081e 0x1ec51c82bb002a) (w 0x5c00180150022 0xc0058414803b 0x14fc45487e2814f 0x29a2058c2bb0a82)))))) (q (q (q (q (q (w 0xaec05380b110d2 0x76001801d002e 0x65436081650ce9 0x103c04486f90b06) (w 0x2262a086f1087a 0x224053c5450dc5 0x5c00e806301de 0x4400a80030016)) (q (w 0x7603d8790802f 0x1bd429f88a90fe5 0x1ef400e82bb01de 0x5400880170016) (w 0x20a43b740118006 0x73c20785450f66 0x2c05487850f82 0x5c200ac0030022))) (q (q (w 0x136c00a401788a2 0xc4c34f88668113 0xb4212861b0d6e 0x15143b782e9010e) (w 0x2243d9858d081e 0xc15d80110aba 0x1f0200ac00b002a 0xc00580150a7e)) (q (w 0xb61a88a1a802b 0x204424a84b30e6d 0x28d400a4087889a 0x288c21687e68113) (w 0x3d419b84e1100e 0x113c1a880d102c6 0x2243b887750eee 0xccc00a854104ba)))) (q (q (q (w 0x22600180110a8a 0x17f430986bd0035 0x1944324864f0b7e 0xa3406b87dd010e) (w 0x1e343b4844d06a2 0x150404487870f16 0x151419980150aba 0x124405401b8006)) (q (w 0x1f3c00c835103be 0x96c12e853f0bca 0x22600a80030022 0x2a622781630d69) (w 0x864463825f080d 0x6dc0dc86070d92 0x1944024804f077a 0x113c406880b11fa))) (q (q (w 0x1da41a880a9012e 0x2243c3878b0f1a 0x542a085450666 0x6c001801104b6) (w 0x15e02b80748037 0x113402781770e2d 0x1d62a0878b06a2 0x11f429482c5117d)) (q (w 0x1d1c4aa82f509ee 0xf1440c865d0d7a 0x1924408864f077e 0x3440b1880f126a) (w 0xd4403a86c904be 0x1e343c0801104b6 0x157400185410f16 0x1e1c00a8795089a))))) (q (q (q (q (w 0xc00d85810b1e 0x103c0e7401b8022 0x1da203ac0110006 0x212c2a28795005a) (w 0x6c03a878b081e 0x4412d80150a82 0x544e8801b8006 0x3cc0d48936805b)) (q (w 0x76c00a40758576 0x6e412340898036 0xc3c1bf84031346 0x18642df85fd0cfa) (w 0x28643fb892f0c1e 0x994069835101ae 0x9d40fd830e8153 0x182c40a88870c32))) (q (q (w 0x17e405489f105ce 0x1444069870f0b52 0x1f1c04b809f04ca 0x1d404487c50352) (w 0x54199801101e6 0x6c15d80030a82 0x10b42ff80a480eb 0x1e406580d50686)) (q (w 0x5203cc2bb02f2 0x7cc1b54089889e 0x51a04bcb2f01ee 0x2243fd842d0552) (w 0x5e415d8351130e 0x1d43b887750eee 0x54199801b0016 0x254a03ac0030a82)))) (q (q (q (w 0x1d4001801104b6 0x24a203ac0030a8a 0x163401687cf0016 0x4400180750b02) (w 0x22407f88f28113 0x261c15d87ed0f5e 0x16343e7817906a2 0x150401687e30036)) (q (w 0xc00880750b02 0x13ac1274089802a 0x238c32f85e109ce 0x10b41e280a50b52) (w 0xaec03c8343013e 0xe5436d407982f2 0x1ebc10d80990092 0x1fec21680190fda))) (q (q (w 0x25c15d835102f2 0x35403c87fb085a 0xd444c380890196 0x1f8c3f682bb02f2) (w 0x163401687af0f9e 0x96c00d80750b02 0x5400880030a82 0x3442308808802b)) (q (w 0xb643780a68037 0x163c03ac5450ed1 0x1141a88a1b005a 0x2c00a80630776) (w 0xb6001801104b6 0x1f8c2a287790ee9 0x23dc3bf40798a82 0x1e41a884db0a8a))))))) (q (q (q (q (q (q (w 0x18c01689290006 0x24ba016c00b002a 0x14fc01640799642 0x286c371402d8006) (w 0x212c1a885450df2 0x1504092825b0de2 0xa7c207801100c6 0xb4001800b002a)) (q (w 0x1b6c12f81d68007 0x10b45a6400b836e 0x5600183d68023 0x9340e18051097d) (w 0x63402e402d8006 0x292c0eb811103be 0x132c12e85930026 0xc00a81ad0a9a))) (q (q (w 0x9e425584a880a3 0x17600181ad07f2 0x1c2044c0150ded 0x2792038c3e30856) (w 0x162c00340978006 0x2660678088800f 0x425f826d11c1 0x4045a280490096)) (q (w 0xa241998099020a 0x20cc12a808902f2 0xc0d68713017e 0x26d4188872a813f) (w 0x188433482ed0f32 0x171c2e48819105a 0xccc04f85c10b7e 0x5c17487e90512)))) (q (q (q (w 0x15343f0855d02f2 0x157417486fb0112 0x25c42e40178f9a 0x1f3414480170f26) (w 0x74200bc003035a 0x29bc15b86870372 0x29414483331242 0x2054310866902f2)) (q (w 0x27e2df85c70b92 0x12fa053c76d1241 0xc0248acf04be 0x1fc400b83228153) (w 0x2243e68a21002f 0x214c21087508163 0x183c30882bf0d26 0xa2419989f109aa))) (q (q (w 0x413681790796 0x4140808b450096 0x26416f82890666 0x1f3400b808902f2) (w 0xb7c04f80030fc2 0x5e43f487e10132 0xd2025c0890f9a 0x1f8402584310582)) (q (w 0x5e405887f50a8e 0xd63e680170112 0x404025c0930505 0x244433485c9019e) (w 0x1e4c04b871302de 0x1f3400b83cb006a 0x5e00181ad0112 0x24c10182070049))))) (q (q (q (q (w 0xec42d580a9067e 0x6dc0dd890907da 0x109421584330dbe 0x33c49886810526) (w 0x187c40a882d0192 0xedc28185050c32 0x157417488c30626 0x10143f483330936)) (q (w 0xb0404480f3043e 0x1c4c14480510f26 0x15343f080170e76 0xc8c00187bf0fe2) (w 0xa742b540258f7e 0x9fc50582ab0ada 0x19ec147853904d6 0x1ae40dc86131032))) (q (q (w 0x2a3c3b086bf0d6e 0x157427c80cf05f6 0x15343f085490fea 0x5c39d8713004a) (w 0x22414483330f7e 0x200bc003035a 0xb8c0458337009a 0xa24199844f1016)) (q (w 0x63e6800302f2 0x41403289b30e69 0x12e40db81b90152 0xb7c3f482890666) (w 0x35c0bc84e11446 0xd44000843106a2 0x1fd43f885470fc2 0x1f3404480170f1e)))) (q (q (q (w 0x197405289e08003 0x24e422180790c5a 0xa2419987e106a2 0x166c2a383cb0fd2) (w 0x5e43fa80010a22 0x35c24d830b0f1e 0x63e68089002e 0x75a012c0030639)) (q (w 0x97452581df144e 0xc0d680250996 0xaac1de8492806b 0x172440c8285020a) (w 0x19a432f8093012a 0x23bc51184e10906 0x10c401a87f10796 0x1e4c04b871302de))) (q (q (w 0xa2419987cd0002 0x5c06b87e9035a 0xdfa000c0030112 0x18dc36c82e7143e) (w 0x10f43bc87f515ca 0x24bc453404d81ae 0x35c02689c700a3 0x5c1a880f3161e)) (q (w 0x6b41f482e70112 0x13600180010996 0x1343f085470969 0x236c23f404d802e) (w 0x2d1408085eb01ba 0x1442df82bf020a 0xb7c1448333125e 0xb9c032c35101ae)))))) (q (q (q (q (q (w 0x12e40dc8b470fd2 0x1f8400b808906a2 0x22341d5856a80f3 0x16fc299853707c6) (w 0xa2419989d91046 0xb041a880d705be 0x139409882088117 0x17bc0d28241011e)) (q (w 0x22c04d87230bc2 0x1e416085e91032 0x2d1c1a884b90372 0xa24199849b0fc2) (w 0x13416f87f10fd2 0xc044801701ae 0x90c27b848680f3 0x1b6425e85c5079e))) (q (q (w 0x1241388043020a 0x8340cb81cb03b2 0x13741cc835d1332 0xfe413c805d0672) (w 0x22406b81ad00f2 0xc02687f1002e 0x10e04480f3161e 0x414237804903d9)) (q (w 0x22e2026c5bf0c5a 0xb7427b87f50886 0x24bc4b080690c8a 0x12e40db804d1022) (w 0x35c1fa87e106a2 0x6b402e827e809b 0x131c370405d8006 0x12e436c81b704ae)))) (q (q (q (w 0x1f84026835102d6 0x9438987f100ba 0x10c3c98097006a 0x2240d680170002) (w 0x2c1c0a440018006 0x1a00bc2fb08c2 0x10403540078006 0xd60ef81d71496)) (q (w 0x75c037820b007d 0x97401a4041838e 0xc0d680250996 0xfc12486e0806b) (w 0x206c0d681b105d6 0x96201fc003038e 0x154099805f0416 0xfc26587930fe2))) (q (q (w 0xaac3d683510082 0x206c012826f0f7e 0x153c3f081ad0aa2 0xc04480010efa) (w 0xfe22a88fa8003 0xc1a481550035 0xd4422688f48037 0x18a021c43102de)) (q (w 0x156000804d8a86 0x44202ec5430001 0xd1c44a86cb0a42 0xa0c25484a7017e) (w 0x6b4220827f0ab6 0x17e00180010a82 0x12c48e40698616 0x32405289dd077a))))) (q (q (q (q (w 0x1864310881510a6 0x157417483b70626 0x5e43dc853f0f82 0x12e00181ad0002) (w 0x12a41a386cb094d 0xa1c155804a80df 0x1dbc19981ad0882 0x4034840f0f66)) (q (w 0x12e001805500ba 0x9fc19082cb0459 0x8b202ac0030ab6 0x17616582eb0492) (w 0x292c0358055050e 0x150c22080250f0a 0x12c0018001035a 0x1b0401682d68097))) (q (q (w 0xec0048a490dba 0x1ac1748ad9089a 0xa1c1558a4b004a 0x15043788441035a) (w 0x103c1fa829f002a 0x1b8c05580030002 0xc2c02f80150096 0xb403740098002)) (q (w 0x540ea80df05ae 0x292c0d6802500d6 0xb600180010882 0xba40518b2500a1) (w 0x934116403b81ae 0x1a600182d7059e 0x8dc12f890f0cc9 0x1a438a88950222)))) (q (q (q (w 0xa1c2a0853f0f9e 0x1ac185805f081e 0x110452581ad004a 0x1e603780030002) (w 0xaac02585410076 0xa1c207802d0012 0x1104185805f035a 0x1c02004c0030002)) (q (w 0x11343bd807700d2 0x1dc403c835115b2 0x103c03580090eea 0x17c01282871496) (w 0x150402581ad0882 0x26001830b0002 0xb6001843d0b79 0x11d400882af0681))) (q (q (w 0x5401a86e48023 0x2b400040158012 0x402580150052 0x24ac38140158012) (w 0xa1c2268069010e 0x1e2c02f879500d6 0xd429f80251496 0x35c0048541035a)) (q (w 0x4264804b002a 0x15402f40158006 0x292c0d6802500d6 0xee00180010882) (w 0x110401d806f050d 0xc00a8001035a 0x1ac02e8786802b 0x941438a4b081e)))))))) (q (q (q (q (q (w 0x40d684410076 0x5600480150006 0x2400a80350ed1 0x1dec56c8a608013) (w 0x15043ba804b0012 0x1dea004c001002a 0x103c17b853f00e6 0x543ba80090ee2)) (q (w 0x2600085410096 0x206c012804100d5 0x1104001826f035a 0x23ca000c0090002) (w 0x1e12004c16f0862 0x5600186eb008e 0xd600182cf04fd 0xa0a01dc00304fd))) (q (q (w 0xc14040418006 0x15600182d08097 0x2fa02ec0030509 0xc057405f8006) (w 0x1be00180c080d3 0x1a5a039c00305d5 0xc4a640778006 0x21e00189a680f3)) (q (w 0x8c2044c0030675 0xc51d408b8006 0x266001864a812b 0x281204dc0031481) (w 0xc39d409f8006 0x2ae001835a8153 0x225a056c0031105 0xc4a240af8006)))) (q (q (q (w 0x2ce00180b28163 0xb4a05ac0030175 0xc01140b98006 0x11e00180468047) (w 0x69a05dc0030355 0xc01840bd8006 0x2de00180b68063 0x8b2013c003004d)) (q (w 0xc1c940bf8006 0x31600184ac8183 0x1bda001c0030605 0x150c3f040c78a86) (w 0x3360ac87be8197 0x5fc01380590225 0xcba013c40d0166 0x2e40c2834f00ce))) (q (q (w 0x4e408c40598b16 0x2d44e9802b016e 0xae00080990812 0x19e04c84250eb9) (w 0x19c0018a150e05 0x264212855d0056 0xae3e680630dee 0x48c03e84270ff9)) (q (w 0x78c2fb85cd048e 0x3244cf81510b4e 0x186430985db119e 0xb7c43286bf057e) (w 0x205c01f86fb145e 0x1fa417480cf08aa 0x1e4c0bc855d0efa 0x1aa015c7cd0056))))) (q (q (q (w 0x10201fc06900de 0xaa033c06f0176 0x1df2015c7bf0aa2 0x26421287d70dfe) (w 0x1332034c0010dee 0x1a43be82e90796 0x1e4c3e687bf0056 0x412015c7bf0aa2)) (q (w 0x16fc240831700fe 0xba443288250c32 0x2ec02e406982f2 0x1f605e811080bb) (w 0x2b4035806f00b9 0x50c05d839a80bb 0x109402f8097010e 0xbec517879f0236))) (q (w 0x1bdc0b18455019e 0x1f3400080b9008e 0x27bc33980a480d7 0x1f34035885c80df) (w 0xac3df80330512 0x35c5430057 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,100059853537304),(2,14362550358),(3,140202833617041),(4,29319919505392267316895766),(5,76775681921097762557190160),(6,9150548931494032580705),(7,572004985794428957),(8,1260139123313728626031391655759250551636082720),(9,1153054010859249824),(10,117653516058648),(11,4685864838128323469320),(12,17047003262),(13,4888617845835153870036813670981640),(14,9187559536323520757824),(15,136897653899288),(16,76775645018598015891071004),(17,1032476148829575920309466660893),(18,1343635),(19,1117016417075699865),(20,1121528256127303704),(21,136354475270230),(22,15101264029),(23,14765719685),(24,140754200232089),(25,16644759606),(26,12550701213),(27,14130777974245820211287),(28,76775645018617807100371008),(29,1540260),(30,8892344059559316684945),(31,1220742),(32,1343636),(33,4685936918815997927449),(34,1144051203006005272),(35,1581209),(37,1540244),(38,16710811672),(40,215422725435855409591183736854),(41,16644497534),(42,12953559213),(43,9799082121),(44,140202833617053),(45,10268844169),(46,1540230),(47,1286293),(48,136349979189344),(49,14362001432),(50,144296839149654225763516449444155762089990),(51,133),(52,314466089897892894653286629393),(53,123159731757142),(55,454917444944371744),(56,229254282010653),(57,12953559214),(58,136902083084342),(59,1417364),(60,105565935337620),(61,136904298733725),(62,8560325178182897877165),(64,227057674862654),(65,136905304703030),(68,1425565),(69,140203907358880),(70,1121496370357395510),(71,1711429986982141981),(72,4169450606049742217295),(74,10335994003),(75,12953354397),(76,14765711513),(77,1343645),(78,279805582297442755326261854233),(79,1343641),(80,38387896287284599861149758),(81,314466089639638480372145266710),(83,2398346975799004078105),(84,15101255837),(85,1540249),(87,1581213),(88,15101288601),(90,1253525),(92,12953559197),(94,1417381),(95,1044937379943841927),(96,1253509),(97,77380144830940264872665127),(98,125351036977176),(99,14429650968),(101,15436800102),(102,14362132566),(114,10268188733),(116,572019281996062812),(117,100615582834820),(119,15100780697),(124,16644030566),(133,1589832797647241252),(134,38387195256960555451867198),(136,8560325178182897877156),(149,4169459612149284053069),(157,15828450447202401878048),(204,8892344059556766269576),(208,3800484196078684921894),(222,172882219891467661308025227170367893020711),(223,100616522317956),(224,12282355879),(225,11745419399),(226,132506654728328),(235,127555161342116),(248,572017632728588375),(250,123709689569425),(251,12483674284),(256,4685981958111746293808),(258,484580037223544979833145699940831389499438),(264,16712081633),(277,59485508672314747789346716269643661378),(292,12953460911),(293,11879702673),(294,16174686383),(296,8892344059559652221088),(297,11879686289),(301,16712081641),(302,16174817457),(315,2576128491667399616550149602787372),(317,11806488226453558624273),(318,3984789486886082314262),(335,15034138720),(337,2292174755704676234238833057022001),(342,2150098845719558013830939430526982),(346,67964530076134675750636250732641624093),(364,9445849982156366422161),(367,292766415063351318),(368,16644497510),(377,4685981958111746515023),(384,486442092177580064),(388,1144019321397625006),(390,4694451154981720122096879808084199672020934678),(401,16644759678),(403,77380624270623806024188077),(404,14362796118),(409,1491011),(414,9445746381770133455005),(427,17114792038),(428,572013783363887129),(434,38386973855493774786355229),(437,15053020595190753755202),(441,38387453493357689371549721),(442,13208440776058034995287),(462,130307430523052),(466,549492487161913373),(467,20937612818534210665086773302172762120),(475,38387896201692564689485856),(477,136896043286552),(517,136905372737751),(522,136903559659574),(546,3579078225696647258134),(604,3800421130838347137049),(617,4685981958111746310204),(624,436896997912608790),(683,4685909894469454888992),(684,1585320401457127441),(722,77380144857964065150337196),(728,1585329197751205917),(729,262472305979671133941301526556),(749,3547423),(755,4685981958111746515009),(765,11252991316006586122306),(772,77378373619194486019907685),(774,572007734573269021),(777,3547447),(785,3547457),(794,4685981957011630907447),(809,1585320401457225760),(819,4685981958111746359351),(822,3416421),(827,4685981958111746293798),(829,3449191),(830,3481959),(832,32643395485580735895830550),(841,3481969),(849,38387564191836529467064349),(880,96768164659336),(894,13577312604387119865903),(909,2951794321361308139528),(911,508957339790188576),(919,631422266376505428678762954924),(924,572024229395357725),(946,572016532612694076),(956,8523538487),(967,4685909891719199383577),(975,4685909895569302077472),(989,4685981958111746375745),(1027,28412966809682178847457300),(1030,1540284404713701401),(1032,3383639),(1033,4685981957011295182908),(1036,3416445),(1039,4501460470880117825568),(1042,13023973324872827199510),(1043,12655038443398636167190),(1047,4685981958111746572348),(1055,4169419077553211539488),(1065,3514721),(1067,16175145191),(1071,1878063173933506628),(1072,210015244632126),(1075,1720444882952658999),(1077,38386973832963681350451225),(1081,77380144830940264873164911),(1094,3383655),(1100,436899747228819511),(1108,572004985794428953),(1121,314473646274561299195126587417),(1134,1860039978256965687),(1135,208915732856892),(1143,1585329197751697440),(1145,29319919527919614054105110),(1148,4501491978483175751712),(1156,123709823836356),(1161,34156139337732942207516704),(1164,279795606261043420941825220616),(1167,19647258394216945212899348),(1175,15237402456538739040278),(1176,4685887361626099081248),(1204,15975551421770813849608),(1205,14093884496544566927454),(1207,1711437684973281340),(1213,34154737092412526970413064),(1227,1585329197751181337),(1238,4685864843627962171424),(1239,819740898450972726),(1240,1035913683047817277),(1253,1878056576125116461),(1257,125358822293636),(1258,55011880726109111991148598),(1260,84628017399257081986621460),(1268,38387896273767753061204000),(1271,195719848542285),(1273,130307430326404),(1275,4501491996077509025817),(1288,29319919527919613383016470),(1291,33249260510085932839911446),(1294,963875883843239997),(1297,436899197472735254),(1313,16710942774),(1330,1540300897656692758),(1331,14093884482798926438455),(1339,11437553318590417354774),(1349,3800484194429417340950),(1351,1720444884228038718),(1369,2251609936497299083896645445173292),(1381,1878091761571389541),(1383,136349105725449),(1386,69826572509271),(1388,572019281996030039),(1390,13208377720165357772847),(1397,13208440776058035019863),(1413,125358352932996),(1415,136349642924065),(1416,702645111263600673),(1443,463918594066161671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722803 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5e41db82ab0095 0x1437582e90aba 0x1e1420a805f08aa 0x1aba03fc02b00d6) (w 0x287421888df0276 0x1e1400287071622 0x162b9807f00d6 0xac00285430f65)) (q (w 0x1fe02f89d2800b 0x1dbc05787390e0d 0x1ecc2ae80050a8a 0x1f5a002c06b0056) (w 0x10c41b2402b8002 0xdc533406b8e26 0xde0158793000a 0x1b62043c1c50111))) (q (q (w 0x1ac043805b0ab2 0x1f8443386bd10a6 0x1fc4002844d0f26 0x17ea01bc0370dee) (w 0x91c3298a650752 0x87441288270902 0x5e4051806903fa 0x1e4c435837305d2)) (q (w 0xa24199844d0fd2 0xde002803701ae 0x70414b82dd0219 0x2540df4069889a) (w 0x22403c82a5052e 0x1dc075806903ee 0x1bdc05a80c10156 0xb84000877d0fae)))) (q (q (q (w 0xde01b80050efa 0x155c212841707d9 0xfd402f804b0556 0x5e41d28713000a) (w 0xdc079855d0f26 0x1fa01bc005089a 0x12034c00100ce 0x21cc0f8406b8ef2)) (q (w 0x22403b8555049a 0x17c12d8a4300d2 0x15144ea40698002 0x1d42ae844d00d2) (w 0x1ac01b8083000a 0x1ae02386f6806f 0x23cc14d82c91565 0x284440f879f13d2))) (q (q (w 0x11340b78431088a 0x1c4c06880758aba 0x2bc3d587e90fae 0x4002803700d6) (w 0x16940f2807c80ef 0x7c427b825d04b6 0xc2c1dd85410512 0xa03cc0010b1e)) (q (w 0xc2c01480790a8a 0x1e60618a168007 0x1f4438583510011 0x1e454540098002) (w 0x1e600083510932 0x1e43ed80750e19 0x97412d80af0012 0x262a0844d0b1e))))) (q (q (q (q (w 0x1f5403a80af0e21 0xa2419980d70fca 0xc06b80090002 0xdc03b82890666) (w 0x10c3804009800a 0x20c2a28a4300d2 0xdc03b80090006 0x3943b24003800a)) (q (w 0xac26f879305d2 0x1e4a004c44d0dee 0xc00280090f1e 0xfd4006877c8013) (w 0x260048003000a 0x42a08ad90fa1 0x1bc42098030801b 0x42a018c54115b2))) (q (q (w 0x12c0cd84810556 0x8402f809b0796 0x3401c8179074a 0x1504288844d0ae6) (w 0x15cc2cc80310aba 0x240018511000a 0x2bc4fb87128013 0x1134035802b09be)) (q (w 0x15740048003000a 0xde56c83ba8063 0x137c4fb80af0041 0x14442268573001a) (w 0xc2c01b85410aba 0x2400180050062 0x6e415689d88007 0x12e40288b470b7e)))) (q (q (q (w 0x2606b8351125e 0x141fa8003053d 0xc20587d68007 0x1600087b50faa) (w 0x12006c2c1001d 0x15143b940058ef2 0x1600087d7000a 0x56c49884250131)) (q (w 0xc01387130582 0xca010c543001f 0x1bda010c0210a86 0x18c01086f50816) (w 0x15419340218006 0x11c2a18792804f 0x560108015018e 0x61405c82510679))) (q (q (w 0xa010c25d0b26 0x88413b40318152 0xedc219842b09d2 0xde47c80a71186) (w 0xc438982c11262 0x3cc58780cf05be 0xccc002855d002a 0x1617487e90512)) (q (w 0x14ac2df84f70101 0x24c4f98b0b01fa 0x101448483ed005e 0x1afa017c0010006) (w 0x19c43089d312d2 0xe74244852b09ee 0x101417d80cf005e 0x2b3c00080030026)))))) (q (q (q (q (q (w 0xa2412e802705b2 0x1c4c0ab85730b26 0x143c980030042 0xcc001840b002a) (w 0xda002c0030816 0x1574160860d05be 0x4e17d80cf02ae 0xc00282110f7d)) (q (w 0x1ef42a187f0800b 0x343894005800a 0x11c3c9800301de 0x1c4a00ac0050dee) (w 0xaac160804b00be 0x9e00280151152 0xcb4197822f0611 0x124567818d0332))) (q (q (w 0x164c2b98289002e 0xc010871304ba 0x2b3c1a8801a802f 0x1df401e854f0fc2) (w 0x9c3c9825d002e 0x560028003002a 0x5e36e80470e05 0x5600a82110005)) (q (w 0x1c4200dc06b0f25 0x1400180ef001a 0x543f8400d802a 0x1f7c1ac80048043) (w 0x5400686f50a82 0x55c403400d8042 0x35c3ef835108c2 0x1c4401485450ef6)))) (q (q (q (w 0x274c0498005003a 0xc207854100ce 0x40108015001a 0x1bdc0078062800b) (w 0x1544031400d8efa 0xd7c42f400d801a 0x1eec54780a10d6e 0x36026800c801f)) (q (w 0xccc00680130e25 0x43eb877d0fd2 0x150c2a880030152 0x1eda009c7bf001b) (w 0x137c0098541001e 0x343da80050aba 0x343b7800105d2 0x3c0068328801f))) (q (q (w 0x42a187d6801b 0x242419f8666801f 0xc00780e9084a 0x1534065400f800a) (w 0x15442a1877d001e 0x28417d8414801f 0x1b3c26f855d079e 0x1ed42c88609031a)) (q (w 0x1e143df80cd000a 0x40078003001a 0x1a8c0978634801b 0x212007c00d000a) (w 0x1b40c481f500b6 0x9ec0a882370da6 0x11840ad80e3135a 0x3bc058870b0582))))) (q (q (q (q (w 0x1afc2ed8623001a 0x15043e88003151e 0x400282e90fae 0x29dc29c83748027) (w 0x19ec00986ef01ae 0x2a3c35f86b90c26 0x1dcc2a082e90fa2 0x400680050fae)) (q (w 0x342f380048027 0x204a00ec013002b 0x150437880ef1362 0x86001800d000a) (w 0x1c4c0ad86a30ef9 0x3400286f701de 0x82013c0030026 0x760098027003a))) (q (q (w 0x863be87790019 0x9e001840f0059 0x1c344d8816d0d01 0x3417480d7002a) (w 0x134a00ac00509be 0x19dc10087bb037a 0x544d787770eea 0x740108541004e)) (q (w 0x4e009800d000a 0x14230800f105d 0xeec0138017001a 0x12007c001018a) (w 0x1a8a00ac00d15aa 0x1c34006800502ae 0x3c00a87d1004e 0x401085410026)))) (q (q (q (w 0x840068005011a 0x1adc565803a801f 0x1574417896b0556 0x43eb800509be) (w 0x16cc15a896e8027 0x206434686bb06d6 0x223433e812b08ae 0x2bac07480130cf2)) (q (w 0x11cc27c82f30932 0x1eac3f4800d0006 0x143eb84df0aba 0xe00782e10002) (w 0x340028ad51485 0xe00780030512 0x1600183230f7d 0x19ac2b381b90409))) (q (q (w 0x288c16f805109c2 0x5a446e88990342 0xd4424c80e305ce 0x1df43f4802b0666) (w 0x3637b8061000a 0x38c173815b00a1 0x1c4c16083510efa 0x192006c005001a)) (q (w 0x12e40dc8b470012 0xb9c0b0800986a2 0x1400687e90666 0x25ec1d340058efa) (w 0xc1a88175009e 0xc0298004801b 0xc32002c00301f2 0x20fc38f89130476))))))) (q (q (q (q (q (w 0x23bc33083cb09be 0x6404f400f82f2 0x14fc00186f90006 0x340054013800a) (w 0x1f0406b83510972 0x1f8c199825b0a86 0x1dfc3ec80050a82 0x400180190026)) (q (w 0xb9415180108017 0x27418082df001e 0x1f0406b80910012 0xccc0bc806f0a86) (w 0x1264009877f0fda 0x137c00285410fc6 0x400187d90fe6 0xb04067827c8013))) (q (q (w 0x137c054871502da 0x3e00080030fb2 0x24c155816d123d 0xd4020803b0e2a) (w 0x8dc125825303ee 0x1b6c0db80570dc2 0x35c1a8800d0972 0x243e7800f0f82)) (q (w 0x64012800b0fe6 0x15043bf87e30fb2 0xc0098333000a 0x1514002853f0002) (w 0xc3fa4005800a 0x8aa005c5490013 0x19744f7847b0782 0x204433680710cfa)))) (q (q (q (w 0x113c40686490c9a 0x5543eb849906a2 0x3600080030862 0x15405e80bf00b9) (w 0x1f8442b872f03d2 0x1efc0578713001a 0x1fc4045825d0016 0x24002801b0f26)) (q (w 0x1e4a005c0010666 0x8a006c005015e 0x198c4e586930dfa 0x265c21889130cbe) (w 0x34389816f09be 0x6c3eb87e90796 0x2e00080050016 0x2b3c2a483a70f7d))) (q (q (w 0x151c0aa87e1019e 0x1fc43e6808b000e 0x1f5c00d87930efa 0x2c1998009000a) (w 0x8a006c0010006 0x1c6a007c819011e 0x13c1e7816b06a2 0x1efc06b83570db2)) (q (w 0x1c02c87130a92 0x6c3c9877d0f9a 0x24002800b001a 0x1e52003c0090a96) (w 0xc00280070a7e 0x75c0e1803e8013 0x96c12e80410222 0x2e00480070a82))))) (q (q (q (w 0x1974007888d15b9 0x1fcc21885b10cbe 0x12643f6877f0016 0x5bc2a087e30fb2) (w 0x2400c80970e2a 0xc0038005008a 0x1f3c00385450002 0x14fc00340018006)) (q (w 0x7a000c001001b 0x160018007000a 0xc00c800b0fe5 0x2e003800d0a8a) (w 0x15c0ab89190db5 0x9240e186e10092 0x35c049803f00e6 0x1dfc38a80410076))) (q (w 0xd442a2807b004a 0x150c3f187c10032 0x2c00280090002 0x14fc00180070a82) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h79 h92 h106 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722803 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1081 21),(R Z2196 u59 59),Z3566⟩,⟨Z400,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3792⟩,⟨(R (R Z588 u28 28) u44 44),Z1584,Z2815,Z3945⟩,⟨Z817,Z1905,Z3295,Z4065⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1142 21),(R u101 Z2304 101),Z3618⟩,⟨Z476,Z1470,(R (R Z2565 u52 52) u58 58),Z3866⟩,⟨(R u15 Z622 15),Z1647,Z2900,Z3986⟩,⟨(R Z904 u20 20),Z1957,Z3319,Z4089⟩⟩,⟨⟨(R u65 Z117 65),Z1197,(R Z2379 u126 126),Z3675⟩,⟨(R u106 Z505 106),(R u62 Z1516 62),Z2675,Z3895⟩,⟨Z720,(R u36 Z1724 36),(R u123 (R u121 Z3027 121) 123),Z4010⟩,⟨Z967,(R u36 Z2016 36),Z3433,Z4132⟩⟩,⟨⟨Z262,Z1227,(R u15 Z2401 15),Z3760⟩,⟨(R u15 Z530 15),(R u15 Z1556 15),Z2765,Z3921⟩,⟨(R u15 Z783 15),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u62 (R u57 Z3112 57) 62),Z4040⟩,⟨(R u21 Z1050 21),(R Z2060 u100 100),Z3495,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1102,(R u106 Z2253 106),Z3572⟩,⟨(R u1 Z408 1),Z1341,Z2476,Z3821⟩,⟨Z592,(R Z1605 u79 79),Z2830,Z3952⟩,⟨Z821,(R u37 Z1910 37),Z3299,Z4071⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),Z2333,Z3639⟩,⟨Z488,(R (R Z1496 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3875⟩,⟨Z671,(R Z1655 u92 92),Z2908,Z3992⟩,⟨Z922,(R u37 Z1961 37),Z3325,Z4096⟩⟩,⟨⟨Z141,Z1213,(R u15 Z2386 15),Z3718⟩,⟨Z515,(R u62 Z1520 62),Z2684,Z3903⟩,⟨(R u15 Z737 15),(R u106 Z1758 106),(R u123 (R u121 Z3037 121) 123),Z4016⟩,⟨Z971,Z2025,Z3439,Z4136⟩⟩,⟨⟨Z288,(R u57 Z1245 57),Z2413,Z3764⟩,⟨Z542,Z1560,(R u62 Z2771 62),Z3927⟩,⟨(R u15 Z787 15),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4050⟩,⟨(R u85 Z1062 85),(R u106 Z2161 106),Z3517,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R u106 Z2262 106),Z3578⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1365 u28 28) u59 59),Z2484,Z3828⟩,⟨Z613,(R (R Z1628 u28 28) u64 64),Z2859,Z3957⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z3309,Z4075⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R u62 Z2345 62),Z3654⟩,⟨Z496,Z1506,Z2607,Z3879⟩,⟨Z689,Z1659,(R u57 Z2923 57),Z4000⟩,⟨Z927,(R u37 Z1972 37),Z3333,Z4102⟩⟩,⟨⟨Z173,Z1217,Z2390,Z3724⟩,⟨(R u15 Z519 15),Z1537,(R Z2694 u100 100),Z3909⟩,⟨(R u15 Z749 15),(R u36 Z1773 36),(R u123 (R u121 Z3041 121) 123),(R Z4021 u20 20)⟩,⟨Z1027,Z2031,Z3456,Z4141⟩⟩,⟨⟨(R u15 Z308 15),Z1293,(R Z2434 u79 79),Z3780⟩,⟨(R Z564 u79 79),(R u15 Z1565 15),Z2798,Z3933⟩,⟨Z791,(R u101 Z1891 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4056⟩,⟨(R u85 Z1068 85),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3525,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u37 Z2278 37),Z3614⟩,⟨Z465,Z1447,(R u57 Z2490 57),Z3833⟩,⟨(R Z617 u92 92),(R (R Z1632 u28 28) u64 64),(R (R Z2881 u52 52) u64 64),(R Z3982 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R Z3314 u126 126),Z4084⟩⟩,⟨⟨(R u1 Z103 1),Z1190,(R u106 Z2362 106),Z3663⟩,⟨(R u106 Z500 106),Z1512,(R (R Z2618 u52 52) u59 59),Z3883⟩,⟨Z713,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z4004⟩,⟨Z954,(R u101 Z1987 101),Z3341,Z4127⟩⟩,⟨⟨Z181,Z1222,(R u15 Z2395 15),Z3749⟩,⟨(R u15 Z524 15),(R Z1550 u126 126),(R u101 (R u85 Z2736 85) 101),(R Z3915 u60 60)⟩,⟨(R u15 Z779 15),Z1785,Z3095,(R (R Z4031 u20 20) u60 60)⟩,⟨Z1038,Z2052,Z3465,Z4147⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z1312 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨Z570,Z1571,Z2811,Z3939⟩,⟨Z796,(R u101 Z1896 101),(R (R Z3234 u59 59) u64 64),Z4060⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3546,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),(R Z2218 u105 105),Z3568⟩,⟨Z403,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3810⟩,⟨(R (R Z589 u28 28) u44 44),Z1586,Z2823,Z3946⟩,⟨Z818,(R u37 Z1906 37),Z3296,Z4066⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1144 21),(R u101 Z2311 101),Z3619⟩,⟨(R Z481 u42 42),(R u85 Z1475 85),Z2583,Z3868⟩,⟨(R Z643 u5 5),Z1648,Z2902,Z3987⟩,⟨(R Z906 u20 20),Z1958,Z3321,Z4090⟩⟩,⟨⟨(R u65 Z118 65),Z1202,Z2382,Z3680⟩,⟨Z506,Z1517,Z2677,Z3896⟩,⟨Z722,(R u36 Z1728 36),(R u123 (R u121 Z3028 121) 123),(R Z4011 u60 60)⟩,⟨Z968,(R u36 Z2017 36),Z3434,Z4133⟩⟩,⟨⟨Z284,Z1228,(R u15 Z2402 15),Z3761⟩,⟨(R u15 Z531 15),Z1557,(R u62 Z2767 62),Z3924⟩,⟨(R u15 Z784 15),(R (R u36 Z1840 36) u44 44),(R u57 Z3117 57),Z4045⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3500,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),Z2255,Z3574⟩,⟨(R u1 Z411 1),Z1358,Z2481,Z3823⟩,⟨Z598,Z1606,Z2837,Z3953⟩,⟨Z822,(R u37 Z1911 37),Z3300,Z4072⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1157 85),(R u62 Z2339 62),Z3641⟩,⟨(R u106 Z489 106),Z1500,(R (R Z2592 u113 113) u122 122),Z3876⟩,⟨Z678,Z1656,Z2909,Z3997⟩,⟨Z923,(R u37 Z1969 37),Z3327,(R Z4097 u60 60)⟩⟩,⟨⟨(R u36 Z150 36),Z1214,Z2387,Z3719⟩,⟨Z516,Z1527,Z2686,Z3904⟩,⟨(R u15 Z746 15),(R Z1761 u100 100),(R u123 (R u121 Z3038 121) 123),(R Z4018 u20 20)⟩,⟨Z972,(R u36 Z2028 36),Z3445,Z4137⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1248 57),Z2414,Z3775⟩,⟨Z546,(R u15 Z1561 15),(R u62 Z2773 62),Z3930⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4051⟩,⟨(R u85 Z1064 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3521,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1110 85),(R u106 Z2265 106),Z3579⟩,⟨Z459,(R (R Z1366 u28 28) u59 59),Z2485,Z3829⟩,⟨(R Z614 u92 92),(R (R Z1629 u28 28) u64 64),Z2863,(R Z3958 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),Z3310,(R Z4076 u60 60)⟩⟩,⟨⟨Z88,(R u85 Z1171 85),(R u62 Z2349 62),Z3656⟩,⟨Z497,(R u62 Z1507 62),Z2613,Z3880⟩,⟨Z692,(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z4001⟩,⟨Z929,(R u37 Z1974 37),Z3334,Z4124⟩⟩,⟨⟨Z175,Z1219,(R u15 Z2391 15),Z3733⟩,⟨Z520,Z1538,Z2700,Z3910⟩,⟨(R u15 Z750 15),(R u36 Z1774 36),(R u123 Z3083 123),(R Z4024 u20 20)⟩,⟨Z1028,Z2045,Z3458,Z4143⟩⟩,⟨⟨(R u15 Z309 15),Z1296,Z2435,Z3782⟩,⟨Z565,Z1566,(R Z2803 u126 126),Z3935⟩,⟨Z793,(R u101 Z1892 101),Z3211,Z4057⟩,⟨(R u85 Z1069 85),(R (R u106 Z2169 106) u122 122),Z3528,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R u37 Z2284 37),Z3615⟩,⟨Z470,(R u21 Z1449 21),Z2541,Z3835⟩,⟨Z618,Z1635,(R Z2883 u64 64),Z3983⟩,⟨Z883,(R u101 Z1938 101),(R Z3316 u126 126),Z4085⟩⟩,⟨⟨(R u1 Z104 1),Z1191,(R u106 Z2366 106),Z3665⟩,⟨(R u106 Z501 106),(R u62 Z1513 62),(R (R Z2619 u52 52) u59 59),Z3884⟩,⟨Z716,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4007⟩,⟨Z956,(R u101 Z1988 101),Z3412,Z4128⟩⟩,⟨⟨Z184,Z1223,(R u15 Z2398 15),Z3756⟩,⟨(R u15 Z525 15),(R Z1551 u126 126),(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R u15 Z780 15),(R Z1812 u100 100),(R (R Z3104 u92 92) u122 122),(R Z4033 u20 20)⟩,⟨(R Z1039 u92 92),Z2053,Z3467,Z4148⟩⟩,⟨⟨Z359,(R Z1313 u58 58),(R Z2457 u44 44),Z3787⟩,⟨Z576,(R u15 Z1572 15),Z2812,Z3941⟩,⟨Z797,(R u101 Z1898 101),(R (R Z3236 u59 59) u64 64),Z4061⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),Z3551,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1085 21),(R u106 Z2250 106),Z3569⟩,⟨Z404,(R (R Z1339 u89 89) u122 122),Z2469,Z3816⟩,⟨(R (R Z590 u28 28) u44 44),Z1588,Z2824,Z3948⟩,⟨Z819,(R u37 Z1907 37),Z3297,Z4069⟩⟩,⟨⟨Z61,(R u21 Z1145 21),Z2329,Z3620⟩,⟨(R Z484 u42 42),(R u85 Z1481 85),(R (R Z2588 u113 113) u122 122),Z3873⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1653 u92 92),Z2906,Z3988⟩,⟨(R Z907 u20 20),(R u37 Z1959 37),Z3322,Z4092⟩⟩,⟨⟨(R u65 Z128 65),(R Z1203 u20 20),Z2383,Z3684⟩,⟨Z512,(R u62 Z1518 62),Z2680,Z3899⟩,⟨Z723,(R Z1737 u42 42),(R u123 (R u121 Z3029 121) 123),(R Z4012 u60 60)⟩,⟨Z969,(R u36 Z2022 36),Z3436,Z4134⟩⟩,⟨⟨Z285,(R u57 Z1239 57),Z2409,Z3762⟩,⟨Z532,Z1558,(R u62 Z2768 62),Z3925⟩,⟨(R u15 Z785 15),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z3118 57),(R Z4047 u60 60)⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3501,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1106 85),Z2256,Z3575⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),Z2482,Z3826⟩,⟨Z600,Z1608,Z2842,Z3954⟩,⟨Z823,(R u37 Z1913 37),Z3307,Z4073⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u62 Z2343 62),Z3652⟩,⟨(R u106 Z492 106),Z1503,(R Z2593 u122 122),Z3877⟩,⟨Z681,(R Z1657 u92 92),Z2910,Z3998⟩,⟨Z924,(R u37 Z1970 37),Z3328,(R Z4098 u60 60)⟩⟩,⟨⟨(R u36 Z156 36),Z1215,Z2388,Z3721⟩,⟨(R u15 Z517 15),Z1529,Z2688,Z3905⟩,⟨(R u15 Z747 15),(R u36 Z1770 36),(R u123 (R u121 Z3039 121) 123),(R Z4019 u20 20)⟩,⟨Z988,(R u36 Z2029 36),Z3446,(R Z4138 u60 60)⟩⟩,⟨⟨Z300,(R u57 Z1251 57),Z2416,Z3776⟩,⟨Z547,Z1562,Z2776,Z3931⟩,⟨Z789,(R u101 Z1889 101),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4052⟩,⟨(R u85 Z1065 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3522,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1111 85),Z2268,Z3591⟩,⟨Z460,(R Z1367 u59 59),Z2486,Z3830⟩,⟨(R Z615 u92 92),(R Z1630 u64 64),Z2875,Z3960⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),(R Z3311 u126 126),Z4078⟩⟩,⟨⟨(R u1 Z99 1),Z1180,(R Z2351 u42 42),Z3658⟩,⟨(R u106 Z498 106),(R u62 Z1510 62),(R (R Z2615 u52 52) u59 59),Z3881⟩,⟨Z694,(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z4002⟩,⟨Z934,Z1983,Z3337,Z4125⟩⟩,⟨⟨Z178,Z1220,(R u15 Z2392 15),Z3735⟩,⟨Z521,Z1540,(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨Z777,(R u36 Z1775 36),(R u123 Z3084 123),(R Z4025 u20 20)⟩,⟨(R Z1036 u92 92),Z2046,Z3460,Z4144⟩⟩,⟨⟨Z333,(R (R Z1310 u28 28) u58 58),Z2437,Z3783⟩,⟨Z566,(R u15 Z1569 15),(R Z2804 u126 126),Z3936⟩,⟨Z794,(R u101 Z1894 101),(R (R Z3232 u59 59) u64 64),Z4058⟩,⟨(R u85 Z1073 85),Z2170,Z3539,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R u37 Z2287 37),Z3616⟩,⟨Z471,(R u21 Z1458 21),(R (R Z2562 u52 52) u58 58),Z3854⟩,⟨(R u15 Z619 15),Z1641,(R (R Z2884 u52 52) u64 64),Z3984⟩,⟨Z901,(R u101 Z1939 101),Z3317,Z4086⟩⟩,⟨⟨(R u65 Z115 65),Z1192,(R u106 Z2368 106),Z3668⟩,⟨(R u106 Z503 106),Z1514,(R Z2643 u113 113),Z3885⟩,⟨Z717,(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩,⟨(R Z957 u20 20),(R u101 Z2000 101),Z3417,Z4129⟩⟩,⟨⟨(R Z189 u100 100),Z1225,Z2399,Z3758⟩,⟨Z528,Z1553,Z2753,Z3918⟩,⟨(R u15 Z781 15),(R Z1814 u100 100),(R u62 (R u57 Z3106 57) 62),Z4034⟩,⟨(R Z1040 u92 92),Z2057,Z3488,Z4149⟩⟩,⟨⟨Z363,(R (R Z1314 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3789⟩,⟨(R Z586 u28 28),Z1580,Z2813,Z3942⟩,⟨Z815,(R u101 Z1901 101),(R Z3237 u59 59),(R Z4062 u60 60)⟩,⟨(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),Z3563,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1086 21),(R u106 Z2252 106),Z3570⟩,⟨Z405,(R (R Z1340 u92 92) u122 122),Z2475,Z3820⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1603 u79 79),Z2829,Z3951⟩,⟨Z820,(R u37 Z1909 37),Z3298,Z4070⟩⟩,⟨⟨(R u65 Z63 65),Z1154,(R u62 Z2332 62),Z3635⟩,⟨Z486,(R u85 Z1487 85),(R (R Z2589 u113 113) u122 122),Z3874⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1654 u92 92),Z2907,Z3991⟩,⟨Z920,(R u37 Z1960 37),Z3323,Z4095⟩⟩,⟨⟨Z139,(R Z1205 u20 20),Z2385,Z3716⟩,⟨(R u15 Z513 15),(R u62 Z1519 62),Z2682,Z3902⟩,⟨(R u15 Z736 15),(R u106 Z1755 106),(R u123 (R u121 Z3036 121) 123),Z4015⟩,⟨Z970,(R u36 Z2023 36),Z3437,Z4135⟩⟩,⟨⟨Z287,(R u57 Z1242 57),Z2411,Z3763⟩,⟨Z541,(R u15 Z1559 15),(R u62 Z2770 62),Z3926⟩,⟨(R u15 Z786 15),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u62 Z3178 62),Z4049⟩,⟨(R u85 Z1061 85),(R u106 Z2158 106),Z3505,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1107 85),(R u106 Z2261 106),Z3577⟩,⟨(R u65 Z443 65),(R (R Z1364 u28 28) u59 59),Z2483,Z3827⟩,⟨(R Z612 u92 92),(R Z1627 u28 28),Z2858,Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),Z1931,Z3308,Z4074⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),Z2344,Z3653⟩,⟨(R u106 Z495 106),(R u62 Z1504 62),Z2594,Z3878⟩,⟨Z687,(R Z1658 u92 92),Z2911,Z3999⟩,⟨Z925,(R u37 Z1971 37),Z3331,Z4101⟩⟩,⟨⟨(R u36 Z159 36),Z1216,(R u15 Z2389 15),Z3722⟩,⟨(R u15 Z518 15),Z1532,Z2691,Z3908⟩,⟨(R u15 Z748 15),(R u36 Z1771 36),(R u123 (R u121 Z3040 121) 123),(R Z4020 u20 20)⟩,⟨Z1018,(R u36 Z2030 36),Z3451,Z4140⟩⟩,⟨⟨(R u15 Z305 15),Z1288,(R Z2430 u79 79),Z3778⟩,⟨Z548,(R u15 Z1563 15),Z2791,Z3932⟩,⟨Z790,(R u101 Z1890 101),(R u62 (R Z3183 u58 58) 62),Z4055⟩,⟨(R u85 Z1066 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3524,Z4161⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R Z2274 u100 100),Z3613⟩,⟨Z462,(R (R Z1388 u89 89) u92 92),Z2487,Z3832⟩,⟨(R Z616 u92 92),(R (R Z1631 u28 28) u64 64),(R (R Z2880 u52 52) u64 64),(R Z3981 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R Z3312 u126 126),Z4083⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u106 Z2356 106),Z3661⟩,⟨Z499,Z1511,(R (R Z2616 u52 52) u59 59),Z3882⟩,⟨Z697,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z4003⟩,⟨Z936,(R u101 Z1986 101),Z3339,Z4126⟩⟩,⟨⟨Z179,Z1221,Z2394,Z3742⟩,⟨Z522,Z1543,(R u37 (R u21 Z2716 21) 37),Z3914⟩,⟨(R u15 Z778 15),Z1782,(R u123 Z3086 123),(R Z4029 u20 20)⟩,⟨(R Z1037 u92 92),Z2051,Z3464,(R Z4145 u60 60)⟩⟩,⟨⟨Z345,(R (R Z1311 u28 28) u58 58),Z2439,Z3784⟩,⟨Z567,(R u15 Z1570 15),Z2806,(R Z3937 u60 60)⟩,⟨Z795,(R u101 Z1895 101),(R (R Z3233 u59 59) u64 64),Z4059⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2183,Z3545,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),Z2299,Z3617⟩,⟨Z473,(R u21 Z1461 21),(R (R Z2563 u52 52) u58 58),Z3861⟩,⟨(R u15 Z621 15),Z1646,(R (R Z2885 u52 52) u64 64),Z3985⟩,⟨Z903,(R u101 Z1941 101),Z3318,Z4088⟩⟩,⟨⟨(R u65 Z116 65),Z1196,(R u106 Z2373 106),Z3670⟩,⟨(R u106 Z504 106),(R u62 Z1515 62),Z2674,Z3886⟩,⟨Z718,Z1712,(R u123 (R u121 Z3026 121) 123),Z4009⟩,⟨(R Z959 u20 20),Z2011,Z3432,(R Z4130 u60 60)⟩⟩,⟨⟨Z247,Z1226,(R u15 Z2400 15),Z3759⟩,⟨(R u15 Z529 15),Z1554,(R u62 Z2764 62),Z3920⟩,⟨(R u15 Z782 15),(R u36 Z1819 36),(R u62 (R u57 Z3111 57) 62),Z4037⟩,⟨(R Z1041 u92 92),(R Z2058 u100 100),Z3491,Z4150⟩⟩,⟨⟨Z372,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2459 u64 64),Z3791⟩,⟨(R Z587 u44 44),Z1583,Z2814,Z3944⟩,⟨Z816,(R u101 (R Z1904 u69 69) 101),(R Z3261 u125 125),Z4064⟩,⟨(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3564,(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
